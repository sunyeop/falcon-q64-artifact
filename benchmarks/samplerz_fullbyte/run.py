"""Cost of a full-width (no early exit) Bernoulli test in the SamplerZ of the two
published fixed-point Falcon signers.

Variants (applied to fresh `git archive` exports of the pinned revisions):
  orig       unmodified: lazy byte-wise comparison, stops at the first differing byte;
  full8      always reads the 8 bytes one at a time (same PRNG byte reads as the
             lazy loop when it runs to the end) and compares the 64-bit values
             without branches;
  full8_u64  as full8, but the 8 bytes are read by one 64-bit PRNG read and
             byte-swapped (for Pornin's SHAKE stream this consumes the same
             bytes as full8, so signatures are identical; for CRYPTO's ChaCha20
             buffer prng_get_u64 may skip up to 8 bytes at a refill).

Build flags, driver (benchmarks/sign_only.c, unmodified), keys, CPU, clock and the
pass structure (rotating order, 4 warmups + 32 timed signatures per key, implementation
and pass, verification after each signature) match the main signing benchmark
(benchmarks/table1/measure.py). We also reuse its source pinning and manifest
(benchmarks/table1/comparators.py): the run refuses uncommitted code, uses the
driver and keys of the pinned commit and writes its results outside the
repository. A separate counting build reports the PRNG bytes requested by the
sampler and the number of sampler loop iterations for the timed signatures.
Only ratios within one run (orig, full8, full8_u64 of the same code base and
profile) are reported.
"""
import argparse
import csv
import gzip
import json
import os
import random
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "table1"))
from comparators import (BRAGA_KEYGEN, BRAGA_NTRU, BRAGA_UNITS, INPUTS as REFERENCE, PINS,  # noqa: E402
                         PORNIN_UNITS, check_outside, check_unchanged, export, export_ours, manifest, pin_source,
                         run_logged, sha)
from keys import convert  # noqa: E402  (the shared key converter for the CRYPTO encoding)
from measure import BRAGA_FLAGS, EXE_LDFLAGS, PROFILES, check_executable  # noqa: E402

VARIANTS = ("orig", "full8", "full8_u64")

CT_LT = "(int)((((~{w}) & z) | ((~({w} ^ z)) & ({w} - z))) >> 63)"  # borrow of w - z, i.e. w < z
PORNIN_OLD = """	for (int i = 56; i >= 0; i -= 8) {
		unsigned w = prng_next_u8(&ss->pc);
		unsigned bz = (unsigned)(z >> i) & 0xFF;
		if (w != bz) {
			return w < bz;
		}
	}
	return 0;
"""
PORNIN_NEW = {
    "full8": """	uint64_t w = 0;
	for (int i = 56; i >= 0; i -= 8) {
		w |= (uint64_t)prng_next_u8(&ss->pc) << i;
	}
	return """ + CT_LT.format(w="w") + ";\n",
    "full8_u64": """	uint64_t w = __builtin_bswap64(prng_next_u64(&ss->pc));
	return """ + CT_LT.format(w="w") + ";\n"}
BRAGA_OLD = """	i = 64;
	do {
		i -= 8;
		w = prng_get_u8(p) - ((uint32_t)(z >> i) & 0xFF);
	} while (!w && i > 0);
	print_debug(("\\t\\t\\t{tag}w: %08x\\n", (int)(w >> 31)));
	return (int)(w >> 31);
"""
BRAGA_NEW = {
    "full8": """	uint64_t wz = 0;
	for (i = 56; i >= 0; i -= 8) {
		wz |= (uint64_t)prng_get_u8(p) << i;
	}
	(void)w;
	return """ + CT_LT.format(w="wz") + ";\n",
    "full8_u64": """	uint64_t wz = __builtin_bswap64(prng_get_u64(p));
	(void)w;
	return """ + CT_LT.format(w="wz") + ";\n"}

# Counting build only: PRNG bytes requested by the sampler and sampler loop iterations.
PORNIN_COUNT_H = """extern unsigned long long sz_bytes, sz_iters;
#define prng_init(pc, seed, seed_len)   do { \\
		shake_init(pc, 256); \\
		shake_inject(pc, seed, seed_len); \\
		shake_flip(pc); \\
	} while (0)
#define prng_next_u8(pc)    (sz_bytes += 1, shake_next_u8(pc))
#define prng_next_u16(pc)   (sz_bytes += 2, shake_next_u16(pc))
#define prng_next_u64(pc)   (sz_bytes += 8, shake_next_u64(pc))
"""


def replace(path, old, new, count):
    text = path.read_text()
    if text.count(old) != count:
        raise ValueError(f"{path.name}: expected {count} occurrence(s), found {text.count(old)}")
    path.write_text(text.replace(old, new))


def patch(family, variant, tree, counting):
    if family == "pornin":
        if variant != "orig":
            replace(tree / "sign_sampler.c", PORNIN_OLD, PORNIN_NEW[variant], 1)
        if counting:
            replace(tree / "sign_sampler.c", "GAUSSIAN(ss, z0, b);", "sz_iters ++; GAUSSIAN(ss, z0, b);", 1)
            (tree / "count_pornin.h").write_text(PORNIN_COUNT_H)
    else:
        # sign.c holds the sampler used by signing; sign_ref.c (reference path, debug
        # string "ref_w") holds a copy, patched alike for consistency.
        for unit, tag in (("sign.c", ""), ("sign_ref.c", "ref_")):
            if variant != "orig":
                replace(tree / unit, BRAGA_OLD.replace("{tag}", tag), BRAGA_NEW[variant], 1)
        if counting:
            replace(tree / "sign.c", "z0 = Zf(gaussian0_sampler)(&spc->p);",
                    "sz_iters ++; z0 = Zf(gaussian0_sampler)(&spc->p);", 1)
            replace(tree / "inner.h", "static inline uint64_t\nprng_get_u64(prng *p)",
                    "extern unsigned long long sz_bytes, sz_iters;\nstatic inline uint64_t\nprng_get_u64(prng *p)", 1)
            replace(tree / "inner.h", "\tp->ptr = u + 8;\n", "\tsz_bytes += 8;\n\tp->ptr = u + 8;\n", 1)
            replace(tree / "inner.h", "\tv = p->buf.d[p->ptr ++];\n", "\tsz_bytes += 1;\n\tv = p->buf.d[p->ptr ++];\n", 1)


def count_driver(driver, destination):
    text = driver.read_text()
    text = text.replace("static uint64_t thread_ns(void)",
                        "unsigned long long sz_bytes, sz_iters;\nstatic uint64_t thread_ns(void)", 1)
    text = text.replace("        uint64_t t = thread_ns();\n", "        sz_bytes = sz_iters = 0;\n        uint64_t t = thread_ns();\n", 1)
    old = '        if (i >= 4) printf("%u,%llu\\n", r, (unsigned long long)elapsed);\n'
    new = ('        (void)elapsed;\n        uint64_t h = 1469598103934665603u;\n'
           '        for (size_t j = 0; j < got; ++j) h = (h ^ sig[j]) * 1099511628211u;\n'
           '        if (i >= 4) printf("%u,%llu,%llu,%016llx\\n", r, sz_bytes, sz_iters, (unsigned long long)h);\n')
    if text.count(old) != 1:
        raise ValueError("Unexpected driver")
    destination.write_text(text.replace(old, new))
    return destination


def objects(cc, units, source, flags, output, extra=None):
    output.mkdir()
    def compile_unit(unit):
        obj = output / (unit + ".o")
        run_logged([cc, *flags, *(extra or {}).get(unit, []), "-c", source / (unit + ".c"), "-o", obj])
        return obj
    with ThreadPoolExecutor(max_workers=4) as pool:
        return list(pool.map(compile_unit, units))


def build(family, variant, args, work, counting, driver):
    common, off, _ = PROFILES[args.profile]
    tag = f"{family}_{variant}" + ("_count" if counting else "")
    tree = work / ("src_" + tag)
    export(getattr(args, family), PINS[family], tree)
    patch(family, variant, tree, counting)
    driver = count_driver(driver, work / f"count_driver_{tag}.c") if counting else driver
    exe = work / tag
    if family == "pornin":
        flags = common + off + ["-include", "immintrin.h", "-I", str(tree)]
        extra = {"sign_sampler": ["-include", str(tree / "count_pornin.h")]} if counting else None
        objs = objects(args.cc, PORNIN_UNITS, tree, flags, work / (tag + "_objects"), extra)
        run_logged([args.cc, *flags, "-DPORNIN", driver, *objs, *EXE_LDFLAGS, "-o", exe])
    else:
        flags = common + BRAGA_FLAGS
        inc = [str(i) for d in (tree, tree / "ntrugen/src", tree / "keygen_ref") for i in ("-I", d)]
        objs = objects(args.cc, BRAGA_UNITS, tree, flags + inc, work / (tag + "_objects"))
        for label, subdir, units, incl in (("ntru", "ntrugen/src", BRAGA_NTRU, inc),
                                           ("kg", "keygen_ref", BRAGA_KEYGEN, ["-I", str(tree / "keygen_ref")])):
            members = objects(args.cc, units, tree / subdir, flags + incl, work / f"{tag}_{label}")
            archive = work / f"{tag}_{label}.a"
            run_logged(["ar", "rcs", archive, *members])
            objs.append(archive)
        run_logged([args.cc, *flags, "-DBRAGA", "-I", tree, driver, *objs, *EXE_LDFLAGS, "-o", exe])
    diff = "".join(subprocess.run(["diff", "-u", "--label", "a/" + name, "--label", "b/" + name,
                                   work / "pristine" / family / name, tree / name],
                                  capture_output=True, text=True).stdout
                   for name in (["sign_sampler.c"] if family == "pornin" else ["sign.c", "sign_ref.c"]))
    return exe, flags, diff


def run(args):
    state = pin_source(args.allow_dirty)
    out = check_outside(args.out)
    out.mkdir(parents=True, exist_ok=True)
    if (out / "summary.json").exists():
        raise SystemExit("Choose a fresh output directory")
    args.cc = str(Path(shutil.which(args.cc)).resolve())
    with TemporaryDirectory(prefix="falcon-fullbyte-") as temp:
        run_in(args, Path(temp), out, state)


def run_in(args, work, out, state):
    ours = export_ours(work / "ours", state)
    driver = ours / "benchmarks/sign_only.c"
    if sha(driver) != REFERENCE["driver_sha256"]["sign_only.c"]:
        raise SystemExit("Unexpected signing driver")
    for family in args.families:
        export(getattr(args, family), PINS[family], work / "pristine" / family)
    keys = [tuple(k) for k in REFERENCE["keys"]]
    paths = {}
    for n, k in keys:
        keydir = ours / "implementation/keys" / f"case_{n}_{k:02}"
        sk, pk = (keydir / f"{kind}_{n}.bin" for kind in ("key", "public"))
        paths[n, k] = dict(pornin=(sk, pk), braga=convert(n, k, work, sk.read_bytes(), pk.read_bytes()))
    impls = [(f, v) for f in args.families for v in VARIANTS]
    exes, counters, flags, diffs = {}, {}, {}, {}
    for f, v in impls:
        exes[f, v], flags[f], diffs[f, v] = build(f, v, args, work, False, driver)
        counters[f, v] = build(f, v, args, work, True, driver)[0]
    needed = {f"{f}_{v}": check_executable(exes[f, v]) for f, v in impls}
    for (f, v), d in diffs.items():
        if v != "orig":
            (out / f"{f}_{v}.patch").write_text(d)
    # Counting run: same keys, messages and seeds as the timed signatures.
    count_rows = []
    total = args.passes * args.rounds
    for f, v in impls:
        for n, k in keys:
            text = subprocess.check_output(list(map(str, [counters[f, v], n.bit_length()-1, k, 0, total,
                                                          *paths[n, k][f], work / "count.bin"])), text=True)
            lines = [line.split(",") for line in text.splitlines()]
            if [int(x[0]) for x in lines] != list(range(4, total + 4)):
                raise ValueError("Incomplete count sample")
            count_rows.extend((n, k, f, v, int(r), int(b), int(it), h) for r, b, it, h in lines)
    os.sched_setaffinity(0, {args.cpu})
    rows = []
    names = [f"{f}_{v}" for f, v in impls]
    for trial in range(args.passes):
        order = keys.copy()
        random.Random(args.seed + trial).shuffle(order)
        for pos, (n, k) in enumerate(order):
            shift = (pos + trial) % len(impls)
            for place, (f, v) in enumerate(impls[shift:] + impls[:shift]):
                cmd = [exes[f, v], n.bit_length()-1, k, trial*args.rounds, args.rounds, *paths[n, k][f],
                       work / "transcript.bin"]
                sample = subprocess.check_output(list(map(str, cmd)), text=True)
                timings = [tuple(map(int, line.split(","))) for line in sample.splitlines()]
                if [i for i, _ in timings] != list(range(trial*args.rounds+4, (trial+1)*args.rounds+4)) \
                        or any(ns <= 0 for _, ns in timings):
                    raise ValueError("Incomplete sample")
                rows.extend((trial, n, k, place, f, v, i, ns) for i, ns in timings)
        print("pass", trial+1, flush=True)
    check_unchanged(state)
    raw = out / "signatures.csv.gz"
    with gzip.open(raw, "wt", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(("pass", "degree", "key", "position", "family", "variant", "counter", "thread_ns"))
        w.writerows(rows)
    craw = out / "counts.csv.gz"
    with gzip.open(craw, "wt", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(("degree", "key", "family", "variant", "counter", "sampler_prng_bytes", "sampler_iterations", "sig_fnv64"))
        w.writerows(count_rows)
    stats = {}
    for n in (512, 1024):
        stats[n] = {}
        for f in args.families:
            stats[n][f] = {}
            base_pass = None
            for v in VARIANTS:
                group = [r for r in rows if r[1] == n and r[4] == f and r[5] == v]
                passes = [median(r[-1] for r in group if r[0] == i)/1000 for i in range(args.passes)]
                cg = [r for r in count_rows if r[0] == n and r[2] == f and r[3] == v]
                entry = dict(calls=len(group), median_us=median(r[-1] for r in group)/1000,
                             median_of_pass_medians_us=median(passes), pass_median_us=passes,
                             mean_prng_bytes=sum(r[5] for r in cg)/len(cg), mean_iterations=sum(r[6] for r in cg)/len(cg),
                             mean_bytes_beyond_base=sum(r[5] - 10*r[6] for r in cg)/len(cg))
                if v == "orig":
                    base_pass = passes
                else:
                    ratios = [b/a for a, b in zip(base_pass, passes)]
                    entry.update(slowdown_pct_of_medians=100*(entry["median_us"]/stats[n][f]["orig"]["median_us"] - 1),
                                 slowdown_pct_paired_pass_median=100*(median(ratios) - 1),
                                 passes_slower=sum(r > 1 for r in ratios))
                stats[n][f][v] = entry
    same = {}
    for f in args.families:
        h = {v: [r[7] for r in count_rows if r[2] == f and r[3] == v] for v in VARIANTS}
        same[f] = dict(full8_equals_full8_u64=h["full8"] == h["full8_u64"], orig_equals_full8=h["orig"] == h["full8"])
    report = dict(profile=args.profile, families=list(args.families), variants=VARIANTS, clock="CLOCK_THREAD_CPUTIME_ID",
                  cpu=args.cpu, flags=flags, exe_ldflags=EXE_LDFLAGS, exe_needed=needed,
                  manifest=manifest(ours, args.cc, state),
                  driver_sha256=sha(driver), keys=keys, seed=args.seed, passes=args.passes, rounds=args.rounds,
                  warmups=4, verified_timed=len(rows), counted_signatures=len(count_rows),
                  exe_sha256={f"{f}_{v}": sha(exes[f, v]) for f, v in impls},
                  signature_hashes_identical=same, raw_sha256=sha(raw), counts_sha256=sha(craw), stats=stats)
    (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({n: {f: {v: round(e["median_us"], 2) for v, e in d.items()} for f, d in s.items()}
                      for n, s in stats.items()}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--braga", type=Path, required=True)
    parser.add_argument("--pornin", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cpu", type=int, default=3)
    parser.add_argument("--passes", type=int, default=20)
    parser.add_argument("--rounds", type=int, default=32)
    parser.add_argument("--seed", type=int, default=20261206)
    parser.add_argument("--profile", choices=sorted(PROFILES), default="scalar")
    parser.add_argument("--families", nargs="+", choices=("pornin", "braga"), default=["pornin", "braga"])
    parser.add_argument("--allow-dirty", action="store_true",
                        help="Allow uncommitted code (test runs only; results are not recorded)")
    run(parser.parse_args())
