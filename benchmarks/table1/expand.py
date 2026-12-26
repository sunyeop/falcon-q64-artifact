"""Key expansion times for the three C implementations.

All expansion libraries use the profile flags of measure.py, hide internal
symbols and discard unreferenced sections. Our timer covers
key expansion from the secret key (decoding, h and G, the checks including
fG - gF = q, writing the expanded key) and opening the signing context. The
published expansion functions are timed alone through braga_api.c and
pornin_api.c; their public-key checks precede timing. Timers: clock_api.c.
"""
import argparse
import csv
import ctypes as ct
import gzip
import hashlib
import json
import os
import random
import shutil
import sys
from functools import partial
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from comparators import (BRAGA_FILES, INPUTS as REFERENCE, PINS, PORNIN_UNITS, check_outside,  # noqa: E402
                         check_unchanged, export, export_ours, manifest, pin_source, run_logged, sha)
from measure import BRAGA_FLAGS, PROFILES, library_objects  # noqa: E402
from keys import convert  # noqa: E402

FAMILIES = ("pornin", "ours", "braga")
EXPORTS = {
    "ours": {"ours_scratch", "ours_expand", "ours_open", "ours_close"},
    "braga": {"braga_size", "braga_scratch", "braga_public", "braga_expand"},
    "pornin": {"pornin_size", "pornin_check", "pornin_expand"},
}

P, S, N, I = ct.c_void_p, ct.c_size_t, ct.c_uint, ct.c_int


def bind(lib, name, result, *args):
    fn = getattr(lib, name)
    fn.restype, fn.argtypes = result, list(args)
    return fn


def checked_exports(family, path):
    """Check the dynamic symbols before loading the library for the run."""
    output = run_logged(["nm", "-D", "--defined-only", "--format=posix", path],
                        capture_output=True, text=True).stdout
    symbols = {line.split()[0] for line in output.splitlines() if line.strip()}
    if symbols != EXPORTS[family]:
        raise SystemExit(f"{family} expansion exports differ: {sorted(symbols ^ EXPORTS[family])}")
    return sorted(symbols)


def build(work, cc, name, families):
    common, off, simd = PROFILES[name]
    common = common + ["-fvisibility=hidden"]
    link = ["-shared", "-Wl,--gc-sections", "-Wl,-z,defs"]
    out = work / "libs"
    out.mkdir()
    harness = work / "ours/benchmarks/table1"
    run_logged([cc, "-O2", "-shared", "-fPIC", harness / "clock_api.c", "-o", out / "clock.so"])
    src = work / "ours/implementation/c"
    argv = ["make", "-j4", "-C", src, "CC=" + cc, "SIMD=" + simd, "BUILD=" + str(out / "ours"),
            "SAMPLER=shared", "SCALAR_DECODER=0",
            "CFLAGS=" + " ".join(common), "KEYS=" + str(work / "ours/implementation/keys")]
    # Use the same objects in the self-tests and the shared library.
    run_logged(argv + ["test"])
    paths = dict(clock=out / "clock.so", ours=out / "ours/libfalcon_q64.so")
    run_logged([cc, *common, *off, *link, "-I", src / "include", *library_objects(out / "ours"),
                harness / "ours_api.c", "-lm", "-o", paths["ours"]])
    flags = dict(ours=common + off + link)
    if "braga" in families:
        b = work / "braga"
        bflags = common + BRAGA_FLAGS + ["-I", str(b)]
        run_logged([cc, *bflags, *link, *[b / (f + ".c") for f in BRAGA_FILES],
                    harness / "braga_api.c", "-lm", "-o", out / "braga.so"])
        paths["braga"], flags["braga"] = out / "braga.so", bflags[:-2] + link
    if "pornin" in families:
        p = work / "pornin"
        pflags = common + off + ["-include", "immintrin.h", "-I", str(p)]
        run_logged([cc, *pflags, *link, *[p / (u + ".c") for u in PORNIN_UNITS],
                    harness / "pornin_api.c", "-lm", "-o", out / "pornin.so"])
        paths["pornin"], flags["pornin"] = out / "pornin.so", pflags[:-2] + link
    return paths, flags


def jobs_for(libs, clock, n, key, work):
    folder = work / "ours/implementation/keys" / f"case_{n}_{key:02d}"
    sk = (folder / f"key_{n}.bin").read_bytes()
    pk = (folder / f"public_{n}.bin").read_bytes()
    bsk, bpk = [f.read_bytes() for f in convert(n, key, work, sk, pk)]
    logn = n.bit_length() - 1
    rival = bind(clock, "measure_rival", ct.c_uint64, P, P, S, P, S, P, S)
    jobs, keep = {}, []

    lib = libs["ours"]
    size = 105 + (2 * logn + 20) * n
    need = bind(lib, "ours_scratch", S, N)(logn)
    fn = bind(lib, "ours_expand", I, P, S, P, S, P, S)
    opens = bind(lib, "ours_open", P, P, S)
    closes = bind(lib, "ours_close", None, P)
    out, tmp = ct.create_string_buffer(size), ct.create_string_buffer(need)
    args = (sk, len(sk), out, size, tmp, need)
    if fn(*args) != 1:
        raise SystemExit(f"ours rejected key {n}/{key}")
    if hashlib.sha256(out.raw).hexdigest() != REFERENCE["input_sha256"][folder.name]["expanded"]:
        raise SystemExit(f"our expanded key {folder.name} differs from inputs.json")
    timer = bind(clock, "measure_ours_sk", ct.c_uint64, P, P, S, P, S, P, S, P, P)
    jobs["ours"] = partial(timer, fn, *args, opens, closes)
    keep.append((out, tmp))
    if "braga" in libs:
        braga_job(libs["braga"], rival, n, key, logn, bsk, bpk, jobs, keep)
    if "pornin" in libs:
        pornin_job(libs["pornin"], rival, n, key, logn, sk, pk, jobs, keep)
    return jobs, keep


def braga_job(lib, rival, n, key, logn, bsk, bpk, jobs, keep):
    size = bind(lib, "braga_size", S, N)(logn)
    length = bind(lib, "braga_scratch", S, N)(logn)
    out, tmp = ct.create_string_buffer(size), ct.create_string_buffer(length)
    recovered = ct.create_string_buffer(len(bpk))
    public = bind(lib, "braga_public", I, P, S, P, S, P, S)
    if public(recovered, len(bpk), bsk, len(bsk), tmp, length) != 0 or recovered.raw != bpk:
        raise SystemExit(f"CRYPTO public key mismatch {n}/{key}")
    fn = bind(lib, "braga_expand", I, P, S, P, S, P, S)
    if fn(out, size, bsk, len(bsk), tmp, length) != 0:
        raise SystemExit(f"CRYPTO expansion failed {n}/{key}")
    jobs["braga"] = partial(rival, fn, out, size, bsk, len(bsk), tmp, length)
    keep.append((out, tmp))


def pornin_job(lib, rival, n, key, logn, sk, pk, jobs, keep):
    size = bind(lib, "pornin_size", S, N)(logn)
    out = ct.create_string_buffer(size)
    check = bind(lib, "pornin_check", I, P, S, P, S, P, S, N)
    if not check(sk, len(sk), out, size, pk, len(pk), logn):
        raise SystemExit(f"Pornin check failed {n}/{key}")
    fn = bind(lib, "pornin_expand", I, P, S, P, S, P, S)
    jobs["pornin"] = partial(rival, fn, out, size, sk, len(sk), None, 0)
    keep.append((out,))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--braga", type=Path, required=True)
    parser.add_argument("--pornin", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cpu", type=int, default=3)
    parser.add_argument("--rounds", type=int, default=128)
    parser.add_argument("--seeds", type=int, nargs="+", default=[834601, 316373, 908315, 618929, 207891])
    parser.add_argument("--profile", choices=sorted(PROFILES), default="scalar")
    parser.add_argument("--families", nargs="+", choices=FAMILIES, default=list(FAMILIES))
    parser.add_argument("--allow-dirty", action="store_true",
                        help="Allow uncommitted code and mark the results as a test run")
    args = parser.parse_args()
    families = tuple(args.families)
    if args.rounds < 1:
        parser.error("Rounds must be positive")
    if len(set(families)) != len(families):
        parser.error("Each expansion family can be selected only once")
    state = pin_source(args.allow_dirty)
    out = check_outside(args.out)
    out.mkdir(parents=True, exist_ok=True)
    if (out / "summary.json").exists():
        raise SystemExit("Choose a fresh output directory")
    compiler = shutil.which(args.cc)
    if compiler is None:
        parser.error(f"Compiler not found: {args.cc}")
    cc = str(Path(compiler).resolve())
    keys = [tuple(k) for k in REFERENCE["keys"]]
    with TemporaryDirectory(prefix="falcon-table1-expand-") as temp:
        work = Path(temp)
        ours = export_ours(work / "ours", state)
        for family in ("braga", "pornin"):
            export(getattr(args, family), PINS[family], work / family)
        paths, flags = build(work, cc, args.profile, families)
        exports = {name: checked_exports(name, path) for name, path in paths.items() if name != "clock"}
        libs = {name: ct.CDLL(str(path)) for name, path in paths.items()}
        clock = libs.pop("clock")
        os.sched_setaffinity(0, {args.cpu})
        jobs, keep = {}, []
        for n, key in keys:
            jobs[n, key], held = jobs_for(libs, clock, n, key, work)
            keep.append(held)
        rows = []
        for proc, seed in enumerate(args.seeds):
            rng = random.Random(seed)
            order = keys.copy()
            for trial in range(-6, args.rounds):
                rng.shuffle(order)
                for n, key in order:
                    names = list(families)
                    rng.shuffle(names)
                    for place, name in enumerate(names):
                        ns = jobs[n, key][name]()
                        if trial >= 0:
                            rows.append((proc, trial, n, key, place, name, ns))
            print("series", proc + 1, flush=True)
        check_unchanged(state)
        raw = out / "expansion.csv.gz"
        with gzip.open(raw, "wt", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(("series", "pass", "degree", "key", "position", "implementation", "thread_ns"))
            writer.writerows(rows)
        stats = {n: {name: dict(calls=sum(1 for r in rows if r[2] == n and r[5] == name),
                                median_us=median(r[-1] for r in rows if r[2] == n and r[5] == name) / 1000,
                                series_median_us=[median(r[-1] for r in rows if r[0] == s and r[2] == n and r[5] == name) / 1000
                                                  for s in range(len(args.seeds))])
                     for name in families} for n in (512, 1024)}
        report = dict(profile=args.profile, families=families, clock="CLOCK_THREAD_CPUTIME_ID", cpu=args.cpu,
                      flags=flags, library_exports=exports, manifest=manifest(ours, cc, state),
                      expanded_keys_match_inputs=True,
                      library_sha256={k: sha(v) for k, v in paths.items()}, keys=keys, seeds=args.seeds,
                      rounds=args.rounds, warmup_passes=6, raw_sha256=sha(raw), stats=stats)
        (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({n: {f: v["median_us"] for f, v in s.items()} for n, s in stats.items()}), flush=True)


if __name__ == "__main__":
    main()
