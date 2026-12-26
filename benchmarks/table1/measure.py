"""Signing times for our C signer, the two published fixed-point C
signers, Pornin+SamplerZAC and, in the AVX2 profile, our decoder control.

Signers (families):
  pornin               Pornin's c-fn-dsa-fx32.64 at the pinned revision (P).
  hybrid               Pornin+SamplerZAC (H): Pornin's signer whose expanded-key
                       leaf calls our SamplerZAC (pornin_samplerzac.py), linked
                       with the leaf object of our library build.
  ours                 implementation/c of this repository (O).
  braga                De Almeida Braga et al., fixed-point mode 2.
  ours_scalar_decoder  AVX2 profile only: our library built with
                       SCALAR_DECODER=1 (the scalar descriptor decoder instead
                       of our AVX2 decoder). Its signatures must match `ours`.

Every signer runs the driver benchmarks/sign_only.c, which times each public
signing call, verifies each signature after the clock and writes it to a
transcript. Build profiles: portable (`scalar`: -march=x86-64 without
auto-vectorization or explicit SIMD paths) and AVX2 (`avx2`: -march=x86-64-v3
with auto-vectorization and every hand-written SSE2/AVX2 path of each code
base). In each pass, the signers run in the same process order for each key,
rotated by key position and pass.
"""
import argparse
import csv
import ctypes
import gzip
import hashlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from comparators import (BRAGA_KEYGEN, BRAGA_NTRU, BRAGA_UNITS, INPUTS as REFERENCE, PINS, PORNIN_UNITS,  # noqa: E402
                         archive_member, check_outside, check_unchanged, export, export_ours, manifest, pin_source,
                         run_logged, sha)
from keys import convert  # noqa: E402
import hybrid_check  # noqa: E402
import pornin_samplerzac  # noqa: E402

OFF = [f"-DFNDSA_{s}=0" for s in
       ("SSE2", "AVX2", "NEON", "NEON_SHA3", "UNALIGNED_16", "UNALIGNED_64")]
FAMILIES = ("pornin", "hybrid", "ours", "braga", "ours_scalar_decoder")
# The rows each profile must have (verify.py checks them).
REQUIRED = {"scalar": ("pornin", "hybrid", "ours", "braga"),
            "avx2": ("pornin", "hybrid", "ours", "braga", "ours_scalar_decoder")}
BASE = ["-O3", "-DNDEBUG", "-std=gnu11", "-fno-strict-aliasing", "-fPIC", "-mtune=generic",
        "-ffunction-sections", "-fdata-sections"]
EXE_LDFLAGS = ["-Wl,--gc-sections", "-lm"]
COMMON = BASE + ["-march=x86-64", "-fno-vectorize", "-fno-slp-vectorize"]
# portable (`scalar`): no vectorization of any kind. AVX2 (`avx2`): x86-64-v3 with
# auto-vectorization and every hand-written SSE2/AVX2 path each implementation has.
PROFILES = {"scalar": (COMMON, OFF, "0"), "avx2": (BASE + ["-march=x86-64-v3"], [], "auto")}
BRAGA_FLAGS = ["-DFALCON_FPR_MODE=2", "-DFALCON_AVX2=0", "-DNTRUGEN_AVX2=0"]
SIG_BYTES = {512: 666, 1024: 1280}


def objects(cc, units, source, flags, output):
    output.mkdir()
    def compile_unit(unit):
        obj = output / (unit + ".o")
        run_logged([cc, *flags, "-c", source / (unit + ".c"), "-o", obj])
        return obj
    with ThreadPoolExecutor(max_workers=4) as pool:
        return list(pool.map(compile_unit, units))


def make_ours(work, cc, name, build_dir, scalar_decoder, record, *, sampler="shared"):
    """Our library and self-test with the profile flags."""
    common, _, simd = PROFILES[name]
    src = work / "ours/implementation/c"
    argv = ["make", "-j4", "-C", src, "CC=" + cc, "SIMD=" + simd, "BUILD=" + str(build_dir),
            f"SAMPLER={sampler}", f"SCALAR_DECODER={int(scalar_decoder)}",
            "CFLAGS=" + " ".join(common), "KEYS=" + str(work / "ours/implementation/keys")]
    run_logged(argv + ["all"])
    test = run_logged(argv + ["test"])
    record.setdefault("self_test", {})[build_dir.name] = next(
        line for line in test.splitlines() if line.startswith("self-test passed:"))


def library_objects(build_dir):
    """Use the Makefile's object list in archive order, without linking the shared library."""
    members = subprocess.check_output(["ar", "t", build_dir / "libfalcon_q64.a"], text=True)
    return [build_dir / name for name in members.splitlines()]


def check_dependencies(name, needed):
    if any(re.search(r"falcon|fn-?dsa|braga|pornin|hybrid", lib, re.I) for lib in needed):
        raise ValueError(f"{name}: unexpected shared implementation in {needed}")


def check_executable(path):
    """Record ELF dependencies and reject a shared implementation in a timed driver."""
    dynamic = subprocess.check_output(["readelf", "-dW", path], text=True, env={**os.environ, "LC_ALL": "C"})
    needed = sorted(re.findall(r"\(NEEDED\).*?\[([^]]+)\]", dynamic))
    check_dependencies(path.name, needed)
    return needed


def conditional_jumps(obj, function):
    """Conditional jumps in one function of an object file, for the record."""
    text = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", str(obj)], text=True)
    body, inside = [], False
    for line in text.splitlines():
        if line.endswith(f"<{function}>:"):
            inside = True
        elif inside and not line.strip():
            break
        elif inside:
            body.append(line)
    jumps = [l.split("\t", 1)[-1].strip() for l in body if re.search(r"\tj(?!mp)[a-z]+\s", l)]
    return dict(instructions=len(body), conditional_jumps=len(jumps), jumps=jumps)


def hybrid_diagnostics(cc, work, profile, hflags, leaf, p_objs, pflags, keys, rounds, pornin_repo):
    """Non-timed checks of H. A separate diagnostic tree (the H patch plus the
    hooks of pornin_samplerzac.apply_diagnostics) is built with hybrid_diag.c;
    hybrid_check.py recomputes the hedge, the SHAKE stream and every pair
    independently. The unmodified Pornin build of the same program gives the
    expanded-key comparison and verifies its own signatures."""
    h = work / "hybrid"
    src = work / "ours/implementation/c/src"
    diag = work / "ours/benchmarks/table1/hybrid_diag.c"
    dtree = export(pornin_repo, PINS["pornin"], profile / "hybrid_diag_tree")
    pornin_samplerzac.apply(dtree)
    patched = pornin_samplerzac.apply_diagnostics(dtree)
    dflags = [str(dtree) if x == str(h) else x for x in hflags] + ["-DHYBRID_DIAG"]
    d_objs = objects(cc, PORNIN_UNITS, dtree, dflags, profile / "hybrid_diag_objects")
    run_logged([cc, *dflags, "-DHYBRID", diag, *d_objs, leaf, *EXE_LDFLAGS, "-o", profile / "hybrid_diag"])
    run_logged([cc, *pflags, "-I", src, diag, *p_objs, *EXE_LDFLAGS, "-o", profile / "pornin_diag"])
    targets = [f"{n}:{k}" for n, k in keys]
    keydir = work / "ours/implementation/keys"

    def run(exe, count, tag, reject):
        stream, trace = profile / f"{tag}.bin", profile / f"{tag}.trace"
        out = subprocess.check_output([str(profile / exe), "run", str(keydir), str(count), str(stream), str(trace),
                                       str(reject), *targets], text=True)
        return [json.loads(line) for line in out.splitlines()], stream, trace

    reports, h_stream, h_trace = run("hybrid_diag", rounds, "hybrid_diag", 0)
    p_reports, p_stream, _ = run("pornin_diag", rounds, "pornin_diag", 0)
    same_keys, at = True, 0
    a, b = h_stream.read_bytes(), p_stream.read_bytes()
    for n, k in keys:
        size = (3 * (n.bit_length() - 1) + 25) * n + 105
        same_keys &= a[at:at + size] == b[at:at + size]
        at += size + rounds * SIG_BYTES[n]
    for r in reports:
        if r["verified"] != rounds or not r["schedule_ok"] or r["widths"]["outside"] or r["projected"] \
                or not -32768 <= r["z"][0] <= r["z"][1] <= 32767:
            raise SystemExit(f"Pornin+SamplerZAC diagnostics failed: {r}")
    if any(r["verified"] != rounds for r in p_reports):
        raise SystemExit("Pornin's diagnostic signatures failed verification")
    if not same_keys:
        raise SystemExit("the Pornin+SamplerZAC patch changed Pornin's expanded keys")
    trace = hybrid_check.check_trace(h_trace, h_stream, keydir, keys, rounds, False)
    _, f_stream, f_trace = run("hybrid_diag", 2, "hybrid_forced", 1)
    forced = hybrid_check.check_trace(f_trace, f_stream, keydir, keys, 2, True)
    cases = profile / "hybrid_cases.txt"
    expected = hybrid_check.make_cases(cases)
    subprocess.run([str(profile / "hybrid_diag"), "synth", str(cases), str(profile / "hybrid_cases.out")], check=True)
    synthetic = hybrid_check.check_cases(expected, profile / "hybrid_cases.out")
    machine = {name: conditional_jumps(profile / obj / "sign_sampler.o", "x_ffsamp_expkey_fft_deepest")
               for name, obj in (("hybrid", "hybrid_objects"), ("pornin", "pornin_objects"))}
    return dict(rounds=rounds, keys=reports, expanded_keys_equal_to_pornin=same_keys,
                pornin_verified=sum(r["verified"] for r in p_reports), diagnostic_tree_sha256=patched,
                trace=trace, forced_rejection=forced, synthetic=synthetic,
                deepest_leaf_function=machine)


def build(work, cc, name, families, diag_rounds, keys, pornin_repo):
    common, off, _ = PROFILES[name]
    profile = work / name
    profile.mkdir()
    src = work / "ours/implementation/c"
    driver = work / "ours/benchmarks/sign_only.c"
    record, exes, libs = {}, {}, {}
    build_dir = profile / "our_objects"
    make_ours(work, cc, name, build_dir, False, record)
    # ctypes uses the .so only to prepare and check expanded inputs before timing.
    our_flags = common + off
    inc = ["-include", src / "src/platform.h", "-I", src / "src", "-I", src / "vendor/c-fn-dsa"]
    run_logged([cc, *our_flags, *inc, driver, *library_objects(build_dir), *EXE_LDFLAGS,
                "-o", profile / "ours"])
    exes["ours"], libs["ours"] = profile / "ours", build_dir / "libfalcon_q64.so"
    flags = dict(ours=our_flags)
    if "ours_scalar_decoder" in families:
        sd_dir = profile / "our_objects_scalar_decoder"
        make_ours(work, cc, name, sd_dir, True, record)
        run_logged([cc, *our_flags, *inc, driver, *library_objects(sd_dir), *EXE_LDFLAGS,
                    "-o", profile / "ours_scalar_decoder"])
        exes["ours_scalar_decoder"], libs["ours_scalar_decoder"] = profile / "ours_scalar_decoder", sd_dir / "libfalcon_q64.so"
        flags["ours_scalar_decoder"] = our_flags + ["-DFALCON_SCALAR_DECODER"]
    p = work / "pornin"
    pflags = common + off + ["-include", "immintrin.h", "-I", str(p)]
    p_objs = objects(cc, PORNIN_UNITS, p, pflags, profile / "pornin_objects")
    run_logged([cc, *pflags, "-DPORNIN", driver, *p_objs, *EXE_LDFLAGS, "-o", profile / "pornin"])
    exes["pornin"], flags["pornin"] = profile / "pornin", pflags[:-2]
    if "hybrid" in families:
        h = export(pornin_repo, PINS["pornin"], work / "hybrid")
        record["hybrid_patch"] = pornin_samplerzac.apply(h)
        hflags = common + off + ["-include", "immintrin.h", "-I", str(h), "-I", str(src / "src")]
        h_objs = objects(cc, PORNIN_UNITS, h, hflags, profile / "hybrid_objects")
        # The leaf object our library build produced, also extracted from the archive.
        leaf = build_dir / "direct_leaf_group.o"
        member = archive_member(build_dir / "libfalcon_q64.a", "direct_leaf_group.o", profile / "leaf_from_archive.o")
        if sha(leaf) != sha(member):
            raise SystemExit("the leaf object differs from the one in our library")
        record["hybrid_leaf_object_sha256"] = sha(leaf)
        run_logged([cc, *hflags, "-DPORNIN", driver, *h_objs, leaf, *EXE_LDFLAGS, "-o", profile / "hybrid"])
        exes["hybrid"], flags["hybrid"] = profile / "hybrid", hflags[:-4] + ["-I", "<ours>/implementation/c/src"]
        record["hybrid_diagnostics"] = hybrid_diagnostics(cc, work, profile, hflags, leaf, p_objs, pflags,
                                                          keys, diag_rounds, pornin_repo)
    if "braga" in families:
        b = work / "braga"
        bflags = common + BRAGA_FLAGS
        binc = [str(i) for d in (b, b / "ntrugen/src", b / "keygen_ref") for i in ("-I", d)]
        bobjs = objects(cc, BRAGA_UNITS, b, bflags + binc, profile / "braga_objects")
        for label, subdir, units, incl in (("ntru", "ntrugen/src", BRAGA_NTRU, binc),
                                           ("kg", "keygen_ref", BRAGA_KEYGEN, ["-I", str(b / "keygen_ref")])):
            members = objects(cc, units, b / subdir, bflags + incl, profile / label)
            archive = profile / (label + ".a")
            run_logged(["ar", "rcs", archive, *members])
            bobjs.append(archive)
        run_logged([cc, *bflags, "-DBRAGA", "-I", b, driver, *bobjs, *EXE_LDFLAGS, "-o", profile / "braga"])
        exes["braga"], flags["braga"] = profile / "braga", bflags
    return exes, libs, flags, record


def expand(lib, secret, n):
    """Our key expansion through the library."""
    dll = ctypes.CDLL(str(lib))
    fun = dll.falcon_prepare_q64
    p, s = ctypes.c_void_p, ctypes.c_size_t
    fun.argtypes, fun.restype = [p, s, p, s], ctypes.c_int
    length = 105 + 14*n + 8*(n + (n.bit_length()-2)*n//4)
    expanded = ctypes.create_string_buffer(length)
    if fun(secret, len(secret), expanded, length) != 1:
        raise SystemExit("Key expansion failed")
    return expanded.raw


def run(args):
    state = pin_source(args.allow_dirty)
    out = check_outside(args.out)
    out.mkdir(parents=True, exist_ok=True)
    if any((out / f).exists() for f in ("summary.json", "signatures.csv.gz")):
        raise SystemExit("Choose a fresh output directory")
    compiler = shutil.which(args.cc)
    if compiler is None:
        raise SystemExit(f"Compiler not found: {args.cc}")
    cc = str(Path(compiler).resolve())
    keys = [tuple(k) for k in REFERENCE["keys"]]
    families = tuple(args.families)
    if min(args.passes, args.rounds, args.diagnostic_rounds) < 1:
        raise SystemExit("Passes, rounds and diagnostic rounds must be positive")
    if len(set(families)) != len(families):
        raise SystemExit("Each signing family can be selected only once")
    if "ours_scalar_decoder" in families and "ours" not in families:
        raise SystemExit("The decoder control requires the ours signer")
    if args.profile == "scalar" and "ours_scalar_decoder" in families:
        raise SystemExit("ours_scalar_decoder is a control of the AVX2 profile")
    with TemporaryDirectory(prefix="falcon-table1-sign-") as temp:
        work = Path(temp)
        ours = export_ours(work / "ours", state)
        driver = ours / "benchmarks/sign_only.c"
        if sha(driver) != REFERENCE["driver_sha256"]["sign_only.c"]:
            raise SystemExit("Unexpected signing driver")
        for family in ("braga", "pornin"):
            export(getattr(args, family), PINS[family], work / family)
        exes, libs, flags, build_record = build(work, cc, args.profile, families, args.diagnostic_rounds, keys,
                                                args.pornin)
        needed = {name: check_executable(path) for name, path in exes.items()}
        inputs, paths = {}, {}
        for n, k in keys:
            keydir = ours / "implementation/keys" / f"case_{n}_{k:02}"
            sk, pk = (keydir / f"{kind}_{n}.bin" for kind in ("key", "public"))
            payload = work / (keydir.name + "_expanded.bin")
            payload.write_bytes(expand(libs["ours"], sk.read_bytes(), n))
            if "ours_scalar_decoder" in libs and expand(libs["ours_scalar_decoder"], sk.read_bytes(), n) != payload.read_bytes():
                raise SystemExit(f"the decoder control expands {keydir.name} differently")
            braga = convert(n, k, work, sk.read_bytes(), pk.read_bytes())
            paths[n, k] = dict(ours=(payload, pk), ours_scalar_decoder=(payload, pk), pornin=(sk, pk),
                               hybrid=(sk, pk), braga=braga)
            inputs[keydir.name] = dict(expanded=sha(payload), key=sha(sk), public=sha(pk),
                                       braga_encodings=list(map(sha, braga)))
            if inputs[keydir.name] != REFERENCE["input_sha256"][keydir.name]:
                raise SystemExit(f"key inputs of {keydir.name} differ from inputs.json")
        os.sched_setaffinity(0, {args.cpu})
        rows, transcripts, warmups = [], {}, 0
        previous = ""
        for trial in range(args.passes):
            order = keys.copy()
            random.Random(args.seed + trial).shuffle(order)
            for pos, (n, k) in enumerate(order):
                shift = (pos + trial) % len(families)
                for place, family in enumerate(families[shift:] + families[:shift]):
                    stream = work / "transcript.bin"
                    cmd = [exes[family], str(n.bit_length()-1), str(k), str(trial*args.rounds), str(args.rounds),
                           *paths[n, k][family], stream]
                    sample = subprocess.check_output(list(map(str, cmd)), text=True)
                    timings = [tuple(map(int, line.split(","))) for line in sample.splitlines()]
                    data = stream.read_bytes()
                    size = SIG_BYTES[n]
                    if [i for i, _ in timings] != list(range(trial*args.rounds+4, (trial+1)*args.rounds+4)) \
                            or any(ns <= 0 for _, ns in timings) or len(data) != (args.rounds + 4) * size:
                        raise SystemExit("Incomplete sample")
                    sigs = [hashlib.sha256(data[i*size:(i+1)*size]).hexdigest() for i in range(args.rounds + 4)]
                    transcripts[trial, n, k, family] = sigs
                    warmups += 4
                    rows.extend((trial, n, k, place, previous, family, i, ns, sigs[j + 4])
                                for j, (i, ns) in enumerate(timings))
                    previous = family
            print("pass", trial+1, flush=True)
        identical = None
        if "ours_scalar_decoder" in families:
            identical = sum(transcripts[t[:3] + ("ours",)] == s for t, s in transcripts.items()
                            if t[3] == "ours_scalar_decoder")
            if identical != args.passes * len(keys):
                raise SystemExit("the decoder control produced different signatures")
        check_unchanged(state)
        raw = out / "signatures.csv.gz"
        with gzip.open(raw, "wt", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(("pass", "degree", "key", "position", "previous", "signer", "counter", "thread_ns",
                             "signature_sha256"))
            writer.writerows(rows)
        stats = {}
        for n in (512, 1024):
            stats[n] = {}
            for family in families:
                group = [r for r in rows if r[1] == n and r[5] == family]
                passes = [median(r[7] for r in group if r[0] == i)/1000 for i in range(args.passes)]
                stats[n][family] = dict(calls=len(group), median_us=median(r[7] for r in group)/1000,
                                        median_of_pass_medians_us=median(passes), pass_median_us=passes)
        digests = {family: hashlib.sha256("".join(
            f"{t[0]} {t[1]} {t[2]} {i} {s}\n" for t in sorted(transcripts) if t[3] == family
            for i, s in enumerate(transcripts[t])).encode()).hexdigest() for family in families}
        report = dict(profile=args.profile, families=families, clock="CLOCK_THREAD_CPUTIME_ID", cpu=args.cpu,
                      flags=flags, exe_ldflags=EXE_LDFLAGS, exe_needed=needed,
                      manifest=manifest(ours, cc, state, dict(build=build_record)),
                      driver_sha256=sha(driver), keys=keys, seed=args.seed, passes=args.passes, rounds=args.rounds,
                      warmups=4, verified_timed=len(rows), verified_warmups=warmups,
                      decoder_control_identical_calls=identical, transcript_sha256=digests,
                      library_sha256={k: sha(v) for k, v in libs.items()},
                      exe_sha256={k: sha(v) for k, v in exes.items()},
                      input_sha256=inputs, raw_sha256=sha(raw), stats=stats)
        (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({n: {f: v["median_us"] for f, v in s.items()} for n, s in stats.items()}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--braga", type=Path, required=True)
    parser.add_argument("--pornin", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cpu", type=int, default=3)
    parser.add_argument("--passes", type=int, default=20)
    parser.add_argument("--rounds", type=int, default=32)
    parser.add_argument("--seed", type=int, default=20261205)
    parser.add_argument("--diagnostic-rounds", type=int, default=40,
                        help="Signatures per key in the non-timed Pornin+SamplerZAC diagnostics")
    parser.add_argument("--profile", choices=sorted(PROFILES), default="scalar")
    parser.add_argument("--families", nargs="+", choices=FAMILIES, default=None)
    parser.add_argument("--allow-dirty", action="store_true",
                        help="Allow uncommitted code and mark the results as a test run")
    parsed = parser.parse_args()
    if parsed.families is None:
        parsed.families = list(REQUIRED[parsed.profile])
    run(parsed)
