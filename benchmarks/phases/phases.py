"""Phase times of signing (H versus O) and key expansion (P versus O).

Implementations: H is Pornin+SamplerZAC (benchmarks/table1/pornin_samplerzac.py),
P is Pornin's expansion, O is ours, all built with the main benchmark flags
from the same pinned sources. Each implementation has three builds:
  instrumented  markers of phase_patch.py, compiled with -DFALCON_PHASES (I);
  twin          the same patched sources with empty markers (T);
  plain         the unpatched sources (U; for H the standard hybrid build).
The six builds of a measurement run in the same passes, rotated by key
position and pass. Signing: passes x keys x (4 warmups + 32 calls) per
process; expansion: passes x keys x (6 warmups + 128 calls) per process.
Every signature is verified by the driver; the instrumented and twin builds
must give the same signatures (signing) or expanded keys (expansion) as the
plain build, or the run stops.

Pre-registered report (see README.md): thread CPU clock only. Signing rows
S0, S1, S2, W = S3 + S4 + S5, S6, S7; S4 and S5 are not reported
separately. Expansion rows E0, E1, E2, E3. Phase times are aggregated by
per-call arithmetic means over the instrumented calls, so the rows add up:
for each implementation and degree, the mean of each row, A = sum of the
row means (= mean of the per-call sums), I, T and U = means of the outer
time of the instrumented, twin and plain builds, I - A, I - U,
100 (I - U) / U and T - U, and the attempts per call. Between the
implementations, the difference of each row mean (H - O or P - O) with a
95% interval from resampling whole passes (2,000 resamples, fixed seed).
Medians of the same quantities are reported as auxiliary values. The
headline signing gains are the uninstrumented medians of the main benchmark.
"""
import argparse
import csv
import gzip
import hashlib
import json
import os
import random
import shutil
import subprocess
import sys
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "table1"))
from comparators import (INPUTS as REFERENCE, PINS, PORNIN_UNITS, check_outside, check_unchanged, export,  # noqa: E402
                         export_ours, manifest, pin_source, run_logged, sha)
from measure import EXE_LDFLAGS, PROFILES, check_executable, library_objects, objects  # noqa: E402
import phase_patch  # noqa: E402
import pornin_samplerzac  # noqa: E402

VARIANTS = ("instrumented", "twin", "plain")
IMPLS = {"sign": ("hybrid", "ours"), "expand": ("pornin", "ours")}
ROWS = {"sign": (("S0", [0]), ("S1", [1]), ("S2", [2]), ("W", [3]), ("S6", [6]), ("S7", [7])),
        "expand": (("E0", [0]), ("E1", [1]), ("E2", [2]), ("E3", [3]))}
SIG_BYTES = {512: 666, 1024: 1280}
RESAMPLES = 2000
SEED = 20261207


def build_ours(work, cc, name, profile):
    """Link each driver directly with the objects of the corresponding build."""
    common, off, simd = PROFILES[name]
    plain_src = work / "ours/implementation/c"
    phase_src = work / "ours_phase/c"
    shutil.copytree(plain_src, phase_src)
    patched = phase_patch.apply(phase_src, phase_patch.OURS)
    exes, archives = {}, {}
    for variant, src, extra in (("plain", plain_src, []), ("twin", phase_src, ["-I", str(HERE)]),
                                ("instrumented", phase_src, ["-DFALCON_PHASES", "-I", str(HERE)])):
        build_dir = profile / f"ours_{variant}"
        run_logged(["make", "-j4", "-C", src, "CC=" + cc, "SIMD=" + simd, "BUILD=" + str(build_dir),
                    "SAMPLER=shared", "SCALAR_DECODER=0",
                    "CFLAGS=" + " ".join(common + extra), str(build_dir / "libfalcon_q64.a")])
        archives[variant] = build_dir / "libfalcon_q64.a"
        objs = library_objects(build_dir)
        inc = ["-include", src / "src/platform.h", "-I", src / "src", "-I", src / "vendor/c-fn-dsa",
               "-I", src / "include", "-I", HERE]
        dflags = common + off + (["-DFALCON_PHASES"] if variant == "instrumented" else [])
        for kind, driver in (("sign", "phase_sign.c"), ("expand", "phase_expand.c")):
            exe = profile / f"{kind}_ours_{variant}"
            run_logged([cc, *dflags, *inc, HERE / driver, *objs, *EXE_LDFLAGS, "-o", exe])
            exes[kind, "ours", variant] = exe
    return exes, dict(ours_patched_sha256=patched, ours_archive_sha256={k: sha(v) for k, v in archives.items()})


def build_pornin(work, cc, name, profile, pornin_repo, leaf):
    """H (signing) and P (expansion): plain, twin and instrumented builds."""
    common, off, _ = PROFILES[name]
    ours_src = work / "ours/implementation/c/src"
    exes, record = {}, {}
    for impl in ("hybrid", "pornin"):
        trees = {}
        for kind in ("plain", "phase"):
            tree = export(pornin_repo, PINS["pornin"], work / f"{impl}_{kind}")
            if impl == "hybrid":
                pornin_samplerzac.apply(tree)
            if kind == "phase":
                record[f"{impl}_patched_sha256"] = phase_patch.apply(tree, phase_patch.PORNIN)
            trees[kind] = tree
        for variant in VARIANTS:
            tree = trees["plain" if variant == "plain" else "phase"]
            flags = common + off + ["-include", "immintrin.h", "-I", str(tree)]
            if impl == "hybrid":
                flags += ["-I", str(ours_src)]
            if variant != "plain":
                flags += ["-I", str(HERE)] + (["-DFALCON_PHASES"] if variant == "instrumented" else [])
            objs = objects(cc, PORNIN_UNITS, tree, flags, profile / f"{impl}_{variant}_objects")
            kind, driver = ("sign", "phase_sign.c") if impl == "hybrid" else ("expand", "phase_expand.c")
            exe = profile / f"{kind}_{impl}_{variant}"
            extra = [leaf] if impl == "hybrid" else []
            run_logged([cc, *flags, "-I", HERE, "-DPORNIN", HERE / driver, *objs, *extra, *EXE_LDFLAGS, "-o", exe])
            exes[kind, impl, variant] = exe
    return exes, record


def mean(values):
    return sum(values) / len(values)


def bootstrap(times_a, times_b, passes, rng, stat):
    """95% interval of stat(a) - stat(b) in us, resampling whole passes."""
    diffs = []
    for _ in range(RESAMPLES):
        sample = [rng.choice(passes) for _ in passes]
        a = stat([t for p in sample for t in times_a[p]])
        b = stat([t for p in sample for t in times_b[p]])
        diffs.append((a - b) / 1000)
    diffs.sort()
    return [diffs[int(0.025 * RESAMPLES)], diffs[int(0.975 * RESAMPLES) - 1]]


def summarize(kind, rows, passes):
    """Row means (primary) and medians (auxiliary), overheads and the
    implementation differences."""
    stats = {}
    impls = IMPLS[kind]
    for n in (512, 1024):
        stats[n] = {}
        per = {}
        for impl in impls:
            sel = {v: [r for r in rows if r["degree"] == n and r["impl"] == impl and r["variant"] == v] for v in VARIANTS}
            outer = {v: [r["outer"] for r in sel[v]] for v in VARIANTS}
            inst = sel["instrumented"]
            if kind == "sign" and any(r["phases"][4] or r["phases"][5] for r in inst):
                raise SystemExit("phases 4 and 5 must stay empty")
            per[impl] = {}
            rows_mean, rows_median = {}, {}
            for label, idx in ROWS[kind]:
                values = [sum(r["phases"][i] for i in idx) for r in inst]
                rows_mean[label] = mean(values) / 1000
                rows_median[label] = median(values) / 1000
                per[impl][label] = {p: [sum(r["phases"][i] for i in idx) for r in inst if r["pass"] == p] for p in passes}
            sums = [sum(r["phases"]) for r in inst]
            I, T, U = (mean(outer[v]) / 1000 for v in ("instrumented", "twin", "plain"))
            A = sum(rows_mean.values())
            Im, Tm, Um = (median(outer[v]) / 1000 for v in ("instrumented", "twin", "plain"))
            stats[n][impl] = dict(
                calls={v: len(outer[v]) for v in VARIANTS},
                mean=dict(rows_us=rows_mean, A_us=A, I_us=I, T_us=T, U_us=U, I_minus_A_us=I - A,
                          I_minus_U_us=I - U, I_minus_U_percent=100 * (I - U) / U, T_minus_U_us=T - U),
                median=dict(rows_us=rows_median, sum_of_row_medians_us=sum(rows_median.values()),
                            A_us=median(sums) / 1000, I_minus_A_us=median(r["outer"] - s for r, s in zip(inst, sums)) / 1000,
                            I_us=Im, T_us=Tm, U_us=Um, I_minus_U_us=Im - Um, T_minus_U_us=Tm - Um),
                attempts_per_call=mean([r["attempts"] for r in inst]) if kind == "sign" else None)
        a, b = impls
        rng = random.Random(SEED + n)
        stats[n][f"{a}_minus_{b}"] = {label: dict(
            mean_us=stats[n][a]["mean"]["rows_us"][label] - stats[n][b]["mean"]["rows_us"][label],
            mean_ci95_us=bootstrap(per[a][label], per[b][label], passes, rng, mean),
            median_us=stats[n][a]["median"]["rows_us"][label] - stats[n][b]["median"]["rows_us"][label])
            for label, _ in ROWS[kind]}
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--pornin", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cpu", type=int, default=3)
    parser.add_argument("--profile", choices=sorted(PROFILES), default="scalar")
    parser.add_argument("--sign-passes", type=int, default=20)
    parser.add_argument("--sign-rounds", type=int, default=32)
    parser.add_argument("--expand-passes", type=int, default=5)
    parser.add_argument("--expand-rounds", type=int, default=128)
    parser.add_argument("--seed", type=int, default=20261205)
    parser.add_argument("--allow-dirty", action="store_true",
                        help="Allow uncommitted code (test runs only; results are not recorded)")
    args = parser.parse_args()
    state = pin_source(args.allow_dirty)
    out = check_outside(args.out)
    out.mkdir(parents=True, exist_ok=True)
    if (out / "summary.json").exists():
        raise SystemExit("Choose a fresh output directory")
    cc = str(Path(shutil.which(args.cc)).resolve())
    keys = [tuple(k) for k in REFERENCE["keys"]]
    with TemporaryDirectory(prefix="falcon-phases-") as temp:
        work = Path(temp)
        ours = export_ours(work / "ours", state)
        profile = work / args.profile
        profile.mkdir()
        exes, record = build_ours(work, cc, args.profile, profile)
        leaf = profile / "ours_plain/direct_leaf_group.o"
        more, record2 = build_pornin(work, cc, args.profile, profile, args.pornin, leaf)
        exes.update(more)
        needed = {"|".join(k): check_executable(v) for k, v in exes.items()}
        record.update(record2, leaf_object_sha256=sha(leaf))
        keydir = ours / "implementation/keys"
        os.sched_setaffinity(0, {args.cpu})
        # Marker cost on the same CPU as the measurement.
        calibration = float(subprocess.check_output([str(exes["sign", "ours", "instrumented"]), "calibrate"], text=True))
        results = {}
        for kind in ("sign", "expand"):
            arms = [(impl, v) for impl in IMPLS[kind] for v in VARIANTS]
            npasses = args.sign_passes if kind == "sign" else args.expand_passes
            rounds = args.sign_rounds if kind == "sign" else args.expand_rounds
            rows, outputs = [], {}
            for trial in range(npasses):
                order = keys.copy()
                random.Random(args.seed + 1000 * (kind == "expand") + trial).shuffle(order)
                for pos, (n, k) in enumerate(order):
                    shift = (pos + trial) % len(arms)
                    sk = keydir / f"case_{n}_{k:02}/key_{n}.bin"
                    pk = keydir / f"case_{n}_{k:02}/public_{n}.bin"
                    for place, (impl, variant) in enumerate(arms[shift:] + arms[:shift]):
                        stream = work / "stream.bin"
                        logn = str(n.bit_length() - 1)
                        if kind == "sign":
                            cmd = [exes[kind, impl, variant], logn, k, trial * rounds, rounds, sk, pk, stream]
                        else:
                            cmd = [exes[kind, impl, variant], logn, 6, rounds, sk, stream]
                        lines = subprocess.check_output(list(map(str, cmd)), text=True).splitlines()
                        if len(lines) != rounds:
                            raise SystemExit("Incomplete sample")
                        outputs[trial, n, k, impl, variant] = hashlib.sha256(stream.read_bytes()).hexdigest()
                        for line in lines:
                            v = list(map(int, line.split(",")))
                            if kind == "sign":
                                counter, outer, attempts, phases = v[0], v[1], v[2], v[3:]
                            else:
                                counter, outer, attempts, phases = v[0], v[1], None, v[2:]
                            rows.append(dict(pass_=trial, degree=n, key=k, position=place, impl=impl,
                                             variant=variant, counter=counter, outer=outer, attempts=attempts,
                                             phases=phases))
                print(kind, "pass", trial + 1, flush=True)
            for (trial, n, k, impl, variant), digest in outputs.items():
                if digest != outputs[trial, n, k, impl, "plain"]:
                    raise SystemExit(f"{kind}: the {variant} build of {impl} differs from the plain build")
            if kind == "expand":
                for (trial, n, k, impl, variant), digest in outputs.items():
                    if impl == "ours" and digest != REFERENCE["input_sha256"][f"case_{n}_{k:02}"]["expanded"]:
                        raise SystemExit("our expanded key differs from inputs.json")
            for r in rows:
                r["pass"] = r.pop("pass_")
            raw = out / f"phases_{kind}.csv.gz"
            width = 8 if kind == "sign" else 4
            with gzip.open(raw, "wt", newline="") as f:
                writer = csv.writer(f)
                writer.writerow(["pass", "degree", "key", "position", "impl", "variant", "counter", "outer_ns",
                                 "attempts", *[f"p{i}_ns" for i in range(width)]])
                for r in rows:
                    writer.writerow([r["pass"], r["degree"], r["key"], r["position"], r["impl"], r["variant"],
                                     r["counter"], r["outer"], "" if r["attempts"] is None else r["attempts"], *r["phases"]])
            results[kind] = dict(passes=npasses, rounds=rounds, raw_sha256=sha(raw),
                                 output_sha256={"|".join(map(str, t)): d for t, d in sorted(outputs.items())},
                                 stats=summarize(kind, rows, list(range(npasses))))
        check_unchanged(state)
        report = dict(profile=args.profile, clock="CLOCK_THREAD_CPUTIME_ID", cpu=args.cpu,
                      marker_ns=calibration, keys=keys, seed=args.seed,
                      exe_ldflags=EXE_LDFLAGS, exe_needed=needed,
                      rows={k: [label for label, _ in v] for k, v in ROWS.items()},
                      manifest=manifest(ours, cc, state, dict(build=record)),
                      exe_sha256={"|".join(k): sha(v) for k, v in exes.items()}, results=results)
        (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
        for kind in ("sign", "expand"):
            for n, s in results[kind]["stats"].items():
                for impl in IMPLS[kind]:
                    r = s[impl]["mean"]
                    print(f"{kind} n={n} {impl} (means): U {r['U_us']:.2f} I {r['I_us']:.2f} A {r['A_us']:.2f} us, "
                          f"I-U {r['I_minus_U_us']:+.2f}, I-A {r['I_minus_A_us']:+.2f}; " +
                          ", ".join(f"{k} {v:.2f}" for k, v in r["rows_us"].items()))


if __name__ == "__main__":
    main()
