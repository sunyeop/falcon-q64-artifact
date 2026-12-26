"""Compare the expanded-key signers with one driver, timer and verification schedule."""
import argparse
import csv
import gzip
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "table1"))
import comparators as co
import measure as table

FAMILIES = ("pornin", "c_shared", "rust_shared", "c_independent80", "rust_independent80")
ROUNDS = 32
WARMUP = 4
SEED = 20261205


def build_rust(ours, profile, sampler, out):
    """Compile the standard Rust crate and the driver adapter separately."""
    target = "x86-64" if profile == "scalar" else "x86-64-v3"
    rust = ["rustc", "--edition=2021", "-Dwarnings", "-Copt-level=3", "-Ctarget-cpu=" + target]
    if profile == "scalar":
        rust += ["-Cno-vectorize-loops", "-Cno-vectorize-slp"]
    cfg = ['--cfg', 'feature="independent80"'] if sampler == "independent80" else []
    crate = out / "libfalcon_scalar.rlib"
    bridge = out / "libbench.a"
    co.run_logged([*rust, *cfg, "--crate-name=falcon_scalar", "--crate-type=rlib",
                   ours / "implementation/rust/src/lib.rs", "-o", crate])
    co.run_logged([*rust, "--crate-type=staticlib", "--extern", f"falcon_scalar={crate}",
                   ours / "benchmarks/paired/rust_driver.rs", "-o", bridge])
    return bridge


def build(work, cc, profile, upstream):
    ours = work / "ours"
    src = ours / "implementation/c"
    driver = ours / "benchmarks/sign_only.c"
    exes, libs, _, record = table.build(work, cc, profile, ("pornin", "ours"), 0, co.KEYS, upstream)
    exes["c_shared"] = exes.pop("ours")
    common, off, _ = table.PROFILES[profile]
    flags = [cc, *common, *off, "-include", src / "src/platform.h", "-I", src / "src",
             "-I", src / "vendor/c-fn-dsa"]
    base = work / profile
    independent = base / "independent_objects"
    table.make_ours(work, cc, profile, independent, False, record, sampler="independent80")
    exes["c_independent80"] = base / "c_independent80"
    co.run_logged([*flags, driver, *table.library_objects(independent), *table.EXE_LDFLAGS,
                   "-o", exes["c_independent80"]])
    for sampler, obj in (("shared", base / "our_objects"), ("independent80", independent)):
        bridge = build_rust(ours, profile, sampler, obj)
        name = "rust_" + sampler
        exes[name] = base / name
        # Keep the same verifier and C driver. Replace only the three signing entry points.
        verifier = [o for o in table.library_objects(obj) if o.name.startswith("vendor_")]
        co.run_logged([*flags, "-Dfalcon_signing_key_new=bench_open", "-Dfalcon_sign_tmp=bench_sign",
                       "-Dfalcon_signing_key_free=bench_free", driver, *verifier, bridge,
                       *table.EXE_LDFLAGS, "-ldl", "-lpthread", "-o", exes[name]])
    record["drivers"] = {k: dict(sha256=co.sha(v), needed=table.check_executable(v))
                         for k, v in exes.items()}
    return exes, libs["ours"], record


def prepare_keys(work, lib):
    keys = {}
    for n, idx in co.KEYS:
        folder = work / "ours/implementation/keys" / f"case_{n}_{idx:02}"
        sk, pk = (folder / f"{kind}_{n}.bin" for kind in ("key", "public"))
        expanded = work / (folder.name + ".bin")
        expanded.write_bytes(table.expand(lib, sk.read_bytes(), n))
        expected = co.INPUTS["input_sha256"][folder.name]
        for name, path in (("key", sk), ("public", pk), ("expanded", expanded)):
            if co.sha(path) != expected[name]:
                raise ValueError(f"unexpected {name} for {folder.name}")
        keys[n, idx] = sk, pk, expanded
    return keys


def collect(work, drivers, keys, passes):
    rows = []
    for trial in range(passes):
        order = list(keys)
        random.Random(SEED + trial).shuffle(order)
        for pos, (n, idx) in enumerate(order):
            sk, pk, expanded = keys[n, idx]
            shift = (pos + trial) % len(FAMILIES)
            start = trial * ROUNDS
            samples = {}
            for place, family in enumerate(FAMILIES[shift:] + FAMILIES[:shift]):
                key = sk if family == "pornin" else expanded
                transcript = work / "transcript.bin"
                argv = [drivers[family], n.bit_length()-1, idx, start, ROUNDS, key, pk, transcript]
                data = subprocess.check_output(list(map(str, argv)), text=True)
                times = [tuple(map(int, r.split(","))) for r in data.splitlines()]
                size = table.SIG_BYTES[n]
                samples[family] = raw = transcript.read_bytes()
                if (len(raw) != size * (WARMUP + ROUNDS) or len(times) != ROUNDS
                        or any(k != start + WARMUP + j or ns <= 0 for j, (k, ns) in enumerate(times))):
                    raise ValueError(f"incomplete run for {family}")
                for j, (counter, ns) in enumerate(times, WARMUP):
                    sig_hash = hashlib.sha256(raw[j*size:(j+1)*size]).hexdigest()
                    rows.append((trial, n, idx, place, family, counter, ns, sig_hash))
            for variant in ("shared", "independent80"):
                if samples["c_" + variant] != samples["rust_" + variant]:
                    raise ValueError(f"C/Rust mismatch for {variant}, {n}, key {idx}, pass {trial}")
    return rows


def summarize(rows, passes):
    results = {}
    for n in (512, 1024):
        results[n] = {}
        for name in FAMILIES:
            timings = [(r[0], r[6]) for r in rows if r[1] == n and r[4] == name]
            results[n][name] = dict(count=len(timings), ns=median(t for _, t in timings),
                                     pass_ns=[median(t for p, t in timings if p == i) for i in range(passes)])
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pornin", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int, default=3)
    parser.add_argument("--passes", type=int, default=20)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--allow-dirty", action="store_true")
    args = parser.parse_args()
    if args.passes < 1 or args.cpu not in os.sched_getaffinity(0):
        parser.error("need a positive pass count and an available CPU")
    state = co.pin_source(args.allow_dirty)
    out = co.check_outside(args.out)
    out.mkdir(parents=True)
    cc = shutil.which(args.cc)
    if not cc:
        parser.error("C compiler unavailable")
    affinity = os.sched_getaffinity(0)
    with TemporaryDirectory(prefix="falcon-paired-") as temp:
        work = Path(temp)
        ours = co.export_ours(work / "ours", state)
        # Initialize the buffer before Rust first borrows it as &mut [u8].
        # Apply the same allocation to all drivers, outside the timed loop.
        driver = ours / "benchmarks/sign_only.c"
        driver_hash = co.sha(driver)
        if driver_hash != co.INPUTS["driver_sha256"]["sign_only.c"]:
            raise ValueError("unexpected signing driver")
        source = driver.read_text()
        if source.count("malloc(sig_len)") != 1:
            raise ValueError("unexpected allocation in the driver")
        driver.write_text(source.replace("malloc(sig_len)", "calloc(sig_len, 1)"))
        rust = "implementation/rust"
        if state["clean"]:
            archive = subprocess.check_output(["git", "-C", str(co.ARTIFACT), "archive", state["commit"], rust])
            subprocess.run(["tar", "-x", "-C", str(ours)], input=archive, check=True)
        else:
            shutil.copytree(co.ARTIFACT / rust, ours / rust, ignore=shutil.ignore_patterns("target"))
        co.export(args.pornin, co.PINS["pornin"], work / "pornin")
        report = dict(keys=co.KEYS, passes=args.passes, calls_per_key=ROUNDS, warmups_per_key=WARMUP,
                      seed=SEED, cpu=args.cpu, clock="CLOCK_THREAD_CPUTIME_ID", profiles={})
        scalar_signatures = None
        for profile in ("scalar", "avx2"):
            drivers, lib, build_record = build(work, cc, profile, args.pornin)
            keys = prepare_keys(work, lib)
            os.sched_setaffinity(0, {args.cpu})
            try:
                rows = collect(work, drivers, keys, args.passes)
            finally:
                os.sched_setaffinity(0, affinity)
            signatures = {(r[1], r[2], r[4], r[5]): r[7] for r in rows}
            if scalar_signatures is None:
                scalar_signatures = signatures
            elif signatures != scalar_signatures:
                raise ValueError("scalar and x86-64-v3 signatures differ")
            raw = out / f"{profile}.csv.gz"
            with gzip.open(raw, "wt", newline="") as stream:
                writer = csv.writer(stream)
                writer.writerow(("pass", "degree", "key", "position", "signer", "counter", "thread_ns",
                                 "signature_sha256"))
                writer.writerows(rows)
            stats = summarize(rows, args.passes)
            report["profiles"][profile] = dict(build=build_record, measurements=stats, sha256=co.sha(raw))
            for n, values in stats.items():
                print(profile, n, {k: v["ns"] / 1000 for k, v in values.items()}, flush=True)
        co.check_unchanged(state)
        manifest = co.manifest(ours, cc, state, {"unmodified_driver_sha256": driver_hash})
        manifest["tools"]["rustc"] = co.first_line(["rustc", "-V"])
        manifest["input_sha256"].update({str(p.relative_to(ours)): co.sha(p)
                                          for p in (ours / rust).rglob("*") if p.is_file()})
        for name, data in (("manifest", manifest), ("summary", report)):
            (out / f"{name}.json").write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
