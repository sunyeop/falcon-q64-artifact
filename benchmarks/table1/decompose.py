"""Split the signing-time difference between Pornin (P) and our signer (O) at
Pornin+SamplerZAC (H), from the raw timings of the main signing benchmark.

Usage: python3 -B benchmarks/table1/decompose.py RESULTS_DIR [--json OUT]

For each profile (scalar-sign, avx2-sign) and degree, with pooled medians over
all timed calls of the degree:
  leaf  = P - H   (Pornin's leaf sampler replaced by SamplerZAC),
  other = H - O   (the rest of our signer),
  total = P - O   (= leaf + other),
in microseconds and in percentage points of P, before rounding. Per pass, the
same differences of the pass medians, with their median, interquartile range,
range and the number of passes of each sign. The 95% interval resamples whole
passes with replacement (2,000 resamples, fixed seed) and recomputes the
pooled medians. Signs are kept as measured; nothing is clipped at zero.
"""
import argparse
import csv
import gzip
import hashlib
import json
import random
from pathlib import Path
from statistics import median, quantiles

ARMS = ("pornin", "hybrid", "ours")
RESAMPLES = 2000
SEED = 20261207


def pooled(times_by_pass, passes):
    return median(t for p in passes for t in times_by_pass[p]) / 1000


def spread(values):
    q = quantiles(values, n=4, method="inclusive") if len(values) > 1 else [values[0]] * 3
    return dict(median=median(values), q1=q[0], q3=q[2], min=min(values), max=max(values),
                positive=sum(v > 0 for v in values), negative=sum(v < 0 for v in values),
                zero=sum(v == 0 for v in values))


def analyse(directory, profile):
    summary = json.loads((directory / "summary.json").read_bytes())
    raw = directory / "signatures.csv.gz"
    if summary["profile"] != profile:
        raise SystemExit(f"{directory}: expected {profile}, got {summary['profile']}")
    if hashlib.sha256(raw.read_bytes()).hexdigest() != summary["raw_sha256"]:
        raise SystemExit(f"{raw}: hash mismatch")
    with gzip.open(raw, "rt", newline="") as f:
        rows = list(csv.DictReader(f))
    passes = list(range(summary["passes"]))
    result = {}
    for n in (512, 1024):
        times = {a: {p: [] for p in passes} for a in ARMS}
        for r in rows:
            if int(r["degree"]) == n and r["signer"] in times:
                times[r["signer"]][int(r["pass"])].append(int(r["thread_ns"]))
        P, H, O = (pooled(times[a], passes) for a in ARMS)
        per_pass = {a: [median(times[a][p]) / 1000 for p in passes] for a in ARMS}
        leaf = [per_pass["pornin"][i] - per_pass["hybrid"][i] for i in passes]
        other = [per_pass["hybrid"][i] - per_pass["ours"][i] for i in passes]
        rng = random.Random(SEED + n)
        boot = {"leaf": [], "other": [], "total": []}
        for _ in range(RESAMPLES):
            sample = [rng.choice(passes) for _ in passes]
            p, h, o = (pooled(times[a], sample) for a in ARMS)
            boot["leaf"].append(p - h)
            boot["other"].append(h - o)
            boot["total"].append(p - o)
        def interval(name):
            values = sorted(boot[name])
            return [values[int(0.025 * RESAMPLES)], values[int(0.975 * RESAMPLES) - 1]]
        result[n] = dict(P_us=P, H_us=H, O_us=O, leaf_us=P - H, other_us=H - O, total_us=P - O,
                         leaf_pp=100 * (P - H) / P, other_pp=100 * (H - O) / P, total_pp=100 * (P - O) / P,
                         ci95_us={k: interval(k) for k in boot},
                         per_pass_leaf_us=spread(leaf), per_pass_other_us=spread(other),
                         passes=len(passes), calls={a: sum(len(v) for v in times[a].values()) for a in ARMS})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("results", type=Path)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    out = {}
    for profile in ("scalar", "avx2"):
        out[profile] = analyse(args.results / f"{profile}-sign", profile)
        print("== portable" if profile == "scalar" else "== AVX2")
        for n, r in out[profile].items():
            print(f"  n={n}: P {r['P_us']:.2f}  H {r['H_us']:.2f}  O {r['O_us']:.2f} us")
            for part in ("leaf", "other", "total"):
                lo, hi = r["ci95_us"][part]
                print(f"    {part:5s} {r[part + '_us']:+8.2f} us  ({r[part + '_pp']:+6.2f} pp of P)  "
                      f"95% pass bootstrap [{lo:+.2f}, {hi:+.2f}] us")
            for part in ("leaf", "other"):
                s = r[f"per_pass_{part}_us"]
                print(f"    per pass {part}: median {s['median']:+.2f}, IQR [{s['q1']:+.2f}, {s['q3']:+.2f}], "
                      f"range [{s['min']:+.2f}, {s['max']:+.2f}], signs +{s['positive']} / -{s['negative']} / 0:{s['zero']}")
    if args.json:
        args.json.write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
