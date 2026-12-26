"""Recompute the pooled medians from the raw timings and check the recorded summaries.

Usage: python3 -B benchmarks/table1/verify.py RESULTS_DIR [--allow-dirty]
RESULTS_DIR holds scalar-sign, scalar-expand, avx2-sign and avx2-expand, each
with summary.json and the raw CSV file written by measure.py or expand.py.

The script fails if the profile or recorded compiler flags differ from the
requested build, if a required signer or implementation is missing, if any
(pass, key, signer) or (series, pass, key, implementation) cell lacks rows, if
a count, median or pass median differs from the summary, or if the four runs
do not share the source commit, a clean tree, the compiler, the kernel, the
processor and the CPU affinity. --allow-dirty accepts test runs made from
uncommitted code.
"""
import argparse
import csv
import gzip
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from measure import BRAGA_FLAGS, PROFILES, REQUIRED as SIGN_REQUIRED, check_dependencies  # noqa: E402
from expand import EXPORTS  # noqa: E402

EXPAND_REQUIRED = ("pornin", "ours", "braga")
NAMES = {"braga": "CRYPTO (De Almeida Braga et al.)", "pornin": "Pornin", "hybrid": "Pornin+SamplerZAC",
         "ours": "Ours", "ours_scalar_decoder": "Ours, scalar decoder (control)"}
HEADLINE = ("braga", "pornin", "ours")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_profile(summary, kind, profile):
    """Check both the declared profile and the commands that built it."""
    label = f"{profile}-{kind}"
    require(summary["profile"] == profile, f"{label}: recorded profile is {summary['profile']}")
    required = SIGN_REQUIRED[profile] if kind == "sign" else EXPAND_REQUIRED
    require(Counter(summary["families"]) == Counter(required), f"{label}: unexpected implementation list")
    common, off, simd = PROFILES[profile]

    # Compare all target and vectorization switches, including later overrides.
    # Section and visibility flags changed between campaigns and are checked separately.
    def switches(args):
        prefixes = ("-O", "-m", "-DFNDSA_", "-DFALCON_", "-DNTRUGEN_", "-UFNDSA_", "-UFALCON_", "-UNTRUGEN_")
        return sorted(a for a in args if a.startswith(prefixes) or (a.startswith("-f") and "vectorize" in a))

    def check(args, name, defines):
        require(switches(args) == switches(common + defines), f"{label}: unexpected flags for {name}")

    decoder = ["-DFALCON_SCALAR_DECODER"]
    for name in required:
        defines = BRAGA_FLAGS if name == "braga" else off
        check(summary["flags"][name], name, defines + (decoder if name == "ours_scalar_decoder" else []))

    leaves = []
    for entry in summary["manifest"]["commands"]:
        cmd = entry["argv"]
        if cmd[0] == "make":
            opts = dict(a.split("=", 1) for a in cmd if "=" in a)
            # The archived shared-only builds predate the SAMPLER selector.
            control = opts.get("SCALAR_DECODER", "0")
            require(opts["SIMD"] == simd and opts.get("SAMPLER", "shared") == "shared"
                    and control in ("0", "1"), f"{label}: unexpected make selectors")
            check(opts["CFLAGS"].split(), "make CFLAGS", [])
            for line in entry["executed"]:
                args = line.split()
                if "-c" in args:
                    source = args[args.index("-c") + 1]
                    check(args, source, off + (decoder if control == "1" else []))
                    if Path(source).name == "direct_leaf_group.c":
                        leaves.append("ours_scalar_decoder" if control == "1" else "ours")
        elif "-o" in cmd:
            output = Path(cmd[cmd.index("-o") + 1])
            if output.name != "clock.so":
                braga = output.name in ("braga", "braga.so") or output.parent.name in ("braga_objects", "ntru", "kg")
                check(cmd, output.name, BRAGA_FLAGS if braga else off)
    require(Counter(leaves) == Counter(n for n in required if n.startswith("ours")),
            f"{label}: missing or duplicate leaf builds")


def verify_linking(summary, kind):
    """Check the actual link commands and ELF records for every timed implementation."""
    commands = [c["argv"] for c in summary["manifest"]["commands"]]
    outputs = {Path(cmd[cmd.index("-o") + 1]).name: cmd for cmd in commands if "-o" in cmd and "-c" not in cmd}
    for family in summary["families"]:
        if kind == "sign":
            cmd = outputs[family]
            require("-shared" not in cmd and any(a.endswith(".o") for a in cmd), f"{family}: expected object linking")
            require(not any(a.endswith(".so") or a == "-lfalcon_q64" for a in cmd), f"{family}: shared signer")
            check_dependencies(family, summary["exe_needed"][family])
        else:
            cmd = outputs["libfalcon_q64.so" if family == "ours" else family + ".so"]
            require({"-shared", "-Wl,-z,defs", "-fvisibility=hidden"} <= set(cmd), f"{family}: expansion link flags")
            require(set(summary["library_exports"][family]) == EXPORTS[family], f"{family}: unexpected exports")
        require({"-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections"} <= set(cmd),
                f"{family}: missing section flags")


def load(directory, kind, profile):
    summary = json.loads((directory / "summary.json").read_bytes())
    verify_profile(summary, kind, profile)
    raw = directory / ("signatures.csv.gz" if kind == "sign" else "expansion.csv.gz")
    require(hashlib.sha256(raw.read_bytes()).hexdigest() == summary["raw_sha256"], f"{raw}: hash mismatch")
    with gzip.open(raw, "rt", newline="") as f:
        rows = list(csv.DictReader(f))
    require(all(int(r["thread_ns"]) > 0 for r in rows), f"{directory}: nonpositive time")
    keys = [tuple(k) for k in summary["keys"]]
    who = "signer" if kind == "sign" else "implementation"
    if kind == "sign":
        cells = Counter((int(r["pass"]), int(r["degree"]), int(r["key"]), r[who]) for r in rows)
        expected = {(p, n, k, f) for p in range(summary["passes"]) for n, k in keys for f in summary["families"]}
        require(set(cells) == expected and all(c == summary["rounds"] for c in cells.values()), f"{directory}: rows missing")
    else:
        cells = Counter((int(r["series"]), int(r["pass"]), int(r["degree"]), int(r["key"]), r[who]) for r in rows)
        expected = {(s, p, n, k, f) for s in range(len(summary["seeds"])) for p in range(summary["rounds"])
                    for n, k in keys for f in summary["families"]}
        require(set(cells) == expected and all(c == 1 for c in cells.values()), f"{directory}: rows missing")
    medians = {}
    for n in (512, 1024):
        for family in summary["families"]:
            times = [int(r["thread_ns"]) for r in rows if int(r["degree"]) == n and r[who] == family]
            recorded = summary["stats"][str(n)][family]
            label = f"{directory}, n={n}, {family}"
            require(len(times) == recorded["calls"], f"{label}: wrong count")
            value = median(times) / 1000
            require(value == recorded["median_us"], f"{label}: wrong median")
            if kind == "sign":
                passes = [median(int(r["thread_ns"]) for r in rows if int(r["degree"]) == n and r[who] == family
                                 and int(r["pass"]) == i) / 1000 for i in range(summary["passes"])]
                require(passes == recorded["pass_median_us"], f"{label}: wrong pass medians")
            else:
                series = [median(int(r["thread_ns"]) for r in rows if int(r["degree"]) == n and r[who] == family
                                 and int(r["series"]) == s) / 1000 for s in range(len(summary["seeds"]))]
                require(series == recorded["series_median_us"], f"{label}: wrong series medians")
            medians[n, family] = value
    if kind == "sign":
        require(summary["verified_timed"] == len(rows), f"{directory}: wrong verification count")
        if "ours_scalar_decoder" in summary["families"]:
            require(summary["decoder_control_identical_calls"] == summary["passes"] * len(keys),
                    f"{directory}: decoder control count mismatch")
            hashes = summary["transcript_sha256"]
            require(hashes["ours_scalar_decoder"] == hashes["ours"], f"{directory}: decoder transcripts differ")
    return summary, medians


def common_conditions(summaries, allow_dirty):
    def fields(s):
        m = s["manifest"]
        require(m["host"]["affinity"] == [s["cpu"]], "recorded affinity differs from the requested CPU")
        require(s["clock"] == "CLOCK_THREAD_CPUTIME_ID", "unexpected clock")
        return (m["source"]["commit"], m["tools"]["cc_sha256"], m["host"]["kernel"], m["host"]["processor"],
                tuple(m["host"]["affinity"]))
    first = fields(summaries[0])
    for s in summaries[1:]:
        require(fields(s) == first, "the runs differ in commit, compiler, kernel, processor or affinity")
    clean = all(s["manifest"]["source"]["clean"] for s in summaries)
    require(clean or allow_dirty, "a run was made from uncommitted code")
    return first[0], clean


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("results", type=Path)
    parser.add_argument("--allow-dirty", action="store_true")
    parser.add_argument("--require-uniform-linking", action="store_true",
                        help="Require the link commands and ELF checks introduced after the original campaign")
    args = parser.parse_args()
    table, summaries = {}, []
    for profile in ("scalar", "avx2"):
        for kind in ("expand", "sign"):
            summary, medians = load(args.results / f"{profile}-{kind}", kind, profile)
            if args.require_uniform_linking or "exe_needed" in summary or "library_exports" in summary:
                verify_linking(summary, kind)
            table[profile, kind] = medians
            summaries.append(summary)
    commit, clean = common_conditions(summaries, args.allow_dirty)
    for profile in ("scalar", "avx2"):
        print("== portable (-march=x86-64, no auto-vectorization or SIMD paths)" if profile == "scalar"
              else "== AVX2 (-march=x86-64-v3, auto-vectorization and SIMD paths)")
        print(f"   {'median us':34s} {'expand 512':>10s} {'sign 512':>10s} {'expand 1024':>12s} {'sign 1024':>10s}")
        for family in HEADLINE:
            cells = [table[profile, k][n, family] for n in (512, 1024) for k in ("expand", "sign")]
            print(f"   {NAMES[family]:34s} {cells[0]:10.2f} {cells[1]:10.2f} {cells[2]:12.2f} {cells[3]:10.2f}")
        for other in ("pornin", "braga"):
            cells = [100 * (1 - table[profile, k][n, "ours"] / table[profile, k][n, other])
                     for n in (512, 1024) for k in ("expand", "sign")]
            print(f"   {'reduction vs ' + NAMES[other].split(' (')[0]:34s} " + " ".join(
                f"{c:{w}.2f}%" for c, w in zip(cells, (9, 9, 11, 9))))
        print("   controls (signing only):")
        for family in SIGN_REQUIRED[profile]:
            if family not in HEADLINE:
                cells = [table[profile, "sign"][n, family] for n in (512, 1024)]
                print(f"   {NAMES[family]:34s} {'':10s} {cells[0]:10.2f} {'':12s} {cells[1]:10.2f}")
    print(f"source commit {commit} ({'clean' if clean else 'UNCOMMITTED CHANGES, test run'})")
    print("rows complete; raw timings, counts, medians and pass or series medians match the summaries")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError) as error:
        raise SystemExit(f"verification failed: {error}") from error
