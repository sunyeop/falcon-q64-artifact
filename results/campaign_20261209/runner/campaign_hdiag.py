"""Campaign step 2: non-timed Pornin+SamplerZAC diagnostics on all 16 fixture keys,
both profiles, with the committed harness (benchmarks/table1/measure.build and
hybrid_check.py), unmodified; this runner only chooses the keys and the rounds."""
import json
import shutil
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

S = Path("<checkout>")
UP = Path("<upstream>")
OUT = Path("results/campaign_20261209/h-diagnostics")
ROUNDS = int(sys.argv[1]) if len(sys.argv) > 1 else 100
sys.path.insert(0, str(S / "benchmarks/table1"))
import comparators  # noqa: E402
import measure  # noqa: E402

state = comparators.pin_source(False)
out = comparators.check_outside(OUT)
out.mkdir(parents=True)
cc = str(Path(shutil.which("clang-18")).resolve())
keys = [(n, k) for n in (512, 1024) for k in range(8)]
for profile in ("scalar", "avx2"):
    comparators.COMMANDS.clear()
    with TemporaryDirectory(prefix="falcon-hdiag-") as t:
        work = Path(t)
        ours = comparators.export_ours(work / "ours", state)
        comparators.export(UP / "up-pornin", comparators.PINS["pornin"], work / "pornin")
        exes, libs, flags, record = measure.build(work, cc, profile, ("pornin", "hybrid", "ours"), ROUNDS, keys,
                                                  UP / "up-pornin")
        comparators.check_unchanged(state)
        report = dict(profile=profile, keys=keys, rounds=ROUNDS, flags=flags,
                      hybrid_diagnostics=record["hybrid_diagnostics"], hybrid_patch=record["hybrid_patch"],
                      hybrid_leaf_object_sha256=record["hybrid_leaf_object_sha256"],
                      manifest=comparators.manifest(ours, cc, state))
        (out / f"{profile}.json").write_text(json.dumps(report, indent=2) + "\n")
        d = record["hybrid_diagnostics"]
        print(profile, "expanded keys equal", d["expanded_keys_equal_to_pornin"], "pornin verified", d["pornin_verified"])
        print(" trace", d["trace"])
        print(" forced", d["forced_rejection"])
        print(" synthetic", d["synthetic"])
        print(" deepest leaf function", {k: v["conditional_jumps"] for k, v in d["deepest_leaf_function"].items()},
              d["deepest_leaf_function"]["hybrid"]["jumps"])
print("step 2 passed")
