"""Recompute the numerical certificates and compare them with the reference results."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
JOBS = {
    "generator": (
        "from check import check_generator; from runpy import run_path; "
        "older = run_path('../generators/check_q32_generator.py')['check_degree']; "
        "check_generator(512); check_generator(1024); older(512); older(1024)", None
    ),
    "tree": ("import math_transfer; math_transfer.main()", "math_results.json"),
    "direct": ("import samplerzac; samplerzac.certify_leaf()", None),
    "direct-tree": ("import direct_tree; direct_tree.main()", "direct_tree.json"),
    "direct-security": ("import samplerzac; samplerzac.certify_signer()", None),
}
PREREQUISITES = {
    "generator": ("generator",),
    "tree": ("tree",),
    "direct": ("direct",),
    "direct-tree": ("direct-tree",),
    "direct-security": ("direct", "direct-tree", "direct-security"),
}


def numerical_results(name, record):
    if name == "tree":
        return record["rows"]
    return {degree: row["exact"] for degree, row in record.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=PREREQUISITES, help="Run one check and its prerequisites.")
    args = parser.parse_args()
    if not __debug__:
        parser.error("The proof obligations use Python assertions. Run without -O or PYTHONOPTIMIZE.")
    jobs = PREREQUISITES[args.only] if args.only else JOBS.keys()
    if any(name != "generator" for name in jobs):
        from importlib.metadata import PackageNotFoundError, version
        try:
            flint_version = version("python-flint")
        except PackageNotFoundError:
            flint_version = None
        if flint_version != "0.9.0":
            parser.error("Install the pinned dependency with python -m pip install -r checks/requirements.txt")
    with tempfile.TemporaryDirectory(prefix="falcon-numerics-") as temp:
        output = Path(temp)
        env = dict(os.environ, FALCON_CHECK_OUTPUT=temp, PYTHONIOENCODING="utf-8")
        for name in jobs:
            command, filename = JOBS[name]
            result = subprocess.run([sys.executable, "-B", "-c", command], cwd=HERE / "kernels",
                                    env=env, capture_output=True, encoding="utf-8")
            if result.returncode:
                sys.stderr.write(result.stdout + result.stderr)
                raise SystemExit(f"{name} failed (status {result.returncode})")
            if filename:
                generated = json.loads((output / filename).read_bytes())
                expected = json.loads((HERE / "expected" / (name + ".json")).read_bytes())
                if numerical_results(name, generated) != expected:
                    raise SystemExit(f"{name} differs from the reference numerical certificate")
            if name in ("generator", "direct", "direct-security"):
                print(result.stdout.strip())
            elif name == "direct-tree":
                print("Tree comparison of the direct signer at orders 5120 (512) and 1664 (1024): "
                      "matches the reference values.")
            print(f"{name}: passed", flush=True)


if __name__ == "__main__":
    main()
