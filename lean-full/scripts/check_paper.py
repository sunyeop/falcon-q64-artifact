"""Verify the pinned inputs and optionally run the paper's numerical cross-check.

The source is taken directly from Git blobs. All generated files remain
in the Lean repository. This calculation supplies no premise to Lean.
"""
import argparse
from hashlib import sha256
from importlib.metadata import PackageNotFoundError, version
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PAPER = "b4413e12317fe055eee806bba11c123476166b7b"
RUST = "359357a69fad44a0a7e29051f36094d3050b4636"
TREE = "bb31d7fa307eac86539da08a48e8722f44bc1775"
FILES = {
    "main.tex": "a6bc503309f8278e0a2a4bb9be3ae2d4694275735cf241e5c2e7b7044ec82fc1",
    "check80.py": "c54db92b6312375da23740c54b81aea0ead26773a06e1e971d58c6c215330eeb",
}


def git(repo, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args])


def pinned_inputs():
    paper = Path(os.environ.get("PAPER_REPO", ROOT.parent / "overleaf_samplerzac_full"))
    artifact = Path(os.environ.get("ARTIFACT", ROOT.parent / "falcon-q64-artifact"))
    data = {}
    for name, expected in FILES.items():
        data[name] = git(paper, "cat-file", "blob", f"{PAPER}:{name}")
        digest = sha256(data[name]).hexdigest()
        if digest != expected:
            sys.exit(f"Digest mismatch at {PAPER}:{name}, obtained {digest}")
        print(f"paper {PAPER} {name} sha256 {digest}", flush=True)
    tree = git(artifact, "rev-parse", "--verify", f"{RUST}:implementation/rust").decode().strip()
    if tree != TREE:
        sys.exit(f"Unexpected implementation/rust tree {tree}")
    print(f"artifact {RUST} implementation/rust Git tree {tree}", flush=True)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pins-only", action="store_true", help="omit the python-flint calculation")
    args = parser.parse_args()
    data = pinned_inputs()
    if args.pins_only:
        return
    try:
        installed = version("python-flint")
    except PackageNotFoundError:
        sys.exit("The numerical cross-check needs python-flint==0.9.0")
    if installed != "0.9.0":
        sys.exit(f"Expected python-flint 0.9.0, found {installed}")
    work = ROOT / ".build" / "paper"
    work.mkdir(exist_ok=True, parents=True)
    script = work / "check80.py"
    script.write_bytes(data[script.name])
    result = subprocess.run([sys.executable, "-B", "-E", "-u", str(script)], cwd=work,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (work / "check80.log").write_bytes(result.stdout)
    print(result.stdout.decode(errors="replace").replace("\r\n", "\n"), end="")
    result.check_returncode()
    if not result.stdout.rstrip().endswith(b"All numerical checks passed."):
        sys.exit("No success marker in the output")


if __name__ == "__main__":
    main()
