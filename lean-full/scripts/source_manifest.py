"""Check the complete Lean, Aeneas and verification script inventory."""

import argparse
from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "SOURCES.sha256"


def files():
    paths = [ROOT / "FalconQ64.lean", ROOT / "lean-toolchain"]
    for tree in ("FalconQ64", "profiles", "scripts"):
        for p in (ROOT / tree).rglob("*"):
            if p.is_file() and p.suffix in (".lean", ".aeneas", ".py", ".sh", ".txt"):
                paths.append(p)
    return sorted(paths, key=lambda path: path.relative_to(ROOT).as_posix())


def snapshot():
    lines = []
    for path in files():
        if path.is_symlink() or not path.resolve().is_relative_to(ROOT):
            sys.exit(f"Expected an ordinary source file under the project root: {path}")
        lines.append(f"{sha256(path.read_bytes()).hexdigest()}  {path.relative_to(ROOT).as_posix()}\n")
    return "".join(lines).encode("utf-8")


def check(data):
    registered = INDEX.read_bytes()
    if registered != data:
        old = set(registered.decode().splitlines())
        new = set(data.decode().splitlines())
        for line in sorted(old - new):
            print("-", line, file=sys.stderr)
        for line in sorted(new - old):
            print("+", line, file=sys.stderr)
        sys.exit("Source manifest mismatch")
    print(f"Verified {len(data.splitlines())} source files, manifest sha256 {sha256(data).hexdigest()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="record current sources after review")
    args = parser.parse_args()
    current = snapshot()
    if args.write:
        INDEX.write_bytes(current)
    check(current)
