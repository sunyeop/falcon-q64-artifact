"""Prepare read-only Mathlib cache supplements needed by HashTermination.

Print a directory to prepend to LEAN_PATH. With a complete Mathlib build
this returns the original library root. A partial installation is extended
inside .build only. Existing Mathlib objects and sources are never changed.
"""
import fcntl
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Mathlib\.[.\w]+)", re.M)


def main():
    search = os.environ["LEAN_PATH"].split(os.pathsep)
    lib = next((Path(p).resolve() for p in search
                if (Path(p) / "Mathlib/Tactic/NormNum.olean").is_file()), None)
    if lib is None:
        sys.exit("Missing Mathlib library in LEAN_PATH")
    src = next((p for p in lib.parents if (p / "Mathlib.lean").exists()), None)
    missing = {}
    sources = {}

    def visit(name):
        path = Path(*name.split("."))
        if name in missing or (lib / path.with_suffix(".olean")).is_file():
            return
        if src is None or not (src / path.with_suffix(".lean")).is_file():
            sys.exit(f"Missing Mathlib source or object for {name} in {lib}")
        data = (src / path.with_suffix(".lean")).read_bytes()
        sources[name] = data
        missing[name] = set()
        for dep in IMPORT.findall(data.decode("utf-8")):
            visit(dep)
            if dep in missing:
                missing[name].add(dep)

    for name in IMPORT.findall((ROOT / "FalconQ64/Math/HashTermination.lean").read_text()):
        visit(name)
    if not missing:
        print(lib)
        return
    key = hashlib.sha256(subprocess.check_output(["lean", "--version"]) + str(lib).encode())
    for name in sorted(missing):
        key.update(name.encode())
        key.update(sources[name])
    out = ROOT / ".build" / ("mathlib-" + key.hexdigest()[:16])
    out.mkdir(parents=True, exist_ok=True)
    ready = out / "complete"
    paths = [Path(*n.split(".")) for n in missing]

    def mirror(base):
        """Leave each missing module's destination a real local directory."""
        if not (lib / base).is_dir():
            return
        (out / base).mkdir(parents=True, exist_ok=True)
        for old in (lib / base).iterdir():
            local = out / base / old.name
            parent = base / old.name
            if old.is_dir() and any(path.is_relative_to(parent) for path in paths):
                mirror(parent)
            elif any(old.name.startswith(path.name + ".") and path.parent == base for path in paths):
                continue
            elif not local.exists():
                try:
                    local.symlink_to(old, target_is_directory=old.is_dir())
                except OSError:
                    if old.is_dir():
                        shutil.copytree(old, local)
                    else:
                        shutil.copyfile(old, local)

    with (out / "lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not ready.exists() or not all((out / p.with_suffix(".olean")).is_file() for p in paths):
            print(f"Adding {len(missing)} Mathlib modules locally", file=sys.stderr)
            mirror(Path("Mathlib"))
            env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out)] + search))
            for name in TopologicalSorter(missing).static_order():
                path = Path(*name.split("."))
                target = out / path.with_suffix(".olean")
                target.parent.mkdir(parents=True, exist_ok=True)
                print("checking", name, file=sys.stderr)
                subprocess.run(["lean", "-j2", "--root=" + str(src), "-o", str(target),
                                str(src / path.with_suffix(".lean"))],
                               check=True, env=env, stdout=sys.stderr)
            ready.write_text(key.hexdigest() + "\n")
    print(out)


if __name__ == "__main__":
    main()
