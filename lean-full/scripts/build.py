"""Compile the Lean files of this project in dependency order.

The Aeneas backend and Mathlib are prebuilt and found through LEAN_PATH, so
no `lake` is used: each module is compiled with `lean -o` into a build folder
that is put in front of LEAN_PATH. A module is recompiled when its source or
one of the project modules it imports changed.

    python3 scripts/build.py                 build everything under FalconQ64/
    python3 scripts/build.py FalconQ64.Math  build these modules and what they import
    python3 scripts/build.py --sorry         list declarations that still use sorry
    python3 scripts/build.py --axioms NAME.. print the axioms the given theorems depend on

The full-paper command accepts both features and uses per-profile caches.

    python3 scripts/build.py --profile shared FalconQ64
    python3 scripts/build.py --profile independent80 FalconQ64

With --profile first, the remaining arguments are passed to full_build.py.
The legacy interface above builds shared only. See README.md for the full
source, extraction and axiom audit using verify_full.py.
"""
import argparse
import fcntl
import hashlib
import json
import os
import re
import resource
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BUILD = Path(os.environ.get("FALCON_LEAN_BUILD", ROOT / ".build"))
# A Lean process that asks for more address space than this is stopped instead
# of exhausting the machine: the unsplit Funs file needed more than 31 GB.
MEMORY_GB = int(os.environ.get("FALCON_LEAN_MEM_GB", "26"))


def limit_memory():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_GB << 30, MEMORY_GB << 30))


IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(FalconQ64[\w.]*)", re.M)


def module_path(name):
    return ROOT / (name.replace(".", "/") + ".lean")


def all_modules():
    found = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                   for p in (ROOT / "FalconQ64").rglob("*.lean") if not p.name.endswith("_Template.lean"))
    return found + ["FalconQ64"]


def imports(name):
    return [m for m in IMPORT.findall(module_path(name).read_text(encoding="utf-8")) if module_path(m).exists()]


def order(targets):
    seen, out = set(), []

    def visit(name, stack=()):
        if name in stack:
            raise SystemExit("import cycle: " + " -> ".join((*stack, name)))
        if name in seen:
            return
        for dep in imports(name):
            visit(dep, (*stack, name))
        seen.add(name)
        out.append(name)

    for target in targets:
        visit(target)
    return out


def build(targets, verbose=True):
    BUILD.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=f"{BUILD}:{os.environ.get('LEAN_PATH', '')}")
    modules = order(targets)
    if "FalconQ64.Math.HashTermination" in modules:
        extra = subprocess.check_output(
            [sys.executable, "-B", str(ROOT / "scripts/mathlib_support.py")], text=True
        ).strip()
        env["LEAN_PATH"] = extra + os.pathsep + env["LEAN_PATH"]
    # Serialize concurrent writers to the same build directory.
    global _LOCK
    _LOCK = open(BUILD / "lock", "w")
    fcntl.flock(_LOCK, fcntl.LOCK_EX)
    stamps_file = BUILD / "stamps.json"
    stamps = json.loads(stamps_file.read_text()) if stamps_file.exists() else {}
    digest = {}
    failed = False
    for name in modules:
        source = module_path(name)
        h = hashlib.sha256(source.read_bytes())
        for dep in imports(name):
            h.update(digest[dep].encode())
        digest[name] = h.hexdigest()
        olean = BUILD / (name.replace(".", "/") + ".olean")
        if stamps.get(name) == digest[name] and olean.exists():
            continue
        olean.parent.mkdir(parents=True, exist_ok=True)
        began = time.time()
        run = subprocess.run(["lean", "--root=" + str(ROOT), "-o", str(olean), str(source)],
                             env=env, capture_output=True, text=True, preexec_fn=limit_memory)
        text = (run.stdout + run.stderr).strip()
        seconds = f"{time.time() - began:.0f} s"
        if run.returncode:
            print(f"FAILED {name} (exit {run.returncode}, {seconds}, memory limit {MEMORY_GB} GB)\n{text}")
            stamps.pop(name, None)
            failed = True
            break
        stamps[name] = digest[name]
        stamps_file.write_text(json.dumps(stamps, indent=1))
        if verbose:
            print(f"built  {name} ({seconds})" + (f"\n{text}" if text else ""), flush=True)
    stamps_file.write_text(json.dumps(stamps, indent=1))
    return not failed, env


def main():
    if sys.argv[1:2] == ["--profile"]:
        os.execv(sys.executable, [sys.executable, "-B", str(ROOT / "scripts/full_build.py"),
                                  *sys.argv[2:]])
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("modules", nargs="*")
    parser.add_argument("--sorry", action="store_true")
    parser.add_argument("--axioms", nargs="+", metavar="THEOREM")
    args = parser.parse_args()
    if args.sorry:
        for name in all_modules():
            if ".Generated." in name:
                continue
            text = module_path(name).read_text(encoding="utf-8")
            current = None
            for line in text.splitlines():
                head = re.match(r"\s*(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|instance)\s+([\w.']+)", line)
                if head:
                    current = head[2]
                if re.search(r"\bsorry\b", line.split("--")[0]) and current:
                    print(f"{name}: {current}")
                    current = None
        return
    targets = args.modules or all_modules()
    resolved = []
    for target in targets:
        selected = ([target] if module_path(target).is_file() else
                    [m for m in all_modules() if m.startswith(target + ".")])
        if not selected:
            parser.error(f"No module matches {target}")
        resolved.extend(selected)
    targets = resolved
    ok, env = build(targets)
    if not ok:
        sys.exit(1)
    if args.axioms:
        check = BUILD / "AxiomReport.lean"
        check.write_text("import FalconQ64\n" + "".join(f"#print axioms {name}\n" for name in args.axioms))
        ok, env = build(["FalconQ64"], verbose=False)
        if not ok:
            sys.exit(1)
        run = subprocess.run(["lean", str(check)], env=env, capture_output=True, text=True)
        print(run.stdout + run.stderr)
        if run.returncode or "sorryAx" in run.stdout:
            sys.exit(run.returncode or 1)
    print("ok")


if __name__ == "__main__":
    main()
