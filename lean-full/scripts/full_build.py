"""Build one feature of the current Rust extraction and its Lean proofs.

Run inside the Aeneas backend's lake env. Profile-specific sources override
common files, including Generated, with separate olean roots for each profile.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from contextlib import ExitStack
import fcntl
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from threading import Lock
from graphlib import TopologicalSorter

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(FalconQ64[\w.]*)", re.M)
PROFILES = ("shared", "independent80")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL = {
    "shake.Shake256Reader", "shake.Shake256", "shake.Shake256Reader.read",
    "shake.Shake256Reader.clear", "shake.Shake256.finalize_xof", "shake.Shake256.update",
    "shake.Shake256.Insts.CoreDefaultDefault.default", "signing.xof",
}
REPORT = re.compile(
    r"^'(.+?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.MULTILINE,
)

_LOG_LOCK = Lock()


def log_build(message):
    # Parallel workers share stdout. Even with -u, print can issue separate
    # writes for its text and newline. Keep the whole report together.
    with _LOG_LOCK:
        print(message, flush=True)


def audit_axioms(declarations, text):
    """Require a complete kernel report. Pure math cannot use even the SHAKE interface."""
    rows = REPORT.findall(text)
    if len(rows) != len(declarations):
        sys.exit(f"Expected {len(declarations)} axiom reports, received {len(rows)}")
    for request, (actual, names) in zip(declarations, rows):
        if request != actual:
            sys.exit(f"Requested {request}, Lean reported {actual}")
        names = {s.strip() for s in names.split(",") if s.strip()}
        allowed = STANDARD
        if request.startswith(("falcon_scalar.", "FalconQ64.Refine.")):
            allowed = STANDARD | EXTERNAL
        extra = names - allowed
        if extra:
            sys.exit(f"Unexpected axioms for {request}: {sorted(extra)}")
    print(f"Checked axiom allowlist for {len(rows)} declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=PROFILES)
    parser.add_argument("targets", nargs="+")
    parser.add_argument("-j", "--jobs", type=int, default=1)
    parser.add_argument("--axioms", nargs="+")
    parser.add_argument("--audit", action="store_true",
                        help="check the axiom allowlist and validate the final source closure")
    parser.add_argument("--force", action="store_true", help="rebuild requested roots")
    parser.add_argument("--cache", help="separate cache name below .build for a clean build")
    parser.add_argument("--no-reuse", action="store_true",
                        help="compile even identical modules separately for independent80")
    parser.add_argument("--inventory", action="store_true",
                        help="check all constants imported by FalconQ64, including private proofs")
    args = parser.parse_args()
    if args.inventory and (not args.audit or args.targets != ["FalconQ64"]):
        parser.error("--inventory needs --audit and the single target FalconQ64")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.audit and not args.axioms:
        parser.error("--audit requires --axioms")
    cache = ROOT / ".build"
    if args.cache is not None:
        if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_-]*", args.cache):
            parser.error("invalid cache name")
        cache = cache / args.cache
    out = cache / args.profile
    overlay = ROOT / "profiles" / args.profile
    out.mkdir(parents=True, exist_ok=True)
    if not (overlay / "FalconQ64/Generated/Funs.lean").exists() and args.profile != "shared":
        sys.exit("Run scripts/extract_full.sh --install first")
    env = dict(os.environ, LEAN_PATH=f"{out}:{os.environ['LEAN_PATH']}")
    version = subprocess.check_output(["lean", "--version"])
    src, deps, hashes, inputs = {}, {}, {}, {}
    extended = set()

    def load(name):
        if name in src:
            return
        path = Path(*name.split(".")).with_suffix(".lean")
        if not re.fullmatch(r"FalconQ64(?:\.\w+)*", name):
            sys.exit(f"Bad module name {name}")
        root = overlay if args.profile != "shared" and (overlay / path).is_file() else ROOT
        if args.profile != "shared" and name.startswith("FalconQ64.Generated.") and root != overlay:
            sys.exit(f"Missing extracted module {name} for {args.profile}")
        src[name] = (root, path)
        data = (root / path).read_bytes()
        inputs[name] = hashlib.sha256(data).digest()
        deps[name] = tuple(dict.fromkeys(IMPORT.findall(data.decode("utf-8"))))
        digest = hashlib.sha256(version + data)
        for dep in deps[name]:
            load(dep)
            digest.update(hashes[dep].encode())
        if name == "FalconQ64.Math.HashTermination" or any(dep in extended for dep in deps[name]):
            extended.add(name)
        hashes[name] = digest.hexdigest()

    def reuse_common(name, path, dest):
        """Share only identical proof closures, never the extracted modules."""
        if args.no_reuse or args.profile == "shared" or name.startswith("FalconQ64.Generated."):
            return False
        common = (cache / "shared" / path).with_suffix(".olean")
        lock_path = common.with_suffix(".lock")
        if not lock_path.exists():
            return False
        with lock_path.open("r") as lock:
            fcntl.flock(lock, fcntl.LOCK_SH)
            stamp = common.with_suffix(".sha256")
            if not (common.exists() and stamp.is_file() and stamp.read_text() == hashes[name]):
                return False
            for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig", ".log"):
                source = common.with_suffix(suffix)
                if source.exists():
                    shutil.copyfile(source, dest.with_suffix(suffix))
            return True

    def build(name):
        root, path = src[name]
        dest = (out / path).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        stamp = dest.with_suffix(".sha256")
        with dest.with_suffix(".lock").open("a") as lock, ExitStack() as imports:
            fcntl.flock(lock, fcntl.LOCK_EX)
            # A long parallel build may overlap with edits or a second
            # invocation. Never stamp an object with a stale source graph.
            def unchanged():
                return (hashlib.sha256((root / path).read_bytes()).digest() == inputs[name]
                        and (args.profile == "shared" or root == overlay
                             or not (overlay / path).is_file()))
            if not unchanged():
                log_build(f"Source changed, rerun build for {name}")
                return False
            if (not (args.force and name in args.targets) and dest.exists()
                    and stamp.is_file() and stamp.read_text() == hashes[name]):
                return True
            stamp.unlink(missing_ok=True)
            if not (args.force and name in args.targets) and reuse_common(name, path, dest):
                stamp.write_text(hashes[name])
                log_build(f"shared {name} (identical dependency closure)")
                return True
            for dep in deps[name]:
                imported = out / src[dep][1]
                rd = imports.enter_context(imported.with_suffix(".lock").open("r"))
                fcntl.flock(rd, fcntl.LOCK_SH)
                tag = imported.with_suffix(".sha256")
                if not tag.exists() or tag.read_text() != hashes[dep]:
                    log_build(f"Dependency changed, rerun build for {dep} and {name}")
                    return False
            start = time.monotonic()
            cmd = ["lean", "-j2", "--root=" + str(root), "-o", str(dest), str(root / path)]
            run = subprocess.run(cmd, env=extra_env if name in extended else env,
                                 capture_output=True, text=True)
            msg = run.stdout + run.stderr
            dest.with_suffix(".log").write_text(msg)
            ok = run.returncode == 0 and "declaration uses 'sorry'" not in msg
            if not unchanged():
                msg += f"\nSource changed during compilation of {name}, rerun build"
                ok = False
            if ok:
                stamp.write_text(hashes[name])
            log_build(f"{'built' if ok else 'FAILED'} {name} ({time.monotonic()-start:.1f}s)"
                      + (("\n" + msg.strip()) if msg.strip() else ""))
            return ok

    for target in args.targets:
        load(target)
    extra_env = env
    if extended:
        supplement = subprocess.check_output(
            [sys.executable, str(ROOT / "scripts/mathlib_support.py")], text=True
        ).strip()
        extra_env = dict(env, LEAN_PATH=os.pathsep.join((supplement, env["LEAN_PATH"])))
    graph = TopologicalSorter(deps)
    graph.prepare()
    failed = set()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending = {}
        while graph.is_active():
            for name in graph.get_ready():
                if any(dep in failed for dep in deps[name]):
                    failed.add(name)
                    graph.done(name)
                else:
                    pending[pool.submit(build, name)] = name
            if pending:
                for fut in wait(pending, return_when=FIRST_COMPLETED).done:
                    name = pending.pop(fut)
                    if not fut.result():
                        failed.add(name)
                    graph.done(name)
    if failed:
        sys.exit("Blocked targets: " + ", ".join(t for t in args.targets if t in failed))
    if args.axioms:
        if any(not re.fullmatch(r"[\w.']+", n) for n in args.axioms):
            sys.exit("Invalid declaration name")
        report = "".join(f"import {n}\n" for n in args.targets)
        if args.inventory:
            report = (ROOT / "scripts/FullInventory.lean").read_text() + "\n"
        report += "".join(f"#print axioms {n}\n" for n in args.axioms)
        run = subprocess.run(["lean", "-j2", "--stdin"], input=report, env=extra_env,
                             capture_output=True, text=True)
        print(run.stdout + run.stderr)
        if run.returncode or "sorryAx" in run.stdout + run.stderr:
            sys.exit(1)
        if args.audit:
            audit_axioms(args.axioms, run.stdout)
            if args.inventory:
                totals = re.findall(
                    r"^INVENTORY modules=(\d+) declarations=(\d+) proofs=(\d+) "
                    r"external=(\d+) axioms=(\d+)$", run.stdout, re.MULTILINE)
                if len(totals) != 1 or int(totals[0][0]) != len(src) or int(totals[0][4]) != len(EXTERNAL):
                    sys.exit(f"Inventory mismatch, expected {len(src)} modules and "
                             f"{len(EXTERNAL)} interface declarations, got {totals}")
            for name, (root, path) in src.items():
                stamp = (out / path).with_suffix(".sha256")
                if (hashlib.sha256((root / path).read_bytes()).digest() != inputs[name]
                        or (args.profile != "shared" and root != overlay and (overlay / path).is_file())
                        or not stamp.exists() or stamp.read_text() != hashes[name]):
                    sys.exit(f"Module changed during build, rebuild {name} and its dependents")
            for name in args.targets:
                print(f"{name} source closure sha256 {hashes[name]}")
    print(f"ok {args.profile} ({len(src)} dependencies and targets)")


if __name__ == "__main__":
    main()
