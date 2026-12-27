"""Reproduce both proof builds and their kernel and dependency audits.

Run from the pinned Aeneas Lean environment on Linux. The default also
checks the external input revisions and reproduces both extractions.
"""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

import check_paper
import compare_profiles
from full_build import PROFILES, ROOT, REPORT, STANDARD, EXTERNAL, audit_axioms
import source_manifest
import source_graph


def tools_report(extraction):
    """Record tools for reproduction without including machine paths."""
    tool_names = ["lean", "leanchecker"]
    data = {"python": sys.version.split()[0]}
    if extraction:
        tool_names.extend(["charon", "charon-driver", "aeneas"])
        env = dict(os.environ, RUSTUP_TOOLCHAIN="nightly-2026-09-17")
        data["rustc"] = subprocess.check_output(["rustc", "--version"], env=env, text=True).strip()
    binaries = {}
    for name in tool_names:
        binary = shutil.which(name)
        if binary:
            with open(binary, "rb") as file:
                binaries[name] = sha256(file.read()).hexdigest()
    data["binary_sha256"] = binaries
    for directory in os.environ["LEAN_PATH"].split(os.pathsep):
        lib = Path(directory).resolve()
        if not (lib / "Aeneas.olean").is_file():
            continue
        for parent in lib.parents:
            manifest = parent / "lake-manifest.json"
            if manifest.is_file():
                raw = manifest.read_bytes()
                data["backend_manifest_sha256"] = sha256(raw).hexdigest()
                for package in json.loads(raw).get("packages", []):
                    if package.get("name") == "mathlib":
                        data["manifest_mathlib_revision"] = package.get("rev")
                break
        break
    return data


def read_declarations(profile):
    sections = {"common": [], **{p: [] for p in PROFILES}}
    selected = None
    for raw in (ROOT / "scripts/full_axioms.txt").read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("[") and line.endswith("]"):
            selected = line[1:-1]
            if selected not in sections:
                sys.exit(f"Unknown declaration group {line}")
        elif selected and re.fullmatch(r"[\w.']+", line):
            sections[selected].append(line)
        else:
            sys.exit(f"Malformed declaration list entry {raw}")
    names = sections["common"] + sections[profile]
    if not all(sections.values()) or len(set(names)) != len(names):
        sys.exit("Missing or duplicate axiom checks")
    return names


def run(command, logfile, env=None):
    """Keep the full compiler output without discarding its exit status."""
    print(f"Running {command[0]} {command[1]} -> {logfile.relative_to(ROOT)}", flush=True)
    start = time.monotonic()
    with logfile.open("w", encoding="utf-8") as log:
        result = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, env=env, cwd=ROOT)
    data = logfile.read_text(errors="replace")
    if result.returncode != 0:
        print("\n".join(data.splitlines()[-40:]), file=sys.stderr)
        sys.exit(f"{logfile.name} failed with exit status {result.returncode}")
    print(f"{logfile.name} passed in {time.monotonic()-start:.1f}s", flush=True)
    return data


def inspect_reports(profile, text, names):
    """Module builds may emit #print axioms before the final inventory."""
    inventory = list(re.finditer(
        r"^INVENTORY modules=(\d+) declarations=(\d+) proofs=(\d+) external=(\d+) axioms=(\d+)$",
        text, re.MULTILINE))
    if len(inventory) != 1:
        sys.exit(f"Expected a single inventory for {profile}")
    counts = inventory[0]
    if int(counts[5]) != len(EXTERNAL):
        sys.exit(f"Wrong axiom inventory size for {profile}")
    size = int(counts[2])
    if (int(counts[1]) < 1 or not 0 < int(counts[3]) <= size
            or not len(EXTERNAL) <= int(counts[4]) <= size):
        sys.exit(f"Inconsistent inventory counts for {profile}")
    modules, final = text[:counts.start()], text[counts.end():]
    closure = re.findall(r"^FalconQ64 source closure sha256 ([a-f0-9]{64})$", final, re.MULTILINE)
    marker = f"Checked axiom allowlist for {len(names)} declarations"
    if len(closure) != 1 or final.splitlines().count(marker) != 1:
        sys.exit(f"Missing verification data for {profile}")
    finished = f"ok {profile} ({counts[1]} dependencies and targets)"
    if final.splitlines().count(finished) != 1 or final.rstrip().splitlines()[-1] != finished:
        sys.exit(f"Missing build completion for {profile}")
    if "sorryAx" in text:
        sys.exit(f"Unproved declaration in {profile}")
    earlier = REPORT.findall(modules)
    if earlier:
        audit_axioms([name for name, _ in earlier], modules)
    audit_axioms(names, final)
    axioms = {name: sorted(s.strip() for s in value.split(",") if s.strip())
              for name, value in REPORT.findall(final)}
    if list(axioms) != names:
        sys.exit(f"Unexpected axiom report for {profile}")
    for name, value in earlier:
        if name in axioms and set(axioms[name]) != {s.strip() for s in value.split(",") if s.strip()}:
            sys.exit(f"Inconsistent module and inventory reports for {name}")
    # A cached module emits no compiler diagnostics. Count only this run's
    # warning headers, excluding hints that quote the original diagnostic.
    warnings = len(re.findall(
        r"^(?:[^\r\n]*\.lean:\d+:\d+:[ \t]*)?warning(?:\([^\r\n)]*\))?:", text, re.MULTILINE))
    print(profile, counts[0], f"warnings={warnings}", flush=True)
    return {"root_sha256": closure[0], "modules": int(counts[1]),
            "lean_warnings": warnings,
            "declarations": int(counts[2]), "theorems": int(counts[3]),
            "declarations_using_external_interface": int(counts[4]),
            "project_axioms": int(counts[5]), "module_axiom_reports": len(earlier),
            "printed_axioms": axioms}


def inspect_build(profile, text, names, *, fresh=False):
    inspected = inspect_reports(profile, text, names)
    compiled = re.findall(r"^built (FalconQ64[.\w]*) \(", text, re.MULTILINE)
    if len(set(compiled)) != len(compiled) or len(compiled) > inspected["modules"]:
        sys.exit(f"Unexpected compilation list for {profile}")
    if fresh and len(compiled) != inspected["modules"]:
        sys.exit(f"Incomplete clean build for {profile}")
    inspected["compiled_modules"] = len(compiled)
    axioms = inspected["printed_axioms"]
    finals = ["Inputs.full", "Inputs.paper", "Oracle.paper", "Inputs.integer", "Oracle.integer",
              "Inputs.theorem5", "Oracle.theorem5", "Inputs.theorem5_reached", "Oracle.theorem5_reached"]
    requests = [f"{f}_{n}" for f in finals for n in (512, 1024)]
    requests.extend(["Inputs.theorem5_public", "Oracle.theorem5_public"])
    for request in requests:
        entry = f"FalconQ64.Refine.FullRust.Forgery.{request}"
        if entry not in axioms or set(axioms[entry]) != STANDARD | EXTERNAL:
            sys.exit(f"Unexpected final trust boundary for {entry}")
    return inspected


def replay(profile, cache, report):
    lib = subprocess.check_output(
        [sys.executable, "-B", str(ROOT / "scripts/mathlib_support.py")], text=True).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(
        (str(cache / profile), lib, os.environ["LEAN_PATH"])))
    env.setdefault("LEAN_NUM_THREADS", "2")
    log = run(["leanchecker", "--fresh", "--verbose", "FalconQ64"],
              report / f"replay-{profile}.log", env)
    if "replaying FalconQ64 with --fresh" not in log:
        sys.exit(f"No kernel replay marker for {profile}")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=3)
    parser.add_argument("--lean-only", action="store_true",
                        help="audit the included sources without accessing either sibling repository")
    parser.add_argument("--fresh", action="store_true",
                        help="create a new empty project cache and compile all modules twice")
    parser.add_argument("--cache", help="named .build subdirectory, e.g. to resume an interrupted run")
    parser.add_argument("--replay", action="store_true",
                        help="also replay the complete environment into an empty kernel using leanchecker")
    args = parser.parse_args()
    if not os.environ.get("LEAN_PATH"):
        parser.error("enter the Aeneas Lean environment first")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.cache and not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_-]*", args.cache):
        parser.error("invalid cache name")
    os.environ["LEAN_PATH"] = os.pathsep.join(
        str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p)
    os.chdir(ROOT)
    sources = source_manifest.snapshot()
    source_manifest.check(sources)
    graph = source_graph.audit()
    build = ROOT / ".build"
    build.mkdir(exist_ok=True)
    if args.fresh:
        if args.cache:
            cache = build / args.cache
            if cache.exists():
                parser.error("--fresh needs an empty new directory, omit --fresh to resume")
            cache.mkdir()
        else:
            cache = Path(tempfile.mkdtemp(dir=build, prefix="clean-"))
    else:
        cache = build / args.cache if args.cache else build
        cache.mkdir(exist_ok=True)
    if not cache.resolve().is_relative_to(ROOT):
        parser.error("the cache must be inside the project")
    print(f"Cache {cache.relative_to(ROOT)}", flush=True)
    reports = cache / "reports"
    reports.mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(dir=reports, prefix="verification-"))
    lean = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "4.36.0-rc2" not in lean:
        sys.exit(f"Expected the version in lean-toolchain, got {lean}")
    result = {"lean": lean, "source_graph": graph, "tools": tools_report(not args.lean_only),
              "sources_sha256": sha256(sources).hexdigest(),
              "profiles": {}, "clean_project_build": args.fresh,
              "checked_extraction": not args.lean_only, "fresh_kernel_replay": args.replay}
    if not args.lean_only:
        check_paper.pinned_inputs()
        result.update(paper=check_paper.PAPER, rust=check_paper.RUST, rust_tree=check_paper.TREE,
                      paper_sha256=check_paper.FILES)
        log = run(["bash", "scripts/extract_full.sh", "--check"], out / "extraction.log")
        for profile in PROFILES:
            if f"{profile} verified against {check_paper.RUST}" not in log:
                sys.exit(f"Missing extraction result for {profile}")
    for profile in PROFILES:
        names = read_declarations(profile)
        command = [sys.executable, "-B", "-u", "scripts/full_build.py", profile, "FalconQ64",
                   "-j", str(args.jobs), "--audit", "--inventory"]
        if cache != build:
            command.extend(["--cache", cache.name])
        if args.fresh or args.cache:
            command.append("--no-reuse")
        log = run(command + ["--axioms", *names], out / f"build-{profile}.log")
        inspected = inspect_build(profile, log, names, fresh=args.fresh)
        if inspected["modules"] != graph["builds"][profile]["modules"]:
            sys.exit(f"Imported module count changed for {profile}")
        result["profiles"][profile] = inspected
    result["interfaces"] = compare_profiles.check(cache, out, result["profiles"])
    if args.replay:
        for profile in PROFILES:
            replay(profile, cache, out)
    source_manifest.check(sources)
    if source_manifest.snapshot() != sources:
        sys.exit("Source files changed during verification")
    result["finished_utc"] = datetime.now(timezone.utc).isoformat()
    report = out / "verification.json"
    report.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    print(f"Both profiles verified. Report in {report.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
