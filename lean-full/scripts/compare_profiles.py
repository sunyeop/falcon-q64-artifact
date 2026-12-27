"""Compare the two separately compiled public interfaces.

These are regression checks on Lean's output, not premises of the proofs.
The Lean import audits check the actual proof dependencies in each build.
"""
import os
import re
import subprocess
import sys

from full_build import ROOT, PROFILES

PREFIX = "FalconQ64.Refine.FullRust.Forgery."
PUBLIC = [PREFIX + family + "." + name
          for family in ("Inputs", "Oracle")
          for name in ("theorem5_reached_512", "theorem5_reached_1024",
                       "theorem5_512", "theorem5_1024", "theorem5_public")]
SHAPES = ["FalconQ64.Refine." + name for name in (
    "FullRust.Forgery.Inputs.Theorem5", "FullRust.Forgery.Oracle.Theorem5",
    "FullRust.Forgery.Game.ReachedTests", "FullRust.Public.ByteLive", "FullRust.Public.ByteCall",
    "FullRust.KeyInput", "FullRust.KeyInput.HashFor", "FullExpansion.Preparation",
    "FullRust.Forgery.Game.VerifiedSignatures", "FullRust.Forgery.Game.PublicReplies",
    "FullRust.IdealKey",
)] + ["FalconQ64.Math.FullIdeal.Game.success", "FalconQ64.Math.FullPublicSignature.verify"]
LEAF = "FalconQ64.Refine.FullRust.LeafProfile"
MARKER = re.compile(r"^@@(type|def|explicit) ([^\n]+)\n", re.M)


def commands(names):
    """Also print the public types with implicit arguments and universe levels."""
    preamble = ["import FalconQ64", "import Lean", "open Lean", "set_option maxHeartbeats 0"]
    tasks = [("type", name) for name in names] + [("def", name) for name in SHAPES + [LEAF]]
    tasks.extend(("explicit", name) for name in PUBLIC)
    lines = preamble.copy()
    for kind, name in tasks:
        lines.append(f'run_cmd do IO.println "@@{kind} {name}"')
        if kind == "explicit":
            lines.extend(["set_option pp.all true in", "#check " + name])
        else:
            lines.append(("#print " if kind == "def" else "#check ") + name)
    return tasks, "\n".join(lines) + "\n"


def parse(tasks, text):
    chunks = MARKER.split(text)
    pairs = list(zip(chunks[1::3], chunks[2::3]))
    if pairs != tasks or len(set(pairs)) != len(tasks):
        sys.exit("Unexpected interface report order, count or name")
    records = dict(zip(pairs, (v.strip() for v in chunks[3::3])))
    if chunks[0].strip() or not all(records.values()):
        sys.exit("Unexpected output or empty interface report")
    return records


def compare(a, b, left, right):
    """Keep layout-specific differences visible. Never normalize public conclusions."""
    def require(kind, name):
        key = kind, name
        if key not in a or key not in b or a[key] != b[key]:
            sys.exit(f"Public {kind} missing or different between builds: {name}")

    for name in PUBLIC:
        require("type", name)
        require("explicit", name)
    for name in SHAPES:
        require("def", name)
    leaf = "def", LEAF
    if leaf not in a or leaf not in b or a[leaf] == b[leaf]:
        sys.exit("Expected distinct leaf profiles")
    common = sorted(left.keys() & right.keys())
    if not common or any(left[n] != right[n] for n in common):
        sys.exit("Inconsistent axiom reports for common declarations")
    differences = [n for n in common if a["type", n] != b["type", n]]
    return {"common_axioms": len(common), "public_types": len(PUBLIC),
            "common_definitions": len(SHAPES), "type_differences": differences,
            "profile_definition": LEAF}


def check(cache, reports, profiles):
    support = subprocess.check_output(
        [sys.executable, "-B", str(ROOT / "scripts/mathlib_support.py")], text=True).strip()
    records, ax = [], []
    for profile in PROFILES:
        names = profiles[profile]["printed_axioms"]
        tasks, source = commands(names)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(
            (str(cache / profile), support, os.environ["LEAN_PATH"])))
        log = reports / f"interface-{profile}.log"
        with log.open("w", encoding="utf-8") as stream:
            result = subprocess.run(["lean", "-j2", "--stdin"], cwd=ROOT, env=env,
                                    text=True, input=source, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode != 0:
            sys.exit(f"Lean failed to print the {profile} interface, see {log}")
        records.append(parse(tasks, log.read_text(encoding="utf-8")))
        ax.append(names)
    stats = compare(*records, *ax)
    print("Matched", stats["public_types"], "public types,", stats["common_definitions"],
          "definitions and", stats["common_axioms"], "common axiom lists", flush=True)
    return stats
