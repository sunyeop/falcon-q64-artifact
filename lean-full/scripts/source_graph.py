"""Audit the source modules reached by the two FalconQ64 entry points.

An extraction has to be complete in its own profile. Each checked-in
source must be reached by at least one build. External templates are
retained as extraction evidence only, and may never be imported.
"""
import sys

from full_build import IMPORT, PROFILES, ROOT


def modules(root):
    paths = list((root / "FalconQ64").rglob("*.lean"))
    if (root / "FalconQ64.lean").is_file():
        paths.append(root / "FalconQ64.lean")
    result = {}
    for path in sorted(paths):
        if path.name.endswith("_Template.lean"):
            if (path.parent != root / "FalconQ64/Generated" or
                    path.name not in ("FunsExternal_Template.lean", "TypesExternal_Template.lean")):
                sys.exit(f"Unexpected template {path.relative_to(ROOT)}")
            continue
        module = ".".join(path.relative_to(root).with_suffix("").parts)
        if module in result:
            sys.exit(f"Duplicate source for {module}")
        result[module] = path
    return result


def closure(profile, table, overlay):
    reached = {}
    visiting = set()

    def visit(name):
        if name in reached:
            return
        if name in visiting:
            sys.exit(f"Import cycle at {profile} {name}")
        if name not in table:
            sys.exit(f"Unresolved module {profile} {name}")
        if (name.startswith("FalconQ64.Generated.") and profile != "shared"
                and name not in overlay):
            sys.exit(f"Missing {profile} extraction of {name}")
        visiting.add(name)
        path = table[name]
        for dep in IMPORT.findall(path.read_text(encoding="utf-8")):
            visit(dep)
        visiting.remove(name)
        reached[name] = path

    visit("FalconQ64")
    return reached


def audit():
    base = modules(ROOT)
    seen = set()
    all_sources = set(base.values())
    summary = {}
    common = None
    for profile in PROFILES:
        extra = modules(ROOT / "profiles" / profile)
        if profile == "shared" and extra:
            sys.exit("The shared build uses the source root")
        all_sources.update(extra.values())
        graph = closure(profile, {**base, **extra}, extra)
        generated = sum(n.startswith("FalconQ64.Generated.") for n in graph)
        used = set(graph.values())
        if not set(extra.values()) <= used:
            sys.exit(f"Unused {profile} source overrides")
        common = used if common is None else common & used
        seen.update(used)
        summary[profile] = {"modules": len(graph), "generated": generated,
                            "profile_sources": len(extra)}
        print(f"{profile} uses {len(graph)} modules, {generated} generated or external")
    if all_sources != seen:
        missing = [str(p.relative_to(ROOT)) for p in sorted(all_sources - seen)]
        sys.exit("Unreachable sources\n" + "\n".join(missing))
    print(f"{len(common)} source files shared, {len(seen)} distinct imported paths")
    return {"builds": summary, "shared_paths": len(common), "all_paths": len(seen)}


if __name__ == "__main__":
    audit()
