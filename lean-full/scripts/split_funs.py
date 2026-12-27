"""Split the Aeneas output `Funs.aeneas` into part files that Lean can compile.

Compiling the 12 000-line `Funs.lean` in one Lean process needs more than
31 GB. This script cuts it at declaration boundaries, without changing any
declaration, into `Generated/Funs/P000.lean`, `P001.lean`, ... Each part
imports the previous one, and `Generated/Funs.lean` imports the last. The text
of the declarations is byte-for-byte that of Aeneas; `--check` verifies this.

    python3 scripts/split_funs.py            write the parts
    python3 scripts/split_funs.py --check    compare the parts with Funs.aeneas
"""
import re
import sys
from pathlib import Path

GENERATED = Path(__file__).resolve().parents[1] / "FalconQ64/Generated"
LIMIT = 250          # lines per part, a declaration is never cut
OPEN, CLOSE = "namespace falcon_scalar\n", "end falcon_scalar\n"


def pieces():
    text = (GENERATED / "Funs.aeneas").read_text(encoding="utf-8")
    start = text.index(OPEN) + len(OPEN)
    end = text.rindex(CLOSE)
    header, body = text[:start], text[start:end]
    # A declaration starts with its documentation comment in column zero.
    starts = [m.start() for m in re.finditer(r"(?m)^/-- ", body)]
    assert body[:starts[0]].strip() == ""
    decls = [body[a:b] for a, b in zip(starts, starts[1:] + [len(body)])]
    assert "".join(decls) == body[starts[0]:]
    parts, current, lines = [], [], 0
    for decl in decls:
        count = decl.count("\n")
        if current and lines + count > LIMIT:
            parts.append(current)
            current, lines = [], 0
        current.append(decl)
        lines += count
    parts.append(current)
    return header, parts, body[starts[0]:]


def part_text(header, index, decls):
    previous = f"public import FalconQ64.Generated.Funs.P{index - 1:03d}\n" if index else ""
    anchor = "public import FalconQ64.Generated.FunsExternal\n"
    assert header.count(anchor) == 1
    return header.replace(anchor, anchor + previous) + "\n" + "".join(decls) + CLOSE


def main():
    header, parts, body = pieces()
    folder = GENERATED / "Funs"
    if "--check" in sys.argv:
        joined = ""
        for index, decls in enumerate(parts):
            text = (folder / f"P{index:03d}.lean").read_text(encoding="utf-8")
            assert text == part_text(header, index, decls), index
            joined += "".join(decls)
        assert joined == body
        assert len(list(folder.glob("P*.lean"))) == len(parts)
        print(f"{len(parts)} parts match Funs.aeneas")
        return
    folder.mkdir(exist_ok=True)
    for old in folder.glob("P*.lean"):
        old.unlink()
    for index, decls in enumerate(parts):
        (folder / f"P{index:03d}.lean").write_text(part_text(header, index, decls), encoding="utf-8", newline="\n")
    (GENERATED / "Funs.lean").write_text(
        "-- Entry point of the extracted functions; the parts are written by scripts/split_funs.py.\n"
        "module\n"
        f"public import FalconQ64.Generated.Funs.P{len(parts) - 1:03d}\n", encoding="utf-8", newline="\n")
    print(f"{len(parts)} parts")


if __name__ == "__main__":
    main()
