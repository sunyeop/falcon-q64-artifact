"""Packed form of the rotation table `TWIDDLE126` for `Generated/FunsExternal.lean`.

The Rust table `implementation/rust/src/preparation/twiddle126.rs` is `[[i128; 2]; 512]`.
A nested Lean literal of it needs more than 31 GB to elaborate, so
`FunsExternal.lean` stores one natural number `TWIDDLE126_bits` and reads word
`k = 2*i + j` (row `i`, column `j`) as the two's-complement value of

    BitVec.ofNat 128 (TWIDDLE126_bits >>> (128 * k))

This script writes the literal between the marker lines of FunsExternal.lean,
or with `--check` verifies that the literal there decodes, with exactly that
formula, to all 1024 words of the Rust file.

To compare against the current working tree, run

    python3 scripts/twiddle126.py --check --rust-file "$ARTIFACT/implementation/rust/src/preparation/twiddle126.rs"

Use bash scripts/extract_full.sh --check to compare with the pinned revision.
Running this script without --check writes the packed literal.
"""
import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RUST = ROOT.parent / "implementation/rust/src/preparation/twiddle126.rs"
if not RUST.exists():
    RUST = ROOT.parent / "falcon-q64-artifact/implementation/rust/src/preparation/twiddle126.rs"
TARGET = ROOT / "FalconQ64/Generated/FunsExternal.lean"
BEGIN = "-- BEGIN TWIDDLE126_bits (scripts/twiddle126.py)\n"
END = "-- END TWIDDLE126_bits\n"


def rust_words(rust_file=RUST):
    source = rust_file.read_text(encoding="utf-8")
    body = source.split("=[", 1)[1].rsplit("];", 1)[0]
    rows = re.findall(r"\[\s*(-?\d+)\s*,\s*(-?\d+)\s*\]", body)
    # Every non-blank character of the body must belong to a parsed row.
    rest = re.sub(r"\[\s*-?\d+\s*,\s*-?\d+\s*\]\s*,?", "", body)
    assert rest.strip() == "", "unparsed text in twiddle126.rs"
    assert len(rows) == 512, len(rows)
    words = [int(x) for row in rows for x in row]
    assert all(-2**127 <= w < 2**127 for w in words)
    return words


def pack(words):
    return sum((w % 2**128) << (128 * k) for k, w in enumerate(words))


def decode(bits, k):
    # The Lean formula: BitVec.ofNat 128 (bits >>> (128*k)), read as a signed word.
    v = (bits >> (128 * k)) % 2**128
    return v - 2**128 if v >= 2**127 else v


def block(bits):
    return (BEGIN + "def preparation.strict_spectrum.TWIDDLE126_bits : Nat :=\n  0x"
            + format(bits, "x") + "\n" + END)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--rust-file", type=Path, default=RUST)
    parser.add_argument("--target", type=Path, default=TARGET)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    words = rust_words(args.rust_file)
    text = args.target.read_text(encoding="utf-8")
    start, end = text.index(BEGIN), text.index(END) + len(END)
    if args.check:
        stored = re.fullmatch(r"def preparation\.strict_spectrum\.TWIDDLE126_bits : Nat :=\n  0x([0-9a-f]+)\n",
                              text[start + len(BEGIN):end - len(END)])
        assert stored, "unexpected text between the markers"
        bits = int(stored[1], 16)
        bad = [k for k in range(1024) if decode(bits, k) != words[k]]
        assert not bad, f"words differ at {bad[:10]}"
        assert bits >> (128 * 1024) == 0, "extra high bits"
        print("TWIDDLE126_bits decodes to all 1024 words of twiddle126.rs")
        return
    bits = pack(words)
    assert all(decode(bits, k) == words[k] for k in range(1024))
    args.target.write_text(text[:start] + block(bits) + text[end:], encoding="utf-8")
    print("wrote", args.target)


if __name__ == "__main__":
    main()
