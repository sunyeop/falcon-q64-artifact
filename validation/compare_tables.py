"""Compare the constant tables and the coordinate conversion of C and Rust.

The C program implementation/c/test/table_dump.c and the Rust test
dump_tables_and_conversion (implementation/rust/src/table_dump.rs) write the
same tables, word by word in decimal: the transform tables of key expansion
(q_inverse, q_scale, lift_forward, lift_inverse, lift_scale, q64_wr, q64_wi,
q64_pr), the rotation and slope words of the traversal (x_SIN, slopes), the
transform tables modulo q and q' (mq_GM, mq_iGM, mq2_GM, mq2_iGM) and the
degree constants (V-, V+, w_s). The leaf interval layouts are read from the C
source. Every table must be identical in the portable and the AVX2 C builds
and in Rust; the script prints the SHA-256 of each table line.

The conversion lines show the full 16-bit word maps used for signed inputs.
On -p < z <= p these give the canonical representative in [1, p].
The moduli are p = q' = 18433 (mq2poly_signed_to_mod in C, mq2::signed_to_int
in Rust) and p = q = 12289 (mqpoly_signed_to_int, mq::signed_to_int):
    f_p(z) = z                       for z >= 1,
    f_p(z) = p + z                   for -p < z <= 0,
    f_p(z) = (2^16 + p + z) mod 2^16 for z <= -p (so f_p(-p) = 0).
The script checks f_p at every 16-bit z for Rust and the portable C build. The
AVX2 build runs the SIMD paths of c-fn-dsa; they must agree with f_p on the
inputs that occur: modulo q', the sampled coordinates in the guard range
[-32766, 32765] and the centered products in [-6144, 6144]; modulo q, the
centered values in [-9216, 9216]. The only permitted SIMD difference across
all 16-bit inputs is at -32768. Usage: compare_tables.py [--cc CC] [--out DIR]
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
# Modulus and range of the inputs that occur, for each conversion.
CONVERSIONS = {"conversion.mq2_signed_to_int": (18433, (-32766, 32765)),
               "conversion.mq_signed_to_int": (12289, (-9216, 9216))}


def run(cmd, cwd=None, env=None):
    return subprocess.run([str(c) for c in cmd], cwd=cwd, env=env, check=True,
                          stdout=subprocess.PIPE, text=True).stdout


def parse(path):
    tables = {}
    for line in path.read_text().splitlines():
        name, *words = line.split()
        tables[name] = [int(w) for w in words]
    return tables


def leaf_starts(code):
    text = (code / "c/src/direct_leaf_group.c").read_text()
    out = {}
    for n in (512, 1024):
        body = re.search(rf"leaf_starts_{n}\[36\] = \{{([^}}]*)\}}", text).group(1)
        out[f"leaf.starts_{n}"] = [int(w) for w in body.replace(",", " ").split()]
    return out


def conversion(p, z):
    if z >= 1:
        return z
    if z > -p:
        return p + z
    return ((1 << 16) + p + z) & 0xFFFF


def line_hash(name, words):
    return hashlib.sha256((name + "".join(f" {w}" for w in words)).encode()).hexdigest()


def supports_v3(cc, work):
    probe = work / "v3.c"
    probe.write_text("int main(void){return !__builtin_cpu_supports(\"x86-64-v3\");}\n")
    if subprocess.run([cc, str(probe), "-o", str(work / "v3")]).returncode:
        return False
    return subprocess.run([str(work / "v3")]).returncode == 0


def main(args):
    with TemporaryDirectory(prefix="falcon-tables-") as td:
        work = Path(td)
        code = work / "implementation"
        shutil.copytree(HERE.parent / "implementation", code,
                        ignore=shutil.ignore_patterns("build", "target", "__pycache__"))
        dumps = {}
        profiles = ["0"]
        if not args.portable_only:
            if not supports_v3(args.cc, work):
                raise SystemExit("the CPU lacks x86-64-v3; pass --portable-only to test the portable build alone")
            profiles.append("auto")
        for simd in profiles:
            build = work / f"c-{simd}"
            run(["make", "-s", "-j4", "-C", code / "c", "CC=" + args.cc, "SIMD=" + simd,
                 "SCALAR_DECODER=0", "SAMPLER=shared", "BUILD=" + str(build),
                 str(build / "table_dump")])
            run([build / "table_dump", work / f"c-{simd}.txt"])
            dumps["C portable" if simd == "0" else "C AVX2"] = parse(work / f"c-{simd}.txt")
        env = dict(os.environ, FALCON_TABLE_DUMP=str(work / "rust.txt"), CARGO_TARGET_DIR=str(work / "target"))
        run(["cargo", "test", "--release", "--locked", "--offline", "--lib",
             "table_dump::dump_tables_and_conversion", "--", "--ignored", "--exact"],
            cwd=code / "rust", env=env)
        dumps["Rust"] = parse(work / "rust.txt")
        starts = leaf_starts(code)
        for d in dumps:
            if d != "Rust":
                dumps[d].update(starts)

    reference = dumps["Rust"]
    names = [k for k in reference if not k.startswith("conversion.")]
    record = dict(tables={}, conversion={})
    ok = True
    for name in names:
        same = all(d.get(name) == reference[name] for d in dumps.values())
        ok &= same
        h = line_hash(name, reference[name])
        record["tables"][name] = dict(words=len(reference[name]), sha256=h, identical=same)
        print(f"{name}: {len(reference[name])} words, SHA-256 {h}, "
              f"{'identical in ' + ', '.join(dumps) if same else 'DIFFERENT'}")
    for name in sorted(set().union(*dumps.values()) - set(reference)):
        print(f"{name}: missing in Rust")
        ok = False

    for key, (p, (lo, hi)) in CONVERSIONS.items():
        expected = [conversion(p, z) for z in range(-32768, 32768)]
        record["conversion"][key] = {}
        for label, d in dumps.items():
            if len(d.get(key, [])) != 65536:
                raise SystemExit(f"{label}: {key} has {len(d.get(key, []))} values, expected 65536")
            diff = [z for z, a, b in zip(range(-32768, 32768), d[key], expected) if a != b]
            inside = [z for z in diff if lo <= z <= hi]
            record["conversion"][key][label] = dict(differs_from_f_at=diff, sha256=line_hash(key, d[key]))
            print(f"{label} {key} (p = {p}): equals f_p at {65536 - len(diff)} of 65536 inputs"
                  + (f", differs at {diff[:8]}" if diff else "")
                  + f"; equals f_p on [{lo}, {hi}]: {'yes' if not inside else 'NO'}")
            ok &= not inside
            ok &= not diff or (label == "C AVX2" and diff == [-32768])
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "tables.json").write_text(json.dumps(record, indent=2) + "\n")
    print("tables and conversion match" if ok else "tables or conversion DIFFER")
    if not ok:
        raise SystemExit(1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--portable-only", action="store_true", help="Test only the portable C build")
    parser.add_argument("--out", type=Path, help="Directory for the JSON record")
    main(parser.parse_args())
