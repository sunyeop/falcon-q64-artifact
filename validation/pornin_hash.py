"""Check that our expansion stores the same hash of f and g as Pornin's.

Pornin's expand_skey (c-fn-dsa-fx32.64 at the revision pinned in
benchmarks/table1/inputs.json) stores hashed_fg = SHAKE256(f || g)[0:40], the
hash of the encoded f and g of the secret key, at the end of its expanded key.
For each of the 16 test keys this script compares that value, read from
Pornin's expanded key, with the last 40 bytes of our expanded key and with
SHAKE256(f || g)[0:40] computed here. Usage: pornin_hash.py --pornin CLONE
"""
import argparse
import ctypes
import hashlib
import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ARTIFACT = HERE.parent
sys.path.insert(0, str(ARTIFACT / "benchmarks/table1"))
from comparators import PINS, PORNIN_UNITS, export  # noqa: E402

DRIVER = r'''
#include <stdio.h>
#include <stdlib.h>
#include "fndsa.h"
int main(int argc, char **argv)
{
    for (int a = 1; a < argc; a++) {
        FILE *f = fopen(argv[a], "rb");
        static unsigned char sk[4096];
        size_t sl = fread(sk, 1, sizeof sk, f);
        fclose(f);
        unsigned logn = sk[0] & 15;
        size_t len = FNDSA_EXP_KEY_SIZE(logn);
        unsigned char *buf = malloc(len);
        unsigned char *ek = fndsa_expand_signkey(sk, sl, buf, len);
        if (!ek) return 1;
        const unsigned char *hashed_fg = ek + 1 + ((size_t)(3 * logn + 25) << logn) + 64;
        for (int i = 0; i < 40; i++) printf("%02x", hashed_fg[i]);
        printf("\n");
        free(buf);
    }
    return 0;
}
'''


def main(args):
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    cc = args.cc
    keys = [ARTIFACT / f"implementation/keys/case_{n}_{i:02}/key_{n}.bin" for n in (512, 1024) for i in range(8)]
    with TemporaryDirectory(prefix="falcon-pornin-hash-") as td:
        work = Path(td)
        p = export(args.pornin, PINS["pornin"], work / "pornin")
        (work / "driver.c").write_text(DRIVER)
        subprocess.run([cc, "-O2", "-I", str(p), str(work / "driver.c"), *[str(p / (u + ".c")) for u in PORNIN_UNITS],
                        "-o", str(work / "pornin_hash")], check=True)
        theirs = subprocess.check_output([str(work / "pornin_hash"), *map(str, keys)], text=True).split()
        if len(theirs) != len(keys):
            raise RuntimeError(f"Expected {len(keys)} hashes, got {len(theirs)}")
        build = work / "ours"
        subprocess.run(["make", "-s", "-j4", "-C", str(ARTIFACT / "implementation/c"), "CC=" + cc,
                        "SIMD=0", "SCALAR_DECODER=0", "SAMPLER=shared",
                        "BUILD=" + str(build), str(build / "libfalcon_q64.so")], check=True)
        lib = ctypes.CDLL(str(build / "libfalcon_q64.so"))
        fun = lib.falcon_prepare_q64
        fun.argtypes, fun.restype = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t], ctypes.c_int
        same = 0
        for path, pornin in zip(keys, theirs):
            sk = path.read_bytes()
            n = 1 << (sk[0] & 15)
            field = n * {512: 6, 1024: 5}[n] // 8
            length = 105 + 14 * n + 8 * (n + (n.bit_length() - 2) * n // 4)
            out = ctypes.create_string_buffer(length)
            if fun(sk, len(sk), out, length) != 1:
                raise RuntimeError(f"Expansion failed for {path.parent.name}")
            ours = out.raw[-40:].hex()
            direct = hashlib.shake_256(sk[1:1 + 2 * field]).digest(40).hex()
            ok = ours == pornin == direct
            same += ok
            if not ok:
                print(f"{path.parent.name}: ours {ours}, Pornin {pornin}, SHAKE256(f||g) {direct}")
        print(f"{same} of {len(keys)} keys: our stored hash of f and g equals Pornin's hashed_fg and SHAKE256(f || g)[0:40]")
        if same != len(keys):
            raise SystemExit(1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--pornin", type=Path, required=True, help="git clone of c-fn-dsa-fx32.64")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    main(parser.parse_args())
