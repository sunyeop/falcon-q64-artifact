"""Check the numerical inequalities in reference_fft.md using the official ZIP."""

import argparse
from fractions import Fraction
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
from urllib.request import urlopen
from zipfile import ZipFile

from flint import arb, ctx, fmpq


ARCHIVE_URL = "https://falcon-sign.info/Falcon-impl-20211101.zip"
ARCHIVE_SHA256 = "d9f982bd825b9903b57b686d6d26018dac173a1dff09f224cc39302f9d85a595"
PREFIX = "Falcon-impl-20211101/"


def read_native_table(archive):
    if sha256(archive).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("Unexpected Falcon reference archive checksum")
    with ZipFile(BytesIO(archive)) as z:
        source = z.read(PREFIX + "fpr.c").decode("ascii")
        header = z.read(PREFIX + "fpr.h").decode("ascii")
    marker = "const fpr fpr_gm_tab[] = {"
    table = source.rsplit(marker, 1)[1].split("};", 1)[0]
    entries = re.findall(r"\{\s*([-0-9.]+)\s*\}", table)
    assert len(entries) == 2048
    threshold = re.search(r"fpr_bnorm_max\s*=\s*\{\s*([0-9.]+)\s*\}", header)
    assert threshold and threshold[1] == "16822.4121"
    return entries, Fraction.from_float(float(threshold[1]))


def check_twiddles(entries):
    ctx.prec = 224
    for index in range(1, 1024):
        reversed_index = int(format(index, "010b")[::-1], 2)
        angle = arb.pi() * reversed_index / 1024
        pair = entries[2 * index : 2 * index + 2]
        for literal, exact_value in zip(pair, (angle.cos(), angle.sin())):
            numerator, denominator = float(literal).as_integer_ratio()
            rounded_value = arb(fmpq(numerator, denominator))
            assert abs(rounded_value - exact_value) < arb(2) ** -53


def check_error_bounds(threshold):
    u = Fraction(1, 2**53)
    eta = (1 + 64 * u) ** 9 - 1
    assert eta < Fraction(1, 2**43)
    assert 23 * (130 * eta + Fraction(1, 2**960)) < Fraction(1, 2**31)
    assert Fraction(12289**2, 2 * (127 * 1024) ** 2) > Fraction(1, 16) ** 2
    assert (Fraction(1, 16) - Fraction(1, 2**31)) ** 2 > Fraction(1, 512)
    inverse_loss = 1 - (1 - 32 * u) * (1 - eta) + u
    assert inverse_loss < Fraction(1, 2**43)
    sum_loss = 1 - (1 - u) ** 2049 + u
    assert sum_loss < Fraction(1, 2**41)
    assert 1 - (1 - inverse_loss) ** 2 * (1 - sum_loss) < Fraction(1, 2**39)
    bound = ((threshold + Fraction(1, 2**800))
             * (1 + Fraction(1, 2**27)) ** 2 / (1 - Fraction(1, 2**39)))
    assert bound < Fraction("16822.412350705")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="local Falcon-impl-20211101.zip")
    args = parser.parse_args()
    if args.archive:
        archive = args.archive.read_bytes()
    else:
        with urlopen(ARCHIVE_URL, timeout=30) as response:
            archive = response.read()
    entries, threshold = read_native_table(archive)
    check_twiddles(entries)
    check_error_bounds(threshold)
    print("Checked 2,046 twiddle components and the scalar reference bound T < 16822.412350705.")
