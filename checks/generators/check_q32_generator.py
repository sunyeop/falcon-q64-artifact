"""Transfer an older Q32.32 Falcon key-generator cutoff to the exact norm T.

This is an arithmetic corollary of the manuscript's section
"Norm bounds for implementations of Falcon key generation" (paragraph
"The earlier Q32.32 norm test in ntrugen"). It assumes that scalar Q32.32 model,
the stated degree and S bound, bounded F,G, and the exact NTRU identity.
The old encoded threshold occurs in pornin/ntrugen (tag 2023/290, src/
ng_falcon.c) and fixed-point-fndsa/fixed-point-c (ad1e5bf7, ntrugen/src/
ng_falcon.c). The refinement below needs no extra filter specific to CRYPTO.
Pass --check-twiddles to independently verify the two public source tables
against rigorous enclosures for the unit roots (requires python-flint).
"""

import argparse
from fractions import Fraction
from math import ceil, isqrt


Q = 12289
UNIT = Fraction(1, 2**32)
FFT_ERROR = Fraction(1, 2**16)
OLD_CUTOFF = 72251709809335


def sqrt_upper(value):
    return Fraction(isqrt(int(value * 2**160)) + 1, 2**80)


def upper_bound(n, radius):
    """Upper bound on T, given that the norm of each exact frequency is >= radius."""
    accepted_norm = sqrt_upper((OLD_CUTOFF + 2 * n) * UNIT)
    inverse_error = 552 * UNIT
    inverse_relative_error = 10 * UNIT
    forward_error = Q * UNIT * (130 + FFT_ERROR) / 2 + 2 * UNIT
    return ((1 + FFT_ERROR / radius)
            * ((accepted_norm + inverse_error) / (1 - inverse_relative_error)
               + forward_error))**2


def upward_six(value):
    micro = ceil(value * 1_000_000)
    return f"{micro // 1_000_000}.{micro % 1_000_000:06d}"


def check_degree(n):
    first = upper_bound(n, Fraction(Q, 127 * n))
    assert first < 16828
    # N*T = sum_j q^2/a_j. Each summand is positive, hence
    # sqrt(a_j) >= q/sqrt(N*T) > 4 using the first bound on T.
    assert Q**2 > 4**2 * (n // 2) * first
    refined = upper_bound(n, Fraction(4))
    assert refined < Fraction("16822.588802") < 16823
    print(f"n={n}: first T < {upward_six(first)}, "
          f"refined T < {upward_six(refined)}")


def check_twiddles():
    import re
    from urllib.request import urlopen
    from flint import arb, ctx

    sources = (
        "pornin/ntrugen/0f287b7863e5a0183b4df730d6131f0e9365e08b/src",
        "fixed-point-fndsa/fixed-point-c/ad1e5bf7714d53230ad457364db8a46a1b459c94/ntrugen/src",
    )
    ctx.prec = 192
    for source in sources:
        url = "https://raw.githubusercontent.com/" + source + "/ng_fxp.c"
        with urlopen(url, timeout=20) as response:
            text = response.read().decode("utf8")
        table = text.split("GM_TAB[1024] = {", 1)[1].split("};", 1)[0]
        entries = re.findall(r"FXC\(\s*(\d+)ull,\s*(\d+)ull\)", table, re.I)
        assert len(entries) == 1024
        for index, pair in enumerate(entries):
            real, imag = ((int(word) + 2**63) % 2**64 - 2**63 for word in pair)
            angle = arb.pi() * int(f"{index:010b}"[::-1], 2) / 1024
            re_error = arb(real) / 2**32 - angle.cos()
            im_error = arb(imag) / 2**32 - angle.sin()
            assert re_error**2 + im_error**2 < arb(1) / 2**64
        print(f"{source}: all 1024 complex twiddle errors < 2^-32")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-twiddles", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for degree in (512, 1024):
        check_degree(degree)
    if args.check_twiddles:
        check_twiddles()
