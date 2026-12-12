"""Read rotation words and bound the norm of a planar rotation."""

from fractions import Fraction as Q
from math import ceil, isqrt
from locations import DATA, IMPLEMENTATION, OUTPUT
from pathlib import Path
import sys
from flint import arb, ctx

HERE = Path(__file__).resolve().parent

import check_center as rec
import check as scalar

ctx.prec = 256

def sqrt_up(value):
    scale = 2**128
    integer = isqrt(value.numerator * scale**2 // value.denominator)
    return Q(integer + (integer**2 * value.denominator < value.numerator * scale**2), scale)

def up(x, digits=36):
    return Q(int((x*10**digits).upper().ceil().unique_fmpz()), 10**digits)

def twiddles():
    data = (DATA/"rotations.bin").read_bytes()
    words = [int.from_bytes(data[i:i+8],"little") for i in range(0,len(data),8)]
    assert len(words) == 512
    errors = [abs(arb(v)/2**64-(arb.pi()*int(f"{j:09b}"[::-1],2)/1024).sin())
              for j,v in enumerate(words)]
    result = {}
    for logn in range(2,11):
        m = 2**logn
        h,q = m//2,m//4
        pairs = [(1,1)] if m==4 else [(h-1-i//2,q+i//2) for i in range(0,q,2)]
        result[m] = max(up(rec.norm(errors[l], errors[r]),40) for l,r in pairs)
        assert result[m]**2 <= Q(1,2**129)
    return result
