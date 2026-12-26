"""Check the generator norm bound with exact rational arithmetic."""

from fractions import Fraction as F
from math import ceil, floor, isqrt

Q = 12289


def sqrt_upper(x):
    """Upper dyadic bound on the nonnegative square root."""
    return F(isqrt(floor(x * 2**160)) + 1, 2**80)


def check_generator(n):
    unit = F(1, 2**32)
    fft_error = F(1, 2**16)
    sqrt_n = sqrt_upper(F(n))
    sqrt_pairs = sqrt_upper(F(n, 2))
    growth = (1 + unit)**9
    assert sqrt_pairs * (130 * (growth - 1) + 3 * unit * sqrt_n * growth * F(5, 2)) < fft_error
    radius = F(Q, 127*n)
    eps = fft_error / radius
    denom_min = (radius - fft_error)**2 - 4*unit
    assert denom_min > F(1, 253)
    assert 1 - eps - 4*unit / ((radius - fft_error)*radius) > F(4096, 4097)
    add_forward = Q*unit*(130 + fft_error)/2 + 2*unit
    add_inverse = 552*unit
    rel_inverse = 10*unit
    assert growth - 1 < rel_inverse
    accepted_norm = sqrt_upper((72107278641426 + 2*n)*unit)
    true_norm = (1 + eps) * ((accepted_norm + add_inverse)/(1 - rel_inverse) + add_forward)
    limit = {512: F("16791.544"), 1024: F("16794.255")}[n]
    assert true_norm**2 < limit

    # Before the orthogonal-norm test returns, all intermediate words fit.
    raw_forward = 23*130 + fft_error
    upper_factor = F(4097, 4096)
    point_pre_round = upper_factor * Q / radius
    point_dual = point_pre_round + Q*raw_forward*unit/2 + 2*unit
    rms_dual = upper_factor * 127 * sqrt_upper(F(2*n)) + add_forward
    inv_intermediate = growth * 23 * rms_dual + add_inverse
    assert raw_forward < 2991 and raw_forward**2 < 8940101
    assert 1/denom_min + unit/2 < 253 and point_dual < 196000
    assert 4*raw_forward < 2**31 and Q*raw_forward < 2**31
    assert 2*raw_forward**2 * 2**32 < 2**63
    assert 4*inv_intermediate < 2**31
    assert ((1 + rel_inverse)*rms_dual + add_inverse)**2 < 33049000 < 2**31
    print(f"{n} accepted generator gives T < {ceil(1000 * true_norm**2) / 1000:.3f}")
