"""Bit-exact Python model of the SamplerZAC leaf (test only, no C code).

A 376-byte block holds 128 20-bit prefixes (320 bytes, little-endian) and
seven 64-bit reserve words. Each prefix selects an interval of the degree's
layout (descriptor: signed offset and the cell index within the interval);
a draw compares the cell with the upper endpoint of the interval's Gaussian
mass for the center fraction and the inverse width, and on equality reads
the next reserve word (all ones after the seventh). The result is the offset
from floor(center): `flip` (1 if the fraction is at least one half) plus or
minus the selected interval offset. The constants are those of
implementation/c/src/direct_leaf_group.c; benchmarks/table1/hybrid_check.py
uses this model as the independent reference for Pornin+SamplerZAC.
"""
M64 = (1 << 64) - 1
STARTS = {9: [*range(23), 24, 28, 39, 66, 129, 266, 540, 1045, 1904, 3250, 5194, 7837, 11603],
          10: [*range(23), 24, 29, 42, 73, 144, 294, 587, 1116, 2001, 3369, 5322, 7965, 11708]}
POLY = [18446744073709550324, 399572145162490215, 4327536027821671, 31246030782652, 169195038448, 725120990]
WIDTH_SQUARE = 13306513097844322492
WIDTH_SCALE = 7359186146747302452


def high(a, b):
    return (a * b) >> 64


def interval(prefix, logn):
    starts = STARTS[logn]
    return max(i for i in range(36) if 64 * starts[i] <= prefix)


def interval_offset(j):
    return (1 if j & 1 else -1) * (18 - j // 2)


def descriptor(prefix, logn):
    j = interval(prefix, logn)
    return ((interval_offset(j) & 0xff) << 24) | (prefix - 64 * STARTS[logn][j])


def endpoint(width, center, offset):
    """Upper endpoint (integer part, fraction) of the interval with this offset."""
    scaled = high(high(width, width), WIDTH_SQUARE)
    scale = high(width, WIDTH_SCALE)
    flip = center >> 63
    d = ((-center) & M64) if flip else center
    sd = (((offset & 0xff) << 58) - (d >> 6)) & M64
    dist = ((-sd) & M64) if sd >> 63 else sd
    y = high(high(dist, dist), scaled)
    power = y >> 52
    t = (y << 12) & M64
    q0 = POLY[0] - high(t, POLY[1]); q2 = POLY[2] - high(t, POLY[3]); q4 = POLY[4] - high(t, POLY[5])
    s = high(t, t)
    u = q0 + high(s, q2 + high(s, q4))
    for _ in range(5):
        u = high(u, u)
    m = high(scale, u)
    total = (m << 20 >> power) if power < 84 else 0
    return total >> 64, total & M64


def draw(width, center, cell, reserve, used):
    """Offset from floor(center) and the new reserve count."""
    flip = center >> 63
    hi, lo = endpoint(width, center, cell >> 24)
    rel = cell & 0xfffff
    equal = rel == hi
    tail = reserve[used] if used < 7 else M64
    take = rel < hi or (equal and tail < lo)
    off = ((cell >> 24) ^ 128) - 128
    chosen = off if take else 0
    return flip + (-chosen if flip else chosen), used + equal


def unpack_block(raw):
    if len(raw) != 376:
        raise ValueError("expected a 376-byte shared sampler block")
    bits = int.from_bytes(raw[:320], "little")
    prefixes = [(bits >> (20 * i)) & 0xfffff for i in range(128)]
    reserve = [int.from_bytes(raw[320 + 8 * i:328 + 8 * i], "little") for i in range(7)]
    return prefixes, reserve


def pack_block(prefixes, reserve):
    v = 0
    for i, p in enumerate(prefixes):
        v |= p << (20 * i)
    return v.to_bytes(320, "little") + b"".join(r.to_bytes(8, "little") for r in reserve)
