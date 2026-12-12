"""Certify the expansion and traversal on separately rounded Q64 products."""

from fractions import Fraction as F
from functools import cache
import hashlib
import json
from locations import DATA, IMPLEMENTATION, OUTPUT
from pathlib import Path
import re
import sys


from flint import arb, arb_mat, ctx

HERE = Path(__file__).resolve().parent

import rounded_transfer as rt
from parameter_checks import DIRECT_NORM_LIMIT

tr = rt.tr

Q, S, u, H = tr.Q, tr.S, tr.u, tr.H

a, up = tr.a, tr.up

# Gram coefficient bound: |A_i| <= A_0 = ||f||^2 + ||g||^2 for A = f f* + g g*,
# since a negacyclic shift permutes coefficients up to sign (Cauchy-Schwarz).
GRAM_COEFFICIENT_LIMIT = DIRECT_NORM_LIMIT
# Largest l1 norm of an intermediate linear form of the real transform
# (stated bound, checked below).
TRANSFORM_L1_LIMIT = {512: 326, 1024: 652}

def bitrev(x, bits):
    return int(format(x, f"0{bits}b")[::-1], 2) if bits else 0

def upper_max(values):
    """An enclosure of the maximum (Python max is unsound on overlapping balls)."""
    values = iter(values)
    result = next(values)
    for x in values:
        result = result.max(x)
    return result

def nearest(x):
    """The integer nearest to the real enclosed by x; fails unless it is certain."""
    k = (x + arb(1)/2).floor().unique_fmpz()
    assert k is not None
    return int(k)

@cache
def transform_constants():
    """Constants of the real self-adjoint transform for both degrees.

    Index 1 holds sqrt(2), the factor of the first merge. Index m+j, for
    2 <= m <= 256 and 0 <= j < m, holds the signed s = 1/(2 cos phi) with
    phi = pi(4 rev_m(j)+1)/(4m), the merge factor x/(1+x^2) at x = exp(i phi).
    Each entry is (s, r, b): the enclosure of s, the Q64 word r = R_u(s)/u
    and the tail b = RN((s - r u) 2^96). The corrected product of a word y
    adds floor((floor(y) b + 2^31)/2^32) units of u to the rounded y r u.
    """
    constants = {}

    def entry(s):
        word = nearest(s * H)
        scaled = (s * H - word) * 2**32
        tail = nearest(scaled)
        # |s - r u| < u/2 and |s - r u - b 2^-96| < 2^-97 by the unique rounding.
        assert -2**31 <= tail < 2**31 and abs(scaled - tail) < arb(1)/2
        return s, word, tail

    constants[1] = entry(arb(2).sqrt())
    for lm in range(1, 9):
        m = 1 << lm
        for j in range(m):
            phi = arb.pi() * (4*bitrev(j, lm) + 1) / (4*m)
            constants[m + j] = entry(1 / (2*phi.cos()))
    return constants

# Sources of the transform constants used by the implementation: the
# c-fn-dsa words (RX_SQRT2 and fndsa_RNJ, read by the C code), the C copy
# of RX_SQRT2 and the C tail table, and the Rust words and tails.
TABLE_SOURCES = dict(
    vendor="c/vendor/c-fn-dsa/sign_xpoly.c",
    spectrum_c="c/src/spectrum.c",
    tail_h="c/src/selfadj_tail.h",
    tables_rs="rust/src/preparation/selfadj_tables.rs",
    spectrum_rs="rust/src/preparation/strict_spectrum.rs",
)
# Lines that tie the tables to the products of the transform.
TABLE_USES = dict(
    spectrum_c=('#include "selfadj_tail.h"', "mul_public(xz, d[j + qn], RX_SQRT2, Q64_SQRT2_TAIL);",
                "fndsa_RNJ[j + m];", "q64_rnj_tail[j + m];"),
    spectrum_rs=('include!("selfadj_tables.rs");', "mul_public(d[j + qn], SQRT2, SQRT2_TAIL);",
                 "rnj(j + m);", "[RNJ_LO[i], RNJ_MID[i], RNJ_HI[i]]", "RNJ_TAIL[j + m];"),
)

def limb_word(lo, mid, top):
    """Value of the 96-bit word with unsigned limbs lo, mid and signed top."""
    assert 0 <= lo < 2**32 and 0 <= mid < 2**32 and -2**31 <= top < 2**31
    return lo + (mid << 32) + (top << 64)

def signed32(x):
    assert 0 <= x < 2**32
    return x - 2**32 if x >= 2**31 else x

def between(text, start, end):
    return text.split(start, 1)[1].split(end, 1)[0]

def parse_tables(texts):
    """Words and tails of sqrt(2) and RNJ[] as integers, read from each source."""
    vendor = between(texts["vendor"], "const rx RNJ[] = {", "};")
    vendor_rnj = [limb_word(int(lo), int(mid), int(top)) for lo, mid, top in
                  re.findall(r"\{\s*(\d+),\s*(\d+),\s*(?:\(uint32_t\))?(-?\d+)\s*\}", vendor)]

    def sqrt2_literal(text):
        found = re.findall(r"static const rx RX_SQRT2 = \{\s*(\d+),\s*(\d+),\s*(\d+)\s*\};", text)
        assert len(found) == 1
        return limb_word(*map(int, found[0]))

    tail_h = texts["tail_h"]
    c_sqrt2_tail = re.findall(r"#define Q64_SQRT2_TAIL \(\(int32_t\)(-?\d+)\)", tail_h)
    c_tails = [int(x) for x in re.findall(r"-?\d+", between(tail_h, "q64_rnj_tail[512] = {", "};"))]
    rs = texts["tables_rs"]
    rs_sqrt2 = re.findall(r"const SQRT2: \[u32; 3\] = \[(\d+), (\d+), (\d+)\];", rs)
    rs_sqrt2_tail = re.findall(r"const SQRT2_TAIL: i32 = (-?\d+);", rs)
    # The Rust words are three flat limb arrays (Lean does not compile a nested
    # 512 x 3 array literal); entry i is (RNJ_LO[i], RNJ_MID[i], RNJ_HI[i]).
    limbs = [[int(x) for x in re.findall(r"\d+", between(rs, f"const {name}: [u32; 512] = [", "];"))]
             for name in ("RNJ_LO", "RNJ_MID", "RNJ_HI")]
    rs_rnj = [limb_word(lo, mid, signed32(top)) for lo, mid, top in zip(*limbs)]
    rs_tails = [int(x) for x in re.findall(r"-?\d+", between(rs, "const RNJ_TAIL: [i32; 512] = [", "];"))]
    assert len(c_sqrt2_tail) == len(rs_sqrt2) == len(rs_sqrt2_tail) == 1
    lo, mid, top = map(int, rs_sqrt2[0])
    tables = dict(
        vendor=(sqrt2_literal(texts["vendor"]), None, vendor_rnj, None),
        c=(sqrt2_literal(texts["spectrum_c"]), int(c_sqrt2_tail[0]), None, c_tails),
        rust=(limb_word(lo, mid, signed32(top)), int(rs_sqrt2_tail[0]), rs_rnj, rs_tails),
    )
    assert all(len(t) == 512 for name in tables for t in tables[name][2:] if t is not None)
    return tables

def table_mismatches(texts, constants):
    """Entries of the shipped tables that differ from the regenerated values."""
    tables = parse_tables(texts)
    _, sqrt2_word, sqrt2_tail = constants[1]
    bad = [f"{name} uses: {line}" for name, lines in TABLE_USES.items()
           for line in lines if line not in texts[name]]
    for name, (word, tail, words, tails) in tables.items():
        if word != sqrt2_word:
            bad.append(f"{name} sqrt(2) word")
        if tail is not None and tail != sqrt2_tail:
            bad.append(f"{name} sqrt(2) tail")
        # Entries 0 and 1 of RNJ are not read; their tails are zero.
        for i in range(512):
            if words is not None and i >= 2 and words[i] != constants[i][1]:
                bad.append(f"{name} RNJ[{i}] word")
            if tails is not None and tails[i] != (constants[i][2] if i >= 2 else 0):
                bad.append(f"{name} RNJ[{i}] tail")
    if tables["rust"][2][:2] != tables["vendor"][2][:2]:
        bad.append("rust RNJ[0..2] words")
    return bad

def flip_integer(text, marker, value):
    """text with the first integer token equal to value after marker changed in its low bit."""
    found = re.compile(rf"(?<![\w-]){value}(?!\w)").search(text, text.index(marker) + len(marker))
    assert found is not None
    return text[:found.start()] + str(value ^ 1) + text[found.end():]

@cache
def shipped_tables():
    """Compare the shipped words and tails with the regenerated ones; check that
    perturbed copies of the sources fail the same comparison."""
    texts = {name: (IMPLEMENTATION / path).read_text(encoding="utf-8")
             for name, path in TABLE_SOURCES.items()}
    constants = transform_constants()
    bad = table_mismatches(texts, constants)
    assert not bad, bad
    low = lambda i: constants[i][1] % 2**32
    tail = lambda i: constants[i][2]
    perturbations = [
        ("vendor", "static const rx RX_SQRT2 = {", low(1)),
        ("vendor", "const rx RNJ[] = {", low(2)),
        ("vendor", "const rx RNJ[] = {", low(511)),
        ("spectrum_c", "static const rx RX_SQRT2 = {", low(1)),
        ("tail_h", "#define Q64_SQRT2_TAIL", tail(1)),
        ("tail_h", "q64_rnj_tail[512] = {", tail(2)),
        ("tail_h", "q64_rnj_tail[512] = {", tail(511)),
        ("tables_rs", "const SQRT2: [u32; 3] = [", low(1)),
        ("tables_rs", "const SQRT2_TAIL: i32 =", tail(1)),
        ("tables_rs", "const RNJ_LO: [u32; 512] = [", low(300)),
        ("tables_rs", "const RNJ_MID: [u32; 512] = [", (constants[300][1] >> 32) % 2**32),
        ("tables_rs", "const RNJ_HI: [u32; 512] = [", (constants[511][1] >> 64) % 2**32),
        ("tables_rs", "const RNJ_TAIL: [i32; 512] = [", tail(2)),
        ("tables_rs", "const RNJ_TAIL: [i32; 512] = [", tail(511)),
    ]
    for name, marker, value in perturbations:
        assert table_mismatches(dict(texts, **{name: flip_integer(texts[name], marker, value)}), constants)
    for name, lines in TABLE_USES.items():
        for line in lines:
            assert table_mismatches(dict(texts, **{name: texts[name].replace(line, "")}), constants)
    return len(perturbations)

@cache
def gram_spectrum(n):
    """Error and word ranges of the corrected real transform of A = f f* + g g*.

    The transform reads A_0..A_{N-1}. Integer passes for k = 1, 2, ..., N/4
    add a[i+j-k] to a[i+j+k] (i = N-2k, N-4k, ..., 2k) and double a[k..2k).
    In Q32.64 words, the merge for m = 1, 2, ..., N/2 (k = N/(2m)) maps the
    pair (a[2kj+i], a[2kj+i+k]) to (x + t, x - t), t the corrected product
    of the second word with the constant of index m+j (sqrt(2) for m = 1).
    The forms are run on the identity with the true constants; outputs must
    equal a_j = A(zeta_j), zeta_j = exp(i pi (4 rev_N(j) + 1)/n).
    """
    N = n // 2
    constants = transform_constants()
    rows = [arb_mat(1, N, [int(i == j) for j in range(N)]) for i in range(N)]

    def l1(row):
        return sum((abs(x) for x in row.entries()), arb(0))

    integer_l1 = upper_max(l1(r) for r in rows)
    k = 1
    while k < N // 2:
        for i in range(N - 2*k, 0, -2*k):
            for j in range(k):
                rows[i+j+k] = rows[i+j+k] + rows[i+j-k]
        for j in range(k):
            rows[j+k] = rows[j+k] + rows[j+k]
        integer_l1 = integer_l1.max(upper_max(l1(r) for r in rows))
        k *= 2
    # Rows hold integers so far; the comparisons are exact.
    word_l1 = integer_l1
    # gain[p]: the computed word p is within 2u gain[p] of its exact value.
    gain = [arb(0)] * N
    m, k = 1, N // 2
    while m < N:
        for j in range(m):
            s = constants[m + j][0]
            for i in range(k):
                p = 2*k*j + i
                y = rows[p+k] * s
                word_l1 = word_l1.max(abs(s) * l1(rows[p+k]))
                rows[p], rows[p+k] = rows[p] + y, rows[p] - y
                gain[p] = gain[p+k] = gain[p] + abs(s)*gain[p+k] + 1
        word_l1 = word_l1.max(upper_max(l1(r) for r in rows))
        m, k = 2*m, k // 2
    # a_j = A_0 + 2 sum_{0<i<N} A_i cos(i theta_j) for self-adjoint A. Each
    # coefficient of the exact form is within 2^-149 of this value (the
    # difference ball contains 0 and has radius below 2^-150).
    cosines = [(arb.pi() * t / n).cos() for t in range(2*n)]
    for j, row in enumerate(rows):
        w = 4*bitrev(j, N.bit_length() - 1) + 1
        for i, x in enumerate(row.entries()):
            diff = x - (1 if i == 0 else 2) * cosines[(i*w) % (2*n)]
            assert diff.contains(0) and diff.rad() < arb(2)**-150
    gain_max = upper_max(gain)
    assert all(g >= 1 for g in gain)
    # word_l1 includes integer_l1 and the forms of all products.
    assert word_l1 < TRANSFORM_L1_LIMIT[n]
    assert gain_max < {512: 2696, 1024: 8200}[n]
    # Word ranges. The integer passes run on int32 inputs whose values lie
    # in the int16 range. Every exact intermediate form, including each
    # product s y, is at most A_lim word_l1; computed words add at most
    # 2u gain_max.
    assert GRAM_COEFFICIENT_LIMIT < 2**15 and 2*GRAM_COEFFICIENT_LIMIT < Q**2
    assert GRAM_COEFFICIENT_LIMIT * integer_l1 < 2**31
    magnitude = GRAM_COEFFICIENT_LIMIT * word_l1 + 2*a(u)*gain_max
    # A word y with |y| < 2^31 has k = floor(y), |k| <= |y| + 1. rx_mul
    # rounds y r u to nearest, so its magnitude is below (|s| + u/2)|y| + u/2.
    # The correction t satisfies |t| <= |k|/2 + 1/2 Q64 units, far below 1.
    smax = upper_max(abs(c[0]) for c in constants.values())
    assert (1 + a(u)) * magnitude + 1 < 2**31
    assert (smax + a(u)) * magnitude + 1 < 2**31
    assert (magnitude + 1) * 2**31 + 2**31 < 2**63
    # Local error of a corrected product in units of u: rx_mul rounding 1/2,
    # rounding of k b / 2^32 to nearest 1/2, the omitted (y - k) b / 2^32
    # below |b|/2^32 <= 1/2, and the tail remainder |y| 2^-33.
    local = arb(3)/2 + magnitude / 2**33
    assert local < 2
    # The output error is at most local u gain_j from the products plus
    # N A_lim 2^-149 from the coefficient residual above. Since gain_j >= 1,
    # 2u gain_j covers both.
    assert N * GRAM_COEFFICIENT_LIMIT * arb(2)**-149 <= (2 - local) * a(u)
    shipped_tables()
    evidence = dict(integer_l1=str(up(integer_l1)), word_l1=str(up(word_l1)),
                    gain_max=str(up(gain_max)), word_max=str(up(magnitude)),
                    local_ulps=str(up(local)),
                    tail_max=max(abs(c[2]) for c in constants.values()))
    return 2*a(u)*gain_max, evidence

NEWTON_STEPS = 5
# Sources of the Newton seed words: the c-fn-dsa rx_div_spec and the C and
# Rust root divisions.
SEED_SOURCES = dict(
    vendor_rx="c/vendor/c-fn-dsa/sign_rx.c",
    newton_h="c/src/newton_root.h",
    spectrum_c="c/src/spectrum.c",
    spectrum_rs="rust/src/preparation/strict_spectrum.rs",
)
# Lines that fix the seed formula, the number of steps, the floor_u shift of
# B'_c and the call sites.
SEED_USES = dict(
    newton_h=("q64_u128 x = k48 - ((q64_u128)t + (uint64_t)(((q64_u128)k32 * t + half) >> 64));",
              f"for (unsigned i = 0; i < {NEWTON_STEPS}; ++i) {{",
              "const q64_i128 w = cross >> r->e;"),
    spectrum_c=('#include "newton_root.h"', "newton_root_prepare(admitted);",
                "newton_round_root(b[2 * j], &d);", "newton_round_root(b[2 * j + 1], &d);"),
    spectrum_rs=("let mut x = SEED_48_17 - (t + ((t * u128::from(SEED_32_17_FRACTION) + half) >> 64));",
                 f"while i < {NEWTON_STEPS} {{", "let w = cross >> r.shift;",
                 "root_reciprocal(admitted);", "round_root(cr, &reciprocal);", "round_root(ci, &reciprocal);"),
)
SEED_PATTERNS = dict(
    c_k32=("newton_h", r"const uint64_t k32 = UINT64_C\(0x([0-9A-Fa-f]+)\);"),
    c_k48_high=("newton_h", r"const q64_u128 k48 = \(\(q64_u128\)(\d+) << 64\) \| UINT64_C\(0x[0-9A-Fa-f]+\);"),
    c_k48_low=("newton_h", r"const q64_u128 k48 = \(\(q64_u128\)\d+ << 64\) \| UINT64_C\(0x([0-9A-Fa-f]+)\);"),
    rs_k32=("spectrum_rs", r"const SEED_32_17_FRACTION: u64 = 0x([0-9A-Fa-f_]+);"),
    rs_k48=("spectrum_rs", r"const SEED_48_17: u128 = 0x([0-9A-Fa-f_]+);"),
)

def seed_field(texts, key):
    name, pattern = SEED_PATTERNS[key]
    found = re.findall(pattern, texts[name])
    assert len(found) == 1, key
    return int(found[0].replace("_", ""), 10 if key == "c_k48_high" else 16)

def seed_words(texts):
    """(K32, K48) as Q64 words in each source. The C and Rust copies hold the
    fraction of 32/17, whose integer part 1 the code adds as t."""
    vendor = []
    for name in ("RX_32_17", "RX_48_17"):
        found = re.findall(rf"static const rx {name} = \{{\s*(\d+),\s*(\d+),\s*(\d+)\s*\}};", texts["vendor_rx"])
        assert len(found) == 1
        vendor.append(limb_word(*map(int, found[0])))
    c_low, rs_k32 = seed_field(texts, "c_k32"), seed_field(texts, "rs_k32")
    assert c_low < 2**64 and rs_k32 < 2**64
    return dict(vendor=tuple(vendor),
                c=(H + c_low, (seed_field(texts, "c_k48_high") << 64) + seed_field(texts, "c_k48_low")),
                rust=(H + rs_k32, seed_field(texts, "rs_k48")))

def seed_mismatches(texts):
    """Sources whose seed words differ from the nearest Q64 words of 32/17 and 48/17."""
    exact = ((2*32*H + 17) // 34, (2*48*H + 17) // 34)
    bad = [f"{name} uses: {line}" for name, lines in SEED_USES.items()
           for line in lines if line not in texts[name]]
    return bad + [name for name, words in seed_words(texts).items() if words != exact]

def flip_field(text, pattern):
    """text with the integer captured by pattern changed in its low bit."""
    found = list(re.finditer(pattern, text))
    assert len(found) == 1
    digits = found[0].group(1)
    hexadecimal = "0x(" in pattern
    value = int(digits.replace("_", ""), 16 if hexadecimal else 10) ^ 1
    start, end = found[0].span(1)
    return text[:start] + (format(value, "X") if hexadecimal else str(value)) + text[end:]

@cache
def shipped_seeds():
    """Compare the shipped seed words with the exact values; check that
    perturbed copies of the sources fail the same comparison."""
    texts = {name: (IMPLEMENTATION / path).read_text(encoding="utf-8")
             for name, path in SEED_SOURCES.items()}
    bad = seed_mismatches(texts)
    assert not bad, bad
    for name, pattern in SEED_PATTERNS.values():
        assert seed_mismatches(dict(texts, **{name: flip_field(texts[name], pattern)}))
    for marker in ("static const rx RX_32_17 = {", "static const rx RX_48_17 = {"):
        low = seed_words(texts)["vendor"][0 if "32" in marker else 1] % 2**32
        assert seed_mismatches(dict(texts, vendor_rx=flip_integer(texts["vendor_rx"], marker, low)))
    for name, lines in SEED_USES.items():
        for line in lines:
            assert seed_mismatches(dict(texts, **{name: texts[name].replace(line, "")}))
    return seed_words(texts)["vendor"]

def vendor_seed_words():
    """Q64 words of RX_32_17 and RX_48_17 in the pinned c-fn-dsa rx_div_spec,
    after the comparison with the shipped copies."""
    return shipped_seeds()

@cache
def newton_reciprocal():
    """Error of the normalized Newton reciprocal used by the root division.

    For a represented diagonal a' in (16, 2^24), e = bit_length(floor(a'))
    lies in [5, 24] and v = a'/2^e in [1/2, 1). With t = floor_u(v), the
    seed is x = K48 - R_u(K32 t) and five steps x <- x + R_u((1 - R_u(x t)) x)
    follow, K32 and K48 the Q64 words of 32/17 and 48/17. Returns (d, xmax):
    |1 - t x| <= d and 0 < x <= xmax for the final x, as exact rationals.
    """
    k32_word, k48_word = vendor_seed_words()
    # Both words are the nearest Q64 words of 32/17 and 48/17 (no ties: 17 is odd).
    assert k32_word == (2*32*H + 17) // 34 and k48_word == (2*48*H + 17) // 34
    k32, k48 = k32_word * u, k48_word * u
    # 1 - t x_0 = (1 - K48 t + K32 t^2) + t (R_u(K32 t) - K32 t). The quadratic
    # is extreme on [1/2, 1] at the endpoints or at its vertex K48/(2 K32).
    vertex = k48 / (2*k32)
    assert F(1, 2) < vertex < 1
    quadratic = lambda t: 1 - k48*t + k32*t*t
    d = max(abs(quadratic(t)) for t in (F(1, 2), vertex, F(1))) + u/2
    assert d <= F(1, 17) + 2*u
    for _ in range(NEWTON_STEPS):
        # 1 - R_u(x t) is decoded as a signed 64-bit fraction: |1 - R_u(x t)| <= d + u/2.
        assert d + u/2 < F(1, 16)
        # With y = x t + r1 and x' = x + (1 - y) x + r2, |r1|, |r2| <= u/2:
        # 1 - t x' = (1 - t x)^2 + (1 - (1 - t x)) r1 - t r2, and t < 1.
        d = d*d + (2 + d)*u/2
    assert d < 2*u
    # x = (1 - (1 - t x))/t with t >= 1/2.
    return d, 2*(1 + d)

@cache
def strict_root(n):
    """Inputs (e0, J_root, eta, log_error) of the tree propagation and range evidence.

    The diagonal a' comes from the corrected real transform of the integer A
    (gram_spectrum). The cross term B' comes from the complex Q64 FFT of the
    integer B. Each root component is R_u(x floor_u(B'_c/2^e)) with the
    Newton reciprocal x of newton_reciprocal.
    """
    N = n // 2
    k = n.bit_length() - 2
    tau = a(F(708, 1000) * u)
    local = arb(2).sqrt() * a(u)
    tw = (1 + tau)**k - 1
    # Inputs of the first rotation are integral complex numbers. Products by
    # represented Q64 twiddles are exact, leaving k-1 fresh rounding levels.
    floor = local * sum((2 + tau)**j for j in range(k-1))
    rms = local * sum((arb(2).sqrt() * (1 + tau))**j for j in range(k-1))
    top, square_sum, _, _ = tr.spectral(n)
    amin = arb(Q) / top
    amax = Q * top
    inverse_sum = arb(N * S) / Q**2
    cmax = rt.maximum_long_spectrum(n)
    b2 = (cmax*S - Q**2).sqrt()
    # |a'_j - a_j| <= da for every slot, hence |a'/a - 1| <= eta and
    # |log(a'/a)| <= da/(a(1-eta)); sum 1/a_j^2 <= inverse_sum/amin.
    da, transform = gram_spectrum(n)
    eta = da / amin
    log_error = da * (inverse_sum / amin).sqrt() / (1 - eta)
    # B'/a' - B/a = (dB - (B/a) da_j)/a' with |B_j/a_j|^2 <= cmax/a_j.
    ellmax = (cmax / amin).sqrt()
    ell2 = (cmax * inverse_sum).sqrt()
    db = tw * arb(n).sqrt() * b2 + floor
    db2 = arb(N).sqrt() * (tw*b2 + rms)
    # Root division. With beta = B'_c/2^e = v q'_c (q'_c = B'_c/a'),
    # w = floor_u(beta) and the stored R_u(x w):
    #   x w - q'_c = q'_c (v x - 1) - x (beta - w),
    # where |v x - 1| <= |t x - 1| + (v - t) x <= d + u xmax and
    # 0 <= beta - w < u. Hence |root_c - q'_c| <= rel |q'_c| + flat.
    d, xmax = newton_reciprocal()
    rel = a(d + u*xmax)
    flat = a(u*xmax + u/2)
    quotient = (db + da*ellmax) / (amin*(1-eta))
    e0 = quotient + rel*(ellmax + quotient) + flat
    # Per slot |root_j - q'_j| <= rel |q'_j| + sqrt(2) flat, and
    # (a_j/q)|q'_j| <= |B'_j|/(q(1-eta)) with ||B'||_2 <= sqrt(N) b2 + db2.
    weighted = ((db2 + da*ell2) + rel*(arb(N).sqrt()*b2 + db2)) / (Q*(1-eta)) \
        + flat*(2*square_sum).sqrt()
    # The normalization needs floor(a') in [16, 2^24), so e is in [5, 24].
    assert 16 < amin*(1-eta) and amax*(1+eta) < 2**24
    # A stored root component is a signed Q16.64 cell (10 bytes), so its
    # integer part must lie in [-2^15, 2^15).
    assert (amax*cmax).sqrt()+db < 2**33 and ellmax+e0 < 2**15
    # In the complex FFT of B, each represented word and each individually
    # rounded product fits signed 64.64, even at intermediate FFT levels.
    # A partial FFT on any subset has coefficient l1 norm bounded by the
    # full input l1 norm. The maximum and additive bounds above increase
    # monotonically with the number of stages.
    cross_word = (1+tw)*arb(n).sqrt()*b2+floor
    assert cross_word < 2**34
    evidence = dict(gram_min=str(tr.down(amin*(1-eta))), gram_max=str(up(amax*(1+eta))),
                    gram_error=str(up(da)), cross_max=str(up((amax*cmax).sqrt()+db)),
                    root_abs_max=str(up(ellmax+e0)), newton_residual=str(d),
                    gram_transform=transform)
    return (up(e0), up(2*weighted**2), eta, log_error), evidence

def main():
    assert __debug__ and ctx.prec >= 256
    results = []
    for n in (512, 1024):
        inputs, guards = strict_root(n)
        p, details = rt.rounded_geometry(n, inputs)
        row = tr.scenario(n, "strict_product_q64", p, details)
        row["strict_root_domain"] = guards
        results.append(row)
        print(n, "b", row["coefficients"]["b"], "A", row["coefficients"]["A"],
              "J", row["coefficients"]["J"], flush=True)
    sources = [Path(__file__), Path(tr.__file__), Path(rt.__file__)]
    result = dict(arb_precision=ctx.prec,
                  scope="Valid matching keys with direct squared norm at most 16822 and dual squared norm at most 16823",
                  sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}, rows=results)
    (OUTPUT/"math_results.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
