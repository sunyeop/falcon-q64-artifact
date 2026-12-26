"""Word oracle and slot order of the key expansion's real self-adjoint FFT.

The Gram polynomial a = f f* + g g* is transformed with Pornin's
xpoly_FFT_int32_selfadj on Q32.64 words, each public constant product
corrected by its 32-bit tail (c/src/spectrum.c, rust/src/preparation/
strict_spectrum.rs, tools/e2_tail_table.py). This script

1. computes the corrected product and the transform exactly with Python
   integers and compares them word for word with the C code (test/
   selfadj_dump.c; gcc and Clang, portable and AVX2) and the Rust code (the
   test strict_spectrum::oracle::selfadj_word_oracle, which reads the cases
   named by environment variables):
   - products by every constant (sqrt(2) and RNJ[2..511]) at random words of
     both signs, integer words, the largest magnitudes, and words that make
     the rx_mul rounding or the tail rounding fall exactly on a half;
   - transforms of the Gram polynomials of the 16 fixture keys, random
     coefficients in [-16822, 16822] and extreme patterns (all equal, alternating,
     sign of cos(k theta)), recording the largest intermediate magnitude;
   - root components (admission of the Gram word a', dummy denominator q for
     a rejected one, Pornin's normalized Newton reciprocal, rounded product
     with the truncated B'_c / 2^e): a' on both sides of 16, 2^24 and of
     every power of two in between (each bit length e), outside the
     admission interval and at random; seed products that fall on a half;
     for each a', cross words of both signs, zero, the extremes of the
     bound |B'| < 2^33 and of the 128-bit range, and words whose final
     product falls on a half. For every admitted a' among these cases the
     script also checks |x - 1/t| < 4u and |root - B'_c/a'| <= 8u |B'_c/a'| + 3u with
     exact rationals (u = 2^-64);
2. checks the slot order with python-flint balls: for keys 0 and 1 of each
   degree, a'_j agrees with a(zeta_j), zeta_j = exp(i pi (4 rev(j) + 1)/n)
   (rev: bit reversal on log2(n/2) bits), and the root words of the C
   expanded key agree with B(zeta_j)/a(zeta_j) for the same zeta_j, where
   B = F f* + G g* comes from the complex FFT. A permuted pairing of a' and
   B' slots fails this check.

Usage: python3 -B validation/selfadj_oracle.py [--cc gcc clang-18] [--random 64]
Part 2 needs python-flint (checks/requirements.txt).
"""
import argparse
import math
import os
import random
import re
import subprocess
import tempfile
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")

ROOT = Path(__file__).resolve().parent.parent
C = ROOT / "implementation/c"
RUST = ROOT / "implementation/rust"
KEYS = ROOT / "implementation/keys"
Q = 12289
H = 1 << 64
W = 1 << 96
BOUND = 16822


def wrap(x):
    x %= W
    return x - W if x >= W // 2 else x


def word(x0, x1, x2):
    x2 = int(x2) % (1 << 32)
    return int(x0) + (int(x1) << 32) + ((x2 - (1 << 32) if x2 >> 31 else x2) << 64)


def constants():
    text = (C / "vendor/c-fn-dsa/sign_xpoly.c").read_text()
    body = text.split("const rx RNJ[] = {", 1)[1].split("};", 1)[0]
    rnj = [word(*e) for e in re.findall(r"\{\s*(\d+),\s*(\d+),\s*(?:\(uint32_t\)\s*)?(-?\d+)\s*\}", body)]
    sqrt2 = word(*re.search(r"RX_SQRT2 = \{\s*(\d+),\s*(\d+),\s*(\d+)\s*\}", text).groups())
    header = (C / "src/selfadj_tail.h").read_text()
    sqrt2_tail = int(re.search(r"Q64_SQRT2_TAIL \(\(int32_t\)(-?\d+)\)", header).group(1))
    tails = [int(v) for v in re.findall(r"-?\d+", header.split("q64_rnj_tail[512] = {", 1)[1].split("};", 1)[0])]
    assert len(tails) == 512
    table = {0: (sqrt2, sqrt2_tail)}
    for i in range(2, 512):
        table[i] = (rnj[i], tails[i])
    return table


CONST = constants()
LARGEST = [0]


def mul_public(x, i):
    r, b = CONST[i]
    k = x >> 64
    t = (k * b + (1 << 31)) >> 32
    return wrap(((x * r + (1 << 63)) >> 64) + t)


def track(v):
    LARGEST[0] = max(LARGEST[0], abs(v))
    return v


def selfadj(a):
    d = list(a)
    hn = len(d)
    qn = hn // 2
    k = 1
    while k < qn:
        for i in range(hn - 2 * k, 0, -2 * k):
            for j in range(k):
                d[i + j + k] = track(d[i + j + k] + d[i + j - k])
        for j in range(k):
            d[j + k] = track(2 * d[j + k])
        k *= 2
    assert all(-(1 << 31) <= v < (1 << 31) for v in d)
    d = [v << 64 for v in d]
    for j in range(qn):
        z = mul_public(d[j + qn], 0)
        d[j + qn], d[j] = wrap(d[j] - z), wrap(d[j] + z)
        track(d[j] >> 64), track(d[j + qn] >> 64), track(z >> 64)
    m, k = 2, qn // 2
    while k:
        for j in range(m):
            for i in range(k):
                p = 2 * k * j + i
                z = mul_public(d[p + k], m + j)
                d[p + k], d[p] = wrap(d[p] - z), wrap(d[p] + z)
                track(d[p] >> 64), track(d[p + k] >> 64), track(z >> 64)
        m *= 2
        k //= 2
    return d


K32 = 0x1_E1E1_E1E1_E1E1_E1E2   # Pornin's RX_32_17 as a Q64 word
K48 = 0x2_D2D2_D2D2_D2D2_D2D3   # RX_48_17


def rounded(x, y):
    """R(x y) on the Q64 grid for Q64 words x and y: floor((x y + 2^63) / 2^64)."""
    return (x * y + (H >> 1)) // H


def reciprocal(a):
    """Pornin's normalized Newton reciprocal of an admitted Gram word a:
    (x, e) with e = bit_length(floor(a)), t = floor(a / 2^e) on the grid."""
    e = (a >> 64).bit_length()
    t = a >> e
    assert 5 <= e <= 24 and H // 2 <= t < H
    x = K48 - rounded(K32, t)
    for _ in range(5):
        x += rounded(H - rounded(x, t), x)
    assert abs(x * t - H * H) < 4 * t, "|x - 1/t| >= 4u"
    return x, e


def root_component(a, c):
    """(bad, root) of one root component: a is admitted if 16 < a/2^64 < 2^24
    (otherwise the dummy q is used), root = R(x floor(c / 2^e))."""
    bad = not (16 * H < a < (1 << 24) * H)
    d = Q * H if bad else a
    x, e = reciprocal(d)
    root = rounded(c >> e, x)
    if not bad:
        assert abs(root * a - c * H) <= 8 * abs(c) + 3 * a, "root error above 8u|B'/a'| + 3u"
    return int(bad), root


def division_cases(rng):
    """D cases: Gram words a and cross words c; the number of product ties."""
    grams = [16 * H + 1, 16 * H, 16 * H - 1, (1 << 24) * H - 1, (1 << 24) * H, (1 << 24) * H + 1,
             0, -1, -(1 << 100), Q * H, (1 << 127) - 1, -(1 << 127)]
    for k in range(5, 24):
        grams += [(1 << k) * H - 1, (1 << k) * H, (1 << k) * H + 1]
    # Seed products R((32/17 - 1) t) on a half: (K32 mod 2^64) t = 2^63 mod 2^64.
    odd = (K32 % H) >> 1
    seed_t = (1 << 63) + ((1 << 62) * pow(odd, -1, 1 << 63)) % (1 << 63)
    assert ((K32 % H) * seed_t) % H == 1 << 63
    seed_ties = 0
    for e in range(5, 25):
        if 16 * H < seed_t << e < (1 << 24) * H:
            grams.append((seed_t << e) + rng.randrange(1 << e))
            seed_ties += 1
    grams += [rng.randrange(16 * H + 1, (1 << 24) * H) for _ in range(160)]
    grams += [rng.randrange(1 << k, 1 << (k + 1)) * H + rng.randrange(H) for k in range(4, 24) for _ in range(4)]
    cases, product_ties = [], 0
    bound = (1 << 33) * H
    for a in grams:
        bad = not (16 * H < a < (1 << 24) * H)
        x, e = reciprocal(Q * H if bad else a)
        xl = x % H
        cs = [0, 1, -1, H, -H, bound - 1, -bound, (1 << 127) - 1, -(1 << 127),
              rng.randrange(-bound, bound), rng.randrange(-H, H), -rng.randrange(bound)]
        # Final products on a half: (floor(c / 2^e) mod 2^64) xl = 2^63 mod 2^64.
        v = (xl & -xl).bit_length() - 1 if xl else 64
        if v <= 63:
            mod = 1 << (64 - v)
            wl = ((1 << (63 - v)) * pow(xl >> v, -1, mod)) % mod
            for _ in range(2):
                low = wl + rng.randrange(1 << v) * mod
                for wh in (rng.randrange(1 << 27), -rng.randrange(1, 1 << 27)):
                    w = (wh << 64) + low
                    assert (w % H) * xl % H == 1 << 63
                    cs.append((w << e) + rng.randrange(1 << e))
                    product_ties += 1
        cases += [(a, c) for c in cs]
    return cases, seed_ties, product_ties


def load_key(n, index):
    raw = (KEYS / f"case_{n}_{index:02}/key_{n}.bin").read_bytes()
    pub = (KEYS / f"case_{n}_{index:02}/public_{n}.bin").read_bytes()
    bits = 6 if n == 512 else 5
    field = n * bits // 8

    def unpack(block):
        t = int.from_bytes(block, "little")
        out = []
        for i in range(n):
            v = (t >> (bits * i)) & ((1 << bits) - 1)
            out.append(v - (1 << bits) if v >> (bits - 1) else v)
        return out
    f, g = unpack(raw[1:1 + field]), unpack(raw[1 + field:1 + 2 * field])
    big_f = [b - 256 if b > 127 else b for b in raw[1 + 2 * field:1 + 2 * field + n]]
    # FN-DSA public key: h in 14-bit fields, most significant bit first.
    v = int.from_bytes(pub[1:], "big")
    h = [(v >> (14 * (n - 1 - i))) & 0x3FFF for i in range(n)]
    return raw, f, g, big_f, h


def negacyclic(a, b, mod=None):
    n = len(a)
    c = [0] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                k = i + j
                if k < n:
                    c[k] += x * y
                else:
                    c[k - n] -= x * y
    return [v % mod for v in c] if mod else c


def solve_g(f, g, big_f):
    """G = g F / f modulo q (evaluation at the odd powers of a primitive 2n-th
    root, then interpolation), centered; fG - gF = q is checked exactly."""
    n = len(f)
    w = pow(7, 2048 // (2 * n), Q)
    zs = [pow(w, 2 * k + 1, Q) for k in range(n)]

    def ev(p, z):
        acc = 0
        for c in reversed(p):
            acc = (acc * z + c) % Q
        return acc
    values = [ev(g, z) * ev(big_f, z) * pow(ev(f, z), -1, Q) % Q for z in zs]
    inv_n = pow(n, -1, Q)
    big_g = []
    for i in range(n):
        s = sum(v * pow(z, -i, Q) for v, z in zip(values, zs)) * inv_n % Q
        big_g.append(s - Q if s > Q // 2 else s)
    return big_g


def adjoint(a):
    return [a[0]] + [-v for v in a[:0:-1]]


def gram(f, g):
    return [x + y for x, y in zip(negacyclic(f, adjoint(f)), negacyclic(g, adjoint(g)))]


def ties(rng):
    """Words whose rx_mul or tail rounding falls on a half, per constant."""
    out, tail_ties = [], 0
    for i, (r, b) in CONST.items():
        low = r % H
        v = (low & -low).bit_length() - 1 if low else 64
        if v <= 63:
            odd = low >> v
            base = ((1 << (63 - v)) * pow(odd, -1, 1 << (64 - v))) % (1 << (64 - v))
            for _ in range(3):
                x = base + rng.randrange(1 << v) * (1 << (64 - v)) + (rng.randrange(-(1 << 24), 1 << 24) << 64)
                assert (x * r) % H == 1 << 63
                out.append((i, x))
        e = (b & -b).bit_length() - 1 if b else 32
        if e <= 31:
            mod = 1 << (32 - e)
            k = ((1 << (31 - e)) * pow((b >> e) % mod, -1, mod)) % mod
            for kk in (k, k - mod):
                if abs(kk) < 1 << 30:
                    assert (kk * b) % (1 << 32) == 1 << 31
                    out.append((i, (kk << 64) + rng.randrange(H)))
                    tail_ties += 1
    return out, tail_ties


def cases(count, rng):
    lines, expect = [], []
    tie_words, tail_ties = ties(rng)
    words = list(tie_words)
    for i in CONST:
        for x in (0, H, -H, (1 << 30) * H - 1, -(1 << 30) * H, rng.randrange(-H * (1 << 24), H * (1 << 24)),
                  rng.randrange(-H * 16, H * 16), -rng.randrange(H)):
            words.append((i, x))
    for i, x in words:
        lines.append(f"M {i} {x}")
        expect.append(f"M {i} {x} {mul_public(x, i)}")
    polys = []
    for n in (512, 1024):
        for index in range(8):
            _, f, g, _, _ = load_key(n, index)
            polys.append(gram(f, g)[:n // 2])
        hn = n // 2
        polys += [[BOUND] * hn, [-BOUND] * hn, [BOUND * (-1) ** k for k in range(hn)], [BOUND] + [0] * (hn - 1)]
        for _ in range(4):
            j = rng.randrange(hn)
            th = math.pi * (4 * j + 1) / n
            polys.append([BOUND if math.cos(k * th) >= 0 else -BOUND for k in range(hn)])
        for _ in range(count):
            polys.append([rng.randint(-BOUND, BOUND) for _ in range(hn)])
    for a in polys:
        lines.append("F " + " ".join(map(str, a)))
        expect.append("F " + " ".join(map(str, selfadj(a))))
    division, seed_ties, product_ties = division_cases(rng)
    for a, c in division:
        bad, root = root_component(a, c)
        lines.append(f"D {a} {c}")
        expect.append(f"D {a} {c} {bad} {root}")
    return (lines, expect, len(words), len(tie_words) - tail_ties, tail_ties, len(polys),
            (len(division), seed_ties, product_ties))


def run(argv, **kw):
    p = subprocess.run(argv, text=True, capture_output=True, **kw)
    if p.returncode:
        raise SystemExit(f"{' '.join(map(str, argv))} failed:\n{p.stdout[-2000:]}{p.stderr[-2000:]}")
    return p.stdout


def slot_order(build):
    from flint import acb, arb, ctx
    import ctypes
    ctx.prec = 160
    lib = ctypes.CDLL(str(build / "libfalcon_q64.so"))
    lib.falcon_expanded_key_size.argtypes = [ctypes.c_uint]
    lib.falcon_expanded_key_size.restype = ctypes.c_size_t
    lib.falcon_prepare_q64.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t]
    lib.falcon_prepare_q64.restype = ctypes.c_int
    worst_a = worst_root = 0.0
    for n in (512, 1024):
        hn, bits = n // 2, (n // 2).bit_length() - 1
        size = lib.falcon_expanded_key_size(n.bit_length() - 1)
        for index in (0, 1):
            raw, f, g, big_f, _ = load_key(n, index)
            big_g = solve_g(f, g, big_f)
            assert max(map(abs, big_g)) <= 127
            det = [x - y for x, y in zip(negacyclic(f, big_g), negacyclic(g, big_f))]
            assert det == [Q] + [0] * (n - 1)
            a = gram(f, g)
            b = [x + y for x, y in zip(negacyclic(big_f, adjoint(f)), negacyclic(big_g, adjoint(g)))]
            words = selfadj(a[:hn])
            out = ctypes.create_string_buffer(size)
            if lib.falcon_prepare_q64(raw, len(raw), out, size) != 1:
                raise RuntimeError(f"Expansion failed for degree {n}, key {index}")
            cells = out.raw[1 + 4 * n:1 + 14 * n]
            root = [int.from_bytes(cells[10 * i:10 * i + 10], "little", signed=True) for i in range(n)]
            for j in range(hn):
                rj = 0
                for t in range(bits):
                    rj = rj << 1 | ((j >> t) & 1)
                theta = arb.pi() * (4 * rj + 1) / n
                av = arb(a[0]) + 2 * sum((arb(a[k]) * (k * theta).cos() for k in range(1, hn)), arb(0))
                # Termwise (Horner on complex balls widens by about sqrt(2) per step).
                bv = acb(sum((arb(c) * (k * theta).cos() for k, c in enumerate(b)), arb(0)),
                         sum((arb(c) * (k * theta).sin() for k, c in enumerate(b)), arb(0)))
                err_a = abs(av - arb(words[j]) / H)
                lv = bv / av
                err_r = max(abs(lv.real - arb(root[j]) / H), abs(lv.imag - arb(root[hn + j]) / H))
                assert err_a < arb(2) ** -40, (n, index, j, "a' slot")
                assert err_r < arb(2) ** -30, (n, index, j, "root slot")
                worst_a = max(worst_a, float(err_a.upper()))
                worst_root = max(worst_root, float(err_r.upper()))
    return worst_a, worst_root


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--cc", nargs="+", default=["gcc", "clang-18"])
    p.add_argument("--random", type=int, default=64, help="random polynomials per degree")
    p.add_argument("--seed", type=int, default=20261207)
    a = p.parse_args()
    rng = random.Random(a.seed)
    lines, expect, products, mul_ties, tail_ties, polys, (divisions, seed_ties, product_ties) = cases(a.random, rng)
    print(f"cases: {products} products ({mul_ties} rx_mul ties, {tail_ties} tail ties), {polys} transforms; "
          f"largest intermediate magnitude {LARGEST[0]} (< 2^{LARGEST[0].bit_length()}); "
          f"{divisions} root components ({seed_ties} seed ties, {product_ties} final product ties)")
    with tempfile.TemporaryDirectory(prefix="selfadj-oracle-") as tmp:
        tmp = Path(tmp)
        (tmp / "cases.txt").write_text("\n".join(lines) + "\n")
        build0 = None
        for index, cc in enumerate(a.cc):
            for simd in ("0", "auto"):
                build = tmp / f"c-{index}-{simd}"
                run(["make", "-s", "-j8", "-C", str(C), f"CC={cc}", f"SIMD={simd}",
                     "SCALAR_DECODER=0", "SAMPLER=shared", f"BUILD={build}",
                     str(build / "selfadj_dump"), str(build / "libfalcon_q64.so")])
                with open(tmp / "cases.txt") as fin:
                    got = run([str(build / "selfadj_dump")], stdin=fin).splitlines()
                assert got == expect, f"{cc} SIMD={simd}: differs from the Python words"
                print(f"C {cc} SIMD={simd}: {len(got)} lines identical to the Python words")
                build0 = build0 or build
        env = dict(os.environ, CARGO_TARGET_DIR=str(tmp / "target"), FALCON_SELFADJ_CASES=str(tmp / "cases.txt"),
                   FALCON_SELFADJ_RESULTS=str(tmp / "rust.txt"))
        run(["cargo", "test", "--release", "--locked", "--offline", "--lib",
             "preparation::strict_spectrum::oracle::selfadj_word_oracle", "--", "--ignored", "--exact"],
            cwd=RUST, env=env)
        got = (tmp / "rust.txt").read_text().splitlines()
        assert got == expect, "Rust differs from the Python words"
        print(f"Rust: {len(got)} lines identical to the Python words")
        worst_a, worst_root = slot_order(build0)
        print(f"slot order (keys 0 and 1 of both degrees): |a'_j - a(zeta_j)| < 2^{math.frexp(worst_a)[1]}, "
              f"maximum root component error < 2^{math.frexp(worst_root)[1]}")


if __name__ == "__main__":
    main()
