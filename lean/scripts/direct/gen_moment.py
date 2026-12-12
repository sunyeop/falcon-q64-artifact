"""Generate the partition trees of Cert/DirectMoment.lean and replay the Nat checks exactly.

Mirrors checks/kernels/direct80.py::moment_bound (variant |theta| <= 2h/(1-h), no cosine term) with the
Box arithmetic of Cert/Online.lean (scale 2^180, directed rounding) and Cert/Budget.lean (exp).
Every verdict printed here is re-checked by the Lean kernel (`decide +kernel`); nothing is trusted.
"""
import sys
from math import isqrt

S = 1 << 180
EXPN, EXPK = 24, 10
VS, DS = 1 << 90, 1 << 40
EPS_NUM = None  # set below


class B:
    __slots__ = ("lo", "hi", "ok")

    def __init__(self, lo, hi, ok=True):
        self.lo, self.hi, self.ok = lo, hi, ok


def ndiv(a, b):
    return a // b if b else 0


def frac(a, b):
    return B(ndiv(a * S, b), 0 if a == 0 else ndiv(a * S, b) + 1)


def add(a, b):
    return B(a.lo + b.lo, a.hi + b.hi, a.ok and b.ok)


def mul(a, b):
    return B(a.lo * b.lo // S, 0 if (a.hi == 0 or b.hi == 0) else a.hi * b.hi // S + 1, a.ok and b.ok)


def sub(a, b):
    return B(max(0, a.lo - b.hi), max(0, a.hi - b.lo), a.ok and b.ok)


def sqrt(a):
    return B(isqrt(a.lo * S), 0 if a.hi == 0 else isqrt(a.hi * S) + 1, a.ok)


def inv(a):
    return B(ndiv(S * S, a.hi), 0 if a.hi == 0 else ndiv(S * S, a.lo) + 1, a.ok and (a.hi == 0 or a.lo > 0))


def div(a, b):
    return mul(a, inv(b))


def bmax(a, b):
    return B(max(a.lo, b.lo), max(a.hi, b.hi), a.ok and b.ok)


def bmin(a, b):
    return B(min(a.lo, b.lo), min(a.hi, b.hi), a.ok and b.ok)


def taylor_lo(y, r, term, acc):
    while r > 0:
        r -= 1
        term, acc = term * y // (S * (EXPN - r)), acc + term
    return acc


def taylor_hi(y, r, term, acc):
    while r > 0:
        r -= 1
        d = S * (EXPN - r)
        term, acc = (term * y + d - 1) // d, acc + term
    return acc + 2 * term


def sq_lo(x, k):
    for _ in range(k):
        x = x * x // S
    return x


def sq_hi(x, k):
    for _ in range(k):
        x = x * x // S + 1
    return x


def exp_box(a):
    lo = sq_lo(taylor_lo(a.lo // 2 ** EXPK, EXPN, S, 0), EXPK)
    hi = sq_hi(taylor_hi((a.hi + 2 ** EXPK - 1) // 2 ** EXPK, EXPN, S, 0), EXPK)
    return B(lo, hi, a.ok and a.hi <= S * 2 ** EXPK)


def exp_neg(a):
    return inv(exp_box(a))


PI = B(314159265358979323846 * S // 10 ** 20, 314159265358979323847 * S // 10 ** 20 + 1)
ONE, TWO, HALF, ZERO = frac(1, 1), frac(2, 1), frac(1, 2), B(0, 0)


def nat(k):
    return frac(k, 1)


def sq(a):
    return mul(a, a)


def eps_num():
    # least a with (2^100)^100 <= a^100 * 2^4801, i.e. 2^-48.01 <= a / 2^100
    a = int(2 ** (100 - 48.01))
    while (2 ** 100) ** 100 > a ** 100 * 2 ** 4801:
        a += 1
    while a > 1 and (2 ** 100) ** 100 <= (a - 1) ** 100 * 2 ** 4801:
        a -= 1
    return a


EPS_NUM = eps_num()


def evaluate(n, u, vl, vh, dl, dh):
    """Return (ok, L_high, details) for the Lean `check` on one box."""
    vlB, vhB, dlB, dhB, nB = frac(vl, VS), frac(vh, VS), frac(dl, DS), frac(dh, DS), frac(n, 1)
    hh = exp_neg(div(mul(mul(TWO, PI), PI), sq(vhB)))
    omh = sub(ONE, hh)
    th = div(mul(TWO, hh), omh)
    eps = frac(EPS_NUM, 2 ** 100)
    pos = add(add(th, eps), mul(th, eps))
    neg = add(th, eps)
    s2pi = sqrt(mul(TWO, PI))
    low = div(vlB, mul(s2pi, add(ONE, th)))
    high = div(vhB, mul(s2pi, sub(ONE, th)))
    a = mul(sq(vlB), HALF)
    b = mul(sq(vhB), HALF)
    dpos = sub(ONE, mul(nB, pos))
    oks = [n >= 2, 0 < vl, vl <= vh, dl <= dh, 2 * dh <= DS,
           hh.ok, hh.hi < S, th.ok, th.hi < S, pos.ok, pos.hi * 2 ** 36 <= S, neg.ok, low.ok, low.lo > 0, high.ok,
           dpos.ok, dpos.lo > 0]
    cellsum = {}
    excess, missing, tails = {}, {}, {}
    for arm in (False, True):
        cs, ex, mi = ZERO, ZERO, ZERO
        for k in range(1, 19):
            kmnr = add(nat(k), dlB) if arm else sub(nat(k), dhB)
            kmfr = add(nat(k), dhB) if arm else sub(nat(k), dlB)
            hiK = mul(high, exp_neg(mul(a, sq(kmnr))))
            loK = mul(low, exp_neg(mul(b, sq(kmfr))))
            err = add(mul(hiK, neg), frac(1, 2 ** 84))
            up = div(mul(nB, mul(hiK, sq(pos))), mul(TWO, dpos))
            down = bmin(bmin(err, hiK), div(mul(nB, sq(err)), mul(TWO, loK)))
            cell = bmax(up, down)
            oks += [hiK.ok, loK.ok, loK.lo > 0, err.ok, cell.ok]
            # sumK adds the new term on the left: add (F (j+1)) (sumK F j), k = j+1 increasing
            cs = add(cell, cs)
            ex = add(mul(pos, hiK), ex)
            mi = add(bmin(err, hiK), mi)
        t19 = add(nat(19), dlB) if arm else sub(nat(19), dhB)
        t39 = add(nat(39), mul(TWO, dlB)) if arm else sub(nat(39), mul(TWO, dhB))
        r = exp_neg(mul(a, t39))
        tail = div(mul(high, exp_neg(mul(a, sq(t19)))), sub(ONE, r))
        oks += [tail.ok, ex.ok, mi.ok]
        cellsum[arm], excess[arm], missing[arm], tails[arm] = cs, ex, mi, tail
    modal = add(bmax(excess[False], add(missing[False], tails[False])),
                bmax(excess[True], add(missing[True], tails[True])))
    p0 = mul(low, exp_neg(mul(b, sq(dhB))))
    ratio = div(modal, p0)
    dr = sub(ONE, mul(nB, ratio))
    mloss = bmax(div(mul(nB, mul(modal, ratio)), mul(TWO, dr)),
                 bmin(bmin(modal, high), div(mul(nB, sq(modal)), mul(TWO, p0))))
    L = add(add(add(cellsum[False], cellsum[True]), add(tails[False], tails[True])), mloss)
    oks += [modal.ok, p0.ok, p0.lo > 0, ratio.ok, dr.ok, dr.lo > 0, mloss.ok, L.ok,
            L.hi * (100 * 2 ** 77 + u) < u * S, ratio.hi * 2 ** 36 <= S, S <= 5 * p0.lo]
    return all(oks), L.hi, ratio.hi


VB = {512: (10545473239735499730, 14436202808370926194), 1024: (10379392415608314711, 14208846822994440428)}
ORD = {512: 1880, 1024: 3072}
# active factor u/100: one-step bound exp(D_beta) - 1 < (u/100) 2^-77
UF = {512: 29, 1024: 13}


def build(n, u, vl, vh, dl, dh, depth=0):
    ok, Lh, _ = evaluate(n, u, vl, vh, dl, dh)
    if ok:
        return ("leaf",), 1, Lh * 2 ** 77 / S
    assert depth < 24, (vl, vh, dl, dh)
    # direct80.py: if 10*(vh-vl) > dh-dl split v else split d (v, d in real units)
    if 10 * (vh - vl) * DS > (dh - dl) * VS:
        mid = (vl + vh) // 2
        l, cl, wl = build(n, u, vl, mid, dl, dh, depth + 1)
        r, cr, wr = build(n, u, mid, vh, dl, dh, depth + 1)
        return ("V", l, r), cl + cr, max(wl, wr)
    mid = (dl + dh) // 2
    l, cl, wl = build(n, u, vl, vh, dl, mid, depth + 1)
    r, cr, wr = build(n, u, vl, vh, mid, dh, depth + 1)
    return ("D", l, r), cl + cr, max(wl, wr)


def lean(t):
    if t[0] == "leaf":
        return ".leaf"
    tag = ".splitV" if t[0] == "V" else ".splitD"
    return f"({tag} {lean(t[1])} {lean(t[2])})"


if __name__ == "__main__":
    import time
    print("EPS_NUM =", EPS_NUM)
    for deg in (512, 1024):
        t0 = time.time()
        root = (VB[deg][0] << 26, VB[deg][1] << 26, 0, DS // 2)
        tree, count, worst = build(ORD[deg], UF[deg], *root)
        print(f"deg {deg}: beta {ORD[deg]} boxes {count} worst L*2^77 {worst:.6f} ({time.time()-t0:.1f}s)")
        print(f"  root {root}")
        print("  tree", lean(tree))
