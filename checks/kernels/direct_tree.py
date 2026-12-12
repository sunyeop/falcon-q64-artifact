"""Tree comparison of the direct signer at its own Rényi order, from the outward-rounded
center-error bounds certified in Lean (Cert/Online.lean)."""

from fractions import Fraction as F
import hashlib
import json
import math
import re
from locations import LEAN, OUTPUT
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent

import math_transfer as mt

tr = mt.tr

rt = mt.rt

arb = tr.arb

from samplerzac import DIRECT_TREE_ORDER

U64 = F(1, 2**64)

SIGMA_PLUS = F(1821, 1000)

def A_(x):
    x = F(x)
    return arb(x.numerator) / x.denominator

def pw(p): return p[0] + p[1]

def pscale(c, p): return (c * p[0], c * p[1])

def padd(p, q): return (p[0] + q[0], p[1] + q[1])

def absolute(v): return (v if isinstance(v, arb) else arb(v), arb(0))

def residual(v): return (arb(0), v if isinstance(v, arb) else arb(v))

def phyp(p, q):
    l = (pw(p)**2 + pw(q)**2).sqrt()
    if l.is_zero():
        return (arb(0), arb(0))
    return ((pw(p) * p[0] + pw(q) * q[0]) / l, (pw(p) * p[1] + pw(q) * q[1]) / l)

def aadd(f, g): return (f[0] + g[0], padd(f[1], g[1]))

def ascale(k, f): return (k * f[0], pscale(k, f[1]))

def abracket(f, g): return ((f[0]**2 + g[0]**2).sqrt(), phyp(f[1], g[1]))

def fixed(b): return (arb(0), b)

def acompose(f, inp): return aadd(ascale(f[0], inp), fixed(f[1]))

def circuit(n, P, sigma_plus=None):
    """Line-by-line transfer.py::centers (non-word branch); sigma_plus overrides the width bound."""
    Q, S = tr.Q, tr.S
    u = A_(U64)
    tau = u / arb(2).sqrt()
    s = A_(F(S, Q))
    delta = A_(P["delta"])
    rp, rm = 1 + delta, 1 / (1 - delta)
    scale = arb(2**64) / tr.a(P["ws"])
    sigma = A_(sigma_plus) if sigma_plus is not None else scale * arb(S).sqrt() / Q * rp**2
    assert sigma < 2
    J = (1 + A_(P["rhoW"]))**4 * (A_(P["jRoot"]) + A_(P["jInner"]))
    assert J < 1
    k = J.sqrt() / (1 - J.sqrt())

    def top(m):
        t = ((m // 2) * (s - 1 / s) + 2 / s) / 2
        return t + (t * t - 1).sqrt()

    def gain(m):
        return rm * (Q * top(m)).sqrt() / (scale * (1 - k))

    T = (arb(1), absolute(0))
    sl = fixed(absolute(tau))
    ret = fixed(residual(arb(2).sqrt() * sigma))
    err = fixed(absolute(tau))
    center = ascale(gain(2), err)
    for lm in range(2, n.bit_length()):
        m = 2**lm
        rot = A_(P["omega"][lm - 2])
        sr = (rot, absolute(2 * tau))
        ell = (1 - 4 / (2 + (m // 2) * (s - 1))**2).sqrt() + A_(P["eStar"])
        assert ell < 1
        Pm = fixed(absolute(tau if m == 4 else tau * (1 + ell)))
        odd = aadd(T, sr)
        Uo, Vo = acompose(ret, odd), acompose(err, odd)
        product = aadd(ascale(ell, Uo), Pm)
        K = aadd(T, abracket(sr, aadd(sl, product)))
        X = aadd(aadd(sl, ascale(ell, aadd(sr, Vo))), Pm)
        merge = aadd(ascale(rot, Uo), fixed(absolute(tau if m == 4 else 2 * tau)))
        err = aadd(aadd(aadd(abracket(sl, sr), ascale(err[0], K)), fixed(phyp(err[1], err[1]))), merge)
        center = aadd(aadd(ascale(center[0], K), fixed(phyp(center[1], center[1]))),
                      ascale(gain(m // 2), abracket(sr, X)))
        E = residual(arb(m).sqrt())
        R = (1 + k) * rp * scale * (top(m) / Q).sqrt()
        ret = aadd(ascale(R, aadd(fixed(E), center)), err)
    c = A_(P["sqrtC"])
    d0 = arb(2).sqrt() * A_(P["e0"])
    L0 = c * (top(n) / Q).sqrt() + d0
    chi1 = (1 + k) * rp * scale * c / Q
    chi2 = rm * c / (scale * (1 - k))
    TL = padd(padd(padd(pscale(chi1, padd(E, center[1])), pscale(d0, padd(ret[1], err[1]))),
                   pscale(L0, err[1])), absolute(2 * u))
    left = padd(pscale(center[0], TL), center[1])
    rooterr = padd(pscale(chi2 + d0 * gain(n), err[1]), absolute(2 * u * gain(n)))
    rounding = phyp(center[1], padd(left, rooterr))
    total = pscale(rp * rm, padd(pscale(k, residual(arb(2 * n).sqrt())), pscale(1 + k, rounding)))
    return tr.up(pw(total) * total[0]), tr.up(pw(total) * total[1]), tr.up(J), sigma

def cert_params(n):
    # Read the same rational witnesses consumed by the Lean interval checker.
    text = (LEAN / "FalconQ64/Cert/Online.lean").read_text(encoding="utf-8")
    params = text.split("def certParams :", 1)[1].split("/-!", 1)[0]
    left, right = params.split("| _ =>", 1)
    P = {name: F(int(a), int(b)) for name, a, b in
         re.findall(r"(\w+) := \((\d+), (\d+)\)", left if n == 512 else right)}
    omega = text.split("def omegaList :", 1)[1].split("/--", 1)[0]
    words = [F(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", omega)]
    P["omega"] = words[:n.bit_length() - 2]
    assert len(words) == 9 and P["sigmaPlus"] == SIGMA_PLUS
    assert P["ws"] == tr.dist.scalar.WIDTH_SCALES[n]
    assert rt.maximum_long_spectrum(n).sqrt() <= tr.a(P["sqrtC"])
    assert all(tr.rotation_errors()[2**(i+2)] <= w for i, w in enumerate(P["omega"]))
    assert f"def sR : ℝ := {tr.S} / {tr.Q}" in text
    return P

def k_of(x):
    """-log2 x truncated to two decimals (looser direction for an upper bound 2^-k.kk)."""
    x = F(x)
    k = math.floor(-math.log2(x) * 100)
    # exact correction: need x <= 2^(-k/100)  <=>  x^100 * 2^k <= 1
    while not (x.numerator**100 * 2**k <= x.denominator**100):
        k -= 1
    while (x.numerator**100 * 2**(k + 1) <= x.denominator**100):
        k += 1
    return k

def below_printed(x, k100):
    """x <= 2^(-k100/100) for a nonnegative rational x, decided with integers."""
    x = F(x)
    assert x >= 0
    return x.numerator**100 * 2**k100 <= x.denominator**100

def pow2_up(k100, bits=256):
    return tr.pow2_upper(k100, bits)

def main():
    assert __debug__ and tr.ctx.prec >= 256
    out = {}
    for n in (512, 1024):
        print(f"===== n = {n}")
        # 1. The rounded tree geometry stays within the certified parameters.
        inputs, _ = mt.strict_root(n)
        P = cert_params(n)
        p, _ = rt.rounded_geometry(n, inputs)
        for actual, certified in (
            (p.root_component, P["e0"]), (max(p.inner_complex, p.terminal_complex), P["eStar"]),
            (p.width_relative, P["delta"]), (p.width_ratio, P["rhoW"]),
            (p.root_j, P["jRoot"]), (p.inner_j, P["jInner"]),
        ):
            assert actual <= certified, (n, actual, certified)
        # The printed bounds of the papers (table tab:prep-errors and the width bound):
        # root component, internal multiplier and relative width.
        root_print, inner_print, width_print = {512: (3876, 5204, 5301), 1024: (3609, 5088, 5186)}[n]
        assert below_printed(p.root_component, root_print)
        assert below_printed(max(p.inner_complex, p.terminal_complex), inner_print)
        assert below_printed(p.width_relative, width_print)
        # Direction of the test: the upward dyadic rounding of 2^(-k/100) exceeds it.
        assert not any(below_printed(pow2_up(k), k) for k in (root_print, inner_print, width_print))
        # 2. The center-error circuit with sigma_+ = 1.821 and the certificate inputs.
        b1, A1, J1, _ = circuit(n, P, SIGMA_PLUS)
        # multiply by 2^0.2 then round looser: printed exponent = floor(100*(-log2 x - 0.2))
        kb_print = k_of(b1) - 20
        kA_print = k_of(A1) - 20
        b_print, A_print = pow2_up(kb_print), pow2_up(kA_print)
        assert b1 <= b_print and A1 <= A_print
        print(f"circuit, sigma_+ = 1.821: b 2^-{-math.log2(b1):.4f} A 2^-{-math.log2(A1):.4f} J 2^-{-math.log2(J1):.4f}")
        print(f"printed b 2^-{kb_print/100:.2f}, A 2^-{kA_print/100:.2f}")
        # 3. The tree comparison at the direct signer's order, from the printed
        #    values (delta = printed width bound 2^-53.01 / 2^-51.86).
        delta = pow2_up({512: 5301, 1024: 5186}[n])
        assert delta <= P["delta"]  # the certificate word rounds the printed bound upward
        direct_order = DIRECT_TREE_ORDER[n]
        X, maximum = tr.bounded_comparison(n, b_print, A_print, delta, direct_order)
        assert maximum < F(1, 2**48)
        direct_xnum = -(-X.numerator * 2**180 // X.denominator)
        direct_bits = tr.up(tr.a(tr.budget(n, b_print, A_print, delta, direct_order)))
        print(f"direct signer tree at order {direct_order}: xNum/2^180 = {direct_xnum}, "
              f"max {float(maximum):.3e}, {float(direct_bits):.6f} bits")
        out[n] = dict(exact=dict(b_circuit=str(b1), A_circuit=str(A1), J=str(J1), b_print=str(b_print),
                                 A_print=str(A_print), direct_tree_order=direct_order,
                                 direct_tree_xnum=str(direct_xnum), direct_tree_bits=str(direct_bits)))
    (OUTPUT/"direct_tree.json").write_text(json.dumps(out, indent=1, default=str) + "\n")
