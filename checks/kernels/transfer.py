"""Propagate tree and leaf-weight errors into the tree comparison of the signer."""

import argparse
from dataclasses import dataclass, replace
from fractions import Fraction as F
from functools import cache
import hashlib
import json
import re
from math import ceil, isqrt
from pathlib import Path
import sys
import subprocess
from flint import arb, ctx

HERE = Path(__file__).resolve().parent

from locations import DATA, IMPLEMENTATION
import distribution_bounds as dist

ctx.prec = 256

H = 2**64

u = F(1, H)

Q = 12289

from parameter_checks import SPECTRAL_MEAN_LIMIT as S

def canonical_scale(n):
    """The signing width 1.17 sqrt(q) sqrt(log(4n(1+sqrt(n 2^64/4)))/(2 pi^2))."""
    smoothing = arb((n//4)*2**64).sqrt()
    return arb(117)/100 * arb(12289).sqrt() * ((4*n*(1+smoothing)).log()/(2*arb.pi()**2)).sqrt()

ATTEMPTS = 2**64

LOG2_LO = sum(2*F(1, 3)**(2*i+1)/(2*i+1) for i in range(45))

def pow2_upper(k100, bits=256):
    """Least multiple of 2^-bits that is at least 2^(-k100/100), found with integers."""
    target, lo, hi = 2**(100*bits - k100), 0, 2**bits
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if mid**100 >= target else (mid + 1, hi)
    return F(lo, 2**bits)

SCALAR_E = pow2_upper(4993)

def a(x):
    x = F(x)
    return arb(x.numerator) / x.denominator

def up(x, bits=192):
    return F(int((x*2**bits).upper().ceil().unique_fmpz()), 2**bits)

def down(x, bits=192):
    return F(int((x*2**bits).lower().floor().unique_fmpz()), 2**bits)

def view(x):
    return float(x)

@dataclass(frozen=True)
class Perturbation:
    # All errors include storage. J values are unnormalized-by-width-ratios squared norms.
    root_component: F
    inner_complex: F
    terminal_complex: F
    width_relative: F
    width_ratio: F
    root_j: F | None = None
    inner_j: F | None = None

@cache
def spectral(n):
    N = n//2
    s = arb(S)/Q

    def upper(h):
        t = (h*(s-1/s)+2/s)/2
        return t+(t*t-1).sqrt()

    top = upper(N)
    sum_sq = N*(2-1/s**2)+N*(s-1/s)*top
    sensitivity = N*(n.bit_length()-2)//2 + N*(s-1) + (N*(s-1))**2/2
    terminal = (N//2)*s**2
    return top, sum_sq, sensitivity, terminal

@cache
def projection(n):
    lo, hi = dist.scalar.SCALAR_PARAMETERS[n][:2]
    ws = dist.scalar.WIDTH_SCALES[n]
    lower, upper = ws*Q/arb(S).sqrt(), ws*arb(S).sqrt()
    assert lower > lo and upper < hi
    scale_ratio = (arb(H)/ws)/canonical_scale(n)
    assert arb(1)/a(F(1)+F(1, 2**58)) < scale_ratio < a(F(1)+F(1, 2**58))
    return lower, upper, scale_ratio

def widths_from_inverse(n, relative_to_target):
    """Compare after clamping to identical source decoder words.

    relative_to_target encloses the pre-clamp inverse-width error divided
    by its exact value at the rounded canonical scale.
    """
    _, _, calibration = projection(n)
    epsilon = a(relative_to_target)
    assert epsilon < 1
    ratio = 1/(1-epsilon)-1
    delta = max(calibration/(1-epsilon)-1, 1-calibration/(1+epsilon))
    return up(delta), up(ratio)

@cache
def centers(n, p, word_check=False):
    # The squared-norm circuit retains the conjugate/pair multiplicities.
    rotations = rotation_errors()
    top_n, square_sum, sensitivity, terminal = spectral(n)
    e0, ei, e4 = map(a, (p.root_component, p.inner_complex, p.terminal_complex))
    assert max(e0,ei,e4) < arb(1)/100
    delta = a(p.width_relative)
    rp, rm = 1+delta, 1/(1-delta)
    ws = dist.scalar.WIDTH_SCALES[n]
    scale = arb(H)/ws
    sigma = scale*arb(S).sqrt()/Q*rp**2
    assert sigma < 2
    assert abs(projection(n)[2]-1) < delta
    j_root = a(p.root_j) if p.root_j is not None else 4*e0**2*square_sum
    j_inner = a(p.inner_j) if p.inner_j is not None else 4*(ei**2*sensitivity+max(arb(0),e4**2-ei**2)*terminal)
    J = (1+a(p.width_ratio))**4*(j_root+j_inner)
    assert J < 1
    k = J.sqrt()/(1-J.sqrt())

    def top(m):
        if word_check:
            return arb(m*S)/(2*Q)
        t = ((m//2)*(arb(S)/Q-arb(Q)/S)+2*arb(Q)/S)/2
        return t+(t*t-1).sqrt()

    def gain(m):
        return rm*(Q*top(m)).sqrt()/(scale*(1-k))

    absw, rel, fixed, aff = dist.rec.absolute, dist.rec.residual, dist.rec.fixed, dist.rec.Affine
    tau = a(u)/arb(2).sqrt()
    T, sl = aff(arb(1),absw(0)), fixed(absw(tau))
    ret = fixed(rel(arb(2).sqrt()*(21 if word_check else sigma)))
    err = fixed(absw(tau))
    center = err.scaled(gain(2))
    for lm in range(2,n.bit_length()):
        m = 2**lm
        rot = tau if word_check else a(rotations[m])
        sr = aff(rot,absw(2*tau))
        ell = (1-4/(2+(m//2)*(arb(S)/Q-1))**2).sqrt()+max(ei,e4)
        assert ell < 1
        P = fixed(absw(tau if m==4 and not word_check else tau*(1+ell)))
        odd = T+sr
        U,V = ret.compose(odd),err.compose(odd)
        product = U.scaled(ell)+P
        pair = T+sr.bracket(sl+product)
        local_err = sl+(sr+V).scaled(ell)+P
        merge = U.scaled(rot)+fixed(absw(tau if m==4 else 2*tau))
        err = sl.bracket(sr)+pair.scaled(err.slope)+fixed(err.base.hypot(err.base))+merge
        center = pair.scaled(center.slope)+fixed(center.base.hypot(center.base))+sr.bracket(local_err).scaled(gain(m//2))
        E = rel(21*rm*arb(m*S).sqrt()/scale if word_check else arb(m).sqrt())
        R = (1+k)*rp*scale*(top(m)/Q).sqrt()
        ret = (fixed(E)+center).scaled(R)+err
    c = arb(2).sqrt()*127/(arb.pi()/(2*n)).sin()
    d0 = arb(2).sqrt()*e0
    root_ell = c*(top(n)/Q).sqrt()+d0
    chi1 = (1+k)*rp*scale*c/Q
    chi2 = rm*c/(scale*(1-k))
    tl = (E+center.base).scaled(chi1)+(ret.base+err.base).scaled(d0)+err.base.scaled(root_ell)+absw(2*a(u))
    if word_check:
        t0 = max(arb(2**18+1),tl.total())
        assert 2**16+3*tau < 2*t0/5 and tau+2*tau/t0 < arb(2)/5
        raw = 4*arb(n//2).sqrt()*t0+a(u)
        assert 2*root_ell < raw and raw*101/21 < 2**31-1
        return up(raw*101/21)
    left = tl.scaled(center.slope)+center.base
    rooterr = err.base.scaled(chi2+d0*gain(n))+absw(2*a(u)*gain(n))
    rounding = center.base.hypot(left+rooterr)
    total = (rel(arb(2*n).sqrt()).scaled(k)+rounding.scaled(1+k)).scaled(rp*rm)
    b,A = up(total.total()*total.absolute), up(total.total()*total.residual)
    assert 4*(b+1001**2*A)<1
    return b,A,up(J),up(k*k),up(j_root),up(j_inner)

@cache
def rotation_errors():
    assert (DATA/"rotations.bin").read_bytes() == (IMPLEMENTATION/"rust/src/signing/sin.bin").read_bytes()
    return dist.twiddles()

@cache
def gaussian_moment_bounds():
    """Enclose the two symmetric differences of the Gaussian normalizer."""
    h = arb(1) / 1024
    assert 2 * arb.pi()**2 * (arb(5)/4)**2 / (1+h) > 30
    assert (-arb(30)).exp() < arb(2)**-43
    delta = 2 / (arb(2)**43-1)
    ratio = (1+delta) / (1-delta)
    plus = ratio / (1-h).sqrt()
    minus_hi = ratio / (1+h).sqrt()
    minus_lo = 1 / (ratio * (1+h).sqrt())
    c2, c4 = 1+F(1,2**20), 3+F(1,2**17)
    assert (plus-minus_lo)/h < a(c2)
    assert 4*(plus+minus_hi-2)/h**2 < a(c4)
    return c2, c4


@cache
def bounded_comparison(n,b,A,delta,gamma):
    """Upper bounds on the candidate divergence and its exponential remainder."""
    m = 2*n
    lo,hi = dist.scalar.SCALAR_PARAMETERS[n][:2]
    assert F(H,hi)>F(5,4) and F(H,lo)<2
    eps = 2*delta+delta**2
    D = 1-max(1,gamma-1)*eps
    assert D > 0
    min_t = F(H,hi)
    max_t = F(H,lo)
    assert min_t**2 > F(25,16)*(1+max(1,gamma-1)*eps)
    U = b + 256*A
    eta = F(1,2**18)
    # Orders up to 1024 share the order-1024 tilt. The direct signer's
    # tree orders above 1024 use their own.
    tilt = max(1023, gamma-1)
    d_min = 1 - tilt*eps
    assert d_min > 0 and min_t**2 > F(25,16)*(1+tilt*eps)
    assert tilt*(1+eps)*max_t*dist.sqrt_up(U)/d_min <= eta
    # Both orders, including the untilted reference at v=0, use this width.
    w = a(F(lo,H))*a(d_min).sqrt()
    near = a(20-eta)
    assert near*w >= 1
    assert (-((arb(41)/2)**2-near**2)*w**2/2).exp() <= a(F(1,16))
    assert (-a(41-2*eta)*w**2/2).exp() <= a(F(1,512))
    assert F(17,16)/(1-F(1,512)) <= F(16,15)
    z0 = (2*arb.pi()).sqrt()*(1-2/(arb(2)**43-1))
    tau = up(a(F(16,15))*w/z0*(-(near*w)**2/2).exp())
    assert 0 <= tau < 1
    t = tau/(1-tau)
    err = SCALAR_E
    assert 1-gamma*err > 0
    ell = err/(1-err)
    K = 1/((1-gamma*err)*(1-tau))
    c2,c4 = gaussian_moment_bounds()
    # On all forty offsets |z-c| <= 20 and t >= 5/4, hence |x_i| <= 16.
    p = dist.sqrt_up(K*c2*(1+eps)**2/D**3)
    q = eps*dist.sqrt_up(K*c4)/(2*D) + ell/2
    B = b + A*(dist.sqrt_up(K*c2/D)
               + (gamma-1)*(1+eps)*dist.sqrt_up(U)/D)**2

    def Y(w):
        return (p*dist.sqrt_up(w) + q*dist.sqrt_up(F(m)))**2

    maximum = F(gamma*(gamma-1),2)*Y(U)
    assert 0 <= maximum < 1
    X = m*t + F(gamma,2)*Y(B)/(1-maximum)
    return X, maximum

def budget(n,b,A,delta,gamma):
    """Chi-squared per candidate at order 2, transcript divergence in bits otherwise."""
    X, _ = bounded_comparison(n,b,A,delta,gamma)
    assert X < 1
    return X/(1-X) if gamma==2 else ATTEMPTS*X/LOG2_LO

def scenario(n,name,p,details=None):
    b,A,J,mu,jr,ji = centers(n,p)
    result = dict(degree=n,case=name,
                  parameters={key:view(a(q)) if q is not None else None for key,q in p.__dict__.items()},
                  coefficients=dict(b=view(b),A=view(A),J=view(J),mu=view(mu),root_J=view(jr),inner_J=view(ji),
                                    max_raw_R101=view(centers(n,p,True))))
    if details is not None:
        result["geometry"] = details
    return result
