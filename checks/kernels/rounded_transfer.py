"""Propagate the fixed-point rounding errors through the expanded tree."""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
import hashlib
import json
from locations import DATA, IMPLEMENTATION, OUTPUT
from pathlib import Path
import re
import sys
import flint
from flint import arb

HERE = Path(__file__).resolve().parent

import transfer as tr

Q, S, U, u = tr.Q, tr.S, tr.H, tr.u

a, up = tr.a, tr.up

def maximum_long_spectrum(n):
    return min(arb((127*n)**2), 2*127**2/(arb.pi()/(2*n)).sin()**2)

@cache
def leaf_newton_bound():
    """Extra relative distortion before the final inverse-width RN."""
    # Max/min of 8v*(7/8-3v/4)^2 at the endpoints and its sole interior maximum.
    values = [8*v*(F(7, 8) - 3*v/4)**2 for v in (F(1, 4), F(7, 18), F(9, 16))]
    assert min(values) > F(24, 25)**2 and max(values) < F(26, 25)**2
    # The initial relative error is below 1/25 plus the Q64 initial floor.
    # Without its floors an update maps r to -(3r^2+r^3)/2. The two floor
    # losses in z contribute at most 4(1+r)(25/16)u and the signed floor at
    # most 3u, together below 10u while |r| <= 1/16. Four updates suffice.
    bound = F(1, 25) + 3*u
    assert bound < F(1, 16) and 4*(1+F(1, 16))*F(25, 16) + 3 < 10
    residuals = []
    for _ in range(4):
        bound = (3*bound**2 + bound**3)/2 + 10*u
        residuals.append(bound)
        assert bound < F(1, 16)
    assert bound < 11*u
    # Normalizing v adds <=2u relative error to v. Direct L truncation contributes
    # <9u because v/sqrt(8v)>1/9 on the whole normalization interval.
    assert F(1, 32) > F(1, 81)
    relative = a(bound + 9*u) + 1/(1-2*a(u)).sqrt() - 1
    relative += a(bound + 9*u) * (1/(1-2*a(u)).sqrt() - 1)
    assert relative < 24*a(u)
    return up(relative), residuals

@cache
def leaf_single_rounding_bound():
    """Extra relative distortion before the final inverse-width rounding when
    each word rounds the exact product with t once (direct and mirror)."""
    _, residuals = leaf_newton_bound()
    bound = F(1, 25) + 3*u
    for _ in range(4):
        bound = (3*bound**2 + bound**3)/2 + 10*u
    assert bound == residuals[-1] and bound < 11*u
    # Normalizing v adds <=2u relative error to v. No product with t is
    # rounded before the final word rounding.
    relative = a(bound) + 1/(1-2*a(u)).sqrt() - 1
    relative += a(bound) * (1/(1-2*a(u)).sqrt() - 1)
    assert relative < 12*a(u)
    return up(relative)

def projector_guard():
    source = (IMPLEMENTATION / "c/src/tables.h").read_text(encoding="utf-8")
    block = source.split("q64_pr[512] = {", 1)[1].split("};", 1)[0]
    words = re.findall(r"(-?)\(\(\(__int128\)(\d+) << 64\) \+ UINT64_C\(0x([0-9a-f]+)\)\)", block)
    assert len(words) == 512
    maximum = max((int(hi) << 64) + int(lo, 16) for _, hi, lo in words)
    assert maximum < U
    return maximum

def rounded_geometry(n, inputs):
    """Complete split family with the represented-pair and storage bounds."""
    root, j_root, eta, log_l2 = inputs
    N = n // 2
    mcount = n.bit_length() - 2
    weight_sum = arb(N*N - N) * (arb(S)/Q)**2 / 2
    initial_log_l2 = log_l2
    unit = a(u)
    # A node multiplier is stored with 63 fractional bits.
    store = unit
    # The tree Ratio is floor(4za/2^128) with the uncorrected Newton z:
    # -(1+12r)u < rho - r < 2ru, so |rho - r|/(1+r) < 13u/2 and every
    # pair-log term is below 7u.
    beta = 7 * unit * arb(N//2).sqrt()
    level_info = []
    local_boxes = []
    recip = 0
    qmax = 13 * unit
    harmonic_bias = 13 * unit / 2
    phase = arb(2).sqrt() * (store + unit/2)
    ordinary_projection = (phase**2 + (unit/2)**2).sqrt()
    terminal_projection = phase
    p4 = (1-(arb(Q)/S)**2).sqrt()
    eta_bound = eta
    projector = projector_guard()
    for k in range(n.bit_length() - 1, 1, -1):
        m = 1 << k
        lower = (1-eta) * arb(2*Q**2) / (m*S)
        upper = (1+eta) * arb(m*S) / 2
        assert 16 < lower < upper < 2**24
        pmax = (upper-lower)/(upper+lower)
        assert pmax + qmax < 1-2*unit
        if m == 4:
            pmax = min(pmax, p4 + eta/(1-eta))
        prior = eta/(1-eta)
        local_q = (1 + 12*pmax) * unit
        projection_noise = ordinary_projection if m > 4 else terminal_projection
        err = prior + local_q + projection_noise
        # Strict magnitude gate for the stored node multiplier.
        assert pmax + local_q + store < 1
        assert projector < U
        local_boxes.append((m, up(err)))
        child_min = arb(4*Q**2)/(m*S)
        left = (unit/2)/((1-eta)*child_min)
        right = harmonic_bias + left
        assert right < 1
        pair_log_squared = (left/(1-left))**2 + (right/(1-right))**2
        assert pair_log_squared <= (7*unit)**2
        level_info.append(dict(parent_degree=m, eta=str(up(eta)),
                               log_l2=str(up(log_l2)), complex_error=str(up(err)),
                               represented_parent_min=str(tr.down(lower)), represented_parent_max=str(up(upper))))
        log_l2 += beta
        eta += (1+eta)*harmonic_bias + unit/(2*child_min)
        eta_bound = max(eta_bound, eta)
    # Bound the log-input contribution separately on each splitting level.
    ratio_j = 2*mcount * (2*eta_bound/(1-eta_bound)).exp() * (initial_log_l2 + mcount*beta)**2
    # Both the direct and reciprocal mean are bounded in every node.
    j_quot = 4*qmax**2 * weight_sum
    j_projection = 4*ordinary_projection**2 * weight_sum
    j_inner = (ratio_j.sqrt() + j_quot.sqrt() + j_projection.sqrt())**2
    # Clamping the represented diagonal to [8192,18432] cannot increase its
    # error. Both interval endpoints are outside the entire legal ideal box.
    assert F(8192) < F(Q*Q,S) < S < 18432
    d_tgt = tr.projection(n)[0]/U
    width_uncalibrated = 1/(1-eta).sqrt()-1
    assert leaf_single_rounding_bound() < 12*u
    allowance = 12*u
    width_uncalibrated += (1+width_uncalibrated)*a(allowance) + unit/(2*d_tgt)
    width, width_ratio = tr.widths_from_inverse(n,up(width_uncalibrated))
    p = tr.Perturbation(root, max(e for m,e in local_boxes if m>4), local_boxes[-1][1],
                        width, width_ratio, j_root, up(j_inner))
    details = dict(levels=level_info, final_diagonal_relative=str(up(eta)),
                   mirror_and_direct_inverse_relative=str(up(width_uncalibrated)),
                   input_ratio_J=str(up(ratio_j)), quotient_J=str(up(j_quot)),
                   projection_and_storage_J=str(up(j_projection)), divider_residual=str(recip),
                   extra_leaf_relative=str(allowance))
    return p, details
