"""Reproduce the Appendix C.4 bisection witnesses for the 80- and 84-bit grids.

Uses the integer interval operations from gen_moment, matching Cert/Online
and Cert/Budget. The real expressions and validity tests are specified by
Cert/FullMomentWindow and Cert/FullMoment. Lean verifies the entire partition
and the strict inequalities independently of this generator.

Run with --check for a read-only witness comparison, --write to regenerate,
or --lean for comparison, compilation, and an axiom audit.
"""
import argparse
from pathlib import Path
import subprocess
import sys
from textwrap import fill
from typing import NamedTuple

from gen_moment import (
    B, DS, HALF, ONE, PI, S, TWO, VB, VS, ZERO,
    add, bmax, bmin, div, exp_neg, frac, lean, mul, nat, sq, sqrt, sub,
)


# Adjacent dyadic endpoints for 2^(-4801/100), as in Circuit.epsilonB.
EPS_LO = 5406909838699773718807296029254923320952
assert EPS_LO**100 * 2**4801 <= S**100 < (EPS_LO + 1)**100 * 2**4801
WEIGHT_EPS = B(EPS_LO, EPS_LO + 1)


class Result(NamedTuple):
    valid: bool
    pos: B
    p0: B
    far: B
    lost: B
    gap: B
    total: B


def power(x, n, depth=12):
    if depth == 0:
        assert n == 0
        return ONE
    y = sq(power(x, n // 2, depth - 1))
    return y if n % 2 == 0 else mul(x, y)


def distance(x, y):
    return add(sub(x, y), sub(y, x))


def circuit(n, vl, vh, dl, dh, bits):
    """Evaluate the directed boxes shared by the C.4 and C.5 checks."""
    valid = 2 <= n and 0 < vl <= vh and dl <= dh and 2 * dh <= DS
    vl, vh, dl, dh = frac(vl, VS), frac(vh, VS), frac(dl, DS), frac(dh, DS)
    h = exp_neg(div(mul(mul(TWO, PI), PI), sq(vh)))
    theta = div(mul(TWO, h), sub(ONE, mul(sq(h), h)))
    e = add(theta, mul(add(ONE, theta), WEIGHT_EPS))
    normalizer = sqrt(mul(TWO, PI))
    low = div(vl, mul(normalizer, add(ONE, theta)))
    high = div(vh, mul(normalizer, sub(ONE, theta)))
    a, b = mul(sq(vl), HALF), mul(sq(vh), HALF)
    p0 = mul(low, exp_neg(mul(b, sq(dh))))
    valid = valid and all(x.ok and x.hi < S for x in (theta, e, p0))

    def upper(arm, k):
        near = add(nat(k), dl) if arm else distance(nat(k), dh)
        return mul(high, exp_neg(mul(a, sq(near))))

    def lower(arm, k):
        far = add(nat(k), dh) if arm else distance(nat(k), dl)
        return mul(low, exp_neg(mul(b, sq(far))))

    # Circuit.remB(t) = R_n(1 + t).
    def remainder(t):
        return sub(power(add(ONE, t), n), add(ONE, mul(nat(n), t)))

    u = frac(1, 2**bits)
    alpha = sub(ONE, e)
    threshold = div(u, alpha)
    alpha_pow = power(alpha, n)
    tail_ratio = exp_neg(mul(a, nat(38)))
    extras, tails = ZERO, ZERO
    for arm in (False, True):
        for k in range(1, 19):
            x = bmin(upper(arm, k), bmax(lower(arm, k), threshold))
            y = sub(alpha, div(u, x))
            inc = sub(add(power(y, n), mul(nat(n), sub(alpha, y))), alpha_pow)
            extras = add(extras, mul(x, inc))
        tails = add(tails, div(upper(arm, 19), sub(ONE, tail_ratio)))

    other = sub(ONE, p0)
    lost = add(add(mul(e, other), mul(nat(36), u)), tails)
    gap = sub(p0, lost)
    center = mul(p0, remainder(div(lost, p0)))
    total = add(add(mul(other, remainder(e)), extras), add(mul(nat(n - 1), tails), center))
    return Result(valid, e, p0, upper(False, 11), lost, gap, total)


def check(n, delta, vl, vh, dl, dh, bits=80):
    """Keep the exact endpoints, delaying division until the tree is complete."""
    if not 2 <= n < 2**12:
        raise ValueError("Order outside the certified range")
    c = circuit(n, vl, vh, dl, dh, bits)
    scaled = c.total.hi * 2**81
    ok = (c.valid and c.gap.ok and c.gap.lo > 0 and c.total.ok
          and scaled < (n - 1) * delta * S)
    return ok, c.total


def check_shared(n, vl, vh):
    """FullMomentShared and FullMomentFar on the unsubdivided rectangle."""
    c = circuit(n, vl, vh, 0, DS // 2, 84)
    den = 2**36
    assert c.valid and c.p0.ok and S < 5 * c.p0.lo
    assert c.pos.ok and c.pos.hi * den < S
    assert c.lost.ok and c.lost.hi * den < c.p0.lo
    assert c.far.ok and (den + 1) * c.far.hi * 2**23 < den * S
    # The common denominator of ρ and ρ + 5M is 2^36, M = 22 / 2^20.
    assert 36 * (den + 1)**(n - 1) < 37 * den**(n - 1)
    assert (60 * (n - 1) * den**n + 2 * (den + 1 + 110 * 2**16)**n * 2**81
            < 2**81 * den**n + 2 * (den + 1)**n * 2**81)


def split(n, delta, bits, vl, vh, dl, dh, depth=0):
    ok, value = check(n, delta, vl, vh, dl, dh, bits)
    if ok:
        return ("leaf",), 1, depth, value
    if depth >= 48:
        raise ArithmeticError((n, delta, vl, vh, dl, dh, value))
    if depth % 3 != 2:
        assert (vl + vh) % 2 == 0
        mid = (vl + vh) // 2
        axis = "V"
        left, right = (vl, mid, dl, dh), (mid, vh, dl, dh)
    else:
        assert (dl + dh) % 2 == 0
        mid = (dl + dh) // 2
        axis = "D"
        left, right = (vl, vh, dl, mid), (vl, vh, mid, dh)
    l, lc, ld, lv = split(n, delta, bits, *left, depth + 1)
    r, rc, rd, rv = split(n, delta, bits, *right, depth + 1)
    return (axis, l, r), lc + rc, max(ld, rd), bmax(lv, rv)


def audit_lean(root):
    """Build the leaf proofs and require a kernel report for every listed declaration."""
    targets = (
        "Math.FullLeafIndependent",
        "Math.IndependentProposition",
        "Math.FullLeafDepletion",
        "Math.FullLeafHistory",
        "Cert.FullMomentFar",
    )
    declarations = {
        "Math.FullLeaf": (
            "distribution84_iff", "Window.fourier_tail_cube", "Window.gaussNorm_bounds_cube",
            "Window.norm_bounds", "Window.tail_le", "tails_eq", "rem_binomial", "rem_symmetric",
            "rem_convex", "rem_upper", "increment_eq", "rem_downward", "floor_max", "term_le",
            "center_secant", "center_le", "center_error", "centered_sum", "centered_leaf",
            "local_moment", "box_moment", "partitions", "bisections_ok", "independent_moment",
            "active_moment", "independent_divergence",
        ),
        "Cert.FullMoment.Display": (
            "upper_check", "value_upper", "value_lower", "rounded", "root_of_display",
        ),
        "Cert.FullMoment": (
            "tree_80_512_display", "tree_80_1024_display", "tree_84_512_display", "tree_84_1024_display",
            "tree_80_512_rounded", "tree_80_1024_rounded", "tree_84_512_rounded", "tree_84_1024_rounded",
            "Circuit.epsilonB", "Circuit.valid_sound", "Circuit.th_val", "Circuit.tail_val",
            "Circuit.lost_val", "Circuit.rem_val", "Circuit.base_val", "Circuit.center_val",
            "Circuit.cost_val", "Circuit.total_val", "check_sound", "checkTree_sound", "root_sound",
            "tree_80_512_ok", "tree_80_1024_ok", "tree_84_512_ok", "tree_84_1024_ok",
        ),
        "Math.IndependentLeafAlgorithm": (
            "proposition_two", "proposition_two_512", "proposition_two_1024",
        ),
        "Cert.FullMomentShared": (
            "rectangle_ok", "likelihood_check", "rectangle_bounds", "covered", "center_ratio",
            "active", "power_checks", "boundary", "moved", "exhausted22", "exhausted",
        ),
        "Cert.FullMomentFar": (
            "far_check", "far_box", "shared_inequalities", "far_gaussian", "far_neighbor",
            "moved_split", "moved",
        ),
        "Math.FullReserveBinomial": ("difference", "increment", "center_gain", "moment_of_moved"),
        "Math.FullLeafIndependent": ("moment", "divergence_lt", "divergence"),
        "Math.FullLeafShared": ("thinning", "boundary_le", "bounds_strict", "bounds"),
        "Math.FullLeafDepletion": ("low_lt", "div_high", "neighbor", "center", "center_bounds"),
        "Math.FullLeafRequests": (
            "past", "weighted_hit", "Bound.step", "block_moment", "mean",
            "probability", "numerical", "eighth",
        ),
        "Math.FullLeafHistory": ("count_step", "before_unchanged", "joint", "given_state"),
    }
    command = [sys.executable, "scripts/full_build.py", "shared"]
    command.extend("FalconQ64." + target for target in targets)
    command.extend(["--audit", "--axioms"])
    for namespace, names in declarations.items():
        command.extend(f"FalconQ64.{namespace}.{name}" for name in names)
    sys.stdout.flush()
    subprocess.run(command, cwd=root, check=True)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the Lean witness file")
    parser.add_argument("--check", action="store_true", help="compare with the Lean witness file")
    parser.add_argument("--lean", action="store_true",
                        help="also check witnesses, build the common proofs and audit their axioms")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    path = root / "FalconQ64/Cert/FullMomentTrees.lean"
    witness = [
        "/- Bisection witnesses from scripts/direct/full_moment.py. -/",
        "import FalconQ64.Cert.FullMomentDisplay",
        "",
        "set_option autoImplicit false",
        "",
        "namespace FalconQ64.Cert.FullMoment",
        "",
        "open DirectMoment (Tree)",
        "",
    ]
    for deg, beta, bound in [(512, 2680, 9), (1024, 3840, 8)]:
        vl, vh = VB[deg]
        check_shared(beta, vl << 26, vh << 26)
        for bits, delta in [(80, bound), (84, 6)]:
            tree, count, depth, worst = split(beta, delta, bits, vl << 26, vh << 26, 0, DS // 2)
            # The printed value rounds the largest bound strictly upwards.
            # Both endpoints must be inside the same six-decimal interval.
            den = (beta - 1) * S
            scale = 2**81 * 1_000_000
            ceiling = worst.hi * scale // den + 1
            assert worst.ok and (ceiling - 1) * den < worst.lo * scale
            assert worst.hi * scale < ceiling * den <= delta * 1_000_000 * den
            digits = f"{ceiling // 1_000_000}.{ceiling % 1_000_000:06d}"
            print(f"{deg}, {bits} bits, {count} boxes, depth {depth}, maximum < {digits} * 2^(-81) nats")
            name = f"tree_{bits}_{deg}"
            witness += [
                f"/-- {count} boxes, maximum depth {depth}. -/",
                f"def {name} : Tree :=",
                fill(lean(tree), width=100, initial_indent="  ", subsequent_indent="    "),
                "",
                f"theorem {name}_display : Display.checkDisplay .n{deg} {bits} {ceiling} {name} = true := by",
                "  decide +kernel",
                "",
                f"theorem {name}_rounded : Display.Rounded .n{deg} {bits} {ceiling} {name} :=",
                f"  Display.rounded {name}_display (by decide +kernel)",
                "",
                f"theorem {name}_ok : root .n{deg} {bits} {delta} {name} = true :=",
                f"  Display.root_of_display {name}_display (by decide +kernel)",
                "",
            ]
    content = "\n".join(witness + ["end FalconQ64.Cert.FullMoment", ""])
    if args.write:
        path.write_text(content, encoding="utf-8", newline="\n")
    if (args.check or args.lean) and content != path.read_text(encoding="utf-8"):
        raise SystemExit(f"Different witnesses in {path}")
    if args.lean:
        audit_lean(root)


if __name__ == "__main__":
    main()
