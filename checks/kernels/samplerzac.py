"""Conditional Rényi certificate for a group of 128 direct 84-bit Falcon draws."""
import json
import re
from decimal import Decimal, localcontext
from fractions import Fraction
from math import comb, factorial, floor, log2

from flint import arb, ctx

from locations import IMPLEMENTATION, OUTPUT


def macro_word(source, name):
    """The UINT64_C value of a #define in a C header."""
    values = re.findall(r"(?m)^\s*#define\s+" + name + r"\s+UINT64_C\(\s*(\d+)\s*\)", source)
    assert len(values) == 1, name
    return int(values[0])


def ln2_lower(terms=60):
    """A lower bound on ln 2 = 2 atanh(1/3) = 2 sum_k 3^-(2k+1)/(2k+1)."""
    return 2 * sum(Fraction(1, (2*k + 1) * 3**(2*k + 1)) for k in range(terms))


def forgery_loss(n, beta, tree_bits, leaf_excess, gamma):
    """Upper bound in bits including the paper's integer-reconstruction exception.

    tree_bits bounds the tree comparison at Rényi order gamma, leaf_excess the
    per-draw exp(D_beta)-1 of the leaf.
    """
    ideal_bits, gate_exponent = {512: (128, 871), 1024: (256, 870)}[n]
    attempts = 2**64
    ln2 = ln2_lower()
    # ln(1 + x) <= x. Conditioning on the old 40 offsets also
    # decreases D_beta from the direct sampler to its reference Gaussian.
    u_bits = Fraction(attempts * 2 * n) * leaf_excess / ln2
    a = Fraction(gamma - 1, gamma)
    b = Fraction(beta - 1, beta)
    loss = (1-a*b)*ideal_bits + a*b*tree_bits + b*u_bits
    # The exceptional paths contribute to the reference probability
    # before the two successive applications of Hölder's inequality.
    gate_loss = Fraction(attempts * 2**ideal_bits, 2**gate_exponent) / ln2
    return loss + a*b*gate_loss

H = 1 << 64
SRC = IMPLEMENTATION / "c" / "src"
RUST = IMPLEMENTATION / "rust" / "src" / "direct_group.rs"
SELFTEST = IMPLEMENTATION / "c" / "test" / "selftest.c"
# Leaf order beta, active factor u in hundredths (one-step bound u*2^-77)
# and the printed loss limit in millibits.
PARAMETERS = {512: (1880, 29, 171), 1024: (3072, 13, 448)}
# Rényi order of the tree comparison in the direct signer's transfer.
DIRECT_TREE_ORDER = {512: 5120, 1024: 1664}
# Stated per-coordinate group exponents s, in thousandths of bits.
GROUP_EXPONENT_THOUSANDTHS = {512: 78769, 1024: 79873}
WEIGHT_EXPONENT_HUNDREDTHS = 4801
MARGINAL_EXPONENT = 77
POSITIONS = 128
SUFFIXES = 7
PREFIX_BITS = 20
# The uniform integer U is the 20-bit prefix followed by a full 64-bit reserve word.
U_BITS = 84
# The interval layout has 2^14 cells of 2^6 prefixes each.
CELL_BITS = 14
INTERVALS = 36
# Rounding charged to the Q64 polynomial circuit before the squarings.
POLYNOMIAL_ULPS = 8
DP_BITS = 256

C_WEIGHT = re.compile(
    r"unsigned power = \(unsigned\)\(y>>52\);\s*"
    r"uint64_t frac = \(y & \(\(UINT64_C\(1\)<<52\)-1\)\)<<12;\s*(?:/\*.*?\*/\s*)?"
    r"uint64_t q0 = UINT64_C\((\d+)\) - mulhi64\(frac,UINT64_C\((\d+)\)\);\s*"
    r"uint64_t q2 = UINT64_C\((\d+)\) - mulhi64\(frac,UINT64_C\((\d+)\)\);\s*"
    r"uint64_t q4 = UINT64_C\((\d+)\) - mulhi64\(frac,UINT64_C\((\d+)\)\);\s*"
    r"uint64_t s = mulhi64\(frac,frac\);\s*"
    r"uint64_t u = q0 \+ mulhi64\(s,q2 \+ mulhi64\(s,q4\)\);\s*"
    + r"u = mulhi64\(u,u\);\s*" * 5 +
    r"uint64_t m=mulhi64\(scale,u\);", re.S)
RUST_WEIGHT = re.compile(
    r"let power = \(y >> 52\) as u32;\s*"
    r"let fraction = y << 12;\s*"
    r"let q0 = (\d+) - high_product\(fraction, (\d+)\);\s*"
    r"let q2 = (\d+) - high_product\(fraction, (\d+)\);\s*"
    r"let q4 = (\d+) - high_product\(fraction, (\d+)\);\s*"
    r"let square = high_product\(fraction, fraction\);\s*"
    r"let mut weight = q0 \+ high_product\(square, q2 \+ high_product\(square, q4\)\);\s*"
    + r"weight = high_product\(weight, weight\);\s*" * 5 +
    r"let mass = high_product\(scale, weight\);")


def certify_weight(source, rust):
    """Enclose the Q64 polynomial for 2^(-t/32), five squarings and the endpoint products."""
    found, twin = C_WEIGHT.search(source), RUST_WEIGHT.search(rust)
    assert found and twin, "endpoint circuit changed"
    words = [int(w) for w in found.groups()]
    assert [int(w) for w in twin.groups()] == words
    unit = arb(1)/H
    c = [arb(w)/H for w in words]
    # No wraparound: q_i = C_2i - floor(t C_2i+1) >= 0, the inner sum stays
    # below C2 + C4, and u <= C0 + 1 - t(C1 - C2 - C4) <= C0 + 1 < 2^64.
    assert all(words[2*i] >= words[2*i+1] for i in range(3))
    assert words[0] + 1 < H and words[1] >= words[2] + words[4]
    # Absolute rounding in ulps. Each floor costs below one ulp, s = t^2 is
    # floored, and every product with s <= 1 passes on the error of the factor.
    e_q = arb(1)
    e_b = e_q + c[4] + e_q*unit + 1
    e_inner = e_q + e_b
    e_c = e_inner + c[2] + c[4] + e_inner*unit + 1
    rounding = e_q + e_c
    assert rounding <= POLYNOMIAL_ULPS
    coefficients = [arb((-1)**i * w)/H for i, w in enumerate(words)]
    l, rad = arb(2).log()/32, arb(1)/128
    error = arb(0)
    for i in range(64):
        mid = (2*i+1)*rad
        enclosure = arb(0)
        for j in range(6):
            approx = sum(coefficients[k]*comb(k,j)*mid**(k-j) for k in range(j,6))
            exact = (-l)**j*(-l*mid).exp()/factorial(j)
            enclosure += abs(approx-exact)*rad**j
        error = error.max(enclosure + (l*rad)**6/factorial(6))
    approximation_bits = int((-1000*(error*l.exp()).log()/arb(2).log()).lower().floor().unique_fmpz())
    # Relative error of u against exp(-l t) >= exp(-l), then five squarings.
    # A squaring floors a value above 0.49, a relative loss below 3 ulps; the
    # floors only decrease.
    error = (error + POLYNOMIAL_ULPS*unit)*l.exp()
    smallest = (1-error)**32 * (1-3*unit)**31 / 2
    assert smallest > arb(49)/100
    error = ((1+error)**32 - 1).max(1 - (1-error)**32 * (1-3*unit)**31)
    # m = floor(scale*u/2^64) with scale >= 2^64 * 0.56/sqrt(2 pi) - 1 and
    # u > 0.49 * 2^64, so m > 2^64/10 and its floor costs below 10 ulps.
    assert (arb(56)/100/(2*arb.pi()).sqrt()-unit)*smallest > arb(1)/10
    error = (1+error)*(1+10*unit)-1
    arg_error = 37*arb(1)/2**58 + 3*(arb(37)/2)**2/H + 2*arb(1)/2**52
    error = (1+error)*(1+30*unit)*(arb(2).log()*arg_error).exp()-1
    assert error < 2**(-arb(WEIGHT_EXPONENT_HUNDREDTHS)/100)
    for word, exact in [(13306513097844322492, 1/(2*arb(2).log())),
                        (7359186146747302452, 1/(2*arb.pi()).sqrt())]:
        assert f"UINT64_C({word})" in source and str(word) in rust and abs(exact*H - word) < arb(1)/2
    return error, rounding, approximation_bits


def layout(source, name, rust=False):
    pattern = rf"const {name}: \[u32; 36\] = \[([^\]]*)\]" if rust else rf"{name}\[36\] = \{{([^}}]*)\}}"
    found = re.findall(pattern, source)
    assert len(found) == 1, name
    starts = [int(x) for x in found[0].replace("\n", " ").split(",") if x.strip()]
    assert len(starts) == INTERVALS
    return starts


def certify_slots(source, rust, selftest, header):
    """Check the 14-bit interval layout of each degree and the capacity of every interval."""
    for n in (512, 1024):
        starts = layout(source, f"leaf_starts_{n}")
        assert layout(rust, f"STARTS_{n}", rust=True) == starts
        assert layout(selftest, f"cell_starts_{n}") == starts
        # The decoders take min(cell, 22) for the first intervals.
        assert starts[:23] == list(range(23))
        assert all(a < b for a, b in zip(starts, starts[1:])) and starts[-1] < 1 << CELL_BITS
        vmin = arb(macro_word(header, f"FALCON_ISIGMA_MIN_{n}"))/H
        vmax = arb(macro_word(header, f"FALCON_ISIGMA_MAX_{n}"))/H
        assert arb(56)/100 < vmin < vmax < arb(79)/100
        eps = 2**(-arb(WEIGHT_EXPONENT_HUNDREDTHS)/100)
        for j, start in enumerate(starts):
            cells = (starts[j+1] if j+1 < INTERVALS else 1 << CELL_BITS) - start
            k = 18 - j//2
            # Odd j is the near side of the nearest integer, at distance at
            # least k - 1/2 (the Q58 distance is exact at a half center).
            dist = arb(k) - arb(1)/2 if j % 2 else arb(k)
            # The maximum of v*exp(-(v*dist)^2/2) occurs at v=1/dist,
            # or the closer endpoint of the admitted interval.
            v = (1/dist).max(vmin).min(vmax)
            probability = v/(2*arb.pi()).sqrt() * (-(v*dist)**2/2).exp()
            # The 84-bit endpoint floor(p*2^84) then stays below cells*2^70,
            # so no value of U in the interval can lie past its last row.
            assert probability * (1 + eps) < arb(cells)/2**CELL_BITS, (n, j)


def moment_bound(vl, vh, dl, dh, order):
    """Upper bound on exp(D_order)-1 over a box of inverse widths and centers."""
    one = arb(1)
    # Poisson summation gives 1 + theta for the discrete normalizer relative
    # to the continuous one. Bound the first cosine and the remaining series.
    h = (-2*arb.pi()**2/vh**2).exp()
    hmin = (-2*arb.pi()**2/vl**2).exp()
    cmin, cmax = (2*arb.pi()*dh).cos(), (2*arb.pi()*dl).cos()
    higher = 2*h**4/(1-h**5)
    theta_hi = 2*(hmin*cmax).max(h*cmax) + higher
    theta_lo = 2*(hmin*cmin).min(h*cmin) - higher
    norm = (2*arb.pi()).sqrt()
    low, high = vl/norm/(1+theta_hi), vh/norm/(1+theta_lo)
    a, b = vl**2/2, vh**2/2
    p0 = low*(-b*dh**2).exp()
    eps = 2**(-arb(WEIGHT_EXPONENT_HUNDREDTHS)/100)
    pos = arb(0).max((1+theta_hi)*(1+eps)-1)
    neg = arb(0).max(1-(1+theta_lo)*(1-eps))
    if not order*pos < one/2:
        return None
    loss, modal = arb(0), arb(0)
    for nearest, farthest in ((dh, dl), (-dl, -dh)):
        missing, excess = arb(0), arb(0)
        for k in range(1, 19):
            lo, hi = low*(-b*(k-farthest)**2).exp(), high*(-a*(k-nearest)**2).exp()
            # The cell count is floored. Only the negative error needs the
            # grid unit. The centered power function cancels the linear term.
            error = hi*neg + one/2**U_BITS
            up = order*hi*pos**2/(2*(1-order*pos))
            down = error.min(hi).min(order*error**2/(2*lo))
            loss += up.max(down)
            excess += pos*hi
            missing += error.min(hi)
        tail = high*(-a*(19-nearest)**2).exp()/(1-(-a*(39-2*nearest)).exp())
        loss += tail
        modal += excess.max(missing+tail)
    # All unassigned values of U return the mode, so the total errors from the
    # two arms (including the omitted tails) control its probability error.
    ratio = modal/p0
    if not order*ratio < one/2:
        return None
    up = order*modal*ratio/(2*(1-order*ratio))
    down = modal.min(high).min(order*modal**2/(2*p0))
    loss += up.max(down)
    return loss/(1-loss) if loss < 1 else None


def ceil_div(x, y):
    return -(-x // y)


def group_deltas(order, active_factor, prefix_bits, positions, max_suffixes):
    """Rational upper bounds on the per-coordinate exp(D)-1, indexed by K.

    active_factor is u in hundredths, for a fresh one-step bound u*2^-77.
    """
    assert 11 <= prefix_bits < U_BITS and 0 <= max_suffixes <= positions
    ctx.prec = 320
    one = arb(1)
    vmin, vmax = arb(56)/100, arb(79)/100
    theta_term = (-2*arb.pi()**2/vmax**2).exp()
    theta = 2*theta_term/(1-theta_term**3)
    assert theta < one/2**40
    norm = (2*arb.pi()).sqrt()
    p_mode = vmin/norm*(-vmax**2/8).exp()/(1+theta)
    assert p_mode > one/5
    tails = (2*vmax/norm * (-(vmin*arb(37)/2)**2/2).exp() /
             ((1-theta)*(1-(-vmin**2*19).exp())))
    eps = 2**(-arb(WEIGHT_EXPONENT_HUNDREDTHS)/100)
    ratio = 1 + one/2**36
    # Sum the nonmodal errors plus tails for the relative error at the mode.
    # Other atoms have only the normalizer and the weight error on their upper side.
    eta = theta + (1+theta)*eps + 36*one/2**U_BITS + tails
    assert eta/p_mode < ratio-1 and (1+theta)*(1+eps) < ratio
    unit = one/2**prefix_bits
    mass = sum(2*unit.min(ratio*vmax/norm*(-(vmin*(i-one/2))**2/2).exp()/(1-one/2**40))
               for i in range(1,19))
    scale = 1 << DP_BITS

    def upper(x, bits):
        return int((x*2**bits).upper().ceil().unique_fmpz())

    # Integer numerators over 2^256, each rounded upward. The ratio is
    # (2^64+2^28)/2^64 and the mass is rounded up to a multiple of 2^-64.
    active = upper(((order-1)*active_factor*one/(100*2**MARGINAL_EXPONENT)).exp(), DP_BITS)
    hit = ceil_div(36*(2**36+1)**(order-1)*scale, 2**(prefix_bits+36*(order-1)))
    r, m = 2**64+2**28, upper(mass, 64)
    exhausted = active + ceil_div(((r+5*m)**order-r**order)*scale, 5*2**(64*order))
    assert exhausted >= active > hit > 0
    # Conditional on an equality (one row in each of the 36 intervals), the
    # fresh reserve word is spent. Once none remains, the mode alone can gain
    # mass. Induct backwards over the group, uniformly over the preceding
    # sample history. The coefficients are nonnegative, so upward rounding
    # keeps upper bounds. The bounds decrease in K, so the upward-rounded hit
    # is also conservative.
    f = [scale]*(max_suffixes+1)
    for _ in range(positions):
        assert all(x >= y for x, y in zip(f, f[1:]))
        f = [ceil_div(exhausted*f[0], scale)] + [ceil_div((active-hit)*f[j]+hit*f[j-1], scale)
                                                 for j in range(1,len(f))]
    # Bernoulli's inequality: F^(1/k)-1 <= (F-1)/k for k = positions*(order-1).
    return [Fraction(bound-scale, scale*positions*(order-1)) for bound in f]


def thousandths_below(x):
    """Largest k with x <= 2^(-k/1000), decided with integers."""
    x = Fraction(x)
    assert 0 < x < 1
    k = floor(-1000*log2(float(x)))
    while x.numerator**1000 * 2**k > x.denominator**1000:
        k -= 1
    while x.numerator**1000 * 2**(k+1) <= x.denominator**1000:
        k += 1
    return k


def stated_delta(k):
    """Least D/2^DP_BITS >= 2^(-k/1000), decided with integers (the delta of the Lean loss bound)."""
    with localcontext() as context:
        context.prec = 200
        d = int(Decimal(2) ** (Decimal(DP_BITS) - Decimal(k)/1000)) - 2
    while d**1000 * 2**k < 2**(DP_BITS*1000):
        d += 1
    while (d-1)**1000 * 2**k >= 2**(DP_BITS*1000):
        d -= 1
    return Fraction(d, 2**DP_BITS)


def certify_leaf():
    ctx.prec = 256
    source = (SRC / "direct_leaf_group.c").read_text()
    rust = RUST.read_text()
    selftest = SELFTEST.read_text()
    header = (SRC / "params.h").read_text()
    interface = (SRC / "direct_leaf.h").read_text()
    group_bytes = POSITIONS*PREFIX_BITS//8 + SUFFIXES*8
    assert re.search(rf"FALCON_GROUP_PAIRS\s*=\s*{POSITIONS//2}\b", interface)
    assert re.search(rf"FALCON_GROUP_RANDOM_BYTES\s*=\s*{group_bytes}\b", interface)
    assert re.search(rf"FALCON_GROUP_SCRATCH_BYTES\s*=\s*{group_bytes+8+4*POSITIONS}\b", interface)
    # This certificate covers the default shared-reserve configuration.
    # Check the feature guards as well as the literals, regardless of source order.
    for name, value in (("PREFIX_BITS", PREFIX_BITS), ("BLOCK_BYTES", group_bytes), ("BLOCK_DRAWS", POSITIONS)):
        guard = '#[cfg(not(feature = "independent80"))]'
        declaration = f"const {name}: u32" if name == "PREFIX_BITS" else f"pub(crate) const {name}: usize"
        assert f"{guard}\n{declaration} = {value};" in rust, name
    weight_error, rounding, approximation_bits = certify_weight(source, rust)
    certify_slots(source, rust, selftest, header)
    offsets = [int(i) for i in re.findall(r"read_chunk\(storage\+(\d+),8\)", source)]
    assert offsets == list(range(POSITIONS*PREFIX_BITS//8,group_bytes,8))
    assert len(offsets) == SUFFIXES
    # Full 64-bit reserve words, the all-ones exhausted word and a strict comparison.
    for needle in ("uint64_t tail=UINT64_MAX;", "unsigned fits=tail<cut_lo;", "equal&fits",
                   "(0-(uint64_t)(power < 84))", "m >> ((power + 44) & 63)", "m >> ((power - 20) & 63)",
                   "m << ((20 - power) & 63)"):
        assert needle in source, needle
    for needle in ("let mut value = u64::MAX;", "(word < low)", "mask(power < 64 + PREFIX_BITS)",
                   "mass.wrapping_shr(power + (64 - PREFIX_BITS))", "mask(power < PREFIX_BITS)",
                   "mass.wrapping_shl(PREFIX_BITS.wrapping_sub(power))",
                   "mass.wrapping_shr(power.wrapping_sub(PREFIX_BITS))"):
        assert needle in rust, needle
    assert "SUFFIX_MASK" not in rust and "UINT64_MAX >> 4" not in source
    weight_bits = int((-1000*weight_error.log()/arb(2).log()).lower().floor().unique_fmpz())
    print(f"Endpoint weights: degree-5 polynomial within 2^-{approximation_bits/1000:.3f} of 2^(-t/32), "
          f"circuit rounding below {int((rounding*1000).upper().ceil().unique_fmpz())/1000:.3f} ulps "
          f"(charged {POLYNOMIAL_ULPS}); after five squarings "
          f"the relative error before the grid floor is < 2^-{weight_bits/1000:.3f}; the leaf bounds use "
          f"2^-{WEIGHT_EXPONENT_HUNDREDTHS/100:.2f}.")
    print("Interval layouts: 36 intervals of 14-bit cells per degree hold every endpoint.")
    for n, (order, active_factor, _) in PARAMETERS.items():
        threshold = arb(active_factor)/100/2**MARGINAL_EXPONENT
        lo = arb(macro_word(header, f"FALCON_ISIGMA_MIN_{n}"))/H
        hi = arb(macro_word(header, f"FALCON_ISIGMA_MAX_{n}"))/H
        assert arb(56)/100 < lo < hi < arb(79)/100
        boxes = [(lo, hi, arb(0), arb(1)/2, 0)]
        count = 0
        while boxes:
            vl, vh, dl, dh, depth = boxes.pop()
            bound = moment_bound(vl, vh, dl, dh, order)
            if bound is not None and bound < threshold:
                count += 1
                continue
            assert depth < 20, "could not enclose the leaf distribution"
            if 10*(vh-vl) > dh-dl:
                mid = (vh+vl)/2
                boxes.extend(((vl, mid, dl, dh, depth+1), (mid, vh, dl, dh, depth+1)))
            else:
                mid = (dh+dl)/2
                boxes.extend(((vl, vh, dl, mid, depth+1), (vl, vh, mid, dh, depth+1)))
        delta = group_deltas(order, active_factor, PREFIX_BITS, POSITIONS, SUFFIXES)[SUFFIXES]
        exponent = thousandths_below(delta)
        assert exponent >= GROUP_EXPONENT_THOUSANDTHS[n]
        print(f"Falcon-{n}: with a full 84-bit U, exp(D_{order}) - 1 < {active_factor/100:.2f} * 2^-77 on {count} boxes; "
              f"128 draws with 7 reserve words give exp(D_{order}/128) - 1 < 2^-{exponent/1000:.3f}.")


def certify_signer():
    # Each subtree has an integer number of complete groups. The uniform
    # group estimate composes at group boundaries, including adaptive inputs.
    tables = json.loads((OUTPUT / "direct_tree.json").read_bytes())
    for n, (order, active_factor, millibits) in PARAMETERS.items():
        assert n % POSITIONS == 0
        gamma = DIRECT_TREE_ORDER[n]
        tree = tables[str(n)]["exact"]
        assert int(tree["direct_tree_order"]) == gamma
        # The transfer uses the stated per-coordinate bound 2^-s (s in thousandths, rounded
        # up to a multiple of 2^-256), as the paper and Cert/DirectLoss.lean do, not the
        # slightly smaller value of the recursion.
        delta = group_deltas(order, active_factor, PREFIX_BITS, POSITIONS, SUFFIXES)[SUFFIXES]
        stated = stated_delta(GROUP_EXPONENT_THOUSANDTHS[n])
        assert delta <= stated
        loss = forgery_loss(n, order, Fraction(tree["direct_tree_bits"]), stated, gamma)
        limit = Fraction(millibits, 1000)
        assert loss < limit
        print(f"Falcon-{n}: grouped direct signer forgery-exponent loss < {float(limit):.3f} bits "
              f"(upper bound {ceil_div(loss.numerator*10**6, loss.denominator)/10**6:.6f}) "
              f"at orders {gamma} and {order}.")
