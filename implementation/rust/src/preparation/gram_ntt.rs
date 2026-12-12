//! Fixed-schedule NTTs for the public key, `G`, the determinant check and
//! the cross polynomial.
//! Intermediate residues are in [0,4p). The twiddle index is public.

#[derive(Clone, Copy)]
struct Twiddle {
    value: u32,
    quotient: u32,
}

const fn shoup_twiddle(value: u32, p: u32) -> Twiddle {
    Twiddle { value, quotient: (((value as u64) << 32) / p as u64) as u32 }
}

const fn twiddles(p: u32, root: u32, inverse: bool) -> [Twiddle; 1024] {
    let mut powers = [1u32; 2048];
    let mut i = 1;
    while i < powers.len() {
        powers[i] = ((powers[i - 1] as u64 * root as u64) % p as u64) as u32;
        i += 1;
    }
    let mut result = [Twiddle {
        value: 0,
        quotient: 0,
    }; 1024];
    i = 0;
    while i < result.len() {
        // The odd-root transform tables use the ten low bits in reverse order.
        let mut k = 0;
        let mut bit = 0;
        while bit < 10 {
            k = (k << 1) | ((i >> bit) & 1);
            bit += 1;
        }
        let value = powers[if inverse { (2048 - k) & 2047 } else { k }];
        result[i] = shoup_twiddle(value, p);
        i += 1;
    }
    result
}
use crate::Q;
const IGM: [Twiddle; 1024] = twiddles(Q, 7, true);

#[inline(always)]
fn reduce(x: u32, p: u32) -> u32 {
    let d = x.wrapping_sub(p);
    d.wrapping_add(0u32.wrapping_sub(d >> 31) & p)
}

#[inline(always)]
fn product<const P: u32>(x: u32, twiddle: Twiddle) -> u32 {
    let q = ((x as u64 * twiddle.quotient as u64) >> 32) as u32;
    x.wrapping_mul(twiddle.value)
        .wrapping_sub(q.wrapping_mul(P))
}

#[inline(always)]
fn canonical<const P: u32>(x: u32) -> u32 {
    reduce(reduce(x, 2 * P), P)
}

#[inline(always)]
fn forward_butterfly<const P: u32>(x: u32, y: u32, t: Twiddle) -> (u32, u32) {
    let u = reduce(x, 2 * P);
    let v = product::<P>(y, t);
    (u + v, u + 2 * P - v)
}

#[inline(always)]
fn inverse_butterfly<const P: u32>(x: u32, y: u32, t: Twiddle) -> (u32, u32) {
    let (u, v) = (reduce(x, 2 * P), reduce(y, 2 * P));
    (u + v, product::<P>(u + 2 * P - v, t))
}


#[inline(always)]
fn butterfly<const P: u32, const INVERSE: bool>(x: u32, y: u32, t: Twiddle) -> (u32, u32) {
    if INVERSE { inverse_butterfly::<P>(x, y, t) } else { forward_butterfly::<P>(x, y, t) }
}

#[inline(always)]
fn butterfly_block<const P: u32, const INVERSE: bool>(lo: &mut [u32], hi: &mut [u32], t: Twiddle) {
    let count = lo.len().min(hi.len());
    let mut j = 0;
    while j < count {
        let pair = butterfly::<P, INVERSE>(lo[j], hi[j], t);
        (lo[j], hi[j]) = pair;
        j += 1;
    }
}

#[inline(always)]
fn transform_stage<const P: u32, const INVERSE: bool>(
    mut remaining: &mut [u32], table: &[Twiddle], m: usize,
) {
    let len = remaining.len() / m;
    let half = len / 2;
    let mut i = 0;
    while i < m {
        let (block, tail) = remaining.split_at_mut(len);
        let (lo, hi) = block.split_at_mut(half);
        butterfly_block::<P, INVERSE>(lo, hi, table[m + i]);
        remaining = tail;
        i += 1;
    }
}

/// n^-1 mod p is p - (p-1)/n; Shoup factors for n = 512 and 1024.
const fn inverse_scales(p: u32) -> [Twiddle; 2] {
    [shoup_twiddle(p - (p - 1) / 512, p), shoup_twiddle(p - (p - 1) / 1024, p)]
}
const Q_SCALE: [Twiddle; 2] = inverse_scales(Q);

/// Test-only: the twiddle and scale tables as (value, quotient) pairs.
#[cfg(test)]
pub(super) fn table_words() -> alloc::vec::Vec<(alloc::string::String, alloc::vec::Vec<i128>)> {
    use alloc::string::ToString;
    let pairs = |t: &[Twiddle]| t.iter().flat_map(|w| [i128::from(w.value), i128::from(w.quotient)]).collect();
    alloc::vec![
        ("expansion.q_inverse".to_string(), pairs(&IGM)),
        ("expansion.q_scale".to_string(), pairs(&Q_SCALE)),
        ("expansion.lift_forward".to_string(), pairs(&LIFTED)),
        ("expansion.lift_inverse".to_string(), pairs(&LIFTED_INV)),
        ("expansion.lift_scale".to_string(), pairs(&LIFTED_SCALE)),
    ]
}

/// Inverse transform modulo q.
fn inverse(a: &mut [u32]) {
    let mut m = a.len() / 2;
    while m > 0 {
        transform_stage::<Q, true>(a, &IGM, m);
        m /= 2;
    }
    let scale = Q_SCALE[usize::from(a.len() == 1024)];
    let mut j = 0;
    while j < a.len() {
        a[j] = reduce(product::<Q>(a[j], scale), Q);
        j += 1;
    }
}

fn lift_coefficients<const P: u32>(v: &[i8], a: &mut [u32]) {
    let mut i = 0;
    while i < v.len() {
        a[i] = (P as i32 + i32::from(v[i])) as u32;
        i += 1;
    }
}

#[inline(always)]
fn dot<const M: u32>(x: u32, y: u32, u: u32, v: u32) -> u32 {
    ((x as u64 * y as u64 + u as u64 * v as u64) % M as u64) as u32
}

#[inline(always)]
fn q_product(x: u32, h: u32) -> u32 {
    x * h % Q
}

#[inline(always)]
fn centered<const P: u32>(r: u32) -> i32 {
    r as i32 - i32::from(r > P / 2) * P as i32
}


// The 2048th root congruent to 7 modulo q. Reducing a transformed
// coefficient modulo q therefore gives the ordinary public-key NTT slot.
const Q_SQUARED: u32 = Q * Q;
const LIFTED: [Twiddle; 1024] = twiddles(Q_SQUARED, 40652019, false);
const LIFTED_INV: [Twiddle; 1024] = twiddles(Q_SQUARED, 40652019, true);
const LIFTED_SCALE: [Twiddle; 2] = inverse_scales(Q_SQUARED);

fn lifted_forward(a: &mut [u32]) {
    let mut m = 1;
    while m < a.len() {
        transform_stage::<Q_SQUARED, false>(a, &LIFTED, m);
        m *= 2;
    }
    let mut i = 0;
    while i < a.len() {
        a[i] = canonical::<Q_SQUARED>(a[i]);
        i += 1;
    }
}

/// Forward transform modulo q² of the small polynomial `v` into `a`
/// (same length as `v`).
fn lifted_eval(v: &[i8], a: &mut [u32]) {
    lift_coefficients::<Q_SQUARED>(v, a);
    lifted_forward(a);
}

/// `x^(q-2) mod q`; the exponent is public.
#[inline(always)]
fn inverse_q(x: u32) -> u32 {
    let mut r = 1u32;
    let mut bit = 14u32;
    while bit > 0 {
        bit -= 1;
        r = q_product(r, r);
        if ((Q - 2) >> bit) & 1 == 1 {
            r = q_product(r, x);
        }
    }
    r
}

/// Public key h = g/f modulo q in the NTT domain (batch inversion), then
/// G = F h and the determinant check fG - gF = q modulo q², as the C
/// `bind_lifted`. `work` holds the four transforms of f, g, F and G (4n
/// words); `public` receives h (n words). Returns 1 if f is not invertible
/// modulo q (a zero slot is replaced by 1 so the batch inversion stays
/// defined), G has a coefficient outside [-127, 127] or the determinant
/// check fails, and 0 otherwise.
pub(super) fn bind_lifted(f: &[i8], g: &[i8], big_f: &[i8], work: &mut [u32], public: &mut [u16]) -> u32 {
    let n = f.len();
    let (fe, rest) = work.split_at_mut(n);
    let (ge, rest) = rest.split_at_mut(n);
    let (big_fe, big_ge) = rest.split_at_mut(n);
    lifted_eval(f, fe);
    lifted_eval(g, ge);
    lifted_eval(big_f, big_fe);
    let mut bad = 0u32;
    let mut prefix = 1u32;
    let mut i = 0;
    while i < n {
        let a = fe[i] % Q;
        let zero = u32::from(a == 0);
        bad |= zero;
        big_ge[i] = prefix;
        prefix = q_product(prefix, a + zero);
        i += 1;
    }
    let mut inv = inverse_q(prefix);
    i = n;
    while i > 0 {
        i -= 1;
        let a = fe[i] % Q;
        let unit = a + u32::from(a == 0);
        let h = q_product(ge[i] % Q, q_product(inv, big_ge[i]));
        inv = q_product(inv, unit);
        public[i] = h as u16;
        big_ge[i] = q_product(big_fe[i] % Q, h);
    }
    inverse(big_ge);
    i = 0;
    while i < n {
        let v = centered::<Q>(big_ge[i]);
        bad |= u32::from(v < -127) | u32::from(v > 127);
        let low = v as u32 & 255;
        big_ge[i] = Q_SQUARED + low - 2 * (low & 128);
        i += 1;
    }
    lifted_forward(big_ge);
    i = 0;
    while i < n {
        let determinant = u64::from(fe[i]) * u64::from(big_ge[i])
            + u64::from(Q_SQUARED) * u64::from(Q_SQUARED) - u64::from(Q)
            - u64::from(ge[i]) * u64::from(big_fe[i]);
        bad |= u32::from(determinant % u64::from(Q_SQUARED) != 0);
        i += 1;
    }
    bad
}

/// Coefficients 0 to n/2-1 of the Gram polynomial f adj(f) + g adj(g) from
/// the transforms of f and g left by `bind_lifted`, as the C
/// `gram_coefficients`: slots i and n-1-i both receive f_i f_j + g_i g_j
/// modulo q² (j = n-1-i), then the inverse transform. `scratch` holds n
/// words; `work` is not modified.
pub(super) fn gram_coefficients(work: &[u32], scratch: &mut [u32], gram: &mut [i32]) {
    let n = scratch.len();
    let (fe, rest) = work.split_at(n);
    let ge = &rest[..n];
    let mut i = 0;
    while i < n / 2 {
        let j = n - 1 - i;
        let v = dot::<Q_SQUARED>(fe[i], fe[j], ge[i], ge[j]);
        scratch[i] = v;
        scratch[j] = v;
        i += 1;
    }
    let mut m = n / 2;
    while m != 0 {
        transform_stage::<Q_SQUARED, true>(scratch, &LIFTED_INV, m);
        m /= 2;
    }
    let scale = LIFTED_SCALE[usize::from(n == 1024)];
    i = 0;
    while i < n / 2 {
        gram[i] = centered::<Q_SQUARED>(reduce(product::<Q_SQUARED>(scratch[i], scale), Q_SQUARED));
        i += 1;
    }
}

/// The integer cross polynomial from the four transforms left by
/// `bind_lifted`, as the C `cross_coefficients`: the products F adj(f) +
/// G adj(g) modulo q², two slots per step, then the inverse transform.
pub(super) fn cross_coefficients(work: &mut [u32], cross: &mut [i32]) {
    let n = cross.len();
    let (fe, rest) = work.split_at_mut(n);
    let (ge, rest) = rest.split_at_mut(n);
    let (big_fe, big_ge) = rest.split_at_mut(n);
    let mut i = 0;
    while i < n / 2 {
        let j = n - 1 - i;
        let (ci, cj) = (big_fe[i], big_fe[j]);
        big_fe[i] = dot::<Q_SQUARED>(ci, fe[j], big_ge[i], ge[j]);
        big_fe[j] = dot::<Q_SQUARED>(cj, fe[i], big_ge[j], ge[i]);
        i += 1;
    }
    let mut m = n / 2;
    while m != 0 {
        transform_stage::<Q_SQUARED, true>(big_fe, &LIFTED_INV, m);
        m /= 2;
    }
    let scale = LIFTED_SCALE[usize::from(n == 1024)];
    i = 0;
    while i < n {
        cross[i] = centered::<Q_SQUARED>(reduce(product::<Q_SQUARED>(big_fe[i], scale), Q_SQUARED));
        i += 1;
    }
}
