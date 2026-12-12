//! Signed Q32.64 words of the sampling tree, with the rounding of the C
//! signer at each operation: products round to nearest with ties up and
//! halving rounds down.
pub(super) fn word(a: i128) -> i128 {
    (a << 32) >> 32
}

pub(super) fn le96(a: &[u8]) -> i128 {
    let mut bytes = [0; 16];
    bytes[..12].copy_from_slice(&a[..12]);
    word(i128::from_le_bytes(bytes))
}

/// Product of two words (sign-extended from 96 bits), rounded to nearest
/// with ties up, computed as the C `rx_mul` of c-fn-dsa: the unsigned low
/// halves (x, y) and the signed high words (hi, hj) give
/// word(((hi*hj) << 64) + hi*y + hj*x + round(x*y / 2^64)).
#[inline]
pub(super) fn mul(a: i128, b: i128) -> i128 {
    let (al, bl) = (a as u64, b as u64);
    let (ah, bh) = ((a >> 64) as i32, (b >> 64) as i32);
    let t0 = (u128::from(al) * u128::from(bl) + (1u128 << 63)) >> 64;
    let t1 = (i128::from(al) * i128::from(bh)) as u128;
    let t2 = (i128::from(ah) * i128::from(bl)) as u128;
    let z = t0.wrapping_add(t1).wrapping_add(t2);
    let top = ((z >> 64) as u32).wrapping_add((ah as u32).wrapping_mul(bh as u32)) as i32;
    (i128::from(top) << 64) | i128::from(z as u64)
}

// The tree stores signed Q32.64 words. Only arithmetic temporaries need i128.
// Access fields by value so a packed word never yields an unaligned reference.
#[derive(Clone, Copy, Default)]
#[repr(C, packed(4))]
pub(super) struct TreeWord {
    frac: u64,
    int: i32,
}

/// The word with fraction `frac` and integer part `int`.
#[inline]
pub(super) fn from_parts(frac: u64, int: i32) -> TreeWord {
    TreeWord { frac, int }
}

/// The fraction and the integer part (rx_ufrac and rx_floor) of a word.
#[inline]
pub(super) fn parts(w: TreeWord) -> (u64, i32) {
    (w.frac, w.int)
}

#[inline]
pub(super) fn pack(x: i128) -> TreeWord {
    TreeWord { frac: x as u64, int: (x >> 64) as i32 }
}

#[inline]
pub(super) fn unpack(w: TreeWord) -> i128 {
    ((w.int as i128) << 64) | (w.frac as i128)
}

const SIN: &[u8; 4096] = include_bytes!("sin.bin");
const SLOPE: &[u8; 6144] = include_bytes!("slopes.bin");

#[inline]
fn slope_word(j: usize) -> i128 {
    le96(&SLOPE[12 * j..])
}

/// Node multiplier `i`: 63 fractional bits in a signed 64-bit word.
#[inline]
fn gamma_word(gamma: &[u8], i: usize) -> i128 {
    let b = &gamma[crate::WORD_BYTES * i..crate::WORD_BYTES * (i + 1)];
    i128::from(i64::from_le_bytes(b.try_into().unwrap())) << 1
}

/// Test-only: the 512 rotation words and the 512 slope words.
#[cfg(test)]
pub(super) fn table_words() -> alloc::vec::Vec<(alloc::string::String, alloc::vec::Vec<i128>)> {
    use alloc::string::ToString;
    alloc::vec![
        ("signing.x_SIN".to_string(), (0..512).map(|i| i128::from(sine(i))).collect()),
        ("signing.slopes".to_string(), (0..512).map(slope_word).collect()),
    ]
}

fn sine(i: usize) -> u64 {
    let bytes = SIN[8 * i..8 * i + 8].try_into().unwrap();
    u64::from_le_bytes(bytes)
}

// Split and merge follow the scalar `xpoly_split_fft` and `xpoly_merge_fft`
// of the reference C code operation by operation. A rotation word is an
// unsigned fraction. A sign is applied to a rounded product afterwards,
// because moving it inside the product changes ties.
//
// As the C `rx` operations, these work on the two parts of a stored word:
// a carry joins the 64-bit fractions and the 32-bit integer parts wrap.
// Each result is pack(op(unpack(a), unpack(b))) for the i128 operation
// noted on it.

/// pack(word(unpack(a) + unpack(b)))
#[inline(always)]
pub(super) fn add(a: TreeWord, b: TreeWord) -> TreeWord {
    let (frac, carry) = a.frac.overflowing_add(b.frac);
    TreeWord { frac, int: a.int.wrapping_add(b.int).wrapping_add(i32::from(carry)) }
}

/// pack(word(unpack(a) - unpack(b)))
#[inline(always)]
pub(super) fn sub(a: TreeWord, b: TreeWord) -> TreeWord {
    let (frac, borrow) = a.frac.overflowing_sub(b.frac);
    TreeWord { frac, int: a.int.wrapping_sub(b.int).wrapping_sub(i32::from(borrow)) }
}

/// pack(word(-unpack(a)))
#[inline(always)]
fn neg(a: TreeWord) -> TreeWord {
    sub(TreeWord::default(), a)
}

/// pack(unpack(a) >> 1): halving rounds down.
#[inline(always)]
fn half(a: TreeWord) -> TreeWord {
    TreeWord { frac: (a.frac >> 1) | (u64::from(a.int as u32) << 63), int: a.int >> 1 }
}

/// Product with an unsigned 64-bit fraction, rounded to nearest:
/// pack(word(round(unpack(a) * b / 2^64))).
#[inline(always)]
fn mul_ufrac(a: TreeWord, b: u64) -> TreeWord {
    let low = (u128::from(a.frac) * u128::from(b) + (1u128 << 63)) >> 64;
    let z = (i128::from(a.int) * i128::from(b)).wrapping_add(low as i128);
    TreeWord { frac: z as u64, int: (z >> 64) as i32 }
}

/// Split f = f0(x^2) + x*f1(x^2) into two disjoint destinations. `f` is
/// left unchanged.
#[inline(never)]
pub(super) fn split_into(f: &[TreeWord], f0: &mut [TreeWord], f1: &mut [TreeWord]) {
    split_body(f, f0, f1);
}

/// Body of `split_into`, inlined with a constant size by the bottom level
/// of the traversal.
#[inline(always)]
pub(super) fn split_body(f: &[TreeWord], f0: &mut [TreeWord], f1: &mut [TreeWord]) {
    let hn = f0.len();
    let qn = hn >> 1;
    assert!(f.len() == 2 * hn && f1.len() == hn);
    if hn == 2 {
        let (f_0, f_1, f_2, f_3) = (f[0], f[1], f[2], f[3]);
        let t_re = add(f_0, f_1);
        let u_re = sub(f_0, f_1);
        let t_im = add(f_2, f_3);
        let u_im = sub(f_2, f_3);
        f0[0] = half(t_re);
        f0[1] = half(t_im);
        let s = sine(1);
        let t0 = mul_ufrac(u_re, s);
        let t1 = mul_ufrac(u_im, s);
        f1[0] = half(add(t0, t1));
        f1[1] = half(sub(t1, t0));
        return;
    }

    // Each step takes four inputs from either half of f and writes two
    // outputs to either half of f0 and of f1.
    let (f_re, f_im) = f.split_at(hn);
    let (a_re, a_im) = f0.split_at_mut(qn);
    let (g_re, g_im) = f1.split_at_mut(qn);
    let mut i = 0;
    while i + 1 < qn {
        let j = i << 1;
        let s_re = sine(hn - 1 - (i >> 1));
        let s_im = sine(qn + (i >> 1));
        let x = &f_re[j..j + 4];
        let y = &f_im[j..j + 4];
        let p = &mut a_re[i..i + 2];
        let q = &mut a_im[i..i + 2];
        let u = &mut g_re[i..i + 2];
        let v = &mut g_im[i..i + 2];

        let (a, b) = (x[0], x[1]);
        let (c, d) = (y[0], y[1]);
        let t_re = add(a, b);
        let u_re = sub(a, b);
        let t_im = add(c, d);
        let u_im = sub(c, d);
        p[0] = half(t_re);
        q[0] = half(t_im);
        let t0 = mul_ufrac(u_re, s_re);
        let t1 = mul_ufrac(u_im, s_im);
        let t2 = mul_ufrac(u_re, s_im);
        let t3 = mul_ufrac(u_im, s_re);
        u[0] = half(add(t0, t1));
        v[0] = half(sub(t3, t2));

        let (a, b) = (x[2], x[3]);
        let (c, d) = (y[2], y[3]);
        let t_re = add(a, b);
        let u_re = sub(a, b);
        let t_im = add(c, d);
        let u_im = sub(c, d);
        p[1] = half(t_re);
        q[1] = half(t_im);
        let t0 = mul_ufrac(u_re, s_im);
        let t1 = mul_ufrac(u_im, s_re);
        let t2 = mul_ufrac(u_re, s_re);
        let t3 = mul_ufrac(u_im, s_im);
        u[1] = half(sub(t1, t0));
        v[1] = half(neg(add(t2, t3)));
        i += 2;
    }
}

/// Undo the branch correction on a word of the left child, as
/// `adjust_branch` (the packed sum keeps the low 96 bits).
#[inline(always)]
fn restore(left: TreeWord, correction: TreeWord, add_back: bool) -> TreeWord {
    if add_back {
        add(left, correction)
    } else {
        sub(left, correction)
    }
}

/// Restore the left child f0 with the correction held in the first half of
/// `f`, then merge f = f0(x^2) + x*f1(x^2) into `f`. The words and roundings
/// are those of restoring f0 in place and then merging. The upper half of `f`
/// is written first. The lower half is written in descending order, so each
/// correction word is read before it is overwritten. A copy for each public
/// direction.
pub(super) fn merge_corrected(f: &mut [TreeWord], f0: &[TreeWord], f1: &[TreeWord], add_back: bool) {
    if add_back {
        merge_add(f, f0, f1);
    } else {
        merge_sub(f, f0, f1);
    }
}

#[inline(never)]
fn merge_add(f: &mut [TreeWord], f0: &[TreeWord], f1: &[TreeWord]) {
    merge_body(f, f0, f1, true);
}

#[inline(never)]
fn merge_sub(f: &mut [TreeWord], f0: &[TreeWord], f1: &[TreeWord]) {
    merge_body(f, f0, f1, false);
}

/// Body of `merge_corrected`, inlined with a constant size and direction by
/// the bottom level of the traversal.
#[inline(always)]
pub(super) fn merge_body(f: &mut [TreeWord], f0: &[TreeWord], f1: &[TreeWord], add_back: bool) {
    let hn = f0.len();
    let qn = hn >> 1;
    assert!(f.len() == 2 * hn && f1.len() == hn);
    if hn == 2 {
        let s = sine(1);
        let a_re = restore(f0[0], f[0], add_back);
        let a_im = restore(f0[1], f[1], add_back);
        let (x, y) = (f1[0], f1[1]);
        let b_re = mul_ufrac(sub(x, y), s);
        let b_im = mul_ufrac(add(x, y), s);
        f[0] = add(a_re, b_re);
        f[1] = sub(a_re, b_re);
        f[2] = add(a_im, b_im);
        f[3] = sub(a_im, b_im);
        return;
    }
    let (lower, upper) = f.split_at_mut(hn);
    let (a0, a1) = f0.split_at(qn);
    let (g_re, g_im) = f1.split_at(qn);
    assert!(hn == 2 * qn && upper.len() == hn && a1.len() == qn && g_im.len() == qn);
    let mut i = 0;
    while i + 1 < qn {
        let s_re = sine(hn - 1 - (i >> 1));
        let s_im = sine(qn + (i >> 1));
        let o_im = &mut upper[i << 1..(i << 1) + 4];
        let c = &lower[qn + i..qn + i + 2];
        let (u, v) = (&g_re[i..i + 2], &g_im[i..i + 2]);
        let q = &a1[i..i + 2];

        let (x, y) = (u[0], v[0]);
        let t2 = mul_ufrac(x, s_im);
        let t3 = mul_ufrac(y, s_re);
        let b_im = add(t2, t3);
        let a_im = restore(q[0], c[0], add_back);
        o_im[0] = add(a_im, b_im);
        o_im[1] = sub(a_im, b_im);

        let (x, y) = (u[1], v[1]);
        let t0 = mul_ufrac(x, s_re);
        let t1 = mul_ufrac(y, s_im);
        let b_im = sub(t0, t1);
        let a_im = restore(q[1], c[1], add_back);
        o_im[2] = add(a_im, b_im);
        o_im[3] = sub(a_im, b_im);
        i += 2;
    }
    let mut k = qn;
    while k > 1 {
        let i = k - 2;
        let s_re = sine(hn - 1 - (i >> 1));
        let s_im = sine(qn + (i >> 1));
        let (u, v) = (&g_re[i..i + 2], &g_im[i..i + 2]);
        let p = &a0[i..i + 2];
        let a_re0 = restore(p[0], lower[i], add_back);
        let a_re1 = restore(p[1], lower[i + 1], add_back);
        let o_re = &mut lower[i << 1..(i << 1) + 4];

        let (x, y) = (u[0], v[0]);
        let t0 = mul_ufrac(x, s_re);
        let t1 = mul_ufrac(y, s_im);
        let b_re = sub(t0, t1);
        o_re[0] = add(a_re0, b_re);
        o_re[1] = sub(a_re0, b_re);

        let (x, y) = (u[1], v[1]);
        let t2 = mul_ufrac(x, s_im);
        let t3 = mul_ufrac(y, s_re);
        let b_re = add(t2, t3);
        o_re[2] = sub(a_re1, b_re);
        o_re[3] = add(a_re1, b_re);
        k -= 2;
    }
}

#[inline(never)]
pub(super) fn correct(dst: &mut [TreeWord], a: &[TreeWord], gamma: &[u8]) {
    correct_body(dst, a, gamma);
}

/// Body of `correct`, inlined with a constant size by the bottom level of
/// the traversal.
#[inline(always)]
pub(super) fn correct_body(dst: &mut [TreeWord], a: &[TreeWord], gamma: &[u8]) {
    let h = a.len() / 2;
    let (a_re, a_im) = a.split_at(h);
    let (d_re, d_im) = dst.split_at_mut(h);
    assert!(a_im.len() == h && d_re.len() == h && d_im.len() == h);
    // The C `correct_body`: each product by rx_mul, each sum by rx_add or rx_sub.
    for i in 0..h {
        let j = h + i;
        let slope = slope_word(j);
        let (re, im) = (unpack(a_re[i]), unpack(a_im[i]));
        // This choice indexes public constants only.
        let (x, y) = if slope < -(1i128 << 64) || slope > 1i128 << 64 {
            let alt = slope_word(h + (i ^ 1));
            (sub(pack(mul(re, alt)), a_im[i]), add(pack(mul(im, alt)), a_re[i]))
        } else {
            (add(pack(mul(im, slope)), a_re[i]), sub(a_im[i], pack(mul(re, slope))))
        };
        let v = gamma_word(gamma, i);
        d_re[i] = pack(mul(unpack(x), v));
        d_im[i] = pack(mul(unpack(y), v));
    }
}

#[cfg(test)]
mod tests {
    use super::{mul, word};

    /// Reference form of the product: exact in i128, then truncated.
    fn reference(a: i128, b: i128) -> i128 {
        let (x, y) = (a as u64, b as u64);
        let rounded = ((u128::from(x) * u128::from(y) + (1u128 << 63)) >> 64) as i128;
        let (hi, hj) = (a >> 64, b >> 64);
        word(((hi * hj) << 64) + hi * (y as i128) + hj * (x as i128) + rounded)
    }

    #[test]
    fn product_matches_the_exact_form_on_96_bit_words() {
        let edges: [i128; 10] = [
            0, 1, -1, 1 << 63, (1 << 64) - 1, 1 << 64, -(1 << 64),
            (1 << 95) - 1, -(1 << 95), -(1 << 63),
        ];
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut words: alloc::vec::Vec<i128> = edges.to_vec();
        for _ in 0..2000 {
            let (lo, hi) = (next(), next());
            words.push(word((i128::from(hi as i32) << 64) | i128::from(lo)));
        }
        for &a in &words {
            for &b in &words[..64] {
                assert_eq!(mul(a, b), reference(a, b));
                assert_eq!(mul(b, a), reference(b, a));
            }
        }
    }
}

/// Multiply the tree words by the root components as the C `RXC_MUL`
/// (sign_inner.h), operation by operation: m0 = a + b, m1 = c + d,
/// m0 = m0 m1, m2 = a c, m3 = b d, m0 = m0 - m2, then a c - b d and
/// m0 - m3.
pub(super) fn mul_root(t: &mut [TreeWord], root: &[u8]) {
    let h = t.len() / 2;
    for i in 0..h {
        let (a, b) = (t[i], t[h + i]);
        let c = pack(crate::read_root(&root[crate::ROOT_CELL_BYTES * i..]));
        let d = pack(crate::read_root(&root[crate::ROOT_CELL_BYTES * (h + i)..]));
        let m0 = add(a, b);
        let m1 = add(c, d);
        let m0 = pack(mul(unpack(m0), unpack(m1)));
        let m2 = pack(mul(unpack(a), unpack(c)));
        let m3 = pack(mul(unpack(b), unpack(d)));
        let m0 = sub(m0, m2);
        t[i] = sub(m2, m3);
        t[h + i] = sub(m0, m3);
    }
}
