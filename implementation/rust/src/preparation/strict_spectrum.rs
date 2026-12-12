//! The spectrum of the key expansion: Pornin's real self-adjoint FFT of the
//! Gram polynomial on Q32.64 words with corrected constant products, the
//! complex Q64 FFT of the cross polynomial, and the root quotient with
//! Pornin's normalized Newton reciprocal.

use super::arith::round_up;
use super::SAFE_DIAGONAL;

include!("twiddle126.rs");
include!("selfadj_tables.rs");

use crate::ROOT_LIMIT;

const fn q64_twiddles() -> [[i128; 2]; 512] {
    // The Q126 floors enclose each public rotation within one Q126 unit.
    // No enclosure contains a Q64 midpoint, so rounding the floor to nearest
    // (ties up) gives the certified Q64 table.
    let mut table = [[0; 2]; 512];
    let mut i = 0;
    while i < table.len() {
        table[i][0] = (TWIDDLE126[i][0] + (1i128 << 61)) >> 62;
        table[i][1] = (TWIDDLE126[i][1] + (1i128 << 61)) >> 62;
        i += 1;
    }
    table
}

const TWIDDLE64: [[i128; 2]; 512] = q64_twiddles();

/// Test-only: the Q64 rotation words.
#[cfg(test)]
pub(super) fn table_words() -> alloc::vec::Vec<(alloc::string::String, alloc::vec::Vec<i128>)> {
    use alloc::string::ToString;
    alloc::vec![
        ("expansion.q64_wr".to_string(), TWIDDLE64.iter().map(|w| w[0]).collect()),
        ("expansion.q64_wi".to_string(), TWIDDLE64.iter().map(|w| w[1]).collect()),
    ]
}

/// A Q32.64 word of Pornin's `rx` type: the limbs low, middle and top, the
/// top limb read as signed. Addition, subtraction and products are taken
/// modulo 2^96, as in the C code. The three operations follow the branches
/// of sign_inner.h that the C library compiles on x86-64.
pub(super) type Rx = [u32; 3];

/// Pornin's `rx_add`, x86-64 branch: a 64-bit addition of the two low limbs
/// whose carry goes into the 32-bit addition of the top limbs
/// (`_addcarry_u64`, `_addcarry_u32`).
#[inline(always)]
fn rx_add(a: Rx, b: Rx) -> Rx {
    let a0 = u64::from(a[0]) | (u64::from(a[1]) << 32);
    let b0 = u64::from(b[0]) | (u64::from(b[1]) << 32);
    let (z0, carry) = a0.overflowing_add(b0);
    let z1 = a[2].wrapping_add(b[2]).wrapping_add(u32::from(carry));
    [z0 as u32, (z0 >> 32) as u32, z1]
}

/// Pornin's `rx_sub`, x86-64 branch (`_subborrow_u64`, `_subborrow_u32`).
#[inline(always)]
fn rx_sub(a: Rx, b: Rx) -> Rx {
    let a0 = u64::from(a[0]) | (u64::from(a[1]) << 32);
    let b0 = u64::from(b[0]) | (u64::from(b[1]) << 32);
    let (z0, borrow) = a0.overflowing_sub(b0);
    let z1 = a[2].wrapping_sub(b[2]).wrapping_sub(u32::from(borrow));
    [z0 as u32, (z0 >> 32) as u32, z1]
}

/// Pornin's `rx_mul`, `__int128` branch: floor((a*b + 2^63) / 2^64) modulo
/// 2^96 for the signed words a and b, from the 64x64 products of the low
/// halves and of each low half with the other signed top limb; the product
/// of the top limbs only enters the top limb.
#[inline(always)]
fn rx_mul(a: Rx, b: Rx) -> Rx {
    let al = u64::from(a[0]) | (u64::from(a[1]) << 32);
    let bl = u64::from(b[0]) | (u64::from(b[1]) << 32);
    let ah = a[2] as i32;
    let bh = b[2] as i32;
    let t0 = (u128::from(al) * u128::from(bl) + (1u128 << 63)) >> 64;
    let t1 = (i128::from(al) * i128::from(bh)) as u128;
    let t2 = (i128::from(ah) * i128::from(bl)) as u128;
    let z = t0.wrapping_add(t1).wrapping_add(t2);
    [z as u32, ((z as u64) >> 32) as u32, ((z >> 64) as u32).wrapping_add(a[2].wrapping_mul(b[2]))]
}

/// `rx_mul(x, r)` for a public constant r, plus the correction
/// t = floor((k*b + 2^31) / 2^32) in the least significant Q64 unit, with k
/// the signed top limb of x and b = RN((s - r) * 2^96) the tail of the exact
/// constant s, as the C `mul_public`. |k*b| < 2^62, so the shifted operand
/// is nonnegative and below 2^64; |t| <= 2^30.
#[inline(always)]
fn mul_public(x: Rx, r: Rx, tail: i32) -> Rx {
    let k = i64::from(x[2] as i32);
    let z = ((k * i64::from(tail)) as u64).wrapping_add(1 << 31).wrapping_add(1 << 62);
    let t = (z >> 32).wrapping_sub(1 << 30);
    rx_add(rx_mul(x, r), [t as u32, (t >> 32) as u32, (t >> 32) as u32])
}

/// Entry i of Pornin's RNJ table as a Q32.64 word (the table is stored as
/// three flat limb arrays, see selfadj_tables.rs).
#[inline(always)]
fn rnj(i: usize) -> Rx {
    [RNJ_LO[i], RNJ_MID[i], RNJ_HI[i]]
}

/// A Q32.64 word as a Q64 word (sign extension, exact).
#[inline(always)]
fn rx_word(x: Rx) -> i128 {
    (i128::from(x[2] as i32) << 64) | i128::from((u64::from(x[1]) << 32) | u64::from(x[0]))
}

/// Pornin's `xpoly_FFT_int32_selfadj` (sign_xpoly.c of c-fn-dsa 10e9c031)
/// with the corrected constant products, as the C `selfadj_fft`. `a` holds
/// the first n/2 coefficients of the self-adjoint polynomial and is
/// overwritten; `d` receives the n/2 real values. Every intermediate value
/// is below 2^30 in magnitude for |a_i| <= 16822.
fn selfadj_fft(d: &mut [Rx], a: &mut [i32]) {
    let hn = a.len();
    let qn = hn / 2;
    // Even/odd splits, multiplying the odd half by X + 1.
    let mut k = 1;
    while k < qn {
        let dk = 2 * k;
        let mut i = hn - dk;
        while i > 0 {
            let mut j = 0;
            while j < k {
                let v = a[i + j - k];
                a[i + j + k] += v;
                j += 1;
            }
            i -= dk;
        }
        let mut j = 0;
        while j < k {
            let v = a[j + k];
            a[j + k] = v + v;
            j += 1;
        }
        k *= 2;
    }
    let mut j = 0;
    while j < hn {
        d[j] = [0, 0, a[j] as u32];
        j += 1;
    }
    // The final split and the first merge as one product by sqrt(2).
    j = 0;
    while j < qn {
        let xz = mul_public(d[j + qn], SQRT2, SQRT2_TAIL);
        d[j + qn] = rx_sub(d[j], xz);
        d[j] = rx_add(d[j], xz);
        j += 1;
    }
    // The remaining merges: m blocks of 2k values.
    let mut m = 2;
    let mut k = qn / 2;
    while k > 0 {
        let mut j = 0;
        while j < m {
            let mj = 2 * k * j;
            let r = rnj(j + m);
            let tail = RNJ_TAIL[j + m];
            let mut i = 0;
            while i < k {
                let xz = mul_public(d[mj + i + k], r, tail);
                d[mj + i + k] = rx_sub(d[mj + i], xz);
                d[mj + i] = rx_add(d[mj + i], xz);
                i += 1;
            }
            j += 1;
        }
        m *= 2;
        k /= 2;
    }
}

// An FFT slot holds the real and imaginary parts of the cross polynomial.
pub(super) type Slot = [i128; 2];

#[inline(always)]
fn limb_product(a: u64, b: u64) -> u128 {
    u128::from(a) * u128::from(b)
}

/// R(value * twiddle) on the Q64 grid.
#[inline(always)]
fn mul_twiddle(value: i128, twiddle: i128) -> i128 {
    // The magnitude of each twiddle is below one. The signed high limb
    // of the twiddle is either zero or -1, and the low product gives the
    // complete rounding remainder of the floor.
    let low = twiddle as u64;
    let product = limb_product(value as u64, low);
    let floor = (value >> 64) * i128::from(low) + (product >> 64) as i128
        - (value & (twiddle >> 127));
    let rem = product as u64;
    let half = 1u64 << 63;
    floor + i128::from(round_up(rem > half, rem == half, false))
}

#[inline(always)]
fn first_rotation(a: i128, x: i128, b: i128, y: i128) -> [i128; 4] {
    // These inputs are integers and the first twiddle has equal components.
    // Each of its four scalar products is already exact on the Q64 grid.
    let t = TWIDDLE64[1][0];
    let a = a << 64;
    let b = b << 64;
    let re = t * (x - y);
    let im = t * (x + y);
    [a + re, b + im, a - re, b - im]
}

#[inline(always)]
fn four_coefficients(output: &mut [Slot], cross: &[i32], start: usize, stride: usize) {
    let [c0, c1, c2, c3] = first_rotation(
        cross[start] as i128,
        cross[start + stride] as i128,
        cross[start + 2 * stride] as i128,
        cross[start + 3 * stride] as i128,
    );
    output[0] = [c0, c1];
    output[1] = [c2, c3];
}

#[inline(always)]
fn join_layer(output: &mut [Slot], scratch: &[Slot]) {
    let half = scratch.len() / 2;
    let mut j = 0;
    while j < half {
        let [c, s] = TWIDDLE64[half + j];
        let [a0, a1] = scratch[j];
        let [b0, b1] = scratch[half + j];
        let re = mul_twiddle(b0, c) - mul_twiddle(b1, s);
        let im = mul_twiddle(b0, s) + mul_twiddle(b1, c);
        output[2 * j] = [a0 + re, a1 + im];
        output[2 * j + 1] = [a0 - re, a1 - im];
        j += 1;
    }
}

#[inline(always)]
fn eight_coefficients(output: &mut [Slot], cross: &[i32], start: usize, stride: usize) {
    let mut frame = [[0; 2]; 4];
    let (even, odd) = frame.split_at_mut(2);
    four_coefficients(even, cross, start, 2 * stride);
    four_coefficients(odd, cross, start + stride, 2 * stride);
    join_layer(output, &frame);
}

fn fft_to(
    output: &mut [Slot],
    scratch: &mut [Slot],
    cross: &[i32],
    start: usize,
    stride: usize,
) {
    let half = output.len() / 2;
    let (even, odd) = scratch.split_at_mut(half);
    if half == 4 {
        eight_coefficients(even, cross, start, 2 * stride);
        eight_coefficients(odd, cross, start + stride, 2 * stride);
    } else {
        let (first, second) = output.split_at_mut(half);
        fft_to(even, first, cross, start, 2 * stride);
        fft_to(odd, second, cross, start + stride, 2 * stride);
    }
    join_layer(output, scratch);
}

/// 1 if a Q64 Gram word lies outside the open admission interval
/// (16, 2^24), as the C `hybrid_bad_gram`.
#[inline(always)]
fn bad_gram(gram: i128) -> u64 {
    let w = gram as u128;
    let offset = ((w >> 64) as u64).wrapping_sub(16);
    let nonzero_word = offset | w as u64;
    let nonzero = (nonzero_word | nonzero_word.wrapping_neg()) >> 63;
    let upper = u128::from(offset).wrapping_sub((1u128 << 24) - 16);
    let below_upper = (upper >> 64) as u64 & 1;
    1 ^ (nonzero & below_upper)
}

/// Pornin's Newton seed constants (`RX_32_17`, `RX_48_17` of `rx_div_spec`,
/// sign_rx.c of c-fn-dsa 10e9c031) as Q64 words: the fraction of 32/17 and
/// 48/17.
const SEED_32_17_FRACTION: u64 = 0xE1E1_E1E1_E1E1_E1E2;
const SEED_48_17: u128 = 0x2_D2D2_D2D2_D2D2_D2D3;

/// The reciprocal x = low + 2^64 high (about 1/t, in [1, 2 + 2^-60]) and the
/// shift e of an admitted Gram word, as the C `q64_newton_root`.
struct RootReciprocal {
    low: u64,
    high: u64,
    shift: u32,
}

/// Pornin's normalized Newton reciprocal, as the C `newton_root_prepare`:
/// e = bit_length(floor(a')) in [5, 24] for an admitted a' in (16, 2^24),
/// t = floor_u(a' / 2^e) in [1/2, 1), x = 48/17 - R(32/17 t), then five
/// times x <- x + R((1 - R(x t)) x). No branch depends on a'; e is a count
/// of leading zeros, used only as a shift amount.
#[inline]
fn root_reciprocal(denominator: u128) -> RootReciprocal {
    let half = 1u128 << 63;
    let shift = 64 - ((denominator >> 64) as u64).leading_zeros();
    let t = u128::from((denominator >> shift) as u64);
    // R(32/17 t) = t + R((32/17 - 1) t): t 2^64 is on the grid.
    let mut x = SEED_48_17 - (t + ((t * u128::from(SEED_32_17_FRACTION) + half) >> 64));
    let mut i = 0;
    while i < 5 {
        let low = u128::from(x as u64);
        let high = u128::from((x >> 64) as u64);
        // R(x t): high t 2^64 is on the grid.
        let product = high * t + ((low * t + half) >> 64);
        // 1 - R(x t), below 2^-4 in magnitude, as a signed Q64 word.
        let d = 0u64.wrapping_sub(product as u64);
        // R(d x) = floor((d low + 2^63) / 2^64) + d high, with d low formed
        // as the unsigned product minus low 2^64 for a negative d.
        let negative = 0u64.wrapping_sub(d >> 63);
        let p = (u128::from(d) * low).wrapping_sub(u128::from(low as u64 & negative) << 64) as i128;
        let step = ((p + (1i128 << 63)) >> 64) + i128::from(d as i64) * high as i128;
        x = x.wrapping_add(step as u128);
        i += 1;
    }
    RootReciprocal {
        low: x as u64,
        high: (x >> 64) as u64,
        shift,
    }
}

/// R(x floor_u(B'_c / 2^e)), as the C `newton_round_root`. With
/// w = 2^64 wh + wl (wh signed), w x.low = wh x.low 2^64 + wl x.low and only
/// wl x.low has rounding bits.
#[inline]
fn round_root(cross: i128, r: &RootReciprocal) -> i128 {
    let w = cross >> r.shift;
    let wl = w as u64;
    let wh = (w >> 64) as u64;
    let negative = (w >> 127) as u64;
    let middle = (u128::from(wh) * u128::from(r.low))
        .wrapping_sub(u128::from(r.low & negative) << 64) as i128;
    let bottom = (u128::from(wl) * u128::from(r.low) + (1u128 << 63)) >> 64;
    middle + bottom as i128 + w * i128::from(r.high)
}

/// Evaluate the integer Gram polynomial (its first n/2 coefficients in
/// `gram`, which is overwritten) and the integer cross polynomial for a
/// checked degree of 512 or 1024. The diagonal holds n/2 Gram words. The n
/// root words are stored real parts first, followed by imaginary parts. The
/// returned bit records range failures. `real` (n/2 words) and `workspace`
/// (n slots) are scratch from the caller; their contents are not read.
pub(super) fn evaluate(
    gram: &mut [i32],
    cross: &[i32],
    diagonal: &mut [i128],
    roots: &mut [i128],
    real: &mut [Rx],
    workspace: &mut [Slot],
) -> u32 {
    let slots = gram.len();
    selfadj_fft(real, gram);
    let (spectrum, scratch) = workspace.split_at_mut(slots);
    fft_to(spectrum, scratch, cross, 0, 1);
    let mut bad = 0;
    let mut j = 0;
    while j < slots {
        let [cr, ci] = spectrum[j];
        let gram = rx_word(real[j]);
        let invalid = bad_gram(gram) != 0;
        let word = crate::select_mask(invalid);
        let mask = (u128::from(word) << 64) | u128::from(word);
        let admitted = ((gram as u128) & !mask) | (SAFE_DIAGONAL & mask);
        diagonal[j] = gram;
        let reciprocal = root_reciprocal(admitted);
        let re = round_root(cr, &reciprocal);
        let im = round_root(ci, &reciprocal);
        roots[j] = re;
        roots[slots + j] = im;
        bad |= u32::from(
            invalid
                | (re < -ROOT_LIMIT)
                | (re >= ROOT_LIMIT)
                | (im < -ROOT_LIMIT)
                | (im >= ROOT_LIMIT),
        );
        j += 1;
    }
    bad
}

#[cfg(test)]
mod rx_forms {
    use super::{rx_add, rx_mul, rx_sub, Rx};

    /// Pornin's portable `rx_mul` (sign_inner.h, the branch without
    /// `__int128`), the reference for the x86-64 form.
    fn portable_mul(a: Rx, b: Rx) -> Rx {
        let mut w = u64::from(a[0]) * u64::from(b[0]);
        w = u64::from(a[0]) * u64::from(b[1]) + (w >> 32);
        let mut u1 = w as u32;
        w = u64::from(a[0]) * u64::from(b[2]) + (w >> 32);
        let mut u2 = w as u32;
        let mut u3 = (w >> 32) as u32;
        w = u64::from(a[1]) * u64::from(b[0]) + u64::from(u1);
        u1 = w as u32;
        w = u64::from(a[1]) * u64::from(b[1]) + (w >> 32) + u64::from(u2);
        u2 = w as u32;
        w = u64::from(a[1]) * u64::from(b[2]) + (w >> 32) + u64::from(u3);
        u3 = w as u32;
        let mut u4 = (w >> 32) as u32;
        w = u64::from(a[2]) * u64::from(b[0]) + u64::from(u2);
        u2 = w as u32;
        w = u64::from(a[2]) * u64::from(b[1]) + (w >> 32) + u64::from(u3);
        u3 = w as u32;
        u4 = a[2].wrapping_mul(b[2]).wrapping_add((w >> 32) as u32).wrapping_add(u4);
        let ma = ((a[2] as i32) >> 31) as u32;
        let mb = ((b[2] as i32) >> 31) as u32;
        w = u64::from(u3).wrapping_sub(u64::from(ma & b[0]));
        u3 = w as u32;
        u4 = u4.wrapping_sub(ma & b[1]).wrapping_add((w >> 32) as u32);
        w = u64::from(u3).wrapping_sub(u64::from(mb & a[0]));
        u3 = w as u32;
        u4 = u4.wrapping_sub(mb & a[1]).wrapping_add((w >> 32) as u32);
        w = u64::from(u1) + 0x8000_0000;
        w = u64::from(u2) + (w >> 32);
        u2 = w as u32;
        w = u64::from(u3) + (w >> 32);
        u3 = w as u32;
        u4 = u4.wrapping_add((w >> 32) as u32);
        [u2, u3, u4]
    }

    /// The portable `rx_add` and `rx_sub`.
    fn portable_add(a: Rx, b: Rx) -> Rx {
        let z0 = u64::from(a[0]) + u64::from(b[0]);
        let z1 = u64::from(a[1]) + u64::from(b[1]) + (z0 >> 32);
        [z0 as u32, z1 as u32, a[2].wrapping_add(b[2]).wrapping_add((z1 >> 32) as u32)]
    }

    fn portable_sub(a: Rx, b: Rx) -> Rx {
        let z0 = u64::from(a[0]).wrapping_sub(u64::from(b[0]));
        let z1 = u64::from(a[1]).wrapping_sub(u64::from(b[1])).wrapping_sub(z0 >> 63);
        [z0 as u32, z1 as u32, a[2].wrapping_sub(b[2]).wrapping_sub((z1 >> 63) as u32)]
    }

    #[test]
    fn x86_64_forms_equal_the_portable_branches() {
        let limbs = [0u32, 1, 2, 0x7fff_ffff, 0x8000_0000, 0x8000_0001, 0xffff_fffe, 0xffff_ffff];
        let mut words: alloc::vec::Vec<Rx> = alloc::vec::Vec::new();
        for &x in &limbs {
            for &y in &limbs {
                for &z in &limbs {
                    words.push([x, y, z]);
                }
            }
        }
        let mut state = 0x243f_6a88_85a3_08d3u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for _ in 0..1500 {
            words.push([next() as u32, next() as u32, next() as u32]);
        }
        for &a in &words {
            for &b in &words[..600] {
                assert_eq!(rx_mul(a, b), portable_mul(a, b), "{a:?} {b:?}");
                assert_eq!(rx_add(a, b), portable_add(a, b), "{a:?} {b:?}");
                assert_eq!(rx_sub(a, b), portable_sub(a, b), "{a:?} {b:?}");
                assert_eq!(rx_sub(b, a), portable_sub(b, a), "{a:?} {b:?}");
            }
        }
    }
}

/// Word oracle of validation/selfadj_oracle.py: reads the cases of
/// $FALCON_SELFADJ_CASES (the input format of c/test/selfadj_dump.c) and
/// writes the results to $FALCON_SELFADJ_RESULTS. Without these variables
/// (a plain `cargo test`) it returns at once; the script compares the words.
#[cfg(test)]
mod oracle {
    extern crate std;
    use super::{
        bad_gram, mul_public, rnj, root_reciprocal, round_root, rx_word, selfadj_fft, Rx, RNJ_TAIL,
        SAFE_DIAGONAL, SQRT2, SQRT2_TAIL,
    };
    use std::{env, fmt::Write, fs, string::String, vec::Vec};

    fn to_rx(x: i128) -> Rx {
        let u = x as u128;
        [u as u32, (u >> 32) as u32, (u >> 64) as u32]
    }

    #[test]
    fn selfadj_word_oracle() {
        let (Ok(cases), Ok(results)) = (env::var("FALCON_SELFADJ_CASES"), env::var("FALCON_SELFADJ_RESULTS")) else {
            return;
        };
        let cases = fs::read_to_string(cases).unwrap();
        let mut out = String::new();
        for line in cases.lines() {
            let mut fields = line.split(' ');
            let kind = fields.next().unwrap();
            let values: Vec<i128> = fields.map(|v| v.parse().unwrap()).collect();
            if kind == "M" {
                let (i, x) = (values[0] as usize, values[1]);
                assert!(i == 0 || (2..512).contains(&i));
                let (r, tail) = if i == 0 { (SQRT2, SQRT2_TAIL) } else { (rnj(i), RNJ_TAIL[i]) };
                writeln!(out, "M {i} {x} {}", rx_word(mul_public(to_rx(x), r, tail))).unwrap();
            } else if kind == "D" {
                // The admission and division steps of `evaluate`.
                let (a, c) = (values[0], values[1]);
                let invalid = bad_gram(a);
                let word = crate::select_mask(invalid != 0);
                let mask = (u128::from(word) << 64) | u128::from(word);
                let admitted = ((a as u128) & !mask) | (SAFE_DIAGONAL & mask);
                let root = round_root(c, &root_reciprocal(admitted));
                writeln!(out, "D {a} {c} {invalid} {root}").unwrap();
            } else {
                assert_eq!(kind, "F");
                let mut a: Vec<i32> = values.iter().map(|&v| v as i32).collect();
                let mut d = std::vec![[0u32; 3]; a.len()];
                selfadj_fft(&mut d, &mut a);
                out.push('F');
                for w in &d {
                    write!(out, " {}", rx_word(*w)).unwrap();
                }
                out.push('\n');
            }
        }
        fs::write(results, out).unwrap();
    }
}
