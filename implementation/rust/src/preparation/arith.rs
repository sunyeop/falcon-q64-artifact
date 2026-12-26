//! Rounding shared by the spectra and the tree, and the tree's normalized
//! division.
//!
//! The rounding helpers use nearest with ties up, R(x) = floor(x + 1/2).
//! Tree halving and normalization shifts round down. The normalized
//! quotient is a lower estimate with the bound given below.

/// Increment that implements R on a discarded fraction compared with one
/// half: `above` if the fraction exceeds one half, `tie` if it equals one
/// half. A value held as its floor (`negative = false`) rounds up at a tie.
/// A magnitude that is negated afterwards (`negative = true`) rounds down at
/// a tie, so that the signed result is again floor(x + 1/2).
#[inline(always)]
pub(super) fn round_up(above: bool, tie: bool, negative: bool) -> bool {
    above | (tie & !negative)
}

/// R((head * 2^64 + low) / 2^(64 + shift)) for 0 < shift < 64.
#[inline(always)]
pub(super) fn rounded_shift(head: u128, low: u64, shift: u32) -> u128 {
    let quotient = head >> shift;
    let fraction = head as u64 & ((1u64 << shift) - 1);
    let half = 1u64 << (shift - 1);
    let above = (fraction > half) | ((fraction == half) & (low != 0));
    let tie = (fraction == half) & (low == 0);
    quotient + u128::from(round_up(above, tie, false))
}

/// R(x t / 2^64) for an unsigned two-limb x.
#[inline(always)]
pub(super) fn rounded_product(x: u128, t: u64) -> u128 {
    let low = u128::from(x as u64) * u128::from(t);
    let head = (x >> 64) * u128::from(t) + (low >> 64);
    let remainder = low as u64;
    let half = 1u64 << 63;
    head + u128::from(round_up(remainder > half, remainder == half, false))
}

#[inline(always)]
fn short_seed(d: u64) -> u64 {
    // With v = d/2^63 in [1,2), r/2^21 approximates 1/v using the line
    // 24/17 - (8/17)v. The residual satisfies |1 - v*r/2^21| < 121/2048.
    let r = 2960685 - (((d >> 42) * 986895) >> 21);
    let x = d >> 28;
    let one = 1i64 << 35;
    let e = one - ((x * r) >> 21) as i64;
    let e2 = (e * e) >> 35;
    let e3 = (e * e2) >> 35;
    let e4 = (e2 * e2) >> 35;
    let first = e + e2 + e3;
    let correction = first + e4 + ((first * e4) >> 35);
    (r * (one + correction) as u64) << 7
}

/// One Newton step from the seed. Complementing the product gives a lower
/// estimate of floor(2^126/d) with deficit < 3.
#[inline(always)]
fn short_newton(d: u64) -> u64 {
    let seed = short_seed(d);
    let product = ((u128::from(d) * u128::from(seed)) >> 63) as u64;
    ((u128::from(seed) * u128::from(!product)) >> 63) as u64
}

/// floor(4 z numerator / 2^128) for 2^63 <= divisor < 2^64 and
/// numerator < divisor * 2^64, where z is the uncorrected Newton estimate
/// (0 <= 2^128/divisor - 4z < 12). The result never exceeds the exact floor
/// and is below numerator/divisor by less than 1 + 12 numerator/(2^64 divisor).
#[inline(always)]
pub(super) fn normalized_quotient(numerator: u128, divisor: u64) -> u64 {
    let z = u128::from(short_newton(divisor));
    let t = z * (numerator >> 64) + ((z * u128::from(numerator as u64)) >> 64);
    (t >> 62) as u64
}

#[cfg(test)]
mod tests {
    use super::{normalized_quotient, rounded_shift};

    fn xorshift(state: &mut u64) -> u64 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state
    }

    #[test]
    fn normalized_quotient_satisfies_the_strict_error_bound() {
        let check = |n: u128, d: u64| {
            let estimate = u128::from(normalized_quotient(n, d));
            let d = u128::from(d);
            let product = estimate * d;
            assert!(product <= n, "{n} {d}");
            // The residual is integral, so n - estimate*d < d + 12*n/2^64
            // is equivalent to comparison with the ceiling of the right side.
            // Split n into limbs to avoid overflowing u128 in 12*n.
            let extra = 12 * (n >> 64) + (12 * u128::from(n as u64)).div_ceil(1 << 64);
            assert!(n - product < d + extra, "{n} {d}");
        };
        let top = 1u64 << 63;
        let mut state = 0x2545_f491_4f6c_dd1du64;
        for round in 0..1_500_000u32 {
            let d = match round % 8 {
                0 => top,
                1 => u64::MAX,
                2 => ((8 + u64::from(round >> 3) % 8) << 60) | (xorshift(&mut state) >> 36),
                3 => (((8 + u64::from(round >> 3) % 8) << 60) - 1 - (xorshift(&mut state) >> 40)) | top,
                _ => xorshift(&mut state) | top,
            };
            let wide = u128::from(d);
            // Numerators at both ends, near exact multiples and at random.
            let q = u128::from(xorshift(&mut state));
            let r = u128::from(xorshift(&mut state)) % wide;
            for n in [0, wide - 1, wide, (wide << 64) - 1, q * wide, (q * wide).saturating_sub(1),
                      q * wide + wide - 1, q * wide + r] {
                check(n, d);
            }
        }
    }

    #[test]
    fn rounded_shift_is_nearest_ties_up() {
        let mut state = 0x1234_5678_9abc_def1u64;
        for shift in [1u32, 6, 55, 63] {
            for _ in 0..20_000 {
                let head = u128::from(xorshift(&mut state)) << 32 | u128::from(xorshift(&mut state) >> 32);
                for low in [0u64, 1, xorshift(&mut state)] {
                    // floor((head * 2^64 + low) / 2^(64 + shift) + 1/2).
                    let unit = 64 + shift;
                    let fraction = (head & ((1u128 << shift) - 1)) << 64 | u128::from(low);
                    let expected = (head >> shift) + u128::from(fraction >= (1u128 << (unit - 1)));
                    assert_eq!(rounded_shift(head, low, shift), expected);
                }
            }
        }
    }
}
