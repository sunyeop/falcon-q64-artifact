//! Final candidate check for the fixed-length signature format.

use crate::Degree;

// Two's-complement absolute value, including i16::MIN, without a sign branch.
pub(crate) fn magnitude(x: i16) -> u16 {
    let word = x as u16;
    let sign = 0u16.wrapping_sub(word >> 15);
    (word ^ sign).wrapping_sub(sign)
}

/// The signing decision, as the C `candidate_ok`: every coefficient of both
/// polynomials is at most 840 in magnitude, the squared norm is within the
/// bound, and the encoding of the second polynomial fits (`digits`, the sum
/// of its `|s2[i]| >> 7`, is within the encoding length limit). False unless both slices have
/// n coefficients. As in C the sums are 32-bit: if every magnitude is at
/// most 840 the squared norm is at most 2n * 840^2 < 2^32 and its sum is
/// exact; otherwise the top bit of `over` is set and the result is false
/// whatever the (wrapped) sum. Each term ma^2 + mb^2 is at most 2^31.
pub fn candidate_accepted(degree: Degree, s1: &[i16], s2: &[i16]) -> bool {
    let (n, norm_limit, digit_limit) = match degree {
        Degree::N512 => (512, 34_034_726u32, 392u32),
        Degree::N1024 => (1024, 70_265_242u32, 696u32),
    };
    if s1.len() != n || s2.len() != n {
        return false;
    }
    let mut norm = 0u32;
    let mut over = 0u32;
    let mut digits = 0u32;
    for i in 0..n {
        let ma = u32::from(magnitude(s1[i]));
        let mb = u32::from(magnitude(s2[i]));
        norm = norm.wrapping_add(ma * ma + mb * mb);
        over |= 840u32.wrapping_sub(ma) | 840u32.wrapping_sub(mb);
        digits += mb >> 7;
    }
    (over >> 31 == 0) & (norm <= norm_limit) & (digits <= digit_limit)
}
