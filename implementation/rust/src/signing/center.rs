//! Translate the centered mod-q coordinate onto the signing Q64 grid.

use super::fixed::{add, from_parts, TreeWord};

/// round(2^64 d / q) for a centered residue d, |d| <= 6144, as in the C
/// signer: 2^64 = 1501077717772768 q + 5664, and the correction
/// (61860950 d + 2^26) >> 27 equals round(5664 d / q) on that range. The
/// top word is the sign of d.
#[inline]
fn residue_word(d: i16) -> TreeWord {
    let correction = ((i64::from(d) * 61860950 + (1 << 26)) >> 27) as i32;
    let raw = (i64::from(d) as u64)
        .wrapping_mul(1_501_077_717_772_768)
        .wrapping_add(i64::from(correction) as u64);
    let top = 0u32.wrapping_sub(u32::from(d < 0)) as i32;
    from_parts(raw, top)
}

/// The Gaussian center mu of a leaf coordinate as the C `leaf`: the residue word, plus
/// the tree value by rx_add unless the leaf input is zero.
#[inline]
pub(super) fn mu_word(value: TreeWord, residue: i16, zero: bool) -> TreeWord {
    let r = residue_word(residue);
    if zero {
        r
    } else {
        add(r, value)
    }
}

/// The guard on the floor of a center. The leaf returns an offset in
/// [-18, 19] from the floor (38 values: k in [-18, 18] from the nearest
/// integer, which is the floor or the floor plus one), so a floor in
/// [-32748, 32746] keeps the sampled coordinate in [-32766, 32765], within
/// i16. On a guard hit the caller continues the traversal with the floor 0
/// and the signing call fails after the walks (no retry). The Q64 fraction
/// is kept.
#[inline]
pub(super) fn checked_integer(integer: i32) -> (i32, bool) {
    let valid = (-32748 <= integer) & (integer <= 32746);
    (integer * i32::from(valid), !valid)
}

#[test]
fn center_floor_limits_are_inclusive() {
    assert_eq!(checked_integer(-32749), (0, true));
    assert_eq!(checked_integer(-32748), (-32748, false));
    assert_eq!(checked_integer(32746), (32746, false));
    assert_eq!(checked_integer(32747), (0, true));
}
