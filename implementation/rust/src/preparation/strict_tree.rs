//! Strict Q64 LDL tree and mirrored leaf isigma words.

use super::arith::{normalized_quotient, round_up, rounded_product, rounded_shift};
use super::{point_table, DIAGONAL_MAX, DIAGONAL_MIN};
use crate::{Degree, Q};

const ONE: u128 = 1 << 64;
const PHASE: [i128; 512] = q64_projections();

const fn q64_projections() -> [i128; 512] {
    // The certified Q96 floors (96 fractional bits) contain no Q64 midpoint.
    // Rounding them to nearest gives all 512 words in the C Q64 phase table,
    // with the same signed convention.
    let source = point_table::PROJECTION;
    let mut words = [0; 512];
    let mut j = 0;
    while j < words.len() {
        words[j] = (source[j] + (1 << 31)) >> 32;
        j += 1;
    }
    words
}

/// Test-only: the Q64 phase words.
#[cfg(test)]
pub(super) fn table_words() -> alloc::vec::Vec<(alloc::string::String, alloc::vec::Vec<i128>)> {
    use alloc::string::ToString;
    alloc::vec![("expansion.q64_pr".to_string(), PHASE.to_vec())]
}

#[inline(always)]
fn selection_mask(take: bool) -> u128 {
    // Keep selection on both limbs when the native compiler lowers the mask.
    let word = crate::select_mask(take);
    (u128::from(word) << 64) | u128::from(word)
}

#[inline(always)]
fn select(keep: u128, take: u128, mask: u128) -> u128 {
    keep ^ ((keep ^ take) & mask)
}

#[inline(always)]
fn clipped(x: u128, lo: u128, hi: u128) -> u128 {
    let x = select(x, lo, selection_mask(x < lo));
    select(x, hi, selection_mask(x > hi))
}

/// The children and the node multiplier of a tree node. The multiplier is
/// stored with 63 fractional bits.
#[inline(always)]
fn rounded_pair(x: u128, y: u128, phase: i128) -> (u128, u128, u128) {
    let swap = selection_mask(x < y);
    let smaller = select(y, x, swap);
    let sum = x + y;
    let delta = sum - 2 * smaller;
    // The leading limb is positive for every admitted input and its children.
    let shift = (((sum >> 64) as u64) | 1).leading_zeros();
    let d = ((sum << shift) >> 64) as u64;
    let numerator = delta << shift;
    let ratio = normalized_quotient(numerator, d);
    // Halving an integer word rounds down, as in the signer.
    let left = sum >> 1;
    let right = smaller + rounded_product(smaller, ratio);

    // The phase magnitude is strictly below 2^64, so this product fits u128.
    let phase_sign = (phase >> 127) as u128;
    let phase_magnitude = ((phase as u128) ^ phase_sign).wrapping_sub(phase_sign);
    let product = phase_magnitude * u128::from(ratio);
    let magnitude = product >> 65;
    let half = 1u128 << 64;
    let remainder = product & ((half << 1) - 1);
    let sign = swap ^ phase_sign;
    // R of the signed multiplier: a tie rounds the magnitude down if negative.
    let magnitude = magnitude
        + u128::from(round_up(remainder > half, remainder == half, sign != 0));
    let node = (magnitude ^ sign).wrapping_sub(sign);
    (left, right, node)
}

/// Store the low 64 bits of word `j`, little-endian.
#[inline(always)]
fn put_word(out: &mut [u8], j: usize, x: u128) {
    let offset = crate::WORD_BYTES * j;
    out[offset..offset + crate::WORD_BYTES].copy_from_slice(&x.to_le_bytes()[..crate::WORD_BYTES]);
}

/// Public parameters of the tree of a degree.
struct TreeConfig {
    quarter: usize,
    scale: u64,
    lo: u64,
    hi: u64,
}

/// Both reciprocal standard deviations (isigma words) of a leaf pair from a bounded Q64 inverse-square-root
/// estimate, written to leaves `path` and `n - 1 - path`.
#[inline(always)]
fn rounded_leaf_isigmas(cfg: &TreeConfig, x: u128, path: usize, leaves: &mut [u8]) {
    let x = clipped(x, 8192 * ONE, 18432 * ONE);
    let v = (x >> 15) as u64;
    let remainder = x as u64 & 32767;
    let v = v + u64::from(round_up(remainder > 16384, remainder == 16384, false));
    let mut t = (7u64 << 61) - ((3 * u128::from(v)) >> 2) as u64;
    let mut stage = 0;
    while stage < 4 {
        let sq = ((u128::from(t) * u128::from(t)) >> 64) as u64;
        let z = ((u128::from(v) * u128::from(sq)) >> 64) as u64;
        let error = (1u64 << 61).wrapping_sub(z) as i64;
        let correction = (i128::from(t) * i128::from(error)) >> 62;
        t = t.wrapping_add(correction as u64);
        stage += 1;
    }

    // Each word is a rounding of an exact product with t:
    // direct = R(scale v t / 2^119) and mirror = R(q scale t / 2^70).
    let direct_scale = u128::from(cfg.scale) * u128::from(v);
    let low = u128::from(direct_scale as u64) * u128::from(t);
    let head = (direct_scale >> 64) * u128::from(t) + (low >> 64);
    let direct = rounded_shift(head, low as u64, 55);
    let mirror_scale = u128::from(Q) * u128::from(cfg.scale);
    let low = u128::from(mirror_scale as u64) * u128::from(t);
    let head = (mirror_scale >> 64) * u128::from(t) + (low >> 64);
    let mirror = rounded_shift(head, low as u64, 6);
    let lo = u128::from(cfg.lo);
    let hi = u128::from(cfg.hi);
    put_word(leaves, path, clipped(direct, lo, hi));
    put_word(leaves, 4 * cfg.quarter - 1 - path, clipped(mirror, lo, hi));
}

/// Node `path` of depth `depth` with the `vals.len()` diagonal words of its
/// subtree, depth first as the C `q64_descend`: the node multipliers, then
/// the left and right children in the scratch words that follow. Across a
/// path the sizes sum to n - 1.
fn descend(cfg: &TreeConfig, vals: &[i128], path: usize, depth: usize, work: &mut [i128],
           leaves: &mut [u8], nodes: &mut [u8]) {
    let len = vals.len();
    if len == 1 {
        rounded_leaf_isigmas(cfg, vals[0] as u128, path, leaves);
        return;
    }
    let half = len / 2;
    let (children, rest) = work.split_at_mut(len);
    let (left, right) = children.split_at_mut(half);
    let offset = depth * cfg.quarter + path * half;
    let mut j = 0;
    while j < half {
        let (l, r, node) = rounded_pair(vals[2 * j] as u128, vals[2 * j + 1] as u128, PHASE[half + j]);
        left[j] = l as i128;
        right[j] = r as i128;
        put_word(nodes, offset + j, node);
        j += 1;
    }
    descend(cfg, left, 2 * path, depth + 1, rest, leaves, nodes);
    descend(cfg, right, 2 * path + 1, depth + 1, rest, leaves, nodes);
}

/// Encode the tree for a public degree of 512 or 1024 from the n/2 diagonal
/// words, as the C `q64_tree`. `work` holds n words of scratch from the
/// caller (its contents are not read). Returns 1, without writing the tree,
/// if a diagonal word lies outside the admission interval, and 0 otherwise.
pub(super) fn build(diag: &[i128], leaves: &mut [u8], nodes: &mut [u8], work: &mut [i128]) -> u32 {
    let half_degree = diag.len();
    let n = 2 * half_degree;
    let mut bad = 0;
    let mut j = 0;
    while j < half_degree {
        let x = diag[j] as u128;
        bad |= u32::from((x <= DIAGONAL_MIN) | (x >= DIAGONAL_MAX));
        j += 1;
    }
    if bad != 0 {
        return 1;
    }
    let degree = if n == 512 { Degree::N512 } else { Degree::N1024 };
    let (lo, hi) = degree.isigma_bounds();
    let cfg = TreeConfig { quarter: n / 4, scale: degree.isigma_scale(), lo, hi };
    descend(&cfg, diag, 0, 0, work, leaves, nodes);
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diagonal_limits_are_exclusive() {
        let lo = DIAGONAL_MIN as i128;
        let hi = DIAGONAL_MAX as i128;
        for logn in [9, 10] {
            let n = 1usize << logn;
            let mut leaves = alloc::vec![0; 8 * n];
            let mut nodes = alloc::vec![0; 8 * (logn - 1) * (n / 4)];
            let mut work = alloc::vec![0; n];
            for (word, status) in [(lo, 1), (lo + 1, 0), (hi - 1, 0), (hi, 1)] {
                let diag = alloc::vec![word; n / 2];
                assert_eq!(build(&diag, &mut leaves, &mut nodes, &mut work), status);
            }
        }
    }

    #[test]
    fn leaf_diagonal_clips_before_rounding_with_ties_up() {
        let (low, high) = (8192 * ONE, 18432 * ONE);
        let step = 1u128 << 15;
        let half = step / 2;
        for degree in [Degree::N512, Degree::N1024] {
            // Keep the full word range so final clipping cannot hide a difference.
            let cfg = TreeConfig { quarter: 1, scale: degree.isigma_scale(), lo: 0, hi: u64::MAX };
            let pair = |x| {
                let mut leaves = [0; 32];
                rounded_leaf_isigmas(&cfg, x, 0, &mut leaves);
                leaves
            };
            assert_eq!(pair(low - step), pair(low));
            assert_eq!(pair(high + step), pair(high));
            assert_ne!(pair(low + step), pair(low));
            assert_ne!(pair(high - step), pair(high));
            assert_eq!(pair(low + half - 1), pair(low));
            assert_eq!(pair(low + half), pair(low + step));
            assert_eq!(pair(high - half - 1), pair(high - step));
            assert_eq!(pair(high - half), pair(high));
        }
    }

    #[test]
    fn isigma_words_clip_to_inclusive_endpoints() {
        for degree in [Degree::N512, Degree::N1024] {
            let (lo, hi) = degree.isigma_bounds();
            for x in [lo - 1, lo, lo + 1, hi - 1, hi, hi + 1] {
                assert_eq!(clipped(x.into(), lo.into(), hi.into()), u128::from(x.clamp(lo, hi)));
            }
        }
    }
}
