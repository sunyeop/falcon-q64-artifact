//! SamplerZAC with a shared reserve (default) or independent 80-bit inputs.
//! Both variants use the same partition into 2^14 units and the same Q64
//! weights. Only the input layout and the precision of the cutoff differ.

#[cfg(not(feature = "independent80"))]
const PREFIX_BITS: u32 = 20;
#[cfg(not(feature = "independent80"))]
pub(crate) const BLOCK_BYTES: usize = 376;
#[cfg(not(feature = "independent80"))]
pub(crate) const BLOCK_DRAWS: usize = 128;

#[cfg(feature = "independent80")]
const PREFIX_BITS: u32 = 16;
#[cfg(feature = "independent80")]
pub(crate) const BLOCK_BYTES: usize = 640;
#[cfg(feature = "independent80")]
pub(crate) const BLOCK_DRAWS: usize = 64;

const PREFIX_BYTES: usize = BLOCK_DRAWS * PREFIX_BITS as usize / 8;
const CELL_SHIFT: u32 = PREFIX_BITS - 14;
const PREFIX_MASK: u32 = (1 << PREFIX_BITS) - 1;
pub(crate) const PAIR_MASK: usize = BLOCK_DRAWS / 2 - 1;

// Interval j starts at unit STARTS[j]. The radius is 18 - j/2, on the
// far side of the nearest integer for even j and the near side for odd j.
// Each unit spans 64 prefixes with a shared reserve or 4 with independent inputs.
const STARTS_512: [u32; 36] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    24, 28, 39, 66, 129, 266, 540, 1045, 1904, 3250, 5194, 7837, 11603,
];
const STARTS_1024: [u32; 36] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    24, 29, 42, 73, 144, 294, 587, 1116, 2001, 3369, 5322, 7965, 11708,
];

/// Test-only: the interval partitions.
#[cfg(test)]
pub(crate) fn table_words() -> alloc::vec::Vec<(alloc::string::String, alloc::vec::Vec<i128>)> {
    use alloc::string::ToString;
    alloc::vec![
        ("leaf.starts_512".to_string(), STARTS_512.iter().map(|&x| i128::from(x)).collect()),
        ("leaf.starts_1024".to_string(), STARTS_1024.iter().map(|&x| i128::from(x)).collect()),
    ]
}

#[inline(always)]
fn high_product(a: u64, b: u64) -> u64 {
    ((u128::from(a) * u128::from(b)) >> 64) as u64
}

// `select_unpredictable` hints that a branch would be hard to predict.
// The hint does not guarantee a conditional move. When changing the
// toolchain, check the generated code for `draw_one` and `decode_block`
// for conditional jumps on secret data.
#[inline(always)]
fn mask(bit: bool) -> u64 {
    core::hint::select_unpredictable(bit, u64::MAX, 0)
}

#[inline(always)]
fn select(bit: bool, yes: u64, no: u64) -> u64 {
    core::hint::select_unpredictable(bit, yes, no)
}

#[inline(always)]
fn select32(bit: bool, yes: u32, no: u32) -> u32 {
    core::hint::select_unpredictable(bit, yes, no)
}

// The low PREFIX_BITS bits hold the position within the chosen interval.
// Bits 24..31 hold the signed offset in two's complement.
#[inline(always)]
fn descriptor(prefix: u32, starts: &[u32; 36]) -> u32 {
    let cell = prefix >> CELL_SHIFT;
    let first = select32(cell < 22, cell, 22);
    let mut index = first;
    let mut start = first;
    for i in 23..36 {
        let hit = cell >= starts[i];
        index += u32::from(hit);
        start += select32(hit, starts[i] - starts[i - 1], 0);
    }
    // The offset byte: radius on the near side, its two's complement 256 - radius on the far side.
    let radius = 18 - (index >> 1);
    let offset = select32(index & 1 != 0, radius, 256 - radius);
    (offset << 24) | (prefix - (start << CELL_SHIFT))
}

/// Decode pairs of packed 20-bit prefixes at public byte offsets.
#[cfg(not(feature = "independent80"))]
pub(crate) fn decode_block(bytes: &[u8; BLOCK_BYTES], logn: usize, cells: &mut [u32; BLOCK_DRAWS]) {
    let starts = if logn == 10 { &STARTS_1024 } else { &STARTS_512 };
    for slot in 0..BLOCK_DRAWS / 2 {
        let at = slot * 5;
        let mut pair = [0u8; 8];
        pair[..5].copy_from_slice(&bytes[at..at + 5]);
        let prefixes = u64::from_le_bytes(pair);
        cells[2 * slot] = descriptor((prefixes & 0xfffff) as u32, starts);
        cells[2 * slot + 1] = descriptor((prefixes >> 20) as u32, starts);
    }
}

/// The first 128 bytes contain the high 16 bits of each independent input.
/// The remaining bytes hold one little-endian u64 per draw, in the same order.
#[cfg(feature = "independent80")]
pub(crate) fn decode_block(bytes: &[u8; BLOCK_BYTES], logn: usize, cells: &mut [u32; BLOCK_DRAWS]) {
    let starts = if logn == 10 { &STARTS_1024 } else { &STARTS_512 };
    for i in 0..BLOCK_DRAWS {
        let prefix = u16::from_le_bytes([bytes[2*i], bytes[2*i + 1]]);
        cells[i] = descriptor(u32::from(prefix), starts);
    }
}

// Five squarings of a degree-5 Q64 approximation to 2^(-t/32) give 2^(-t).
// Split the resulting cutoff into its high PREFIX_BITS bits and low 64 bits.
#[inline(always)]
fn endpoint(distance: u64, scaled_square: u64, scale: u64) -> (u64, u64) {
    let y = high_product(high_product(distance, distance), scaled_square);
    let power = (y >> 52) as u32;
    let fraction = y << 12;
    let q0 = 18446744073709550324 - high_product(fraction, 399572145162490215);
    let q2 = 4327536027821671 - high_product(fraction, 31246030782652);
    let q4 = 169195038448 - high_product(fraction, 725120990);
    let square = high_product(fraction, fraction);
    let mut weight = q0 + high_product(square, q2 + high_product(square, q4));
    weight = high_product(weight, weight);
    weight = high_product(weight, weight);
    weight = high_product(weight, weight);
    weight = high_product(weight, weight);
    weight = high_product(weight, weight);
    let mass = high_product(scale, weight);
    split_cutoff(mass, power)
}

// floor(mass * 2^(PREFIX_BITS - power)), including shifts of 64 or more.
#[inline(always)]
fn split_cutoff(mass: u64, power: u32) -> (u64, u64) {
    let hi = mass.wrapping_shr(power + (64 - PREFIX_BITS)) & mask(power < PREFIX_BITS);
    let lo = select(power < PREFIX_BITS, mass.wrapping_shl(PREFIX_BITS.wrapping_sub(power)),
                    mass.wrapping_shr(power.wrapping_sub(PREFIX_BITS)));
    (hi, lo & mask(power < 64 + PREFIX_BITS))
}

// Read every word of the shared reserve at a public address. Once the reserve
// is exhausted, the all-ones word makes a boundary prefix return the nearest
// integer, including when cut_lo is maximal.
#[cfg(not(feature = "independent80"))]
#[inline(always)]
fn reserve(bytes: &[u8; BLOCK_BYTES], used: u32) -> u64 {
    let mut value = u64::MAX;
    for i in 0..7 {
        let start = PREFIX_BYTES + 8*i;
        let mut word = [0u8; 8];
        word.copy_from_slice(&bytes[start..start+8]);
        value = select(used == i as u32, u64::from_le_bytes(word), value);
    }
    value
}

#[cfg(feature = "independent80")]
#[inline(always)]
fn low_word(bytes: &[u8; BLOCK_BYTES], index: usize) -> u64 {
    let start = PREFIX_BYTES + 8 * index;
    let mut word = [0u8; 8];
    word.copy_from_slice(&bytes[start..start + 8]);
    u64::from_le_bytes(word)
}

#[inline(always)]
fn uses_neighbor(relative: u64, high: u64, low: u64, word: u64) -> bool {
    (relative < high) | ((relative == high) & (word < low))
}

fn draw_one(
    mu: u64, cell: u32, scaled_square: u64, scale: u64, bytes: &[u8; BLOCK_BYTES],
    #[cfg(not(feature = "independent80"))] used: &mut u32,
    #[cfg(feature = "independent80")] index: usize,
) -> i32 {
    // |mu| and |signed| as the C `draw_one`: (x ^ -s) + s for the sign s.
    let flip = mu >> 63;
    let d = (mu ^ 0u64.wrapping_sub(flip)).wrapping_add(flip);
    // offset*2^58 - d/2^6 modulo 2^64 needs only the low six offset bits;
    // its absolute value is the Q58 distance to the chosen integer.
    let signed = (u64::from(cell >> 24) << 58).wrapping_sub(d >> 6);
    let neg = 0u64.wrapping_sub(signed >> 63);
    let distance = (signed ^ neg).wrapping_sub(neg);
    let (hi, lo) = endpoint(distance, scaled_square, scale);
    let rel = u64::from(cell & PREFIX_MASK);
    #[cfg(not(feature = "independent80"))]
    let word = {
        let word = reserve(bytes, *used);
        *used = used.wrapping_add(u32::from(rel == hi));
        word
    };
    #[cfg(feature = "independent80")]
    let word = low_word(bytes, index);
    let take = uses_neighbor(rel, hi, lo, word);
    let offset = ((cell >> 24) ^ 128) as i32 - 128;
    let chosen = offset & -i32::from(take);
    let f = flip as i32;
    f + ((chosen ^ -f) + f)
}

pub(crate) fn draw_pair(
    isigma: u64, mu: [u64; 2], slot: usize, bytes: &[u8; BLOCK_BYTES], cells: &[u32; BLOCK_DRAWS],
    #[cfg(not(feature = "independent80"))] used: &mut u32,
) -> [i32; 2] {
    let at = (slot & PAIR_MASK) * 2;
    let scaled_square = high_product(high_product(isigma, isigma), 13306513097844322492);
    let scale = high_product(isigma, 7359186146747302452);
    #[cfg(not(feature = "independent80"))]
    {
        let first = draw_one(mu[0], cells[at], scaled_square, scale, bytes, used);
        let second = draw_one(mu[1], cells[at + 1], scaled_square, scale, bytes, used);
        [first, second]
    }
    #[cfg(feature = "independent80")]
    {
        [draw_one(mu[0], cells[at], scaled_square, scale, bytes, at),
         draw_one(mu[1], cells[at + 1], scaled_square, scale, bytes, at + 1)]
    }
}

#[cfg(test)]
mod tests {
    use super::{decode_block, split_cutoff, BLOCK_BYTES, BLOCK_DRAWS, PREFIX_BITS, STARTS_1024, STARTS_512};

    #[test]
    fn cutoff_matches_a_wide_shift_including_zero_mass_and_underflow() {
        for mass in [0, 1, 0x123456789abcdef0, 1 << 63, u64::MAX] {
            for power in 0..=128 {
                let wide = (u128::from(mass) << PREFIX_BITS).checked_shr(power).unwrap_or(0);
                let (hi, lo) = split_cutoff(mass, power);
                assert_eq!((u128::from(hi) << 64) | u128::from(lo), wide);
            }
        }
    }

    #[cfg(feature = "independent80")]
    #[test]
    fn each_independent_draw_uses_its_own_low_word() {
        // At center 0 the -6 interval starts at prefix 112 or 116.
        // Both cutoffs are five prefixes and the same low word into it.
        let cutoff = 0xd8dd_a0ea_e6ea_3ec0u64;
        for (logn, prefix) in [(9, 117u16), (10, 121)] {
            let mut block = [0u8; BLOCK_BYTES];
            let mut cells = [0u32; BLOCK_DRAWS];
            for i in 0..64 {
                block[2 * i..2 * i + 2].copy_from_slice(&prefix.to_le_bytes());
                let start = 128 + 8 * i;
                block[start..start + 8].copy_from_slice(&cutoff.to_le_bytes());
            }
            decode_block(&block, logn, &mut cells);
            // Move one input one unit below the cutoff. All others equal it.
            for i in 0..64 {
                block[128 + 8 * i] -= 1;
                for pair in 0..32 {
                    let out = super::draw_pair(0xaaaa_aaaa_aaaa_aaaa, [0, 0], pair, &block, &cells);
                    for (j, value) in out.into_iter().enumerate() {
                        let expected = if 2 * pair + j == i { -6 } else { 0 };
                        assert_eq!(value, expected, "logn={logn} draw={i} pair={pair} j={j}");
                    }
                }
                block[128 + 8 * i] += 1;
            }
        }
    }

    #[cfg(feature = "independent80")]
    #[test]
    fn fractional_center_selects_candidate_below_cutoff() {
        // At center 10.25, these prefixes select the boundary for candidate 12.
        // draw_pair returns offsets from the integer part of the center.
        for (logn, prefix) in [(9, 29601u16), (10, 30113)] {
            let mut block = [0u8; BLOCK_BYTES];
            block[..2].copy_from_slice(&prefix.to_le_bytes());
            block[2..4].copy_from_slice(&prefix.to_le_bytes());
            block[128..136].copy_from_slice(&(1u64 << 62).to_le_bytes());
            block[136..144].copy_from_slice(&(1u64 << 63).to_le_bytes());
            let mut cells = [0u32; BLOCK_DRAWS];
            decode_block(&block, logn, &mut cells);
            let out = super::draw_pair(0xaaaa_aaaa_aaaa_aaaa, [1 << 62; 2], 0, &block, &cells);
            assert_eq!(out, [2, 0], "logn={logn}");
        }
    }

    // Locate the interval by linear search in the 14-bit partition.
    fn specification(prefix: u32, starts: &[u32; 36]) -> u32 {
        let mut j = 35;
        let span = (1 << PREFIX_BITS) / 16384;
        while span * starts[j] > prefix {
            j -= 1;
        }
        let offset = if j % 2 == 1 { 18 - (j / 2) as i32 } else { (j / 2) as i32 - 18 };
        (u32::from(offset as u8) << 24) | (prefix - span * starts[j])
    }

    #[test]
    fn decoder_matches_the_interval_specification_on_every_prefix() {
        for (logn, starts) in [(9, &STARTS_512), (10, &STARTS_1024)] {
            for i in 0..23 {
                assert_eq!(starts[i], i as u32);
            }
            let mut base = 0u32;
            while base < 1 << PREFIX_BITS {
                let mut block = [0u8; BLOCK_BYTES];
                for i in 0..BLOCK_DRAWS {
                    let v = base + ((i as u32 * 37) % BLOCK_DRAWS as u32);
                    for b in 0..PREFIX_BITS as usize {
                        let bit = PREFIX_BITS as usize * i + b;
                        block[bit / 8] |= (((v >> b) & 1) as u8) << (bit % 8);
                    }
                }
                let mut cells = [0u32; BLOCK_DRAWS];
                decode_block(&block, logn, &mut cells);
                for i in 0..BLOCK_DRAWS {
                    let v = base + ((i as u32 * 37) % BLOCK_DRAWS as u32);
                    assert_eq!(cells[i], specification(v, starts), "logn {logn} prefix {v}");
                }
                base += BLOCK_DRAWS as u32;
            }
        }
    }
}
