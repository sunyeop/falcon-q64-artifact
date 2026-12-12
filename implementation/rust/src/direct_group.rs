//! SamplerZAC: Gaussian draws on an 84-bit probability grid. Each public block supplies 128 integers.
const PREFIX_BYTES: usize = 320;
pub(crate) const BLOCK_BYTES: usize = 376;
pub(crate) const BLOCK_DRAWS: usize = 128;

// Interval starts in cells of 64 prefixes: the cell of a 20-bit prefix is its
// high 14 bits. Interval j belongs to the offset 18 - j/2, on the far
// side of the nearest integer for even j and on the near side for odd j, from
// cell STARTS[j] to STARTS[j+1]-1 (16383 for j = 35); STARTS[j] = j for
// j <= 22. The interval partition of a degree serves all centers, as in the C leaf.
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

// Secret selections use `select_unpredictable`, which the x86-64 backend
// lowers to cmov rather than a branch. Check the disassembly of `draw_one`
// and `decode_block` (no conditional jump on secret data) when changing the
// toolchain.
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

// The cell descriptor of a prefix in interval j: bits 0-19 hold the row
// prefix - 64*STARTS[j], bits 24-31 the signed offset (j odd ? 1 : -1) *
// (18 - j/2) in two's complement.
#[inline(always)]
fn descriptor(prefix: u32, starts: &[u32; 36]) -> u32 {
    let cell = prefix >> 6;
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
    (offset << 24) | (prefix - (start << 6))
}

/// Decode the 128 prefixes of a fresh block into cell descriptors, at
/// public positions only. `logn` is the public degree.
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

// The endpoint scale * 2^-(distance^2 v^2/2 ln 2) on the 84-bit grid: the
// high 20 bits and the 64-bit low word. 2^(-t/32) is a degree-5
// polynomial in Q64; five squarings give 2^-t.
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
    let hi = mass.wrapping_shr(power + 44) & mask(power < 20);
    let lo = select(power < 20, mass.wrapping_shl(20u32.wrapping_sub(power)),
                    mass.wrapping_shr(power.wrapping_sub(20)));
    (hi, lo & mask(power < 84))
}

// Read every word of the shared reserve at a public address. Once the reserve
// is exhausted, the all-ones word makes a boundary prefix return the nearest
// integer, including when cut_lo is maximal.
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

#[inline(always)]
fn uses_neighbor(relative: u64, high: u64, low: u64, reserve_word: u64) -> bool {
    (relative < high) | ((relative == high) & (reserve_word < low))
}

// Each draw uses one prefix and consumes at most one reserve word.
fn draw_one(mu: u64, cell: u32, scaled_square: u64, scale: u64,
            bytes: &[u8; BLOCK_BYTES], used: &mut u32) -> i32 {
    // |mu| and |signed| as the C `one_draw`: (x ^ -s) + s for the sign s.
    let flip = mu >> 63;
    let d = (mu ^ 0u64.wrapping_sub(flip)).wrapping_add(flip);
    // offset*2^58 - d/2^6 modulo 2^64 needs only the low six offset bits;
    // its absolute value is the Q58 distance to the chosen integer.
    let signed = (u64::from(cell >> 24) << 58).wrapping_sub(d >> 6);
    let neg = 0u64.wrapping_sub(signed >> 63);
    let distance = (signed ^ neg).wrapping_sub(neg);
    let (hi, lo) = endpoint(distance, scaled_square, scale);
    let rel = u64::from(cell & 0xfffff);
    let equal = rel == hi;
    let reserve_word = reserve(bytes, *used);
    *used = used.wrapping_add(u32::from(equal));
    let take = uses_neighbor(rel, hi, lo, reserve_word);
    let offset = ((cell >> 24) ^ 128) as i32 - 128;
    let chosen = offset & -i32::from(take);
    let f = flip as i32;
    f + ((chosen ^ -f) + f)
}

pub(crate) fn draw_pair(isigma: u64, mu: [u64; 2], slot: usize, bytes: &[u8; BLOCK_BYTES],
                        cells: &[u32; BLOCK_DRAWS], used: &mut u32) -> [i32; 2] {
    let at = (slot & 63) * 2;
    let scaled_square = high_product(high_product(isigma, isigma), 13306513097844322492);
    let scale = high_product(isigma, 7359186146747302452);
    let first = draw_one(mu[0], cells[at], scaled_square, scale, bytes, used);
    let second = draw_one(mu[1], cells[at + 1], scaled_square, scale, bytes, used);
    [first, second]
}

#[cfg(test)]
mod tests {
    use super::{decode_block, BLOCK_BYTES, BLOCK_DRAWS, STARTS_1024, STARTS_512};

    // j = max{i : 64*STARTS[i] <= prefix}, by linear search.
    fn specification(prefix: u32, starts: &[u32; 36]) -> u32 {
        let mut j = 35;
        while 64 * starts[j] > prefix {
            j -= 1;
        }
        let offset = if j % 2 == 1 { 18 - (j / 2) as i32 } else { (j / 2) as i32 - 18 };
        (u32::from(offset as u8) << 24) | (prefix - 64 * starts[j])
    }

    #[test]
    fn decoder_matches_the_interval_specification_on_every_prefix() {
        for (logn, starts) in [(9, &STARTS_512), (10, &STARTS_1024)] {
            for i in 0..23 {
                assert_eq!(starts[i], i as u32);
            }
            let mut base = 0u32;
            while base < 1 << 20 {
                let mut block = [0u8; BLOCK_BYTES];
                for i in 0..BLOCK_DRAWS {
                    let v = base + ((i as u32 * 37) & 127);
                    for b in 0..20 {
                        block[(20 * i + b) / 8] |= (((v >> b) & 1) as u8) << ((20 * i + b) % 8);
                    }
                }
                let mut cells = [0u32; BLOCK_DRAWS];
                decode_block(&block, logn, &mut cells);
                for i in 0..BLOCK_DRAWS {
                    let v = base + ((i as u32 * 37) & 127);
                    assert_eq!(cells[i], specification(v, starts), "logn {logn} prefix {v}");
                }
                base += BLOCK_DRAWS as u32;
            }
        }
    }
}
