//! Key expansion of encoded private keys on fixed Q64 grids. The public
//! parameters determine every FFT and tree traversal.
mod arith;
mod gram_ntt;
mod point_table;
mod strict_spectrum;
mod strict_tree;

/// Test-only: the constant tables of key expansion.
#[cfg(test)]
pub(crate) fn table_words() -> Vec<(alloc::string::String, Vec<i128>)> {
    let mut t = gram_ntt::table_words();
    t.extend(strict_spectrum::table_words());
    t.extend(strict_tree::table_words());
    t
}

use alloc::{vec, vec::Vec};
// SHAKE256 comes from this crate. The Lean model takes the hash as a
// parameter, so the extraction keeps the module opaque.

use crate::shake::Shake256;

/// Admission interval (16, 2^24) of a Q64 Gram diagonal, exclusive.
const DIAGONAL_MIN: u128 = 16 << 64;
const DIAGONAL_MAX: u128 = 1 << 88;
/// Divisor substituted for a rejected diagonal in the root division, so that
/// the fixed traversal still runs on representable values.
const SAFE_DIAGONAL: u128 = (crate::Q as u128) << 64;

/// The position in a little-endian bit stream over a packed secret field.
struct BitReader {
    next: usize,
    bits: u32,
    count: u32,
}

/// The next `bits` bits of `data` (the bit count is public).
#[inline(always)]
fn unpack(data: &[u8], r: &mut BitReader, bits: u32) -> u16 {
    while r.count < bits {
        r.bits |= u32::from(data[r.next]) << r.count;
        r.next += 1;
        r.count += 8;
    }
    let x = (r.bits & ((1 << bits) - 1)) as u16;
    r.bits >>= bits;
    r.count -= bits;
    x
}

/// The next `bits` bits as a signed coefficient.
#[inline(always)]
fn unpack_signed(data: &[u8], r: &mut BitReader, bits: u32) -> i8 {
    let x = i32::from(unpack(data, r, bits));
    (x - 2 * (x & (1 << (bits - 1)))) as i8
}
fn shake<const N: usize>(data: &[u8]) -> [u8; N] {
    let mut hasher = Shake256::default();
    hasher.update(data);
    let mut output = [0u8; N];
    hasher.finalize_xof().read(&mut output);
    output
}

/// Caller workspace of the key expansion, the counterpart of the C
/// `falcon_prepare_q64_tmp` work area, reused across calls. The C function
/// takes one byte buffer and views parts of it as 32-bit words, `rx` words
/// and 128-bit words. Rust uses separate typed vectors and splits them with
/// slice operations. The next call does not depend on previous contents.
/// Call [`ExpandWorkspace::clear`] after the last expansion to reset the
/// vectors, which retain secret data on return.
pub struct ExpandWorkspace {
    logn: usize,
    /// The q² transforms of f, g, F and G (4n).
    transforms: Vec<u32>,
    /// Scratch of the Gram inverse transform (n).
    scratch: Vec<u32>,
    /// h in the NTT domain (n).
    public: Vec<u16>,
    /// f, g and F (3n).
    secret: Vec<i8>,
    /// The first n/2 Gram coefficients, then the cross polynomial (n/2 + n).
    coefficients: Vec<i32>,
    /// The diagonal (n/2), the root words (n) and the tree scratch (n).
    words: Vec<i128>,
    /// The real spectrum of the Gram polynomial (n/2).
    real: Vec<strict_spectrum::Rx>,
    /// The complex spectrum of the cross polynomial and its scratch (n).
    slots: Vec<strict_spectrum::Slot>,
}

impl ExpandWorkspace {
    /// Workspace for degree 2^logn; None, before any allocation, unless
    /// logn is 9 or 10.
    pub fn new(logn: usize) -> Option<Self> {
        if logn != 9 && logn != 10 {
            return None;
        }
        let n = 1 << logn;
        Some(Self {
            logn,
            transforms: vec![0; 4 * n],
            scratch: vec![0; n],
            public: vec![0; n],
            secret: vec![0; 3 * n],
            coefficients: vec![0; n / 2 + n],
            words: vec![0; n / 2 + 2 * n],
            real: vec![[0; 3]; n / 2],
            slots: vec![[0; 2]; n],
        })
    }

    /// Set every word to zero by plain assignment. This does not guarantee
    /// erasure of temporary copies. The compiler may omit stores if the
    /// workspace is never read again.
    pub fn clear(&mut self) {
        clear_words(&mut self.transforms, 0);
        clear_words(&mut self.scratch, 0);
        clear_words(&mut self.public, 0);
        clear_words(&mut self.secret, 0);
        clear_words(&mut self.coefficients, 0);
        clear_words(&mut self.words, 0);
        clear_words(&mut self.real, [0; 3]);
        clear_words(&mut self.slots, [0; 2]);
    }
}

fn clear_words<T: Copy>(x: &mut [T], zero: T) {
    let mut i = 0;
    while i < x.len() {
        x[i] = zero;
        i += 1;
    }
}

/// Length of the expanded key of degree 2^logn; None unless logn is 9 or
/// 10.
pub fn expanded_key_size(logn: usize) -> Option<usize> {
    if logn != 9 && logn != 10 {
        return None;
    }
    Some(crate::expanded_key_len(logn))
}

/// Expand an encoded private key with 64 fractional bits into
/// `out[..expanded_key_size(logn)]`, with the caller workspace `work`, as
/// the C `falcon_prepare_q64_tmp`: the Gram polynomial through the real
/// self-adjoint FFT with corrected constant products, the cross polynomial
/// through the complex Q64 FFT, the root components with the Newton
/// reciprocal, then the tree. The public key `h = g/f mod q` is computed
/// from the private key. As in the C library and the published
/// implementations, the stored hash of the public key is copied without
/// being recomputed. If the arguments are rejected (wrong header or length, `out` shorter
/// than the expanded key, a workspace of another degree), `out` is not
/// written; if a check fails after that, the expanded-key bytes of `out`
/// are zeroed. Bytes beyond the expanded key are never written. Returns
/// true if the key was written.
pub fn prepare_key_q64_into(raw: &[u8], out: &mut [u8], work: &mut ExpandWorkspace) -> bool {
    let head = match raw.first() {
        Some(h) => *h,
        None => return false,
    };
    // Header 0x50 + logn (FN-DSA signing key), logn 9 or 10.
    let (n, logn, bits) = match head {
        89 => (512usize, 9usize, 6u32),
        90 => (1024, 10, 5),
        _ => return false,
    };
    let field = n * bits as usize / 8;
    let size = crate::expanded_key_len(logn);
    if raw.len() != 1 + 2 * field + n + 64 || out.len() < size || work.logn != logn {
        return false;
    }
    let key = &mut out[..size];
    let written = expand_into(raw, key, logn, bits, &mut work.transforms, &mut work.scratch, &mut work.public,
                              &mut work.secret, &mut work.coefficients, &mut work.words, &mut work.real,
                              &mut work.slots);
    if !written {
        clear_words(key, 0);
    }
    written
}

/// Expand an encoded private key into a new vector (a workspace is made
/// for the call and cleared afterwards). None if the key is rejected.
pub fn prepare_key_q64(raw: &[u8]) -> Option<Vec<u8>> {
    let (logn, bits) = match raw.first()? {
        89 => (9usize, 6usize),
        90 => (10, 5),
        _ => return None,
    };
    // A wrong length is rejected before anything is allocated.
    let n = 1usize << logn;
    if raw.len() != 1 + 2 * (n * bits / 8) + n + 64 {
        return None;
    }
    let mut work = ExpandWorkspace::new(logn)?;
    let mut out = vec![0; crate::expanded_key_len(logn)];
    let written = prepare_key_q64_into(raw, &mut out, &mut work);
    work.clear();
    if written {
        Some(out)
    } else {
        None
    }
}

/// The expansion after the argument checks, in the order of the C
/// `falcon_prepare_q64`: header and the 104-byte tail (stored hash of the
/// public key, then SHAKE256 of the encoded f and g, 40 bytes, as Pornin's
/// `expand_skey`), f and F, the q² transforms and checks, h, the spectrum
/// and root cells, the tree. `key` is the expanded key (its full length).
#[allow(clippy::too_many_arguments)]
fn expand_into(raw: &[u8], key: &mut [u8], logn: usize, bits: u32, transforms: &mut [u32], scratch: &mut [u32],
               public: &mut [u16], secret: &mut [i8], coefficients: &mut [i32], words: &mut [i128],
               real: &mut [strict_spectrum::Rx], slots: &mut [strict_spectrum::Slot]) -> bool {
    let n = 1 << logn;
    let field = n * bits as usize / 8;
    let size = key.len();
    key[0] = crate::KEY_TAG + logn as u8;
    key[size - 104..size - 40].copy_from_slice(&raw[1 + 2 * field + n..]);
    let tail = shake::<40>(&raw[1..1 + 2 * field]);
    key[size - 40..].copy_from_slice(&tail);

    let (f, rest) = secret.split_at_mut(n);
    let (g, big_f) = rest.split_at_mut(n);
    let big_data = &raw[1 + 2 * field..1 + 2 * field + n];
    let norm = decode_secret(&raw[1..1 + field], &raw[1 + field..1 + 2 * field], big_data, bits,
                             f, g, big_f, &mut key[1 + 2 * n..1 + 3 * n]);
    // The bytes of F are stored as read.
    key[1 + 3 * n..1 + 4 * n].copy_from_slice(big_data);
    let bad = gram_ntt::bind_lifted(f, g, big_f, transforms, public) | u32::from(norm >= 16823);
    if bad != 0 {
        return false;
    }
    write_public(public, &mut key[1..1 + 2 * n]);

    let (gram, cross) = coefficients.split_at_mut(n / 2);
    gram_ntt::gram_coefficients(transforms, scratch, gram);
    gram_ntt::cross_coefficients(transforms, cross);
    let (diagonal, rest) = words.split_at_mut(n / 2);
    let (roots, tree) = rest.split_at_mut(n);
    if strict_spectrum::evaluate(gram, cross, diagonal, roots, real, slots) != 0 {
        return false;
    }
    let leaf_start = crate::leaf_offset(n);
    write_roots(roots, &mut key[crate::root_offset(n)..leaf_start]);
    let node_start = leaf_start + crate::WORD_BYTES * n;
    let (leaves, nodes) = key[leaf_start..size - 104].split_at_mut(node_start - leaf_start);
    strict_tree::build(diagonal, leaves, nodes, tree) == 0
}

/// Unpack f and g (`bits` bits per coefficient), store f in the expanded
/// key (`f_bytes`) and read the bytes of F; returns the squared norm of
/// (f, g). A separate function, because Aeneas does not translate a loop
/// that borrows slices made in the same function.
#[allow(clippy::too_many_arguments)]
fn decode_secret(f_data: &[u8], g_data: &[u8], big_data: &[u8], bits: u32,
                 f: &mut [i8], g: &mut [i8], big_f: &mut [i8], f_bytes: &mut [u8]) -> u32 {
    let mut f_in = BitReader { next: 0, bits: 0, count: 0 };
    let mut g_in = BitReader { next: 0, bits: 0, count: 0 };
    let mut norm = 0u32;
    let mut i = 0;
    while i < f.len() {
        let fi = unpack_signed(f_data, &mut f_in, bits);
        let gi = unpack_signed(g_data, &mut g_in, bits);
        f[i] = fi;
        g[i] = gi;
        f_bytes[i] = fi as u8;
        norm += (i32::from(fi) * i32::from(fi) + i32::from(gi) * i32::from(gi)) as u32;
        big_f[i] = big_data[i] as i8;
        i += 1;
    }
    norm
}

/// h in the NTT domain, residues in [1, q] (zero stored as q), two bytes
/// each, little-endian.
fn write_public(public: &[u16], bytes: &mut [u8]) {
    let mut i = 0;
    while i < public.len() {
        let x = public[i];
        let residue = x + crate::Q as u16 * u16::from(x == 0);
        bytes[2 * i] = residue as u8;
        bytes[2 * i + 1] = (residue >> 8) as u8;
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::{prepare_key_q64, prepare_key_q64_into, ExpandWorkspace};
    use alloc::vec;

    /// Compare expansion with a pseudorandom workspace pattern to expansion
    /// with a fresh workspace.
    #[test]
    fn expansion_matches_with_prefilled_workspace() {
        let keys = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../keys");
        for (n, logn) in [(512usize, 9usize), (1024, 10)] {
            for i in [0usize, 5] {
                let raw = std::fs::read(keys.join(std::format!("case_{n}_{i:02}/key_{n}.bin"))).unwrap();
                let expected = prepare_key_q64(&raw).unwrap();
                let mut work = ExpandWorkspace::new(logn).unwrap();
                let mut state = 0x6a09_e667_f3bc_c909u64 ^ (n as u64 + i as u64);
                let mut next = || {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    state
                };
                work.transforms.iter_mut().for_each(|x| *x = next() as u32);
                work.scratch.iter_mut().for_each(|x| *x = next() as u32);
                work.public.iter_mut().for_each(|x| *x = next() as u16);
                work.secret.iter_mut().for_each(|x| *x = next() as i8);
                work.coefficients.iter_mut().for_each(|x| *x = next() as i32);
                work.words.iter_mut().for_each(|x| *x = (i128::from(next() as i64) << 64) | i128::from(next()));
                work.real.iter_mut().for_each(|x| *x = [next() as u32, next() as u32, next() as u32]);
                work.slots.iter_mut().for_each(|x| *x = [next() as i128, -(next() as i128)]);
                let mut out = vec![0xC3u8; expected.len()];
                assert!(prepare_key_q64_into(&raw, &mut out, &mut work));
                assert_eq!(out, expected, "{n} {i}");
            }
        }
    }
}

/// The root cells, `ROOT_CELL_BYTES` per word.
fn write_roots(roots: &[i128], cells: &mut [u8]) {
    let mut i = 0;
    while i < roots.len() {
        let at = crate::ROOT_CELL_BYTES * i;
        crate::write_root(&mut cells[at..at + crate::ROOT_CELL_BYTES], roots[i]);
        i += 1;
    }
}
