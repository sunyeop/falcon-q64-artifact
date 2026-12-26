#![no_std]
#![forbid(unsafe_code)]

//! Fixed-point Falcon signing. SamplerZAC shares seven reserve words among 128 draws
//! by default. `independent80` gives each draw 80 bits with the same expanded keys.
//! The crate uses `alloc` for workspaces and owned output buffers.

extern crate alloc;

mod direct_group;
pub mod gates;
mod mq;
mod mq2;
pub mod preparation;
mod scalar;
pub mod shake;
pub mod signing;
#[cfg(test)]
mod table_dump;
pub use scalar::*;

/// The Falcon modulus q.
pub(crate) const Q: u32 = 12289;

/// Serialized expanded key for degree n = 2^logn: `KEY_TAG` plus logn
/// (1 byte), h in NTT form (2n), f and F (n + n), the root components real
/// parts first (`ROOT_CELL_BYTES * n`), the leaf isigma words
/// (`WORD_BYTES * n`), the internal node multipliers
/// (`WORD_BYTES * (logn-1) * n/4`), and the public-key hash and secret seed
/// (64 + 40). A root component is a signed Q16.64 cell: the low 80 bits of
/// its two's complement Q64 word, little-endian. The C library defines the
/// same layout in prepare.h.
pub(crate) const KEY_TAG: u8 = 0x70;
pub(crate) const WORD_BYTES: usize = 8;
pub(crate) const ROOT_CELL_BYTES: usize = 10;
/// Expansion accepts signed 80-bit root words in `-2^79 <= x < 2^79`.
pub(crate) const ROOT_LIMIT: i128 = 1 << (8 * ROOT_CELL_BYTES - 1);

pub(crate) fn root_offset(n: usize) -> usize {
    1 + 4 * n
}

pub(crate) fn leaf_offset(n: usize) -> usize {
    root_offset(n) + ROOT_CELL_BYTES * n
}

pub(crate) fn expanded_key_len(logn: usize) -> usize {
    let n = 1 << logn;
    leaf_offset(n) + WORD_BYTES * (n + (logn - 1) * (n / 4)) + 104
}

/// Store the low `ROOT_CELL_BYTES` bytes of a root word, little-endian.
pub(crate) fn write_root(cell: &mut [u8], x: i128) {
    cell[..ROOT_CELL_BYTES].copy_from_slice(&x.to_le_bytes()[..ROOT_CELL_BYTES]);
}

/// Read a root cell as a sign-extended word.
pub(crate) fn read_root(cell: &[u8]) -> i128 {
    let mut bytes = [0; 16];
    bytes[..ROOT_CELL_BYTES].copy_from_slice(&cell[..ROOT_CELL_BYTES]);
    let unused = 128 - 8 * ROOT_CELL_BYTES as u32;
    (i128::from_le_bytes(bytes) << unused) >> unused
}

/// The all-ones word when `bit` is set and zero otherwise.
/// `select_unpredictable` is a compiler hint. Instruction selection depends
/// on the target and compiler.
#[inline(always)]
pub(crate) fn select_mask(bit: bool) -> u64 {
    core::hint::select_unpredictable(bit, u64::MAX, 0)
}
