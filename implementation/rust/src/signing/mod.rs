//! Raw-message signing with an expanded key and 40 fresh random bytes per
//! call. Under the Falcon+ retry rule, attempt j reads a fresh salt and then
//! its sampler bytes from SHAKE256(hedged ‖ LEB128(j)) and recomputes the
//! target; a rejected candidate restarts with attempt j + 1.
mod center;
mod fixed;
#[cfg(test)]
mod stream_tests;

use crate::{mq, mq2};
use crate::{gates, Degree};
use alloc::{vec, vec::Vec};
use fixed::{correct, correct_body, from_parts, merge_body, merge_corrected, split_body, mul_root, parts, split_into, TreeWord};
// SHAKE256 comes from this crate. The Lean models take it as a parameter,
// so the extraction keeps the module opaque.
use crate::shake::Shake256;
use crate::shake::Shake256Reader;

/// Test-only: the rotation and slope tables of the traversal.
#[cfg(test)]
pub(crate) fn table_words() -> Vec<(alloc::string::String, Vec<i128>)> {
    fixed::table_words()
}

fn xof(parts: &[&[u8]]) -> Shake256Reader {
    let mut h = Shake256::default();
    for part in parts {
        h.update(part);
    }
    h.finalize_xof()
}

/// The label of signing attempt `attempt` in unsigned LEB128: seven bits per
/// byte, low group first, the high bit set on every byte but the last. It
/// fills `label[..len]` and returns `len` (at most 10). Attempts below 128
/// use the byte `attempt`, so attempt 0 reads SHAKE256(hedged ‖ 0). The C
/// signer uses the same encoding.
fn attempt_label(attempt: u64, label: &mut [u8; 10]) -> usize {
    let mut rest = attempt;
    let mut len = 0;
    while rest >= 0x80 {
        label[len] = (rest & 0x7f) as u8 | 0x80;
        rest >>= 7;
        len += 1;
    }
    label[len] = rest as u8;
    len + 1
}

/// The pseudorandom stream SHAKE256(hedged ‖ label) of attempt `attempt`, as
/// the attempt start of the C signer and of Pornin's `sign_core_expkey`: the seed, a
/// one-byte counter (the label for attempts below 128; from 128 on, the low
/// seven bits with the high bit set, followed by LEB128(attempt >> 7)). Its
/// first 40 bytes are the salt, written to `salt`; the rest feeds the
/// sampler.
fn pseudorandom_stream(hedged: &[u8; 40], attempt: u64, salt: &mut [u8]) -> Shake256Reader {
    let counter = if attempt < 0x80 { attempt as u8 } else { (attempt as u8 & 0x7f) | 0x80 };
    let mut rest = [0u8; 10];
    let len = if attempt >= 0x80 { attempt_label(attempt >> 7, &mut rest) } else { 0 };
    let mut stream = xof(&[hedged, &[counter], &rest[..len]]);
    stream.read(salt);
    stream
}

/// Preparsed material reused for different signatures with this key. Every
/// signing call recomputes the transforms of f and F, as the C signer does.
/// Use the output of [`crate::preparation::prepare_key_q64`] or its `_into` variant.
#[derive(Clone, Copy)]
pub struct SigningKey<'a> {
    degree: Degree,
    logn: usize,
    h: &'a [u8],
    f: &'a [u8],
    big_f: &'a [u8],
    root: &'a [u8],
    leaves: &'a [u8],
    nodes: &'a [u8],
    hashed_public: &'a [u8; 64],
    hashed_fg: &'a [u8; 40],
}

/// Signature length for degree 2^logn: 666 for logn = 9, 1280 for
/// logn = 10, and None for any other degree (the C size functions return 0).
pub fn signature_len(logn: usize) -> Option<usize> {
    match logn {
        9 => Some(666),
        10 => Some(1280),
        _ => None,
    }
}

/// Caller-provided working memory for signing, reused across calls: the 2n
/// tree words and six coefficient vectors of n entries (z0, z1, the target,
/// the two centers and a scratch vector). The C signer keeps the same data
/// in one 34n-byte buffer and uses the tree area for the scratch vector.
/// Rust uses two typed vectors and splits them with slice operations.
/// The signer resets both vectors by ordinary assignment.
pub struct SignWorkspace {
    words: Vec<TreeWord>,
    coefficients: Vec<i16>,
}

impl SignWorkspace {
    /// Workspace for degree 2^logn; None, before any allocation, unless
    /// logn is 9 or 10.
    pub fn new(logn: usize) -> Option<Self> {
        if logn != 9 && logn != 10 {
            return None;
        }
        let n = 1 << logn;
        Some(Self { words: vec![TreeWord::default(); 2 * n], coefficients: vec![0; 6 * n] })
    }
}

/// The buffers of one signing call, split from the workspace and the output:
/// the salt is written in place in the signature.
struct AttemptBuffers<'b> {
    salt: &'b mut [u8],
    z0: &'b mut [i16],
    z1: &'b mut [i16],
    target: &'b mut [i16],
    cf: &'b mut [i16],
    ncf: &'b mut [i16],
    scratch: &'b mut [i16],
    words: &'b mut [TreeWord],
}

/// Plain assignment, as in `clear_coefficients`, `clear_words` and
/// `Shake256Reader::clear`. Reads of `x` now return zero. The compiler may
/// omit stores if the memory is never read again, and copies on the stack or
/// in registers may remain. The C signer uses `q64_erase`.
fn clear_bytes(x: &mut [u8]) {
    let mut i = 0;
    while i < x.len() {
        x[i] = 0;
        i += 1;
    }
}

fn clear_coefficients(x: &mut [i16]) {
    let mut i = 0;
    while i < x.len() {
        x[i] = 0;
        i += 1;
    }
}

fn clear_words(x: &mut [TreeWord]) {
    let mut i = 0;
    while i < x.len() {
        x[i] = TreeWord::default();
        i += 1;
    }
}

/// One-shot entry when the caller does not retain a decoded signing key.
pub fn sign_prepared(
    bytes: &[u8],
    ctx: &[u8],
    message: &[u8],
    entropy: &[u8; 40],
) -> Option<Vec<u8>> {
    SigningKey::from_prepared(bytes)?.sign(ctx, message, entropy)
}

impl<'a> SigningKey<'a> {
    /// Borrow a key from a trusted [`crate::preparation`] call. Checks the header,
    /// length, public transform entries and leaf words against their bounds.
    /// Returns `None` on failure. Other fields are assumed consistent.
    pub fn from_prepared(bytes: &'a [u8]) -> Option<Self> {
        let header = *bytes.first()?;
        let (degree, logn) = match header & 15 {
            9 => (Degree::N512, 9),
            10 => (Degree::N1024, 10),
            _ => return None,
        };
        if header & 0xf0 != crate::KEY_TAG {
            return None;
        }
        let n = 1 << logn;
        let word_bytes = crate::WORD_BYTES;
        let num_nodes = (logn - 1) * n / 4;
        if bytes.len() != crate::expanded_key_len(logn) {
            return None;
        }
        let (keys, tail) = bytes[1..].split_at(4 * n);
        let (roots, tail) = tail.split_at(crate::ROOT_CELL_BYTES * n);
        let (leaf_words, tail) = tail.split_at(word_bytes * n);
        let (inner, hashes) = tail.split_at(word_bytes * num_nodes);
        let h = &keys[..2 * n];
        let f = &keys[2 * n..3 * n];
        let big_f = &keys[3 * n..];
        if !valid_entries(degree, h, leaf_words) {
            return None;
        }
        Some(Self {
            degree,
            logn,
            h,
            f,
            big_f,
            root: roots,
            leaves: leaf_words,
            nodes: inner,
            hashed_public: hashes[..64].try_into().ok()?,
            hashed_fg: hashes[64..].try_into().ok()?,
        })
    }

    /// Produce the fixed-size signature for a raw message and context, with
    /// a new workspace and output vector (`sign_into` reuses them).
    pub fn sign(&self, ctx: &[u8], message: &[u8], entropy: &[u8; 40]) -> Option<Vec<u8>> {
        let mut work = SignWorkspace::new(self.logn)?;
        let mut out = vec![0; signature_len(self.logn)?];
        self.sign_into(ctx, message, entropy, &mut out, &mut work)?;
        Some(out)
    }

    /// Sign into `out` with the caller's workspace, as the C
    /// `falcon_sign_tmp`. Returns the signature length. If the arguments are
    /// rejected (`out` shorter than the signature, a workspace of another
    /// degree, a context longer than 255 bytes), `out` is not written; if
    /// signing fails after that, the signature bytes of `out` are zeroed.
    /// Bytes beyond the signature length are never written.
    pub fn sign_into(&self, ctx: &[u8], message: &[u8], entropy: &[u8; 40], out: &mut [u8],
                     work: &mut SignWorkspace) -> Option<usize> {
        self.sign_in_domain(ctx, message, entropy, b"FNDSAZAC", 0, out, work)
    }

    /// Signing from attempt `first` (0 for `sign_into`). The attempt index is
    /// a checked 64-bit counter: after attempt 2^64-1 there is no next index,
    /// so that attempt fails even with an accepted candidate.
    #[allow(clippy::too_many_arguments)]
    fn sign_in_domain(
        &self,
        ctx: &[u8],
        msg: &[u8],
        seed: &[u8],
        domain: &[u8; 8],
        first: u64,
        out: &mut [u8],
        work: &mut SignWorkspace,
    ) -> Option<usize> {
        let n = 1 << self.logn;
        let len = signature_len(self.logn)?;
        if out.len() < len || work.words.len() != 2 * n || work.coefficients.len() != 6 * n || ctx.len() > 255 {
            return None;
        }
        let mut mu = [0; 64];
        xof(&[&self.hashed_public[..], &[0, ctx.len() as u8], ctx, msg]).read(&mut mu);
        let mut hedged = [0; 40];
        xof(&[domain, &self.hashed_fg[..], &mu, seed]).read(&mut hedged);
        let written = self.sign_buffers(&mu, &hedged, first, &mut out[..len], &mut work.coefficients,
                                        &mut work.words);
        clear_bytes(&mut hedged);
        clear_coefficients(&mut work.coefficients);
        clear_words(&mut work.words);
        if written {
            Some(len)
        } else {
            clear_bytes(&mut out[..len]);
            None
        }
    }

    /// The attempts and the encoding: splits the signature (header, salt,
    /// encoding) and the workspace; true if the signature was written.
    fn sign_buffers(&self, mu: &[u8; 64], hedged: &[u8; 40], first: u64, signature: &mut [u8],
                    coefficients: &mut [i16], words: &mut [TreeWord]) -> bool {
        let n = 1 << self.logn;
        let (head, rest) = signature.split_at_mut(1);
        let (salt, body) = rest.split_at_mut(40);
        let (z0, rest) = coefficients.split_at_mut(n);
        let (z1, rest) = rest.split_at_mut(n);
        let (target, rest) = rest.split_at_mut(n);
        let (cf, rest) = rest.split_at_mut(n);
        let (ncf, scratch) = rest.split_at_mut(n);
        let mut b = AttemptBuffers { salt, z0, z1, target, cf, ncf, scratch, words };
        if attempt_loop(*self, mu, hedged, first, &mut b) {
            head[0] = 0x30 + self.logn as u8;
            encode(b.z1, body).is_some()
        } else {
            false
        }
    }

    /// Sample the two coefficients of a leaf. `j` is the public
    /// bit-reversed position of the leaf in `z`; the cursor counts the
    /// leaves. With `zero` the leaf input is the zero polynomial.
    #[inline(always)]
    fn leaf(&self, st: &mut WalkState<'_>, zero: bool, j: usize, t: &mut [TreeWord]) {
        let n = st.z.len();
        st.cursor -= 1;
        let at = crate::WORD_BYTES * (st.cursor + if st.right_tree { n / 2 } else { 0 });
        let isigma = u64::from_le_bytes(self.leaves[at..at + 8].try_into().unwrap());
        let second = j + n / 2;
        let (i0, c0, bad0) = leaf_mu(t[0], st.z[j], zero);
        let (i1, c1, bad1) = leaf_mu(t[1], st.z[second], zero);
        st.bad_center |= bad0 | bad1;
        let offsets = st.group.draw(isigma, [c0, c1], (!st.cursor) & crate::direct_group::PAIR_MASK, st.stream);
        st.z[j] = (i0 + offsets[0]) as i16;
        st.z[second] = (i1 + offsets[1]) as i16;
        // The residual keeps the fraction of the center; its integer part is
        // minus the offset, as in the C signer.
        t[0] = from_parts(c0, offsets[0].wrapping_neg());
        t[1] = from_parts(c1, offsets[1].wrapping_neg());
    }

    /// The multipliers of node `node` at level `level` of the right or left
    /// tree, in their stored order.
    #[inline(always)]
    fn node_multipliers(&self, right_tree: bool, node: usize, level: usize) -> &[u8] {
        let n = 1 << self.logn;
        let half = 1 << (level - 1);
        let depth = self.logn - level;
        let pos = if right_tree {
            (1 << depth) - 1 - node
        } else {
            node
        };
        let start = depth * (n / 4) + pos * (half / 2);
        &self.nodes[crate::WORD_BYTES * start..crate::WORD_BYTES * (start + half / 2)]
    }

    /// Node `node` at level `level` (2^level words in `t`). The first path of
    /// the right tree starts at the zero polynomial; the leftmost path of the
    /// left tree needs no merged output.
    fn walk(&self, st: &mut WalkState<'_>, level: usize, node: usize, t: &mut [TreeWord], work: &mut [TreeWord]) {
        let path_depth = self.logn - level;
        let zero = st.right_tree && node == (1 << path_depth) - 1;
        let need_output = st.right_tree || node != 0;
        if level == 2 {
            self.walk_bottom(st, node, t, work);
            return;
        }
        let half = 1 << (level - 1);
        let (left, right) = work.split_at_mut(half);
        // On the zero path the split children are zero at every Q32.64
        // rounding step.
        if zero {
            left.fill(TreeWord::default());
        } else {
            split_into(t, left, right);
        }
        // After the split, t can be reused as child workspace. The correction
        // remains in its first half while the left child works in its second.
        let (correction, child_work) = t.split_at_mut(half);
        self.walk(st, level - 1, 2 * node + 1, right, child_work);
        correct(correction, right, self.node_multipliers(st.right_tree, node, level));
        adjust_branch(left, correction, st.right_tree);
        self.walk(st, level - 1, 2 * node, left, child_work);
        if need_output {
            merge_corrected(t, left, right, st.right_tree);
        }
    }

    /// A node of four words. Both children are leaves and are sampled
    /// directly, right before left as in `walk`.
    fn walk_bottom(&self, st: &mut WalkState<'_>, node: usize, t: &mut [TreeWord], work: &mut [TreeWord]) {
        let level = 2;
        let n = st.z.len();
        let path_depth = self.logn - level;
        let zero = st.right_tree && node == (1 << path_depth) - 1;
        let need_output = st.right_tree || node != 0;
        // The node position is public: reverse its logn-2 bits.
        let base = reverse_low_bits(node, self.logn - 2);
        let (left, rest) = work.split_at_mut(2);
        let right = &mut rest[..2];
        if zero {
            left.fill(TreeWord::default());
        } else {
            split_body(t, left, right);
        }
        self.leaf(st, zero, base + n / 4, right);
        let correction = &mut t[..2];
        correct_body(correction, right, self.node_multipliers(st.right_tree, node, level));
        adjust_branch(left, correction, st.right_tree);
        self.leaf(st, false, base, left);
        if need_output {
            merge_body(t, left, right, st.right_tree);
        }
    }
}

/// Every public-key entry of `h` lies in [1, q] and every leaf word in
/// [V-, V+]. A separate function, because Aeneas does not translate a loop
/// that borrows slices made in the same function.
fn valid_entries(degree: Degree, h: &[u8], leaf_words: &[u8]) -> bool {
    // As in C: v in [1, q] is v - 1 < q and w in [V-, V+] is
    // w - V- <= V+ - V-, unsigned.
    let (lo, hi) = degree.isigma_bounds();
    let span = hi - lo;
    let word_bytes = crate::WORD_BYTES;
    let mut bad = false;
    for i in 0..h.len() / 2 {
        let v = u32::from(h[2 * i]) | (u32::from(h[2 * i + 1]) << 8);
        let leaf = u64::from_le_bytes(leaf_words[word_bytes * i..word_bytes * (i + 1)].try_into().unwrap());
        bad |= (v.wrapping_sub(1) >= crate::Q) | (leaf.wrapping_sub(lo) > span);
    }
    !bad
}

/// Signing attempts from `first` until one is accepted (true) or an
/// attempt fails or the attempt index has no successor (false), as the loop
/// of the C `sign_from`. An explicit loop, so that the stack does not grow
/// with the number of rejected attempts. The key is taken by value (a copy
/// of the borrowed views) and borrowed anew in each iteration: Aeneas does
/// not join loop states that hold a shared loan of a value containing
/// borrows, as `key: &SigningKey` would.
fn attempt_loop(key: SigningKey<'_>, mu: &[u8; 64], hedged: &[u8; 40], first: u64,
                b: &mut AttemptBuffers<'_>) -> bool {
    let mut attempt = first;
    loop {
        match sample_attempt(&key, mu, hedged, attempt, b) {
            None => break false,
            Some(accepted) => match attempt.checked_add(1) {
                None => break false,
                Some(next) => {
                    if accepted {
                        break true;
                    }
                    attempt = next;
                }
            },
        }
    }
}

/// The low `count` bits of `x`, reversed.
fn reverse_low_bits(x: usize, count: usize) -> usize {
    let mut r = 0;
    let mut b = 0;
    while b < count {
        r = (r << 1) | ((x >> b) & 1);
        b += 1;
    }
    r
}

/// The state of a walk, as the C `walk_state`: the coordinates it samples,
/// the sampler stream, the leaf block, the leaf cursor, the tree side and
/// the center range flag.
struct WalkState<'a> {
    z: &'a mut [i16],
    stream: &'a mut Shake256Reader,
    group: &'a mut LeafGroup,
    cursor: usize,
    right_tree: bool,
    bad_center: bool,
}

fn sample_pair(
    key: &SigningKey<'_>,
    z0: &mut [i16],
    z1: &mut [i16],
    buffers: &mut [TreeWord],
    rng: &mut Shake256Reader,
) -> Option<()> {
    let n = z0.len();
    let (tree, work) = buffers.split_at_mut(n);
    let mut group = LeafGroup::new(key.logn);
    // The right walk produces z1; the left walk then produces z0.
    let mut right = WalkState { z: z1, stream: rng, group: &mut group, cursor: n / 2, right_tree: true, bad_center: false };
    key.walk(&mut right, key.logn, 0, tree, work);
    let bad_center = right.bad_center;
    mul_root(tree, key.root);
    let mut left = WalkState { z: z0, stream: rng, group: &mut group, cursor: n / 2, right_tree: false, bad_center };
    key.walk(&mut left, key.logn, 0, tree, work);
    if left.bad_center {
        None
    } else {
        Some(())
    }
}

/// Add or subtract the correction, keeping the low 96 bits (`fixed::add`, `fixed::sub`).
#[inline]
fn adjust_branch(left: &mut [TreeWord], correction: &[TreeWord], subtract: bool) {
    for i in 0..left.len().min(correction.len()) {
        left[i] = if subtract {
            fixed::sub(left[i], correction[i])
        } else {
            fixed::add(left[i], correction[i])
        };
    }
}

// A refill decodes all prefixes. Only the shared variant needs a counter.
struct LeafGroup {
    bytes: [u8; crate::direct_group::BLOCK_BYTES],
    cells: [u32; crate::direct_group::BLOCK_DRAWS],
    #[cfg(not(feature = "independent80"))]
    used: u32,
    logn: usize,
}

impl LeafGroup {
    fn new(logn: usize) -> Self {
        Self {
            bytes: [0; crate::direct_group::BLOCK_BYTES],
            cells: [0; crate::direct_group::BLOCK_DRAWS],
            #[cfg(not(feature = "independent80"))]
            used: 0,
            logn,
        }
    }

    fn draw(&mut self, isigma: u64, mu: [u64; 2], slot: usize,
            rng: &mut Shake256Reader) -> [i32; 2] {
        if slot == 0 {
            rng.read(&mut self.bytes);
            crate::direct_group::decode_block(&self.bytes, self.logn, &mut self.cells);
            #[cfg(not(feature = "independent80"))]
            { self.used = 0; }
        }
        crate::direct_group::draw_pair(
            isigma, mu, slot, &self.bytes, &self.cells,
            #[cfg(not(feature = "independent80"))]
            &mut self.used,
        )
    }
}

/// The Gaussian center mu of a leaf coordinate: its integer part (0 if out of range),
/// its Q64 fraction and the range flag. With `zero` the tree value is 0.
#[inline]
fn leaf_mu(value: TreeWord, residue: i16, zero: bool) -> (i32, u64, bool) {
    let (fraction, floor) = parts(center::mu_word(value, residue, zero));
    let (integer, invalid) = center::checked_integer(floor);
    (integer, fraction, invalid)
}

/// Target coefficients from 16-bit little-endian words of the SHAKE stream,
/// read in 136-byte blocks; words of at least 5q are skipped, as in the C
/// `hash_to_point`.
fn hash_to_point(mut reader: Shake256Reader, target: &mut [i16]) {
    let mut block = [0u8; 136];
    let mut j = block.len();
    let mut i = 0;
    while i < target.len() {
        if j == block.len() {
            reader.read(&mut block);
            j = 0;
        }
        let mut w = u32::from(block[j]) | (u32::from(block[j + 1]) << 8);
        j += 2;
        if w < 5 * crate::Q {
            while w >= crate::Q {
                w -= crate::Q;
            }
            target[i] = w as i16;
            i += 1;
        }
    }
}

/// Centered coefficients of the product of the target with a small key
/// polynomial (negated if requested), transformed modulo q in this call.
fn signing_centers(target: &[i16], key: &[u8], negate: bool, c: &mut [i16]) {
    mq::small_to_int(key, c);
    if negate {
        mq::neg(c);
    }
    mq::int_to_ntt(c);
    mq::mul_ntt(c, target);
    mq::ntt_to_int(c);
    mq::int_to_signed(c);
}

/// Largest coefficient magnitude of the signature encoding.
const B_INF: u32 = 840;

/// Magnitude of a coefficient and its sign bit, as in the C `comp_encode`.
#[inline(always)]
fn magnitude_sign(value: i16) -> (u32, u32) {
    let x = i32::from(value);
    let sw = (x >> 16) as u32;
    (((x as u32) ^ sw).wrapping_sub(sw), sw & 1)
}

/// The compressed encoding of `values` into `out`, zero-padded, with the
/// result of the C `comp_encode`: it fails if a coefficient exceeds B_INF in
/// magnitude or the encoding does not fit. The checks come before and after
/// the encoding loop, without early returns inside it; `j` counts the bytes
/// of the encoding, including those that do not fit.
fn encode(values: &[i16], out: &mut [u8]) -> Option<()> {
    let mut in_range = true;
    for &value in values {
        in_range &= magnitude_sign(value).0 <= B_INF;
    }
    if !in_range {
        return None;
    }
    let mut acc = 0u32;
    let mut acc_len = 0u32;
    let mut j = 0;
    for &value in values {
        let (w, sign) = magnitude_sign(value);
        acc |= (sign | ((w & 0x7f) << 1)) << acc_len;
        acc_len += 8;
        let wh = w >> 7;
        acc |= 1 << (acc_len + wh);
        acc_len += wh + 1;
        while acc_len >= 8 {
            if j < out.len() {
                out[j] = acc as u8;
            }
            j += 1;
            acc >>= 8;
            acc_len -= 8;
        }
    }
    if acc_len > 0 {
        if j < out.len() {
            out[j] = acc as u8;
        }
        j += 1;
    }
    if j > out.len() {
        return None;
    }
    while j < out.len() {
        out[j] = 0;
        j += 1;
    }
    Some(())
}

#[cfg(test)]
mod encoder_tests {
    use super::encode;
    use alloc::vec;

    #[test]
    fn encoding_checks_exact_capacity() {
        for (degree, digit_limit, capacity) in [(512, 392, 625), (1024, 696, 1239)] {
            let mut values = vec![0; degree];
            values[..digit_limit].fill(128);
            let mut exact = vec![0xa5; capacity];
            assert_eq!(encode(&values, &mut exact), Some(()));
            let mut short = vec![0xa5; capacity - 1];
            assert_eq!(encode(&values, &mut short), None);
        }
    }

    #[test]
    fn encoding_rejects_out_of_range_coefficients() {
        for value in [841, -841, i16::MIN] {
            let mut out = [0xa5; 8];
            assert_eq!(encode(&[0, value], &mut out), None);
        }
    }
}

/// Replace the sampled `z` by the transform modulo q' of (z - c/q) times a
/// small key polynomial. The centered target product `c` is converted in
/// place (as Pornin's cf and ncF; it is not read again in this attempt), and
/// `t` receives the key transform.
fn reduced_difference(z: &mut [i16], c: &mut [i16], key: &[u8], t: &mut [i16]) {
    mq2::signed_to_int(c);
    mq2::mulconst(c, 3);
    mq2::signed_to_int(z);
    mq2::sub_poly(z, c);
    mq2::int_to_ntt(z);
    mq2::small_to_int(key, t);
    mq2::int_to_ntt(t);
    mq2::mul_ntt(z, t);
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn reconstruct_candidate(
    degree: Degree,
    public: &[u8],
    f: &[u8],
    big_f: &[u8],
    target: &[i16],
    cf: &mut [i16],
    ncf: &mut [i16],
    z0: &mut [i16],
    z1: &mut [i16],
    t: &mut [i16],
) -> bool {
    // Both moduli fit in 16 bits. Reuse the sampled vectors for the
    // residues and then for the two centered signature vectors.
    reduced_difference(z0, ncf, f, t);
    reduced_difference(z1, cf, big_f, t);
    mq2::add_poly(z1, z0);
    mq2::ntt_to_int(z1);
    mq2::int_to_signed(z1);
    z0.copy_from_slice(z1);
    mq::signed_to_int(z0);
    mq::int_to_ntt(z0);
    // The expanded key stores the public transform in [1, q].
    for (i, b) in public.chunks_exact(2).enumerate() {
        t[i] = u16::from_le_bytes([b[0], b[1]]) as i16;
    }
    mq::mul_ntt(z0, t);
    mq::sub_poly(z0, target);
    mq::ntt_to_int(z0);
    mq::int_to_signed(z0);
    gates::candidate_accepted(degree, z0, z1)
}

/// Signing attempt `attempt`: the salt and the sampler bytes come from the
/// pseudorandom stream SHAKE256(hedged ‖ LEB128(attempt)); the target and both centers are
/// recomputed from that salt. The attempt writes its salt to `b.salt`.
/// At the end of the attempt, `sampler.clear()` resets the SHAKE reader
/// by ordinary assignment.
fn sample_attempt(
    key: &SigningKey<'_>, mu: &[u8; 64], hedged: &[u8; 40], attempt: u64, b: &mut AttemptBuffers<'_>,
) -> Option<bool> {
    let mut sampler = pseudorandom_stream(hedged, attempt, b.salt);
    hash_to_point(xof(&[&b.salt[..], &mu[..]]), b.target);
    mq::ext_to_int(b.target);
    mq::int_to_ntt(b.target);
    signing_centers(b.target, key.big_f, true, b.ncf);
    signing_centers(b.target, key.f, false, b.cf);
    let result = sample_candidate(key, b, &mut sampler);
    sampler.clear();
    result
}

// A signing attempt on the target and centers of `b` with the sampler
// stream `sampler`.
#[inline(always)]
fn sample_candidate(key: &SigningKey<'_>, b: &mut AttemptBuffers<'_>, sampler: &mut Shake256Reader) -> Option<bool> {
    b.z0.copy_from_slice(b.ncf);
    b.z1.copy_from_slice(b.cf);
    match sample_pair(key, b.z0, b.z1, b.words, sampler) {
        None => None,
        Some(()) => Some(reconstruct_candidate(
            key.degree, key.h, key.f, key.big_f, b.target, b.cf, b.ncf, b.z0, b.z1, b.scratch,
        )),
    }
}

#[cfg(test)]
mod attempt_tests {
    use super::{attempt_label, sample_attempt, signature_len, AttemptBuffers, SignWorkspace, SigningKey, xof};
    use alloc::{vec, vec::Vec};

    // The expanded key of the C self-test for Falcon-512 key 0.
    fn key_bytes() -> Vec<u8> {
        let raw = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../keys/case_512_00/key_512.bin"));
        crate::preparation::prepare_key_q64(raw).unwrap()
    }

    const ENTROPY: &[u8; 40] = b"attempt-index test entropy, 40 bytes...\0";

    // Result of attempt `attempt` for message counter m, and its salt.
    fn attempt_result(key: &SigningKey<'_>, m: u32, attempt: u64) -> (Option<bool>, [u8; 40]) {
        let n = 1 << key.logn;
        let msg = m.to_le_bytes();
        let mut mu = [0; 64];
        xof(&[&key.hashed_public[..], &[0, 0], &msg]).read(&mut mu);
        let mut hedged = [0; 40];
        xof(&[b"FNDSAZAC", &key.hashed_fg[..], &mu, ENTROPY]).read(&mut hedged);
        let mut work = SignWorkspace::new(key.logn).unwrap();
        let mut salt = [0; 40];
        let (z0, rest) = work.coefficients.split_at_mut(n);
        let (z1, rest) = rest.split_at_mut(n);
        let (target, rest) = rest.split_at_mut(n);
        let (cf, rest) = rest.split_at_mut(n);
        let (ncf, scratch) = rest.split_at_mut(n);
        let mut b = AttemptBuffers { salt: &mut salt, z0, z1, target, cf, ncf, scratch, words: &mut work.words };
        let r = sample_attempt(key, &mu, &hedged, attempt, &mut b);
        (r, salt)
    }

    // Signing from attempt `first` with a fresh workspace and an output
    // buffer that starts as 0x5a bytes.
    fn sign_from(key: &SigningKey<'_>, m: u32, first: u64) -> (Option<usize>, Vec<u8>) {
        let mut work = SignWorkspace::new(key.logn).unwrap();
        let mut out = vec![0x5a; signature_len(key.logn).unwrap() + 8];
        let r = key.sign_in_domain(&[], &m.to_le_bytes(), ENTROPY, b"FNDSAZAC", first, &mut out, &mut work);
        (r, out)
    }

    fn find_message_for_attempt_result(key: &SigningKey<'_>, attempt: u64, want: bool) -> u32 {
        (0..200_000).find(|&m| attempt_result(key, m, attempt).0 == Some(want)).unwrap()
    }

    #[test]
    fn attempts_127_and_128_read_one_and_two_byte_labels() {
        let bytes = key_bytes();
        let key = SigningKey::from_prepared(&bytes).unwrap();
        let msg = 7u32.to_le_bytes();
        let mut mu = [0; 64];
        xof(&[&key.hashed_public[..], &[0, 0], &msg]).read(&mut mu);
        let mut hedged = [0; 40];
        xof(&[b"FNDSAZAC", &key.hashed_fg[..], &mu, ENTROPY]).read(&mut hedged);
        for (attempt, label) in [(127u64, &[0x7fu8][..]), (128, &[0x80, 0x01][..])] {
            let (_, salt) = attempt_result(&key, 7, attempt);
            let mut expected = [0; 40];
            xof(&[&hedged, label]).read(&mut expected);
            assert_eq!(salt, expected, "attempt {attempt}");
        }
    }

    #[test]
    fn the_last_attempt_index_fails_and_never_wraps() {
        let bytes = key_bytes();
        let key = SigningKey::from_prepared(&bytes).unwrap();
        let last = u64::MAX;
        let mut label = [0; 10];
        assert_eq!(attempt_label(last, &mut label), 10);
        // Accepted at 2^64-2: a signature with that attempt's salt.
        let len = signature_len(key.logn).unwrap();
        let m = find_message_for_attempt_result(&key, last - 1, true);
        let (_, salt) = attempt_result(&key, m, last - 1);
        let (r, sig) = sign_from(&key, m, last - 1);
        assert_eq!(r, Some(len));
        assert_eq!(&sig[1..41], &salt);
        assert!(sig[len..].iter().all(|&x| x == 0x5a));
        // Rejected at 2^64-2: attempt 2^64-1 fails and the signature bytes are zeroed.
        let m = find_message_for_attempt_result(&key, last - 1, false);
        let (r, sig) = sign_from(&key, m, last - 1);
        assert!(r.is_none() && sig[..len].iter().all(|&x| x == 0) && sig[len..].iter().all(|&x| x == 0x5a));
        // Accepted or rejected at 2^64-1: the call fails; from attempt 0 it succeeds.
        for want in [true, false] {
            let m = find_message_for_attempt_result(&key, last, want);
            let (r, sig) = sign_from(&key, m, last);
            assert!(r.is_none() && sig[..len].iter().all(|&x| x == 0));
            assert_eq!(sign_from(&key, m, 0).0, Some(len));
        }
        // Rejected arguments leave the output unwritten.
        let mut work = SignWorkspace::new(key.logn).unwrap();
        let mut short = vec![0x5a; len - 1];
        assert!(key.sign_into(&[], b"m", ENTROPY, &mut short, &mut work).is_none());
        assert!(short.iter().all(|&x| x == 0x5a));
        let mut other = SignWorkspace::new(10).unwrap();
        let mut out = vec![0x5a; len];
        assert!(key.sign_into(&[], b"m", ENTROPY, &mut out, &mut other).is_none());
        assert!(out.iter().all(|&x| x == 0x5a));
        // A reused workspace gives the signature of a fresh one.
        let first = key.sign(&[], b"m", ENTROPY).unwrap();
        assert_eq!(key.sign_into(&[], b"m", ENTROPY, &mut out, &mut work), Some(len));
        assert_eq!(out, first);
        assert_eq!(key.sign_into(&[], b"m", ENTROPY, &mut out, &mut work), Some(len));
        assert_eq!(out, first);
    }

    #[test]
    fn only_degrees_512_and_1024_are_supported() {
        assert_eq!(signature_len(9), Some(666));
        assert_eq!(signature_len(10), Some(1280));
        for logn in [0, 1, 8, 11, 64, usize::MAX] {
            assert_eq!(signature_len(logn), None);
            assert!(SignWorkspace::new(logn).is_none());
        }
        for logn in [9, 10] {
            let w = SignWorkspace::new(logn).unwrap();
            assert_eq!((w.words.len(), w.coefficients.len()), (2 << logn, 6 << logn));
        }
    }
}
