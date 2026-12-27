/-
Storage of the expanded key: word storage and the expanded-key layout.

Paper:
  primitive.tex §`app:expanded-key-layout` (tag + log2 n, root cells of ten bytes at 1 + 4n + 10j,
    leaves at b_L = 1 + 14n, internal words at b_I = b_L + w n, slot b_I + w (d (n/4) + p (m/2) + j),
    little-endian, low w bytes of each integer);
  preparation.tex (serialized sizes);
  implementation.tex (Q16.64 root cell, 64-bit reciprocal standard deviation, internal coefficient of 64 bits with
    63 fractional bits);
  online.tex (reader: sign extension of a root cell, stored word shifted left by one).
Rust:
  lib.rs: KEY_TAG, WORD_BYTES, ROOT_CELL_BYTES, ROOT_LIMIT, root_offset, leaf_offset,
    expanded_key_len, write_root, read_root;
  preparation/mod.rs: expanded_key_size, expand_into (tag, f, F, hashes), write_public (h),
    write_roots (root cells);
  preparation/strict_tree.rs: put_word (leaf and internal slots);
  signing/mod.rs: SigningKey::from_prepared, valid_entries, the leaf read
    `u64::from_le_bytes(leaves[at..at + 8])` in `leaf`;
  signing/fixed.rs: gamma_word.

The code writes and reads one format, the compact one (`WORD_BYTES = 8`, tag `0x70`). The Spec
keeps a flag `compact : Bool` in the record and in the cell formats (`slotBytes`, `nodeCell`,
`leafCell`); every record that the code produces or accepts has `compact = true`, and `decode`
rejects every other tag.

The expanded key is modelled as an abstract record `ExpandedKey` of integers (no machine words),
`encode` writes it as a list of bytes (each byte a natural number `< 256`), and `decode` is the
partial inverse that performs the checks of `SigningKey::from_prepared`: header nibbles,
total length, `1 ≤ h_j ≤ q` and leaf words in `[V₋, V₊]` (`valid_entries`).
Root cells, internal words, `f`, `F` and the hash fields are not checked by the reader: every byte
pattern decodes to an in-range value there.

Nothing here imports the extracted code.
-/
import FalconQ64.Spec.Degree

namespace FalconQ64.Spec.Storage

open FalconQ64.Spec

/-! ### Constants (Rust `lib.rs`) -/

/-- The Falcon modulus `q`. Rust: `crate::Q`. -/
def keyQ : ℕ := 12289

/-- Rust: `KEY_TAG`. -/
def tagCompact : ℕ := 0x70

/-- The tag of the non-compact format of the generic Spec (`compact = false`); the code neither
writes nor accepts it. -/
def tagFull : ℕ := 0x80

/-- Rust: `ROOT_CELL_BYTES`. -/
def rootCellBytes : ℕ := 10

/-- Rust: `ROOT_LIMIT = 1 << (8 * ROOT_CELL_BYTES - 1)`. The expansion check
rejects `x < -2^79` or `x ≥ 2^79`. The negative endpoint is representable. -/
def rootLimit : ℤ := 2 ^ (8 * rootCellBytes - 1)

/-- Slot size `w` of leaf and internal words: 8 (compact, Rust `WORD_BYTES`) or 12
(`compact = false`, Spec only). -/
def slotBytes (compact : Bool) : ℕ := if compact then 8 else 12

/-- Format tag of a record. -/
def tagOf (compact : Bool) : ℕ := if compact then tagCompact else tagFull

/-- The public degree of `log2 n` (only 9 and 10 occur). -/
def degreeOf (logn : ℕ) : Degree := if logn = 9 then .n512 else .n1024

/-! ### Offsets and sizes -/

/-- Number of internal slots `N_node = (log2 n - 1) n / 4`. Rust: `(logn - 1) * (n / 4)` in
`expanded_key_len` (and `(logn - 1) * n / 4` in `from_prepared`, equal for `n = 2^logn ≥ 4`). -/
def numNodes (logn : ℕ) : ℕ := (logn - 1) * (2 ^ logn / 4)

/-- Rust: `root_offset(n) = 1 + 4 n`. -/
def rootOffset (n : ℕ) : ℕ := 1 + 4 * n

/-- Rust: `leaf_offset(n) = root_offset(n) + ROOT_CELL_BYTES * n` (paper `b_L = 1 + 14 n`). -/
def leafOffset (n : ℕ) : ℕ := rootOffset n + rootCellBytes * n

/-- Start of the internal words, `b_I = b_L + w n` (Rust: `node_start` in `prepare_key_q64`). -/
def nodeOffset (w n : ℕ) : ℕ := leafOffset n + w * n

/-- Start of the 64-byte public-key hash, `b_I + w N_node`. -/
def hashOffset (logn w : ℕ) : ℕ := nodeOffset w (2 ^ logn) + w * numNodes logn

/-- Rust: `expanded_key_len(logn)` is `expandedKeyLen logn WORD_BYTES`. -/
def expandedKeyLen (logn w : ℕ) : ℕ :=
  leafOffset (2 ^ logn) + w * (2 ^ logn + (logn - 1) * (2 ^ logn / 4)) + 104

/-- Slot number of the internal word written by the call of depth `d` and path `p` for its
paired frequency `j` (paper: `d (n/4) + p (m/2) + j` with `m = n / 2^(d+1)`; Rust `descend`:
`depth * quarter + path * half + j` with `half = (n/4) >> d`). -/
def nodeSlot (logn d p j : ℕ) : ℕ := d * (2 ^ logn / 4) + p * (2 ^ logn / 2 ^ (d + 2)) + j

/-! ### Little-endian bytes and two's complement -/

/-- The low `k` bytes of `x`, least significant first (Rust `to_le_bytes()[..k]`). -/
def leBytes (k x : ℕ) : List ℕ := (List.range k).map fun i => x / 256 ^ i % 256

/-- Little-endian value of a byte list (Rust `from_le_bytes`). -/
def leValue : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 256 * leValue bs

/-- The low `bits` bits of an integer as an unsigned word (two's complement). -/
def twos (bits : ℕ) (x : ℤ) : ℕ := (x % 2 ^ bits).toNat

/-- Sign extension of a `bits`-bit word. -/
def signExtend (bits w : ℕ) : ℤ := if w < 2 ^ (bits - 1) then (w : ℤ) else (w : ℤ) - 2 ^ bits

/-- Consecutive cells of `k` bytes; a trailing partial cell is dropped (Rust `chunks_exact`). -/
def cells (k : ℕ) (l : List ℕ) : List (List ℕ) :=
  (List.range (l.length / k)).map fun i => (l.drop (k * i)).take k

/-- The bytes `[o, o + len)` of `b`. -/
def segment (b : List ℕ) (o len : ℕ) : List ℕ := (b.drop o).take len

/-! ### Cell formats -/

/-- Stored public coefficient: two little-endian bytes. -/
def hCell (x : ℕ) : List ℕ := leBytes 2 x

/-- The writer stores a zero NTT coefficient of `h` as `q` (Rust `write_public`). -/
def hStored (x : ℕ) : ℕ := if x = 0 then keyQ else x

/-- Reader check of a public coefficient (Rust `valid_entries`: `(v > 0) & (v <= Q)`). -/
def hValid (cell : List ℕ) : Bool := decide (leValue cell ≠ 0) && decide (leValue cell ≤ keyQ)

/-- Root cell: the low 80 bits of the two's complement word, little-endian (Rust `write_root`). -/
def rootCell (x : ℤ) : List ℕ := leBytes rootCellBytes (twos (8 * rootCellBytes) x)

/-- Sign-extended value of a root cell (Rust `read_root`, which reads the first ten bytes). -/
def readRoot (cell : List ℕ) : ℤ := signExtend (8 * rootCellBytes) (leValue (cell.take rootCellBytes))

/-- Width in bits of a stored internal word: 64 (compact) or 96 (`compact = false`). -/
def nodeBits (compact : Bool) : ℕ := 8 * slotBytes compact

/-- Internal slot: the low `w` bytes of the signed stored integer `m` (Rust `put_word` applied to
the two's complement `u128` word `node` of `rounded_pair`). In the compact format `m` has 63
fractional bits. -/
def nodeCell (compact : Bool) (m : ℤ) : List ℕ := leBytes (slotBytes compact) (twos (nodeBits compact) m)

/-- The stored signed integer of an internal slot. -/
def readNode (compact : Bool) (cell : List ℕ) : ℤ :=
  signExtend (nodeBits compact) (leValue (cell.take (slotBytes compact)))

/-- The online Q64 word of a stored internal integer (Rust `gamma_word`): compact words are
shifted left by one (exact doubling, 63 → 64 fractional bits); with `compact = false` the Spec
word is already Q64. -/
def nodeOnline (compact : Bool) (m : ℤ) : ℤ := if compact then 2 * m else m

/-- Leaf slot: the low `w` bytes of the reciprocal standard deviation (Rust `put_word`). -/
def leafCell (compact : Bool) (v : ℕ) : List ℕ := leBytes (slotBytes compact) v

/-- The reciprocal standard deviation read by the signer: the first eight bytes (Rust `leaf` and
`valid_entries`). -/
def readLeaf (cell : List ℕ) : ℕ := leValue (cell.take 8)

/-- Reader check of a leaf slot (Rust `valid_entries`: `(leaf >= lo) & (leaf <= hi)`; the
padding test applies only to the Spec format `compact = false`). -/
def leafValid (d : Degree) (compact : Bool) (cell : List ℕ) : Bool :=
  decide ((isigmaBounds d).1 ≤ readLeaf cell) && decide (readLeaf cell ≤ (isigmaBounds d).2) &&
    (compact || decide (cell.drop 8 = [0, 0, 0, 0]))

/-! ### The abstract expanded key -/

/-- The content of an expanded key. Field order is the storage order.
* `h`: NTT coefficients of the public key as stored (`1 ≤ h_j ≤ q`, zero written as `q`);
* `f`, `bigF`: signed bytes of `f` and `F`;
* `roots`: the `n` root components, real parts first, as Q64 integers;
* `leaves`: the `n` isigma words;
* `nodes`: the `N_node` stored internal integers, in slot order;
* `hashPub`, `seed`: the 64-byte public-key hash and the 40-byte expansion seed. -/
structure ExpandedKey where
  logn : ℕ
  compact : Bool
  h : List ℕ
  f : List ℤ
  bigF : List ℤ
  roots : List ℤ
  leaves : List ℕ
  nodes : List ℤ
  hashPub : List ℕ
  seed : List ℕ
  deriving DecidableEq, Repr

/-- The degree `n = 2^logn`. -/
def ExpandedKey.n (t : ExpandedKey) : ℕ := 2 ^ t.logn

/-- The values that the byte format can represent and that the reader accepts. Roots and
internal integers use the full two's complement range of their cell (the reader cannot reject
anything there). The numerical estimates for keys satisfying the paper's conditions
give the stricter `|x| < 2^79` for roots and magnitude below `2^63` for compact internal
words. The root range check alone permits `-2^79`. -/
def InRange (t : ExpandedKey) : Prop :=
  (t.logn = 9 ∨ t.logn = 10) ∧
  t.h.length = t.n ∧ t.f.length = t.n ∧ t.bigF.length = t.n ∧ t.roots.length = t.n ∧
  t.leaves.length = t.n ∧ t.nodes.length = numNodes t.logn ∧
  t.hashPub.length = 64 ∧ t.seed.length = 40 ∧
  (∀ x ∈ t.h, 1 ≤ x ∧ x ≤ keyQ) ∧
  (∀ x ∈ t.f, -128 ≤ x ∧ x < 128) ∧
  (∀ x ∈ t.bigF, -128 ≤ x ∧ x < 128) ∧
  (∀ x ∈ t.roots, -rootLimit ≤ x ∧ x < rootLimit) ∧
  (∀ v ∈ t.leaves, (isigmaBounds (degreeOf t.logn)).1 ≤ v ∧
    v ≤ (isigmaBounds (degreeOf t.logn)).2) ∧
  (∀ m ∈ t.nodes, -(2 : ℤ) ^ (nodeBits t.compact - 1) ≤ m ∧ m < 2 ^ (nodeBits t.compact - 1)) ∧
  (∀ x ∈ t.hashPub, x < 256) ∧ (∀ x ∈ t.seed, x < 256)

/-- The serialized expanded key (Rust: the buffer filled by `expand_into`, `write_public`,
`write_roots` and `build`; paper primitive.tex §`app:expanded-key-layout`). -/
def encode (t : ExpandedKey) : List ℕ :=
  [tagOf t.compact + t.logn] ++ t.h.flatMap hCell ++ t.f.map (twos 8) ++ t.bigF.map (twos 8) ++
    t.roots.flatMap rootCell ++ t.leaves.flatMap (leafCell t.compact) ++
    t.nodes.flatMap (nodeCell t.compact) ++ t.hashPub ++ t.seed

/-- Header byte → `(log2 n, compact)`, as in `from_prepared`: `header & 15 ∈ {9, 10}` and
`header & 0xf0 = KEY_TAG`. Every other header is rejected. -/
def headerLayout (b0 : ℕ) : Option (ℕ × Bool) :=
  if b0 &&& 15 = 9 ∨ b0 &&& 15 = 10 then
    if b0 &&& 0xf0 = tagCompact then some (b0 &&& 15, true)
    else none
  else none

/-- Partial inverse of `encode`, with the checks of `SigningKey::from_prepared`. -/
def decode (b : List ℕ) : Option ExpandedKey :=
  match b with
  | [] => none
  | b0 :: _ =>
    match headerLayout b0 with
    | none => none
    | some (logn, compact) =>
      let n := 2 ^ logn
      let w := slotBytes compact
      if b.length ≠ expandedKeyLen logn w then none
      else
        let hBytes := segment b 1 (2 * n)
        let leafBytes := segment b (leafOffset n) (w * n)
        if (cells 2 hBytes).all hValid && (cells w leafBytes).all (leafValid (degreeOf logn) compact) then
          some
            { logn := logn
              compact := compact
              h := (cells 2 hBytes).map leValue
              f := (segment b (1 + 2 * n) n).map (signExtend 8)
              bigF := (segment b (1 + 3 * n) n).map (signExtend 8)
              roots := (cells rootCellBytes (segment b (rootOffset n) (rootCellBytes * n))).map readRoot
              leaves := (cells w leafBytes).map readLeaf
              nodes := (cells w (segment b (nodeOffset w n) (w * numNodes logn))).map (readNode compact)
              hashPub := segment b (hashOffset logn w) 64
              seed := segment b (hashOffset logn w + 64) 40 }
        else none

end FalconQ64.Spec.Storage
