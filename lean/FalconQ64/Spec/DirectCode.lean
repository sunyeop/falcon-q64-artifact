/-
Rust signer (grouped direct leaf sampler): the code-level interface. Definitions that read
extracted Rust declarations (key view, reader delivery, public tables, the cell descriptors of
`decode_block`) and the code-level statements (as `Prop`s) about `direct_group.rs` and the leaf
sampler of `signing/mod.rs`. The mathematical model is `Spec/DirectModel.lean`; the integer
specification of the draw is `Spec/DirectGroup.lean`.

SHAKE256 is opaque in the extraction (`shake.Shake256Reader.read`). The signer reads its
pseudorandom stream from the reader: the salt (40 bytes) in `pseudorandom_stream`, then 376 bytes per leaf block in
`LeafGroup::draw`. Two delivery relations describe the reader:
* `Streams k r f`: the next `k` reads of any lengths return consecutive bytes of the infinite
  stream `f` (the form of the SHAKE hypothesis `XofStreams` of `Spec/DirectSigner.lean`);
* `streamDelivers r tape`: every sequence of reads that stays inside the finite list `tape`
  returns consecutive bytes of `tape` (`readerDelivers m` for every number `m` of reads).
`streams_streamDelivers` passes from the first to the second; `streamDelivers_read` is the read
step.

Statements (all `def … : Prop`, nothing is assumed):
* `descriptor_spec`, `decode_block_spec`: `descriptor` returns the cell descriptor
  `descriptorWord deg prefix` (signed offset byte in bits 24-31, row in bits 0-19), and
  `decode_block` writes the descriptors of the 128 prefixes of a block (`CellsDecoded`).
* `draw_one_spec`, `draw_pair_spec`: for descriptor inputs, the extracted `draw_one` / `draw_pair`
  return `DirectGroup.one` / `DirectGroup.pair` of the degree of the descriptors.
* `leafgroup_draw_spec`: `LeafGroup::draw` = `DirectGroup.groupDraw`, the block read from the
  reader and decoded at slot 0; the group keeps its degree and decoded cells.
* `direct_walk_refines_supported`: the extracted `signing.sample_pair` against the virtual
  traversal `Spec.Walk.drive` with the grouped direct leaf oracle `directDraw` of the key's degree.
-/
import FalconQ64.Spec.DirectModel
import FalconQ64.Generated.Funs

set_option autoImplicit false

namespace FalconQ64.Spec.DirectSigner

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.SignAttempt (rangeFails)
open FalconQ64.Spec.KeyDomain (Poly)

/-! ### Key -/

/-- Values of a list of bytes. -/
def bytesOf (l : List Std.U8) : List ℕ := l.map (·.val)

/-- The degree of the code's `scalar::Degree`. -/
def specDegree : scalar.Degree → Spec.Degree
  | .N512 => .n512
  | .N1024 => .n1024

/-- The decoded signing key holds the fields of the expanded record `t`, which is in the compact
format (the format that `SigningKey::from_prepared` reads). The two hashes are the arrays that the
key borrows from the end of the record. -/
def KeyView (k : signing.SigningKey) (t : Storage.ExpandedKey) : Prop :=
  k.logn.val = t.logn ∧ t.compact = true ∧ specDegree k.degree = Storage.degreeOf t.logn ∧
  bytesOf k.h.val = t.h.flatMap Storage.hCell ∧
  bytesOf k.root.val = t.roots.flatMap Storage.rootCell ∧
  bytesOf k.leaves.val = t.leaves.flatMap (Storage.leafCell t.compact) ∧
  bytesOf k.nodes.val = t.nodes.flatMap (Storage.nodeCell t.compact) ∧
  bytesOf k.hashed_public.val = t.hashPub ∧ bytesOf k.hashed_fg.val = t.seed

/-! ### Reader delivery -/

/-- `Streams k r f`: the reader `r` delivers the byte stream `f` for the next `k` reads of any
lengths. -/
def Streams : ℕ → shake.Shake256Reader → (ℕ → ℕ) → Prop
  | 0, _, _ => True
  | k + 1, r, f => ∀ buf : Slice Std.U8, ∃ (r' : shake.Shake256Reader) (out : Slice Std.U8),
      shake.Shake256Reader.read r buf = ok (r', out) ∧ out.length = buf.length ∧
      bytesOf out.val = SignLoop.prefixBytes f buf.length ∧ Streams k r' (SignLoop.dropStream f buf.length)

/-- `readerDelivers m r tape`: the next `m` reads of `r`, as long as each fits into the unread
part of `tape`, return the next bytes of `tape` (output length = buffer length). -/
def readerDelivers : ℕ → shake.Shake256Reader → List ℕ → Prop
  | 0, _, _ => True
  | m + 1, r, tape => ∀ buf : Slice Std.U8, buf.length ≤ tape.length →
      ∃ (r' : shake.Shake256Reader) (out : Slice Std.U8),
        shake.Shake256Reader.read r buf = ok (r', out) ∧ out.length = buf.length ∧
        bytesOf out.val = tape.take buf.length ∧ readerDelivers m r' (tape.drop buf.length)

/-- The reader delivers the finite stream `tape` for any number of reads inside it: the modelling
assumption "SHAKE output = stream" of the leaf sampler. -/
def streamDelivers (r : shake.Shake256Reader) (tape : List ℕ) : Prop :=
  ∀ m, readerDelivers m r tape

/-- The read step: a read that fits into the stream returns its next bytes, and the new reader
delivers the rest of the stream. -/
theorem streamDelivers_read {r : shake.Shake256Reader} {tape : List ℕ} (h : streamDelivers r tape)
    (buf : Slice Std.U8) (hb : buf.length ≤ tape.length) :
    ∃ (r' : shake.Shake256Reader) (out : Slice Std.U8),
      shake.Shake256Reader.read r buf = ok (r', out) ∧ out.length = buf.length ∧
      bytesOf out.val = tape.take buf.length ∧ streamDelivers r' (tape.drop buf.length) := by
  obtain ⟨r', out, hr, hl, hv, -⟩ := h 1 buf hb
  refine ⟨r', out, hr, hl, hv, fun m => ?_⟩
  obtain ⟨r'', out'', hr', -, -, hm⟩ := h (m + 1) buf hb
  rw [hr] at hr'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hr')
  exact hm

theorem length_prefixBytes (f : ℕ → ℕ) (L : ℕ) : (SignLoop.prefixBytes f L).length = L := by
  simp [SignLoop.prefixBytes]

theorem prefixBytes_take (f : ℕ → ℕ) {k L : ℕ} (hk : k ≤ L) :
    (SignLoop.prefixBytes f L).take k = SignLoop.prefixBytes f k := by
  apply List.ext_getElem
  · simp [length_prefixBytes]; omega
  · intro i h1 h2
    simp [SignLoop.prefixBytes]

theorem prefixBytes_drop (f : ℕ → ℕ) (k L : ℕ) :
    (SignLoop.prefixBytes f L).drop k = SignLoop.prefixBytes (SignLoop.dropStream f k) (L - k) := by
  apply List.ext_getElem
  · simp [length_prefixBytes]
  · intro i h1 h2
    simp [SignLoop.prefixBytes, SignLoop.dropStream]

/-- A reader that delivers the infinite stream `f` delivers every finite prefix of it. -/
theorem streams_streamDelivers {r : shake.Shake256Reader} {f : ℕ → ℕ} (h : ∀ k, Streams k r f)
    (L : ℕ) : streamDelivers r (SignLoop.prefixBytes f L) := by
  intro m
  induction m generalizing r f L with
  | zero => trivial
  | succ m ih =>
    intro buf hb
    rw [length_prefixBytes] at hb
    obtain ⟨r', out, hr, hl, hv, -⟩ := h 1 buf
    refine ⟨r', out, hr, hl, ?_, ?_⟩
    · rw [hv, prefixBytes_take f hb]
    · rw [prefixBytes_drop]
      apply ih
      intro k
      obtain ⟨r'', out'', hr', -, -, hk⟩ := h (k + 1) buf
      rw [hr] at hr'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hr')
      exact hk

/-- The centred residues held in `z`. -/
def resOf (z : Slice Std.I16) : ℕ → ℤ := fun j => (z.val.getD j 0#i16).val

/-! ### Tables -/

/-- The public tables of the code: `signing::fixed::SIN` as 8-byte words, `SLOPE` as signed
96-bit words. -/
def sineTable (i : ℕ) : ℕ :=
  Storage.leValue (((signing.fixed.SIN.val.map (·.val)).drop (8 * i)).take 8)

def slopeTable (i : ℕ) : ℤ :=
  Storage.signExtend 96 (Storage.leValue (((signing.fixed.SLOPE.val.map (·.val)).drop (12 * i)).take 12))

def directCodeTables : Tables := ⟨sineTable, slopeTable⟩

/-! ### Blocks and cell descriptors -/

/-- The block held in a Rust byte array. -/
def _root_.FalconQ64.Spec.DirectGroup.Block376.ofArray (a : Std.Array Std.U8 376#usize) : Block376 :=
  Block376.ofList (a.val.map (·.val))

/-- The interval layout used by `decode_block` for a degree (`STARTS_512` / `STARTS_1024`). -/
def startsArray : Degree → Std.Array Std.U32 36#usize
  | .n512 => direct_group.STARTS_512
  | .n1024 => direct_group.STARTS_1024

/-- The offset byte of interval `j`: the signed offset `(j odd ? 1 : -1) · (18 - j/2)` in two's
complement (radius on the near side, `256 - radius` on the far side). -/
def offsetByte (j : ℕ) : ℕ := if j % 2 = 1 then 18 - j / 2 else 256 - (18 - j / 2)

/-- The cell descriptor of a 20-bit prefix (`descriptor`): offset byte of its interval in bits
24-31, its row inside the interval in bits 0-19. -/
def descriptorWord (deg : Degree) («prefix» : ℕ) : ℕ :=
  offsetByte (cellIndex deg «prefix») * 2 ^ 24 + cellRow deg «prefix»

/-- The cell array holds the descriptors of the 128 prefixes of the block (`decode_block`). -/
def CellsDecoded (deg : Degree) (bytes : Std.Array Std.U8 376#usize)
    (cells : Std.Array Std.U32 128#usize) : Prop :=
  ∀ j < positions, (cells.val.getD j 0#u32).val = descriptorWord deg (prefixOf (Block376.ofArray bytes) j)

/-! ### Statements about `direct_group.rs` and `LeafGroup` -/

/-- **`descriptor_spec`**: the descriptor of every 20-bit prefix, for the layouts of both degrees. -/
def descriptor_spec : Prop :=
  ∀ (deg : Degree) («prefix» : Std.U32), «prefix».val < 2 ^ 20 →
    ∃ w : Std.U32, direct_group.descriptor «prefix» (startsArray deg) = ok w ∧
      w.val = descriptorWord deg «prefix».val

/-- **`decode_block_spec`**: `decode_block` writes the descriptors of the block's 128 prefixes
(`logn = 10`: `STARTS_1024`, `logn = 9`: `STARTS_512`). -/
def decode_block_spec : Prop :=
  ∀ (bytes : Std.Array Std.U8 376#usize) (logn : Std.Usize) (cells : Std.Array Std.U32 128#usize),
    (logn.val = 9 ∨ logn.val = 10) →
    ∃ cells', direct_group.decode_block bytes logn cells = ok cells' ∧
      CellsDecoded (Storage.degreeOf logn.val) bytes cells'

/-- **`draw_one_spec`**: on the descriptor of a prefix, `draw_one` returns the output and the
counter of `DirectGroup.one`. -/
def draw_one_spec : Prop :=
  ∀ (deg : Degree) (center : Std.U64) (cell : Std.U32) (scaled_square scale : Std.U64)
    (bytes : Std.Array Std.U8 376#usize) (used : Std.U32) («prefix» : ℕ),
    «prefix» < 2 ^ 20 → cell.val = descriptorWord deg «prefix» → used.val + 1 < 2 ^ 32 →
    ∃ (z : Std.I32) (used' : Std.U32),
      direct_group.draw_one center cell scaled_square scale bytes used = ok (z, used') ∧
      z.val = (one deg center.val «prefix» scaled_square.val scale.val (Block376.ofArray bytes)
        used.val).1 ∧
      used'.val = (one deg center.val «prefix» scaled_square.val scale.val (Block376.ofArray bytes)
        used.val).2

/-- **`draw_pair_spec`**: with the decoded cells of the block, `draw_pair` returns the outputs and
the counter of `DirectGroup.pair`. -/
def draw_pair_spec : Prop :=
  ∀ (deg : Degree) (width : Std.U64) (centers : Std.Array Std.U64 2#usize) (slot : Std.Usize)
    (bytes : Std.Array Std.U8 376#usize) (cells : Std.Array Std.U32 128#usize) (used : Std.U32),
    CellsDecoded deg bytes cells → used.val + 2 < 2 ^ 32 →
    ∃ (out : Std.Array Std.I32 2#usize) (used' : Std.U32),
      direct_group.draw_pair width centers slot bytes cells used = ok (out, used') ∧
      (out.val.getD 0 0#i32).val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block376.ofArray bytes) used.val).1.1 ∧
      (out.val.getD 1 0#i32).val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block376.ofArray bytes) used.val).1.2 ∧
      used'.val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block376.ofArray bytes) used.val).2

/-- **`leafgroup_draw_spec`**: at slot 0 `LeafGroup::draw` reads the next 376 bytes of the pseudorandom stream from the
reader into its block and decodes them, then draws the pair (`DirectGroup.groupDraw` of the group's
degree); it keeps the degree and a decoded cell array. At other slots the group must hold the
decoded cells of its block, and the reader is not read. -/
def leafgroup_draw_spec : Prop :=
  ∀ (g : signing.LeafGroup) (width : Std.U64) (centers : Std.Array Std.U64 2#usize)
    (slot : Std.Usize) (rng : shake.Shake256Reader) (tape : List ℕ),
    (g.logn.val = 9 ∨ g.logn.val = 10) →
    streamDelivers rng tape → (slot.val = 0 → blockBytes ≤ tape.length) →
    (slot.val ≠ 0 → g.used.val + 2 < 2 ^ 32 ∧
      CellsDecoded (Storage.degreeOf g.logn.val) g.bytes g.cells) →
    ∃ (out : Std.Array Std.I32 2#usize) (g' : signing.LeafGroup) (rng' : shake.Shake256Reader),
      signing.LeafGroup.draw g width centers slot rng = ok (out, g', rng') ∧
      (out.val.getD 0 0#i32).val = (groupDraw (Storage.degreeOf g.logn.val) (Block376.ofArray g.bytes)
        g.used.val (Block376.ofList (tape.take blockBytes)) width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val).1.1 ∧
      (out.val.getD 1 0#i32).val = (groupDraw (Storage.degreeOf g.logn.val) (Block376.ofArray g.bytes)
        g.used.val (Block376.ofList (tape.take blockBytes)) width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val).1.2 ∧
      Block376.ofArray g'.bytes = (groupDraw (Storage.degreeOf g.logn.val) (Block376.ofArray g.bytes)
        g.used.val (Block376.ofList (tape.take blockBytes)) width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val).2.1 ∧
      g'.used.val = (groupDraw (Storage.degreeOf g.logn.val) (Block376.ofArray g.bytes)
        g.used.val (Block376.ofList (tape.take blockBytes)) width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val).2.2 ∧
      g'.logn = g.logn ∧ CellsDecoded (Storage.degreeOf g.logn.val) g'.bytes g'.cells ∧
      streamDelivers rng' (if slot.val = 0 then tape.drop blockBytes else tape)

/-- **`direct_walk_refines_supported`**: `sample_pair` against the virtual traversal driven by the
grouped direct oracle of the key's degree on the reader's stream: `None` when some integer-part check
failed and `Some ()` otherwise, the machine integers at the traversal coordinates, the reader read
on to the oracle's unread stream. -/
def direct_walk_refines_supported : Prop :=
  ∀ (key : signing.SigningKey) (et : Storage.ExpandedKey), KeyView key et →
  ∀ {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {compact : Bool} {n : ℕ}
    {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ},
    Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h et →
  ∀ (z0 z1 : Slice Std.I16), z0.length = et.n → z1.length = et.n →
    (∀ j, |resOf z0 j| ≤ 6144 ∧ |resOf z1 j| ≤ 6144) →
  ∀ (buffers : Slice signing.fixed.TreeWord), buffers.length = 2 * et.n →
  ∀ (rng : shake.Shake256Reader) (tape : List ℕ), streamDelivers rng tape →
  ∀ (out : WalkOut ℤ) (zs : List ℤ) (s' : DirectState),
    drive (fxArith directCodeTables et) et.n ⟨resOf z0, resOf z1⟩
      (directDraw (Storage.degreeOf et.logn) et.leaves) (directStart tape) = .ok out zs s' →
    ∃ z0' z1' buf' rng',
      signing.sample_pair key z0 z1 buffers rng =
        ok ((if rangeFails (out.visits et.n) then none else some ()), z0', z1', buf', rng') ∧
      streamDelivers rng' s'.stream ∧ buf'.length = buffers.length ∧ z0'.length = z0.length ∧
      z1'.length = z1.length ∧
      ∀ i < 2 * et.n,
        (if i < et.n then (z1'.val.getD (stepCoord et.n i - et.n) 0#i16).val
          else (z0'.val.getD (stepCoord et.n i) 0#i16).val) =
          machineZ ((out.centers et.n).getD i 0) (zs.getD i 0)

/-! ### Sanity lemmas -/

theorem offsetByte_lt (j : ℕ) (hj : j < 36) : offsetByte j < 256 := by
  unfold offsetByte; split_ifs <;> omega

end FalconQ64.Spec.DirectSigner
