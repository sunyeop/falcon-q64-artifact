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

The block statements in `DirectGroupCode` and the traversal statement here are all definitions.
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
import FalconQ64.Spec.DirectGroupCode

set_option autoImplicit false

namespace FalconQ64.Spec.DirectSigner

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.SignAttempt (rangeFails)
open FalconQ64.Spec.KeyDomain (Poly)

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

end FalconQ64.Spec.DirectSigner
