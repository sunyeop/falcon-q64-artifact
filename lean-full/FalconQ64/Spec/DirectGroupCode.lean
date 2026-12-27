/-
Code-level statements for the shared 376-byte block. The reader, interval
tables and offset encoding live in `DirectCodeCommon` for both Rust builds.
-/
import FalconQ64.Spec.DirectCodeCommon

set_option autoImplicit false

namespace FalconQ64.Spec.DirectSigner

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.DirectGroup

/-! ### Blocks and cell descriptors -/

/-- The block held in a Rust byte array. -/
def _root_.FalconQ64.Spec.DirectGroup.Block376.ofArray (a : Std.Array Std.U8 376#usize) : Block376 :=
  Block376.ofList (a.val.map (·.val))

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

end FalconQ64.Spec.DirectSigner
