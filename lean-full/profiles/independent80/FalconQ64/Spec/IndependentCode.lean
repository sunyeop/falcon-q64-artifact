/-
Code-level interface for the independent80 Rust sampler. The key, reader and
table interfaces come from DirectCodeCommon. Each equality below concerns a
function of this feature's extracted module.
-/
import FalconQ64.Spec.DirectCodeCommon
import FalconQ64.Spec.IndependentGroup

set_option autoImplicit false

namespace FalconQ64.Spec.IndependentSigner

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.DirectSigner (streamDelivers startsArray offsetByte)

/-- View a 640-byte Rust array as a block of independent inputs. -/
def _root_.FalconQ64.Spec.IndependentGroup.Block640.ofArray
    (a : Std.Array Std.U8 640#usize) : Block640 :=
  Block640.ofList (a.val.map (·.val))

def descriptorWord (deg : Degree) (p : ℕ) : ℕ :=
  offsetByte (cellIndex deg p) * 2 ^ 24 + cellRow deg p

def CellsDecoded (deg : Degree) (bytes : Std.Array Std.U8 640#usize)
    (cells : Std.Array Std.U32 64#usize) : Prop :=
  ∀ j < positions, (cells.val.getD j 0#u32).val =
    descriptorWord deg (prefixOf (Block640.ofArray bytes) j)

def descriptor_spec : Prop :=
  ∀ (deg : Degree) (p : Std.U32), p.val < 2 ^ 16 →
    ∃ w : Std.U32, direct_group.descriptor p (startsArray deg) = ok w ∧
      w.val = descriptorWord deg p.val

def decode_block_spec : Prop :=
  ∀ (bytes : Std.Array Std.U8 640#usize) (logn : Std.Usize) (cells : Std.Array Std.U32 64#usize),
    (logn.val = 9 ∨ logn.val = 10) →
    ∃ cells', direct_group.decode_block bytes logn cells = ok cells' ∧
      CellsDecoded (Storage.degreeOf logn.val) bytes cells'

/-- One private eight-byte region per position in a block. -/
def low_word_spec : Prop :=
  ∀ (bytes : Std.Array Std.U8 640#usize) (index : Std.Usize), index.val < positions →
    ∃ word : Std.U64, direct_group.low_word bytes index = ok word ∧
      word.val = lowWord (Block640.ofArray bytes) index.val

def draw_one_spec : Prop :=
  ∀ (deg : Degree) (center : Std.U64) (cell : Std.U32) (ss sc : Std.U64)
    (bytes : Std.Array Std.U8 640#usize) (index : Std.Usize) (p : ℕ),
    p < 2 ^ 16 → cell.val = descriptorWord deg p → index.val < positions →
    ∃ z : Std.I32, direct_group.draw_one center cell ss sc bytes index = ok z ∧
      z.val = one deg center.val p ss.val sc.val (Block640.ofArray bytes) index.val

def draw_pair_spec : Prop :=
  ∀ (deg : Degree) (width : Std.U64) (centers : Std.Array Std.U64 2#usize) (slot : Std.Usize)
    (bytes : Std.Array Std.U8 640#usize) (cells : Std.Array Std.U32 64#usize),
    CellsDecoded deg bytes cells →
    ∃ out : Std.Array Std.I32 2#usize, direct_group.draw_pair width centers slot bytes cells = ok out ∧
      (out.val.getD 0 0#i32).val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block640.ofArray bytes)).1 ∧
      (out.val.getD 1 0#i32).val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block640.ofArray bytes)).2

/-- At slot zero the reader supplies all 64 inputs. Other slots reuse exactly
the current block and leave every remaining stream byte available. -/
def leafgroup_draw_spec : Prop :=
  ∀ (g : signing.LeafGroup) (width : Std.U64) (centers : Std.Array Std.U64 2#usize)
    (slot : Std.Usize) (rng : shake.Shake256Reader) (tape : List ℕ),
    (g.logn.val = 9 ∨ g.logn.val = 10) →
    streamDelivers rng tape → (slot.val = 0 → blockBytes ≤ tape.length) →
    (slot.val ≠ 0 → CellsDecoded (Storage.degreeOf g.logn.val) g.bytes g.cells) →
    ∃ (out : Std.Array Std.I32 2#usize) (g' : signing.LeafGroup) (rng' : shake.Shake256Reader),
      signing.LeafGroup.draw g width centers slot rng = ok (out, g', rng') ∧
      (out.val.getD 0 0#i32).val = (groupDraw (Storage.degreeOf g.logn.val) (Block640.ofArray g.bytes)
        (Block640.ofList (tape.take blockBytes)) width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val).1.1 ∧
      (out.val.getD 1 0#i32).val = (groupDraw (Storage.degreeOf g.logn.val) (Block640.ofArray g.bytes)
        (Block640.ofList (tape.take blockBytes)) width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val).1.2 ∧
      Block640.ofArray g'.bytes = (groupDraw (Storage.degreeOf g.logn.val) (Block640.ofArray g.bytes)
        (Block640.ofList (tape.take blockBytes)) width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val).2 ∧
      g'.logn = g.logn ∧ CellsDecoded (Storage.degreeOf g.logn.val) g'.bytes g'.cells ∧
      streamDelivers rng' (if slot.val = 0 then tape.drop blockBytes else tape)

end FalconQ64.Spec.IndependentSigner
