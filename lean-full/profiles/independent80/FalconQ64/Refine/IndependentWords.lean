/-
The extracted low_word reads 64 different little-endian words. Join each one
to the 16-bit value used by the descriptor at the same position, and verify
the full joint product law of these concrete inputs.
-/
import FalconQ64.Refine.IndependentLaw

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentWords

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec (Degree)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.DirectGroup (uniformPMF)
open FalconQ64.Spec.DirectSigner (startsArray)
open FalconQ64.Refine.IndependentGroup
open FalconQ64.Refine.IndependentLaw (byteArray ofArray_byteArray)
open FalconQ64.Math.IndependentBlockDist (decode80_uniform decode80_product)

abbrev Bytes := Std.Array Std.U8 640#usize
abbrev Word80 := Fin (2 ^ 80)

def position (i : Fin 64) : Std.Usize :=
  Std.Usize.ofNatCore i.val (by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega)

theorem position_val (i : Fin 64) : (position i).val = i.val := by
  rw [position, Std.Usize.ofNatCore_val_eq]

/-- The same little-endian conversion as in the extracted decode_block loop. -/
def high (a : Bytes) (i : Fin 64) : Std.U16 :=
  core.num.U16.from_le_bytes (Std.Array.make 2#usize
    [a.val[2 * i.val]'(by simp; omega), a.val[2 * i.val + 1]'(by simp; omega)])

theorem high_eq (a : Bytes) (i : Fin 64) :
    (high a i).val = prefixOf (Block640.ofArray a) i.val :=
  (prefix_of_array a i.val i.isLt).symm

/-- Keep the success tag of the actual low-word read. -/
def readWord (a : Bytes) (i : Fin 64) : Result Word80 := do
  let lo ← direct_group.low_word a (position i)
  ok (pack80 (⟨(high a i).val, by scalar_tac⟩, ⟨lo.val, by scalar_tac⟩))

theorem readWord_eq (a : Bytes) (i : Fin 64) :
    readWord a i = ok (pack80 (decodeBlock (Block640.ofArray a) i)) := by
  obtain ⟨lo, he, hv⟩ := low_word_spec_holds a (position i)
    (by rw [position_val]; exact i.isLt)
  rw [position_val] at hv
  rw [readWord, he, bind_ok]
  exact congrArg Result.ok (congrArg pack80 (Prod.ext (Fin.ext (high_eq a i)) (Fin.ext hv)))

/-- The descriptor and the extracted draw at position i implement the
comparison using exactly the two fields of readWord a i. -/
theorem draw_one_from_word (deg : Degree) (center ss sc : Std.U64) (a : Bytes) (i : Fin 64) :
    ∃ (cell : Std.U32) (w : Word80) (z : Std.I32),
      direct_group.descriptor (core.convert.num.FromU32U16.from (high a i)) (startsArray deg) =
        ok cell ∧
      readWord a i = ok w ∧
      direct_group.draw_one center cell ss sc a (position i) = ok z ∧
      z.val = oneCore deg center.val (pack80.symm w).1.val ss.val sc.val
        (pack80.symm w).2.val := by
  let p := core.convert.num.FromU32U16.from (high a i)
  have hp : p.val = prefixOf (Block640.ofArray a) i.val :=
    (fromU32U16_val _).trans (high_eq a i)
  have hlt : p.val < 2 ^ 16 := hp.symm ▸ prefixOf_lt (Block640.ofArray a) i.val
  obtain ⟨cell, hdesc, hcell⟩ := descriptor_spec_holds deg p hlt
  obtain ⟨z, hdraw, hz⟩ := draw_one_spec_holds deg center cell ss sc a (position i) p.val
    hlt hcell (by rw [position_val]; exact i.isLt)
  refine ⟨cell, _, z, hdesc, readWord_eq a i, hdraw, ?_⟩
  rw [Equiv.symm_apply_apply]
  rw [hp, position_val] at hz
  exact hz

/-- All 64 calls have the independent uniform input law jointly. -/
theorem readWords_dist :
    (uniformBlock.map byteArray).map readWord =
      (uniformPMF (Fin 64 → Word80)).map (fun x i => Result.ok (x i)) := by
  rw [← decode80_uniform, PMF.map_comp, PMF.map_comp]
  apply congrArg (fun f => uniformBlock.map f)
  funext b i
  simp only [Function.comp_apply, readWord_eq, ofArray_byteArray]

/-- Every assignment has exactly the product of 64 uniform 80-bit masses. -/
theorem readWords_product (x : Fin 64 → Word80) :
    (uniformBlock.map byteArray).map readWord (fun i => Result.ok (x i)) =
      ∏ i : Fin 64, uniformPMF Word80 (x i) := by
  rw [readWords_dist, PMF.map_apply, tsum_eq_single x]
  · rw [ite_eq_left rfl, ← decode80_product x, decode80_uniform]
  · intro y hy
    have hne : (fun i => Result.ok (x i)) ≠ (fun i => Result.ok (y i)) := by
      intro h
      exact hy (funext fun i => Result.ok_injective (congrFun h i).symm)
    simp [hne]

end FalconQ64.Refine.IndependentWords
