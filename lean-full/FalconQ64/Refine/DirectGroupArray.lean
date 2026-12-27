/-
The Rust array boundary. Every concrete 376-byte array has a unique block
representation. The decoder may receive arbitrary old descriptor cells.
-/
import FalconQ64.Refine.DirectGroupDist

set_option autoImplicit false

namespace FalconQ64.Refine.DirectGroupBlock

open Aeneas Aeneas.Std Result
open falcon_scalar FalconQ64.Spec FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.Storage (degreeOf)
open scoped ENNReal

abbrev Buffer := Std.Array Std.U8 376#usize
abbrev Cells := Std.Array Std.U32 128#usize

theorem bytes_ofArray (a : Buffer) : bytes (Block376.ofArray a) = a := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have h : i < 376 := by simpa using hi
    apply UScalar.eq_of_val_eq
    simp only [bytes, Array.make_val, List.getElem_ofFn, UScalar.ofNatCore_val_eq]
    simpa only [Block376.byte, h, _root_.dite_true] using DirectGroup.ofArray_byte a i h

/-- Exact ideal law on the Rust byte-array type. -/
noncomputable def uniformArray : PMF Buffer := uniformBlock.map bytes

theorem uniformArray_apply (a : Buffer) : uniformArray a = ((2 : ℝ≥0∞) ^ 3008)⁻¹ := by
  rw [uniformArray, PMF.map_apply, tsum_eq_single (Block376.ofArray a)]
  · have hc : Fintype.card Block376 = 2 ^ 3008 := by
      rw [show Fintype.card Block376 = 256 ^ 376 from by simp only
        [Block376, Fintype.card_fun, Fintype.card_fin]]
      rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
    simp only [bytes_ofArray, ite_true, uniformBlock, Math.DirectBlockDist.uniformPMF_apply,
      hc, Nat.cast_pow, Nat.cast_ofNat]
  · intro b hb
    have h : a ≠ bytes b := fun e => hb (by rw [e, bytes_view])
    simp [h]

/-- The extracted decoder and pair calls consume the supplied raw Rust
arrays directly, with no initialization condition on the descriptor cells. -/
noncomputable def invoke (n : Std.Usize) (π : Policy) (init : Cells) (a : Buffer) :
    Result (List ℤ) := do
  let cells ← direct_group.decode_block a n init
  let out ← runPairs π a cells 64
  ok out.1

theorem invoke_eq (n : Std.Usize) (hn : n.val = 9 ∨ n.val = 10)
    (π : Policy) (hπ : WordInputs π) (init : Cells) (a : Buffer) :
    invoke n π init a = execute (degreeOf n.val) π (Block376.ofArray a) := by
  obtain ⟨cells, hd, hc⟩ := DirectGroup.decode_block_spec_holds a n init hn
  obtain ⟨u, hp, -, -⟩ := runPairs_ok _ _ hπ _ _ hc 64 le_rfl
  rw [invoke, hd, bind_ok, hp, bind_ok, execute_ok _ _ hπ]
  rfl

theorem invoke_failure_zero (n : Std.Usize) (hn : n.val = 9 ∨ n.val = 10)
    (π : Policy) (hπ : WordInputs π) (init : Cells) (μ : PMF Buffer) :
    PathDist.prob (μ.map (invoke n π init)) {r | ¬ ∃ xs, r = ok xs ∧ xs.length = 128} = 0 := by
  have he : invoke n π init = execute (degreeOf n.val) π ∘ Block376.ofArray :=
    funext (invoke_eq n hn π hπ init)
  rw [he, ← PMF.map_comp]
  exact execute_failure_zero _ _ hπ _

theorem invoke_uniform (n : Std.Usize) (hn : n.val = 9 ∨ n.val = 10)
    (π : Policy) (hπ : WordInputs π) (init : Cells) :
    uniformArray.map (invoke n π init) = uniformBlock.map (execute (degreeOf n.val) π) := by
  rw [uniformArray, PMF.map_comp]
  apply congrArg (fun f => uniformBlock.map f)
  funext b
  rw [Function.comp_apply, invoke_eq _ hn _ hπ, bytes_view]

end FalconQ64.Refine.DirectGroupBlock
