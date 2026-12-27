/-
Appendix B.2 applied to the extracted Newton loop. Both the single
update and all four iterations return normally. For the actual pair of
leaf factors, the bounds are on the products before their last rounding.
-/
import FalconQ64.Refine.InvSqrt

open Aeneas Aeneas.Std Result
open falcon_scalar

namespace FalconQ64.Refine.InvSqrt
open FalconQ64.Math FalconQ64.Spec.InvSqrt

/-- A successful iteration of the extracted body satisfies the signed
error estimate in Appendix B.2. -/
theorem body_signed (v t : Std.U64) (stage : Std.I32)
    (h0 : 0 ≤ stage.val) (h4 : stage.val < 4) (hv : AdmittedV v.val)
    (ht : |relErr v.val t.val| ≤ 1 / 16) :
    ∃ (w : Std.U64) (next : Std.I32),
      preparation.strict_tree.rounded_leaf_isigmas_loop.body v t stage =
          ok (ControlFlow.cont (w, next)) ∧
        next.val = stage.val + 1 ∧ w.val = update v.val t.val ∧
        -(49 / 32) * relErr v.val t.val ^ 2 - 3 * (u : ℝ) < relErr v.val w.val ∧
        relErr v.val w.val < 7 * (u : ℝ) := by
  obtain ⟨w, next, hok, hs, hw⟩ := rounded_leaf_isigmas_loop_body_refines v t stage h0 h4
  refine ⟨w, next, hok, hs, hw, ?_⟩
  rw [hw]
  exact one_step_signed hv ht

/-- The extracted loop started at the word seed returns the specified
inverse square root with relative error strictly below 7u. -/
theorem loop_full (v t : Std.U64) (hv : AdmittedV v.val) (ht : t.val = seed v.val) :
    ∃ w : Std.U64, preparation.strict_tree.rounded_leaf_isigmas_loop v t 0#i32 = ok w ∧
      w.val = invSqrt v.val ∧ |relErr v.val w.val| < ((7 * u : ℚ) : ℝ) := by
  obtain ⟨w, hok, hw⟩ := exists_ok_of_spec (loop_triple v t)
  rw [ht] at hw
  refine ⟨w, hok, hw, ?_⟩
  rw [hw]
  exact invSqrt_relErr_full hv

/-- The pre-rounding claim includes the normal return of the loop. -/
def LoopEstimate (x : Std.U128) : Prop :=
    ∃ v t w : Std.U64,
      v.val = normV x.val ∧ t.val = seed v.val ∧
      preparation.strict_tree.rounded_leaf_isigmas_loop v t 0#i32 = ok w ∧
      w.val = invSqrt v.val ∧ |relErr v.val w.val| < ((7 * u : ℚ) : ℝ) ∧
      |512 * ((v.val : ℝ) / 2 ^ 64) * ((w.val : ℝ) / 2 ^ 64) /
          Real.sqrt ((clampDiag x.val : ℝ) / 2 ^ 64) - 1| < ((10 * u : ℚ) : ℝ) ∧
      |((w.val : ℝ) / 2 ^ 64) * Real.sqrt ((clampDiag x.val : ℝ) / 2 ^ 64) / 64 - 1| <
          ((10 * u : ℚ) : ℝ)

/-- For any diagonal word, represent the normalized diagonal and seed
in 64 bits and run the extracted loop. The returned word is common to
the two exact products. Their relative errors are below 10u before the
separate rounding and clipping steps. -/
theorem loop_for_diagonal_full (x : Std.U128) : LoopEstimate x := by
  have hv := normV_admitted x.val
  have hnv : normV x.val < 2 ^ UScalarTy.U64.numBits := by
    rw [UScalarTy.U64_numBits_eq]
    unfold AdmittedV at hv
    omega
  let v : Std.U64 := UScalar.ofNatCore (normV x.val) hnv
  have hv' : v.val = normV x.val := UScalar.ofNatCore_val_eq hnv
  have hnt : seed v.val < 2 ^ UScalarTy.U64.numBits := by
    rw [UScalarTy.U64_numBits_eq]
    unfold seed
    omega
  let t : Std.U64 := UScalar.ofNatCore (seed v.val) hnt
  have ht : t.val = seed v.val := UScalar.ofNatCore_val_eq hnt
  obtain ⟨w, hok, hw, hr⟩ := loop_full v t (by rw [hv']; exact hv) ht
  refine ⟨v, t, w, hv', ht, hok, hw, hr, ?_⟩
  rw [hw, hv']
  exact leaf_allowance_full x.val

end FalconQ64.Refine.InvSqrt
