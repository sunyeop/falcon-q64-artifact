/-
Inside a candidate, arithmetic failure can be charged to the reconstruction
exception under the ideal path measure. Two event comparisons keep the bound
small enough to sum over all reached attempts of a call.
-/
import FalconQ64.Math.DirectRegular
import FalconQ64.Math.QueryArithmeticCore

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace FalconQ64.Math.QueryArithmetic

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.CandidateDist (degOf degOf_512 degOf_1024 k4_summable_of_finite distP)
open FalconQ64.Math.GateEvents (signTargetOf)
open scoped ENNReal

variable {n : ℕ}

private theorem ideal_event (k : ForgeryBound.ReturnedKey n) (salt : List ℕ)
    (c : Fin n → Fin 12289) :
    prob (Theorem5.attP k.S k.t k.f k.g k.F k.G (signTargetOf k.t salt c))
      {.arithmeticFailure} ≤ (2:ℝ)^(-(870:ℝ)) := by
  let st := signTargetOf k.t salt c
  have h := massOn_le_add_tvDist _ _
    (dens_isProb (Theorem5.attP k.S k.t k.f k.g k.F k.G st))
    (dens_isProb (IntegerReference.attInt k.S k.t k.f k.g k.F k.G st))
    {CandidateOutcome.arithmeticFailure}
  rw [← prob_eq_massOn, ← prob_eq_massOn, integer_no_failure, zero_add] at h
  refine (h.trans (IntegerReference.attP_attInt_tv k.setup st)).trans ?_
  unfold GateEvents.epsTable
  split
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  · exact le_rfl

private theorem step {ι : Type} (Q P : PMF ι) (E : Set ι) {α lam b : ℝ}
    (ha : 1 < α) (hf : Q.support.Finite) (hac : Q.support ⊆ P.support)
    (hd : renyiBitPMF α Q P ≤ 1/1000) (hp : prob P E ≤ (2:ℝ)^(-lam))
    (hb : b ≤ (lam - 1/1000) * (1 - 1/α)) : prob Q E ≤ (2:ℝ)^(-b) :=
  step_summable Q P E ha (k4_summable_of_finite Q P hf (by linarith : 0 < α)) hac hd hp hb

private theorem tree_bits (k : ForgeryBound.ReturnedKey n) (st : SignTarget) :
    renyiBitPMF (directGamma (degOf n)) (distV1 k.S k.t k.f k.g k.F k.G st.tg)
      (distP k.f k.g k.F k.G st.tg) ≤ 1/1000 := by
  have hn := k.setup.key.deg
  obtain ⟨hs, _, hx⟩ := Cert.DirectTreeBound.tree_certificate n hn
  have hk := Cert.DirectTreeBound.geometry n hn
  have h := (DirectTree.candidate_tree_renyi_unit k.setup st.tg _ hk le_rfl hs).trans hx
  have hl := Real.log_two_gt_d9
  unfold renyiBitPMF renyiBitT
  apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
  refine h.trans ?_
  rcases hn with h | h <;> rw [h] <;>
    norm_num [degOf_512, degOf_1024, directXNum] <;> linarith

private theorem block_bits (k : ForgeryBound.ReturnedKey n) (st : SignTarget) :
    renyiBitPMF (directBeta (degOf n)) (distQd k.S k.t st.tg)
      (distV1 k.S k.t k.f k.g k.F k.G st.tg) ≤ 1/1000 := by
  have h := DirectTransfer.candidate_direct_renyi k.setup st.tg _ _
    (DirectTransfer.directBeta_gt _) (DirectTransfer.directDelta_nonneg _)
    (DirectBlockClosed.block_moment_target_holds _)
  have hl := Real.log_two_gt_d9
  unfold renyiBitPMF renyiBitT
  apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
  refine h.trans ?_
  rcases k.setup.key.deg with hn | hn
  · rw [hn, degOf_512]
    refine (mul_le_mul_of_nonneg_left Cert.DirectLoss.directDelta_le_512
      (by positivity : 0 ≤ 2 * ((512 : ℕ) : ℝ))).trans ?_
    norm_num [Cert.DirectLoss.deltaUp512]
    linarith
  · rw [hn, degOf_1024]
    refine (mul_le_mul_of_nonneg_left Cert.DirectLoss.directDelta_le_1024
      (by positivity : 0 ≤ 2 * ((1024 : ℕ) : ℝ))).trans ?_
    norm_num [Cert.DirectLoss.deltaUp1024]
    linarith

/-- Every fixed signing target of a returned key has this bound, independently
of any hypothesis on the distribution of the hash output. -/
theorem arithmetic_at_target (k : ForgeryBound.ReturnedKey n) (salt : List ℕ)
    (c : Fin n → Fin 12289) :
    prob (attQd k.S k.t (signTargetOf k.t salt c)) {.arithmeticFailure} ≤ 1 / 2^869 := by
  let st := signTargetOf k.t salt c
  let E := candidateMap k.S k.t st ⁻¹' {CandidateOutcome.arithmeticFailure}
  have h0 : prob (distP k.f k.g k.F k.G st.tg) E ≤ (2:ℝ)^(-(870:ℝ)) := by
    simpa only [Theorem5.attP, prob, PMF.toOuterMeasure_map_apply]
      using ideal_event k salt c
  have h1 := step _ _ E (b := 86947/100)
    (DirectTransfer.directGamma_gt (degOf n)) (DirectTree.distV1_finite _ _ _ _ _ _ _)
    (DirectTree.distV1_support k.setup st.tg) (tree_bits k st) h0
    (by cases degOf n <;> norm_num [directGamma])
  have h2 := step _ _ E (b := 869)
    (DirectTransfer.directBeta_gt (degOf n)) (DirectTransfer.distQd_finite _ _ _)
    (DirectTransfer.distQd_sub_V1 k.setup st.tg) (block_bits k st) h1
    (by cases degOf n <;> norm_num [directBeta])
  rw [attQd, prob, PMF.toOuterMeasure_map_apply]
  exact h2.trans_eq (by norm_num)

theorem valid_attemptTarget (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (K : ℕ) (I : SignLoop.SignInput) :
    ValidContext k (attemptTarget X k.t K I) :=
  DirectRegular.attemptTarget_signTargetOf k.setup X K I

theorem salted_arithmetic (k : ForgeryBound.ReturnedKey n) (ctx : AttemptCtx)
    (hv : ValidContext k ctx) :
    prob (saltAtt (attQd k.S k.t) ctx) {.arithmeticFailure} ≤ 1 / 2^869 :=
  salted_arithmetic_of_target k ctx hv _ (arithmetic_at_target k)

theorem checkedCall_failure (k : ForgeryBound.ReturnedKey n) (ctx : AttemptCtx)
    (hv : ValidContext k ctx) (hr : prob (saltAtt (attQd k.S k.t) ctx) {.retry} ≤ 11/5000) :
    prob (checkedCall (saltAtt (attQd k.S k.t) ctx) (2^64-1)) {.arithmeticFailure} < 1/2^868 :=
  checkedCall_failure_of_arithmetic _ (salted_arithmetic k ctx hv) hr

/-- Specialization to the retry probability certified by the one-query test. -/
theorem checkedCall_failure_of_comparison (k : ForgeryBound.ReturnedKey n) (ctx : AttemptCtx)
    (hv : ValidContext k ctx)
    (h : QueryRetry.RetryComparison n
      (prob (saltAtt (IntegerReference.attInt k.S k.t k.f k.g k.F k.G) ctx) {.retry})
      (prob (saltAtt (attQd k.S k.t) ctx) {.retry})) :
    prob (checkedCall (saltAtt (attQd k.S k.t) ctx) (2^64-1)) {.arithmeticFailure} < 1/2^868 := by
  have hn := k.setup.key.deg
  exact checkedCall_failure k ctx hv (QueryRetry.retry_le (by omega) h).2

end FalconQ64.Math.QueryArithmetic
