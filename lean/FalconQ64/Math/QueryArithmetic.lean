/-
Inside a candidate, arithmetic failure can be charged to the reconstruction
exception under the ideal path measure. Two event comparisons keep the bound
small enough to sum over all reached attempts of a call.
-/
import FalconQ64.Math.DirectRegular
import FalconQ64.Math.QueryRetry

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

/-- On genuine signing targets the integer reference cannot return arithmetic failure. -/
theorem integer_no_failure (k : ForgeryBound.ReturnedKey n) (salt : List ℕ)
    (c : Fin n → Fin 12289) :
    prob (IntegerReference.attInt k.S k.t k.f k.g k.F k.G (signTargetOf k.t salt c))
      {.arithmeticFailure} = 0 := by
  classical
  have hvalid : ∃ cc : Fin n → Fin 12289, signTargetOf k.t salt c =
      signTargetOf k.t (signTargetOf k.t salt c).salt cc := ⟨c, rfl⟩
  unfold IntegerReference.attInt
  rw [dite_eq_left hvalid, prob, PMF.toOuterMeasure_map_apply]
  have hempty : ∀ (s : List ℕ) (p : Fin n → Fin 12289),
      IntegerReference.intMap k.t k.f k.g k.F k.G s p ⁻¹'
        {CandidateOutcome.arithmeticFailure} = ∅ := by
    intro s p
    ext zs
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.notMem_empty, iff_false]
    unfold IntegerReference.intMap Spec.Output.integerOutcome
    dsimp only
    split <;> simp
  rw [hempty]
  simp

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

/-- For either comparison it suffices to use the coarse divergence 1/1000 bit. -/
private theorem step {ι : Type} (Q P : PMF ι) (E : Set ι) {α lam b : ℝ}
    (ha : 1 < α) (hf : Q.support.Finite) (hac : Q.support ⊆ P.support)
    (hd : renyiBitPMF α Q P ≤ 1/1000) (hp : prob P E ≤ (2:ℝ)^(-lam))
    (hb : b ≤ (lam - 1/1000) * (1 - 1/α)) : prob Q E ≤ (2:ℝ)^(-b) := by
  have hx : 0 ≤ 1 - 1/α := by
    have : 1 / α ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  refine (event_transfer_pmf ha Q P hac
    (k4_summable_of_finite Q P hf (by linarith : 0 < α)) hd E).trans ?_
  refine (Real.rpow_le_rpow (mul_nonneg (by positivity) (prob_nonneg P E))
    (mul_le_mul_of_nonneg_left hp (by positivity)) hx).trans ?_
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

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

/-- Well-formed contexts form targets from the salt and coefficients modulo q. -/
def ValidContext (k : ForgeryBound.ReturnedKey n) (ctx : AttemptCtx) : Prop :=
  ∀ salt st, ctx salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf k.t salt c

theorem valid_attemptTarget (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (K : ℕ) (I : SignLoop.SignInput) :
    ValidContext k (attemptTarget X k.t K I) :=
  DirectRegular.attemptTarget_signTargetOf k.setup X K I

/-- Averaging over the fresh salt keeps the per-attempt arithmetic bound. -/
theorem salted_arithmetic (k : ForgeryBound.ReturnedKey n) (ctx : AttemptCtx)
    (hv : ValidContext k ctx) :
    prob (saltAtt (attQd k.S k.t) ctx) {.arithmeticFailure} ≤ 1 / 2^869 := by
  let f := DirectRetry.saltKernel (attQd k.S k.t) ctx
  let b : ℝ := 1/2^869
  have h (salt : List ℕ) : f salt .arithmeticFailure ≤ ENNReal.ofReal b := by
    dsimp only [f, DirectRetry.saltKernel]
    cases he : ctx salt with
    | none => simp
    | some st =>
      obtain ⟨c,rfl⟩ := hv salt st he
      have hp := arithmetic_at_target k salt c
      rw [prob, PMF.toOuterMeasure_apply_singleton] at hp
      have ht := ENNReal.ofReal_le_ofReal hp
      rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] at ht
      exact ht
  have hs : ((streamDist saltLen).bind f) .arithmeticFailure ≤ ENNReal.ofReal b := by
    rw [PMF.bind_apply]
    calc
      _ ≤ ∑' salt, (streamDist saltLen) salt * ENNReal.ofReal b :=
        tsum_le_tsum fun salt => mul_le_mul_right (h salt) _
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [prob, PMF.toOuterMeasure_apply_singleton]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq
    (ENNReal.toReal_ofReal (by unfold b; positivity))

/-- Each retry draws a fresh attempt for the same request. The argument counts the remaining
ordinary attempts. At zero the checked counter forces a failure. -/
noncomputable def checkedCall (μ : PMF CandidateOutcome) : ℕ → PMF CandidateOutcome
  | 0 => PMF.pure .arithmeticFailure
  | j+1 => μ.bind fun out => if out = .retry then checkedCall μ j else PMF.pure out

theorem checkedCall_no_retry (μ : PMF CandidateOutcome) (j : ℕ) :
    CandidateOutcome.retry ∉ (checkedCall μ j).support := by
  induction j with
  | zero => simp [checkedCall]
  | succ j ih =>
    rw [checkedCall, PMF.mem_support_bind_iff]
    rintro ⟨o, _, h⟩
    by_cases ho : o = .retry
    · rw [ite_eq_left ho] at h
      exact ih h
    · rw [ite_eq_right ho, PMF.support_pure, Set.mem_singleton_iff] at h
      exact ho h.symm

private theorem checkedCall_failure_succ (μ : PMF CandidateOutcome) (j : ℕ) :
    prob (checkedCall μ (j+1)) {.arithmeticFailure} =
      prob μ {.arithmeticFailure} + prob μ {.retry} * prob (checkedCall μ j) {.arithmeticFailure} := by
  classical
  have h : (checkedCall μ (j+1)) .arithmeticFailure =
      μ .arithmeticFailure + μ .retry * checkedCall μ j .arithmeticFailure := by
    rw [checkedCall, PMF.bind_apply, tsum_eq_sum (s := {CandidateOutcome.arithmeticFailure, .retry})]
    · simp
    · intro o ho
      cases o <;> simp_all
  simp only [prob, PMF.toOuterMeasure_apply_singleton, h,
    ENNReal.toReal_add (μ.apply_ne_top _) (ENNReal.mul_ne_top (μ.apply_ne_top _)
      ((checkedCall μ j).apply_ne_top _)), ENNReal.toReal_mul]

/-- The counter and the arithmetic failures together give the exact return
probability of failure in this finite experiment. -/
theorem checkedCall_failure_formula (μ : PMF CandidateOutcome) (j : ℕ) :
    prob (checkedCall μ j) {.arithmeticFailure} =
      (∑ i ∈ Finset.range j, prob μ {.retry}^i * prob μ {.arithmeticFailure}) +
      prob μ {.retry}^j := by
  induction j with
  | zero => simp [prob, PMF.toOuterMeasure_apply_singleton, checkedCall]
  | succ j ih =>
    rw [checkedCall_failure_succ, ih, Finset.sum_range_succ', pow_succ, mul_add, Finset.mul_sum]
    simp_rw [pow_succ]
    have e : ∀ i : ℕ, prob μ {.retry} * (prob μ {.retry} ^ i * prob μ {.arithmeticFailure}) =
        prob μ {.retry} ^ i * prob μ {.retry} * prob μ {.arithmeticFailure} := fun _ => by ring
    simp_rw [e]
    ring

/-- The geometric survival function before imposing the counter limit. -/
theorem geometric_call_tail (μ : PMF CandidateOutcome) (hr : prob μ {.retry} ≤ 11/5000) :
    QueryRetry.CallTail (fun j => prob μ {.retry} ^ j) := by
  refine ⟨fun j => pow_nonneg (prob_nonneg _ _) _, pow_zero _, fun j => ?_⟩
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left hr (pow_nonneg (prob_nonneg _ _) _)

/-- Including the checked final counter value, a call with a fixed request and
fresh independent attempts fails with probability below 2^(-868). -/
theorem checkedCall_failure (k : ForgeryBound.ReturnedKey n) (ctx : AttemptCtx)
    (hv : ValidContext k ctx) (hr : prob (saltAtt (attQd k.S k.t) ctx) {.retry} ≤ 11/5000) :
    prob (checkedCall (saltAtt (attQd k.S k.t) ctx) (2^64-1)) {.arithmeticFailure} < 1/2^868 := by
  let μ := saltAtt (attQd k.S k.t) ctx
  have h := geometric_call_tail μ hr
  refine h.failure (arith := fun i => prob μ {.retry}^i * prob μ {.arithmeticFailure})
    (fun i => mul_nonneg (pow_nonneg (prob_nonneg _ _) _) (prob_nonneg _ _))
    (fun i => mul_le_mul_of_nonneg_left (salted_arithmetic k ctx hv)
      (pow_nonneg (prob_nonneg _ _) _)) ?_
  rw [checkedCall_failure_formula]
  refine add_le_add ?_ le_rfl
  exact (h.summable.mul_right _).sum_le_tsum _ fun _ _ =>
    mul_nonneg (pow_nonneg (prob_nonneg _ _) _) (prob_nonneg _ _)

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
