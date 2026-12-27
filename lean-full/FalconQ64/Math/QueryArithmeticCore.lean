/-
Shared arithmetic checks and checked-counter recursion. The pointwise
input to the salt average can come from either sampler and any valid
comparison, including a virtual Gaussian on all integer coordinates.
-/
import FalconQ64.Math.IntegerReference
import FalconQ64.Math.QueryRetry

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace FalconQ64.Math.QueryArithmetic

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.Output (CandidateOutcome)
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

/-- For either comparison it suffices to use the coarse divergence 1/1000 bit. -/
theorem step_summable {ι : Type} (Q P : PMF ι) (E : Set ι) {α lam b : ℝ}
    (ha : 1 < α) (hs : Summable fun i => dens Q i ^ α * dens P i ^ (1-α))
    (hac : Q.support ⊆ P.support)
    (hd : renyiBitPMF α Q P ≤ 1/1000) (hp : prob P E ≤ (2:ℝ)^(-lam))
    (hb : b ≤ (lam - 1/1000) * (1 - 1/α)) : prob Q E ≤ (2:ℝ)^(-b) := by
  have hx : 0 ≤ 1 - 1/α := by
    have : 1 / α ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  refine (event_transfer_pmf ha Q P hac hs hd E).trans ?_
  refine (Real.rpow_le_rpow (mul_nonneg (by positivity) (prob_nonneg P E))
    (mul_le_mul_of_nonneg_left hp (by positivity)) hx).trans ?_
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Well-formed contexts form targets from the salt and coefficients modulo q. -/
def ValidContext (k : ForgeryBound.ReturnedKey n) (ctx : AttemptCtx) : Prop :=
  ∀ salt st, ctx salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf k.t salt c

/-- Averaging over the fresh salt keeps the per-attempt arithmetic bound. -/
theorem salted_arithmetic_le (k : ForgeryBound.ReturnedKey n) (ctx : AttemptCtx)
    (hv : ValidContext k ctx) (Q : SignTarget → PMF CandidateOutcome)
    {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ salt (c : Fin n → Fin 12289),
      prob (Q (signTargetOf k.t salt c)) {.arithmeticFailure} ≤ b) :
    prob (saltAtt Q ctx) {.arithmeticFailure} ≤ b := by
  let f := DirectRetry.saltKernel Q ctx
  have h (salt : List ℕ) : f salt .arithmeticFailure ≤ ENNReal.ofReal b := by
    dsimp only [f, DirectRetry.saltKernel]
    cases he : ctx salt with
    | none => simp
    | some st =>
      obtain ⟨c,rfl⟩ := hv salt st he
      have hp := ha salt c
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
    (ENNReal.toReal_ofReal hb)

theorem salted_arithmetic_of_target (k : ForgeryBound.ReturnedKey n) (ctx : AttemptCtx)
    (hv : ValidContext k ctx) (Q : SignTarget → PMF CandidateOutcome)
    (ha : ∀ salt (c : Fin n → Fin 12289),
      prob (Q (signTargetOf k.t salt c)) {.arithmeticFailure} ≤ 1 / 2^869) :
    prob (saltAtt Q ctx) {.arithmeticFailure} ≤ 1 / 2^869 :=
  salted_arithmetic_le k ctx hv Q (by positivity) ha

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
theorem checkedCall_failure_of_arithmetic (μ : PMF CandidateOutcome)
    (ha : prob μ {.arithmeticFailure} ≤ 1/2^869) (hr : prob μ {.retry} ≤ 11/5000) :
    prob (checkedCall μ (2^64-1)) {.arithmeticFailure} < 1/2^868 := by
  have h := geometric_call_tail μ hr
  refine h.failure (arith := fun i => prob μ {.retry}^i * prob μ {.arithmeticFailure})
    (fun i => mul_nonneg (pow_nonneg (prob_nonneg _ _) _) (prob_nonneg _ _))
    (fun i => mul_le_mul_of_nonneg_left ha
      (pow_nonneg (prob_nonneg _ _) _)) ?_
  rw [checkedCall_failure_formula]
  refine add_le_add ?_ le_rfl
  exact (h.summable.mul_right _).sum_le_tsum _ fun _ _ =>
    mul_nonneg (pow_nonneg (prob_nonneg _ _) _) (prob_nonneg _ _)

end FalconQ64.Math.QueryArithmetic
