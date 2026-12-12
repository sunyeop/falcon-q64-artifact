/-
Adaptive retry count for the PMF transcript used by the signing experiments.
Each prefix can request a different context. A stopped experiment contributes
no further retries. We bound the generating function at 11/10 by induction,
then use the exponential Markov inequality before averaging over keys and coins.
-/
import FalconQ64.Spec.PathDist
import FalconQ64.Spec.Output
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace FalconQ64.Math.QueryTail

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open scoped ENNReal

private noncomputable def avg {α : Type} (μ : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, μ a * f a

private theorem avg_bind {α β : Type} (μ : PMF α) (κ : α → PMF β) (f : β → ℝ≥0∞) :
    avg (μ.bind κ) f = avg μ (fun a => avg (κ a) f) := by
  unfold avg
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]

private theorem avg_pure {α : Type} (x : α) (f : α → ℝ≥0∞) :
    avg (PMF.pure x) f = f x := by
  unfold avg
  rw [tsum_eq_single x]
  · simp
  · intro y h
    simp [PMF.pure_apply, h]

private theorem avg_map {α β : Type} (μ : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    avg (μ.map g) f = avg μ (fun a => f (g a)) := by
  rw [← PMF.bind_pure_comp, avg_bind]
  simp [avg_pure]

private noncomputable def weight (o : CandidateOutcome) : ℝ≥0∞ :=
  if o = .retry then ENNReal.ofReal (11 / 10) else 1

private theorem avg_weight_le (μ : PMF CandidateOutcome)
    (h : prob μ {.retry} ≤ 11 / 5000) :
    avg μ weight ≤ ENNReal.ofReal (1 + 11 / 50000) := by
  rw [prob, PMF.toOuterMeasure_apply_singleton] at h
  have hr := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_toReal (μ.apply_ne_top _)] at hr
  have hx (x : CandidateOutcome) : μ x * weight x =
      μ x + (if x = .retry then μ x * ENNReal.ofReal (1 / 10) else 0) := by
    by_cases h : x = .retry
    · simp only [weight, ite_eq_left h]
      rw [show (11 / 10 : ℝ) = 1 + 1 / 10 by norm_num, ENNReal.ofReal_add
        (by norm_num) (by norm_num), ENNReal.ofReal_one, mul_add, mul_one]
    · simp [weight, h]
  unfold avg
  simp_rw [hx]
  rw [tsum_add, μ.tsum_coe, tsum_eq_single CandidateOutcome.retry]
  · rw [ite_eq_left rfl, show (11 / 50000 : ℝ) = 11 / 5000 * (1 / 10) by norm_num,
        ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by norm_num)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr zero_le)
  · intro x hx
    simp [hx]

private noncomputable def pathWeight (xs : List CandidateOutcome) : ℝ≥0∞ :=
  ENNReal.ofReal (11 / 10) ^ xs.count .retry

private theorem pathWeight_cons (o : CandidateOutcome) (xs : List CandidateOutcome) :
    pathWeight (o :: xs) = weight o * pathWeight xs := by
  by_cases h : o = .retry
  · subst o
    simp [pathWeight, weight, List.count_cons_self, pow_succ, mul_comm]
  · simp [pathWeight, weight, h, List.count_cons_of_ne h]

private theorem seq_moment (κ : Kernel CandidateOutcome)
    (hκ : ∀ pre, prob (κ pre) {.retry} ≤ 11 / 5000) (N : ℕ) (pre : List CandidateOutcome) :
    avg (seqDist κ N pre) pathWeight ≤ ENNReal.ofReal (1 + 11 / 50000) ^ N := by
  induction N generalizing pre with
  | zero => simp [seqDist, avg_pure, pathWeight]
  | succ N ih =>
    rw [seqDist, avg_bind, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (avg_weight_le (κ pre) (hκ pre)) zero_le)
    unfold avg
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun o => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    change avg ((seqDist κ N (pre ++ [o])).map (List.cons o)) pathWeight ≤ _
    rw [avg_map]
    unfold avg
    simp_rw [pathWeight_cons, mul_left_comm _ (weight o) _, ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (ih (pre ++ [o])) zero_le

/-- An adaptive request rule may use a different distribution after every prefix.
The conditional hypothesis is checked only for contexts the rule can request. -/
theorem transcript_retry_moment {T : Type}
    (req : List CandidateOutcome → Option T) (att : T → PMF CandidateOutcome)
    (pad : CandidateOutcome) (N : ℕ) (hpad : pad ≠ .retry)
    (hatt : ∀ hist ctx, req hist = some ctx → prob (att ctx) {.retry} ≤ 11 / 5000) :
    (∑' xs : List CandidateOutcome, transcriptDist req att pad N xs *
      ENNReal.ofReal (11 / 10) ^ xs.count .retry) ≤
      ENNReal.ofReal (1 + 11 / 50000) ^ N := by
  apply seq_moment
  intro pre
  cases h : req pre with
  | some ctx =>
    rw [attemptKernel_some req att pad pre ctx h]
    exact hatt pre ctx h
  | none =>
    rw [attemptKernel_stop req att pad pre h, prob, PMF.toOuterMeasure_pure_apply]
    simp [hpad]
    norm_num

private theorem markov_count (μ : PMF (List CandidateOutcome)) (k : ℕ) :
    μ.toOuterMeasure {xs | k ≤ xs.count .retry} * ENNReal.ofReal (11 / 10) ^ k ≤
      avg μ pathWeight := by
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun xs => ?_
  by_cases h : xs ∈ {xs : List CandidateOutcome | k ≤ xs.count .retry}
  · rw [Set.indicator_of_mem h]
    have hw : 1 ≤ ENNReal.ofReal (11 / 10) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw h) zero_le
  · rw [Set.indicator_of_notMem h, zero_mul]
    exact zero_le

/-- Exponential tail bound for the total number of retries, including retries
in a call that is still in progress after step N. -/
theorem transcript_retry_tail {T : Type}
    (req : List CandidateOutcome → Option T) (att : T → PMF CandidateOutcome)
    (pad : CandidateOutcome) (N k : ℕ) (hpad : pad ≠ .retry)
    (hatt : ∀ hist ctx, req hist = some ctx → prob (att ctx) {.retry} ≤ 11 / 5000)
    (hscalar : (1 + 11 / 50000 : ℝ)^N ≤ (2 : ℝ)^(-(512 : ℝ)) * (11 / 10 : ℝ)^k) :
    prob (transcriptDist req att pad N) {xs | k ≤ xs.count .retry} ≤ (2 : ℝ)^(-(512 : ℝ)) := by
  have h := (markov_count (transcriptDist req att pad N) k).trans
    (transcript_retry_moment req att pad N hpad hatt)
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 11 / 10),
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 + 11 / 50000)] at h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hreal
  exact le_of_mul_le_mul_right (hreal.trans hscalar) (by positivity)

end FalconQ64.Math.QueryTail
