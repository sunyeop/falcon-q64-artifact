/-
Exponential Markov bound for the full-paper comparison window. Retain
the actual ratio and the strict bound at 2^(-512), allowing unused
attempt slots.
-/
import FalconQ64.Math.QueryTail
import FalconQ64.Math.QueryWindow
import FalconQ64.Math.EventTransfer
import FalconQ64.Cert.FullQueryNumbers

set_option autoImplicit false

namespace FalconQ64.Math.FullSigningQueries

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Cert.FullQueryLoss (window window_eq)
open FalconQ64.Math.SigningQueries (queryLimit)
open scoped ENNReal

/-- Upper bound on the probability of at least N−Q_s retries. -/
noncomputable def retryRatio : ℝ :=
  (1 + 11 / 50000 : ℝ)^window / (11 / 10 : ℝ)^(window - queryLimit)

theorem retryRatio_lt : retryRatio < (2 : ℝ)^(-(512 : ℝ)) := by
  unfold retryRatio
  apply (div_lt_iff₀ (by positivity)).mpr
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_pow, Real.log_pow]
  have hu : Real.log (1 + 11 / 50000) ≤ 11 / 50000 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 11 / 50000 by norm_num)]
  have hl : 1 / 11 ≤ Real.log (11 / 10) := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (11 / 10 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [window_eq, queryLimit]
  norm_num
  linarith

variable {Ω T : Type}

/-- A request of none pads the transcript with no retry. The proof
retains retries in the pending call at the end of the window. -/
theorem retry_tail_ratio (req : List CandidateOutcome → Option T)
    (att : T → PMF CandidateOutcome)
    (hr : ∀ hist ctx, req hist = some ctx → prob (att ctx) {.retry} ≤ 11 / 5000) :
    prob (transcriptDist req att .arithmeticFailure window)
      {xs | window - queryLimit ≤ xs.count .retry} ≤ retryRatio := by
  let p := transcriptDist req att .arithmeticFailure window
  let A : Set (List CandidateOutcome) := {xs | window - queryLimit ≤ xs.count .retry}
  have hm : p.toOuterMeasure A * ENNReal.ofReal (11 / 10) ^ (window - queryLimit) ≤
      ENNReal.ofReal (1 + 11 / 50000) ^ window := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine le_trans ?_ (QueryTail.transcript_retry_moment req att .arithmeticFailure window
      (by decide) hr)
    refine tsum_le_tsum fun xs => ?_
    by_cases hx : xs ∈ A
    · rw [Set.indicator_of_mem hx]
      have hw : 1 ≤ ENNReal.ofReal (11 / 10) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hx) zero_le
    · rw [Set.indicator_of_notMem hx, zero_mul]
      exact zero_le
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 11 / 10),
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 + 11 / 50000)] at hm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hreal
  exact (le_div_iff₀ (by positivity)).mpr hreal

/-- Joint tail without conditioning the final statement on a key or
on any realized history. -/
theorem retry_tail_lt (μ : PMF Ω) (req : Ω → List CandidateOutcome → Option T)
    (att : Ω → T → PMF CandidateOutcome)
    (hr : ∀ ω hist ctx, req ω hist = some ctx → prob (att ω ctx) {.retry} ≤ 11 / 5000) :
    prob (experiment μ fun ω => transcriptDist (req ω) (att ω) .arithmeticFailure window)
      {x | window - queryLimit ≤ x.2.count .retry} < (2 : ℝ)^(-(512 : ℝ)) := by
  refine lt_of_le_of_lt ?_ retryRatio_lt
  rw [prob_experiment]
  have hp := dens_isProb μ
  have hs := hp.summable.mul_right retryRatio
  have hm (ω : Ω) := mul_le_mul_of_nonneg_left
    (retry_tail_ratio (req ω) (att ω) (hr ω)) (hp.nonneg ω)
  have he := Summable.of_nonneg_of_le (fun ω => mul_nonneg (hp.nonneg ω)
    (prob_nonneg _ _)) hm hs
  exact (he.tsum_le_tsum hm hs).trans_eq (by rw [tsum_mul_right, hp.tsum_one, one_mul])

end FalconQ64.Math.FullSigningQueries
