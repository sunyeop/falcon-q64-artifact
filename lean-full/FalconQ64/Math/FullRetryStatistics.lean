/-
The observable output and retry count of a full signing call. The underlying
PMFs count all terminating paths, including checked-counter exhaustion.
-/
import FalconQ64.Math.FullRetryCall
import FalconQ64.Math.FullRetryHash
import FalconQ64.Math.FullRetrySlack
import FalconQ64.Math.FullQueryProcess
import FalconQ64.Math.FullTransferStream

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.QueryRetry
open FalconQ64.Math.QueryArithmetic (checkedCall)
open FalconQ64.Math.QueryHash (context Terminates)
open FalconQ64.Math.IntegerReference (attInt)

/-- The independent-attempt recursion determines the whole observable law. -/
theorem ordinaryTrace_unique (μ : PMF CandidateOutcome) (hr : prob μ {.retry} < 1)
    (ν : PMF Reply) (he : ν = advance μ ν) : ν = ordinaryTrace μ hr := by
  ext ⟨j,o⟩
  induction j with
  | zero => rw [he, advance_zero, ordinaryTrace_apply, pow_zero, one_mul]
  | succ j ih =>
    rw [he, advance_succ, ih, ordinaryTrace_apply, ordinaryTrace_apply, pow_succ', mul_assoc]

/-- Before reaching the last counter value, the disclosed count is the
number of preceding retries and the terminal outcome has its ordinary mass. -/
theorem checkedTrace_before (μ : PMF CandidateOutcome) (j k : ℕ) (o : CandidateOutcome)
    (hk : k < j) : checkedTrace μ j (k,o) = (μ .retry)^k * responseMass μ o := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    cases k with
    | zero => rw [checkedTrace, advance_zero, pow_zero, one_mul]
    | succ k => rw [checkedTrace, advance_succ, ih k (by omega), pow_succ', mul_assoc]

/-- Even a last attempt with a valid candidate must report failure. -/
theorem checkedTrace_final (μ : PMF CandidateOutcome) (j : ℕ) :
    checkedTrace μ j (j,.arithmeticFailure) = (μ .retry)^j := by
  induction j with
  | zero => simp [checkedTrace]
  | succ j ih => rw [checkedTrace, advance_succ, ih, pow_succ']

/-- Forgetting the retry count gives exactly the checked result distribution. -/
theorem checkedTrace_outcome (μ : PMF CandidateOutcome) (j : ℕ) :
    (checkedTrace μ j).map Prod.snd = checkedCall μ j := by
  induction j with
  | zero => rw [checkedTrace, checkedCall, PMF.pure_map]
  | succ j ih =>
    rw [checkedTrace, advance, PMF.map_bind, checkedCall]
    congr 1
    funext o
    by_cases ho : o = .retry
    · rw [ite_eq_left ho, ite_eq_left ho, PMF.map_comp]
      exact ih
    · rw [ite_eq_right ho, ite_eq_right ho, PMF.pure_map]

theorem checkedTrace_no_retry (μ : PMF CandidateOutcome) (j : ℕ)
    (x : Reply) (hx : x ∈ (checkedTrace μ j).support) : x.2 ≠ .retry := by
  intro hr
  apply QueryArithmetic.checkedCall_no_retry μ j
  rw [← checkedTrace_outcome, PMF.support_map]
  exact ⟨x, hx, hr⟩

/-- Returning failure and returning a signature partition completed calls.
An unfinished chain of retries is never counted as a successful call. -/
theorem accept_gt_of_failure (ν : PMF Reply) (hc : ∀ x ∈ ν.support, x.2 ≠ .retry)
    (hf : prob ν {x | x.2 = .arithmeticFailure} < 1 / 2^868) :
    1 - 1 / 2^868 < prob ν {x | ∃ sig, x.2 = .accept sig} := by
  let F : Set Reply := {x | x.2 = .arithmeticFailure}
  have he : prob ν {x | ∃ sig, x.2 = .accept sig} = prob ν Fᶜ := by
    apply FullRegular.prob_congr_support
    intro x hx
    have hn := hc x hx
    cases h : x.2 <;> simp [F, h] at hn ⊢
  rw [he, sub_lt_iff_lt_add, add_comm]
  exact (FullQueryProcess.prob_add_compl ν F).symm.trans_lt (add_lt_add_of_lt_of_le hf le_rfl)

/-- The tail probability and the expectation of the actual PMF, with J
the reported retry count plus one. -/
structure CallBound (ν : PMF Reply) : Prop where
  tail : ∀ k, reach ν k ≤ (11/5000 : ℝ)^k
  summable : Summable (fun x => dens ν x * ((x.1 : ℝ) + 1))
  mean : meanAttempts ν ≤ 1 / (1 - 11/5000)
  mean_lt : meanAttempts ν < 100221 / 100000

theorem callBound_of_tail (ν : PMF Reply) (h : CallTail (reach ν)) :
    CallBound ν := by
  obtain ⟨hs, he⟩ := meanAttempts_eq_sum ν h.summable
  exact ⟨h.le_pow, hs, he.trans_le h.mean.1, he.trans_lt h.mean.2⟩

theorem ordinaryTrace_callBound (μ : PMF CandidateOutcome) (hr : prob μ {.retry} ≤ 11/5000)
    (hlt : prob μ {.retry} < 1) :
    CallBound (ordinaryTrace μ hlt) := by
  apply callBound_of_tail
  rw [show reach (ordinaryTrace μ hlt) = (fun j => prob μ {.retry} ^ j) from
    funext (ordinaryTrace_reach μ hlt)]
  exact QueryArithmetic.geometric_call_tail μ hr

theorem checkedTrace_callBound (μ : PMF CandidateOutcome) (hr : prob μ {.retry} ≤ 11/5000)
    (j : ℕ) : CallBound (checkedTrace μ j) := by
  have hlt : prob μ {.retry} < 1 := hr.trans_lt (by norm_num)
  apply callBound_of_tail
  refine ⟨fun _ => ENNReal.toReal_nonneg, reach_zero _, fun k => ?_⟩
  rw [checkedTrace_reach μ hlt]
  by_cases hk : k+1 ≤ j
  · rw [ite_eq_left hk, checkedTrace_reach μ hlt, ite_eq_left (by omega), pow_succ]
    exact mul_le_mul_of_nonneg_left hr (pow_nonneg (prob_nonneg _ _) _)
  · rw [ite_eq_right hk]
    exact mul_nonneg ENNReal.toReal_nonneg (by norm_num)

/-- Proposition 3 for the two response PMFs of one request. The first-attempt
bounds are strict. The ideal call has no finite counter, while the final
checked attempt of the fixed-point call always returns failure. -/
structure SigningSuccess (n : ℕ) (I Q : PMF CandidateOutcome) : Prop where
  first_ideal : prob I {.retry} < firstLimit n
  first_fixed : prob Q noSignature < firstLimit n
  range_failure : prob Q {.arithmeticFailure} ≤ 1 / 2^869
  ideal_lt_one : prob I {.retry} < 1
  ideal : CallBound (ordinaryTrace I ideal_lt_one)
  ideal_accept : prob (ordinaryTrace I ideal_lt_one) {x | ∃ sig, x.2 = .accept sig} = 1
  fixed : CallBound (checkedTrace Q (2^64-1))
  fixed_failure : prob (checkedTrace Q (2^64-1)) {x | x.2 = .arithmeticFailure} < 1 / 2^868

variable {n : ℕ}

theorem SigningSuccess.fixed_accept {I Q : PMF CandidateOutcome} (h : SigningSuccess n I Q) :
    1 - 1 / 2^868 < prob (checkedTrace Q (2^64-1)) {x | ∃ sig, x.2 = .accept sig} :=
  accept_gt_of_failure _ (checkedTrace_no_retry _ _) h.fixed_failure

/-- Any observed attempt is allowed to disagree with its mathematical
outcome on the bounded exceptional-coordinate event. Neither a range
failure nor a failed evaluation is dropped by conditioning. -/
theorem observed_attempt_bounds (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M)
    (R : PMF CandidateOutcome)
    (htv : tvPMF R (saltAtt (attempt k Q) (context k X M)) ≤ (2:ℝ)^(-(1783:ℝ))) :
    prob R noSignature < firstLimit n ∧ prob R {.arithmeticFailure} ≤ 1 / 2^869 := by
  have hfirst := first_attempt_with_margin k Q hQ hT X M ht hp
  refine ⟨(event_tv _ _ _ (htv.trans irregular_le_first_margin)).trans_lt hfirst.2, ?_⟩
  have ha := QueryArithmetic.salted_arithmetic_le k _ (valid_context k X M) (attempt k Q)
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) (arithmetic_with_margin k Q hQ hT)
  exact (event_of_tv {.arithmeticFailure} htv).trans
    ((add_le_add ha le_rfl).trans arithmetic_margin)

/-- Use first-attempt and arithmetic bounds for the actual observed attempt
law. All its fresh instances have the same request. -/
theorem signing_success_of_per_attempt (I R : PMF CandidateOutcome)
    (hi : prob I {.retry} < firstLimit n) (hf : prob I {.arithmeticFailure} = 0)
    (hr : prob R noSignature < firstLimit n) (ha : prob R {.arithmeticFailure} ≤ 1 / 2^869) :
    SigningSuccess n I R := by
  have hrI := hi.le.trans (firstLimit_le n)
  have hrR := (retry_le_noSignature R).trans (hr.le.trans (firstLimit_le n))
  have hlt := hrI.trans_lt (by norm_num : (11:ℝ)/5000 < 1)
  refine ⟨hi, hr, ha, hlt, ordinaryTrace_callBound _ hrI hlt,
    ordinaryTrace_accept _ hlt hf, checkedTrace_callBound _ hrR _, ?_⟩
  have hchecked := QueryArithmetic.checkedCall_failure_of_arithmetic _ ha hrR
  rw [← checkedTrace_outcome, prob, PMF.toOuterMeasure_map_apply] at hchecked
  exact hchecked

theorem signing_success_of_tv_comparisons (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M)
    (R : PMF CandidateOutcome)
    (htv : tvPMF R (saltAtt (attempt k Q) (context k X M)) ≤ (2:ℝ)^(-(1783:ℝ))) :
    SigningSuccess n (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (context k X M)) R := by
  obtain ⟨hr,ha⟩ := observed_attempt_bounds k Q hQ hT X M ht hp R htv
  exact signing_success_of_per_attempt _ _
    (first_attempt_with_margin k Q hQ hT X M ht hp).1
    (ideal_no_failure k _ (valid_context k X M)) hr ha

/-- The upper bounds are uniform in the key and message representative at
this history. The probability space only resamples the independent attempts. -/
theorem signing_success_of_comparisons (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M) :
    SigningSuccess n
      (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (context k X M))
      (saltAtt (attempt k Q) (context k X M)) := by
  have hv := valid_context k X M
  have hfirst := first_attempt_of_comparisons k Q hQ hT X M ht hp
  have ha := QueryArithmetic.salted_arithmetic_of_target k _ hv (attempt k Q)
    (fun salt c => (arithmetic_at_target_of_comparisons k Q hQ hT salt c).le)
  exact signing_success_of_per_attempt _ _ hfirst.1 (ideal_no_failure k _ hv) hfirst.2 ha

end FalconQ64.Math.FullRetry
