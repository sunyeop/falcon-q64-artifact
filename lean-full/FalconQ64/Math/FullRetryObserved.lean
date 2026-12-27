/-
Lifting the exceptional-coordinate coupling to the true checked call.
A fresh tape is supplied to an attempt at every transition. Private state
may include the attempt index and the workspace left by previous retries.
-/
import FalconQ64.Math.FullRetryIndexed
import FalconQ64.Math.FullRetryStatistics

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.QueryRetry (CallTail noSignature retry_le_noSignature)
open FalconQ64.Math.QueryHash (context Terminates)
open FalconQ64.Math.FullQueryProcess (traceWithExit lastCounter)

variable {σ α : Type} {n : ℕ}

/-- First-attempt bounds and the actual checked-call statistics for any
starting state. The counter is reset at each new signing query. -/
structure CheckedSuccess (n : ℕ) (step : Transition σ) (s : σ) : Prop where
  first : prob (marginal step s) noSignature < firstLimit n
  range_failure : prob (marginal step s) {.arithmeticFailure} ≤ 1 / 2^869
  call : CallBound (checkedWithState step (2^64-1) s)
  failure : prob (checkedWithState step (2^64-1) s) {x | x.2 = .arithmeticFailure} < 1 / 2^868

theorem CheckedSuccess.accept {step : Transition σ} {s : σ} (h : CheckedSuccess n step s) :
    1 - 1 / 2^868 < prob (checkedWithState step (2^64-1) s) {x | ∃ sig, x.2 = .accept sig} :=
  accept_gt_of_failure _ (checkedWithState_no_retry _ _ _) h.failure

theorem checkedSuccess_of_bounds (step : Transition σ)
    (h : ∀ s, prob (marginal step s) noSignature < firstLimit n ∧
      prob (marginal step s) {.arithmeticFailure} ≤ 1 / 2^869) (s : σ) :
    CheckedSuccess n step s := by
  have hr (t : σ) : prob (marginal step t) {.retry} ≤ 11/5000 :=
    (retry_le_noSignature _).trans ((h t).1.le.trans (firstLimit_le n))
  obtain ⟨hs, hm⟩ := checkedWithState_mean step (by norm_num) (by norm_num) hr (2^64-1) s
  refine ⟨(h s).1, (h s).2, ⟨checkedWithState_tail step (by norm_num) hr _ _, hs,
      hm, hm.trans_lt (by norm_num)⟩, ?_⟩
  have hc : CallTail (fun i => (11/5000 : ℝ)^i) :=
    ⟨fun _ => by positivity, pow_zero _, fun i => (pow_succ _ i).le⟩
  have hf := checkedWithState_failure step (by norm_num) (by norm_num) (by norm_num) hr
    (fun t => (h t).2) (2^64-1) s
  exact (hf.trans (add_le_add le_rfl hc.counter)).trans_lt (by norm_num)

/-- Uniform control of the observed attempt at each private state suffices.
No independence of the observed outcome and the retained state is assumed. -/
theorem checkedSuccess_of_tv_comparisons (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M)
    (tape : PMF α) (observe : σ → α → CandidateOutcome) (next : σ → α → σ)
    (htv : ∀ s, tvPMF (tape.map (observe s)) (saltAtt (attempt k Q) (context k X M)) ≤
      (2:ℝ)^(-(1783:ℝ))) (s : σ) :
    CheckedSuccess n (tapeStep tape observe next) s := by
  refine checkedSuccess_of_bounds _ (fun t => ?_) s
  rw [tapeStep_marginal]
  exact observed_attempt_bounds k Q hQ hT X M ht hp _ (htv t)

/-- Public result of the checked call in the adaptive process. State on
exit is retained by that process but hidden from the requester. -/
noncomputable def publicTrace (step : ℕ → Transition σ) (s : σ) : PMF Reply :=
  (traceWithExit step 0 lastCounter s).map Prod.fst

structure PublicSuccess (ν : PMF Reply) : Prop where
  call : CallBound ν
  failure : prob ν {x | x.2 = .arithmeticFailure} < 1 / 2^868
  accept : 1 - 1 / 2^868 < prob ν {x | ∃ sig, x.2 = .accept sig}

/-- The bounds concern only ordinary attempt indices. No hypothesis is
needed at the checked final index or outside the 64-bit counter range. -/
theorem publicSuccess_of_bounds (step : ℕ → Transition σ)
    (h : ∀ i, i < lastCounter → ∀ s,
      prob (marginal (step i) s) noSignature < firstLimit n ∧
      prob (marginal (step i) s) {.arithmeticFailure} ≤ 1 / 2^869) (s : σ) :
    PublicSuccess (publicTrace step s) := by
  let clipped := fun i => if i < lastCounter then step i else step 0
  have ha : CheckedSuccess n (indexStep clipped) (0,s) := by
    apply checkedSuccess_of_bounds
    rintro ⟨i,t⟩
    rw [marginal_indexStep]
    unfold clipped
    split
    · exact h i (by assumption) t
    · exact h 0 (by norm_num [lastCounter]) t
  unfold publicTrace
  rw [traceWithExit_fst_of_agree step clipped 0 lastCounter s (fun i _ hi => by
    unfold clipped
    rw [ite_eq_left (show i < lastCounter by omega)])]
  exact ⟨ha.call, ha.failure, ha.accept⟩

end FalconQ64.Math.FullRetry
