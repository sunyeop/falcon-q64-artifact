/-
Full paper b4413e1, Proposition 3. Theorem 4 discharges the common tree
comparison. The remaining per-sampler comparison is supplied by the two
instances in FullRetryShared and FullRetryIndependent.
-/
import FalconQ64.Math.FullRetryObserved
import FalconQ64.Math.FullTransferTree

set_option autoImplicit false

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Math.GateEvents (signTargetOf)
open FalconQ64.Math.IntegerReference (attInt)
open FalconQ64.Math.QueryHash (context Terminates)

variable {n : ℕ}

theorem tree_comparison (k : ForgeryBound.ReturnedKey n) : TreeComparison k :=
  FullTransfer.candidate_V_P k.setup

theorem tv_at_target (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (st : SignTarget) :
    tvPMF (attempt k Q st) (attInt k.S k.t k.f k.g k.F k.G st) < 1 / 2^33 :=
  (tv_at_target_of_comparisons k Q hQ (tree_comparison k) st).trans_lt
    (tvLimit_lt n k.setup.key.deg)

theorem arithmetic_at_target (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (attempt k Q (signTargetOf k.t salt c)) {.arithmeticFailure} < 1 / 2^869 :=
  arithmetic_at_target_of_comparisons k Q hQ (tree_comparison k) salt c

theorem irregular_at_target (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (Q (signTargetOf k.t salt c).tg) {zs | ¬ NoReconException k.t.n zs} ≤
      (2 : ℝ) ^ (-(1783 : ℝ)) :=
  irregular_at_target_of_comparisons k Q hQ (tree_comparison k) salt c

theorem retry_comparison (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M) :
    QueryRetry.RetryComparison n
      (prob (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (context k X M)) {.retry})
      (prob (saltAtt (attempt k Q) (context k X M)) {.retry}) :=
  retry_comparison_of_comparisons k Q hQ (tree_comparison k) X M ht hp

theorem signing_success (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M) :
    SigningSuccess n
      (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (context k X M))
      (saltAtt (attempt k Q) (context k X M)) :=
  signing_success_of_comparisons k Q hQ (tree_comparison k) X M ht hp

/-- Transfer Proposition 3 to the observable outcome of a translated
attempt under the TV bound provided by the exceptional-coordinate coupling. -/
theorem signing_success_of_tv (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M)
    (R : PMF Output.CandidateOutcome)
    (htv : tvPMF R (saltAtt (attempt k Q) (context k X M)) ≤ (2:ℝ)^(-(1783:ℝ))) :
    SigningSuccess n (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (context k X M)) R :=
  signing_success_of_tv_comparisons k Q hQ (tree_comparison k) X M ht hp R htv

/-- The checked-call version allows discarded attempt data to affect the
next private buffer or reader. Each attempt is given an independent tape. -/
theorem checked_success_of_tv {σ α : Type} (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M)
    (tape : PMF α) (observe : σ → α → Output.CandidateOutcome) (next : σ → α → σ)
    (htv : ∀ s, tvPMF (tape.map (observe s)) (saltAtt (attempt k Q) (context k X M)) ≤
      (2:ℝ)^(-(1783:ℝ))) (s : σ) :
    CheckedSuccess n (tapeStep tape observe next) s :=
  checkedSuccess_of_tv_comparisons k Q hQ (tree_comparison k) X M ht hp tape observe next htv s

/-- A call of the adaptive Rust-facing process. The transition may depend
on the retry index as well as the private state. The TV bound is used only
at indices strictly below the last checked counter value. -/
theorem public_success_of_tv {σ : Type} (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M)
    (step : ℕ → Transition σ)
    (htv : ∀ i, i < FullQueryProcess.lastCounter → ∀ s,
      tvPMF (marginal (step i) s) (saltAtt (attempt k Q) (context k X M)) ≤ (2:ℝ)^(-(1783:ℝ)))
    (s : σ) : PublicSuccess (publicTrace step s) :=
  publicSuccess_of_bounds (n := n) step (fun i hi t =>
    observed_attempt_bounds k Q hQ (tree_comparison k) X M ht hp _ (htv i hi t)) s

end FalconQ64.Math.FullRetry
