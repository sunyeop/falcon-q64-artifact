/-
Comparing a stream-fed execution with the mathematical signing oracle.
Only the *attempt prefix* pays for exceptional traversals. The conclusion
concerns exactly q completed calls, including failures and retry counts.
-/
import FalconQ64.Math.FullQueryProcess

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustQueries (Reply replies)
open FalconQ64.Math.SigningQueries

/-- Adaptive total variation accumulation for a common observation rule.
Per-attempt laws can depend on the entire list of completed replies. -/
theorem observed_tv {δ : ℝ} (r a : Requests) (htv : ∀ obs, tvPMF (r obs) (a obs) ≤ δ)
    (N : ℕ) :
    tvPMF (seqDist (r ∘ replies) N []) (seqDist (a ∘ replies) N []) ≤ (N : ℝ) * δ := by
  unfold tvPMF
  rw [seqDist_dens_eq, seqDist_dens_eq]
  have h := tvDist_seqDens_le (fun hist => dens (r (replies hist)))
    (fun hist => dens (a (replies hist))) (fun _ => dens_isProb _) (fun _ => dens_isProb _)
    (fun _ => δ) N [] (fun hist _ _ => htv (replies ([] ++ hist)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h

/-- Pay the one-step discrepancy only over N comparison attempts. The
actual checked calls may take more attempts, and a query may fail. -/
theorem charged_prefix {Ω : Type} (μ : PMF Ω) (r a : Ω → Requests) {δ : ℝ}
    (htv : ∀ ω obs, tvPMF (r ω obs) (a ω obs) ≤ δ)
    (N q : ℕ) (hq : q ≤ queryLimit) (F : Set (Ω × List Reply)) :
    prob (calls μ (fun ω => checked (r ω)) q) F ≤
      prob (experiment μ fun ω => seqDist (a ω ∘ replies) N [])
        (withLimitEvents (firstReplies q F)) + (N : ℝ) * δ := by
  refine (calls_le_with_limits μ r _ (fun ω => checked_advances (r ω)) N q hq F).trans ?_
  exact prob_experiment_le_add μ _ _ _ fun ω => observed_tv (r ω) (a ω) (htv ω) N

end FalconQ64.Math.FullQueryProcess
