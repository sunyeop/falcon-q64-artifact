/-
Full paper b4413e1, orders and units in equation eq:attempt-composition.
The 128-draw shared bound is below the per-coordinate parameter in either
degree, so subsequent comparisons use the same parameter for both variants.
-/
import FalconQ64.Math.FullTransferBase
import FalconQ64.Math.FullGaussianModel
import FalconQ64.Math.FullLeaf

set_option autoImplicit false

namespace FalconQ64.Math.FullTransfer

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (directGamma saltAtt AttemptCtx)
open FalconQ64.Math.CandidateDist FalconQ64.Math.FullGaussian

theorem beta_gt (dg : Degree) : 1 < (FullLeaf.betaN dg : ℝ) := by
  cases dg <;> norm_num [FullLeaf.betaN]

theorem gamma_gt (dg : Degree) : 1 < (directGamma dg : ℝ) := by
  cases dg <;> norm_num [directGamma]

theorem xHat_nonneg (dg : Degree) : 0 ≤ xHat dg := by
  unfold xHat
  positivity

theorem delta_nonneg (dg : Degree) : 0 ≤ FullLeaf.delta dg := by
  cases dg <;> norm_num [FullLeaf.delta]

theorem shared_delta_le (dg : Degree) : 7 / 2 ^ 81 ≤ FullLeaf.delta dg := by
  cases dg <;> norm_num [FullLeaf.delta]

theorem candidate_bound_nonneg (n : ℕ) :
    0 ≤ 2 * (n : ℝ) * FullLeaf.delta (degOf n) :=
  mul_nonneg (by positivity) (delta_nonneg _)

/-- Equation eq:attempt-composition for either per-target candidate kernel.
The number `N` here is an attempt budget, with both a signature and a failure
counting as completed calls and with deterministic padding after stopping. -/
theorem transcript_Q_V {n : ℕ} {S : Tables} {t : Storage.ExpandedKey}
    {attQ : SignTarget → PMF CandidateOutcome}
    (hc : ∀ st, Comparison (FullLeaf.betaN (degOf n)) (2 * (n : ℝ) * FullLeaf.delta (degOf n))
      (attQ st) (attV S t st))
    (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome) (N : ℕ) :
    Comparison (FullLeaf.betaN (degOf n)) ((N : ℝ) * (2 * n) * FullLeaf.delta (degOf n))
      (transcriptDist req (saltAtt attQ) pad N) (transcriptDist req (saltAtt (attV S t)) pad N) := by
  exact (transcript (beta_gt _) (candidate_bound_nonneg n) hc req pad N).mono (le_of_eq (by ring))

end FalconQ64.Math.FullTransfer
