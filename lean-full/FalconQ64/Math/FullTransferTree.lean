/-
Full paper b4413e1, Theorem 4 and eq:attempt-composition.
The intermediate traversal and the ideal traversal both sample over ℤ.
The common output map includes the fixed-point reconstruction and gates.
-/
import FalconQ64.Math.FullTransferBounds
import FalconQ64.Math.FullGaussianTree

set_option autoImplicit false

namespace FalconQ64.Math.FullTransfer

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (directGamma saltAtt AttemptCtx)
open FalconQ64.Math.CandidateDist FalconQ64.Math.FullGaussian

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- The Gaussian comparison with its absolute continuity and summability
evidence, before applying the candidate output map. -/
theorem candidate_V_P (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) :
    Comparison (directGamma (degOf n)) (xHat (degOf n))
      (distV S t tg) (distP f g F G tg) :=
  ⟨FullGaussian.distV_support hS tg, FullGaussian.candidate_tree_summable hS tg,
    FullGaussian.candidate_tree_renyi hS tg⟩

/-- Apply the same output map to both laws, including the failure branch. -/
theorem attV_P (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) :
    Comparison (directGamma (degOf n)) (xHat (degOf n))
      (attV S t st) (Theorem5.attP S t f g F G st) :=
  (candidate_V_P hS st.tg).map (gamma_gt _) (candidateMap S t st)

/-- The second comparison of eq:attempt-composition in bits, for a fixed key. -/
theorem transcript_V_P (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome) (N : ℕ) :
    renyiBitPMF (directGamma (degOf n)) (transcriptDist req (saltAtt (attV S t)) pad N)
      (transcriptDist req (saltAtt (Theorem5.attP S t f g F G)) pad N) ≤
      (N : ℝ) * xHat (degOf n) / Real.log 2 :=
  (transcript (gamma_gt _) (xHat_nonneg _) (attV_P hS) req pad N).bits

end FalconQ64.Math.FullTransfer
