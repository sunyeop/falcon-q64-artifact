/-
Full paper b4413e1, Proposition 2 and eq:attempt-composition.
Every step uses its own high 16 bits and low 64 bits.
-/
import FalconQ64.Math.FullTransferBounds
import FalconQ64.Math.FullTransferCandidate
import FalconQ64.Math.FullLeafIndependent

set_option autoImplicit false

namespace FalconQ64.Math.FullTransfer

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (directGamma saltAtt AttemptCtx)
open FalconQ64.Math.CandidateDist FalconQ64.Math.FullGaussian
open FalconQ64.Spec.IndependentSigner (distQd attQd)

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- The per-draw law of the independent 80-bit sampler, composed over the
entire candidate using its actual computed centers and stored widths. -/
theorem candidate_independent_V (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) :
    Comparison (FullLeaf.betaN (degOf n)) (2 * (n : ℝ) * FullLeaf.delta (degOf n))
      (distQd S t tg) (distV S t tg) :=
  candidate_independent_of_steps hS tg (beta_gt _) (delta_nonneg _)
    (FullLeafIndependent.divergence (degOf n))

/-- The independent comparison survives the range check and candidate gates. -/
theorem att_independent_V (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) :
    Comparison (FullLeaf.betaN (degOf n)) (2 * (n : ℝ) * FullLeaf.delta (degOf n))
      (attQd S t st) (attV S t st) :=
  (candidate_independent_V hS st.tg).map (beta_gt _) (candidateMap S t st)

/-- The first comparison of eq:attempt-composition, in bits. -/
theorem transcript_independent_V (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome) (N : ℕ) :
    renyiBitPMF (FullLeaf.betaN (degOf n)) (transcriptDist req (saltAtt (attQd S t)) pad N)
      (transcriptDist req (saltAtt (attV S t)) pad N) ≤
      (N : ℝ) * (2 * n) * FullLeaf.delta (degOf n) / Real.log 2 :=
  (transcript_Q_V (att_independent_V hS) req pad N).bits

end FalconQ64.Math.FullTransfer
