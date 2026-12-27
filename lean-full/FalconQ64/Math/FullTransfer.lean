/-
Full paper, candidate comparison and eq:attempt-composition for either
sampler profile. All three laws use the same key and target sequence.
The normalizations in the intermediate traversal run over the integers.
-/
import FalconQ64.Math.FullTransferMode
import FalconQ64.Math.FullTransferShared
import FalconQ64.Math.FullTransferIndependent
import FalconQ64.Math.FullTransferTree

set_option autoImplicit false

namespace FalconQ64.Math.FullRegular

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (directGamma AttemptCtx saltAtt)
open FalconQ64.Math.CandidateDist (degOf distP)
open FalconQ64.Math.FullGaussian (attV distV xHat)
open FalconQ64.Math.FullTransfer (Comparison beta_gt)
open FalconQ64.Math.FullLeaf (betaN delta)

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

theorem law_V (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target) :
    Comparison (betaN (degOf n)) (2 * (n : ℝ) * delta (degOf n))
      (law v S t tg) (distV S t tg) := by
  cases v
  · exact FullTransfer.candidate_shared_V hS tg
  · exact FullTransfer.candidate_independent_V hS tg

theorem att_V (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (st : SignTarget) :
    Comparison (betaN (degOf n)) (2 * (n : ℝ) * delta (degOf n))
      (attQd v S t st) (attV S t st) :=
  (law_V v hS st.tg).map (beta_gt _) (candidateMap S t st)

/-- Both distributional comparisons for an arbitrary candidate target.
The source of the second comparison is exactly the target of the first. -/
theorem candidate_comparisons (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target) :
    Comparison (betaN (degOf n)) (2 * (n : ℝ) * delta (degOf n))
      (law v S t tg) (distV S t tg) ∧
    Comparison (directGamma (degOf n)) (xHat (degOf n))
      (distV S t tg) (distP f g F G tg) :=
  ⟨law_V v hS tg, FullTransfer.candidate_V_P hS tg⟩

/-- The two inequalities in eq:attempt-composition, in bits. The request
selects the next context from the complete earlier attempt history. N
counts attempts and permits deterministic padding after stopping. -/
theorem attempt_composition (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome) (N : ℕ) :
    let P := transcriptDist req (saltAtt (Theorem5.attP S t f g F G)) pad N
    let V := transcriptDist req (saltAtt (attV S t)) pad N
    let Q := transcriptDist req (saltAtt (attQd v S t)) pad N
    renyiBitPMF (directGamma (degOf n)) V P ≤
      N * xHat (degOf n) / Real.log 2 ∧
    renyiBitPMF (betaN (degOf n)) Q V ≤
      (N : ℝ) * (2 * n) * delta (degOf n) / Real.log 2 :=
  ⟨FullTransfer.transcript_V_P hS req pad N,
    (FullTransfer.transcript_Q_V (att_V v hS) req pad N).bits⟩

end FalconQ64.Math.FullRegular
