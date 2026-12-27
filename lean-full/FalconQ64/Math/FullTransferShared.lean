/-
Full paper b4413e1, Appendix C.5 and eq:attempt-composition.
The only numerical inputs here are proved for the operational 376-byte block.
-/
import FalconQ64.Math.FullTransferBounds
import FalconQ64.Math.FullTransferCandidate
import FalconQ64.Math.FullBlock

set_option autoImplicit false

namespace FalconQ64.Math.FullTransfer

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (directGamma saltAtt AttemptCtx)
open FalconQ64.Math.CandidateDist FalconQ64.Math.FullGaussian
open FalconQ64.Spec.DirectSigner (distQd attQd)

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- Appendix C.5 for the next 128 absolute outputs after any history
of complete blocks of this candidate. The reference uses the computed
parameters at every history and is normalized over all integers. -/
theorem shared_block_divergence (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (cs : List (List ℤ)) (hcs : ∀ c ∈ cs, c.length = DirectGroup.positions)
    (hlt : cs.flatten.length + DirectGroup.positions ≤ 2 * t.n) :
    renyiNatPMF (FullLeaf.betaN (degOf n) : ℝ)
      (DirectTransfer.qBlock S t tg cs) (DirectTransfer.gBlock S t tg cs) < 128 * (7 / 2 ^ 81) :=
  shared_block_of_strict_bound hS tg (beta_gt _) (FullBlock.block_divergence _) cs hcs hlt

/-- Compose the strict signed-block estimate before enlarging the
per-coordinate allowance to the common value for both samplers. -/
theorem candidate_shared_seven (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) :
    Comparison (FullLeaf.betaN (degOf n)) (2 * (n : ℝ) * (7 / 2 ^ 81))
      (distQd S t tg) (distV S t tg) := by
  refine candidate_shared_of_integer_blocks hS tg (beta_gt _) (by norm_num) ?_
  intro cs hcs hlt
  have hpos : (DirectGroup.positions : ℝ) = 128 := by norm_num [DirectGroup.positions]
  rw [hpos]
  exact (shared_block_divergence hS tg cs hcs hlt).le

/-- Shared-reserve distribution on all candidate coordinates. -/
theorem candidate_shared_V (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) :
    Comparison (FullLeaf.betaN (degOf n)) (2 * (n : ℝ) * FullLeaf.delta (degOf n))
      (distQd S t tg) (distV S t tg) :=
  (candidate_shared_seven hS tg).mono
    (mul_le_mul_of_nonneg_left (shared_delta_le _) (by positivity))

/-- The shared comparison survives the actual range check and candidate gates. -/
theorem att_shared_V (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) :
    Comparison (FullLeaf.betaN (degOf n)) (2 * (n : ℝ) * FullLeaf.delta (degOf n))
      (attQd S t st) (attV S t st) :=
  (candidate_shared_V hS st.tg).map (beta_gt _) (candidateMap S t st)

/-- The first comparison of eq:attempt-composition, in bits for a common
fixed key and an arbitrary rule for adaptively requesting the next attempt. -/
theorem transcript_shared_V (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome) (N : ℕ) :
    renyiBitPMF (FullLeaf.betaN (degOf n)) (transcriptDist req (saltAtt (attQd S t)) pad N)
      (transcriptDist req (saltAtt (attV S t)) pad N) ≤
      (N : ℝ) * (2 * n) * FullLeaf.delta (degOf n) / Real.log 2 :=
  (transcript_Q_V (att_shared_V hS) req pad N).bits

end FalconQ64.Math.FullTransfer
