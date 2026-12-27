/-
Compose the extracted independent80 draws over 2n coordinates with the
paper's Gaussian comparison. The comparison target draws from all of ℤ
at each computed center. Both observations retain their success tags.
-/
import FalconQ64.Refine.IndependentArrayPath
import FalconQ64.Math.FullTransferIndependent

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentPath

open Aeneas Aeneas.Std Result
open FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Math.CandidateDist (degOf)
open FalconQ64.Math.IndependentCandidate (candBlocks)
open FalconQ64.Refine.IndependentLaw (Cells)
open FalconQ64.Refine.IndependentArrayPath (uniformArrays arrayBlocks arrayCandidate
  arrayPath_dist arrayCandidate_dist)
open FalconQ64.Math.FullGaussian (distV attV)
open FalconQ64.Math.FullLeaf (betaN delta)
open FalconQ64.Math.FullTransfer (Comparison beta_gt candidate_independent_V att_independent_V)

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey} {Ω : Type}

/-- The array experiment uses only the extracted decoder and pair functions.
Its randomness consists of exactly 16 or 32 independently drawn byte arrays. -/
theorem arrayPath_comparison (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (init : List ℤ → Cells) :
    Comparison (betaN (degOf n)) (2 * (n : ℝ) * delta (degOf n))
      ((uniformArrays (candBlocks t.n)).map (arrayBlocks hs tg init []))
      ((distV S t tg).map Result.ok) := by
  rw [arrayPath_dist]
  exact (candidate_independent_V hs tg).map (beta_gt _) Result.ok

theorem arrayCandidate_comparison (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) (init : List ℤ → Cells) :
    Comparison (betaN (degOf n)) (2 * (n : ℝ) * delta (degOf n))
      ((uniformArrays (candBlocks t.n)).map (arrayCandidate hs st init))
      ((attV S t st).map Result.ok) := by
  rw [arrayCandidate_dist]
  exact (att_independent_V hs st).map (beta_gt _) Result.ok

/-- Raw virtual coordinates, before reconstruction or range checks. -/
theorem readPath_comparison (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) :
    Comparison (betaN (degOf n)) (2 * (n : ℝ) * delta (degOf n))
      (src.law.map (fun ω => readPath hs tg (src.group ω) (src.reader ω)))
      ((distV S t tg).map Result.ok) := by
  rw [readPath_dist]
  exact (candidate_independent_V hs tg).map (beta_gt _) Result.ok

/-- After the common reconstruction, range, norm, and encoding tests.
Candidate rejections remain in the output distribution. -/
theorem readCandidate_comparison (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) (src : Source Ω t) :
    Comparison (betaN (degOf n)) (2 * (n : ℝ) * delta (degOf n))
      (src.law.map (fun ω => readCandidate hs st (src.group ω) (src.reader ω)))
      ((attV S t st).map Result.ok) := by
  rw [readCandidate_dist]
  exact (att_independent_V hs st).map (beta_gt _) Result.ok

end FalconQ64.Refine.IndependentPath
