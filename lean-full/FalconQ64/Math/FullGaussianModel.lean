/-
Intermediate candidate law V of the full paper (b4413e1, Theorem 4).
Every conditional Gaussian has support ℤ at valid parameters. There is no
truncation at the outputs of the finite-precision sampler.
-/
import FalconQ64.Math.CandidateDist
import FalconQ64.Spec.SignAttempt

set_option autoImplicit false

namespace FalconQ64.Math.FullGaussian

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.CandidateDist

/-- Gaussian at the computed center and the stored width. -/
noncomputable def vKernel (S : Tables) (t : Storage.ExpandedKey) (tg : Target) : Kernel ℤ :=
  fun h => gaussPMF ((fxCenter S t tg h : ℝ) / 2 ^ 64) (1 / storedSigma t h.length)

/-- The virtual traversal with exact Gaussian draws at its computed parameters. -/
noncomputable def distV (S : Tables) (t : Storage.ExpandedKey) (tg : Target) : PMF (List ℤ) :=
  seqDist (vKernel S t tg) (2 * t.n) []

/-- Apply the same reconstruction and rejection tests as on the actual candidate. -/
noncomputable def attV (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget) : PMF CandidateOutcome :=
  (distV S t st.tg).map (candidateMap S t st)

/-- Outward rounding of X in units of 2⁻⁸⁶ nats in the application of Theorem 4. -/
def xNum : Degree → ℕ
  | .n512 => 67355
  | .n1024 => 458394

noncomputable def xHat (dg : Degree) : ℝ := (xNum dg : ℝ) / 2 ^ 86

end FalconQ64.Math.FullGaussian
