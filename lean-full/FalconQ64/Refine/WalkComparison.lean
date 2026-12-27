/- Selected full-paper comparison of the candidate path with the Gaussian
using the stored tree. Only the leaf sampler changes between profiles. -/
import FalconQ64.Math.FullTransferShared
import FalconQ64.Math.FullRetryComparison
import FalconQ64.Spec.WalkSampler

set_option autoImplicit false

namespace FalconQ64.Refine.WalkComparison

open FalconQ64.Spec.WalkSampler (distQd)

open FalconQ64.Math.CandidateDist (degOf)

/-- Per-coordinate allowance before taking the common envelope. -/
noncomputable def coordinateBound : Spec.Degree → ℝ :=
  fun _ => 7 / 2^81

theorem coordinateBound_le (dg : Spec.Degree) : coordinateBound dg ≤ Math.FullLeaf.delta dg :=
  Math.FullTransfer.shared_delta_le dg

theorem selectedPath {n : ℕ} (k : Math.ForgeryBound.ReturnedKey n) (tg : Spec.Walk.Target) :
    Math.FullTransfer.Comparison (Math.FullLeaf.betaN (degOf n))
      (2 * (n : ℝ) * coordinateBound (degOf n))
      (distQd k.S k.t tg) (Math.FullGaussian.distV k.S k.t tg) :=
  Math.FullTransfer.candidate_shared_seven k.setup tg

theorem selectedComparison {n : ℕ} (k : Math.ForgeryBound.ReturnedKey n) :
    Math.FullRetry.SamplerComparison k (distQd k.S k.t) :=
  Math.FullTransfer.candidate_shared_V k.setup

end FalconQ64.Refine.WalkComparison
