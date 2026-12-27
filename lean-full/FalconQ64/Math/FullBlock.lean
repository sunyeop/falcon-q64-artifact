/-
Full paper, Appendix C.5. The bounds below apply to the actual output PMF
of an adaptive block and to the uniform 376-byte input specification.
-/
import FalconQ64.Math.FullBlockMoment
import FalconQ64.Math.FullLeafShared

set_option autoImplicit false

namespace FalconQ64.Math.FullBlock

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner
open FalconQ64.Cert.FullReserve

theorem block_divergence (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) :
    renyiNatPMF (FullLeaf.betaN deg : ℝ) (blockDist deg π) (gaussBlockDist π) <
      128 * (7 / 2^81) := by
  refine block_divergence_of_bounds deg π ?_ ?_ ?_ hπ
  · cases deg <;> norm_num [FullLeaf.betaN]
  · cases deg <;> norm_num [A, B, FullLeaf.betaN]
  · exact FullLeafShared.bounds deg

theorem uniform_block_divergence (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) :
    renyiNatPMF (FullLeaf.betaN deg : ℝ) (uniformBlock.map (runBlock deg π)) (gaussBlockDist π) <
      128 * (7 / 2^81) := by
  rw [DirectBlockDist.uniform_block_dist_holds deg π]
  exact block_divergence deg π hπ

end FalconQ64.Math.FullBlock
