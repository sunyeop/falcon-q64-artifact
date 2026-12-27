/-
Independent 80-bit SamplerZAC. A complete uniform 640-byte input block,
processed by the 32-pair loop, is compared to 64 conditional Gaussians
on all of ℤ. Both laws use the same adaptive pair policy.
-/
import FalconQ64.Math.IndependentBlockBound
import FalconQ64.Math.FullLeafIndependent

set_option autoImplicit false

namespace FalconQ64.Math.IndependentBlockMoment

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.DirectGroup (Policy drawParams)
open FalconQ64.Spec.DirectSigner (PolicyAdmitted gaussKernel)
open FalconQ64.Math.DirectBlockMoment (drawParams_admitted isigmaBounds_pos gaussAt_ne_zero)
open FalconQ64.Math.FullLeaf (betaN delta)

/-- Absolute continuity for the laws of the observable 64 outputs. -/
theorem byte_support (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) :
    (uniformBlock.map (runBlock deg π)).support ⊆ (seqDist (gaussKernel π) 64 []).support := by
  rw [IndependentBlockDist.uniform_block_dist_holds, blockDist]
  refine CandidateDist.k4_seqDist_support_mono _ _ _ _ (fun pre _ z _ => ?_)
  have hw := (isigmaBounds_pos deg).trans_le (drawParams_admitted hπ pre).1
  exact (PMF.mem_support_iff _ _).2 (gaussAt_ne_zero (drawParams π pre) hw z)

/-- Only the actual finite byte input is used for summability. -/
theorem byte_summable (deg : Degree) (π : Policy) :
    Summable fun z => dens (uniformBlock.map (runBlock deg π)) z ^ (betaN deg : ℝ) *
      dens (seqDist (gaussKernel π) 64 []) z ^ (1 - (betaN deg : ℝ)) := by
  apply finite_summable (β := (betaN deg : ℝ)) (by cases deg <;> norm_num [betaN])
  rw [PMF.support_map]
  exact (Set.toFinite _).image _

/-- Strict bound in nats at orders 2680 and 3840, directly on the output
law of a byte block. All policy parameters may depend on previous pairs. -/
theorem byte_divergence (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) :
    renyiNatPMF (betaN deg : ℝ) (uniformBlock.map (runBlock deg π))
      (seqDist (gaussKernel π) 64 []) < 64 * delta deg := by
  apply byte_divergence_of_step deg π (gaussKernel π) (β := (betaN deg : ℝ)) (δ := delta deg)
    (by cases deg <;> norm_num [betaN]) (by cases deg <;> norm_num [delta])
  intro pre
  obtain ⟨h1, h2, h3⟩ := drawParams_admitted hπ pre
  exact (FullLeafIndependent.moment deg (drawParams π pre).1 (drawParams π pre).2 h1 h2 h3).le

end FalconQ64.Math.IndependentBlockMoment
