/-
The likelihood moment of the actual Result law, before taking logarithms.
Appendix C.5 compares the observable integer sequence, never the hidden state.
-/
import FalconQ64.Refine.DirectGroupSource
import FalconQ64.Math.FullBlockMoment

set_option autoImplicit false
open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.DirectGroupBlock

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.DirectSigner FalconQ64.Math

/-- The ideal support extends to all integer sequences of length 128. -/
theorem execute_ac (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) :
    (uniformBlock.map (execute deg π)).support ⊆ ((gaussBlockDist π).map ok).support := by
  rw [execute_uniform _ _ (wordInputs_of_admitted hπ), PMF.support_map, PMF.support_map]
  exact Set.image_mono (FullBlock.Q_ac deg π hπ 128 [])

/-- Only the sampler side needs a finite-support proof. -/
theorem execute_summable (deg : Degree) (π : Policy) (hπ : WordInputs π)
    {β : ℝ} (hβ : 0 < β) :
    Summable fun z => dens (uniformBlock.map (execute deg π)) z ^ β *
      dens ((gaussBlockDist π).map ok) z ^ (1 - β) := by
  refine CandidateDist.k4_summable_of_finite _ _ ?_ hβ
  rw [execute_uniform _ _ hπ, PMF.support_map]
  exact (FullBlock.Q_finite deg π 128 []).image _

/-- Equality with the initial value in the hidden-state mixture argument. -/
theorem execute_moment_eq (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π)
    {β : ℝ} (hβ : 1 < β) :
    likMoment β (dens (uniformBlock.map (execute deg π))) (dens ((gaussBlockDist π).map ok)) =
      FullBlock.F deg π β 128 [] := by
  have hw := wordInputs_of_admitted hπ
  have hp := likMoment_pos hβ _ _ (dens_isProb _) (dens_isProb _).nonneg
    (absCont_of_support _ _ (execute_ac _ _ hπ)) (execute_summable _ _ hw (by linarith))
  rw [FullBlock.F_eq_exp deg π hβ hπ]
  change _ = Real.exp ((β - 1) * renyiNatPMF β (blockDist deg π) (gaussBlockDist π))
  rw [← execute_renyi_eq _ _ hw (by linarith : β ≠ 0)]
  unfold renyiNatPMF renyiNatT
  rw [mul_div_cancel₀ _ (by linarith : β - 1 ≠ 0), Real.exp_log hp]

end FalconQ64.Refine.DirectGroupBlock
