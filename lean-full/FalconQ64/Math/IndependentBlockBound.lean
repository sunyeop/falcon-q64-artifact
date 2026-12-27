/-
Sequential composition for the 64 draws of the independent sampler.
Use log(1 + (β-1)δ)/(β-1) as the per-draw budget, retaining strictness
after composing the conditional moments over the block.
-/
import FalconQ64.Math.IndependentBlockDist
import FalconQ64.Math.RenyiPath

set_option autoImplicit false

namespace FalconQ64.Math.IndependentBlockMoment

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.DirectGroup (Policy)

/-- The input space is finite. No restriction on the Gaussian support is needed. -/
theorem kernel_finite (deg : Degree) (π : Policy) (pre : List ℤ) :
    (blockKernel deg π pre).support.Finite := by
  rw [blockKernel, K, PMF.support_map]
  exact (Set.toFinite _).image _

theorem finite_summable {ι : Type} {β : ℝ} (hβ : 1 < β) (q p : PMF ι)
    (hq : q.support.Finite) :
    Summable fun z => dens q z ^ β * dens p z ^ (1 - β) := by
  refine summable_of_ne_finset_zero (s := hq.toFinset) fun z hz => ?_
  rw [Set.Finite.mem_toFinset] at hz
  have he := (PMF.apply_eq_zero_iff q z).2 hz
  simp [dens, he, Real.zero_rpow (show β ≠ 0 by linarith)]

/-- A moment bound at each history yields a strict divergence bound for the
outputs of the byte-level loop. The comparison kernel may be countable. -/
theorem byte_divergence_of_step (deg : Degree) (π : Policy) (g : Kernel ℤ)
    {β δ : ℝ} (hβ : 1 < β) (hδ : 0 < δ)
    (hstep : ∀ pre, likMoment β (dens (blockKernel deg π pre)) (dens (g pre)) ≤
      1 + (β - 1) * δ) :
    renyiNatPMF β (uniformBlock.map (runBlock deg π)) (seqDist g 64 []) < 64 * δ := by
  have hb : 0 < β - 1 := sub_pos.mpr hβ
  let M := 1 + (β - 1) * δ
  have hM : 1 < M := lt_add_of_pos_right _ (mul_pos hb hδ)
  have hm : 0 < M := zero_lt_one.trans hM
  have hX : 0 ≤ Real.log M / (β - 1) := div_nonneg (Real.log_nonneg hM.le) hb.le
  have hlt : Real.log M / (β - 1) < δ := by
    rw [div_lt_iff₀ hb]
    apply (Real.log_lt_sub_one_of_pos hm hM.ne').trans_le
    unfold M
    exact le_of_eq (by ring)
  rw [IndependentBlockDist.uniform_block_dist_holds, blockDist]
  have h := renyiNatPMF_seqDist_le hβ hX (blockKernel deg π) g 64 []
    (fun pre => finite_summable hβ _ _ (kernel_finite deg π pre)) (by
      intro pre _ _
      rw [mul_div_cancel₀ _ hb.ne', Real.exp_log hm, List.nil_append]
      exact hstep pre)
  norm_num only [Nat.cast_ofNat] at h
  exact h.trans_lt (mul_lt_mul_of_pos_left hlt (by norm_num))

end FalconQ64.Math.IndependentBlockMoment
