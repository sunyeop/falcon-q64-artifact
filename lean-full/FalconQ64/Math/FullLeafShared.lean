/-
The three Appendix C.5 one-step bounds on the operational shared kernel.
All input hypotheses concern the admitted Q64 words.
-/
import FalconQ64.Cert.FullMomentFar
import FalconQ64.Math.FullReserveBinomial
import FalconQ64.Math.DirectBlockTarget
import FalconQ64.Math.DirectEndpoint

set_option autoImplicit false

namespace FalconQ64.Math.FullLeafShared

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.PathDist
open FalconQ64.Math.DirectBlockMoment FalconQ64.Math.DirectLeafMoment
open FalconQ64.Math.FullLeaf
open FalconQ64.Cert.DirectMoment (CellMasses centreInt centre_near dens_gaussAt v_lo v_hi
  w_pos leafDist_of outDist_centre outDist_support)
open FalconQ64.Cert

/-- The likelihood weight of equality with the high cutoff, given the
total mass of such prefixes and an output likelihood ratio bound. -/
theorem boundary_le {deg : Degree} {w c n : ℕ} (hw : 0 < w) (hc : c < 2 ^ 64)
    (hn : 1 ≤ n) (hK : ∑' z, dens (K deg (w, c) 1) (z, 0) ≤ 36 / 2 ^ 20)
    (hr : ∀ z, dens (outDist deg (w, c) 1) z ≤ rho * dens (gaussAt (w, c)) z) :
    boundaryMoment deg (n : ℝ) (w, c) 1 ≤ 36 / 2 ^ 20 * rho ^ (n - 1) := by
  have hg : ∀ z, 0 < dens (gaussAt (w, c)) z := by
    intro z
    rw [dens_gaussAt (w, c) hw]
    exact discreteGaussian_pos (by positivity) z
  have hb1 : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn]; simp
  have hterm : ∀ z, dens (outDist deg (w, c) 1) z ^ ((n : ℝ) - 1) *
      dens (gaussAt (w, c)) z ^ (1 - (n : ℝ)) ≤ rho ^ (n - 1) := by
    intro z
    have hq0 : 0 ≤ dens (outDist deg (w, c) 1) z := ENNReal.toReal_nonneg
    have hgz := hg z
    rw [show (1 - (n : ℝ)) = -((n : ℝ) - 1) by ring, Real.rpow_neg hgz.le, ← div_eq_mul_inv,
      ← Real.div_rpow hq0 hgz.le, hb1, Real.rpow_natCast]
    exact pow_le_pow_left₀ (div_nonneg hq0 hgz.le) ((div_le_iff₀ hgz).2 (hr z)) _
  have hK0 : ∀ z, 0 ≤ dens (K deg (w, c) 1) (z, 0) := fun _ => ENNReal.toReal_nonneg
  have hKs : Summable fun z => dens (K deg (w, c) 1) (z, 0) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-18 : ℤ) 19) (fun z hz => ?_)
    by_contra hne
    exact hz (K_fst_mem deg (w, c) hc 1 (z, 0) hne)
  have hX0 : ∀ z, 0 ≤ dens (outDist deg (w, c) 1) z ^ ((n : ℝ) - 1) *
      dens (gaussAt (w, c)) z ^ (1 - (n : ℝ)) :=
    fun z => mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg (hg z).le _)
  unfold boundaryMoment
  simp only [Nat.sub_self]
  calc ∑' z, dens (K deg (w, c) 1) (z, 0) *
        (dens (outDist deg (w, c) 1) z ^ ((n : ℝ) - 1) * dens (gaussAt (w, c)) z ^ (1 - (n : ℝ)))
      ≤ ∑' z, dens (K deg (w, c) 1) (z, 0) * rho ^ (n - 1) := by
        refine Summable.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left (hterm z) (hK0 z)) ?_
          (hKs.mul_right _)
        exact Summable.of_nonneg_of_le (fun z => mul_nonneg (hK0 z) (hX0 z))
          (fun z => mul_le_mul_of_nonneg_left (hterm z) (hK0 z)) (hKs.mul_right _)
    _ = (∑' z, dens (K deg (w, c) 1) (z, 0)) * rho ^ (n - 1) := tsum_mul_right
    _ ≤ (36 / 2 ^ 20) * rho ^ (n - 1) :=
        mul_le_mul_of_nonneg_right hK (by unfold rho; positivity)

/-- After the seventh request each off-center mass is rounded down to
the high word, losing at most one prefix unit. -/
theorem thinning {deg : Degree} {w c : ℕ} {W : ℤ → ℕ} (hW : CellMasses deg (w, c) W) :
    ∀ z ∈ cells (centreInt c), dens (outDist deg (w, c) 0) z ≤ dens (outDist deg (w, c) 1) z ∧
      dens (outDist deg (w, c) 1) z - dens (outDist deg (w, c) 0) z ≤ 1 / 2 ^ 20 := by
  intro z hz
  rw [hW.active z hz, hW.exhausted z hz]
  have e : (W z : ℝ) = 2 ^ 64 * ((W z / 2 ^ 64 : ℕ) : ℝ) + ((W z % 2 ^ 64 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (W z) (2 ^ 64)).symm
  have hm : ((W z % 2 ^ 64 : ℕ) : ℝ) < 2 ^ 64 := by
    exact_mod_cast Nat.mod_lt (W z) (show 0 < 2 ^ 64 by positivity)
  have hm0 : (0 : ℝ) ≤ ((W z % 2 ^ 64 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (W z : ℝ) / 2 ^ 84 - ((W z / 2 ^ 64 : ℕ) : ℝ) / 2 ^ 20 =
      ((W z % 2 ^ 64 : ℕ) : ℝ) / 2 ^ 84 := by rw [e]; ring
  constructor
  · apply sub_nonneg.mp
    rw [hd]
    exact div_nonneg hm0 (by positivity)
  · rw [hd, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm]

/-- Full-paper conditional bounds A, h, B for every admissible leaf
and every positive number of words remaining. -/
theorem bounds_strict (deg : Degree) (w c r : ℕ) (hw1 : (isigmaBounds deg).1 ≤ w)
    (hw2 : w ≤ (isigmaBounds deg).2) (hc : c < 2 ^ 64) :
    stepMoment deg (betaN deg : ℝ) (w, c) (r + 1) < 1 + ((betaN deg : ℝ) - 1) * 6 / 2 ^ 81 ∧
    boundaryMoment deg (betaN deg : ℝ) (w, c) (r + 1) < 37 / 2 ^ 20 ∧
    stepMoment deg (betaN deg : ℝ) (w, c) 0 < 11 / 10 := by
  rw [stepMoment_succ, boundaryMoment_succ]
  have hW := DirectBlockTarget.cellMasses_of_fits deg w c hc
    (DirectEndpoint.endpointFits_of_admitted deg w c hw1 hw2 hc)
    (DirectEndpoint.wz_cellApprox deg w c hw1 hw2 hc)
  have hw := w_pos deg w hw1 hw2
  have hv1 := v_lo deg w hw1 hw2
  have hv2 := v_hi deg w hw1 hw2
  have hq := leafDist_of deg (w, c) hc hW
  obtain ⟨hA, hr, h0⟩ := FullMomentShared.active deg hv1 hv2 (centre_near c hc) hq
  have hn : 1 ≤ betaN deg := le_trans (by decide) (betaN_two deg)
  unfold stepMoment
  rw [dens_gaussAt (w, c) hw]
  refine ⟨hA, ?_, ?_⟩
  · refine (boundary_le hw hc hn hW.boundary ?_).trans_lt (FullMomentShared.boundary deg)
    rw [dens_gaussAt (w, c) hw]
    exact hr
  · have hq'0 : ∀ z, 0 ≤ dens (outDist deg (w, c) 0) z := fun _ => ENNReal.toReal_nonneg
    have hg : ∀ z, 0 < discreteGaussian ((c : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) z :=
      discreteGaussian_pos (by positivity)
    have hthin := thinning hW
    have hD := FullMomentFar.moved deg hv1 hv2 (centre_near c hc) hq hq'0
      (fun z hz => (hthin z hz).2)
    have hu := FullReserveBinomial.moment_of_moved (betaN deg) hn (by positivity)
      hq hq'0 (outDist_centre deg (w, c) hc 0) (fun z hz => (hthin z hz).1) hD (hr _) h0.le
    rw [likMoment_eq_sum _ hn _ _ _ (outDist_support deg (w, c) hc 0) hq'0 hg]
    rw [likMoment_eq_sum _ hn _ _ _ hq.support hq.nonneg hg] at hA
    exact hu.trans_lt ((add_le_add hA.le le_rfl).trans_lt (FullMomentShared.exhausted22 deg))

/-- Interface used in the reserve recurrence. -/
theorem bounds (deg : Degree) (w c : ℕ) (hw1 : (isigmaBounds deg).1 ≤ w)
    (hw2 : w ≤ (isigmaBounds deg).2) (hc : c < 2 ^ 64) :
    stepMoment deg (betaN deg : ℝ) (w, c) 1 ≤ 1 + ((betaN deg : ℝ) - 1) * 6 / 2 ^ 81 ∧
    boundaryMoment deg (betaN deg : ℝ) (w, c) 1 ≤ 37 / 2 ^ 20 ∧
    stepMoment deg (betaN deg : ℝ) (w, c) 0 ≤ 11 / 10 := by
  obtain ⟨ha, hh, hb⟩ := bounds_strict deg w c 0 hw1 hw2 hc
  exact ⟨ha.le, hh.le, hb.le⟩

end FalconQ64.Math.FullLeafShared
