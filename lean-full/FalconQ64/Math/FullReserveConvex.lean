/-
Appendix C.5, lines 2905-2913. Apply Jensen's inequality separately
on each fibre of the observation. Only the sampler needs finite support.
The reference law can have positive mass on arbitrarily many other paths.
-/
import FalconQ64.Math.RenyiPath
import Mathlib.Analysis.Convex.Jensen

set_option autoImplicit false

namespace FalconQ64.Math.ReserveMixture

open FalconQ64.Spec.PathDist
open Finset

variable {ι α : Type}

/-- Normalize the reference masses on a finite fibre. A zero total
reference mass forces every sampler mass in this fibre to vanish.
M includes any further reference mass on paths outside the sampler
support, where the likelihood ratio is zero. -/
theorem fibre_jensen {β : ℝ} (hβ : 1 < β) (s : Finset ι) (Q P : ι → ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hP : ∀ i, 0 ≤ P i) (hac : AbsCont Q P)
    (M : ℝ) (hM : ∑ i ∈ s, P i ≤ M) :
    (∑ i ∈ s, Q i) ^ β * M ^ (1 - β) ≤ ∑ i ∈ s, Q i ^ β * P i ^ (1 - β) := by
  let m := ∑ i ∈ s, P i
  have hm0 : 0 ≤ m := sum_nonneg fun i _ => hP i
  have hβ0 : β ≠ 0 := by linarith
  rcases hm0.eq_or_lt with hz | hm
  · have hzero : ∀ i ∈ s, P i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun i _ => hP i)).mp hz.symm
    have hq : ∑ i ∈ s, Q i = 0 := sum_eq_zero fun i hi => hac i (hzero i hi)
    rw [hq, Real.zero_rpow hβ0, zero_mul]
    exact sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hQ i) _) (Real.rpow_nonneg (hP i) _)
  have hw : ∑ i ∈ s, P i / m = 1 := by
    rw [← sum_div]
    exact div_self hm.ne'
  have hj := (convexOn_rpow hβ.le).map_sum_le (t := s) (w := fun i => P i / m)
    (p := fun i => Q i / P i) (fun i _ => div_nonneg (hP i) hm.le) hw
    (fun i _ => div_nonneg (hQ i) (hP i))
  simp only [smul_eq_mul] at hj
  have hlin (i : ι) (_ : i ∈ s) : P i / m * (Q i / P i) = Q i / m := by
    rcases (hP i).eq_or_lt with hz | hp
    · simp [hac i hz.symm]
    · field_simp
  have hpow (i : ι) (_ : i ∈ s) :
      P i / m * (Q i / P i) ^ β = (Q i ^ β * P i ^ (1 - β)) / m := by
    rcases (hP i).eq_or_lt with hz | hp
    · simp [hac i hz.symm, Real.zero_rpow hβ0]
    · rw [Real.div_rpow (hQ i) hp.le, Real.rpow_sub hp, Real.rpow_one]
      ring
  rw [sum_congr rfl hlin, ← sum_div, sum_congr rfl hpow, ← sum_div] at hj
  have hq : 0 ≤ ∑ i ∈ s, Q i := sum_nonneg fun i _ => hQ i
  calc
    _ ≤ (∑ i ∈ s, Q i) ^ β * m ^ (1 - β) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hM (by linarith))
        (Real.rpow_nonneg hq _)
    _ = ((∑ i ∈ s, Q i) / m) ^ β * m := by
      rw [Real.div_rpow hq hm.le, Real.rpow_sub hm, Real.rpow_one]
      ring
    _ ≤ _ := (le_div_iff₀ hm).mp hj

/-- Merge all hidden transitions giving the same observed path.
The reference mass of a fibre is its full marginal mass, including
any reference-only paths. -/
theorem observed_moment_le {β : ℝ} (hβ : 1 < β) (f : ι → α) (Q P : PMF ι)
    (hfin : Q.support.Finite) (hac : Q.support ⊆ P.support) :
    likMoment β (dens (Q.map f)) (dens (P.map f)) ≤ likMoment β (dens Q) (dens P) := by
  classical
  let s := hfin.toFinset
  let t := s.image f
  have hβ0 : β ≠ 0 := by linarith
  have hq (i : ι) (hi : i ∉ s) : dens Q i = 0 :=
    Classical.byContradiction fun h => hi (hfin.mem_toFinset.mpr ((dens_ne_zero_iff _ _).mp h))
  have hqs (y : α) : dens (Q.map f) y = ∑ i ∈ s with f i = y, dens Q i := by
    rw [dens_map, pushR, tsum_eq_sum (s := s), sum_filter]
    · exact sum_congr rfl fun i _ => by simp only [eq_comm]
    · intro i hi
      simp [hq i hi]
  have hps (y : α) : ∑ i ∈ s with f i = y, dens P i ≤ dens (P.map f) y := by
    let g := fun i => if y = f i then dens P i else 0
    have hg : ∀ i, 0 ≤ g i := by
      intro i
      unfold g
      split
      · exact (dens_isProb P).nonneg i
      · exact le_rfl
    have hs : Summable g := Summable.of_nonneg_of_le hg
      (by intro i; unfold g; split; exact le_rfl; exact (dens_isProb P).nonneg i)
      (dens_isProb P).summable
    rw [dens_map, pushR]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (hs.sum_le_tsum _ (fun i _ => hg i))
    intro i hi
    exact (ite_eq_left (mem_filter.mp hi).2.symm).symm
  unfold likMoment
  rw [tsum_eq_sum (s := t), tsum_eq_sum (s := s)]
  · have hft : ∀ i ∈ s, f i ∈ t := fun i hi => mem_image_of_mem _ hi
    rw [← sum_fiberwise_of_maps_to hft]
    refine sum_le_sum fun y _ => ?_
    rw [hqs y]
    exact fibre_jensen hβ _ _ _ (dens_isProb Q).nonneg (dens_isProb P).nonneg
      (absCont_of_support Q P hac) _ (hps y)
  · intro i hi
    simp [hq i hi, Real.zero_rpow hβ0]
  · intro y hy
    have hz : dens (Q.map f) y = 0 := by
      by_contra h
      have hm := (dens_ne_zero_iff _ _).mp h
      rw [PMF.support_map] at hm
      obtain ⟨i, hi, rfl⟩ := hm
      exact hy (mem_image_of_mem _ (hfin.mem_toFinset.mpr hi))
    simp [hz, Real.zero_rpow hβ0]

end FalconQ64.Math.ReserveMixture
