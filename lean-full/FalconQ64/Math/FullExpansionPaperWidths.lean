/-
Appendices A.5 and D.2. Bound the direct and mirror word of each pair
relative to the exact widths at the rounded signing scale.
-/
import FalconQ64.Math.FullExpansionFactorScale
import FalconQ64.Math.FullExpansionLeaf
import FalconQ64.Math.FullExpansionNodeGeometry

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.Tree (treeDegree isigmaScale buildLayout)
open FalconQ64.Math.Spectrum (slotDiag keySpectrum)
open FalconQ64.Math.FullExpansion.Precision (etaStar)

noncomputable section

variable {n : ℕ} {f g F G : Poly n}

/-- Use the common error etaStar for the two reciprocal widths, before
relaxing the estimate to a bound in units of u. -/
theorem paired_ratios (hd : n = 512 ∨ n = 1024) {D : ℝ} {X : ℕ}
    (hD1 : (12289 : ℝ) ^ 2 / 16823 ≤ D) (hD2 : D ≤ 16823)
    (hX : |(X : ℝ) / 2 ^ 64 - D| ≤ etaStar n * D) :
    let r := InvSqrt.roundedLeafIsigmas X (isigmaScale (treeDegree n))
      (isigmaBounds (treeDegree n)).1 (isigmaBounds (treeDegree n)).2
    WidthRatios n (scaleFactor n * (sigmaSig n / Real.sqrt D)) (2 ^ 64 / (r.1 : ℝ)) ∧
    WidthRatios n (scaleFactor n * (sigmaSig n * Real.sqrt D / 12289)) (2 ^ 64 / (r.2 : ℝ)) := by
  intro r
  have h0 := (Precision.eta_nonneg n).trans (Precision.eta_bounds hd).2.1
  have h1 := (Precision.eta_le hd).trans (by norm_num [uT] : 507 * uT ≤ 1 / 2 ^ 50)
  obtain ⟨ha,hb⟩ := isigma_error n hd X D (etaStar n) hD1 hD2 h0 h1 hX
  have hw : 0 < (isigmaScale (treeDegree n) : ℝ) := by
    rcases hd with rfl | rfl <;> norm_num [isigmaScale, treeDegree]
  have hs := StoredTreeGain.sg_sigmaSig_pos n (by omega)
  have hp := (te_sqrt_facts D hD1 hD2).1
  have he : scaleFactor n * (sigmaSig n / Real.sqrt D) =
      2 ^ 64 / (isigmaScale (treeDegree n) * Real.sqrt D) := by
    unfold scaleFactor
    field_simp
  have he' : scaleFactor n * (sigmaSig n * Real.sqrt D / 12289) =
      2 ^ 64 / (isigmaScale (treeDegree n) * 12289 / Real.sqrt D) := by
    unfold scaleFactor
    field_simp
  rw [he, he']
  exact ⟨width_ratios_of_word hd (by positivity) ha, width_ratios_of_word hd (by positivity) hb⟩

/-- Both directions of D.2 on the actual stored slot, including the
reversal of the mirror array. No signing history or word-error premise
is required. -/
theorem leaf_ratios (compact : Bool) (tabs : Expand.Tables)
    (ht : Cert.Twiddle.TwiddleClose tabs.twiddle) (hk : KeyCond n f g F G) (i : ℕ) (hi : i < n) :
    WidthRatios n (scaleFactor n * idealLeafSigma (slotDiag f g) n i)
      (2 ^ 64 / ((buildLayout tabs.phase compact (keySpectrum tabs.twiddle f g F G).diagonal).leaves.getD i 0 : ℝ)) := by
  obtain ⟨L, hN, hlogn, hlog, _, _, hnL⟩ := te_deg_facts n hk.deg
  let p := if i < 2 ^ L then i else n - 1 - i
  have hp : p < 2 ^ L := by dsimp [p]; split <;> omega
  have hx := Node.represented_layout compact tabs ht hk L p
    (by unfold Spec.Walk.leafLevel; omega) (by omega)
  obtain ⟨hs,hr⟩ := Precision.means hk
  obtain ⟨hlen,_⟩ := Theorem1.t1_diag_facts tabs.twiddle ht f g F G hk
  have ha : ∀ j < n / 2, 0 < slotDiag f g j := fun j hj =>
    (Spectrum.aMin_pos n).trans_le (Spectrum.slotDiag_bounds hk j hj).1
  unfold MultiplierError.reprLevel Node.level at hx
  rw [hN] at ha hs hr hlen hx
  push_cast at hs hr
  have hD := idealLevel_bounds _ L ha hs hr L le_rfl p hp
  rw [Nat.div_self (by positivity)] at hD
  simp only [Nat.cast_one, one_mul] at hD
  obtain ⟨hl,hm⟩ := paired_ratios hk.deg hD.1 hD.2 hx
  have hspec := buildLayout_leaf tabs.phase compact _ L hlen p hp
  dsimp only at hspec
  rw [← hnL] at hspec
  have hid : idealLeaf (slotDiag f g) (n/2) p = idealLevel (slotDiag f g) (2 ^ L) L p := by
    rw [idealLeaf, hlog, hN]
  by_cases h : i < 2 ^ L
  · have he : p = i := ite_eq_left h
    rw [idealLeafSigma, ite_eq_left (by omega), ← he, hid, hspec.1]
    exact hl
  · have he : p = n - 1 - i := ite_eq_right h
    have hpi : n - 1 - p = i := by omega
    rw [idealLeafSigma, ite_eq_right (by omega), ← he, hid, ← hpi, hspec.2]
    exact hm

end

end FalconQ64.Math.FullExpansion.Factor
