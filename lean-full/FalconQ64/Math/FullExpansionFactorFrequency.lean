/-
The pointwise estimate is sharp as a local norm formula. It
applies to either pair of complementary children and to the root.
-/
import FalconQ64.Math.FullExpansionFactorFourier

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.StoredTreeGain

noncomputable section

variable {n L k d pr pl : ℕ} {f g F G : Poly n}

theorem frequencies (k : ℕ) : (Finset.range (2 ^ k)).Nonempty := ⟨0, Finset.mem_range.mpr (by positivity)⟩

def maximumPoint (k : ℕ) (H A : ℕ → ℝ) (e : Weights) :=
  (Finset.range (2 ^ k)).sup' (frequencies k) (point H A e)

theorem point_le (H A : ℕ → ℝ) (e : Weights) {i : ℕ} (hi : i < 2 ^ k) :
    point H A e i ≤ maximumPoint k H A e :=
  Finset.le_sup' (point H A e) (Finset.mem_range.mpr hi)

theorem maximumPoint_nonneg (H A : ℕ → ℝ) (e : Weights)
    (hh : ∀ j < 2 ^ k, 0 < H j) (ha : ∀ j < 2 ^ k, 0 < A j) : 0 ≤ maximumPoint k H A e := by
  have hi : 0 < 2 ^ k := by positivity
  refine le_trans ?_ (point_le H A e hi)
  exact div_nonneg (mul_nonneg (ha _ hi).le (add_nonneg (sq_nonneg _) (sq_nonneg _))) (hh _ hi).le

theorem frequency_formula (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (right left : Bool) (hkd : k + d = L) (hr : pr < 2 ^ d) (hl : pl < 2 ^ d)
    (a b : Weights) :
    let r := exactTree f g F G right k d pr
    let l := exactTree f g F G left k d pl
    let s := rounded f g right k pr
    let t := rounded f g left k pl
    let E := correction k a - correction k b
    opNorm (rescale s t (r.V * E * l.U)) ^ 2 =
      maximumPoint k (subSpec f g right d pr) (subSpec f g left d pl) (diff a b) := by
  intro r l s t E
  let H := subSpec f g right d pr
  let A := subSpec f g left d pl
  let m := maximumPoint k H A (diff a b)
  have hH (i : ℕ) (hi : i < 2 ^ k) : 0 < H i := (sg_subSpec_bounds f g L hn (root_means hk hn)
    right d pr i (by omega) hr (by rwa [show L - d = k by omega])).1
  have hA (i : ℕ) (hi : i < 2 ^ k) : 0 < A i := (sg_subSpec_bounds f g L hn (root_means hk hn)
    left d pl i (by omega) hl (by rwa [show L - d = k by omega])).1
  have h0 : 0 ≤ m := maximumPoint_nonneg H A _ hH hA
  have hg := fourier_gain hk hn right left hkd hr hl a b (Real.sqrt_nonneg m) (by
    intro i hi
    rw [Real.sq_sqrt h0]
    exact (div_le_iff₀ (hH i hi)).mp (point_le H A _ hi))
  have h' : Gain s t (r.V * E * l.U) (Real.sqrt m) := by
    intro x
    dsimp only [t, s, rounded]
    rw [length_scaled _ _ (scaleFactor_pos hk.deg),
      length_scaled _ _ (scaleFactor_pos hk.deg), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hg x) (scaleFactor_pos hk.deg).le
  have hs (i : Slots k) : 0 < s i := mul_pos (scaleFactor_pos hk.deg) (σ_pos hk hn right hkd hr i)
  obtain ⟨i, hi, htop⟩ := Finset.exists_mem_eq_sup' (frequencies k) (point H A (diff a b))
  have hi' := Finset.mem_range.mp hi
  obtain ⟨i₀, _⟩ := visit_surjective k 0 (by positivity)
  have hq := quotient_lub i₀ (signingScale_pos n) hs (Real.sqrt_nonneg m) h'
  apply le_antisymm
  · have hle : opNorm (rescale s t (r.V * E * l.U)) ≤ Real.sqrt m := by
      rw [rescale_norm _ _ _ hs]
      exact h'.le (Real.sqrt_nonneg _)
    exact (pow_le_pow_left₀ (by rw [rescale_norm _ _ _ hs]; exact h'.nonneg (Real.sqrt_nonneg _))
      hle 2).trans_eq (Real.sq_sqrt h0)
  · apply hq.1
    refine ⟨coefficients k (tone i), tone_ne hi', ?_⟩
    exact htop.trans ((average_tone H A _ hi' (hH _ hi')).symm.trans
      (quotient_average hk hn right left hkd hr hl a b (tone i)).symm)

end
end FalconQ64.Math.FullExpansion.Factor
