/-
The two orders of the complementary split have the same weight.
Apply the per-word estimate to both triangular factors, preserving
the actual location of the stored word.
-/
import FalconQ64.Math.FullExpansionFactorEnergy

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Spec.Walk (storedMult)
open FalconQ64.Math.StoredTreeGain
open FalconQ64.Math.Sensitivity (ratioAH arith harm)

noncomputable section

variable {n L k d p : ℕ} {f g F G : Poly n}
  {S : Spec.Walk.Tables} {t : Spec.Storage.ExpandedKey}

theorem limit_nonneg (hn : n = 512 ∨ n = 1024) (m : ℕ) : 0 ≤ Node.limit n m := by
  obtain ⟨ha, he, _⟩ := Precision.eta_bounds hn
  have h := ha.trans he
  have hp : 0 < 1 - Precision.etaStar n := sub_pos.mpr ((Precision.eta_le hn).trans_lt (by norm_num [uT]))
  unfold Node.limit Precision.delta Node.maxWeight sRatio
  have hu := te_uT_pos
  positivity

theorem ratio_eq (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) (b : Bool)
    (hkd : k + 1 + d = L) (hp : p < 2 ^ d) (i : ℕ) (hi : i < 2 ^ k) :
    ratioAH (subSpec f g b d p (2 * i)) (subSpec f g b d p (2 * i + 1)) =
      ratioAH (Node.left f g d (if b then 2 ^ d - 1 - p else p) i)
        (Node.right f g d (if b then 2 ^ d - 1 - p else p) i) := by
  have he : n / 2 ^ (d + 2) = 2 ^ k := by
    rw [hn, Nat.pow_div (by omega) (by norm_num)]
    congr 1; omega
  have e : ∀ r, 2 * r * 2 ^ k + 2 * i = r * 2 ^ (L - d) + 2 * i := by
    intro r
    rw [show L - d = k + 1 by omega, pow_succ]
    ring
  unfold Node.left Node.right Node.level Node.index
  rw [sg_subSpec_eq f g L hn b d p _ (by omega), sg_subSpec_eq f g L hn b d p _ (by omega),
    he, sg_n2 n L hn]
  cases b
  · simp only [Bool.false_eq_true, ite_false, e, add_assoc]
  · simp only [ite_true, e, add_assoc]
    have hx := (sg_entry_bounds _ L (root_means hk hn) d (by omega) (2 ^ d - 1 - p) (by omega) (2 * i)
      (by rw [show L - d = k + 1 by omega, pow_succ]; omega)).1
    have hy := (sg_entry_bounds _ L (root_means hk hn) d (by omega) (2 ^ d - 1 - p) (by omega) (2 * i + 1)
      (by rw [show L - d = k + 1 by omega, pow_succ]; omega)).1
    exact Sensitivity.ratioAH_recip hx hy (by norm_num)

theorem pair_bound {x y w : ℝ} {v z : ℝ × ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Node.weight x y * Node.distance v z ≤ w) :
    arith x y * ((z.1 - v.1) ^ 2 + (z.2 - v.2) ^ 2) ≤ w ^ 2 * harm x y := by
  have hs := pow_le_pow_left₀ (by unfold Node.weight Node.distance; positivity) h 2
  rw [mul_pow, Node.weight, Real.sq_sqrt (sg_ratio_nonneg x y hx hy), Node.distance,
    Real.sq_sqrt (by positivity), ratioAH, div_mul_eq_mul_div] at hs
  rw [show (z.1 - v.1) ^ 2 = (v.1 - z.1) ^ 2 by ring,
    show (z.2 - v.2) ^ 2 = (v.2 - z.2) ^ 2 by ring]
  exact (div_le_iff₀ (sg_harm_pos x y hx hy)).mp hs

/-- The local term uses the inverse of the exact right factor.
The additional factor from the stored inverse enters in recurrence_gain. -/
theorem inner_gain (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (ha : Node.All S t f g F G) (b : Bool) (hkd : k + 1 + d = L) (hp : p < 2 ^ d) :
    Gain (σ f g b k (2 * p + 1)) (σ f g b k (2 * p))
      ((tree (exactFamily f g F G) b k (d + 1) (2 * p + 1)).V *
        (correction k (effW (exactFamily f g F G) b k d p) -
          correction k (effW (storedMult S t) b k d p)) *
        (tree (exactFamily f g F G) b k (d + 1) (2 * p)).U)
      (Node.limit n (n / 2 ^ d)) := by
  apply fourier_gain hk hn b b (d := d + 1) (by omega) (by rw [pow_succ]; omega)
    (by rw [pow_succ]; omega) _ _ (limit_nonneg hk.deg _)
  intro i hi
  obtain ⟨ho, he⟩ := sg_subSpec_child f g L hn (root_means hk hn) b d p i (by omega) hp
    (by rwa [show L - (d + 1) = k by omega])
  have hx := (sg_subSpec_bounds f g L hn (root_means hk hn) b d p (2 * i) (by omega) hp
    (by rw [show L - d = k + 1 by omega, pow_succ]; omega)).1
  have hy := (sg_subSpec_bounds f g L hn (root_means hk hn) b d p (2 * i + 1) (by omega) hp
    (by rw [show L - d = k + 1 by omega, pow_succ]; omega)).1
  have hm : n / 2 ^ d = 2 ^ (k + 2) := by
    rw [hn, Nat.pow_div (by omega) (by norm_num)]
    congr 1; omega
  have hw := (ha.each d (if b then 2 ^ d - 1 - p else p) i
    (by unfold Spec.Walk.leafLevel; rw [hn, Nat.log2_two_pow]; omega)
    (by split <;> omega) (by rwa [hm, sg_pow_quarter])).weighted
  rw [Node.weight, ← ratio_eq hk hn b hkd hp i hi] at hw
  simp only [ho, he, diff, sg_effW_sq]
  rw [← hm]
  exact pair_bound hx hy hw

end
end FalconQ64.Math.FullExpansion.Factor
