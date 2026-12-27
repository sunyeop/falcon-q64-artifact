/-
The numerical inequalities for a pair below the root. Separate the
weighted input perturbation from division, projection and storage.
-/
import FalconQ64.Math.FullExpansionNodeGeometry

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Node

open FalconQ64.Math.Sensitivity (signedRatio ratioAH arith harm eParallel one_le_ratioAH)
open FalconQ64.Math.FullExpansion.Precision (delta)
open FalconQ64.Math.MultiplierError (me_upow me_mink2)

noncomputable section

variable {n m : ℕ} {x y X Y : ℝ}

def maximum (m : ℕ) : ℝ := Real.sqrt (1 - (4 / (m * sRatio)) ^ 2) + 1 / 2 ^ 49
def limit (n m : ℕ) : ℝ := delta n + 16 * uT * maxWeight m
def size (z : ℝ × ℝ) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
def distance (z w : ℝ × ℝ) : ℝ := Real.sqrt ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)

theorem size_triangle (z w : ℝ × ℝ) : size z ≤ size w + distance z w := by
  have h := me_mink2 w.1 w.2 (z.1 - w.1) (z.2 - w.2)
  rw [show w.1 + (z.1 - w.1) = z.1 by ring, show w.2 + (z.2 - w.2) = z.2 by ring] at h
  exact h

theorem bound_lt (hn : n = 512 ∨ n = 1024) : delta n + 16 * uT < 1 / 2 ^ 49 := by
  refine lt_of_le_of_lt (add_le_add (Root.delta_bound hn) (le_refl _)) ?_
  split <;> norm_num [Spectrum.u, uT]

theorem max_lt_one (hm : 0 < m) (hm' : m ≤ 1024) : maximum m < 1 := by
  have h1 : 1 / 512 ≤ 4 / (m * sRatio) := by
    rw [le_div_iff₀ (by unfold sRatio; positivity)]
    have h : (m : ℝ) ≤ 1024 := by exact_mod_cast hm'
    unfold sRatio
    linarith
  have h2 := pow_le_pow_left₀ (by norm_num) h1 2
  have h3 : Real.sqrt (1 - (4 / (m * sRatio)) ^ 2) ≤ 1 - 1 / 2 ^ 20 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith only [h2]⟩
  unfold maximum
  linarith only [h3]

theorem ideal_size (hx : 0 < x) (hy : 0 < y) (hw : weight x y ≤ maxWeight m) :
    |signedRatio x y| ≤ Real.sqrt (1 - (4 / (m * sRatio)) ^ 2) := by
  have h1 : 0 < weight x y := lt_of_lt_of_le (by norm_num) (weight_ge hx hy)
  have h2 : 4 / (m * sRatio) ≤ 1 / weight x y := by
    rw [show 4 / (m * sRatio) = 1 / maxWeight m by unfold maxWeight; ring]
    exact one_div_le_one_div_of_le h1 hw
  have h3 : 0 ≤ 4 / (m * sRatio) := by unfold sRatio; positivity
  have heq : signedRatio x y ^ 2 + (1 / weight x y) ^ 2 = 1 := by
    rw [weight_eq hx hy, div_div_eq_mul_div, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (mul_pos hx hy).le, signedRatio]
    field_simp
    ring
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  linarith only [heq, pow_le_pow_left₀ h3 h2 2]

theorem projection {p q : ℝ} (hp : |p| ≤ eParallel true)
    (hq : |q| ≤ (2 : ℝ) ^ (-(64 : ℤ)) / 2) :
    Real.sqrt (p ^ 2 + q ^ 2) ≤ 3 * uT := by
  have hu := te_uT_pos
  simp only [eParallel, ↓reduceIte, me_upow] at hp hq
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hp 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
  rw [sq_abs] at h2
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by linarith only [h1, h2, sq_nonneg uT]⟩

/-- The unweighted error and the weighted error used at this level. -/
theorem local_error (hx : 0 < x) (hy : 0 < y) (hw : weight x y ≤ maxWeight m)
    (hxy : weight x y * |signedRatio X Y - signedRatio x y| ≤ delta n)
    {e ρ p q : ℝ}
    (he : e ≤ |ρ - signedRatio x y| + Real.sqrt (p ^ 2 + q ^ 2))
    (hr : |ρ - signedRatio X Y| ≤ 13 * (2 : ℝ) ^ (-(64 : ℤ)))
    (hp : |p| ≤ eParallel true) (hq : |q| ≤ (2 : ℝ) ^ (-(64 : ℤ)) / 2) :
    e ≤ delta n + 16 * uT ∧ weight x y * e ≤ limit n m := by
  rw [me_upow] at hr
  have hh : e ≤ |signedRatio X Y - signedRatio x y| + 16 * uT := by
    linarith only [he, hr, projection hp hq, abs_sub_le ρ (signedRatio X Y) (signedRatio x y)]
  have h1 := weight_ge hx hy
  have h0 : 0 ≤ weight x y := by linarith
  have hu := te_uT_pos
  constructor
  · linarith only [hh, hxy, mul_le_mul_of_nonneg_right h1
      (abs_nonneg (signedRatio X Y - signedRatio x y))]
  · unfold limit
    linarith only [hxy, mul_le_mul_of_nonneg_left hh h0,
      mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 16 * uT)]

end
end FalconQ64.Math.FullExpansion.Node
