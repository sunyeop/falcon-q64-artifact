/-
The weighted split identity and the maximum pair weight in the full
paper. Both estimates use arithmetic and harmonic means for the exact
positive diagonal. The represented pair need not preserve its order.
-/
import FalconQ64.Math.FullExpansionRootBudget
import FalconQ64.Math.Sensitivity

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Node

open FalconQ64.Math.Sensitivity (signedRatio ratioAH arith harm phi pair_sqrt_ratio one_le_ratioAH)
open FalconQ64.Math.FullExpansion.Precision (etaStar delta)

noncomputable section

variable {n : ℕ} {x y X Y η : ℝ}

def weight (x y : ℝ) := Real.sqrt (ratioAH x y)

theorem weight_eq (hx : 0 < x) (hy : 0 < y) :
    weight x y = (x + y) / (2 * Real.sqrt (x * y)) := by
  have hs := Real.sqrt_pos.mpr (mul_pos hx hy)
  unfold weight
  rw [Real.sqrt_eq_iff_eq_sq (by have := one_le_ratioAH hx hy; linarith) (by positivity)]
  rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hx hy).le, ratioAH, arith, harm]
  field_simp

theorem weight_ge (hx : 0 < x) (hy : 0 < y) : 1 ≤ weight x y := by
  unfold weight
  have h := one_le_ratioAH hx hy
  exact Real.le_sqrt_of_sq_le (by simpa using h)

/-- Equation weighted-split-error. The relative errors are written
as X/x - 1 and Y/y - 1 in the right-hand side. -/
theorem split_eq (hx : 0 < x) (hy : 0 < y) (hxy : 0 < X + Y) :
    weight x y * |signedRatio X Y - signedRatio x y| =
      Real.sqrt (x * y) * |(X / x - 1) - (Y / y - 1)| / (X + Y) := by
  have hs := Real.sqrt_pos.mpr (mul_pos hx hy)
  have hsub : signedRatio X Y - signedRatio x y =
      2 * (x * y) * ((X / x - 1) - (Y / y - 1)) / ((X + Y) * (x + y)) := by
    unfold signedRatio
    field_simp
    ring
  rw [weight_eq hx hy, hsub, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * (x * y)),
    abs_of_pos (by positivity : 0 < (X + Y) * (x + y))]
  field_simp
  rw [Real.sq_sqrt (mul_pos hx hy).le]

theorem split_bound (hx : 0 < x) (hy : 0 < y) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hX : |X - x| ≤ η * x) (hY : |Y - y| ≤ η * y) :
    weight x y * |signedRatio X Y - signedRatio x y| ≤ η / (1 - η) := by
  have hs : (1 - η) * (x + y) ≤ X + Y := by
    linarith only [(abs_le.mp hX).1, (abs_le.mp hY).1]
  have h1 := sub_pos.mpr hη1
  have hxy := (mul_pos h1 (add_pos hx hy)).trans_le hs
  have hnorm {a b : ℝ} (ha : 0 < a) (hb : |b - a| ≤ η * a) : |b / a - 1| ≤ η := by
    rw [show b / a - 1 = (b - a) / a by rw [sub_div, div_self ha.ne'], abs_div, abs_of_pos ha, div_le_iff₀ ha]
    exact hb
  have hdiff : |(X / x - 1) - (Y / y - 1)| ≤ 2 * η := by
    linarith only [abs_sub (X / x - 1) (Y / y - 1), hnorm hx hX, hnorm hy hY]
  have hgm : Real.sqrt (x * y) ≤ (x + y) / 2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg (x - y)]⟩
  rw [split_eq hx hy hxy, div_le_div_iff₀ hxy h1]
  calc
    _ ≤ (x + y) / 2 * (2 * η) * (1 - η) := mul_le_mul_of_nonneg_right
      (mul_le_mul hgm hdiff (abs_nonneg _) (by positivity)) h1.le
    _ = η * ((1 - η) * (x + y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hη0

theorem split (hn : n = 512 ∨ n = 1024) (hx : 0 < x) (hy : 0 < y)
    (hX : |X - x| ≤ etaStar n * x) (hY : |Y - y| ≤ etaStar n * y) :
    weight x y * |signedRatio X Y - signedRatio x y| ≤ delta n := by
  obtain ⟨h0, h, _⟩ := Precision.eta_bounds hn
  exact split_bound hx hy (h0.trans h) ((Precision.eta_le hn).trans_lt (by norm_num [uT])) hX hY

private theorem pair_le {k i : ℕ} (v : ℕ → ℝ) (h : ∀ j < k, 0 ≤ v j)
    (hi : i + 1 < k) :
    v i + v (i + 1) ≤ ∑ j ∈ Finset.range k, v j := by
  have hsub : ({i, i + 1} : Finset ℕ) ⊆ Finset.range k := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    omega
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j hj _ => h j (Finset.mem_range.mp hj))
  simpa using hs

/-- A block of k entries corresponds to a node of degree m = 2k. -/
theorem block {k i : ℕ} (v : ℕ → ℝ) (hv : ∀ j < k, 0 < v j)
    (hs : (∑ j ∈ Finset.range k, v j) ≤ k * 16823)
    (ht : (∑ j ∈ Finset.range k, (12289 : ℝ) ^ 2 / v j) ≤ k * 16823)
    (hi : i + 1 < k) :
    1 ≤ weight (v i) (v (i + 1)) ∧
    weight (v i) (v (i + 1)) ≤ (2 * k : ℝ) * sRatio / 4 := by
  have hx := hv i (by omega)
  have hy := hv (i + 1) hi
  refine ⟨weight_ge hx hy, (pair_sqrt_ratio hx hy).trans ?_⟩
  have h1 := (pair_le v (fun j hj => (hv j hj).le) hi).trans hs
  have h2 := (pair_le (fun j => (12289 : ℝ) ^ 2 / v j)
    (fun j hj => div_nonneg (by norm_num) (hv j hj).le) hi).trans ht
  unfold sRatio phi
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1, h2]

end
end FalconQ64.Math.FullExpansion.Node
