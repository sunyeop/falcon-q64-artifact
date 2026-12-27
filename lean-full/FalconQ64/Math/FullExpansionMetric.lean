/-
Numerical model for the Q32.32 norm test in Appendix A.7. A vector packs
the two real polynomials into complex frequency coordinates. Butterfly
stages may permute inputs and outputs, and arithmetic bounds are imposed
only on individual pairs of outputs.
-/
import FalconQ64.Math.FullExpansionNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Q32

noncomputable section

/-- One unit in Q32.32. -/
def u : ℝ := 1 / 2 ^ 32

/-- Forward-error budget before the reciprocal. -/
def E : ℝ := 1 / 2 ^ 16

theorem u_pos : 0 < u := by norm_num [u]
theorem E_pos : 0 < E := by norm_num [E]

abbrev Vec (m : ℕ) := Fin m × Bool → ℂ
abbrev Perm (m : ℕ) := Equiv.Perm (Fin m × Bool)

variable {m : ℕ}

def length (x : Vec m) : ℝ := Real.sqrt (∑ p, ‖x p‖ ^ 2)

def radius (x : Vec m) (j : Fin m) : ℝ :=
  Real.sqrt (‖x (j, true)‖ ^ 2 + ‖x (j, false)‖ ^ 2)

theorem length_nonneg (x : Vec m) : 0 ≤ length x := Real.sqrt_nonneg _
theorem radius_nonneg (x : Vec m) (j : Fin m) : 0 ≤ radius x j := Real.sqrt_nonneg _

theorem length_sq (x : Vec m) : length x ^ 2 = ∑ p, ‖x p‖ ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem radius_sq (x : Vec m) (j : Fin m) :
    radius x j ^ 2 = ‖x (j, true)‖ ^ 2 + ‖x (j, false)‖ ^ 2 := by
  exact Real.sq_sqrt (by positivity)

theorem length_sq_radius (x : Vec m) : length x ^ 2 = ∑ j, radius x j ^ 2 := by
  rw [length_sq, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, radius_sq]

theorem radius_le (x : Vec m) (j : Fin m) : radius x j ≤ length x := by
  rw [← sq_le_sq₀ (radius_nonneg _ _) (length_nonneg _), length_sq_radius]
  exact Finset.single_le_sum (f := fun i => radius x i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem length_perm (x : Vec m) (e : Perm m) : length (x ∘ e) = length x := by
  unfold length
  exact congrArg Real.sqrt (Equiv.sum_comp e (fun p => ‖x p‖ ^ 2))

theorem length_scale (x : Vec m) (c : ℝ) (hc : 0 ≤ c) :
    length (fun p => (c : ℂ) * x p) = c * length x := by
  unfold length
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow,
    ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

theorem length_triangle (x y z : Vec m) (h : ∀ i, ‖x i‖ ≤ ‖y i‖ + ‖z i‖) :
    length x ≤ length y + length z := by
  have hs : ∑ i, ‖x i‖ ^ 2 ≤ ∑ i, (‖y i‖ ^ 2 + 2 * (‖y i‖ * ‖z i‖) + ‖z i‖ ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    convert pow_le_pow_left₀ (norm_nonneg _) (h i) 2 using 1
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← length_sq, ← length_sq, ← length_sq] at hs
  have hc : ∑ i, ‖y i‖ * ‖z i‖ ≤ length y * length z :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  apply (sq_le_sq₀ (length_nonneg x) (add_nonneg (length_nonneg y) (length_nonneg z))).mp
  nlinarith

theorem length_add (x y : Vec m) : length (x + y) ≤ length x + length y :=
  length_triangle _ _ _ fun _ => norm_add_le _ _

theorem length_sub (x y : Vec m) : length x ≤ length (x - y) + length y := by
  simpa only [sub_add_cancel] using length_add (x - y) y

theorem length_dist (x y z : Vec m) :
    length (x - z) ≤ length (x - y) + length (y - z) := by
  simpa only [sub_add_sub_cancel] using length_add (x - y) (y - z)

theorem length_le_of_pair (x : Vec m) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j, radius x j ≤ c) : length x ≤ Real.sqrt m * c := by
  rw [← sq_le_sq₀ (length_nonneg x) (by positivity), length_sq_radius, mul_pow,
    Real.sq_sqrt (by positivity)]
  calc ∑ j, radius x j ^ 2 ≤ ∑ _ : Fin m, c ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (radius_nonneg _ _) (h j) 2
    _ = _ := by simp

theorem length_le_of_pair_sq (x y : Vec m) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j, radius x j ^ 2 ≤ c ^ 2 * radius y j ^ 2) : length x ≤ c * length y := by
  rw [← sq_le_sq₀ (length_nonneg x) (mul_nonneg hc (length_nonneg y)), mul_pow,
    length_sq_radius, length_sq_radius, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h j

theorem length_eq_of_pair_sq (x y : Vec m) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j, radius x j ^ 2 = c ^ 2 * radius y j ^ 2) : length x = c * length y := by
  rw [← sq_eq_sq₀ (length_nonneg x) (mul_nonneg hc (length_nonneg y)), mul_pow,
    length_sq_radius, length_sq_radius, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h j

theorem length_constant (z : ℂ) :
    length (m := m) (fun _ => z) = Real.sqrt (2 * m) * ‖z‖ := by
  unfold length
  rw [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  simp [mul_comm]

theorem min_radius (x y : Vec m) (j : Fin m) :
    |radius x j - radius y j| ≤ length (x - y) := by
  let a : Vec 1 := fun p => x (j, p.2)
  let b : Vec 1 := fun p => y (j, p.2)
  have hA : length a = radius x j := by
    simp [a, length, radius, Fintype.sum_prod_type]
  have hB : length b = radius y j := by
    simp [b, length, radius, Fintype.sum_prod_type]
  have hC : length (a - b) = radius (x - y) j := by
    simp [a, b, length, radius, Fintype.sum_prod_type]
  have hD : length (b - a) = length (a - b) := by
    simp only [length, Pi.sub_apply, norm_sub_rev (b _) (a _)]
  apply le_trans _ (radius_le (x - y) j)
  rw [← hA, ← hB, ← hC, abs_sub_le_iff]
  constructor
  · linarith [length_sub a b]
  · linarith [length_sub b a]

end
end FalconQ64.Math.FullExpansion.Q32
