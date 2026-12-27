/-
Local butterfly bounds for the Q32.32 generator model. The exact forward
operator rescales the Euclidean norm by √2. The error of the represented
twiddle acts only on its own complex input. The inverse uses the half sum
and a rotated half difference.
-/
import FalconQ64.Math.FullExpansionMetric

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Q32
noncomputable section

variable {m : ℕ}

def forward (w : Fin m → ℂ) (x : Vec m) : Vec m := fun p =>
  if p.2 then x (p.1, true) + w p.1 * x (p.1, false)
  else x (p.1, true) - w p.1 * x (p.1, false)

def inverse (w : Fin m → ℂ) (x : Vec m) : Vec m := fun p =>
  if p.2 then (x (p.1, true) + x (p.1, false)) / 2
  else w p.1 * (x (p.1, true) - x (p.1, false)) / 2

private theorem parallelogram (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
  ring

theorem length_forward (w : Fin m → ℂ) (hw : ∀ j, ‖w j‖ = 1) (x : Vec m) :
    length (forward w x) = Real.sqrt 2 * length x := by
  apply length_eq_of_pair_sq _ _ _ (Real.sqrt_nonneg _)
  intro j
  rw [radius_sq, radius_sq, Real.sq_sqrt (by norm_num)]
  change ‖x (j, true) + w j * x (j, false)‖ ^ 2 +
    ‖x (j, true) - w j * x (j, false)‖ ^ 2 = _
  rw [parallelogram, norm_mul, hw, one_mul]

theorem length_inverse (w : Fin m → ℂ) (hw : ∀ j, ‖w j‖ = 1) (x : Vec m) :
    length (inverse w x) = (1 / Real.sqrt 2) * length x := by
  apply length_eq_of_pair_sq _ _ _ (by positivity)
  intro j
  rw [radius_sq, radius_sq, div_pow, Real.sq_sqrt (by norm_num)]
  change ‖(x (j, true) + x (j, false)) / 2‖ ^ 2 +
    ‖w j * (x (j, true) - x (j, false)) / 2‖ ^ 2 = _
  rw [norm_div, norm_div, norm_mul, hw, one_mul, Complex.norm_ofNat,
    div_pow, div_pow, ← add_div, parallelogram]
  ring

theorem forward_sub (w : Fin m → ℂ) (x y : Vec m) :
    forward w x - forward w y = forward w (x - y) := by
  funext p
  simp only [forward, Pi.sub_apply]
  split <;> ring

theorem perturb_forward (w t : Fin m → ℂ) (ht : ∀ j, ‖t j - w j‖ ≤ u) (x : Vec m) :
    length (forward t x - forward w x) ≤ Real.sqrt 2 * u * length x := by
  have hu := u_pos
  apply length_le_of_pair_sq _ _ _ (by positivity)
  intro j
  have ha : (forward t x - forward w x) (j, true) = (t j - w j) * x (j, false) := by
    simp [forward, sub_mul]
  have hb : (forward t x - forward w x) (j, false) = -((t j - w j) * x (j, false)) := by
    simp [forward, sub_mul]
  rw [radius_sq, ha, hb, norm_neg, norm_mul, radius_sq, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num)]
  have hj := pow_le_pow_left₀ (norm_nonneg _) (ht j) 2
  nlinarith [mul_le_mul_of_nonneg_right hj (sq_nonneg ‖x (j, false)‖),
    mul_nonneg (sq_nonneg u) (sq_nonneg ‖x (j, true)‖)]

theorem perturb_inverse (w t : Fin m → ℂ) (ht : ∀ j, ‖t j - w j‖ ≤ u) (x : Vec m) :
    length (inverse t x - inverse w x) ≤ u / Real.sqrt 2 * length x := by
  have hu := u_pos
  apply length_le_of_pair_sq _ _ _ (by positivity)
  intro j
  have ha : (inverse t x - inverse w x) (j, true) = 0 := by simp [inverse]
  have hb : (inverse t x - inverse w x) (j, false) =
      (t j - w j) * (x (j, true) - x (j, false)) / 2 := by
    simp [inverse, sub_mul, sub_div]
  rw [radius_sq, ha, hb, norm_zero, norm_div, norm_mul, Complex.norm_ofNat,
    radius_sq, div_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  have hj := pow_le_pow_left₀ (norm_nonneg _) (ht j) 2
  have hd : ‖x (j, true) - x (j, false)‖ ^ 2 ≤
      2 * (‖x (j, true)‖ ^ 2 + ‖x (j, false)‖ ^ 2) := by
    rw [← parallelogram]
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hj (sq_nonneg ‖x (j, true) - x (j, false)‖),
    mul_le_mul_of_nonneg_left hd (sq_nonneg u)]

end
end FalconQ64.Math.FullExpansion.Q32
