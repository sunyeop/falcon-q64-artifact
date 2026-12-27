/-
Appendix A.7, the dual vector. The lower bound uses e = c H, not a
worst-case relative error computed from the low-frequency floor. This
dependence is needed for the larger cutoff.
-/
import FalconQ64.Math.FullExpansionFreq
import FalconQ64.Math.FullExpansionRound

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Q32
noncomputable section

open FalconQ64.Spec.KeyDomain

variable {m n : ℕ} {f g F G : Poly n}

def weight (X : Vec m) (c : Fin m → ℝ) : Vec m :=
  fun p => (c p.1 : ℂ) * starRingEnd ℂ (X p)

theorem weight_radius (X : Vec m) (c : Fin m → ℝ) (j : Fin m) :
    radius (weight X c) j = |c j| * radius X j := by
  rw [← sq_eq_sq₀ (radius_nonneg _ _) (mul_nonneg (abs_nonneg _) (radius_nonneg _ _)),
    radius_sq, mul_pow, radius_sq]
  simp only [weight, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, mul_pow]
  ring

theorem weight_diff (X : Vec m) (c d : Fin m → ℝ) :
    weight X c - weight X d = weight X (c - d) := by
  ext p
  all_goals simp [weight, sub_mul]

theorem weight_bound (X : Vec m) (c : Fin m → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hc : ∀ j, |c j| ≤ a) : length (weight X c) ≤ a * length X := by
  apply length_le_of_pair_sq _ _ _ ha
  intro j
  rw [weight_radius, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hc j) 2) (sq_nonneg _)

/-- The exact output using the represented input and its floored sum. -/
def dual (X : Vec m) (D : Fin m → ℝ) := weight X (fun j => 12289 / D j)

def c (m : ℕ) : ℝ := E * Real.sqrt m / 12289

def a : ℝ := 12289 * u * (130 + E) / 2 + 2 * u

/-- A reciprocal followed by two scalar multiplications per frequency. -/
def RoundedDual (X Y : Vec m) (D : Fin m → ℝ) : Prop :=
  ∃ R : Fin m → ℝ, (∀ j, |R j - 1 / D j| ≤ u / 2) ∧
    ∀ p, Down (12289 * R p.1 * (X p).re) (Y p).re ∧
      Down (-(12289 * R p.1 * (X p).im)) (Y p).im

theorem RoundedDual.error {X Y : Vec m} {D : Fin m → ℝ}
    (h : RoundedDual X Y D) (hm : 1 ≤ Real.sqrt m)
    (hX : length X ≤ Real.sqrt m * 130 + E) :
    length (Y - dual X D) ≤ Real.sqrt m * a := by
  obtain ⟨R, hR, hY⟩ := h
  have hu := u_pos
  have he := E_pos
  let C : Fin m → ℝ := fun j => 12289 * R j
  have hx (p : Fin m × Bool) : ‖(Y - weight X C) p‖ ^ 2 ≤ 2 * u ^ 2 := by
    obtain ⟨⟨hrl, hrh⟩, ⟨hil, hih⟩⟩ := hY p
    have hr : |(Y p).re - 12289 * R p.1 * (X p).re| ≤ u := by
      rw [abs_le]; constructor <;> linarith
    have hi : |(Y p).im - (-(12289 * R p.1 * (X p).im))| ≤ u := by
      rw [abs_le]; constructor <;> linarith
    have hr' := pow_le_pow_left₀ (abs_nonneg _) hr 2
    have hi' := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hr' hi'
    simp [weight, C, Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have h0 : length (Y - weight X C) ≤ Real.sqrt m * (2 * u) := by
    apply length_le_of_pair _ _ (by positivity)
    intro j
    rw [← sq_le_sq₀ (radius_nonneg _ _) (by positivity), radius_sq]
    nlinarith [hx (j, true), hx (j, false)]
  have h1 : length (weight X C - dual X D) ≤ (12289 * u / 2) * length X := by
    rw [dual, weight_diff]
    apply weight_bound _ _ _ (by positivity)
    intro j
    simp only [Pi.sub_apply, C]
    rw [show 12289 * R j - 12289 / D j = 12289 * (R j - 1 / D j) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 12289)]
    linarith [hR j]
  have h2 : length X ≤ Real.sqrt m * (130 + E) := by
    nlinarith [mul_le_mul_of_nonneg_right hm he.le]
  apply (length_dist _ (weight X C) _).trans
  unfold a
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 12289 * u / 2 by positivity)]

namespace Initial

variable {x X : Vec (n / 2)} {D : Fin (n / 2) → ℝ}
  (h : Initial f g F G) (hf : Fourier f g x) (he : length (X - x) ≤ E) (hd : Denominator X D)

include h hf he in
theorem represented_lower (j : Fin (n / 2)) :
    1 / 11 - E ≤ radius X j := by
  have h1 := (abs_le.mp ((min_radius X x j).trans he)).1
  linarith [h.slot_lower hf j]

include h hf he hd in
theorem denominator_lower (j : Fin (n / 2)) :
    1 / 253 < D j := by
  have hh := pow_le_pow_left₀ (show 0 ≤ 1 / 11 - E by norm_num [E])
    (h.represented_lower hf he j) 2
  have hh' : 1 / 253 < (1 / 11 - E) ^ 2 - 4 * u := by norm_num [E, u]
  linarith [(hd.error j).1]

include h hf he hd in
theorem dual_radius (j : Fin (n / 2)) :
    radius (dual X D) j = 12289 / D j * radius X j := by
  have hj := h.denominator_lower hf he hd j
  have hd0 : 0 < D j := by linarith
  rw [dual, weight_radius, abs_of_pos (by positivity)]

include h hf he hd in
theorem lower (j : Fin (n / 2)) :
    12289 / radius x j ≤
      (1 + c (n / 2) * Real.sqrt (Tmean n f g)) * radius (dual X D) j := by
  let H := Real.sqrt (Tmean n f g)
  have hv := h.slot_lower hf j
  have hv' : 0 < radius x j := by linarith
  have hx : 0 < radius X j := lt_of_lt_of_le (by norm_num [E]) (h.represented_lower hf he j)
  have hd' : 0 < D j := lt_trans (by norm_num) (h.denominator_lower hf he hd j)
  have h0 : E ≤ c (n / 2) * H * radius x j := by
    unfold c H
    linarith [mul_le_mul_of_nonneg_left (h.slot_local hf j) E_pos.le]
  have h1 : radius X j ≤ (1 + c (n / 2) * H) * radius x j := by
    linarith [(abs_le.mp ((min_radius X x j).trans he)).2]
  rw [h.dual_radius hf he hd j]
  change 12289 / radius x j ≤ (1 + c (n / 2) * H) * (12289 / D j * radius X j)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h1 hx.le, (hd.error j).2]

include h hf he hd in
theorem upper (j : Fin (n / 2)) :
    radius (dual X D) j ≤ 4097 / 4096 * (12289 / radius x j) := by
  have hv := h.slot_lower hf j
  have hv' : 0 < radius x j := by linarith
  have hx := h.represented_lower hf he j
  have hx' : 0 < radius X j := lt_of_lt_of_le (by norm_num [E]) hx
  have hd' : 0 < D j := lt_trans (by norm_num) (h.denominator_lower hf he hd j)
  have h1 : radius x j ≤ radius X j + E := by
    linarith [(abs_le.mp ((min_radius X x j).trans he)).1]
  have h2 : 0 ≤ radius X j - 4096 * E := by
    linarith [show 4096 * E ≤ 1 / 11 - E by norm_num [E]]
  have h3 : 4097 * (4 * u) ≤ (1 / 11 - E) * (1 / 11 - E - 4096 * E) := by norm_num [u, E]
  have h4 := mul_le_mul hx (sub_le_sub hx (le_refl (4096 * E))) (show 0 ≤ 1 / 11 - E - 4096 * E by norm_num [E]) hx'.le
  rw [h.dual_radius hf he hd j]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hx'.le, (hd.error j).1]

include h hf he hd in
theorem dual_bounds :
    Real.sqrt (n / 2 : ℕ) * Real.sqrt (Tmean n f g) ≤
      (1 + c (n / 2) * Real.sqrt (Tmean n f g)) * length (dual X D) ∧
    length (dual X D) ≤ 4097 / 4096 *
      (Real.sqrt (n / 2 : ℕ) * Real.sqrt (Tmean n f g)) := by
  have hc : 0 ≤ c (n / 2) := by unfold c; have := E_pos; positivity
  have hZ := length_nonneg (dual X D)
  constructor
  · rw [← sq_le_sq₀ (by positivity) (by positivity), h.slot_total hf, mul_pow,
      length_sq_radius, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (div_nonneg (by norm_num) (radius_nonneg _ _)) (h.lower hf he hd j) 2
  · rw [← sq_le_sq₀ hZ (by positivity), mul_pow, h.slot_total hf, length_sq_radius, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (radius_nonneg _ _) (h.upper hf he hd j) 2

end Initial

end
end FalconQ64.Math.FullExpansion.Q32
