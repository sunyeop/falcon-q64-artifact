/-
The two scalar multiplications in the binary64 dual. Work with the
represented reciprocal, retaining its one-sided bound until normalization.
-/
import FalconQ64.Math.FullExpansionFloatDenominator
import FalconQ64.Math.FullExpansionDual

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Binary64
noncomputable section

open FalconQ64.Spec.KeyDomain
open Q32 (Vec length radius radius_sq length_nonneg length_sq_radius length_sub
  weight weight_radius Initial freq)

variable {m n : ℕ} {f g F G : Poly n}

/-- Multiply one coefficient by q and then by the reciprocal. -/
def Twice (x R y : ℝ) : Prop := ∃ p, Round (12289 * x) p ∧ Round (p * R) y

theorem Twice.error {x R y : ℝ} (h : Twice x R y) (hR : 0 < R) (hB : R ≤ 2048) :
    |y - 12289 * R * x| ≤ 3 * u * |12289 * R * x| + 5000 * tiny := by
  obtain ⟨p, hp, hy⟩ := h
  have hu := u_pos
  have ht := tiny_pos
  have h1 : |p * R - 12289 * R * x| ≤ u * |12289 * R * x| + 2048 * tiny := by
    rw [show p * R - 12289 * R * x = (p - 12289 * x) * R by ring,
      show 12289 * R * x = (12289 * x) * R by ring, abs_mul, abs_mul (12289 * x), abs_of_pos hR]
    unfold Round at hp
    linarith [mul_le_mul_of_nonneg_right hp hR.le, mul_le_mul_of_nonneg_left hB ht.le]
  have h2 : |p * R| ≤ (1 + u) * |12289 * R * x| + 2048 * tiny := by
    have hh := abs_add_le (p * R - 12289 * R * x) (12289 * R * x)
    rw [sub_add_cancel] at hh
    linarith
  have h3 := abs_add_le (y - p * R) (p * R - 12289 * R * x)
  rw [sub_add_sub_cancel] at h3
  unfold Round at hy
  linarith [mul_le_mul_of_nonneg_left h2 hu.le,
    mul_le_mul_of_nonneg_right (show u ^ 2 ≤ u by norm_num [u]) (abs_nonneg (12289 * R * x)),
    mul_le_mul_of_nonneg_right (show 2048 * u ≤ 1 by norm_num [u]) ht.le]

def ReciprocalVector (X Y : Vec m) (R : Fin m → ℝ) : Prop :=
  ∀ p, Twice (X p).re (R p.1) (Y p).re ∧ Twice (-(X p).im) (R p.1) (Y p).im

def weighted (X : Vec m) (R : Fin m → ℝ) : Vec m :=
  weight X (fun j => 12289 * R j)

theorem ReciprocalVector.error {X Y : Vec m} {R : Fin m → ℝ}
    (h : ReciprocalVector X Y R) (hR : ∀ j, 0 < R j ∧ R j ≤ 2048) (p : Fin m × Bool) :
    ‖Y p - weighted X R p‖ ≤ 6 * u * ‖weighted X R p‖ + 10000 * tiny := by
  have hu := u_pos
  have ht := tiny_pos
  obtain ⟨h1, h2⟩ := hR p.1
  have hr : |(Y p - weighted X R p).re| ≤ 3 * u * |(weighted X R p).re| + 5000 * tiny := by
    simpa [weighted, weight] using (h p).1.error h1 h2
  have hi : |(Y p - weighted X R p).im| ≤ 3 * u * |(weighted X R p).im| + 5000 * tiny := by
    simpa [weighted, weight] using (h p).2.error h1 h2
  have hx := hr.trans (add_le_add (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
    (by positivity)) le_rfl)
  have hy := hi.trans (add_le_add (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _)
    (by positivity)) le_rfl)
  exact Q32.coord_norm hx hy (by positivity)
    (by nlinarith [sq_nonneg (3 * u * ‖weighted X R p‖ + 5000 * tiny)])

theorem ReciprocalVector.lower {X Y : Vec m} {R : Fin m → ℝ}
    (h : ReciprocalVector X Y R) (hm : m ≤ 512) (hR : ∀ j, 0 < R j ∧ R j ≤ 2048) :
    (1 - 6 * u) * length (weighted X R) - 320000 * tiny ≤ length Y := by
  have hu := u_pos
  have ht := tiny_pos
  have h1 := Q32.length_triangle (Y - weighted X R)
    (fun p => ((6 * u : ℝ) : ℂ) * weighted X R p)
    (fun _ => ((10000 * tiny : ℝ) : ℂ)) (fun p => by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact h.error hR p)
  rw [Q32.length_scale _ _ (by positivity), Q32.length_constant,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
  have h2 : Real.sqrt (2 * m) ≤ 32 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [show (m : ℝ) ≤ 512 by exact_mod_cast hm]
  have h3 := length_sub (weighted X R) Y
  have he : length (weighted X R - Y) = length (Y - weighted X R) := by
    simp only [length, Pi.sub_apply, norm_sub_rev (weighted _ _ _) (Y _)]
  rw [he] at h3
  linarith [mul_le_mul_of_nonneg_right h2 ht.le]

def DualStep (X Y : Vec m) : Prop :=
  ∃ (D R : Fin m → ℝ), Denominator X D ∧
    (∀ j, Round (1 / D j) (R j)) ∧ ReciprocalVector X Y R

def H (f g : Poly n) : ℝ := Real.sqrt (Tmean n f g) / (1 + delta)

theorem H_nonneg (f g : Poly n) : 0 ≤ H f g := by unfold H delta; positivity

theorem H_sq (h : Initial f g F G) : H f g ^ 2 = Tmean n f g / (1 + delta) ^ 2 := by
  rw [H, div_pow, h.dual_sq]

theorem H_le (h : Initial f g F G) : H f g ≤ 6000 := by
  have hn : (n : ℝ) ≤ 1024 := by exact_mod_cast (show n ≤ 1024 by have := h.deg; omega)
  have h1 : Real.sqrt (Tmean n f g) ≤ 6000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [h.dual_bound]
  rw [H, div_le_iff₀ (by unfold delta; positivity)]
  unfold delta
  linarith

private theorem weighted_bound {x X : Vec (n / 2)} {R : Fin (n / 2) → ℝ}
    (h : Initial f g F G) (hf : Q32.Fourier f g x) (he : length (X - x) < 1 / 2 ^ 31)
    (hR : ∀ j, 0 < R j ∧ R j ≤ 2048 ∧ 1 - 8 * u ≤ R j * radius X j ^ 2) :
    (1 - 8 * u) * H f g ≤ length (weighted X R) / Real.sqrt (n / 2 : ℕ) := by
  have hp : 0 < Real.sqrt (n / 2 : ℕ) := by
    have hm : 0 < n / 2 := by have := h.deg; omega
    positivity
  have hc : 0 ≤ (1 - 8 * u) / (1 + delta) := by norm_num [u, delta]
  rw [le_div_iff₀ hp, H, show (1 - 8 * u) * (Real.sqrt (Tmean n f g) / (1 + delta)) *
      Real.sqrt (n / 2 : ℕ) = (1 - 8 * u) / (1 + delta) *
        (Real.sqrt (n / 2 : ℕ) * Real.sqrt (Tmean n f g)) by ring]
  rw [← sq_le_sq₀ (by positivity) (length_nonneg _), mul_pow, h.slot_total hf, length_sq_radius,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hv : 0 < radius x j := lt_trans (by norm_num) (h.slot_lower hf j)
  have hl := (represented h hf he j).2.2
  have hx : 0 < radius X j := by
    have hx' := (represented h hf he j).1
    nlinarith [Q32.radius_nonneg X j]
  have hd : 0 < 1 + delta := by unfold delta; positivity
  obtain ⟨hr, _, hh⟩ := hR j
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [weighted, weight_radius, abs_of_pos (by positivity)]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ R j * radius X j by positivity)]

theorem DualStep.lower {x X Y : Vec (n / 2)}
    (hd : DualStep X Y) (h : Initial f g F G) (hf : Q32.Fourier f g x)
    (he : length (X - x) < 1 / 2 ^ 31) :
    (1 - 16 * u) * H f g - 320000 * tiny ≤ length Y / Real.sqrt (n / 2 : ℕ) := by
  obtain ⟨D, R, hD, hR, hv⟩ := hd
  have hm : n / 2 ≤ 512 := by have := h.deg; omega
  have h1 (j) : 0 < R j ∧ R j ≤ 2048 ∧ 1 - 8 * u ≤ R j * radius X j ^ 2 := by
    have hx := represented h hf he j
    exact reciprocal hD j hx.1 hx.2.1 (hR j)
  have h2 := weighted_bound h hf he h1
  have h3 := hv.lower hm (fun j => ⟨(h1 j).1, (h1 j).2.1⟩)
  have h4 : 1 ≤ Real.sqrt (n / 2 : ℕ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simpa using (show 1 ≤ ((n / 2 : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ n / 2 by have := h.deg; omega))
  have hp : 0 < Real.sqrt (n / 2 : ℕ) := by linarith
  have hu := u_pos
  have hh := H_nonneg f g
  have h5 := mul_le_mul_of_nonneg_right
    (show 1 - 16 * u ≤ (1 - 6 * u) * (1 - 8 * u) by norm_num [u])
    (mul_nonneg hh hp.le)
  rw [le_div_iff₀ hp] at h2 ⊢
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - 6 * u by norm_num [u]),
    mul_le_mul_of_nonneg_right h4 tiny_pos.le]

end
end FalconQ64.Math.FullExpansion.Binary64
