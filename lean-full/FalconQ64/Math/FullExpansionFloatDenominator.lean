/-
Appendix A.7, scalar binary64. Round the four real squares and the three
additions. The pointwise denominator floor is derived from the determinant
and the combined forward error, before bounding the reciprocal.
-/
import FalconQ64.Math.FullExpansionFloatStages
import FalconQ64.Math.FullExpansionFreq

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace FalconQ64.Math.FullExpansion.Binary64
noncomputable section

open FalconQ64.Spec.KeyDomain
open Q32 (Vec length radius radius_sq radius_le Initial freq)

variable {m n : ℕ} {f g F G : Poly n}

def delta : ℝ := 1 / 2 ^ 27

def Denominator (X : Vec m) (D : Fin m → ℝ) : Prop :=
  ∀ j, ∃ a b, Dot ((X (j, true)).re ^ 2) ((X (j, true)).im ^ 2) a ∧
    Dot ((X (j, false)).re ^ 2) ((X (j, false)).im ^ 2) b ∧ Round (a+b) (D j)

private theorem squares {x : ℂ} {a : ℝ} (h : Dot (x.re ^ 2) (x.im ^ 2) a) :
    |a - ‖x‖ ^ 2| ≤ (5 / 2 * u) * ‖x‖ ^ 2 + 4 * tiny := by
  have h1 := h.absolute
  rw [abs_of_nonneg (sq_nonneg x.re), abs_of_nonneg (sq_nonneg x.im)] at h1
  rw [show ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring]
  exact h1.trans (add_le_add
    (mul_le_mul_of_nonneg_right (by norm_num [u]) (by positivity))
    (mul_le_mul_of_nonneg_right (by norm_num [u]) tiny_pos.le))

theorem Denominator.error {X : Vec m} {D : Fin m → ℝ}
    (h : Denominator X D) (j : Fin m) (hr : 1 / 512 < radius X j ^ 2) :
    |D j - radius X j ^ 2| < 4 * u * radius X j ^ 2 := by
  obtain ⟨a, b, ha, hb, hc⟩ := h j
  have hu := u_pos
  have h1 : |a + b - radius X j ^ 2| ≤ 5 / 2 * u * radius X j ^ 2 + 8 * tiny := by
    rw [radius_sq, show a + b - (‖X (j, true)‖ ^ 2 + ‖X (j, false)‖ ^ 2) =
      (a - ‖X (j, true)‖ ^ 2) + (b - ‖X (j, false)‖ ^ 2) by ring]
    apply (abs_add_le _ _).trans
    linarith [squares ha, squares hb]
  have h2 : |a + b| ≤ (1 + 5 / 2 * u) * radius X j ^ 2 + 8 * tiny := by
    have hh := abs_add_le (a + b - radius X j ^ 2) (radius X j ^ 2)
    rw [sub_add_cancel, abs_of_nonneg (sq_nonneg (radius X j))] at hh
    linarith
  have h3 := abs_add_le (D j - (a+b)) (a+b - radius X j ^ 2)
  rw [sub_add_sub_cancel] at h3
  have h4 := mul_le_mul_of_nonneg_left h2 hu.le
  have h5 : (9 + 8 * u) * tiny < (u / 4) * (1 / 512) := by norm_num [u, tiny]
  have h6 := mul_lt_mul_of_pos_left hr (show 0 < u / 4 by positivity)
  have h7 := mul_le_mul_of_nonneg_right
    (show 5 / 2 * u ^ 2 ≤ u / 4 by norm_num [u]) (sq_nonneg (radius X j))
  unfold Round at hc
  linarith

/-- The dependence of the denominator error on the input size is
eliminated by the determinant and the upper bound on S. -/
theorem represented (h : Initial f g F G) {x X : Vec (n / 2)} (hf : Q32.Fourier f g x)
    (he : length (X - x) < 1 / 2 ^ 31) (j : Fin (n / 2)) :
    1 / 512 < radius X j ^ 2 ∧ radius X j ≤ 2991 ∧
    radius X j ≤ (1 + delta) * radius x j := by
  have hv := h.slot_lower hf j
  have hh := (Q32.min_radius X x j).trans he.le
  obtain ⟨hh1, hh2⟩ := abs_le.mp hh
  have hm : n / 2 ≤ 512 := by have := h.deg; omega
  have h1 := Q32.sqrt_m_le hm
  have h2 := h.firstNorm
  rw [← hf.length_eq] at h2
  have hX : 1 / 16 < radius X j := by linarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · linarith [radius_le x j, h2]
  · unfold delta
    linarith

theorem Denominator.range {X : Vec m} {D : Fin m → ℝ}
    (hd : Denominator X D) (j : Fin m)
    (hr : 1 / 512 < radius X j ^ 2) (hm : radius X j ≤ 2991) :
    1 / 1024 ≤ D j ∧ D j ≤ 2 ^ 24 := by
  have h := abs_lt.mp (hd.error j hr)
  have hm' := pow_le_pow_left₀ (Q32.radius_nonneg _ _) hm 2
  unfold u at h
  constructor <;> linarith

theorem reciprocal {X : Vec m} {D : Fin m → ℝ} {R : ℝ}
    (hd : Denominator X D) (j : Fin m)
    (hr : 1 / 512 < radius X j ^ 2) (hm : radius X j ≤ 2991)
    (hR : Round (1 / D j) R) :
    0 < R ∧ R ≤ 2048 ∧ 1 - 8 * u ≤ R * radius X j ^ 2 := by
  obtain ⟨hlo, hhi⟩ := hd.range j hr hm
  have h0 : 0 < D j := by linarith
  have h1 : 1 / 2 ^ 24 ≤ 1 / D j := one_div_le_one_div_of_le h0 hhi
  have h2 : 1 / D j ≤ 1024 := by rw [div_le_iff₀ h0]; linarith
  have h3 : tiny ≤ u * (1 / D j) := le_trans (by norm_num [tiny, u])
    (mul_le_mul_of_nonneg_left h1 u_pos.le)
  unfold Round at hR
  rw [abs_of_pos (by positivity : 0 < 1 / D j), abs_le] at hR
  have h4 : (1 - 2 * u) * (1 / D j) ≤ R := by linarith
  have h5 : 0 < R := lt_of_lt_of_le
    (mul_pos (by norm_num [u]) (by positivity)) h4
  refine ⟨h5, ?_, ?_⟩
  · have h6 := mul_le_mul_of_nonneg_left h2 u_pos.le
    linarith [show u ≤ 1 / 4 by norm_num [u]]
  · have h6 := mul_le_mul_of_nonneg_right h4 h0.le
    rw [mul_assoc, one_div_mul_cancel h0.ne', mul_one] at h6
    have h7 : D j ≤ (1 + 4 * u) * radius X j ^ 2 := by
      linarith [(abs_lt.mp (hd.error j hr)).2]
    have h8 := mul_le_mul_of_nonneg_left h7 h5.le
    have hu := u_pos
    apply (mul_le_mul_iff_left₀ (show 0 < 1 + 4 * u by positivity)).mp
    linarith [sq_nonneg u]

end
end FalconQ64.Math.FullExpansion.Binary64
