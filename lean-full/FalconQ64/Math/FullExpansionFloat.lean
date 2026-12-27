/-
The scalar binary64 model from Appendix A.7. Only the mathematical error
calculus is formalized. A real operation is rounded to nearest, with
an additive allowance for gradual underflow. Overflow is excluded by
the arithmetic model.
-/
import FalconQ64.Math.FullExpansionRound

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Binary64
noncomputable section

open Q32 (Vec Perm radius radius_nonneg radius_sq coord_norm)

def u : ℝ := 1 / 2 ^ 53

def tiny : ℝ := 1 / 2 ^ 1022

theorem u_pos : 0 < u := by norm_num [u]
theorem tiny_pos : 0 < tiny := by norm_num [tiny]

def Round (x y : ℝ) : Prop := |y - x| ≤ u * |x| + tiny

def RoundPair (x y : ℂ) : Prop := Round x.re y.re ∧ Round x.im y.im

def Root (w t : ℂ) : Prop := ‖w‖ = 1 ∧ |t.re - w.re| ≤ u ∧ |t.im - w.im| ≤ u

theorem Root.error {w t : ℂ} (h : Root w t) : ‖t - w‖ ≤ 2 * u := by
  have hu := u_pos
  exact coord_norm h.2.1 h.2.2 (by positivity) (by nlinarith [sq_nonneg u])

theorem Root.norm {w t : ℂ} (h : Root w t) : ‖t‖ ≤ 1 + 2 * u := by
  have h1 := norm_sub_norm_le t w
  rw [h.1] at h1
  linarith [h.error]

theorem RoundPair.error {x y : ℂ} (h : RoundPair x y) :
    ‖y - x‖ ≤ 2 * u * ‖x‖ + 2 * tiny := by
  have hu := u_pos
  have ht := tiny_pos
  have ha : |(y - x).re| ≤ u * ‖x‖ + tiny :=
    h.1.trans (add_le_add (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm x) hu.le) le_rfl)
  have hb : |(y - x).im| ≤ u * ‖x‖ + tiny :=
    h.2.trans (add_le_add (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm x) hu.le) le_rfl)
  exact coord_norm ha hb (by positivity) (by nlinarith [sq_nonneg (u * ‖x‖ + tiny)])

theorem Round.neg {x y : ℝ} (h : Round x y) : Round (-x) (-y) := by
  unfold Round
  rw [show -y - -x = -(y - x) by ring, abs_neg, abs_neg]
  exact h

/-- Two independently rounded products followed by one rounded addition. -/
def Dot (a b x : ℝ) : Prop := ∃ c d, Round a c ∧ Round b d ∧ Round (c + d) x

theorem Dot.absolute {a b x : ℝ} (h : Dot a b x) :
    |x - (a + b)| ≤ (2 * u + u ^ 2) * (|a| + |b|) + (3 + 2 * u) * tiny := by
  obtain ⟨c, d, hc, hd, hx⟩ := h
  have hu := u_pos
  have have_c : |c| ≤ (1 + u) * |a| + tiny := by
    have h1 := abs_add_le (c - a) a
    rw [sub_add_cancel] at h1
    unfold Round at hc
    linarith
  have have_d : |d| ≤ (1 + u) * |b| + tiny := by
    have h1 := abs_add_le (d - b) b
    rw [sub_add_cancel] at h1
    unfold Round at hd
    linarith
  have h1 : |c + d| ≤ (1 + u) * (|a| + |b|) + 2 * tiny := by
    linarith [abs_add_le c d]
  have hA := abs_add_le (x - (c + d)) ((c - a) + (d - b))
  rw [show x - (c + d) + (c - a + (d - b)) = x - (a + b) by ring] at hA
  unfold Round at hx hc hd
  linarith [abs_add_le (c - a) (d - b), mul_le_mul_of_nonneg_left h1 hu.le]

theorem Dot.error {a b x M : ℝ} (h : Dot a b x) (hM : 0 ≤ M)
    (hm : |a| + |b| ≤ (1 + 2 * u) * M) :
    |x - (a + b)| ≤ 3 * u * M + 4 * tiny := by
  have hu := u_pos
  have ht := tiny_pos
  have h3 : (2 * u + u ^ 2) * (1 + 2 * u) ≤ 3 * u := by norm_num [u]
  have h4 : 3 + 2 * u ≤ 4 := by norm_num [u]
  apply h.absolute.trans
  apply add_le_add _ (mul_le_mul_of_nonneg_right h4 ht.le)
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 hM)

def Product (t x y : ℂ) : Prop :=
  Dot (t.re * x.re) (-(t.im * x.im)) y.re ∧ Dot (t.re * x.im) (t.im * x.re) y.im

private theorem cauchy {a b c d r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr' : r ^ 2 = a ^ 2 + b ^ 2) (hs' : s ^ 2 = c ^ 2 + d ^ 2) :
    |a * c| + |b * d| ≤ r * s := by
  rw [← sq_le_sq₀ (by positivity) (mul_nonneg hr hs), mul_pow, hr', hs',
    abs_mul, abs_mul]
  have hh := sq_nonneg (|a| * |d| - |b| * |c|)
  rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs] at hh
  rw [add_sq, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs]
  linarith

theorem Product.error {w t x y : ℂ} (h : Product t x y) (hw : Root w t) :
    ‖y - w * x‖ ≤ 10 * u * ‖x‖ + 8 * tiny := by
  have hu := u_pos
  have ht := tiny_pos
  have hm (v : ℂ) : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 := mul_le_mul_of_nonneg_right hw.norm (norm_nonneg x)
  have h2 := h.1.error (norm_nonneg x) (by
    rw [abs_neg]
    exact (cauchy (norm_nonneg t) (norm_nonneg x) (hm t) (hm x)).trans h1)
  have h3 := h.2.error (norm_nonneg x) (by
    exact (cauchy (norm_nonneg t) (norm_nonneg x) (hm t)
      ((hm x).trans (add_comm _ _))).trans h1)
  have hr : |(y - t * x).re| ≤ 3 * u * ‖x‖ + 4 * tiny := by
    rw [Complex.sub_re, Complex.mul_re, sub_eq_add_neg (t.re * x.re)]
    exact h2
  have hi : |(y - t * x).im| ≤ 3 * u * ‖x‖ + 4 * tiny := by
    rw [Complex.sub_im, Complex.mul_im]
    exact h3
  have hp : ‖y - t * x‖ ≤ 6 * u * ‖x‖ + 8 * tiny :=
    coord_norm hr hi (by positivity) (by nlinarith [sq_nonneg (3 * u * ‖x‖ + 4 * tiny)])
  have hs := norm_add_le (y - t * x) (t * x - w * x)
  rw [sub_add_sub_cancel, ← sub_mul, norm_mul] at hs
  linarith [mul_le_mul_of_nonneg_right hw.error (norm_nonneg x),
    mul_nonneg hu.le (norm_nonneg x)]

end
end FalconQ64.Math.FullExpansion.Binary64
