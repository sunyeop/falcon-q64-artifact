/-
Scalar arithmetic contracts in Appendix A.7. These describe the input to
the mathematical generator corollary, not the code of a key generator.
-/
import FalconQ64.Math.FullExpansionStages

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Q32
noncomputable section

variable {m : ℕ}

def Down (x y : ℝ) : Prop := x - u ≤ y ∧ y ≤ x

/-- Multiplication using three real products rounded down. -/
def Product (x y z : ℂ) : Prop :=
  ∃ a b c : ℝ, Down (x.re * y.re) a ∧ Down (x.im * y.im) b ∧
    Down ((x.re + x.im) * (y.re + y.im)) c ∧
    z.re = a - b ∧ z.im = c - a - b

theorem coord_norm {x : ℂ} {a b c : ℝ} (ha : |x.re| ≤ a) (hb : |x.im| ≤ b)
    (hc : 0 ≤ c) (hs : a ^ 2 + b ^ 2 ≤ c ^ 2) : ‖x‖ ≤ c := by
  rw [← sq_le_sq₀ (norm_nonneg _) hc, Complex.sq_norm, Complex.normSq_apply]
  have hr := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hi := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hr hi
  nlinarith

theorem Product.error {x y z : ℂ} (h : Product x y z) : ‖z - x * y‖ ≤ 3 * u := by
  obtain ⟨a, b, c, ⟨hal, hah⟩, ⟨hbl, hbh⟩, ⟨hcl, hch⟩, hre, him⟩ := h
  have hu := u_pos
  apply coord_norm (a := u) (b := 2 * u)
  · rw [Complex.sub_re, hre, Complex.mul_re, abs_le]
    constructor <;> linarith
  · rw [Complex.sub_im, him, Complex.mul_im, abs_le]
    constructor <;> linarith
  · positivity
  · nlinarith [sq_nonneg u]

def Half (x y : ℂ) : Prop := |y.re - x.re / 2| ≤ u / 2 ∧ |y.im - x.im / 2| ≤ u / 2

theorem Half.error {x y : ℂ} (h : Half x y) : ‖y - x / 2‖ ≤ u := by
  have h1 : |(y - x / 2).re| ≤ u / 2 := by simpa using h.1
  have h2 : |(y - x / 2).im| ≤ u / 2 := by simpa using h.2
  exact coord_norm h1 h2 u_pos.le (by nlinarith [sq_nonneg u])

/-- Packed output of each butterfly. -/
def ForwardRound (t : Fin m → ℂ) (X Y : Vec m) : Prop :=
  ∀ j, ∃ z, Product (t j) (X (j, false)) z ∧
    Y (j, true) = X (j, true) + z ∧ Y (j, false) = X (j, true) - z

theorem ForwardRound.error {t : Fin m → ℂ} {X Y : Vec m} (h : ForwardRound t X Y)
    (p : Fin m × Bool) : ‖Y p - forward t X p‖ ≤ 3 * u := by
  obtain ⟨j, b⟩ := p
  obtain ⟨z, hz, ha, hb⟩ := h j
  cases b
  · change ‖Y (j, false) - (X (j, true) - t j * X (j, false))‖ ≤ _
    rw [hb, show X (j, true) - z - (X (j, true) - t j * X (j, false)) =
      -(z - t j * X (j, false)) by ring, norm_neg]
    exact hz.error
  · change ‖Y (j, true) - (X (j, true) + t j * X (j, false))‖ ≤ _
    rw [ha, add_sub_add_left_eq_sub]
    exact hz.error

def InverseRound (t : Fin m → ℂ) (X Y : Vec m) : Prop :=
  ∀ j, Half (X (j, true) + X (j, false)) (Y (j, true)) ∧
    ((∃ d, Half (X (j, true) - X (j, false)) d ∧ Product (t j) d (Y (j, false))) ∨
     (∃ d, Product (t j) (X (j, true) - X (j, false)) d ∧ Half d (Y (j, false))))

private theorem sub_norm {x y z : ℂ} : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)

theorem InverseRound.error {w t : Fin m → ℂ} {X Y : Vec m}
    (h : InverseRound t X Y) (hw : ∀ j, ‖w j‖ = 1) (ht : ∀ j, ‖t j - w j‖ ≤ u)
    (j : Fin m) : radius (Y - inverse t X) j ≤ 6 * u := by
  obtain ⟨ha, hb⟩ := h j
  have hu := u_pos
  have h1 : ‖(Y - inverse t X) (j, true)‖ ≤ u := ha.error
  have h2 : ‖(Y - inverse t X) (j, false)‖ ≤ 5 * u := by
    change ‖Y (j, false) - t j * (X (j, true) - X (j, false)) / 2‖ ≤ _
    rcases hb with ⟨d, hd, hz⟩ | ⟨d, hd, hz⟩
    · have h' : ‖t j‖ ≤ 2 := by
        have hh := norm_sub_norm_le (t j) (w j)
        rw [hw] at hh
        linarith [ht j, show u ≤ 1 by norm_num [u]]
      apply le_trans (sub_norm (y := t j * d))
      rw [mul_div_assoc, ← mul_sub, norm_mul]
      linarith [hz.error, mul_le_mul h' hd.error (norm_nonneg _) (by norm_num)]
    · apply le_trans (sub_norm (y := d / 2))
      rw [← sub_div, norm_div, Complex.norm_ofNat]
      linarith [hz.error, hd.error]
  rw [← sq_le_sq₀ (radius_nonneg _ _) (by positivity), radius_sq]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2,
    sq_nonneg u]

/-- Two floored squares, one for each component. -/
def Squares (x : ℂ) (s : ℝ) : Prop :=
  ∃ a b, Down (x.re ^ 2) a ∧ Down (x.im ^ 2) b ∧ s = a + b

theorem Squares.error {x : ℂ} {s : ℝ} (h : Squares x s) :
    ‖x‖ ^ 2 - 2 * u ≤ s ∧ s ≤ ‖x‖ ^ 2 := by
  obtain ⟨a, b, ⟨hal, hah⟩, ⟨hbl, hbh⟩, rfl⟩ := h
  rw [Complex.sq_norm, Complex.normSq_apply]
  constructor <;> linarith

def Denominator (X : Vec m) (D : Fin m → ℝ) : Prop :=
  ∀ j, ∃ a b, Squares (X (j, true)) a ∧ Squares (X (j, false)) b ∧ D j = a + b

theorem Denominator.error {X : Vec m} {D : Fin m → ℝ} (h : Denominator X D) (j : Fin m) :
    radius X j ^ 2 - 4 * u ≤ D j ∧ D j ≤ radius X j ^ 2 := by
  obtain ⟨a, b, ha, hb, he⟩ := h j
  rw [he, radius_sq]
  constructor <;> linarith [ha.error.1, ha.error.2, hb.error.1, hb.error.2]

end
end FalconQ64.Math.FullExpansion.Q32
