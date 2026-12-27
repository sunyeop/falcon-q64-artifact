/-
Appendix C.3. The three coefficient differences and the two products
by the rounded square are estimated in units of the last Q64 place.
-/
import FalconQ64.Math.FullWeightPolynomial

set_option autoImplicit false

namespace FalconQ64.Math.FullWeight

/-- The real inequalities for the six high products in the evaluation
of P. The word w is the result before the five squarings. -/
structure Circuit (r w a₁ a₃ a₅ s B A : ℝ) : Prop where
  lo : 0 ≤ r
  hi : r < 1
  odd₁ : r * 399572145162490215 - 1 < a₁ ∧ a₁ ≤ r * 399572145162490215
  odd₃ : r * 31246030782652 - 1 < a₃ ∧ a₃ ≤ r * 31246030782652
  pos₃ : 0 ≤ a₃
  odd₅ : r * 725120990 - 1 < a₅ ∧ a₅ ≤ r * 725120990
  pos₅ : 0 ≤ a₅
  square : r ^ 2 * 2 ^ 64 - 1 < s ∧ s ≤ r ^ 2 * 2 ^ 64
  inner : s * (169195038448 - a₅) / 2 ^ 64 - 1 < B ∧ B ≤ s * (169195038448 - a₅) / 2 ^ 64
  posB : 0 ≤ B
  outer : s * (4327536027821671 - a₃ + B) / 2 ^ 64 - 1 < A ∧
    A ≤ s * (4327536027821671 - a₃ + B) / 2 ^ 64
  word : w = 18446744073709550324 - a₁ + A

/-- Subtracting a high product introduces less than one unit. -/
theorem chi_error {a b c : ℝ} (h : a - 1 < b ∧ b ≤ a) :
    |(c - b) - (c - a)| < 1 := by
  rw [abs_lt]
  constructor <;> linarith only [h.1,h.2]

/-- In a product by the rounded square, its own floor and the
perturbation of the square cost at most one unit each. -/
theorem square_product {r s q p z e : ℝ} (hr : r ^ 2 ≤ 1)
    (hs : r ^ 2 * 2 ^ 64 - 1 < s ∧ s ≤ r ^ 2 * 2 ^ 64)
    (hq : 0 ≤ q) (hq1 : q ≤ 2 ^ 64) (hqp : |q - p| < e)
    (hz : s * q / 2 ^ 64 - 1 < z ∧ z ≤ s * q / 2 ^ 64) :
    |z - r ^ 2 * p| < 2 + e ∧ z ≤ r ^ 2 * q := by
  have h₁ := mul_le_mul_of_nonneg_right hs.2 hq
  have h₂ := mul_le_mul_of_nonneg_right hs.1.le hq
  have hu : z ≤ r ^ 2 * q := by linarith only [hz.2,h₁]
  have hl : r ^ 2 * q - 2 < z := by linarith only [hz.1,hq1,h₂]
  have he : |r ^ 2 * q - r ^ 2 * p| < e := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hr) hqp
  refine ⟨?_, hu⟩
  exact (abs_sub_le z (r ^ 2 * q) (r ^ 2 * p)).trans_lt
    (add_lt_add (by rw [abs_lt]; constructor <;> linarith only [hl,hu]) he)

private theorem sum_error {x x' y y' a b : ℝ} (hx : |x - x'| < a) (hy : |y - y'| < b) :
    |(x + y) - (x' + y')| < a + b := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt (add_lt_add hx hy)

/-- The outermost sum adds the last coefficient error. -/
theorem Circuit.estimate {r w a₁ a₃ a₅ s B A : ℝ} (h : Circuit r w a₁ a₃ a₅ s B A) :
    |w / 2 ^ 64 - P r| < 8 / 2 ^ 64 ∧ w < 2 ^ 64 := by
  let x₀ : ℝ := 18446744073709550324 - r * 399572145162490215
  let x₁ : ℝ := 4327536027821671 - r * 31246030782652
  let x₂ : ℝ := 169195038448 - r * 725120990
  have hp : P r = (x₀ + r ^ 2 * (x₁ + r ^ 2 * x₂)) / 2 ^ 64 := by
    rw [polynomial]
    dsimp [x₀,x₁,x₂]
    ring
  have hr : r ^ 2 ≤ r := by nlinarith only [h.lo,h.hi]
  have hr1 := hr.trans h.hi.le
  have h₀ : |(18446744073709550324 - a₁) - x₀| < 1 := chi_error h.odd₁
  have h₁ : |(4327536027821671 - a₃) - x₁| < 1 := chi_error h.odd₃
  have h₂ : |(169195038448 - a₅) - x₂| < 1 := chi_error h.odd₅
  have hp₂ : 0 ≤ 169195038448 - a₅ := by linarith only [h.hi,h.odd₅.2]
  obtain ⟨eb,ub⟩ := square_product hr1 h.square hp₂ (by linarith only [h.pos₅]) h₂ h.inner
  have hb : B ≤ 169195038448 := by
    have := ub.trans (mul_le_of_le_one_left hp₂ hr1)
    linarith only [this,h.pos₅]
  have hp₁ : 0 ≤ 4327536027821671 - a₃ + B := by linarith only [h.hi,h.odd₃.2,h.posB]
  have hu : 4327536027821671 - a₃ + B ≤ 399572145162490215 := by
    linarith only [h.pos₃,hb]
  obtain ⟨ea,ua⟩ := square_product hr1 h.square hp₁ (by linarith only [hu])
    (sum_error h₁ eb) h.outer
  rw [hp, h.word]
  constructor
  · rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
    apply div_lt_div_of_pos_right _ (by positivity)
    exact (sum_error h₀ ea).trans (by norm_num)
  · have ha := ua.trans (mul_le_mul hr hu hp₁ h.lo)
    linarith only [ha,h.odd₁.1]

end FalconQ64.Math.FullWeight
