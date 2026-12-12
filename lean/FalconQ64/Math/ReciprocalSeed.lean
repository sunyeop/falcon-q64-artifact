/-
First approximation of the reciprocal.
Paper: `primitive.tex` §`app:expansion-division`: with `x = ⌊d/2^42⌋ / 2^21`,
`17·2960685 = 24·2^21 - 3` and `17·986895 = 8·2^21 - 1` give
`r/2^21 = 24/17 - (8/17) x + δ`, `|δ| < 2^-21`, `0 < r/2^21 < 1`; and
`1 - x(24/17 - (8/17)x) = (8/17)(x - 3/2)² - 1/17 ∈ [-1/17, 1/17]` on `[1,2]`.
Hence `|1 - v r / 2^21| < 1/17 + 3·2^-21 < 121/2048` for `v = d / 2^63`.

No enumeration of the 2^21 cells.
Rust: `preparation::arith::short_seed` (first line).
-/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Defs

namespace FalconQ64.Math

/-- The affine first approximation at scale `2^21`, from the top 22 bits of `d`. -/
def affineSeed (d : ℕ) : ℕ := 2960685 - d / 2 ^ 42 * 986895 / 2 ^ 21

/-- The seed is a positive value below `2^21`; in particular the subtraction
in `affineSeed` does not truncate. -/
theorem affineSeed_eq (d : ℕ) :
    affineSeed d = 2960685 - d / 4398046511104 * 986895 / 2097152 := rfl

theorem affineSeed_range (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    0 < affineSeed d ∧ affineSeed d < 2 ^ 21 := by
  rw [affineSeed_eq]
  have h1' : 9223372036854775808 ≤ d := h1
  have h2' : d < 18446744073709551616 := h2
  have h3 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  rw [h3]
  omega

/-- `|1 - v r / 2^21| ≤ 121/2048` with `v = d / 2^63`, cleared of denominators:
`|2^84 - d r| · 2048 ≤ 121 · 2^84`. This is the input contract of the Q35 series. -/
theorem affineSeed_error (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    |(2 : ℤ) ^ 84 - (d : ℤ) * (affineSeed d : ℤ)| * 2048 ≤ 121 * 2 ^ 84 := by
  rw [affineSeed_eq]
  have h1' : 9223372036854775808 ≤ d := h1
  have h2' : d < 18446744073709551616 := h2
  have hc1 : 4398046511104 * (d / 4398046511104) ≤ d := by omega
  have hc2 : d < 4398046511104 * (d / 4398046511104) + 4398046511104 := by omega
  have ht1 : 2097152 * (d / 4398046511104 * 986895 / 2097152)
      ≤ d / 4398046511104 * 986895 := by omega
  have ht2 : d / 4398046511104 * 986895
      < 2097152 * (d / 4398046511104 * 986895 / 2097152) + 2097152 := by omega
  have hT : d / 4398046511104 * 986895 / 2097152 ≤ 2960685 := by omega
  generalize d / 4398046511104 * 986895 / 2097152 = t at *
  generalize d / 4398046511104 = c at *
  push_cast [Nat.cast_sub hT]
  have D0 : (0 : ℤ) ≤ (d : ℤ) := by positivity
  have H1 : (9223372036854775808 : ℤ) ≤ d := by exact_mod_cast h1'
  have H2 : (d : ℤ) < 18446744073709551616 := by exact_mod_cast h2'
  have Hc1 : (4398046511104 : ℤ) * c ≤ d := by exact_mod_cast hc1
  have Hc2 : (d : ℤ) + 1 ≤ 4398046511104 * c + 4398046511104 := by exact_mod_cast hc2
  have Ht1 : (2097152 : ℤ) * t ≤ c * 986895 := by exact_mod_cast ht1
  have Ht2 : (c : ℤ) * 986895 + 1 ≤ 2097152 * t + 2097152 := by exact_mod_cast ht2
  have ha := mul_le_mul_of_nonneg_left Ht1 D0
  have hb := mul_le_mul_of_nonneg_left Hc1 D0
  have hc := mul_le_mul_of_nonneg_left Ht2 D0
  have hd := mul_le_mul_of_nonneg_left Hc2 D0
  have hq : (0 : ℤ) ≤ ((d : ℤ) - 9223372036854775808) * (18446744073709551616 - d) := by
    apply mul_nonneg <;> linarith
  have hs := sq_nonneg ((d : ℤ) - 13835058055282163712)
  rcases abs_cases ((19342813113834066795298816 : ℤ) - (d : ℤ) * (2960685 - (t : ℤ))) with
    ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [ha, hb, hc, hd, hq, hs]

end FalconQ64.Math
