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

/-- The line used at both the root and internal nodes in Appendix B.1. -/
def reciprocalLine (x : ℚ) : ℚ := (24 - 8 * x) / 17

theorem reciprocalLine_error (x : ℚ) (hx : 1 ≤ x) (hx' : x ≤ 2) :
    1 - x * reciprocalLine x = 8 / 17 * (x - 3 / 2) ^ 2 - 1 / 17 ∧
    |1 - x * reciprocalLine x| ≤ 1 / 17 := by
  have eq : 1 - x * reciprocalLine x = 8 / 17 * (x - 3 / 2) ^ 2 - 1 / 17 := by
    unfold reciprocalLine
    ring
  refine ⟨eq, ?_⟩
  rw [eq, abs_le]
  have hp := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')
  constructor <;> linarith only [sq_nonneg (x - 3 / 2), hp]

/-- The two high-word truncations in the affine seed. The last identity
in the proof uses `17 · 2960685 = 24 · 2^21 - 3` and
`17 · 986895 = 8 · 2^21 - 1` to isolate the fractional part of `986895 x`. -/
theorem affineSeed_bounds (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    let v := (d : ℚ) / 2 ^ 63
    let x := ((d / 2 ^ 42 : ℕ) : ℚ) / 2 ^ 21
    let h := (affineSeed d : ℚ) / 2 ^ 21
    1 ≤ x ∧ x ≤ 2 ∧ 0 ≤ v - x ∧ v - x < 1 / 2 ^ 21 ∧
    0 < h ∧ h < 1 ∧ |h - reciprocalLine x| < 1 / 2 ^ 21 := by
  intro v x h
  let n := d / 2 ^ 42
  let t := n * 986895 / 2 ^ 21
  have hd1 : 9223372036854775808 ≤ d := h1
  have hd2 : d < 18446744073709551616 := h2
  have hn1 : 2 ^ 21 ≤ n := by dsimp [n]; omega
  have hn2 : n < 2 ^ 22 := by dsimp [n]; omega
  have ht : t ≤ 2960685 := by dsimp [t]; norm_num at hn2 ⊢; omega
  have xn : x = (n : ℚ) / 2 ^ 21 := rfl
  have hx1 : 1 ≤ x := by
    rw [xn, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hn1
  have hx2 : x ≤ 2 := by
    have hn : (n : ℚ) < 2 ^ 22 := by exact_mod_cast hn2
    rw [xn]
    linarith only [hn]
  have hgap : 0 ≤ v - x ∧ v - x < 1 / 2 ^ 21 := by
    have hm : d < 2 ^ 42 * n + 2 ^ 42 := by dsimp [n]; omega
    have hl : (2 : ℚ) ^ 42 * n ≤ d := by exact_mod_cast Nat.mul_div_le d (2 ^ 42)
    have hu : (d : ℚ) < 2 ^ 42 * n + 2 ^ 42 := by exact_mod_cast hm
    rw [xn]
    dsimp only [v]
    constructor <;> linarith only [hl, hu]
  have hfrac : 0 ≤ 986895 * x - t ∧ 986895 * x - t < 1 := by
    have hm : n * 986895 < 2 ^ 21 * t + 2 ^ 21 := by dsimp [t]; omega
    have hl : (2 : ℚ) ^ 21 * t ≤ n * 986895 := by
      exact_mod_cast Nat.mul_div_le (n * 986895) (2 ^ 21)
    have hu : (n : ℚ) * 986895 < 2 ^ 21 * t + 2 ^ 21 := by exact_mod_cast hm
    rw [xn]
    constructor <;> linarith only [hl, hu]
  obtain ⟨hr0, hr1⟩ := affineSeed_range d h1 h2
  have hh : 0 < h := by dsimp only [h]; positivity
  have hh' : h < 1 := by
    rw [show h = (affineSeed d : ℚ) / 2 ^ 21 from rfl, div_lt_one (by positivity)]
    exact_mod_cast hr1
  have hline : 2 ^ 21 * (h - reciprocalLine x) =
      (986895 * x - t) - (3 - x) / 17 := by
    have hr : (affineSeed d : ℚ) = 2960685 - (t : ℚ) := by
      change ((2960685 - t : ℕ) : ℚ) = _
      rw [Nat.cast_sub ht]
      norm_num
    dsimp only [h, reciprocalLine]
    rw [hr]
    ring
  refine ⟨hx1, hx2, hgap.1, hgap.2, hh, hh', ?_⟩
  rw [abs_lt]
  constructor <;> linarith only [hx1, hx2, hline, hfrac.1, hfrac.2]

/-- The ideal error before truncation on the Q35 grid. -/
theorem affineSeed_ideal (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    |1 - (d : ℚ) / 2 ^ 63 * ((affineSeed d : ℚ) / 2 ^ 21)| <
      1 / 17 + 3 / 2 ^ 21 := by
  let v := (d : ℚ) / 2 ^ 63
  let x := ((d / 2 ^ 42 : ℕ) : ℚ) / 2 ^ 21
  let h := (affineSeed d : ℚ) / 2 ^ 21
  obtain ⟨hx1, hx2, hv0, hv1, hh0, hh1, hl⟩ := affineSeed_bounds d h1 h2
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx1
  have ex : x * |h - reciprocalLine x| < 2 * (1 / 2 ^ 21) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hl hx0)
      (mul_le_mul_of_nonneg_right hx2 (by positivity))
  have ev : (v - x) * h < 1 / 2 ^ 21 := by
    exact lt_of_le_of_lt (mul_le_of_le_one_right hv0 hh1.le) hv1
  calc
    |1 - v * h| = |1 - x * reciprocalLine x - x * (h - reciprocalLine x) -
        (v - x) * h| := by congr 1; ring
    _ ≤ |1 - x * reciprocalLine x| + |x * (h - reciprocalLine x)| + |(v - x) * h| :=
      (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ 1 / 17 + x * |h - reciprocalLine x| + (v - x) * h := by
      rw [abs_mul x, abs_of_pos hx0, abs_of_nonneg (mul_nonneg hv0 hh0.le)]
      exact add_le_add_left (add_le_add_left (reciprocalLine_error x hx1 hx2).2 _) _
    _ < _ := by linarith only [ex, ev]

/-- Integer form of the seed bound, retained for the original interface. -/
theorem affineSeed_error (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    |(2 : ℤ) ^ 84 - (d : ℤ) * (affineSeed d : ℤ)| * 2048 ≤ 121 * 2 ^ 84 := by
  have h := affineSeed_ideal d h1 h2
  apply (Int.cast_le (R := ℚ)).mp
  simp only [Int.cast_mul, Int.cast_abs, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
  rw [show (2 : ℚ) ^ 84 - (d : ℚ) * affineSeed d =
    2 ^ 84 * (1 - (d : ℚ) / 2 ^ 63 * ((affineSeed d : ℚ) / 2 ^ 21)) by ring,
    abs_mul, abs_of_pos (show (0 : ℚ) < 2 ^ 84 by positivity)]
  linarith only [h]

end FalconQ64.Math
