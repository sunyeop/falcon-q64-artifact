/-
Appendix C.3. Propagation of the errors before the final floor.
The scale of the exact mass is kept until the last division, so the
same estimate covers the independent and shared grids.
-/
import FalconQ64.Cert.DirectWeight

set_option autoImplicit false

namespace FalconQ64.Math.FullWeight

/-- The two high products in the exponent each lose at most one Q52 unit.
The error in the square of the distance is bounded by factoring it. -/
theorem exponent_error (x X c y Z t : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 37 / 2) (hX : 0 ≤ X)
    (hd : |X - x| ≤ 1 / 2 ^ 58)
    (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hscale : y * (X + x) ≤ 37)
    (hc : |y - c| ≤ 3 / 2 ^ 64)
    (hZ : |Z - X ^ 2| ≤ 1 / 2 ^ 52) (ht : |t - Z * y| ≤ 1 / 2 ^ 52) :
    |t - c * x ^ 2| ≤ 37 / 2 ^ 58 + 3 * (37 / 2) ^ 2 / 2 ^ 64 + 2 / 2 ^ 52 := by
  have h1 : |y * (X + x) * (X - x)| ≤ 37 / 2 ^ 58 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hy (add_nonneg hX hx))]
    simpa [div_eq_mul_inv] using mul_le_mul hscale hd (abs_nonneg _) (by norm_num)
  have h2 : |(y - c) * x ^ 2| ≤ (3 / 2 ^ 64) * (37 / 2) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul hc (pow_le_pow_left₀ hx hx' 2) (sq_nonneg _) (by positivity)
  have h3 : |y * (Z - X ^ 2)| ≤ 1 / 2 ^ 52 := by
    rw [abs_mul, abs_of_nonneg hy]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy').trans hZ
  calc
    _ = |(t - Z * y) + y * (Z - X ^ 2) +
          (y * (X + x) * (X - x) + (y - c) * x ^ 2)| := by congr 1; ring
    _ ≤ (|(t - Z * y) + y * (Z - X ^ 2)| +
          |y * (X + x) * (X - x) + (y - c) * x ^ 2|) := abs_add_le _ _
    _ ≤ _ := by
      linarith only [ht,h1,h2,h3, abs_add_le (t - Z * y) (y * (Z - X ^ 2)),
        abs_add_le (y * (X + x) * (X - x)) ((y - c) * x ^ 2)]

/-- A square doubles the absolute error at most. A fixed-point
multiplication contributes one further unit of rounding. -/
theorem square_step (a b w u e : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (he : |a - b| ≤ e) (hu : |w - a * a| ≤ u) :
    |w - b ^ 2| ≤ 2 * e + u := by
  have h : |(a + b) * (a - b)| ≤ 2 * e := by
    rw [abs_mul, abs_of_nonneg (add_nonneg ha hb)]
    exact mul_le_mul (by linarith) he (abs_nonneg _) (by norm_num)
  calc
    _ = |(a + b) * (a - b) + (w - a * a)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h hu)

/-- Raise a relative error bound to a natural power. The same bound
handles the two signs of the error. -/
theorem power_error (P E e : ℝ) (n : ℕ) (hp : 0 ≤ P) (hE : 0 ≤ E)
    (he : 0 ≤ e) (h : |P - E| ≤ e * E) :
    |P ^ n - E ^ n| ≤ ((1 + e) ^ n - 1) * E ^ n := by
  have hub : P ≤ (1 + e) * E := by linarith [(abs_le.mp h).2]
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = |(P - E) * P ^ n + E * (P ^ n - E ^ n)| := by
        rw [pow_succ, pow_succ]; congr 1; ring
      _ ≤ |(P - E) * P ^ n| + |E * (P ^ n - E ^ n)| := abs_add_le _ _
      _ ≤ e * E * ((1 + e) * E) ^ n + E * (((1 + e) ^ n - 1) * E ^ n) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp n), abs_of_nonneg hE]
        exact add_le_add (mul_le_mul h (pow_le_pow_left₀ hp hub n)
          (pow_nonneg hp n) (mul_nonneg he hE)) (mul_le_mul_of_nonneg_left ih hE)
      _ = _ := by rw [mul_pow, pow_succ, pow_succ]; ring

/-- After the five squarings the error is at most 287 units. The
multiplier and the high product cost another 3/2 and 1 unit. -/
theorem final_product (M w s q p : ℝ)
    (hw : 0 ≤ w) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hm : |M - s * q| ≤ 1 / 2 ^ 64)
    (hs : |s - w| ≤ (3 / 2) / 2 ^ 64)
    (hp : |q - p| ≤ 287 / 2 ^ 64) :
    |M - w * p| ≤ (287 * w + 5 / 2) / 2 ^ 64 := by
  calc
    _ = |(M - s * q) + ((s - w) * q + w * (q - p))| := by congr 1; ring
    _ ≤ |M - s * q| + |(s - w) * q + w * (q - p)| := abs_add_le _ _
    _ ≤ 1 / 2 ^ 64 + (|(s - w) * q| + |w * (q - p)|) :=
      add_le_add hm (abs_add_le _ _)
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hw]
      linarith only [mul_le_of_le_one_right (abs_nonneg (s - w)) hq', hs,
        mul_le_mul_of_nonneg_left hp hw]

/-- Normalizing the last product by w times the exact exponential
costs at most 600 units, since w > 0.22 and E^32 ≥ 1/2. -/
theorem mass_error (M w p E e : ℝ)
    (hw : 22 / 100 < w) (hp : 0 ≤ p) (hE : 0 ≤ E) (he : 0 ≤ e)
    (hhalf : 1 / 2 ≤ E ^ 32)
    (hrel : |p - E| ≤ e * E)
    (hm : |M - w * p ^ 32| ≤ (287 * w + 5 / 2) / 2 ^ 64) :
    |M - w * E ^ 32| ≤ ((1 + e) ^ 32 - 1 + 600 * (1 / 2 ^ 64)) * (w * E ^ 32) := by
  have hw0 : 0 ≤ w := by linarith
  have hn : (287 * w + 5 / 2) / 2 ^ 64 ≤ 600 * (1 / 2 ^ 64) * (w * E ^ 32) := by
    linarith only [hw, mul_le_mul_of_nonneg_left hhalf hw0]
  calc
    _ = |(M - w * p ^ 32) + w * (p ^ 32 - E ^ 32)| := by congr 1; ring
    _ ≤ |M - w * p ^ 32| + |w * (p ^ 32 - E ^ 32)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hw0]
      linarith only [hn,hm,mul_le_mul_of_nonneg_left (power_error p E e 32 hp hE he hrel) hw0]

/-- Assemble the relative polynomial and exponent errors. -/
theorem assemble (M G S T Δ e b : ℝ) (hS : 0 ≤ S) (hT : 0 ≤ T) (hb : 0 ≤ b)
    (herr : |M - G| ≤ b * G) (hid : G * S = T * Real.exp Δ)
    (hd : |Δ| ≤ Real.log 2 * e) :
    |M * S - T| ≤ ((1 + b) * (2 : ℝ) ^ e - 1) * T := by
  have hpow : (2 : ℝ) ^ e = Real.exp (Real.log 2 * e) :=
    Real.rpow_def_of_pos (by norm_num) e
  have hupper := Real.exp_le_exp.mpr (le_trans (le_abs_self Δ) hd)
  have hneg := Real.exp_le_exp.mpr (le_trans (neg_le_abs Δ) hd)
  have he : |Real.exp Δ - 1| ≤ Real.exp (Real.log 2 * e) - 1 := by
    rw [abs_le]
    constructor
    · linarith only [Real.add_one_le_exp Δ, Real.add_one_le_exp (-Δ), hneg]
    · linarith only [hupper]
  have hT1 : G * S ≤ T * (2 : ℝ) ^ e := by
    rw [hid, hpow]
    exact mul_le_mul_of_nonneg_left hupper hT
  calc
    _ = |(M - G) * S + T * (Real.exp Δ - 1)| := by
      congr 1; linarith only [hid]
    _ ≤ |(M - G) * S| + |T * (Real.exp Δ - 1)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hS, abs_of_nonneg hT]
      rw [← hpow] at he
      linarith only [mul_le_mul_of_nonneg_right herr hS, mul_le_mul_of_nonneg_left hT1 hb,
        mul_le_mul_of_nonneg_left he hT]

end FalconQ64.Math.FullWeight
