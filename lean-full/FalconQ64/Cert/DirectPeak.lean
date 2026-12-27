/-
Section 3.2. The peak of each interval's Gaussian envelope, with
directed dyadic arithmetic for the value at the peak. This module
supplies the same real functions and boxes to the partition and
capacity proofs.
-/
import FalconQ64.Cert.DecoderLayout
import FalconQ64.Cert.Budget

set_option autoImplicit false

namespace FalconQ64.Cert.DirectDecoder

open FalconQ64.Spec FalconQ64.Spec.DirectGroup
open FalconQ64.Cert.Online (Box boxScale)
open FalconQ64.Cert.Budget.BoxX (expNeg piBox)

/-! ## Cell capacities -/

/-- Distance of the noncentral integer of interval `i` in quarters: `4k` on the far side (`i`
even), `4k - 2` on the near side (`i` odd), `k = 18 - i/2`. -/
def distQ (i : ℕ) : ℕ := if i % 2 = 0 then 4 * (18 - i / 2) else 4 * (18 - i / 2) - 2

theorem distQ_pos (i : ℕ) (hi : i < 36) : 0 < distQ i := by
  unfold distQ; split_ifs <;> omega

/-- The Gaussian bound of `certify_slots` for one interval at reciprocal standard deviation `v` and distance `t`
(weight error `2^-48.01`). -/
noncomputable def cellMass (v t : ℝ) : ℝ :=
  v / Real.sqrt (2 * Real.pi) * Real.exp (-((v * t) ^ 2) / 2) * (1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100))

/-- Decreasing side: `1 ≤ u d`, `u ≤ v` ⇒ `v e^{-(vd)²/2} ≤ u e^{-(ud)²/2}`. -/
theorem peak_dec {u v d : ℝ} (hu : 0 < u) (huv : u ≤ v) (_hd : 0 ≤ d) (h1 : 1 ≤ u * d) :
    v * Real.exp (-((v * d) ^ 2) / 2) ≤ u * Real.exp (-((u * d) ^ 2) / 2) := by
  set y := ((v * d) ^ 2 - (u * d) ^ 2) / 2 with hy
  have e : Real.exp (-((v * d) ^ 2) / 2) = Real.exp (-((u * d) ^ 2) / 2) * Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; rw [hy]; ring
  have hud : 1 ≤ (u * d) ^ 2 := by nlinarith
  have h2 : v ≤ u * (1 + y) := by
    rw [hy]
    have : 0 ≤ v - u := by linarith
    nlinarith [mul_nonneg this (sub_nonneg.2 hud), mul_nonneg (mul_nonneg this hu.le) (sq_nonneg d)]
  have h3 : u * (1 + y) ≤ u * Real.exp y := by
    apply mul_le_mul_of_nonneg_left _ hu.le; linarith [Real.add_one_le_exp y]
  have h4 : v * Real.exp (-y) ≤ u := by
    have := mul_le_mul_of_nonneg_right (h2.trans h3) (Real.exp_pos (-y)).le
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
  rw [e]
  have hE := (Real.exp_pos (-((u * d) ^ 2) / 2)).le
  nlinarith [mul_le_mul_of_nonneg_left h4 hE]

/-- Increasing side: `u d ≤ 1`, `v ≤ u` ⇒ `v e^{-(vd)²/2} ≤ u e^{-(ud)²/2}`. -/
theorem peak_inc {u v d : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hd : 0 ≤ d) (h1 : u * d ≤ 1) :
    v * Real.exp (-((v * d) ^ 2) / 2) ≤ u * Real.exp (-((u * d) ^ 2) / 2) := by
  set y := ((u * d) ^ 2 - (v * d) ^ 2) / 2 with hy
  have e : Real.exp (-((u * d) ^ 2) / 2) = Real.exp (-((v * d) ^ 2) / 2) * Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; rw [hy]; ring
  have hu0 : 0 ≤ u := le_trans hv hvu
  have hud : (u * d) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hu0 hd]
  have h2 : v ≤ u * (1 - y) := by
    rw [hy]
    have : 0 ≤ u - v := by linarith
    nlinarith [mul_nonneg this (sub_nonneg.2 hud), mul_nonneg (mul_nonneg this hu0) (sq_nonneg d),
      mul_nonneg (mul_nonneg this hv) (sq_nonneg d)]
  have h3 : u * (1 - y) ≤ u * Real.exp (-y) := by
    apply mul_le_mul_of_nonneg_left _ hu0; linarith [Real.add_one_le_exp (-y)]
  rw [e]
  have hE := (Real.exp_pos (-((v * d) ^ 2) / 2)).le
  nlinarith [mul_le_mul_of_nonneg_right (h2.trans h3) hE]

/-- Interior maximum: `v e^{-(vd)²/2} ≤ e^{-1/2}/d`. -/
theorem peak_mid {v d : ℝ} (hv : 0 ≤ v) (hd : 0 < d) :
    v * Real.exp (-((v * d) ^ 2) / 2) ≤ Real.exp (-1 / 2) / d := by
  set x := v * d with hx
  have hx0 : 0 ≤ x := by positivity
  have e : Real.exp (-1 / 2) = Real.exp (-(x ^ 2) / 2) * Real.exp ((x ^ 2 - 1) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : x ≤ 1 + (x ^ 2 - 1) / 2 := by nlinarith [sq_nonneg (x - 1)]
  have h3 : x ≤ Real.exp ((x ^ 2 - 1) / 2) :=
    h1.trans (by linarith [Real.add_one_le_exp ((x ^ 2 - 1) / 2)])
  have h2 : x * Real.exp (-(x ^ 2) / 2) ≤ Real.exp (-1 / 2) := by
    rw [e]
    have hE := (Real.exp_pos (-(x ^ 2) / 2)).le
    calc x * Real.exp (-(x ^ 2) / 2) ≤ Real.exp ((x ^ 2 - 1) / 2) * Real.exp (-(x ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right h3 hE
      _ = _ := by ring
  rw [le_div_iff₀ hd]
  calc v * Real.exp (-(x ^ 2) / 2) * d = x * Real.exp (-(x ^ 2) / 2) := by rw [hx]; ring
    _ ≤ _ := h2

/-- Distance monotonicity: `t ≥ d ≥ 0` ⇒ `e^{-(vt)²/2} ≤ e^{-(vd)²/2}`. -/
theorem exp_dist_anti {v t d : ℝ} (hd : 0 ≤ d) (ht : d ≤ t) :
    Real.exp (-((v * t) ^ 2) / 2) ≤ Real.exp (-((v * d) ^ 2) / 2) := by
  apply Real.exp_le_exp.2
  have : (v * d) ^ 2 ≤ (v * t) ^ 2 := by
    rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd ht 2) (sq_nonneg v)
  linarith

/-- `2^-48.01 ≤ epsNum / 2^100` (`gen_moment.py::eps_num`). -/
def epsNum : ℕ := 4472490992394671

theorem eps_le : (2 : ℝ) ^ (-(4801 : ℝ) / 100) ≤ (epsNum : ℝ) / 2 ^ 100 := by
  have h := Budget.two_rpow_le_of_nat epsNum (2 ^ 100) 4801 (by decide) (by positivity)
    (by decide +kernel)
  rwa [show ((2 ^ 100 : ℕ) : ℝ) = (2 : ℝ) ^ 100 by norm_num] at h

/-- `1 / √(2π)`. -/
noncomputable def invNormBox : Box := Box.inv (Box.sqrt (Box.mul (Box.frac 2 1) piBox))

/-- `1 + 2^-48.01` from above. -/
noncomputable def epsBox : Box := Box.add (Box.frac 1 1) (Box.frac epsNum (2 ^ 100))

/-- `v/√(2π) · exp(-(v d)²/2) · (1 + ε)` at `v = a/b`, `d = D/4`. -/
noncomputable def massBox (a b D : ℕ) : Box :=
  Box.mul (Box.mul (Box.mul (Box.frac a b) invNormBox)
    (expNeg (Box.mul (Box.frac 1 2) (Box.mul (Box.mul (Box.frac a b) (Box.frac D 4))
      (Box.mul (Box.frac a b) (Box.frac D 4)))))) epsBox

/-- The interior maximum `1/√(2π) · e^{-1/2} / (D/4) · (1 + ε)`. -/
noncomputable def midBox (D : ℕ) : Box :=
  Box.mul (Box.mul (Box.mul invNormBox (expNeg (Box.frac 1 2))) (Box.frac 4 D)) epsBox

theorem massBox_val (a b D : ℕ) (hb : 0 < b) :
    (massBox a b D).val = 1 / Real.sqrt (2 * Real.pi) *
      ((a : ℝ) / b * Real.exp (-((((a : ℝ) / b) * ((D : ℝ) / 4)) ^ 2) / 2)) *
        (1 + (epsNum : ℝ) / 2 ^ 100) := by
  have hb' : ((b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [massBox, invNormBox, epsBox, Budget.BoxL.mul_val, Budget.BoxL.inv_val, Budget.BoxL.sqrt_val,
    Budget.BoxL.frac_val, Budget.BoxL.pi_val, Budget.BoxL.add_val, Budget.BoxL.expNeg_val]
  push_cast
  have e : -(1 / 2 * ((a : ℝ) / b * (D / 4) * ((a : ℝ) / b * (D / 4)))) =
      -(((a : ℝ) / b * ((D : ℝ) / 4)) ^ 2) / 2 := by ring
  rw [e]
  field_simp
  norm_num

theorem midBox_val (D : ℕ) :
    (midBox D).val = 1 / Real.sqrt (2 * Real.pi) * (Real.exp (-1 / 2) / ((D : ℝ) / 4)) *
      (1 + (epsNum : ℝ) / 2 ^ 100) := by
  simp only [midBox, invNormBox, epsBox, Budget.BoxL.mul_val, Budget.BoxL.inv_val, Budget.BoxL.sqrt_val,
    Budget.BoxL.frac_val, Budget.BoxL.pi_val, Budget.BoxL.add_val, Budget.BoxL.expNeg_val]
  push_cast
  rw [show -((1 : ℝ) / 2) = -1 / 2 by ring]
  field_simp
  norm_num

/-- A box whose upper bound is below `c / 2^14`. -/
def boxBelow (B : Box) (c : ℕ) : Bool := B.valid && decide (B.high * 16384 < c * boxScale)

theorem boxBelow_sound (B : Box) (c : ℕ) (h : boxBelow B c = true) : B.val < (c : ℝ) / 16384 := by
  simp only [boxBelow, Bool.and_eq_true, decide_eq_true_eq] at h
  have hv := (B.encloses h.1).2
  have hS : (0 : ℝ) < boxScale := Budget.BoxX.boxScale_posR
  have h2 : (B.high : ℝ) * 16384 < c * boxScale := by exact_mod_cast h.2
  refine lt_of_le_of_lt hv ?_
  rw [div_lt_div_iff₀ hS (by norm_num)]
  linarith

/-- The capacity check of interval `i`: the value at the admitted point closest to `1/dist`. -/
noncomputable def capCheck (deg : Degree) (i : ℕ) : Bool :=
  let D := distQ i
  let lo := (isigmaBounds deg).1
  let hi := (isigmaBounds deg).2
  if 4 * 2 ^ 64 ≤ lo * D then boxBelow (massBox lo (2 ^ 64) D) (cellCount deg i)
  else if hi * D ≤ 4 * 2 ^ 64 then boxBelow (massBox hi (2 ^ 64) D) (cellCount deg i)
  else decide (0 < D) && boxBelow (midBox D) (cellCount deg i)

end FalconQ64.Cert.DirectDecoder
