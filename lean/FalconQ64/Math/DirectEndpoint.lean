/-
The integer endpoint `W = 2^64 hi + lo` of `direct_group.rs::endpoint` (spec
`Spec.DirectGroup.endpoint`) approximates `2^84` times the normalised continuous Gaussian density at
the noncentral interval.
Target statement: `Math.DirectLeafMoment.CellApprox`.
Python: `checks/kernels/samplerzac.py::certify_weight` with `WEIGHT_EXPONENT_HUNDREDTHS = 4801`
(`1 ± 2^-48.01`); its `POLYNOMIAL_ULPS = 8` for the polynomial circuit is replaced here by the derived
3 ulps.
Certificates: `Cert/DirectWeight.lean`.

Main results.
* `W_eq`, `endpointWord_eq`: the masks and wrapping shifts of `endpoint` implement
  `W = 2^64 hi + lo = ⌊M 2^20 / 2^power⌋` (`M = mass < 2^64`); `arg_split`: the argument split
  `y 2^12 = 2^64 power + fraction` is exact.
* `poly_bounds`: the polynomial circuit (`q0, q2, q4, square, weight`) costs at most 3 ulps and
  `weight < 2^64`; `sqIter_rel`: the five squarings, each a floor costing at most 3 ulps relative to a
  value above `0.49`; `scale_bounds`: `scale < 2^63`; `exponent_close`:
  `|y/2^52 - v²x²/(2 ln 2)| ≤ 2^-50`.
* `endpoint_core`: for every admitted isigma word, every distance word `D` within `2^-58` of a real
  distance `x ∈ [0, 18.5]`: `(1-ε₀) T - 1 < W ≤ (1+ε₀) T`, `T = 2^84 v/√(2π) e^{-v²x²/2}`,
  `ε₀ = 2894·10^-18 ≤ 2^-48.01` (`eps_le_weightEps`): `ε₀` bounds the exact unrounded products
  `1 - LO (1 - εΔ)` and `HI (1 + εΔ) - 1` of the per-step constants.
* `wz_cellApprox`: the field `approx` of `Cert.DirectMoment.CellMasses deg (w, C) (Wz w C)` for
  `Math.DirectCellMass.Wz`; `endpointFits_of_admitted`: `Math.DirectCellMass.EndpointFits deg w C`
  (with `Cert.DirectDecoder.capacity`).
-/
import FalconQ64.Cert.DirectWeight
import FalconQ64.Math.DiscreteGaussian
import FalconQ64.Spec.Degree
import FalconQ64.Math.DirectCellMass
import FalconQ64.Cert.DirectMoment

set_option autoImplicit false

namespace FalconQ64.Math.DirectEndpoint

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Cert.DirectWeight

/-! ### Integer structure of `endpoint` -/

/-- `weight` of `endpoint` before the squarings (`q0 + square (q2 + square q4)`) for the fraction
word `f`. -/
def polyWord (f : ℕ) : ℕ :=
  (18446744073709550324 - highProduct f 399572145162490215) +
    highProduct (highProduct f f)
      ((4327536027821671 - highProduct f 31246030782652) +
        highProduct (highProduct f f) (169195038448 - highProduct f 725120990))

/-- `fraction = y << 12` (wrapping). -/
def fractionOf (y : ℕ) : ℕ := y * 2 ^ 12 % 2 ^ 64

/-- `mass` of `endpoint` as a function of `y` and `scale`. -/
def massOf (y scale : ℕ) : ℕ := highProduct scale (squareFive (polyWord (fractionOf y)))

theorem endpoint_eq (distance scaledSquare scale : ℕ) :
    endpoint distance scaledSquare scale =
      (let y := highProduct (highProduct distance distance) scaledSquare
       let power := y / 2 ^ 52
       let mass := massOf y scale
       (if power < 20 then mass / 2 ^ (power + 44) else 0,
        if power < 20 then mass * 2 ^ (20 - power) % 2 ^ 64
        else if power < 84 then mass / 2 ^ (power - 20) % 2 ^ 64 else 0)) := rfl

/-- **The masks and wrapping shifts are a floor**: `2^64 hi + lo = ⌊M 2^20 / 2^power⌋` for `M < 2^64`. -/
theorem W_eq (M p : ℕ) (hM : M < 2 ^ 64) :
    2 ^ 64 * (if p < 20 then M / 2 ^ (p + 44) else 0) +
      (if p < 20 then M * 2 ^ (20 - p) % 2 ^ 64
        else if p < 84 then M / 2 ^ (p - 20) % 2 ^ 64 else 0) = M * 2 ^ 20 / 2 ^ p := by
  by_cases h20 : p < 20
  · rw [if_pos h20, if_pos h20]
    have e1 : M * 2 ^ 20 / 2 ^ p = M * 2 ^ (20 - p) := by
      rw [show (2 : ℕ) ^ 20 = 2 ^ (20 - p) * 2 ^ p by rw [← pow_add]; congr 1; omega, ← mul_assoc,
        Nat.mul_div_cancel _ (by positivity)]
    have e2 : M * 2 ^ (20 - p) / 2 ^ 64 = M / 2 ^ (p + 44) := by
      rw [show (2 : ℕ) ^ 64 = 2 ^ (p + 44) * 2 ^ (20 - p) by rw [← pow_add]; congr 1; omega,
        Nat.mul_div_mul_right _ _ (by positivity)]
    rw [e1, ← e2, Nat.div_add_mod]
  · rw [if_neg h20, if_neg h20, mul_zero, zero_add]
    have e1 : M * 2 ^ 20 / 2 ^ p = M / 2 ^ (p - 20) := by
      rw [show (2 : ℕ) ^ p = 2 ^ (p - 20) * 2 ^ 20 by rw [← pow_add]; congr 1; omega,
        Nat.mul_div_mul_right _ _ (by positivity)]
    rw [e1]
    by_cases h84 : p < 84
    · rw [if_pos h84]
      apply Nat.mod_eq_of_lt
      calc M / 2 ^ (p - 20) ≤ M := Nat.div_le_self _ _
        _ < 2 ^ 64 := hM
    · rw [if_neg h84]
      symm
      apply Nat.div_eq_of_lt
      calc M < 2 ^ 64 := hM
        _ ≤ 2 ^ (p - 20) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `W` of a distance word: `2^64 hi + lo` of `endpoint`. -/
def endpointWord (distance scaledSquare scale : ℕ) : ℕ :=
  2 ^ 64 * (endpoint distance scaledSquare scale).1 + (endpoint distance scaledSquare scale).2

/-- Exact argument split: `y 2^12 = 2^64 power + fraction`, `fraction < 2^64`. -/
theorem arg_split (y : ℕ) :
    y * 2 ^ 12 = 2 ^ 64 * (y / 2 ^ 52) + fractionOf y ∧ fractionOf y < 2 ^ 64 := by
  unfold fractionOf
  norm_num
  omega

/-! ### `high_product` in `ℝ` -/

theorem hp_cast (a b : ℕ) :
    ((a : ℝ) * b) = 2 ^ 64 * (highProduct a b : ℝ) + ((a * b % 2 ^ 64 : ℕ) : ℝ) := by
  have h := Nat.div_add_mod (a * b) (2 ^ 64)
  rw [highProduct]; exact_mod_cast h.symm

theorem hp_le (a b : ℕ) : (highProduct a b : ℝ) ≤ (a : ℝ) * b / 2 ^ 64 := by
  have hc := hp_cast a b
  have hm : (0 : ℝ) ≤ ((a * b % 2 ^ 64 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ (by positivity)]; linarith

theorem hp_gt (a b : ℕ) : (a : ℝ) * b / 2 ^ 64 - 1 < highProduct a b := by
  have hc := hp_cast a b
  have hm : ((a * b % 2 ^ 64 : ℕ) : ℝ) < 2 ^ 64 := by
    exact_mod_cast Nat.mod_lt _ (by positivity)
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; linarith

/-- Normalised form: `hp(a,b)/2^64 ∈ ((a/2^64)(b/2^64) - 2^-64, (a/2^64)(b/2^64)]`. -/
theorem hp_unit (a b : ℕ) :
    (a : ℝ) / 2 ^ 64 * ((b : ℝ) / 2 ^ 64) - 1 / 2 ^ 64 < (highProduct a b : ℝ) / 2 ^ 64 ∧
      (highProduct a b : ℝ) / 2 ^ 64 ≤ (a : ℝ) / 2 ^ 64 * ((b : ℝ) / 2 ^ 64) := by
  have h1 := hp_le a b
  have h2 := hp_gt a b
  have e : (a : ℝ) / 2 ^ 64 * ((b : ℝ) / 2 ^ 64) = (a : ℝ) * b / 2 ^ 64 / 2 ^ 64 := by ring
  rw [e]
  constructor
  · rw [← sub_div]; exact div_lt_div_of_pos_right h2 (by positivity)
  · exact div_le_div_of_nonneg_right h1 (by positivity)

theorem hp_lt (a b : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : highProduct a b < 2 ^ 64 := by
  unfold highProduct
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb

theorem hp_le_right (a b : ℕ) (ha : a < 2 ^ 64) : highProduct a b ≤ b := by
  unfold highProduct
  apply Nat.div_le_of_le_mul
  exact Nat.mul_le_mul_right _ ha.le

/-! ### Relative-error bookkeeping -/

theorem rel_mul {x y X Y a b A B : ℝ} (hx : a * X ≤ x ∧ x ≤ b * X) (hy : A * Y ≤ y ∧ y ≤ B * Y)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    a * A * (X * Y) ≤ x * y ∧ x * y ≤ b * B * (X * Y) := by
  have hx0 : 0 ≤ x := le_trans (mul_nonneg ha hX) hx.1
  have hy0 : 0 ≤ y := le_trans (mul_nonneg hA hY) hy.1
  constructor
  · calc a * A * (X * Y) = (a * X) * (A * Y) := by ring
      _ ≤ x * y := mul_le_mul hx.1 hy.1 (mul_nonneg hA hY) hx0
  · calc x * y ≤ (b * X) * (B * Y) := mul_le_mul hx.2 hy.2 hy0 (le_trans hx0 hx.2)
      _ = b * B * (X * Y) := by ring

/-- A floor of a quantity `z ≥ m > 0` loses at most the relative amount `k/2^64` if `k m ≥ 1`. -/
theorem floor_rel {q z X a b m k : ℝ} (hz : a * X ≤ z ∧ z ≤ b * X) (hq1 : z - 1 / 2 ^ 64 < q)
    (hq2 : q ≤ z) (hm : m ≤ z) (hk : 1 ≤ k * m) (hk0 : 0 ≤ k) (hk1 : k ≤ 2 ^ 64) (hX : 0 ≤ X)
    (ha : 0 ≤ a) : a * (1 - k / 2 ^ 64) * X ≤ q ∧ q ≤ b * X := by
  refine ⟨?_, hq2.trans hz.2⟩
  have hk2 : 0 ≤ 1 - k / 2 ^ 64 := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hk1
  have h1 : z * (1 - k / 2 ^ 64) ≤ q := by
    have : k * m ≤ k * z := mul_le_mul_of_nonneg_left hm hk0
    have : z * (1 - k / 2 ^ 64) = z - k * z / 2 ^ 64 := by ring
    rw [this]
    have : 1 / 2 ^ 64 ≤ k * z / (2 : ℝ) ^ 64 := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    linarith
  calc a * (1 - k / 2 ^ 64) * X = (a * X) * (1 - k / 2 ^ 64) := by ring
    _ ≤ z * (1 - k / 2 ^ 64) := mul_le_mul_of_nonneg_right hz.1 hk2
    _ ≤ q := h1

/-! ### Isigma words, scale and constants -/

/-- Admitted isigma words of either degree (`Spec.isigmaBounds`). -/
def IsigmaOK (w : ℕ) : Prop := 10379392415608314711 ≤ w ∧ w ≤ 14436202808370926194

theorem isigmaOK_of_bounds (deg : Degree) (w : ℕ) (h1 : (isigmaBounds deg).1 ≤ w)
    (h2 : w ≤ (isigmaBounds deg).2) : IsigmaOK w := by
  cases deg <;> simp only [isigmaBounds] at h1 h2 <;> constructor <;> omega

theorem v_bounds (w : ℕ) (hw : IsigmaOK w) :
    (5626 / 10000 : ℝ) ≤ (w : ℝ) / 2 ^ 64 ∧ (w : ℝ) / 2 ^ 64 ≤ 7826 / 10000 := by
  obtain ⟨h1, h2⟩ := hw
  have h1' : (10379392415608314711 : ℝ) ≤ w := by exact_mod_cast h1
  have h2' : (w : ℝ) ≤ 14436202808370926194 := by exact_mod_cast h2
  constructor
  · rw [le_div_iff₀ (by positivity)]; norm_num; linarith
  · rw [div_le_iff₀ (by positivity)]; norm_num; linarith

theorem g_bounds :
    (3989 / 10000 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi) ∧ 1 / Real.sqrt (2 * Real.pi) ≤ 399 / 1000 := by
  obtain ⟨k1, k2⟩ := scaleConst_close
  have hs0 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · refine le_trans ?_ k2; norm_num
  · have : 1 / Real.sqrt (2 * Real.pi) = (1 - 1 / 2 ^ 64) / Real.sqrt (2 * Real.pi) /
        (1 - 1 / 2 ^ 64) := by field_simp
    rw [this, div_le_iff₀ (by norm_num)]
    refine le_trans k1 ?_; norm_num

/-- `scale = hp(w, K2)`: `v g (1 - 6·2^-64) ≤ scale/2^64 ≤ v g`, `g = 1/√(2π)`, and `scale < 2^63`
(so `scale << 1` does not wrap). -/
theorem scale_bounds (w : ℕ) (hw : IsigmaOK w) :
    (w : ℝ) / 2 ^ 64 * (1 / Real.sqrt (2 * Real.pi)) * (1 - 6 / 2 ^ 64) ≤ (scaleOf w : ℝ) / 2 ^ 64 ∧
      (scaleOf w : ℝ) / 2 ^ 64 ≤ (w : ℝ) / 2 ^ 64 * (1 / Real.sqrt (2 * Real.pi)) ∧
      scaleOf w < 2 ^ 63 := by
  obtain ⟨k1, k2⟩ := scaleConst_close
  obtain ⟨hv1, hv2⟩ := v_bounds w hw
  obtain ⟨hg1, hg2⟩ := g_bounds
  obtain ⟨u1, u2⟩ := hp_unit w scaleConst
  have hK : ((scaleConst : ℕ) : ℝ) / 2 ^ 64 = (7359186146747302452 : ℝ) / 2 ^ 64 := by
    simp [scaleConst]
  rw [hK] at u1 u2
  set v : ℝ := (w : ℝ) / 2 ^ 64
  set g : ℝ := 1 / Real.sqrt (2 * Real.pi)
  set k : ℝ := (7359186146747302452 : ℝ) / 2 ^ 64
  have hgs : (1 - 1 / 2 ^ 64) / Real.sqrt (2 * Real.pi) = (1 - 1 / 2 ^ 64) * g := by
    simp only [g]; ring
  rw [hgs] at k1
  have hv0 : 0 ≤ v := by linarith
  have hsc : (scaleOf w : ℝ) / 2 ^ 64 = (highProduct w scaleConst : ℝ) / 2 ^ 64 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hsc]
    have hvk : v * ((1 - 1 / 2 ^ 64) * g) ≤ v * k := mul_le_mul_of_nonneg_left k1 hv0
    have hvg : (2244 / 10000 : ℝ) ≤ v * g := by nlinarith
    nlinarith
  · rw [hsc]
    exact u2.trans (mul_le_mul_of_nonneg_left k2 hv0)
  · have h3 : (scaleOf w : ℝ) / 2 ^ 64 < 1 / 2 := by
      rw [hsc]
      have : v * k ≤ 7826 / 10000 * k := mul_le_mul_of_nonneg_right hv2 (by positivity)
      have : (7826 / 10000 : ℝ) * k < 1 / 2 := by simp only [k]; norm_num
      linarith
    have : (scaleOf w : ℝ) < 2 ^ 63 := by
      rw [div_lt_iff₀ (by positivity)] at h3; linarith
    exact_mod_cast this

/-! ### The exponent -/

theorem log2_bounds : (6931 / 10000 : ℝ) < Real.log 2 ∧ Real.log 2 < 6932 / 10000 := by
  constructor
  · have := Real.log_two_gt_d9; linarith
  · have := Real.log_two_lt_d9; linarith

/-- **Exponent**: `y = hp(hp(D,D), S)` (Q52) is within `2^-50` of `v² x² / (2 ln 2)`, where `D` is
within `2^-58` of `x` (Q58) and `S = scaledSquareOf w`. -/
theorem exponent_close (w D : ℕ) (x : ℝ) (hw : IsigmaOK w) (hx0 : 0 ≤ x) (hx1 : x ≤ 37 / 2)
    (hD : |(D : ℝ) / 2 ^ 58 - x| ≤ 1 / 2 ^ 58) :
    |(highProduct (highProduct D D) (scaledSquareOf w) : ℝ) / 2 ^ 52 -
      ((w : ℝ) / 2 ^ 64) ^ 2 * x ^ 2 / (2 * Real.log 2)| ≤ 1 / 2 ^ 50 := by
  obtain ⟨hv1, hv2⟩ := v_bounds w hw
  obtain ⟨hl1, hl2⟩ := log2_bounds
  obtain ⟨c1, c2⟩ := squareConst_close
  set v : ℝ := (w : ℝ) / 2 ^ 64 with hv
  set X : ℝ := (D : ℝ) / 2 ^ 58 with hX
  set k1 : ℝ := (13306513097844322492 : ℝ) / 2 ^ 64 with hk1
  set c : ℝ := 1 / (2 * Real.log 2) with hc
  have hL0 : 0 < 2 * Real.log 2 := by linarith
  have hc1 : (7213 / 10000 : ℝ) ≤ c := by
    rw [hc, le_div_iff₀ hL0]; nlinarith
  have hc2 : c ≤ 7215 / 10000 := by
    rw [hc, div_le_iff₀ hL0]; nlinarith
  -- `k1 = (k1 · 2 ln 2) c`
  have hk1c : k1 = (k1 * (2 * Real.log 2)) * c := by
    rw [hc]; field_simp
  have hk1lo : c * (1 - 1 / 2 ^ 64) ≤ k1 := by
    rw [hk1c]; nlinarith
  have hk1hi : k1 ≤ c * (1 + 1 / 2 ^ 64) := by
    rw [hk1c]; nlinarith
  have hk1le : k1 ≤ 1 := by rw [hk1]; norm_num
  have hk10 : 0 ≤ k1 := by rw [hk1]; positivity
  -- the four floors
  obtain ⟨a1, a2⟩ := hp_unit w w
  set a : ℝ := (highProduct w w : ℝ) / 2 ^ 64 with ha
  have ha0 : 0 ≤ a := by positivity
  obtain ⟨b1, b2⟩ := hp_unit (highProduct w w) squareConst
  have hK1 : ((squareConst : ℕ) : ℝ) / 2 ^ 64 = k1 := by simp [squareConst, hk1]
  rw [hK1] at b1 b2
  set b : ℝ := (scaledSquareOf w : ℝ) / 2 ^ 64 with hb
  have hb' : (highProduct (highProduct w w) squareConst : ℝ) / 2 ^ 64 = b := rfl
  rw [hb'] at b1 b2
  have hb0 : 0 ≤ b := by positivity
  obtain ⟨e1, e2⟩ := hp_unit D D
  set e : ℝ := (highProduct D D : ℝ) / 2 ^ 52 with he
  have he' : (highProduct D D : ℝ) / 2 ^ 64 = e / 2 ^ 12 := by rw [he]; ring
  have hDD : (D : ℝ) / 2 ^ 64 * ((D : ℝ) / 2 ^ 64) = X ^ 2 / 2 ^ 12 := by rw [hX]; ring
  rw [he', hDD] at e1 e2
  have e1' : X ^ 2 - 1 / 2 ^ 52 < e := by
    have := mul_lt_mul_of_pos_right e1 (show (0 : ℝ) < 2 ^ 12 by positivity)
    have h' : (X ^ 2 / 2 ^ 12 - 1 / 2 ^ 64) * 2 ^ 12 = X ^ 2 - 1 / 2 ^ 52 := by ring
    have h'' : e / 2 ^ 12 * 2 ^ 12 = e := by ring
    linarith
  have e2' : e ≤ X ^ 2 := by
    have := mul_le_mul_of_nonneg_right e2 (show (0 : ℝ) ≤ 2 ^ 12 by positivity)
    have h'' : e / 2 ^ 12 * 2 ^ 12 = e := by ring
    have h' : X ^ 2 / 2 ^ 12 * 2 ^ 12 = X ^ 2 := by ring
    linarith
  have he0 : 0 ≤ e := by positivity
  obtain ⟨f1, f2⟩ := hp_unit (highProduct D D) (scaledSquareOf w)
  set f : ℝ := (highProduct (highProduct D D) (scaledSquareOf w) : ℝ) / 2 ^ 52 with hf
  have hf' : (highProduct (highProduct D D) (scaledSquareOf w) : ℝ) / 2 ^ 64 = f / 2 ^ 12 := by
    rw [hf]; ring
  rw [hf', he', ← hb] at f1 f2
  have f1' : e * b - 1 / 2 ^ 52 < f := by
    have := mul_lt_mul_of_pos_right f1 (show (0 : ℝ) < 2 ^ 12 by positivity)
    have h' : (e / 2 ^ 12 * b - 1 / 2 ^ 64) * 2 ^ 12 = e * b - 1 / 2 ^ 52 := by ring
    have h'' : f / 2 ^ 12 * 2 ^ 12 = f := by ring
    linarith
  have f2' : f ≤ e * b := by
    have := mul_le_mul_of_nonneg_right f2 (show (0 : ℝ) ≤ 2 ^ 12 by positivity)
    have h' : e / 2 ^ 12 * b * 2 ^ 12 = e * b := by ring
    have h'' : f / 2 ^ 12 * 2 ^ 12 = f := by ring
    linarith
  have hvv : (w : ℝ) / 2 ^ 64 * ((w : ℝ) / 2 ^ 64) = v ^ 2 := by rw [hv]; ring
  rw [hvv] at a1 a2
  have hE : v ^ 2 * x ^ 2 / (2 * Real.log 2) = v ^ 2 * c * x ^ 2 := by rw [hc]; ring
  rw [hE]
  rw [← ha] at b1 b2
  clear_value v X k1 c a b e f
  clear hvv hf' hf he' he hb' hb ha hK1 hDD hk1c
  -- distance bounds
  obtain ⟨d1, d2⟩ := abs_le.mp hD
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hsmall : (1 : ℝ) / 2 ^ 58 ≤ 1 / 100 := by norm_num
  have hXx : X + x ≤ 371 / 10 := by linarith
  have hX2 : X ^ 2 ≤ 345 := by
    have hX1 : X ≤ 1851 / 100 := by linarith
    calc X ^ 2 ≤ (1851 / 100) ^ 2 := pow_le_pow_left₀ hX0 hX1 2
      _ ≤ 345 := by norm_num
  have hdiff1 : X ^ 2 - x ^ 2 ≤ 371 / 10 / 2 ^ 58 := by
    have : X ^ 2 - x ^ 2 = (X - x) * (X + x) := by ring
    rw [this]
    calc (X - x) * (X + x) ≤ (1 / 2 ^ 58) * (X + x) :=
          mul_le_mul_of_nonneg_right d2 (by linarith)
      _ ≤ (1 / 2 ^ 58) * (371 / 10) := mul_le_mul_of_nonneg_left hXx (by positivity)
      _ = _ := by ring
  have hdiff2 : -(371 / 10 / 2 ^ 58) ≤ X ^ 2 - x ^ 2 := by
    have : X ^ 2 - x ^ 2 = (X - x) * (X + x) := by ring
    rw [this]
    have h1 : -(1 / 2 ^ 58) * (X + x) ≤ (X - x) * (X + x) :=
      mul_le_mul_of_nonneg_right d1 (by linarith)
    have h2 : (1 / 2 ^ 58) * (X + x) ≤ (1 / 2 ^ 58) * (371 / 10) :=
      mul_le_mul_of_nonneg_left hXx (by positivity)
    linarith
  have hv2' : v ^ 2 ≤ 6125 / 10000 := by
    calc v ^ 2 ≤ (7826 / 10000) ^ 2 := pow_le_pow_left₀ (by linarith) hv2 2
      _ ≤ 6125 / 10000 := by norm_num
  have hv20 : 0 ≤ v ^ 2 := sq_nonneg v
  have hc0 : 0 ≤ c := by linarith
  have hvc : v ^ 2 * c ≤ 45 / 100 := by
    calc v ^ 2 * c ≤ 6125 / 10000 * (7215 / 10000) := mul_le_mul hv2' hc2 hc0 (by norm_num)
      _ ≤ 45 / 100 := by norm_num
  have hvc0 : 0 ≤ v ^ 2 * c := mul_nonneg hv20 hc0
  rw [abs_le]
  constructor
  · -- lower side
    have hb1 : v ^ 2 * k1 - 2 / 2 ^ 64 ≤ b := by
      have h1 : (v ^ 2 - 1 / 2 ^ 64) * k1 ≤ a * k1 := mul_le_mul_of_nonneg_right a1.le hk10
      have h2 : (1 / 2 ^ 64) * k1 ≤ 1 / 2 ^ 64 := by
        calc (1 / 2 ^ 64) * k1 ≤ (1 / 2 ^ 64) * 1 := mul_le_mul_of_nonneg_left hk1le (by positivity)
          _ = _ := by ring
      have h3 : (v ^ 2 - 1 / 2 ^ 64) * k1 = v ^ 2 * k1 - (1 / 2 ^ 64) * k1 := by ring
      linarith
    have hbmax : b ≤ 46 / 100 := by
      have h1 : a * k1 ≤ v ^ 2 * k1 := mul_le_mul_of_nonneg_right a2 hk10
      have h2 : v ^ 2 * k1 ≤ v ^ 2 * (c * (1 + 1 / 2 ^ 64)) := mul_le_mul_of_nonneg_left hk1hi hv20
      have h3 : v ^ 2 * (c * (1 + 1 / 2 ^ 64)) = v ^ 2 * c + v ^ 2 * c / 2 ^ 64 := by ring
      have h4 : v ^ 2 * c / 2 ^ 64 ≤ 1 / 2 ^ 64 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      have h5 : (1 : ℝ) / 2 ^ 64 ≤ 1 / 100 := by norm_num
      linarith
    -- f ≥ e b - 2^-52 ≥ (X² - 2^-52) b - 2^-52 = X² b - 2^-52 b - 2^-52
    have hfe : X ^ 2 * b - (1 / 2 ^ 52) * b - 1 / 2 ^ 52 ≤ f := by
      have h1 : (X ^ 2 - 1 / 2 ^ 52) * b ≤ e * b := mul_le_mul_of_nonneg_right e1'.le hb0
      have h2 : (X ^ 2 - 1 / 2 ^ 52) * b = X ^ 2 * b - (1 / 2 ^ 52) * b := by ring
      linarith
    have hXb : X ^ 2 * (v ^ 2 * k1 - 2 / 2 ^ 64) ≤ X ^ 2 * b :=
      mul_le_mul_of_nonneg_left hb1 (sq_nonneg X)
    have hXk : X ^ 2 * (v ^ 2 * (c * (1 - 1 / 2 ^ 64))) ≤ X ^ 2 * (v ^ 2 * k1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk1lo hv20) (sq_nonneg X)
    have h1 : v ^ 2 * c * (X ^ 2 - x ^ 2) ≥ v ^ 2 * c * (-(371 / 10 / 2 ^ 58)) :=
      mul_le_mul_of_nonneg_left hdiff2 hvc0
    have h2 : v ^ 2 * c * X ^ 2 / 2 ^ 64 ≤ 45 / 100 * 345 / 2 ^ 64 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul hvc hX2 (sq_nonneg X) (by norm_num)
    have h3 : v ^ 2 * c * (-(371 / 10 / 2 ^ 58)) ≥ 45 / 100 * (-(371 / 10 / 2 ^ 58)) := by
      apply mul_le_mul_of_nonpos_right hvc (by norm_num)
    have h4 : X ^ 2 * (2 / 2 ^ 64) ≤ 345 * (2 / 2 ^ 64) :=
      mul_le_mul_of_nonneg_right hX2 (by positivity)
    have h5 : (1 / 2 ^ 52) * b ≤ (1 / 2 ^ 52) * (46 / 100) :=
      mul_le_mul_of_nonneg_left hbmax (by positivity)
    have hexpand : X ^ 2 * (v ^ 2 * (c * (1 - 1 / 2 ^ 64))) =
        v ^ 2 * c * x ^ 2 + v ^ 2 * c * (X ^ 2 - x ^ 2) - v ^ 2 * c * X ^ 2 / 2 ^ 64 := by ring
    have hexpand2 : X ^ 2 * (v ^ 2 * k1 - 2 / 2 ^ 64) = X ^ 2 * (v ^ 2 * k1) - X ^ 2 * (2 / 2 ^ 64) := by
      ring
    have hnum : -(1 / (2 : ℝ) ^ 50) ≤ 45 / 100 * (-(371 / 10 / 2 ^ 58)) - 45 / 100 * 345 / 2 ^ 64 -
        345 * (2 / 2 ^ 64) - (1 / 2 ^ 52) * (46 / 100) - 1 / 2 ^ 52 := by norm_num
    linarith
  · -- upper side
    have hfe : f ≤ X ^ 2 * b := by
      have : e * b ≤ X ^ 2 * b := mul_le_mul_of_nonneg_right e2' hb0
      linarith
    have hb2 : b ≤ v ^ 2 * k1 := by
      have : a * k1 ≤ v ^ 2 * k1 := mul_le_mul_of_nonneg_right a2 hk10
      linarith
    have hXb : X ^ 2 * b ≤ X ^ 2 * (v ^ 2 * k1) := mul_le_mul_of_nonneg_left hb2 (sq_nonneg X)
    have hXk : X ^ 2 * (v ^ 2 * k1) ≤ X ^ 2 * (v ^ 2 * (c * (1 + 1 / 2 ^ 64))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk1hi hv20) (sq_nonneg X)
    have hexpand : X ^ 2 * (v ^ 2 * (c * (1 + 1 / 2 ^ 64))) =
        v ^ 2 * c * x ^ 2 + v ^ 2 * c * (X ^ 2 - x ^ 2) + v ^ 2 * c * X ^ 2 / 2 ^ 64 := by ring
    have h1 : v ^ 2 * c * (X ^ 2 - x ^ 2) ≤ 45 / 100 * (371 / 10 / 2 ^ 58) := by
      rcases le_or_gt 0 (X ^ 2 - x ^ 2) with hpos | hneg
      · exact mul_le_mul hvc hdiff1 hpos (by norm_num)
      · have : v ^ 2 * c * (X ^ 2 - x ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hvc0 hneg.le
        have : (0 : ℝ) ≤ 45 / 100 * (371 / 10 / 2 ^ 58) := by positivity
        linarith
    have h2 : v ^ 2 * c * X ^ 2 / 2 ^ 64 ≤ 45 / 100 * 345 / 2 ^ 64 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul hvc hX2 (sq_nonneg X) (by norm_num)
    have hnum : 45 / 100 * (371 / 10 / 2 ^ 58) + 45 / 100 * 345 / 2 ^ 64 ≤ (1 : ℝ) / 2 ^ 50 := by
      norm_num
    linarith

/-! ### The polynomial circuit: 3 ulps -/

/-- Real form of the circuit analysis: six floors `θ ∈ [0,1)` (`q0, q2, q4, square` and the two
products of the Horner steps). -/
theorem poly_real (r a1 a3 a5 s B A : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha1 : r * 399572145162490215 - 1 < a1 ∧ a1 ≤ r * 399572145162490215)
    (ha3 : r * 31246030782652 - 1 < a3 ∧ a3 ≤ r * 31246030782652) (ha30 : 0 ≤ a3)
    (ha5 : r * 725120990 - 1 < a5 ∧ a5 ≤ r * 725120990) (ha50 : 0 ≤ a5)
    (hs : r ^ 2 * 2 ^ 64 - 1 < s ∧ s ≤ r ^ 2 * 2 ^ 64)
    (hB : s * (169195038448 - a5) / 2 ^ 64 - 1 < B ∧ B ≤ s * (169195038448 - a5) / 2 ^ 64)
    (hB0 : 0 ≤ B)
    (hA : s * (4327536027821671 - a3 + B) / 2 ^ 64 - 1 < A ∧
      A ≤ s * (4327536027821671 - a3 + B) / 2 ^ 64) :
    |(18446744073709550324 - a1 + A) - ((18446744073709550324 : ℝ) - 399572145162490215 * r +
      4327536027821671 * r ^ 2 - 31246030782652 * r ^ 3 + 169195038448 * r ^ 4 -
      725120990 * r ^ 5)| ≤ 3 ∧
    18446744073709550324 - a1 + A < 18446744073709550324 + 1 := by
  set q4 : ℝ := 169195038448 - a5 with hq4
  set q2 : ℝ := 4327536027821671 - a3 with hq2
  have ht0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hrr : r ^ 2 ≤ r := by nlinarith
  have ht1 : r ^ 2 ≤ 1 := by linarith
  have hq4lo : 169195038448 - r * 725120990 ≤ q4 := by linarith
  have hq4hi : q4 < 169195038448 - r * 725120990 + 1 := by linarith
  have hq4le : q4 ≤ 169195038448 := by linarith
  have hq40 : 0 ≤ q4 := by linarith
  have hq2lo : 4327536027821671 - r * 31246030782652 ≤ q2 := by linarith
  have hq2hi : q2 < 4327536027821671 - r * 31246030782652 + 1 := by linarith
  have hq2le : q2 ≤ 4327536027821671 := by linarith
  have hq20 : 0 ≤ q2 := by linarith
  -- the inner product `B = ⌊s q4⌋`
  have hBup : B ≤ r ^ 2 * q4 := by
    have h1 : s * q4 ≤ r ^ 2 * 2 ^ 64 * q4 := mul_le_mul_of_nonneg_right hs.2 hq40
    linarith [hB.2]
  have hBlo : r ^ 2 * q4 - q4 / 2 ^ 64 - 1 < B := by
    have h1 : (r ^ 2 * 2 ^ 64 - 1) * q4 ≤ s * q4 := mul_le_mul_of_nonneg_right hs.1.le hq40
    linarith [hB.1]
  have hBle : B ≤ 169195038448 := by
    have := mul_le_mul_of_nonneg_right ht1 hq40
    linarith
  have hinn0 : 0 ≤ q2 + B := by linarith
  -- the outer product `A = ⌊s (q2 + B)⌋`
  have hAup : A ≤ r ^ 2 * (q2 + B) := by
    have h1 : s * (q2 + B) ≤ r ^ 2 * 2 ^ 64 * (q2 + B) := mul_le_mul_of_nonneg_right hs.2 hinn0
    linarith [hA.2]
  have hAlo : r ^ 2 * (q2 + B) - (q2 + B) / 2 ^ 64 - 1 < A := by
    have h1 : (r ^ 2 * 2 ^ 64 - 1) * (q2 + B) ≤ s * (q2 + B) :=
      mul_le_mul_of_nonneg_right hs.1.le hinn0
    linarith [hA.1]
  have t0 : 0 ≤ r ^ 2 * r ^ 2 := by positivity
  have p1 : r ^ 2 * (4327536027821671 - r * 31246030782652) ≤ r ^ 2 * q2 :=
    mul_le_mul_of_nonneg_left hq2lo ht0
  have p2 : r ^ 2 * q2 ≤ r ^ 2 * (4327536027821671 - r * 31246030782652 + 1) :=
    mul_le_mul_of_nonneg_left hq2hi.le ht0
  have p3 : r ^ 2 * B ≤ r ^ 2 * (r ^ 2 * q4) := mul_le_mul_of_nonneg_left hBup ht0
  have p4 : r ^ 2 * (r ^ 2 * q4 - q4 / 2 ^ 64 - 1) ≤ r ^ 2 * B :=
    mul_le_mul_of_nonneg_left hBlo.le ht0
  have p5 : r ^ 2 * r ^ 2 * (169195038448 - r * 725120990) ≤ r ^ 2 * r ^ 2 * q4 :=
    mul_le_mul_of_nonneg_left hq4lo t0
  have p6 : r ^ 2 * r ^ 2 * q4 ≤ r ^ 2 * r ^ 2 * (169195038448 - r * 725120990 + 1) :=
    mul_le_mul_of_nonneg_left hq4hi.le t0
  have p7 : r ^ 2 * (q4 / 2 ^ 64) ≤ q4 / 2 ^ 64 :=
    mul_le_of_le_one_left (by positivity) ht1
  have p8 : r ^ 2 * r ^ 2 ≤ 1 := by nlinarith
  have p10 : r ^ 2 * q2 ≤ r ^ 2 * 4327536027821671 := mul_le_mul_of_nonneg_left hq2le ht0
  have p11 : r ^ 2 * B ≤ r ^ 2 * 169195038448 := mul_le_mul_of_nonneg_left hBle ht0
  refine ⟨?_, ?_⟩
  · rw [abs_le]; constructor
    · linarith
    · linarith
  · linarith

/-- **Evaluation error of the polynomial circuit** (`q0, q2, q4, square, weight` of `endpoint`):
`|weight - 2^64 p(r)| ≤ 3` for `r = fraction/2^64`, and `weight < 2^64` (the two `+` and the three
`-` of the Rust code neither overflow nor underflow). -/
theorem poly_bounds (f : ℕ) (hf : f < 2 ^ 64) :
    |(polyWord f : ℝ) - 2 ^ 64 * weightPoly.polyR ((f : ℝ) / 2 ^ 64)| ≤ 3 ∧
      polyWord f < 2 ^ 64 := by
  have hb1 := hp_le_right f 399572145162490215 hf
  have hb3 := hp_le_right f 31246030782652 hf
  have hb5 := hp_le_right f 725120990 hf
  have hpr : ∀ C : ℕ, (f : ℝ) / 2 ^ 64 * C - 1 < (highProduct f C : ℝ) ∧
      (highProduct f C : ℝ) ≤ (f : ℝ) / 2 ^ 64 * C := by
    intro C
    have h1 := hp_le f C
    have h2 := hp_gt f C
    have e : (f : ℝ) * C / 2 ^ 64 = (f : ℝ) / 2 ^ 64 * C := by ring
    rw [e] at h1 h2
    exact ⟨h2, h1⟩
  obtain ⟨a1l, a1u⟩ := hpr 399572145162490215
  obtain ⟨a3l, a3u⟩ := hpr 31246030782652
  obtain ⟨a5l, a5u⟩ := hpr 725120990
  have hsq1 := hp_le f f
  have hsq2 := hp_gt f f
  have hq0 : ((18446744073709550324 - highProduct f 399572145162490215 : ℕ) : ℝ) =
      18446744073709550324 - (highProduct f 399572145162490215 : ℝ) := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hq2 : ((4327536027821671 - highProduct f 31246030782652 : ℕ) : ℝ) =
      4327536027821671 - (highProduct f 31246030782652 : ℝ) := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hq4 : ((169195038448 - highProduct f 725120990 : ℕ) : ℝ) =
      169195038448 - (highProduct f 725120990 : ℝ) := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hB1 := hp_le (highProduct f f) (169195038448 - highProduct f 725120990)
  have hB2 := hp_gt (highProduct f f) (169195038448 - highProduct f 725120990)
  have hA1 := hp_le (highProduct f f) ((4327536027821671 - highProduct f 31246030782652) +
    highProduct (highProduct f f) (169195038448 - highProduct f 725120990))
  have hA2 := hp_gt (highProduct f f) ((4327536027821671 - highProduct f 31246030782652) +
    highProduct (highProduct f f) (169195038448 - highProduct f 725120990))
  have hP : (polyWord f : ℝ) =
      ((18446744073709550324 - highProduct f 399572145162490215 : ℕ) : ℝ) +
      (highProduct (highProduct f f) ((4327536027821671 - highProduct f 31246030782652) +
        highProduct (highProduct f f) (169195038448 - highProduct f 725120990)) : ℝ) := by
    simp only [polyWord, Nat.cast_add]
  rw [hq4] at hB1 hB2
  rw [Nat.cast_add, hq2] at hA1 hA2
  rw [hq0] at hP
  rw [weightPoly_polyR]
  set r : ℝ := (f : ℝ) / 2 ^ 64 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]; exact_mod_cast hf
  have hffr : (f : ℝ) * f / 2 ^ 64 = r ^ 2 * 2 ^ 64 := by rw [hr]; ring
  rw [hffr] at hsq1 hsq2
  have key := poly_real r _ _ _ _ _ _ hr0 hr1 ⟨a1l, a1u⟩ ⟨a3l, a3u⟩ (Nat.cast_nonneg _)
    ⟨a5l, a5u⟩ (Nat.cast_nonneg _) ⟨hsq2, hsq1⟩ ⟨hB2, hB1⟩
    (Nat.cast_nonneg _) ⟨hA2, hA1⟩
  rw [← hP] at key
  refine ⟨?_, ?_⟩
  · have e : (2 : ℝ) ^ 64 * (((18446744073709550324 : ℝ) - 399572145162490215 * r +
        4327536027821671 * r ^ 2 - 31246030782652 * r ^ 3 + 169195038448 * r ^ 4 -
        725120990 * r ^ 5) / 2 ^ 64) = (18446744073709550324 : ℝ) - 399572145162490215 * r +
        4327536027821671 * r ^ 2 - 31246030782652 * r ^ 3 + 169195038448 * r ^ 4 -
        725120990 * r ^ 5 := by field_simp
    rw [e]; exact key.1
  · have h := key.2
    have : polyWord f < 18446744073709550324 + 1 := by exact_mod_cast h
    omega

/-! ### The five squarings -/

/-- `j` Q64 squarings (`sqIter 5 = squareFive`). -/
def sqIter : ℕ → ℕ → ℕ
  | 0, w => w
  | j + 1, w => highProduct (sqIter j w) (sqIter j w)

/-- Lower relative factor after `j` squarings: `Alo 0 = 1 - 7072·10^-20 - 5·2^-64` (polynomial and
circuit), each squaring squares it and costs `1 - 3·2^-64`. -/
noncomputable def Alo : ℕ → ℝ
  | 0 => 1 - 7072 / 10 ^ 20 - 5 / 2 ^ 64
  | j + 1 => Alo j ^ 2 * (1 - 3 / 2 ^ 64)

/-- Upper relative factor after `j` squarings (a floor never increases a value). -/
noncomputable def Bhi : ℕ → ℝ
  | 0 => 1 + 7072 / 10 ^ 20 + 5 / 2 ^ 64
  | j + 1 => Bhi j ^ 2

theorem Alo_ge : ∀ j ≤ 5, (999 / 1000 : ℝ) ≤ Alo j := by
  intro j hj
  interval_cases j <;> norm_num [Alo]

/-- **The squarings.** If `w0/2^64` lies within the factors `Alo 0, Bhi 0` of `e^{-t}` (`t ≥ 0`,
`e^{-32 t} ≥ 1/2`), then after `j ≤ 5` squarings `sqIter j w0 / 2^64` lies within `Alo j, Bhi j`
of `e^{-2^j t}`; every floor is taken of a value above `0.49` and so costs at most `3·2^-64`
relatively; no word reaches `2^64`. -/
theorem sqIter_rel (w0 : ℕ) (hw : w0 < 2 ^ 64) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : 1 / 2 ≤ Real.exp (-(t * 2 ^ 5)))
    (h0 : Alo 0 * Real.exp (-t) ≤ (w0 : ℝ) / 2 ^ 64 ∧ (w0 : ℝ) / 2 ^ 64 ≤ Bhi 0 * Real.exp (-t)) :
    ∀ j ≤ 5, Alo j * Real.exp (-(t * 2 ^ j)) ≤ (sqIter j w0 : ℝ) / 2 ^ 64 ∧
      (sqIter j w0 : ℝ) / 2 ^ 64 ≤ Bhi j * Real.exp (-(t * 2 ^ j)) ∧ sqIter j w0 < 2 ^ 64 := by
  intro j hj
  induction j with
  | zero =>
    simp only [sqIter, pow_zero, mul_one]
    exact ⟨h0.1, h0.2, hw⟩
  | succ j ih =>
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    have hA := Alo_ge j (by omega)
    have he0 : 0 ≤ Real.exp (-(t * 2 ^ j)) := (Real.exp_pos _).le
    have hee : Real.exp (-(t * 2 ^ (j + 1))) = Real.exp (-(t * 2 ^ j)) * Real.exp (-(t * 2 ^ j)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he5 : 1 / 2 ≤ Real.exp (-(t * 2 ^ j)) * Real.exp (-(t * 2 ^ j)) := by
      rw [← hee]
      refine ht.trans (Real.exp_le_exp.mpr ?_)
      have h2 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ 5 := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hj
      have := mul_le_mul_of_nonneg_left h2 ht0
      linarith
    have hrel := rel_mul ⟨i1, i2⟩ ⟨i1, i2⟩ (by linarith) (by linarith) he0 he0
    obtain ⟨u1, u2⟩ := hp_unit (sqIter j w0) (sqIter j w0)
    have hm : 49 / 100 ≤ Alo j * Alo j * (Real.exp (-(t * 2 ^ j)) * Real.exp (-(t * 2 ^ j))) := by
      have h1 : (999 / 1000 : ℝ) * (999 / 1000) ≤ Alo j * Alo j :=
        mul_le_mul hA hA (by norm_num) (by linarith)
      have h2 : (999 / 1000 : ℝ) * (999 / 1000) * (1 / 2) ≤
          Alo j * Alo j * (Real.exp (-(t * 2 ^ j)) * Real.exp (-(t * 2 ^ j))) :=
        mul_le_mul h1 he5 (by norm_num) (by positivity)
      linarith
    have hfl := floor_rel hrel u1 u2 (le_trans hm hrel.1) (k := 3) (by norm_num) (by norm_num)
      (by norm_num) (mul_nonneg he0 he0) (mul_nonneg (by linarith) (by linarith))
    have hAlo : Alo (j + 1) = Alo j * Alo j * (1 - 3 / 2 ^ 64) := by
      show Alo j ^ 2 * (1 - 3 / 2 ^ 64) = _; ring
    have hBhi : Bhi (j + 1) = Bhi j * Bhi j := by
      show Bhi j ^ 2 = _; ring
    refine ⟨?_, ?_, hp_lt _ _ i3 i3⟩
    · rw [hAlo, hee]; exact hfl.1
    · rw [hBhi, hee]; exact hfl.2

/-! ### Assembly -/

theorem endpointWord_eq (D S sc : ℕ) (hM : massOf (highProduct (highProduct D D) S) sc < 2 ^ 64) :
    endpointWord D S sc = massOf (highProduct (highProduct D D) S) sc * 2 ^ 20 /
      2 ^ (highProduct (highProduct D D) S / 2 ^ 52) := by
  simp only [endpointWord, endpoint_eq]
  exact W_eq _ _ hM

theorem nat_div_bounds (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b - 1 < ((a / b : ℕ) : ℝ) ∧ ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  have h := Nat.div_add_mod a b
  have hm : a % b < b := Nat.mod_lt _ hb
  have hc : (a : ℝ) = b * ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) := by exact_mod_cast h.symm
  have hmR : ((a % b : ℕ) : ℝ) < b := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ ((a % b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hbR]; nlinarith
  · rw [le_div_iff₀ hbR]; nlinarith

set_option maxHeartbeats 4000000 in
/-- **Core error theorem.** For an admitted isigma word `w` and a distance word `D` (Q58) within
`2^-58` of a real distance `x ∈ [0, 18.5]`, the endpoint `W = 2^64 hi + lo` satisfies
`(1 - ε₀) T - 1 < W ≤ (1 + ε₀) T`, `ε₀ = 2894·10^-18` (relative error `< 2^-48.01`),
`T = 2^84 v/√(2π) e^{-v² x²/2}`, `v = w/2^64`. -/
theorem endpoint_core (w D : ℕ) (x : ℝ) (hw : IsigmaOK w) (hx0 : 0 ≤ x) (hx1 : x ≤ 37 / 2)
    (hD : |(D : ℝ) / 2 ^ 58 - x| ≤ 1 / 2 ^ 58) :
    (1 - 2894 / 10 ^ 18) * (2 ^ 84 * ((w : ℝ) / 2 ^ 64 / Real.sqrt (2 * Real.pi) *
        Real.exp (-(((w : ℝ) / 2 ^ 64) ^ 2 * x ^ 2) / 2))) - 1 <
      (endpointWord D (scaledSquareOf w) (scaleOf w) : ℝ) ∧
    (endpointWord D (scaledSquareOf w) (scaleOf w) : ℝ) ≤
      (1 + 2894 / 10 ^ 18) * (2 ^ 84 * ((w : ℝ) / 2 ^ 64 / Real.sqrt (2 * Real.pi) *
        Real.exp (-(((w : ℝ) / 2 ^ 64) ^ 2 * x ^ 2) / 2))) := by
  have hexpo := exponent_close w D x hw hx0 hx1 hD
  obtain ⟨hsc1, hsc2, hsc3⟩ := scale_bounds w hw
  obtain ⟨hv1, hv2⟩ := v_bounds w hw
  obtain ⟨hg1, hg2⟩ := g_bounds
  obtain ⟨hl1, hl2⟩ := log2_bounds
  -- integer words
  set y := highProduct (highProduct D D) (scaledSquareOf w) with hy
  obtain ⟨hsplit, hfr⟩ := arg_split y
  set p := y / 2 ^ 52 with hp
  set f := fractionOf y with hfd
  set sc := scaleOf w with hscd
  obtain ⟨hP1, hP2⟩ := poly_bounds f hfr
  set P := polyWord f with hPd
  -- the fraction and `e^{-t}`, `t = r ln 2 / 32`
  set r : ℝ := (f : ℝ) / 2 ^ 64 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]; exact_mod_cast hfr.le
  have hpe := weightPoly_exp r hr0 hr1
  have hrl0 : 0 ≤ r * Real.log 2 := mul_nonneg hr0 (by linarith)
  have hrl1 : r * Real.log 2 ≤ Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ Real.log 2 by linarith)
    linarith
  set t : ℝ := r * Real.log 2 / 32 with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have hE0 : 97 / 100 ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    rw [ht] at this ⊢
    linarith
  have hE5 : 1 / 2 ≤ Real.exp (-(t * 2 ^ 5)) := by
    have e1 : t * 2 ^ 5 = r * Real.log 2 := by rw [ht]; ring
    rw [e1]
    have e2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [← e2]
    exact Real.exp_le_exp.mpr (by linarith)
  have hEe : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  -- the polynomial word relative to `e^{-t}`
  obtain ⟨hpe1, hpe2⟩ := abs_le.mp hpe
  obtain ⟨hP1a, hP1b⟩ := abs_le.mp hP1
  have h0 : Alo 0 * Real.exp (-t) ≤ (P : ℝ) / 2 ^ 64 ∧ (P : ℝ) / 2 ^ 64 ≤ Bhi 0 * Real.exp (-t) := by
    set E := Real.exp (-t) with hEd
    set pr := weightPoly.polyR r with hprd
    have hpr_eq : pr = (pr * Real.exp t) * E := by
      rw [mul_assoc, hEe, mul_one]
    have hprlo : (1 - 7072 / 10 ^ 20) * E ≤ pr := by
      rw [hpr_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hprhi : pr ≤ (1 + 7072 / 10 ^ 20) * E := by
      rw [hpr_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    show (1 - 7072 / 10 ^ 20 - 5 / 2 ^ 64) * E ≤ (P : ℝ) / 2 ^ 64 ∧
      (P : ℝ) / 2 ^ 64 ≤ (1 + 7072 / 10 ^ 20 + 5 / 2 ^ 64) * E
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  -- the squarings
  obtain ⟨hW1, hW2, hW3⟩ := sqIter_rel P hP2 t ht0 hE5 h0 5 le_rfl
  have hMdef : massOf y sc = highProduct sc (sqIter 5 P) := rfl
  have hM : massOf y sc < 2 ^ 64 := by
    rw [hMdef]; exact hp_lt _ _ (lt_trans hsc3 (by norm_num)) hW3
  have hW := endpointWord_eq D (scaledSquareOf w) sc hM
  rw [← hy, ← hp] at hW
  rw [hW]
  obtain ⟨hMl, hMu⟩ := hp_unit sc (sqIter 5 P)
  rw [← hMdef] at hMl hMu
  have hyR : (y : ℝ) / 2 ^ 52 = p + r := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hsplit
    push_cast at this
    rw [hr, div_eq_iff (by positivity)]
    have e : ((p : ℝ) + (f : ℝ) / 2 ^ 64) * 2 ^ 52 = ((2 : ℝ) ^ 64 * p + f) / 2 ^ 12 := by ring
    rw [e, eq_div_iff (by positivity)]
    linarith
  have hfloor := nat_div_bounds (massOf y sc * 2 ^ 20) (2 ^ p) (by positivity)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hfloor
  have hA5 := Alo_ge 5 le_rfl
  -- opaque real names
  set v : ℝ := (w : ℝ) / 2 ^ 64 with hv
  set g : ℝ := 1 / Real.sqrt (2 * Real.pi) with hg
  set E5 : ℝ := Real.exp (-(t * 2 ^ 5)) with hE5d
  set S1 : ℝ := (sc : ℝ) / 2 ^ 64 with hS1
  set X5 : ℝ := (sqIter 5 P : ℝ) / 2 ^ 64 with hX5
  set M1 : ℝ := (massOf y sc : ℝ) / 2 ^ 64 with hM1
  -- mass = floor of S1 X5
  have hvg0 : 0 ≤ v * g := mul_nonneg (by linarith) (by linarith)
  have hE50 : 0 ≤ E5 := by linarith
  have hS1rel : (1 - 6 / 2 ^ 64) * (v * g) ≤ S1 ∧ S1 ≤ 1 * (v * g) := by
    constructor <;> linarith
  have hSW := rel_mul hS1rel ⟨hW1, hW2⟩ (by norm_num) (by linarith) hvg0 hE50
  have hvgE0 : 0 ≤ v * g * E5 := mul_nonneg hvg0 hE50
  have hm : (1 / 10 : ℝ) ≤ (1 - 6 / 2 ^ 64) * Alo 5 * (v * g * E5) := by
    have h1 : (5626 / 10000 : ℝ) * (3989 / 10000) ≤ v * g :=
      mul_le_mul hv1 hg1 (by norm_num) (by linarith)
    have h2 : (5626 / 10000 : ℝ) * (3989 / 10000) * (1 / 2) ≤ v * g * E5 :=
      mul_le_mul h1 hE5 (by norm_num) hvg0
    have h3 : (1 - 6 / 2 ^ 64 : ℝ) * (999 / 1000) ≤ (1 - 6 / 2 ^ 64) * Alo 5 :=
      mul_le_mul_of_nonneg_left hA5 (by norm_num)
    have h4 : (1 - 6 / 2 ^ 64 : ℝ) * (999 / 1000) * ((5626 / 10000) * (3989 / 10000) * (1 / 2)) ≤
        (1 - 6 / 2 ^ 64) * Alo 5 * (v * g * E5) := mul_le_mul h3 h2 (by norm_num) (by linarith)
    linarith
  have hMrel := floor_rel hSW hMl hMu (le_trans hm hSW.1) (k := 10) (by norm_num) (by norm_num)
    (by norm_num) hvgE0 (mul_nonneg (by norm_num) (by linarith))
  -- the exponent
  set Δ : ℝ := Real.log 2 * (v ^ 2 * x ^ 2 / (2 * Real.log 2) - (y : ℝ) / 2 ^ 52) with hΔ
  have hΔb : |Δ| ≤ 6932 / 10 ^ 4 / 2 ^ 50 := by
    rw [hΔ, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Real.log 2), abs_sub_comm]
    calc Real.log 2 * |(y : ℝ) / 2 ^ 52 - v ^ 2 * x ^ 2 / (2 * Real.log 2)|
        ≤ (6932 / 10 ^ 4) * (1 / 2 ^ 50) := mul_le_mul (by linarith) hexpo (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hexpΔ : |Real.exp Δ - 1| ≤ 6932 / 10 ^ 4 / 2 ^ 50 + 1 / 2 ^ 100 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := Δ) (by
      have : (6932 / 10 ^ 4 / 2 ^ 50 : ℝ) ≤ 1 := by norm_num
      linarith)
    have h2 : Δ ^ 2 ≤ 1 / 2 ^ 100 := by
      rw [← sq_abs]
      calc |Δ| ^ 2 ≤ (6932 / 10 ^ 4 / 2 ^ 50) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hΔb 2
        _ ≤ 1 / 2 ^ 100 := by norm_num
    calc |Real.exp Δ - 1| = |(Real.exp Δ - 1 - Δ) + Δ| := by ring_nf
      _ ≤ |Real.exp Δ - 1 - Δ| + |Δ| := abs_add_le _ _
      _ ≤ _ := by linarith
  obtain ⟨hx1', hx2'⟩ := abs_le.mp hexpΔ
  -- identity: `2^84 M1 2^-p = T e^Δ` up to the relative factors
  have hp2 : (2 : ℝ) ^ p = Real.exp (p * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hiden : (massOf y sc : ℝ) * 2 ^ 20 / 2 ^ p = 2 ^ 84 * M1 * Real.exp (-(p * Real.log 2)) := by
    rw [hM1, hp2, Real.exp_neg]; ring
  have hG : v * g * E5 * Real.exp (-(p * Real.log 2)) =
      v * g * Real.exp (-(v ^ 2 * x ^ 2) / 2) * Real.exp Δ := by
    have hsum : -(t * 2 ^ 5) + -(p * Real.log 2) = -(v ^ 2 * x ^ 2) / 2 + Δ := by
      have hl0 : Real.log 2 ≠ 0 := by linarith
      rw [hΔ, hyR, ht]
      field_simp
      ring
    rw [hE5d, mul_assoc, ← Real.exp_add, hsum, Real.exp_add]; ring
  -- final
  set T : ℝ := 2 ^ 84 * (v / Real.sqrt (2 * Real.pi) * Real.exp (-(v ^ 2 * x ^ 2) / 2)) with hT
  have hT' : T = 2 ^ 84 * (v * g * Real.exp (-(v ^ 2 * x ^ 2) / 2)) := by
    rw [hT, hg]; ring
  have hT0 : 0 ≤ T := by
    rw [hT']; exact mul_nonneg (by norm_num) (mul_nonneg hvg0 (Real.exp_pos _).le)
  have hK0 : 0 ≤ Real.exp (-(p * Real.log 2)) := (Real.exp_pos _).le
  set G : ℝ := v * g * E5 with hGd
  have hWT : 2 ^ 84 * (G * Real.exp (-(p * Real.log 2))) = T * Real.exp Δ := by
    rw [hG, hT']; ring
  obtain ⟨hMlo, hMhi⟩ := hMrel
  set LO : ℝ := (1 - 6 / 2 ^ 64) * Alo 5 * (1 - 10 / 2 ^ 64) with hLO
  set HI : ℝ := 1 * Bhi 5 with hHI
  have hWlo : LO * (T * Real.exp Δ) ≤ 2 ^ 84 * M1 * Real.exp (-(p * Real.log 2)) := by
    rw [← hWT]
    have := mul_le_mul_of_nonneg_right hMlo (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 84) hK0)
    calc LO * (2 ^ 84 * (G * Real.exp (-(p * Real.log 2)))) =
        LO * G * (2 ^ 84 * Real.exp (-(p * Real.log 2))) := by ring
      _ ≤ M1 * (2 ^ 84 * Real.exp (-(p * Real.log 2))) := this
      _ = _ := by ring
  have hWhi : 2 ^ 84 * M1 * Real.exp (-(p * Real.log 2)) ≤ HI * (T * Real.exp Δ) := by
    rw [← hWT]
    have := mul_le_mul_of_nonneg_right hMhi (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 84) hK0)
    calc 2 ^ 84 * M1 * Real.exp (-(p * Real.log 2)) = M1 * (2 ^ 84 * Real.exp (-(p * Real.log 2))) := by
          ring
      _ ≤ HI * G * (2 ^ 84 * Real.exp (-(p * Real.log 2))) := this
      _ = _ := by ring
  have hnumlo : 1 - 2894 / 10 ^ 18 ≤ LO * (1 - (6932 / 10 ^ 4 / 2 ^ 50 + 1 / 2 ^ 100)) := by
    rw [hLO]; norm_num [Alo]
  have hnumhi : HI * (1 + (6932 / 10 ^ 4 / 2 ^ 50 + 1 / 2 ^ 100)) ≤ 1 + 2894 / 10 ^ 18 := by
    rw [hHI]; norm_num [Bhi]
  have hLO0 : 0 ≤ LO := by rw [hLO]; norm_num [Alo]
  have hHI0 : 0 ≤ HI := by rw [hHI]; norm_num [Bhi]
  have hTe1 : T * (1 - (6932 / 10 ^ 4 / 2 ^ 50 + 1 / 2 ^ 100)) ≤ T * Real.exp Δ :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  have hTe2 : T * Real.exp Δ ≤ T * (1 + (6932 / 10 ^ 4 / 2 ^ 50 + 1 / 2 ^ 100)) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  rw [hiden] at hfloor
  obtain ⟨hfl1, hfl2⟩ := hfloor
  clear_value LO HI T G
  generalize (massOf y sc * 2 ^ 20 / 2 ^ p : ℕ) = Wn at hfl1 hfl2 ⊢
  generalize 2 ^ 84 * M1 * Real.exp (-(↑p * Real.log 2)) = Wr at hfl1 hfl2 hWlo hWhi
  generalize T * Real.exp Δ = Te at hWlo hWhi hTe1 hTe2
  constructor
  · have h1 : LO * (T * (1 - (6932 / 10 ^ 4 / 2 ^ 50 + 1 / 2 ^ 100))) ≤ LO * Te :=
      mul_le_mul_of_nonneg_left hTe1 hLO0
    have h2 : (1 - 2894 / 10 ^ 18) * T ≤ LO * (T * (1 - (6932 / 10 ^ 4 / 2 ^ 50 + 1 / 2 ^ 100))) := by
      have := mul_le_mul_of_nonneg_right hnumlo hT0
      calc (1 - 2894 / 10 ^ 18) * T ≤ LO * (1 - (6932 / 10 ^ 4 / 2 ^ 50 + 1 / 2 ^ 100)) * T := this
        _ = _ := by ring
    linarith
  · have h1 : HI * Te ≤ HI * (T * (1 + (6932 / 10 ^ 4 / 2 ^ 50 + 1 / 2 ^ 100))) :=
      mul_le_mul_of_nonneg_left hTe2 hHI0
    have h2 : HI * (T * (1 + (6932 / 10 ^ 4 / 2 ^ 50 + 1 / 2 ^ 100))) ≤ (1 + 2894 / 10 ^ 18) * T := by
      have := mul_le_mul_of_nonneg_right hnumhi hT0
      calc HI * (T * (1 + (6932 / 10 ^ 4 / 2 ^ 50 + 1 / 2 ^ 100))) =
          HI * (1 + (6932 / 10 ^ 4 / 2 ^ 50 + 1 / 2 ^ 100)) * T := by ring
        _ ≤ _ := this
    linarith

/-- `2894·10^-18 ≤ 2^-48.01` (`a^100 2^k ≤ b^100`, kernel arithmetic). -/
theorem eps_le_weightEps : (2894 / 10 ^ 18 : ℝ) ≤ (2 : ℝ) ^ (-(4801 : ℝ) / 100) := by
  have h := Cert.ExpPoly.le_two_rpow_of_nat 2894 (10 ^ 18) 4801 (by norm_num) (by decide +kernel)
  simp only [Nat.cast_ofNat, Nat.cast_pow] at h
  exact h

/-! ### The 36 cells of `oneCore` (`DirectCellMass.Wz`, `CellApprox`, `DirectDecoder.capacity`) -/

section Cells

open FalconQ64.Math.DirectCellMass

theorem dOf_le (C : ℕ) (hC : C < 2 ^ 64) :
    dOf C ≤ 2 ^ 63 ∧ (C / 2 ^ 63 = 0 → dOf C = C) ∧ (C / 2 ^ 63 = 1 → dOf C + C = 2 ^ 64) := by
  unfold dOf
  split_ifs with h <;> norm_num at h ⊢ <;> omega

theorem distOf_near (C i : ℕ) (hC : C < 2 ^ 64) (hi : i < 36) (hn : i % 2 = 1) :
    distOf C i + dOf C / 2 ^ 6 = (18 - i / 2) * 2 ^ 58 := by
  have hd := (dOf_le C hC).1
  unfold distOf
  rw [if_pos (by omega)]
  generalize dOf C = d at *
  norm_num at hd ⊢
  omega

theorem distOf_far (C i : ℕ) (hC : C < 2 ^ 64) (hi : i < 36) (hn : i % 2 = 0) :
    distOf C i = (18 - i / 2) * 2 ^ 58 + dOf C / 2 ^ 6 := by
  have hd := (dOf_le C hC).1
  unfold distOf
  rw [if_neg (by omega)]
  generalize dOf C = d at *
  norm_num at hd ⊢
  omega

/-- The real distance of cell `i` to the center `C/2^64`: `ρ - d/2^64` (near) or `ρ + d/2^64`. -/
theorem cell_x (C i : ℕ) (hC : C < 2 ^ 64) (hi : i < 36) :
    |((cellOut C i : ℤ) : ℝ) - (C : ℝ) / 2 ^ 64| =
      if i % 2 = 1 then ((18 - i / 2 : ℕ) : ℝ) - (dOf C : ℝ) / 2 ^ 64
      else ((18 - i / 2 : ℕ) : ℝ) + (dOf C : ℝ) / 2 ^ 64 := by
  have hf := flip_le C hC
  obtain ⟨hd, hd0, hd1⟩ := dOf_le C hC
  rw [cellOut_formula C i hf]
  have hρ1 : 1 ≤ 18 - i / 2 := by omega
  have hρR : (1 : ℝ) ≤ ((18 - i / 2 : ℕ) : ℝ) := by exact_mod_cast hρ1
  have hdR : (dOf C : ℝ) ≤ 2 ^ 63 := by exact_mod_cast hd
  have hdR0 : (0 : ℝ) ≤ dOf C := Nat.cast_nonneg _
  have hdU : (dOf C : ℝ) / 2 ^ 64 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hdU0 : (0 : ℝ) ≤ (dOf C : ℝ) / 2 ^ 64 := by positivity
  unfold centreOf
  generalize hρ : 18 - i / 2 = ρ at hρ1 hρR ⊢
  rcases Nat.lt_or_ge C (2 ^ 63) with hlt | hge
  · have h0 : C / 2 ^ 63 = 0 := Nat.div_eq_of_lt hlt
    have hC' : (C : ℝ) = dOf C := by rw [hd0 h0]
    rw [h0, hC']
    rcases Nat.mod_two_eq_zero_or_one i with hn | hn
    · rw [if_neg (by omega), if_neg (by omega)]
      push_cast
      rw [show (0 : ℝ) + -1 * (ρ : ℝ) - (dOf C : ℝ) / 2 ^ 64 = -((ρ : ℝ) + (dOf C : ℝ) / 2 ^ 64) by ring,
        abs_neg, abs_of_nonneg (by linarith)]
    · rw [if_pos (by omega), if_pos hn]
      push_cast
      rw [show (0 : ℝ) + 1 * (ρ : ℝ) - (dOf C : ℝ) / 2 ^ 64 = (ρ : ℝ) - (dOf C : ℝ) / 2 ^ 64 by ring,
        abs_of_nonneg (by linarith)]
  · have h1 : C / 2 ^ 63 = 1 := by
      have : 1 ≤ C / 2 ^ 63 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
      omega
    have hsum := hd1 h1
    have hC' : (C : ℝ) / 2 ^ 64 = 1 - (dOf C : ℝ) / 2 ^ 64 := by
      have : (dOf C : ℝ) + C = 2 ^ 64 := by exact_mod_cast hsum
      rw [div_eq_iff (by positivity)]
      have e : (1 - (dOf C : ℝ) / 2 ^ 64) * 2 ^ 64 = 2 ^ 64 - dOf C := by field_simp
      rw [e]; linarith
    rw [h1, hC']
    rcases Nat.mod_two_eq_zero_or_one i with hn | hn
    · rw [if_pos (by omega), if_neg (by omega)]
      push_cast
      rw [show (1 : ℝ) + 1 * (ρ : ℝ) - (1 - (dOf C : ℝ) / 2 ^ 64) = (ρ : ℝ) + (dOf C : ℝ) / 2 ^ 64 by ring,
        abs_of_nonneg (by linarith)]
    · rw [if_neg (by omega), if_pos hn]
      push_cast
      rw [show (1 : ℝ) + -1 * (ρ : ℝ) - (1 - (dOf C : ℝ) / 2 ^ 64) = -((ρ : ℝ) - (dOf C : ℝ) / 2 ^ 64) by ring,
        abs_neg, abs_of_nonneg (by linarith)]

/-- Distance word of `oneCore` versus the real distance, range, and the decoder's distance bound
(`Cert.DirectDecoder.distQ`, quarters). -/
theorem cell_dist (C i : ℕ) (hC : C < 2 ^ 64) (hi : i < 36) :
    abs ((distOf C i : ℝ) / 2 ^ 58 - |((cellOut C i : ℤ) : ℝ) - (C : ℝ) / 2 ^ 64|) ≤ 1 / 2 ^ 58 ∧
      |((cellOut C i : ℤ) : ℝ) - (C : ℝ) / 2 ^ 64| ≤ 37 / 2 ∧
      (Cert.DirectDecoder.distQ i : ℝ) / 4 ≤ |((cellOut C i : ℤ) : ℝ) - (C : ℝ) / 2 ^ 64| := by
  rw [cell_x C i hC hi]
  obtain ⟨hd, -, -⟩ := dOf_le C hC
  have hρ1 : 1 ≤ 18 - i / 2 := by omega
  have hρ2 : 18 - i / 2 ≤ 18 := by omega
  have hρR1 : (1 : ℝ) ≤ ((18 - i / 2 : ℕ) : ℝ) := by exact_mod_cast hρ1
  have hρR2 : ((18 - i / 2 : ℕ) : ℝ) ≤ 18 := by exact_mod_cast hρ2
  have hdR : (dOf C : ℝ) ≤ 2 ^ 63 := by exact_mod_cast hd
  have hdU : (dOf C : ℝ) / 2 ^ 64 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hdU0 : (0 : ℝ) ≤ (dOf C : ℝ) / 2 ^ 64 := by positivity
  have hq1 : ((dOf C / 2 ^ 6 : ℕ) : ℝ) * 64 ≤ dOf C := by
    have := Nat.div_mul_le_self (dOf C) (2 ^ 6); exact_mod_cast (by norm_num at this ⊢; omega)
  have hq2 : (dOf C : ℝ) < ((dOf C / 2 ^ 6 : ℕ) : ℝ) * 64 + 64 := by
    have := Nat.lt_div_mul_add (a := dOf C) (b := 2 ^ 6) (by norm_num)
    exact_mod_cast (by norm_num at this ⊢; omega)
  rcases Nat.mod_two_eq_zero_or_one i with hn | hn
  · rw [if_neg (by omega)]
    have hD := distOf_far C i hC hi hn
    have hDR : (distOf C i : ℝ) = ((18 - i / 2 : ℕ) : ℝ) * 2 ^ 58 + ((dOf C / 2 ^ 6 : ℕ) : ℝ) := by
      rw [hD]; push_cast; ring
    have hsplit : (((18 - i / 2 : ℕ) : ℝ) * 2 ^ 58 + ((dOf C / 2 ^ 6 : ℕ) : ℝ)) / 2 ^ 58 -
        (((18 - i / 2 : ℕ) : ℝ) + (dOf C : ℝ) / 2 ^ 64) =
        (((dOf C / 2 ^ 6 : ℕ) : ℝ) * 64 - dOf C) / 2 ^ 64 := by field_simp; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hDR, hsplit, abs_le]; constructor
      · rw [le_div_iff₀ (by positivity)]
        have : -(1 / (2 : ℝ) ^ 58) * 2 ^ 64 = -64 := by norm_num
        linarith
      · rw [div_le_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ 1 / 2 ^ 58 * 2 ^ 64 := by positivity
        linarith
    · linarith
    · unfold Cert.DirectDecoder.distQ
      rw [if_pos hn]
      push_cast; linarith
  · rw [if_pos hn]
    have hD := distOf_near C i hC hi hn
    have hDR : (distOf C i : ℝ) = ((18 - i / 2 : ℕ) : ℝ) * 2 ^ 58 - ((dOf C / 2 ^ 6 : ℕ) : ℝ) := by
      have : (distOf C i : ℝ) + ((dOf C / 2 ^ 6 : ℕ) : ℝ) = ((18 - i / 2 : ℕ) : ℝ) * 2 ^ 58 := by
        exact_mod_cast hD
      linarith
    have hsplit : (((18 - i / 2 : ℕ) : ℝ) * 2 ^ 58 - ((dOf C / 2 ^ 6 : ℕ) : ℝ)) / 2 ^ 58 -
        (((18 - i / 2 : ℕ) : ℝ) - (dOf C : ℝ) / 2 ^ 64) =
        ((dOf C : ℝ) - ((dOf C / 2 ^ 6 : ℕ) : ℝ) * 64) / 2 ^ 64 := by field_simp; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hDR, hsplit, abs_le]; constructor
      · rw [le_div_iff₀ (by positivity)]
        have : -(1 / (2 : ℝ) ^ 58) * 2 ^ 64 ≤ 0 := by norm_num
        linarith
      · rw [div_le_iff₀ (by positivity)]
        have : 1 / (2 : ℝ) ^ 58 * 2 ^ 64 = 64 := by norm_num
        linarith
    · linarith
    · unfold Cert.DirectDecoder.distQ
      rw [if_neg (by omega), Nat.cast_sub (by omega)]
      push_cast; linarith

/-- The cell endpoint of `Math.DirectCellMass` is the endpoint word of this file. -/
theorem cellW_eq (w C i : ℕ) : cellW w C i = endpointWord (distOf C i) (scaledSquareOf w) (scaleOf w) :=
  rfl

/-- Both bounds of `endpoint_core` at cell `i`, with `T = 2^84 · cellDensity`. -/
theorem cell_core (w C i : ℕ) (hw : IsigmaOK w) (hC : C < 2 ^ 64) (hi : i < 36) :
    (1 - (2 : ℝ) ^ (-(4801 : ℝ) / 100)) * (2 ^ 84 *
        DirectLeafMoment.cellDensity ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) (cellOut C i)) - 1 <
      (cellW w C i : ℝ) ∧
    (cellW w C i : ℝ) ≤ (1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100)) * (2 ^ 84 *
        DirectLeafMoment.cellDensity ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) (cellOut C i)) := by
  obtain ⟨hD, hx, -⟩ := cell_dist C i hC hi
  have hcore := endpoint_core w (distOf C i) _ hw (abs_nonneg _) hx hD
  rw [← cellW_eq, sq_abs] at hcore
  have hT : 2 ^ 84 * DirectLeafMoment.cellDensity ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) (cellOut C i) =
      2 ^ 84 * ((w : ℝ) / 2 ^ 64 / Real.sqrt (2 * Real.pi) *
        Real.exp (-(((w : ℝ) / 2 ^ 64) ^ 2 * (((cellOut C i : ℤ) : ℝ) - (C : ℝ) / 2 ^ 64) ^ 2) / 2)) := by
    rfl
  rw [hT]
  have hε := eps_le_weightEps
  have hT0 : (0 : ℝ) ≤ 2 ^ 84 * ((w : ℝ) / 2 ^ 64 / Real.sqrt (2 * Real.pi) *
      Real.exp (-(((w : ℝ) / 2 ^ 64) ^ 2 * (((cellOut C i : ℤ) : ℝ) - (C : ℝ) / 2 ^ 64) ^ 2) / 2)) := by
    positivity
  obtain ⟨h1, h2⟩ := hcore
  constructor
  · have := mul_le_mul_of_nonneg_right (show 1 - (2 : ℝ) ^ (-(4801 : ℝ) / 100) ≤ 1 - 2894 / 10 ^ 18 by
      linarith) hT0
    linarith
  · have := mul_le_mul_of_nonneg_right (show 1 + 2894 / 10 ^ 18 ≤ 1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100) by
      linarith) hT0
    linarith

/-- **The field `approx` of `Cert.DirectMoment.CellMasses`**: for every admitted isigma word
word and center word, every noncentral cell `z` satisfies `CellApprox` with `W = Wz w C z`. -/
theorem wz_cellApprox (deg : Degree) (w C : ℕ) (hw1 : (isigmaBounds deg).1 ≤ w)
    (hw2 : w ≤ (isigmaBounds deg).2) (hC : C < 2 ^ 64) :
    ∀ z ∈ DirectLeafMoment.cells (Cert.DirectMoment.centreInt C),
      DirectLeafMoment.CellApprox ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) z ((Wz w C z : ℝ) / 2 ^ 84) := by
  intro z hz
  have hw := isigmaOK_of_bounds deg w hw1 hw2
  simp only [DirectLeafMoment.cells, DirectLeafMoment.leafSupport, Finset.mem_erase,
    Finset.mem_Icc] at hz
  obtain ⟨h0, h1, h2⟩ := hz
  have hcz : Cert.DirectMoment.centreInt C = centreOf C := rfl
  rw [hcz] at h0 h1 h2
  obtain ⟨hi, hout⟩ := cellIdx_spec C hC z h0 h1 h2
  obtain ⟨c1, c2⟩ := cell_core w C (cellIdx C z) hw hC hi
  rw [hout] at c1 c2
  unfold DirectLeafMoment.CellApprox DirectLeafMoment.weightEps
  have hW : (Wz w C z : ℝ) = (cellW w C (cellIdx C z) : ℝ) := rfl
  rw [hW]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have e : ((1 - (2 : ℝ) ^ (-(4801 : ℝ) / 100)) *
        DirectLeafMoment.cellDensity ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) z - 1 / 2 ^ 84) * 2 ^ 84 =
        (1 - (2 : ℝ) ^ (-(4801 : ℝ) / 100)) *
          (2 ^ 84 * DirectLeafMoment.cellDensity ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) z) - 1 := by
      ring
    rw [e]; exact c1.le
  · rw [div_le_iff₀ (by positivity)]
    have e : (1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100)) *
        DirectLeafMoment.cellDensity ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) z * 2 ^ 84 =
        (1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100)) *
          (2 ^ 84 * DirectLeafMoment.cellDensity ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) z) := by
      ring
    rw [e]; exact c2

/-- **Endpoint fit**: the endpoints of the 36 cells fit in their prefix rows
(`DirectCellMass.EndpointFits`), from the upper bound of `cell_core` and
`Cert.DirectDecoder.capacity`. -/
theorem endpointFits_of_admitted (deg : Degree) (w C : ℕ) (hw1 : (isigmaBounds deg).1 ≤ w)
    (hw2 : w ≤ (isigmaBounds deg).2) (hC : C < 2 ^ 64) : DirectCellMass.EndpointFits deg w C := by
  intro i hi
  have hw := isigmaOK_of_bounds deg w hw1 hw2
  obtain ⟨-, -, hq⟩ := cell_dist C i hC hi
  obtain ⟨-, c2⟩ := cell_core w C i hw hC hi
  have hv1 : ((isigmaBounds deg).1 : ℝ) / 2 ^ 64 ≤ (w : ℝ) / 2 ^ 64 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hw1) (by positivity)
  have hv2 : (w : ℝ) / 2 ^ 64 ≤ ((isigmaBounds deg).2 : ℝ) / 2 ^ 64 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hw2) (by positivity)
  have hcap := Cert.DirectDecoder.capacity deg i hi ((w : ℝ) / 2 ^ 64)
    (|((cellOut C i : ℤ) : ℝ) - (C : ℝ) / 2 ^ 64|) hv1 hv2 hq
  have hm : (1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100)) *
      (2 ^ 84 * DirectLeafMoment.cellDensity ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) (cellOut C i)) =
      2 ^ 84 * Cert.DirectDecoder.cellMass ((w : ℝ) / 2 ^ 64)
        (|((cellOut C i : ℤ) : ℝ) - (C : ℝ) / 2 ^ 64|) := by
    unfold DirectLeafMoment.cellDensity Cert.DirectDecoder.cellMass Math.gaussWeight
    rw [mul_pow, sq_abs]
    ring
  rw [hm] at c2
  have hlt : (cellW w C i : ℝ) < (cellCount deg i : ℝ) * 2 ^ 70 :=
    calc (cellW w C i : ℝ) ≤ _ := c2
      _ < 2 ^ 84 * ((cellCount deg i : ℝ) / 16384) := mul_lt_mul_of_pos_left hcap (by positivity)
      _ = _ := by ring
  exact_mod_cast hlt.le

end Cells

end FalconQ64.Math.DirectEndpoint
