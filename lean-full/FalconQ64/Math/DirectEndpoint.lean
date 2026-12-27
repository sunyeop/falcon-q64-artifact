/-
Appendix C.3. Both samplers use the same Q64 circuit. The final shift
selects a prefix of length 16 or 20 and floors the scaled weight.

The proof uses the paper's degree-eight Taylor polynomial, Laurent
coefficients, absolute errors of the five squarings, and relative
error before the grid. See FullWeightPolynomial and FullWeightAccumulation.
`paper_endpoint` charges the last floor only on the lower side. The
specialization to the 36 cells is used in both divergence proofs.

The older bounds `exponent_close`, `sqIter_rel`, and `endpoint_core`
are retained for compatibility.
-/
import FalconQ64.Spec.DirectCutoff
import FalconQ64.Math.FullWeightAccumulation
import FalconQ64.Math.FullWeightCircuit
import FalconQ64.Math.FullWeightScale
import FalconQ64.Cert.DirectWeight
import FalconQ64.Cert.DirectDecoder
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
  · rw [ite_eq_left h20, ite_eq_left h20]
    have e1 : M * 2 ^ 20 / 2 ^ p = M * 2 ^ (20 - p) := by
      rw [show (2 : ℕ) ^ 20 = 2 ^ (20 - p) * 2 ^ p by rw [← pow_add]; congr 1; omega, ← mul_assoc,
        Nat.mul_div_cancel _ (by positivity)]
    have e2 : M * 2 ^ (20 - p) / 2 ^ 64 = M / 2 ^ (p + 44) := by
      rw [show (2 : ℕ) ^ 64 = 2 ^ (p + 44) * 2 ^ (20 - p) by rw [← pow_add]; congr 1; omega,
        Nat.mul_div_mul_right _ _ (by positivity)]
    rw [e1, ← e2, Nat.div_add_mod]
  · rw [ite_eq_right h20, ite_eq_right h20, mul_zero, zero_add]
    have e1 : M * 2 ^ 20 / 2 ^ p = M / 2 ^ (p - 20) := by
      rw [show (2 : ℕ) ^ p = 2 ^ (p - 20) * 2 ^ 20 by rw [← pow_add]; congr 1; omega,
        Nat.mul_div_mul_right _ _ (by positivity)]
    rw [e1]
    by_cases h84 : p < 84
    · rw [ite_eq_left h84]
      apply Nat.mod_eq_of_lt
      calc M / 2 ^ (p - 20) ≤ M := Nat.div_le_self _ _
        _ < 2 ^ 64 := hM
    · rw [ite_eq_right h84]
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
    _ ≤ z * (1 - k / 2 ^ 64) := mul_le_mul hz.1 le_rfl hk2 ((mul_nonneg ha hX).trans hz.1)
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

/-! ### The exponent and polynomial errors of Appendix C.3 -/

/-- Since 18.5 is representable, an error of less than a unit cannot
put the distance word above the maximum exact distance. -/
theorem distance_le (D : ℕ) (x : ℝ) (hx : x ≤ 37 / 2)
    (hD : |(D : ℝ) / 2 ^ 58 - x| < 1 / 2 ^ 58) :
    (D : ℝ) / 2 ^ 58 ≤ 37 / 2 := by
  have hd : (D : ℝ) < ((37 * 2 ^ 57 + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [hx,(abs_lt.mp hD).2]
  have hn : D ≤ 37 * 2 ^ 57 := Nat.le_of_lt_succ (by exact_mod_cast hd)
  have hr : (D : ℝ) ≤ 37 * 2 ^ 57 := by exact_mod_cast hn
  linarith only [hr]

/-- The distance is a Q58 word. After squaring it, the two high products
are measured in Q52 units. -/
theorem exponent_paper (w D : ℕ) (x : ℝ) (hw : IsigmaOK w) (hx0 : 0 ≤ x) (hx1 : x ≤ 37 / 2)
    (hD : |(D : ℝ) / 2 ^ 58 - x| ≤ 1 / 2 ^ 58) :
    |(highProduct (highProduct D D) (scaledSquareOf w) : ℝ) / 2 ^ 52 -
      ((w : ℝ) / 2 ^ 64) ^ 2 * x ^ 2 / (2 * Real.log 2)| ≤ FullWeight.exponentBudget := by
  have hw' : w < 2 ^ 64 := by have := hw.2; omega
  let X := (D : ℝ) / 2 ^ 58
  let y := (scaledSquareOf w : ℝ) / 2 ^ 64
  let Z := (highProduct D D : ℝ) / 2 ^ 52
  have hY0 : 0 ≤ y := by unfold y; positivity
  have hY1 : y ≤ 4 / 5 := by
    have hw1 := hp_le_right w w hw'
    have hK := hp_le_right (highProduct w w) squareConst (lt_of_le_of_lt hw1 hw')
    have hl : scaledSquareOf w ≤ 13306513097844322492 := hK
    have h : (scaledSquareOf w : ℝ) ≤ 13306513097844322492 := by exact_mod_cast hl
    unfold y
    linarith
  have hd : y * (X + x) ≤ 37 := by
    rcases hD.lt_or_eq with he | he
    · have hX : X ≤ 37 / 2 := distance_le D x hx1 he
      exact (mul_le_of_le_one_left (by unfold X; positivity)
        (show y ≤ 1 by linarith only [hY1])).trans (by linarith only [hx1,hX])
    · -- The weak endpoint hypothesis also permits equality at one unit.
      have hX : X + x ≤ 38 := by unfold X; linarith [(abs_le.mp he.le).2]
      exact (mul_le_mul_of_nonneg_left hX hY0).trans (by linarith only [hY1])
  have hZ : |Z - X ^ 2| ≤ 1 / 2 ^ 52 := by
    unfold Z X
    rw [abs_le]
    constructor <;> linarith only [hp_le D D, hp_gt D D]
  have hf : |(highProduct (highProduct D D) (scaledSquareOf w) : ℝ) / 2 ^ 52 - Z * y| ≤
      1 / 2 ^ 52 := by
    unfold Z y
    rw [abs_le]
    constructor <;> linarith only [hp_le (highProduct D D) (scaledSquareOf w),
      hp_gt (highProduct D D) (scaledSquareOf w)]
  have he := FullWeight.exponent_error x X _ y Z _ hx0 hx1 (by unfold X; positivity)
    hD hY0 (by linarith) hd (FullWeight.square_error w hw').le hZ hf
  rwa [div_mul_eq_mul_div] at he

/-- A coarser version of the exponent estimate. -/
theorem exponent_close (w D : ℕ) (x : ℝ) (hw : IsigmaOK w) (hx0 : 0 ≤ x) (hx1 : x ≤ 37 / 2)
    (hD : |(D : ℝ) / 2 ^ 58 - x| ≤ 1 / 2 ^ 58) :
    |(highProduct (highProduct D D) (scaledSquareOf w) : ℝ) / 2 ^ 52 -
      ((w : ℝ) / 2 ^ 64) ^ 2 * x ^ 2 / (2 * Real.log 2)| ≤ 1 / 2 ^ 50 :=
  (exponent_paper w D x hw hx0 hx1 hD).trans (by norm_num [FullWeight.exponentBudget])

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

/-- Six exact floor constraints shared by the two evaluation estimates. -/
theorem circuit_spec (f : ℕ) (hf : f < 2 ^ 64) :
    ∃ a₁ a₃ a₅ s B A : ℝ,
      FullWeight.Circuit ((f : ℝ) / 2 ^ 64) (polyWord f) a₁ a₃ a₅ s B A := by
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
  set r : ℝ := (f : ℝ) / 2 ^ 64 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]; exact_mod_cast hf
  have hffr : (f : ℝ) * f / 2 ^ 64 = r ^ 2 * 2 ^ 64 := by rw [hr]; ring
  rw [hffr] at hsq1 hsq2
  exact ⟨_, _, _, _, _, _, hr0, hr1, ⟨a1l, a1u⟩, ⟨a3l, a3u⟩, Nat.cast_nonneg _,
    ⟨a5l, a5u⟩, Nat.cast_nonneg _, ⟨hsq2, hsq1⟩, ⟨hB2, hB1⟩, Nat.cast_nonneg _,
    ⟨hA2, hA1⟩, hP⟩

/-- **Evaluation error of the polynomial circuit** (`q0, q2, q4, square, weight` of `endpoint`):
`|weight - 2^64 p(r)| ≤ 3` for `r = fraction/2^64`, and `weight < 2^64` (the two `+` and the three
`-` of the Rust code neither overflow nor underflow). -/
theorem poly_bounds (f : ℕ) (hf : f < 2 ^ 64) :
    |(polyWord f : ℝ) - 2 ^ 64 * weightPoly.polyR ((f : ℝ) / 2 ^ 64)| ≤ 3 ∧
      polyWord f < 2 ^ 64 := by
  obtain ⟨a₁,a₃,a₅,s,B,A,h⟩ := circuit_spec f hf
  have key := poly_real _ _ _ _ _ _ _ h.lo h.hi h.odd₁ h.odd₃ h.pos₃ h.odd₅ h.pos₅
    h.square h.inner h.posB h.outer
  set r : ℝ := (f : ℝ) / 2 ^ 64
  rw [weightPoly_polyR]
  rw [← h.word] at key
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

/-- Apply the separate coefficient and product bounds of Appendix C.3. -/
theorem polynomial_circuit (f : ℕ) (hf : f < 2 ^ 64) :
    |(polyWord f : ℝ) / 2 ^ 64 - FullWeight.P ((f : ℝ) / 2 ^ 64)| < 8 / 2 ^ 64 ∧
    polyWord f < 2 ^ 64 := by
  obtain ⟨_,_,_,_,_,_,h⟩ := circuit_spec f hf
  exact ⟨h.estimate.1, by exact_mod_cast h.estimate.2⟩

/-- Every squaring doubles the previous absolute error at most
and costs one additional Q64 unit. -/
theorem squares_paper (f : ℕ) (hf : f < 2 ^ 64) (n : ℕ) :
    |(sqIter n (polyWord f) : ℝ) / 2 ^ 64 -
      FullWeight.P ((f : ℝ) / 2 ^ 64) ^ ((2 : ℕ) ^ n)| ≤
      ((2 : ℝ) ^ n * 8 + (2 ^ n - 1)) / 2 ^ 64 ∧
    sqIter n (polyWord f) < 2 ^ 64 := by
  have hr : (f : ℝ) / 2 ^ 64 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hf.le
  obtain ⟨hp0,hp1⟩ := FullWeight.polynomial_unit _ (by positivity) hr
  induction n with
  | zero =>
    obtain ⟨h, hw⟩ := polynomial_circuit f hf
    simpa only [pow_zero, pow_one, sqIter, one_mul, sub_self, add_zero] using And.intro h.le hw
  | succ n ih =>
    set m := sqIter n (polyWord f) with hm
    have hm1 : (m : ℝ) / 2 ^ 64 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast ih.2.le
    have hfloor : |(highProduct m m : ℝ) / 2 ^ 64 -
        (m : ℝ) / 2 ^ 64 * ((m : ℝ) / 2 ^ 64)| ≤ 1 / 2 ^ 64 := by
      obtain ⟨h, h'⟩ := hp_unit m m
      rw [abs_le]
      constructor <;> linarith
    have hs := FullWeight.square_step _ _ _ _ _ (by positivity) hm1
      (pow_nonneg hp0 ((2 : ℕ) ^ n)) (pow_le_one₀ hp0 hp1) ih.1 hfloor
    refine ⟨?_, hp_lt m m ih.2 ih.2⟩
    rw [sqIter, pow_succ (2 : ℕ), pow_mul, pow_succ (2 : ℝ) n]
    exact hs.trans (by linarith)

/-- The error budget after the scale product and before applying the
integer part of the exponent. -/
noncomputable def massBudget : ℝ :=
  (1 + FullWeight.polyBudget) ^ 32 - 1 + 600 * (1 / 2 ^ 64)

noncomputable def amplitude (w : ℕ) : ℝ := (w : ℝ) / 2 ^ 64 / Real.sqrt (2 * Real.pi)

theorem amplitude_gt (w : ℕ) (hw : IsigmaOK w) : 22 / 100 < amplitude w := by
  have hh := mul_le_mul (v_bounds w hw).1 g_bounds.1 (by norm_num) (by positivity)
  unfold amplitude
  rw [mul_one_div] at hh
  linarith only [hh]

theorem mass_paper (w y : ℕ) (hw : IsigmaOK w) :
    let r := (fractionOf y : ℝ) / 2 ^ 64
    let E := Real.exp (-(Cert.FullWeight.alpha * r))
    massOf y (scaleOf w) < 2 ^ 64 ∧
    |(massOf y (scaleOf w) : ℝ) / 2 ^ 64 - amplitude w * E ^ 32| ≤
      massBudget * (amplitude w * E ^ 32) := by
  dsimp only
  let f := fractionOf y
  let r := (f : ℝ) / 2 ^ 64
  let p := FullWeight.P r
  let E := Real.exp (-(Cert.FullWeight.alpha * r))
  let q := sqIter 5 (polyWord f)
  have hw' : w < 2 ^ 64 := by have := hw.2; omega
  have hf : f < 2 ^ 64 := (arg_split y).2
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hr1 : r ≤ 1 := by
    unfold r
    rw [div_le_one (by positivity)]; exact_mod_cast hf.le
  have hhalf : 1 / 2 ≤ E ^ 32 := by
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    unfold E
    rw [← h2, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    unfold Cert.FullWeight.alpha
    push_cast
    linarith only [mul_le_of_le_one_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hr1]
  have hs := squares_paper f hf 5
  have hq : q < 2 ^ 64 := hs.2
  have herr : |(q : ℝ) / 2 ^ 64 - p ^ 32| ≤ 287 / 2 ^ 64 :=
    hs.1.trans (by norm_num)
  have hM : massOf y (scaleOf w) = highProduct (scaleOf w) q := rfl
  have hq1 : (q : ℝ) / 2 ^ 64 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hq.le
  have hfloor : |(massOf y (scaleOf w) : ℝ) / 2 ^ 64 -
      (scaleOf w : ℝ) / 2 ^ 64 * ((q : ℝ) / 2 ^ 64)| ≤ 1 / 2 ^ 64 := by
    obtain ⟨h, h'⟩ := hp_unit (scaleOf w) q
    rw [hM, abs_le]
    constructor <;> linarith
  have hw0 := amplitude_gt w hw
  have hprod := FullWeight.final_product _ (amplitude w) _ _ _ (by linarith)
    (by positivity) hq1 hfloor (FullWeight.scale_error w hw').le herr
  refine ⟨?_, FullWeight.mass_error _ _ p E FullWeight.polyBudget hw0
    (FullWeight.polynomial_unit r hr0 hr1).1 (Real.exp_pos _).le
    (by unfold FullWeight.polyBudget; positivity) hhalf
    (FullWeight.polynomial_relative r hr0 hr1) hprod⟩
  rw [hM]
  exact hp_lt _ _ (lt_trans (scale_bounds w hw).2.2 (by norm_num)) hq

/-- Prefix length h controls only the scale of the final quotient.
All calls prior to this quotient are common to the two samplers. -/
def inputPower (w D : ℕ) := highProduct (highProduct D D) (scaledSquareOf w)

noncomputable def beforeFloor (h w D : ℕ) : ℝ :=
  (massOf (inputPower w D) (scaleOf w) : ℝ) * 2 ^ h / 2 ^ (inputPower w D / 2 ^ 52)

noncomputable def scaledDensity (h w : ℕ) (x : ℝ) : ℝ :=
  2 ^ (h + 64) * (amplitude w * Real.exp (-(((w : ℝ) / 2 ^ 64) ^ 2 * x ^ 2) / 2))

theorem density_pos (h w : ℕ) (x : ℝ) (hw : IsigmaOK w) : 0 < scaledDensity h w x := by
  have ha : 0 < amplitude w := lt_trans (by norm_num) (amplitude_gt w hw)
  unfold scaledDensity
  positivity

theorem split_real (y : ℕ) :
    (y : ℝ) / 2 ^ 52 = ((y / 2 ^ 52 : ℕ) : ℝ) + (fractionOf y : ℝ) / 2 ^ 64 := by
  have hs := congrArg (fun n : ℕ => (n : ℝ)) (arg_split y).1
  push_cast at hs
  linarith only [hs]

noncomputable def finalBudget : ℝ :=
  ((1 + FullWeight.polyBudget) ^ 32 + 600 * (1 / 2 ^ 64)) *
    (2 : ℝ) ^ FullWeight.exponentBudget - 1

theorem finalBudget_lt : finalBudget < (2 : ℝ) ^ (-(4832 : ℝ) / 100) :=
  FullWeight.combined_lt

/-- Appendix C.3 up to the last floor, including the error in the
integer and fractional parts of the base-two exponent. -/
theorem estimate_paper (h w D : ℕ) (x : ℝ) (hw : IsigmaOK w)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 37 / 2)
    (hD : |(D : ℝ) / 2 ^ 58 - x| ≤ 1 / 2 ^ 58) :
    |beforeFloor h w D - scaledDensity h w x| ≤ finalBudget * scaledDensity h w x := by
  let y := inputPower w D
  let j := y / 2 ^ 52
  let r := (fractionOf y : ℝ) / 2 ^ 64
  let E := Real.exp (-(Cert.FullWeight.alpha * r))
  let M := (massOf y (scaleOf w) : ℝ) / 2 ^ 64
  let T := scaledDensity h w x
  let S := (2 : ℝ) ^ (h + 64) * Real.exp (-(j * Real.log 2))
  let v := (w : ℝ) / 2 ^ 64
  let Δ := Real.log 2 * (v ^ 2 * x ^ 2 / (2 * Real.log 2) - (y : ℝ) / 2 ^ 52)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : |Δ| ≤ Real.log 2 * FullWeight.exponentBudget := by
    unfold Δ
    rw [abs_mul, abs_of_pos hlog, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (exponent_paper w D x hw hx0 hx1 hD) hlog.le
  have hS0 : 0 ≤ S := by unfold S; positivity
  have hscale : M * S = beforeFloor h w D := by
    change M * S = (massOf y (scaleOf w) : ℝ) * 2 ^ h / 2 ^ j
    unfold M S
    rw [pow_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    ring
  have hlogid : -(Cert.FullWeight.alpha * r) * 32 + -(j * Real.log 2) =
      -(v ^ 2 * x ^ 2) / 2 + Δ := by
    have hy : (y : ℝ) / 2 ^ 52 = j + r := split_real y
    unfold Δ Cert.FullWeight.alpha
    rw [hy]
    field_simp
    ring
  have hid : amplitude w * E ^ 32 * S = T * Real.exp Δ := by
    have hz : E ^ 32 * Real.exp (-(j * Real.log 2)) =
        Real.exp (-(v ^ 2 * x ^ 2) / 2) * Real.exp Δ := by
      unfold E
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      linarith only [hlogid]
    change amplitude w * E ^ 32 * (2 ^ (h + 64) * Real.exp (-(j * Real.log 2))) =
      2 ^ (h + 64) * (amplitude w * Real.exp (-(v ^ 2 * x ^ 2) / 2)) * Real.exp Δ
    calc _ = 2 ^ (h + 64) * amplitude w * (E ^ 32 * Real.exp (-(j * Real.log 2))) := by ring
      _ = _ := by rw [hz]; ring
  have hB : 0 ≤ massBudget := by
    have hp : 0 ≤ FullWeight.polyBudget := by unfold FullWeight.polyBudget; positivity
    have h1 : 1 ≤ (1 + FullWeight.polyBudget) ^ 32 := one_le_pow₀ (by linarith)
    unfold massBudget
    linarith only [h1]
  have ha := FullWeight.assemble M (amplitude w * E ^ 32) S T Δ _ massBudget hS0
    (density_pos _ _ _ hw).le hB (mass_paper w y hw).2 hid he
  have hb : 1 + massBudget = (1 + FullWeight.polyBudget) ^ 32 + 600 * (1 / 2 ^ 64) := by
    unfold massBudget; ring
  rw [hscale, hb] at ha
  exact ha

/-- Relative error on an arbitrary scale before flooring. Both h = 16
and h = 20 use this identical estimate. -/
theorem relative_before_floor (h w D : ℕ) (x : ℝ) (hw : IsigmaOK w)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 37 / 2)
    (hD : |(D : ℝ) / 2 ^ 58 - x| ≤ 1 / 2 ^ 58) :
    |beforeFloor h w D / scaledDensity h w x - 1| < (2 : ℝ) ^ (-(4832 : ℝ) / 100) := by
  have hpos := density_pos h w x hw
  have ht := estimate_paper h w D x hw hx0 hx1 hD
  refine lt_of_le_of_lt ?_ finalBudget_lt
  rw [div_sub_one hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact ht

/-- Recombine the two words returned by the endpoint routine. -/
def gridWord (h w D : ℕ) : ℕ :=
  let cut := endpointAt h D (scaledSquareOf w) (scaleOf w)
  2 ^ 64 * cut.1 + cut.2

theorem grid_floor (h w D : ℕ) (hh : h ≤ 64) (hw : IsigmaOK w) :
    beforeFloor h w D - 1 < (gridWord h w D : ℝ) ∧
      (gridWord h w D : ℝ) ≤ beforeFloor h w D := by
  let y := inputPower w D
  have hg : gridWord h w D = massOf y (scaleOf w) * 2 ^ h / 2 ^ (y / 2 ^ 52) :=
    splitCutoff_word h _ _ hh (mass_paper w y hw).1
  rw [hg]
  have hf := nat_div_bounds (massOf y (scaleOf w) * 2 ^ h) (2 ^ (y / 2 ^ 52)) (by positivity)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hf
  exact hf

/-- Both implemented grids, including the possibility of a zero cutoff. -/
theorem paper_endpoint (h w D : ℕ) (x : ℝ) (hh : h ≤ 64) (hw : IsigmaOK w)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 37 / 2)
    (hD : |(D : ℝ) / 2 ^ 58 - x| ≤ 1 / 2 ^ 58) :
    (1 - (2 : ℝ) ^ (-(4832 : ℝ) / 100)) * scaledDensity h w x - 1 <
        (gridWord h w D : ℝ) ∧
      (gridWord h w D : ℝ) <
        (1 + (2 : ℝ) ^ (-(4832 : ℝ) / 100)) * scaledDensity h w x := by
  have hr := relative_before_floor h w D x hw hx0 hx1 hD
  have hp := density_pos h w x hw
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_lt] at hr
  obtain ⟨hl, hu⟩ := grid_floor h w D hh hw
  constructor <;> linarith only [hr.1, hr.2, hl, hu]

theorem paper_lt_weightEps :
    (2 : ℝ) ^ (-(4832 : ℝ) / 100) < (2 : ℝ) ^ (-(4801 : ℝ) / 100) :=
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

/-- The bound for 84-bit cells, with the grid unit charged only below. -/
theorem endpoint84_of_paper (w D : ℕ) (x ε : ℝ) (hw : IsigmaOK w)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 37 / 2)
    (hD : |(D : ℝ) / 2 ^ 58 - x| ≤ 1 / 2 ^ 58)
    (hε : (2 : ℝ) ^ (-(4832 : ℝ) / 100) ≤ ε) :
    (1 - ε) * (2 ^ 84 * ((w : ℝ) / 2 ^ 64 / Real.sqrt (2 * Real.pi) *
        Real.exp (-(((w : ℝ) / 2 ^ 64) ^ 2 * x ^ 2) / 2))) - 1 <
      (endpointWord D (scaledSquareOf w) (scaleOf w) : ℝ) ∧
    (endpointWord D (scaledSquareOf w) (scaleOf w) : ℝ) ≤
      (1 + ε) * (2 ^ 84 * ((w : ℝ) / 2 ^ 64 / Real.sqrt (2 * Real.pi) *
        Real.exp (-(((w : ℝ) / 2 ^ 64) ^ 2 * x ^ 2) / 2))) := by
  change (1 - ε) * scaledDensity 20 w x - 1 < (gridWord 20 w D : ℝ) ∧
    (gridWord 20 w D : ℝ) ≤ (1 + ε) * scaledDensity 20 w x
  have h := paper_endpoint 20 w D x (by norm_num) hw hx0 hx1 hD
  have h' := mul_le_mul_of_nonneg_right hε (density_pos 20 w x hw).le
  constructor <;> linarith only [h.1,h.2,h']

theorem paper_le_legacy :
    (2 : ℝ) ^ (-(4832 : ℝ) / 100) ≤ 2894 / 10 ^ 18 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (100 : ℕ) ≠ 0)).mp
  have h := Cert.ExpPoly.two_rpow_pow100 4832
  simp only [Nat.cast_ofNat] at h
  rw [h, ← one_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (show ((10 : ℕ) ^ 18) ^ 100 ≤ 2894 ^ 100 * 2 ^ 4832 by decide +kernel)

/-- Earlier endpoint estimate as a corollary of Appendix C.3. -/
theorem endpoint_core (w D : ℕ) (x : ℝ) (hw : IsigmaOK w) (hx0 : 0 ≤ x) (hx1 : x ≤ 37 / 2)
    (hD : |(D : ℝ) / 2 ^ 58 - x| ≤ 1 / 2 ^ 58) :
    (1 - 2894 / 10 ^ 18) * (2 ^ 84 * ((w : ℝ) / 2 ^ 64 / Real.sqrt (2 * Real.pi) *
        Real.exp (-(((w : ℝ) / 2 ^ 64) ^ 2 * x ^ 2) / 2))) - 1 <
      (endpointWord D (scaledSquareOf w) (scaleOf w) : ℝ) ∧
    (endpointWord D (scaledSquareOf w) (scaleOf w) : ℝ) ≤
      (1 + 2894 / 10 ^ 18) * (2 ^ 84 * ((w : ℝ) / 2 ^ 64 / Real.sqrt (2 * Real.pi) *
        Real.exp (-(((w : ℝ) / 2 ^ 64) ^ 2 * x ^ 2) / 2))) :=
  endpoint84_of_paper w D x _ hw hx0 hx1 hD paper_le_legacy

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
  rw [ite_eq_left (by omega)]
  generalize dOf C = d at *
  norm_num at hd ⊢
  omega

theorem distOf_far (C i : ℕ) (hC : C < 2 ^ 64) (hi : i < 36) (hn : i % 2 = 0) :
    distOf C i = (18 - i / 2) * 2 ^ 58 + dOf C / 2 ^ 6 := by
  have hd := (dOf_le C hC).1
  unfold distOf
  rw [ite_eq_right (by omega)]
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
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      push_cast
      rw [show (0 : ℝ) + -1 * (ρ : ℝ) - (dOf C : ℝ) / 2 ^ 64 = -((ρ : ℝ) + (dOf C : ℝ) / 2 ^ 64) by ring,
        abs_neg, abs_of_nonneg (by linarith)]
    · rw [ite_eq_left (by omega), ite_eq_left hn]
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
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      push_cast
      rw [show (1 : ℝ) + 1 * (ρ : ℝ) - (1 - (dOf C : ℝ) / 2 ^ 64) = (ρ : ℝ) + (dOf C : ℝ) / 2 ^ 64 by ring,
        abs_of_nonneg (by linarith)]
    · rw [ite_eq_right (by omega), ite_eq_left hn]
      push_cast
      rw [show (1 : ℝ) + -1 * (ρ : ℝ) - (1 - (dOf C : ℝ) / 2 ^ 64) = -((ρ : ℝ) - (dOf C : ℝ) / 2 ^ 64) by ring,
        abs_neg, abs_of_nonneg (by linarith)]

/-- Distance word of `oneCore` versus the real distance, range, and the decoder's distance bound
(`Cert.DirectDecoder.distQ`, quarters). -/
theorem cell_dist_strict (C i : ℕ) (hC : C < 2 ^ 64) (hi : i < 36) :
    abs ((distOf C i : ℝ) / 2 ^ 58 - |((cellOut C i : ℤ) : ℝ) - (C : ℝ) / 2 ^ 64|) < 1 / 2 ^ 58 ∧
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
  · rw [ite_eq_right (by omega)]
    have hD := distOf_far C i hC hi hn
    have hDR : (distOf C i : ℝ) = ((18 - i / 2 : ℕ) : ℝ) * 2 ^ 58 + ((dOf C / 2 ^ 6 : ℕ) : ℝ) := by
      rw [hD]; push_cast; ring
    have hsplit : (((18 - i / 2 : ℕ) : ℝ) * 2 ^ 58 + ((dOf C / 2 ^ 6 : ℕ) : ℝ)) / 2 ^ 58 -
        (((18 - i / 2 : ℕ) : ℝ) + (dOf C : ℝ) / 2 ^ 64) =
        (((dOf C / 2 ^ 6 : ℕ) : ℝ) * 64 - dOf C) / 2 ^ 64 := by field_simp; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hDR, hsplit, abs_lt]; constructor
      · rw [lt_div_iff₀ (by positivity)]
        have : -(1 / (2 : ℝ) ^ 58) * 2 ^ 64 = -64 := by norm_num
        linarith
      · rw [div_lt_iff₀ (by positivity)]
        have : (0 : ℝ) < 1 / 2 ^ 58 * 2 ^ 64 := by positivity
        linarith
    · linarith
    · unfold Cert.DirectDecoder.distQ
      rw [ite_eq_left hn]
      push_cast; linarith
  · rw [ite_eq_left hn]
    have hD := distOf_near C i hC hi hn
    have hDR : (distOf C i : ℝ) = ((18 - i / 2 : ℕ) : ℝ) * 2 ^ 58 - ((dOf C / 2 ^ 6 : ℕ) : ℝ) := by
      have : (distOf C i : ℝ) + ((dOf C / 2 ^ 6 : ℕ) : ℝ) = ((18 - i / 2 : ℕ) : ℝ) * 2 ^ 58 := by
        exact_mod_cast hD
      linarith
    have hsplit : (((18 - i / 2 : ℕ) : ℝ) * 2 ^ 58 - ((dOf C / 2 ^ 6 : ℕ) : ℝ)) / 2 ^ 58 -
        (((18 - i / 2 : ℕ) : ℝ) - (dOf C : ℝ) / 2 ^ 64) =
        ((dOf C : ℝ) - ((dOf C / 2 ^ 6 : ℕ) : ℝ) * 64) / 2 ^ 64 := by field_simp; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hDR, hsplit, abs_lt]; constructor
      · rw [lt_div_iff₀ (by positivity)]
        have : -(1 / (2 : ℝ) ^ 58) * 2 ^ 64 < 0 := by norm_num
        linarith
      · rw [div_lt_iff₀ (by positivity)]
        have : 1 / (2 : ℝ) ^ 58 * 2 ^ 64 = 64 := by norm_num
        linarith
    · linarith
    · unfold Cert.DirectDecoder.distQ
      rw [ite_eq_right (by omega), Nat.cast_sub (by omega)]
      push_cast; linarith

theorem cell_dist (C i : ℕ) (hC : C < 2 ^ 64) (hi : i < 36) :
    abs ((distOf C i : ℝ) / 2 ^ 58 - |((cellOut C i : ℤ) : ℝ) - (C : ℝ) / 2 ^ 64|) ≤ 1 / 2 ^ 58 ∧
      |((cellOut C i : ℤ) : ℝ) - (C : ℝ) / 2 ^ 64| ≤ 37 / 2 ∧
      (Cert.DirectDecoder.distQ i : ℝ) / 4 ≤ |((cellOut C i : ℤ) : ℝ) - (C : ℝ) / 2 ^ 64| := by
  obtain ⟨h,hx,hl⟩ := cell_dist_strict C i hC hi
  exact ⟨h.le,hx,hl⟩

/-- The cell endpoint of `Math.DirectCellMass` is the endpoint word of this file. -/
theorem cellW_eq (w C i : ℕ) : cellW w C i = endpointWord (distOf C i) (scaledSquareOf w) (scaleOf w) :=
  rfl

/-- Use the Appendix C.3 bound at cell `i`, with `T = 2^84 · cellDensity`. -/
theorem cell_core (w C i : ℕ) (hw : IsigmaOK w) (hC : C < 2 ^ 64) (hi : i < 36) :
    (1 - (2 : ℝ) ^ (-(4801 : ℝ) / 100)) * (2 ^ 84 *
        DirectLeafMoment.cellDensity ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) (cellOut C i)) - 1 <
      (cellW w C i : ℝ) ∧
    (cellW w C i : ℝ) ≤ (1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100)) * (2 ^ 84 *
        DirectLeafMoment.cellDensity ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) (cellOut C i)) := by
  obtain ⟨hD, hx, -⟩ := cell_dist C i hC hi
  have hcore := endpoint84_of_paper w (distOf C i) _ _ hw (abs_nonneg _) hx hD
    paper_lt_weightEps.le
  rw [← cellW_eq, sq_abs] at hcore
  exact hcore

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
