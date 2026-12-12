/-
Certificates for `direct_group.rs::endpoint`. Witness generator (integer mirror of `check`):
`scripts/direct/polycert.py`. The analysis using these facts is `Math/DirectEndpoint.lean`.
Python counterpart: `checks/kernels/samplerzac.py::certify_weight`.

Contents.
1. A polynomial-versus-exponential checker in the *rate* form: for a polynomial
   `p(r) = Σ a_j r^j / 2^coeffExp` and a dyadic rate `λ̂ = rate / 2^rateExp ≤ 1` it bounds
   `|p(r) e^{λ̂ r} - 1|` on `r ∈ [0, 1]` (Chebyshev witness, exact integer residual, Mathlib's
   `Real.exp_bound` tail), with the integer polynomials and the Chebyshev bound of `Cert.ExpPoly`
   and the substitution `x = λ̂ r`, `r = (1+t)/2` built into the integer polynomials.
2. Applied to the six coefficients of the degree-5 polynomial of `endpoint` (`q0, q2, q4`) with
   `λ̂ ≈ ln 2 / 32`, and then transferred to the exact rate `ln 2 / 32` with the `ln 2` enclosure
   of `Math.Ln2`: `|p(r) e^{r ln 2/32} - 1| ≤ 7.072·10^-17` (`weightPoly_exp`).
3. The two constants of `draw_pair`: `K1 = 13306513097844322492 ≈ 2^64/(2 ln 2)` and
   `K2 = 7359186146747302452 ≈ 2^64/√(2π)`.
-/
import FalconQ64.Cert.ExpPoly
import FalconQ64.Math.Ln2
import FalconQ64.Spec.DirectGroup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

namespace FalconQ64.Cert.DirectWeight

open FalconQ64.Cert.ExpPoly

/-! ### 1. The rate-form checker -/

structure RateData where
  /-- `a_j`, constant first; `p(r) = Σ a_j r^j / 2^coeffExp`. -/
  coeffs : List ℤ
  coeffExp : ℕ
  /-- `λ̂ = rate / 2^rateExp`. -/
  rate : ℕ
  rateExp : ℕ
  /-- Degree `n` of the Taylor polynomial of `e^y` (`n + 1` terms). -/
  taylor : ℕ
  /-- Witness: Chebyshev coefficients `≈ cheb_k / 2^chebExp` of `D((1+t)/2)`. -/
  chebExp : ℕ
  chebCoeffs : List ℤ
  /-- Claimed bound `epsNum / epsDen`. -/
  epsNum : ℕ
  epsDen : ℕ

namespace RateData

variable (d : RateData)

/-- `2^{rateExp n} n! (λ̂ r)^m / m!` as integer coefficients of `r^m`, `m ≤ n`. -/
def taylorRate : List ℤ :=
  (List.range (d.taylor + 1)).map fun m =>
    ((d.rate ^ m * 2 ^ (d.rateExp * (d.taylor - m)) * (d.taylor.factorial / m.factorial) : ℕ) : ℤ)

/-- `Den₁ = 2^coeffExp n! 2^{rateExp n}`. -/
def den1 : ℕ := 2 ^ d.coeffExp * d.taylor.factorial * 2 ^ (d.rateExp * d.taylor)

/-- `Den₁ · (p(r) S_n(λ̂ r) - 1)` as an integer polynomial in `r`. -/
def dPoly : List ℤ := padd (pmul d.coeffs d.taylorRate) [-(d.den1 : ℤ)]

def topDeg : ℕ := d.dPoly.length - 1

def den2 : ℕ := d.den1 * 2 ^ d.topDeg

/-- `Q(t) = 2^N · dPoly((1+t)/2)`. -/
def qPoly : List ℤ :=
  (d.dPoly.zipIdx).foldl
    (fun acc z => padd acc (pscale (z.1 * 2 ^ (d.topDeg - z.2)) (onePlusPow z.2))) []

def gPoly : List ℤ :=
  (d.chebCoeffs.zipIdx).foldl (fun acc z => padd acc (pscale z.1 (cheb z.2))) []

def residual : List ℤ :=
  padd (pscale (2 ^ d.chebExp) d.qPoly) (pscale (-(d.den2 : ℤ)) d.gPoly)

def approxNum : ℕ := absSum d.chebCoeffs * d.den2 + absSum d.residual
def approxDen : ℕ := 2 ^ d.chebExp * d.den2

/-- `|p(r)| ≤ Σ |a_j| / 2^coeffExp` on `[0, 1]`. -/
def mNum : ℕ := absSum d.coeffs
def mDen : ℕ := 2 ^ d.coeffExp

/-- Mathlib's tail with `n + 1` terms at `y = λ̂`: `λ̂^{n+1} (n+2) / ((n+1)! (n+1))`. -/
def tailNum : ℕ := d.rate ^ (d.taylor + 1) * (d.taylor + 2)
def tailDen : ℕ := 2 ^ (d.rateExp * (d.taylor + 1)) * (d.taylor + 1).factorial * (d.taylor + 1)

def check : Bool :=
  decide (d.rate ≤ 2 ^ d.rateExp) && decide (0 < d.epsDen) &&
  decide (d.epsDen * (d.approxNum * d.mDen * d.tailDen + d.mNum * d.tailNum * d.approxDen) ≤
    d.epsNum * d.approxDen * d.mDen * d.tailDen)

noncomputable def polyR (r : ℝ) : ℝ := evalR d.coeffs r / 2 ^ d.coeffExp

noncomputable def lam : ℝ := (d.rate : ℝ) / 2 ^ d.rateExp

theorem taylorRate_eval (r : ℝ) :
    evalR d.taylorRate r = (2 : ℝ) ^ (d.rateExp * d.taylor) * d.taylor.factorial *
      ∑ m ∈ Finset.range (d.taylor + 1), (d.lam * r) ^ m / m.factorial := by
  rw [taylorRate, evalR_range_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ d.taylor := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hdiv : ((d.taylor.factorial / m.factorial : ℕ) : ℝ) * m.factorial = d.taylor.factorial := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hmn)
  have h2 : (2 : ℝ) ^ (d.rateExp * d.taylor) =
      2 ^ (d.rateExp * (d.taylor - m)) * 2 ^ (d.rateExp * m) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hmn]
  have h2m : (0 : ℝ) < 2 ^ (d.rateExp * m) := by positivity
  rw [Int.cast_natCast, lam, h2, ← hdiv]
  push_cast
  rw [mul_pow, div_pow, ← pow_mul]
  field_simp

theorem dPoly_eval (r : ℝ) :
    evalR d.dPoly r = (d.den1 : ℝ) *
      (d.polyR r * ∑ m ∈ Finset.range (d.taylor + 1), (d.lam * r) ^ m / m.factorial - 1) := by
  rw [dPoly, evalR_padd, evalR_pmul, taylorRate_eval, polyR, den1]
  simp only [evalR_cons, evalR_nil]
  push_cast
  field_simp
  ring

theorem qPoly_eval (t : ℝ) :
    evalR d.qPoly t = (2 : ℝ) ^ d.topDeg * evalR d.dPoly ((1 + t) / 2) := by
  rw [qPoly, evalR_foldl_padd, evalR_nil, zero_add]
  have := sum_zipIdx_scaled d.dPoly 0 d.topDeg 1 (1 + t) (by unfold topDeg; omega)
  simp only [pow_zero, one_mul, pow_one, Nat.one_mul] at this
  rw [← this]
  congr 1
  apply List.map_congr_left
  intro z _
  rw [evalR_pscale, evalR_onePlusPow]
  push_cast
  ring

theorem gPoly_bound (t : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    |evalR d.gPoly t| ≤ (absSum d.chebCoeffs : ℝ) := by
  rw [gPoly, evalR_foldl_padd, evalR_nil, zero_add, ← sum_zipIdx_abs d.chebCoeffs 0]
  refine (sum_abs_le _ _).trans (le_of_eq_of_le rfl ?_)
  apply List.sum_le_sum
  intro z _
  rw [evalR_pscale, abs_mul]
  have := cheb_bound z.2 t h1 h2
  have h0 : 0 ≤ |(z.1 : ℝ)| := abs_nonneg _
  nlinarith

/-- Soundness: a passing certificate bounds `|p(r) e^{λ̂ r} - 1|` on `[0, 1]`. -/
theorem check_sound (h : d.check = true) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |d.polyR r * Real.exp (d.lam * r) - 1| ≤ (d.epsNum : ℝ) / d.epsDen := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hrate, heps⟩, hineq⟩ := h
  have h2e : (0 : ℝ) < 2 ^ d.rateExp := by positivity
  have hlam0 : 0 ≤ d.lam := by rw [lam]; positivity
  have hlam1 : d.lam ≤ 1 := by
    rw [lam, div_le_one h2e]; exact_mod_cast hrate
  set x : ℝ := d.lam * r with hx
  have hx0 : 0 ≤ x := mul_nonneg hlam0 hr0
  have hxl : x ≤ d.lam := by
    rw [hx]; exact mul_le_of_le_one_right hlam0 hr1
  set t : ℝ := 2 * r - 1 with ht
  have ht1 : -1 ≤ t := by rw [ht]; linarith
  have ht2 : t ≤ 1 := by rw [ht]; linarith
  have hrt : (1 + t) / 2 = r := by rw [ht]; ring
  set S := ∑ m ∈ Finset.range (d.taylor + 1), x ^ m / m.factorial with hS
  have hden1pos : (0 : ℝ) < d.den1 := by rw [den1]; push_cast; positivity
  have hden2 : (d.den2 : ℝ) = d.den1 * 2 ^ d.topDeg := by rw [den2]; push_cast; ring
  have hden2pos : (0 : ℝ) < d.den2 := by rw [hden2]; positivity
  have hQ : evalR d.qPoly t = (d.den2 : ℝ) * (d.polyR r * S - 1) := by
    rw [qPoly_eval, hrt, dPoly_eval, hden2]; ring
  have hres : evalR d.residual t =
      2 ^ d.chebExp * evalR d.qPoly t - d.den2 * evalR d.gPoly t := by
    rw [residual, evalR_padd, evalR_pscale, evalR_pscale]; push_cast; ring
  have h2K : (0 : ℝ) < 2 ^ d.chebExp := by positivity
  have hD : d.polyR r * S - 1 =
      evalR d.gPoly t / 2 ^ d.chebExp + evalR d.residual t / (2 ^ d.chebExp * d.den2) := by
    rw [hres, hQ]; field_simp; ring
  have hA : |d.polyR r * S - 1| ≤ (d.approxNum : ℝ) / d.approxDen := by
    rw [hD, approxNum, approxDen]
    have g := d.gPoly_bound t ht1 ht2
    have rr := evalR_abs_le d.residual t (abs_le.mpr ⟨ht1, ht2⟩)
    push_cast
    calc _ ≤ |evalR d.gPoly t / 2 ^ d.chebExp| +
          |evalR d.residual t / (2 ^ d.chebExp * d.den2)| := abs_add_le _ _
      _ ≤ (absSum d.chebCoeffs : ℝ) / 2 ^ d.chebExp +
          (absSum d.residual : ℝ) / (2 ^ d.chebExp * d.den2) := by
          rw [abs_div, abs_div, abs_of_pos h2K,
            abs_of_pos (show (0 : ℝ) < 2 ^ d.chebExp * d.den2 by positivity)]
          gcongr
      _ = _ := by field_simp
  have hM : |d.polyR r| ≤ (d.mNum : ℝ) / d.mDen := by
    have := evalR_abs_le d.coeffs r (by rw [abs_of_nonneg hr0]; exact hr1)
    rw [polyR, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ d.coeffExp by positivity), mNum, mDen]
    push_cast
    exact div_le_div_of_nonneg_right this (by positivity)
  have hxle1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have hT := Real.exp_bound hxle1 (n := d.taylor + 1) (Nat.succ_pos d.taylor)
  have hT' : |Real.exp x - S| ≤ (d.tailNum : ℝ) / d.tailDen := by
    refine hT.trans ?_
    rw [abs_of_nonneg hx0]
    have hxR : x ^ (d.taylor + 1) ≤ d.lam ^ (d.taylor + 1) := pow_le_pow_left₀ hx0 hxl _
    have hR : d.lam ^ (d.taylor + 1) =
        (d.rate : ℝ) ^ (d.taylor + 1) / 2 ^ (d.rateExp * (d.taylor + 1)) := by
      rw [lam, div_pow, ← pow_mul]
    calc x ^ (d.taylor + 1) * ((((d.taylor + 1).succ : ℕ) : ℝ) /
          ((d.taylor + 1).factorial * ((d.taylor + 1 : ℕ) : ℝ)))
        ≤ d.lam ^ (d.taylor + 1) * ((((d.taylor + 1).succ : ℕ) : ℝ) /
          ((d.taylor + 1).factorial * ((d.taylor + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = _ := by
          rw [hR, tailNum, tailDen]; push_cast; field_simp; ring
  have hsplit : d.polyR r * Real.exp x - 1 = (d.polyR r * S - 1) + d.polyR r * (Real.exp x - S) := by
    ring
  have hbound : |d.polyR r * Real.exp x - 1| ≤
      (d.approxNum : ℝ) / d.approxDen + (d.mNum : ℝ) / d.mDen * ((d.tailNum : ℝ) / d.tailDen) := by
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add hA ?_)
    rw [abs_mul]
    exact mul_le_mul hM hT' (abs_nonneg _) (le_trans (abs_nonneg _) hM)
  refine hbound.trans ?_
  have hAD : (0 : ℝ) < d.approxDen := by rw [approxDen]; push_cast; positivity
  have hMD : (0 : ℝ) < d.mDen := by rw [mDen]; push_cast; positivity
  have hTD : (0 : ℝ) < d.tailDen := by rw [tailDen]; push_cast; positivity
  have hED : (0 : ℝ) < d.epsDen := by exact_mod_cast heps
  have hineqR : (d.epsDen : ℝ) * ((d.approxNum : ℝ) * d.mDen * d.tailDen +
      (d.mNum : ℝ) * d.tailNum * d.approxDen) ≤ (d.epsNum : ℝ) * d.approxDen * d.mDen * d.tailDen := by
    exact_mod_cast hineq
  have key : (d.approxNum : ℝ) / d.approxDen + (d.mNum : ℝ) / d.mDen * ((d.tailNum : ℝ) / d.tailDen)
      = ((d.approxNum : ℝ) * d.mDen * d.tailDen + (d.mNum : ℝ) * d.tailNum * d.approxDen) /
        ((d.approxDen : ℝ) * d.mDen * d.tailDen) := by
    field_simp
  rw [key, div_le_div_iff₀ (by positivity) hED]
  linarith [hineqR]

end RateData

/-! ### 2. The degree-5 polynomial of `endpoint` -/

/-- `p(r) = (C0 - C1 r + C2 r² - C3 r³ + C4 r⁴ - C5 r⁵) / 2^64` against `e^{-λ̂ r}` with
`λ̂ = round(2^72 ln 2 / 32) / 2^72`, Taylor degree 9, 15 Chebyshev coefficients at scale `2^110`;
certified `70710 / 10^21` (exact value of the certified sum `7.070947·10^-17 = 2^-53.6509`; sampled
sup `7.00548·10^-17`). -/
def weightPoly : RateData where
  coeffs := [18446744073709550324, -399572145162490215, 4327536027821671, -31246030782652,
    169195038448, -725120990]
  coeffExp := 64
  rate := 102290469161621245278
  rateExp := 72
  taylor := 9
  chebExp := 110
  chebCoeffs := [5819997437235, -6995769997486, -2812223323099, 783257591341, -469763883716,
    422099599195527, -90924108865506752, -422038743533598, -999881651744, -1604608743, -1968622,
    -1853, -2, 0, 0]
  epsNum := 70710
  epsDen := 10 ^ 21

theorem weightPoly_check : weightPoly.check = true := by
  decide +kernel

theorem weightPoly_polyR (r : ℝ) : weightPoly.polyR r =
    ((18446744073709550324 : ℝ) - 399572145162490215 * r + 4327536027821671 * r ^ 2 -
      31246030782652 * r ^ 3 + 169195038448 * r ^ 4 - 725120990 * r ^ 5) / 2 ^ 64 := by
  simp only [RateData.polyR, weightPoly, evalR_cons, evalR_nil]
  push_cast
  ring

/-- `λ̂` is within `2^-72` of `ln 2 / 32` (enclosure of `Math.Ln2`, width `2^-85`). -/
def rateCheck : Bool :=
  decide ((102290469161621245278 : ℚ) / 2 ^ 72 - Math.ln2Lo / 32 ≤ 1 / 2 ^ 72) &&
    decide (Math.ln2Hi / 32 - (102290469161621245278 : ℚ) / 2 ^ 72 ≤ 1 / 2 ^ 72)

theorem rateCheck_eq : rateCheck = true := by
  decide +kernel

theorem weightPoly_lam_close : |weightPoly.lam - Real.log 2 / 32| ≤ 1 / 2 ^ 72 := by
  have h := rateCheck_eq
  simp only [rateCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h1' h2'
  obtain ⟨e1, e2⟩ := Math.log_two_enclosure
  have hl : weightPoly.lam = (102290469161621245278 : ℝ) / 2 ^ 72 := by
    simp [RateData.lam, weightPoly]
  rw [hl, abs_le]
  constructor <;> linarith

/-- **The polynomial against the exact exponential**: for `r ∈ [0, 1]`,
`|p(r) e^{r ln 2 / 32} - 1| ≤ 7072 / 10^20 (< 2^-53.65)`. -/
theorem weightPoly_exp (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |weightPoly.polyR r * Real.exp (r * Real.log 2 / 32) - 1| ≤ 7072 / 10 ^ 20 := by
  have hc := weightPoly.check_sound weightPoly_check r hr0 hr1
  have hcv : ((weightPoly.epsNum : ℝ) / weightPoly.epsDen) = 70710 / 10 ^ 21 := by
    norm_num [weightPoly]
  rw [hcv] at hc
  set δ : ℝ := (Real.log 2 / 32 - weightPoly.lam) * r with hδ
  have hδ1 : |δ| ≤ 1 / 2 ^ 72 := by
    rw [hδ, abs_mul, abs_sub_comm, abs_of_nonneg hr0]
    calc |weightPoly.lam - Real.log 2 / 32| * r ≤ 1 / 2 ^ 72 * 1 :=
          mul_le_mul weightPoly_lam_close hr1 hr0 (by positivity)
      _ = _ := by ring
  have he : |Real.exp δ - 1| ≤ 2 / 2 ^ 72 := by
    have := Real.abs_exp_sub_one_le (x := δ) (by linarith [hδ1, show (1 : ℝ) / 2 ^ 72 ≤ 1 by norm_num])
    linarith
  have hsplit : weightPoly.polyR r * Real.exp (r * Real.log 2 / 32) - 1 =
      (weightPoly.polyR r * Real.exp (weightPoly.lam * r) - 1) * Real.exp δ + (Real.exp δ - 1) := by
    have : Real.exp (r * Real.log 2 / 32) = Real.exp (weightPoly.lam * r) * Real.exp δ := by
      rw [← Real.exp_add]; congr 1; rw [hδ]; ring
    rw [this]; ring
  rw [hsplit]
  have hexp : |Real.exp δ| ≤ 1 + 2 / 2 ^ 72 := by
    rw [abs_of_pos (Real.exp_pos _)]
    linarith [(abs_le.mp he).2]
  calc _ ≤ |weightPoly.polyR r * Real.exp (weightPoly.lam * r) - 1| * |Real.exp δ| +
        |Real.exp δ - 1| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 70710 / 10 ^ 21 * (1 + 2 / 2 ^ 72) + 2 / 2 ^ 72 := by
        gcongr
    _ ≤ _ := by norm_num

/-! ### 3. The constants of `draw_pair` -/

/-- `K1 = 13306513097844322492`: `|K1 · 2 ln 2 / 2^64 - 1| ≤ 2^-64`. -/
def squareConstCheck : Bool :=
  decide (1 - 1 / 2 ^ 64 ≤ (13306513097844322492 : ℚ) * 2 * Math.ln2Lo / 2 ^ 64) &&
    decide ((13306513097844322492 : ℚ) * 2 * Math.ln2Hi / 2 ^ 64 ≤ 1 + 1 / 2 ^ 64)

theorem squareConstCheck_eq : squareConstCheck = true := by
  decide +kernel

theorem squareConst_close :
    1 - 1 / 2 ^ 64 ≤ (13306513097844322492 : ℝ) / 2 ^ 64 * (2 * Real.log 2) ∧
      (13306513097844322492 : ℝ) / 2 ^ 64 * (2 * Real.log 2) ≤ 1 + 1 / 2 ^ 64 := by
  have h := squareConstCheck_eq
  simp only [squareConstCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h1' h2'
  obtain ⟨e1, e2⟩ := Math.log_two_enclosure
  constructor
  · have : (13306513097844322492 : ℝ) * 2 * Math.ln2Lo / 2 ^ 64 ≤
        (13306513097844322492 : ℝ) / 2 ^ 64 * (2 * Real.log 2) := by
      rw [show (13306513097844322492 : ℝ) / 2 ^ 64 * (2 * Real.log 2) =
        13306513097844322492 * 2 * Real.log 2 / 2 ^ 64 by ring]
      gcongr
    linarith
  · have : (13306513097844322492 : ℝ) / 2 ^ 64 * (2 * Real.log 2) ≤
        (13306513097844322492 : ℝ) * 2 * Math.ln2Hi / 2 ^ 64 := by
      rw [show (13306513097844322492 : ℝ) / 2 ^ 64 * (2 * Real.log 2) =
        13306513097844322492 * 2 * Real.log 2 / 2 ^ 64 by ring]
      gcongr
    linarith

/-- `K2 = 7359186146747302452`: `(1 - 2^-64)/√(2π) ≤ K2 / 2^64 ≤ 1/√(2π)` (Mathlib's 20-digit `π`). -/
theorem scaleConst_close :
    (1 - 1 / 2 ^ 64) / Real.sqrt (2 * Real.pi) ≤ (7359186146747302452 : ℝ) / 2 ^ 64 ∧
      (7359186146747302452 : ℝ) / 2 ^ 64 ≤ 1 / Real.sqrt (2 * Real.pi) := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hs0 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  set s := Real.sqrt (2 * Real.pi)
  set k : ℝ := (7359186146747302452 : ℝ) / 2 ^ 64 with hk
  have hk0 : 0 ≤ k := by positivity
  have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
  constructor
  · rw [div_le_iff₀ hs0]
    have h : (1 - 1 / 2 ^ 64 : ℝ) ^ 2 ≤ (k * s) ^ 2 := by
      rw [mul_pow, hs2]
      have hm := mul_le_mul_of_nonneg_left hp1.le hk2
      have hnum : (1 - 1 / 2 ^ 64 : ℝ) ^ 2 ≤ k ^ 2 * (2 * 3.14159265358979323846) := by
        rw [hk]; norm_num
      nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp h
  · rw [le_div_iff₀ hs0]
    have h : (k * s) ^ 2 ≤ 1 ^ 2 := by
      rw [one_pow, mul_pow, hs2]
      have hm := mul_le_mul_of_nonneg_left hp2.le hk2
      have hnum : k ^ 2 * (2 * 3.14159265358979323847) ≤ (1 : ℝ) := by
        rw [hk]; norm_num
      calc k ^ 2 * (2 * Real.pi) = 2 * (k ^ 2 * Real.pi) := by ring
        _ ≤ 2 * (k ^ 2 * 3.14159265358979323847) := by gcongr
        _ = k ^ 2 * (2 * 3.14159265358979323847) := by ring
        _ ≤ 1 := hnum
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)).mp h

end FalconQ64.Cert.DirectWeight
