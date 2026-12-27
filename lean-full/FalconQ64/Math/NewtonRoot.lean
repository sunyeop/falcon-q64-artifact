/-
Error of the root division by the normalized Newton reciprocal (`Spec.Spectrum.newtonPrepare`,
`Spec.Spectrum.newtonRoundRoot`).

Rust: `preparation/strict_spectrum.rs` (`root_reciprocal`, `round_root`).
Paper: Appendix B.1 (the root division), used in Appendix A.3.

With `u = 2^-64`, `t = ⌊a′/2^e⌋_u ∈ [1/2, 1)` and `|1 − t x_k| ≤ d_k`, the seed gives
`d_0 ≤ 1/17 + 2u`, each step `d ← d² + (2 + d) u/2`, so `d_5 < 2u`. For a component
`q′ = B′_c / a′`, `|root − q′| ≤ (d_5 + u x_max)|q′| + u x_max + u/2 ≤ 5u |q′| + 3u`
(`newton_root_err`).
-/
import FalconQ64.Spec.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.DivMod

open FalconQ64.Spec.Spectrum

namespace FalconQ64.Math.NewtonRoot

/-- `u = 2^-64`. -/
noncomputable def uN : ℝ := 1 / 2 ^ 64

theorem uN_pos : 0 < uN := by unfold uN; positivity

theorem uN_le : uN ≤ 1 / 2 ^ 60 := by unfold uN; norm_num

/-- `roundWord z` is `z / 2^64` up to `1/2`. -/
theorem roundWord_err (z : ℤ) : |(roundWord z : ℝ) - z / 2 ^ 64| ≤ 1 / 2 := by
  unfold roundWord
  have h1 := Int.ediv_mul_le (z + 2 ^ 63) (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
  have h2 := Int.lt_ediv_add_one_mul_self (z + 2 ^ 63) (by norm_num : (0 : ℤ) < 2 ^ 64)
  set q := (z + 2 ^ 63) / 2 ^ 64
  have h1' : (q : ℝ) * 2 ^ 64 ≤ z + 2 ^ 63 := by exact_mod_cast h1
  have h2' : (z : ℝ) + 2 ^ 63 < (q + 1) * 2 ^ 64 := by exact_mod_cast h2
  have e : (q : ℝ) - z / 2 ^ 64 = (q * 2 ^ 64 - z) / 2 ^ 64 := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity), abs_le]
  constructor <;> nlinarith

/-- The rounding of a product of two Q64 words on the real scale: `|R/2^64 − z/2^128| ≤ u/2`. -/
theorem roundWord_err_u (z : ℤ) : |(roundWord z : ℝ) / 2 ^ 64 - z / 2 ^ 64 / 2 ^ 64| ≤ uN / 2 := by
  have h := roundWord_err z
  have e : (roundWord z : ℝ) / 2 ^ 64 - z / 2 ^ 64 / 2 ^ 64 = ((roundWord z : ℝ) - z / 2 ^ 64) / 2 ^ 64 := by
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
  unfold uN
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 1 / 2 := h
    _ = _ := by field_simp

/-! ### Normalization -/

theorem shift_facts (D : ℕ) (h1 : 16 * 2 ^ 64 < D) (h2 : D < 2 ^ 88) :
    let e := Nat.log2 (D / 2 ^ 64) + 1
    5 ≤ e ∧ e ≤ 24 ∧ 2 ^ 63 ≤ D / 2 ^ e ∧ D / 2 ^ e < 2 ^ 64 := by
  intro e
  set m := D / 2 ^ 64 with hm
  have hm1 : 16 ≤ m := by rw [hm, Nat.le_div_iff_mul_le (by positivity)]; omega
  have hm2 : m < 2 ^ 24 := by
    rw [hm, Nat.div_lt_iff_lt_mul (by positivity)]
    calc D < 2 ^ 88 := h2
      _ = 2 ^ 24 * 2 ^ 64 := by norm_num
  have hm0 : m ≠ 0 := by omega
  have hl1 : 2 ^ m.log2 ≤ m := Nat.log2_self_le hm0
  have hl2 : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  have hL1 : m.log2 < 24 := by
    by_contra h; push Not at h
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h
    omega
  have hL2 : 4 ≤ m.log2 := by
    by_contra h; push Not at h
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show m.log2 + 1 ≤ 4 by omega)
    omega
  have hD1 : m * 2 ^ 64 ≤ D := Nat.div_mul_le_self D _
  have hD2 : D < (m + 1) * 2 ^ 64 := by
    have := Nat.div_add_mod D (2 ^ 64)
    have := Nat.mod_lt D (show 0 < 2 ^ 64 by positivity)
    rw [← hm] at *
    nlinarith
  show 5 ≤ m.log2 + 1 ∧ m.log2 + 1 ≤ 24 ∧ 2 ^ 63 ≤ D / 2 ^ (m.log2 + 1) ∧ D / 2 ^ (m.log2 + 1) < 2 ^ 64
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le (by positivity)]
    have : 2 ^ 63 * 2 ^ (m.log2 + 1) = 2 ^ m.log2 * 2 ^ 64 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this]
    exact le_trans (Nat.mul_le_mul_right _ hl1) hD1
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2 ^ 64 * 2 ^ (m.log2 + 1) = 2 ^ (m.log2 + 1) * 2 ^ 64 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this]
    exact lt_of_lt_of_le hD2 (Nat.mul_le_mul_right _ hl2)

/-! ### The Newton iteration -/

theorem seed_real (t k32 k48 r uu : ℝ) (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) (hk32 : |k32 - 32 / 17| ≤ uu / 2)
    (hk48 : |k48 - 48 / 17| ≤ uu / 2) (hr : |r| ≤ uu / 2) (hu0 : 0 ≤ uu) (_hu : uu ≤ 1 / 1000) :
    |1 - t * (k48 - (k32 * t + r))| ≤ 1 / 17 + 2 * uu := by
  set a := k48 - 48 / 17
  set b := k32 - 32 / 17
  have ht0 : 0 ≤ t := by linarith
  have q1 : 1 - 48 / 17 * t + 32 / 17 * t ^ 2 ≤ 1 / 17 := by nlinarith
  have q2 : -(1 / 17) ≤ 1 - 48 / 17 * t + 32 / 17 * t ^ 2 := by nlinarith [sq_nonneg (t - 3 / 4)]
  have ha : |t * a| ≤ uu / 2 := by
    rw [abs_mul, abs_of_nonneg ht0]; exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht2) hk48
  have hb : |t ^ 2 * b| ≤ uu / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)) hk32
  have hr' : |t * r| ≤ uu / 2 := by
    rw [abs_mul, abs_of_nonneg ht0]; exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht2) hr
  have e : 1 - t * (k48 - (k32 * t + r)) =
      (1 - 48 / 17 * t + 32 / 17 * t ^ 2) - t * a + t ^ 2 * b + t * r := by
    simp only [a, b]; ring
  rw [e, abs_le]
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨r1, r2⟩ := abs_le.1 hr'
  constructor <;> linarith

theorem step_real (x t r1 r2 uu : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h1 : |r1| ≤ uu / 2) (h2 : |r2| ≤ uu / 2) :
    |1 - t * (x + (1 - (x * t + r1)) * x + r2)| ≤ |1 - t * x| ^ 2 + (2 + |1 - t * x|) * uu / 2 := by
  set d := 1 - t * x
  have e : 1 - t * (x + (1 - (x * t + r1)) * x + r2) = d ^ 2 + (1 - d) * r1 - t * r2 := by
    simp only [d]; ring
  rw [e]
  have k1 : |(1 - d) * r1| ≤ (1 + |d|) * (uu / 2) := by
    rw [abs_mul]
    exact mul_le_mul (le_trans (abs_sub _ _) (by rw [abs_one])) h1 (abs_nonneg _) (by positivity)
  have k2 : |t * r2| ≤ uu / 2 := by
    rw [abs_mul, abs_of_nonneg ht0]; exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht1) h2
  have k3 : |d ^ 2| = |d| ^ 2 := by rw [abs_pow]
  calc |d ^ 2 + (1 - d) * r1 - t * r2| ≤ |d ^ 2| + |(1 - d) * r1| + |t * r2| := by
        have := abs_sub (d ^ 2 + (1 - d) * r1) (t * r2)
        have := abs_add_le (d ^ 2) ((1 - d) * r1)
        linarith
    _ ≤ |d| ^ 2 + (1 + |d|) * (uu / 2) + uu / 2 := by rw [k3]; linarith
    _ = _ := by ring

theorem step_word (T X : ℤ) (ht0 : 0 ≤ (T : ℝ) / 2 ^ 64) (ht1 : (T : ℝ) / 2 ^ 64 ≤ 1) :
    |1 - (T : ℝ) / 2 ^ 64 * ((newtonStep T X : ℝ) / 2 ^ 64)| ≤
      |1 - (T : ℝ) / 2 ^ 64 * ((X : ℝ) / 2 ^ 64)| ^ 2 +
        (2 + |1 - (T : ℝ) / 2 ^ 64 * ((X : ℝ) / 2 ^ 64)|) * uN / 2 := by
  set t : ℝ := (T : ℝ) / 2 ^ 64
  set x : ℝ := (X : ℝ) / 2 ^ 64
  set Y := roundWord (X * T)
  set Z := roundWord ((2 ^ 64 - Y) * X)
  have hY := roundWord_err_u (X * T)
  have hZ := roundWord_err_u ((2 ^ 64 - Y) * X)
  have eY : ((X * T : ℤ) : ℝ) / 2 ^ 64 / 2 ^ 64 = x * t := by simp only [x, t]; push_cast; ring
  have eZ : (((2 ^ 64 - Y) * X : ℤ) : ℝ) / 2 ^ 64 / 2 ^ 64 = (1 - (Y : ℝ) / 2 ^ 64) * x := by
    simp only [x]; push_cast; ring
  rw [eY] at hY
  rw [eZ] at hZ
  have eS : (newtonStep T X : ℝ) / 2 ^ 64 =
      x + (1 - (x * t + ((Y : ℝ) / 2 ^ 64 - x * t))) * x + ((Z : ℝ) / 2 ^ 64 - (1 - (Y : ℝ) / 2 ^ 64) * x) := by
    rw [show newtonStep T X = X + Z from rfl]; simp only [x]; push_cast; ring
  rw [eS]
  exact step_real x t _ _ uN ht0 ht1 hY hZ

theorem newtonK32_eq : newtonK32 = 34723282962276803042 := by unfold newtonK32; norm_num

theorem newtonK48_eq : newtonK48 = 52084924443415204563 := by unfold newtonK48; norm_num

theorem seed_word (T : ℤ) (h1 : 2 ^ 63 ≤ T) (h2 : T < 2 ^ 64) :
    |1 - (T : ℝ) / 2 ^ 64 * ((newtonSeed T : ℝ) / 2 ^ 64)| ≤ 1 / 17 + 2 * uN := by
  have hT1 : (2 : ℝ) ^ 63 ≤ T := by exact_mod_cast h1
  have hT2 : (T : ℝ) < 2 ^ 64 := by exact_mod_cast h2
  have ht1 : 1 / 2 ≤ (T : ℝ) / 2 ^ 64 := by rw [le_div_iff₀ (by positivity)]; linarith
  have ht2 : (T : ℝ) / 2 ^ 64 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hR := roundWord_err_u (newtonK32 * T)
  have eR : ((newtonK32 * T : ℤ) : ℝ) / 2 ^ 64 / 2 ^ 64 = (newtonK32 : ℝ) / 2 ^ 64 * ((T : ℝ) / 2 ^ 64) := by
    push_cast; ring
  rw [eR] at hR
  have e : (newtonSeed T : ℝ) / 2 ^ 64 = (newtonK48 : ℝ) / 2 ^ 64 -
      ((newtonK32 : ℝ) / 2 ^ 64 * ((T : ℝ) / 2 ^ 64) +
        ((roundWord (newtonK32 * T) : ℝ) / 2 ^ 64 - (newtonK32 : ℝ) / 2 ^ 64 * ((T : ℝ) / 2 ^ 64))) := by
    unfold newtonSeed; push_cast; ring
  rw [e]
  have k32 : |(newtonK32 : ℝ) / 2 ^ 64 - 32 / 17| ≤ uN / 2 := by
    rw [newtonK32_eq]; unfold uN; rw [abs_le]; constructor <;> norm_num
  have k48 : |(newtonK48 : ℝ) / 2 ^ 64 - 48 / 17| ≤ uN / 2 := by
    rw [newtonK48_eq]; unfold uN; rw [abs_le]; constructor <;> norm_num
  exact seed_real _ _ _ _ uN ht1 ht2 k32 k48 hR uN_pos.le (by unfold uN; norm_num)

/-- The bound `d_k` on `|1 − t x_k|`. -/
noncomputable def dBound : ℕ → ℝ
  | 0 => 1 / 17 + 2 * uN
  | k + 1 => dBound k ^ 2 + (2 + dBound k) * uN / 2

/-- The strict five-step bound in Appendix B.1. -/
theorem dBound_five_lt : dBound 5 < 2 * uN := by
  simp only [dBound]; unfold uN; norm_num

theorem dBound_five : dBound 5 ≤ 2 * uN := dBound_five_lt.le

theorem iterate_word (T : ℤ) (h1 : 2 ^ 63 ≤ T) (h2 : T < 2 ^ 64) (k : ℕ) :
    |1 - (T : ℝ) / 2 ^ 64 * ((((newtonStep T)^[k] (newtonSeed T) : ℤ) : ℝ) / 2 ^ 64)| ≤ dBound k := by
  have hT1 : (2 : ℝ) ^ 63 ≤ T := by exact_mod_cast h1
  have hT2 : (T : ℝ) < 2 ^ 64 := by exact_mod_cast h2
  have ht0 : 0 ≤ (T : ℝ) / 2 ^ 64 := by positivity
  have ht2 : (T : ℝ) / 2 ^ 64 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  induction k with
  | zero => simp only [Function.iterate_zero, id_eq, dBound]; exact seed_word T h1 h2
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans (step_word T _ ht0 ht2) ?_
    simp only [dBound]
    have hd0 := abs_nonneg (1 - (T : ℝ) / 2 ^ 64 * ((((newtonStep T)^[k] (newtonSeed T) : ℤ) : ℝ) / 2 ^ 64))
    have hu := uN_pos.le
    have : |1 - (T : ℝ) / 2 ^ 64 * ((((newtonStep T)^[k] (newtonSeed T) : ℤ) : ℝ) / 2 ^ 64)| ^ 2 ≤ dBound k ^ 2 :=
      pow_le_pow_left₀ hd0 ih 2
    nlinarith

/-- `d_k ≤ 1/17 + 2u` at every step. -/
theorem dBound_le (k : ℕ) (hk : k ≤ 5) : dBound k ≤ 1 / 17 + 2 * uN := by
  interval_cases k <;> simp only [dBound] <;> unfold uN <;> norm_num

/-- Adding the rounding of the product still leaves room in the signed word. -/
theorem dBound_guard (k : ℕ) (hk : k ≤ 5) : dBound k + uN / 2 < 1 / 16 := by
  exact (add_le_add_left (dBound_le k hk) (uN / 2)).trans_lt (by norm_num [uN])

/-- Word ranges of the iteration: `0 < X_k < 2^66` and `|2^64 − R(X_k t)| < 2^60` (the signed
64-bit decoding of `1 − R(x t)` in `root_reciprocal` is exact). -/
theorem iterate_ranges (T : ℤ) (h1 : 2 ^ 63 ≤ T) (h2 : T < 2 ^ 64) (k : ℕ) (hk : k ≤ 5) :
    0 < (newtonStep T)^[k] (newtonSeed T) ∧ (newtonStep T)^[k] (newtonSeed T) < 2 ^ 66 ∧
      |2 ^ 64 - roundWord ((newtonStep T)^[k] (newtonSeed T) * T)| < 2 ^ 60 := by
  set X := (newtonStep T)^[k] (newtonSeed T)
  have hd := le_trans (iterate_word T h1 h2 k) (dBound_le k hk)
  have hT1 : (2 : ℝ) ^ 63 ≤ T := by exact_mod_cast h1
  have hT2 : (T : ℝ) < 2 ^ 64 := by exact_mod_cast h2
  have hu := uN_pos
  have hu' : uN = 1 / 2 ^ 64 := rfl
  set t : ℝ := (T : ℝ) / 2 ^ 64
  set x : ℝ := (X : ℝ) / 2 ^ 64
  have ht1 : 1 / 2 ≤ t := by simp only [t]; rw [le_div_iff₀ (by positivity)]; linarith
  have ht2 : t < 1 := by simp only [t]; rw [div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hsmall : uN ≤ 1 / 2 ^ 60 := uN_le
  have hx0 : 0 < x := by
    by_contra h; push Not at h; nlinarith
  have hx4 : x < 4 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have : (0 : ℝ) < X := by simp only [x] at hx0; exact (div_pos_iff_of_pos_right (by positivity)).1 hx0
    exact_mod_cast this
  · have : (X : ℝ) < 2 ^ 66 := by
      simp only [x] at hx4; rw [div_lt_iff₀ (by positivity)] at hx4; linarith
    exact_mod_cast this
  · have hY := roundWord_err_u (X * T)
    have eY : ((X * T : ℤ) : ℝ) / 2 ^ 64 / 2 ^ 64 = x * t := by simp only [x, t]; push_cast; ring
    rw [eY] at hY
    have hb : |(1 : ℝ) - (roundWord (X * T) : ℝ) / 2 ^ 64| < 1 / 2 ^ 4 := by
      have hprod := iterate_word T h1 h2 k
      change |1 - t * x| ≤ dBound k at hprod
      have hh := (add_le_add hprod hY).trans_lt (dBound_guard k hk)
      rw [abs_lt]
      constructor <;> linarith only [hh, le_abs_self (1 - t*x), neg_le_abs (1 - t*x),
        le_abs_self ((roundWord (X*T) : ℝ) / 2^64 - x*t),
        neg_le_abs ((roundWord (X*T) : ℝ) / 2^64 - x*t)]
    have : |((2 ^ 64 - roundWord (X * T) : ℤ) : ℝ)| < 2 ^ 60 := by
      have e : ((2 ^ 64 - roundWord (X * T) : ℤ) : ℝ) = 2 ^ 64 * (1 - (roundWord (X * T) : ℝ) / 2 ^ 64) := by
        push_cast; field_simp; norm_num
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
      calc _ < (2 : ℝ) ^ 64 * (1 / 2 ^ 4) := by gcongr
        _ = 2 ^ 60 := by norm_num
    exact_mod_cast this

/-- The final reciprocal word: `0 < X ≤ 2^65 + 4` (`x ≤ 2 + 4u`), so its high limb is at most `2`. -/
theorem final_range (T : ℤ) (h1 : 2 ^ 63 ≤ T) (h2 : T < 2 ^ 64) :
    0 < (newtonStep T)^[5] (newtonSeed T) ∧ (newtonStep T)^[5] (newtonSeed T) ≤ 2 ^ 65 + 4 := by
  set X := (newtonStep T)^[5] (newtonSeed T)
  have hd := le_trans (iterate_word T h1 h2 5) dBound_five
  have hT1 : (2 : ℝ) ^ 63 ≤ T := by exact_mod_cast h1
  have hu' : uN = 1 / 2 ^ 64 := rfl
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  refine ⟨(iterate_ranges T h1 h2 5 le_rfl).1, ?_⟩
  have hX : (X : ℝ) ≤ 2 ^ 65 + 4 := by
    rw [hu'] at d1
    have hT0 : (0 : ℝ) < T := by linarith
    -- t x ≤ 1 + 2u with t ≥ 1/2
    have hx : (T : ℝ) * X ≤ 2 ^ 128 + 2 ^ 65 := by
      have e : (1 : ℝ) - (T : ℝ) / 2 ^ 64 * ((X : ℝ) / 2 ^ 64) = 1 - (T : ℝ) * X / 2 ^ 128 := by ring
      rw [e] at d1
      have : (T : ℝ) * X / 2 ^ 128 ≤ 1 + 2 * (1 / 2 ^ 64) := by linarith
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    by_contra h; push Not at h
    nlinarith
  exact_mod_cast hX

/-! ### The root components -/

/-- The component estimate before replacing the actual five-step bound by
`2u`. Here `t` and `w` are the downward-rounded denominator and numerator,
and `R` is the final nearest rounded product. -/
theorem comp_real_dBound (x t v w β Q R δ uu : ℝ) (ht : 1 / 2 ≤ t)
    (htv : t ≤ v) (hvt : v < t + uu) (hd : |1 - t * x| ≤ δ) (hδ : δ < 1)
    (hw1 : w ≤ β) (hw2 : β < w + uu) (hQ : β = v * Q) (hR : |R - x * w| ≤ uu / 2) :
    let xMax := 2 * (1 + δ)
    |R - Q| ≤ (δ + uu * xMax) * |Q| + uu * (xMax + 1 / 2) := by
  intro xMax
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := by
    by_contra h; push Not at h; nlinarith
  have hxm : x ≤ 2 * (1 + δ) := by nlinarith
  have e : x * w - Q = (x * v - 1) * Q - x * (β - w) := by rw [hQ]; ring
  have k1 : |x * v - 1| ≤ δ + 2 * (1 + δ) * uu := by
    have e2 : x * v - 1 = -(1 - t * x) + x * (v - t) := by ring
    rw [e2]
    have : |x * (v - t)| ≤ 2 * (1 + δ) * uu := by
      rw [abs_mul, abs_of_pos hx0, abs_of_nonneg (by linarith)]
      exact mul_le_mul hxm (by linarith) (by linarith) (by linarith)
    calc _ ≤ |-(1 - t * x)| + |x * (v - t)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; linarith
  have k2 : |x * (β - w)| ≤ 2 * (1 + δ) * uu := by
    rw [abs_mul, abs_of_pos hx0, abs_of_nonneg (by linarith)]
    exact mul_le_mul hxm (by linarith) (by linarith) (by linarith)
  have k3 : |x * w - Q| ≤ (δ + 2 * (1 + δ) * uu) * |Q| + 2 * (1 + δ) * uu := by
    rw [e]
    calc _ ≤ |(x * v - 1) * Q| + |x * (β - w)| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; gcongr
  calc |R - Q| ≤ |R - x * w| + |x * w - Q| := abs_sub_le _ _ _
    _ ≤ uu / 2 + ((δ + 2 * (1 + δ) * uu) * |Q| + 2 * (1 + δ) * uu) := add_le_add hR k3
    _ = _ := by unfold xMax; ring

/-- Coarser API used by the earlier estimates for the root transform. -/
theorem comp_real (x t v w β Q R δ uu : ℝ) (hu0 : 0 ≤ uu) (hu : uu ≤ 1 / 8) (ht : 1 / 2 ≤ t)
    (htv : t ≤ v) (hvt : v < t + uu) (hd : |1 - t * x| ≤ δ) (hδ : δ ≤ 2 * uu)
    (hw1 : w ≤ β) (hw2 : β < w + uu) (hQ : β = v * Q) (hR : |R - x * w| ≤ uu / 2) :
    |R - Q| ≤ 5 * uu * |Q| + 3 * uu := by
  have hδ1 : δ ≤ 1 / 4 := by linarith
  have h := comp_real_dBound x t v w β Q R δ uu ht htv hvt hd (by linarith) hw1 hw2 hQ hR
  have k4 : δ + 2 * (1 + δ) * uu ≤ 5 * uu := by nlinarith
  have k5 : uu / 2 + 2 * (1 + δ) * uu ≤ 3 * uu := by nlinarith
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg Q)) ?_)
  · rwa [mul_comm uu]
  · linarith only [k5]

/-- The shared reciprocal of an admitted diagonal word, with the original
`d₅` bound still available to bound the two component products. -/
theorem newton_prepare_dBound (D : ℕ) (h1 : 16 * 2 ^ 64 < D) (h2 : D < 2 ^ 88) :
    let r := newtonPrepare D
    5 ≤ r.e ∧ r.e ≤ 24 ∧ 2 ^ 63 ≤ D / 2 ^ r.e ∧ D / 2 ^ r.e < 2 ^ 64 ∧
      |1 - ((D / 2 ^ r.e : ℕ) : ℝ) / 2 ^ 64 * ((r.x : ℝ) / 2 ^ 64)| ≤ dBound 5 := by
  intro r
  obtain ⟨e1, e2, e3, e4⟩ := shift_facts D h1 h2
  refine ⟨e1, e2, e3, e4, ?_⟩
  have h := iterate_word ((D / 2 ^ r.e : ℕ) : ℤ) (by exact_mod_cast e3) (by exact_mod_cast e4) 5
  push_cast at h
  exact h

theorem newton_prepare_err (D : ℕ) (h1 : 16 * 2 ^ 64 < D) (h2 : D < 2 ^ 88) :
    let r := newtonPrepare D
    5 ≤ r.e ∧ r.e ≤ 24 ∧ 2 ^ 63 ≤ D / 2 ^ r.e ∧ D / 2 ^ r.e < 2 ^ 64 ∧
      |1 - ((D / 2 ^ r.e : ℕ) : ℝ) / 2 ^ 64 * ((r.x : ℝ) / 2 ^ 64)| ≤ 2 * uN := by
  obtain ⟨e1, e2, e3, e4, h⟩ := newton_prepare_dBound D h1 h2
  exact ⟨e1, e2, e3, e4, h.trans dBound_five⟩

/-- **Root component error.** For an admitted diagonal word `D` and any cross word `c`,
`|root/2^64 − c/D| ≤ 5u |c/D| + 3u`. -/
theorem newton_root_err (c : ℤ) (D : ℕ) (h1 : 16 * 2 ^ 64 < D) (h2 : D < 2 ^ 88) :
    |(newtonRoundRoot c (newtonPrepare D) : ℝ) / 2 ^ 64 - (c : ℝ) / D| ≤
      5 * uN * |(c : ℝ) / D| + 3 * uN := by
  obtain ⟨-, -, e3, e4, hd⟩ := newton_prepare_dBound D h1 h2
  set r := newtonPrepare D
  set e := r.e
  set T := D / 2 ^ e
  have hD0 : (0 : ℝ) < D := by
    have : (0 : ℕ) < D := by omega
    exact_mod_cast this
  have hE : (0 : ℝ) < 2 ^ e := by positivity
  have hT1 : ((2 ^ 63 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast e3
  push_cast at hT1
  have hTD1 : (T : ℝ) * 2 ^ e ≤ D := by
    have : T * 2 ^ e ≤ D := Nat.div_mul_le_self D _
    exact_mod_cast this
  have hTD2 : (D : ℝ) < (T + 1) * 2 ^ e := by
    have h := Nat.div_add_mod D (2 ^ e)
    have hm := Nat.mod_lt D (show 0 < 2 ^ e by positivity)
    have : D < (T + 1) * 2 ^ e := by
      have : D = 2 ^ e * T + D % 2 ^ e := h.symm
      nlinarith
    exact_mod_cast this
  set W := c / 2 ^ e
  have hW1 : W * 2 ^ e ≤ c := Int.ediv_mul_le c (by positivity)
  have hW2 : c < (W + 1) * 2 ^ e := Int.lt_ediv_add_one_mul_self c (by positivity)
  have hW1' : (W : ℝ) * 2 ^ e ≤ c := by exact_mod_cast hW1
  have hW2' : (c : ℝ) < (W + 1) * 2 ^ e := by exact_mod_cast hW2
  have hR := roundWord_err_u (W * r.x)
  have eR : ((W * r.x : ℤ) : ℝ) / 2 ^ 64 / 2 ^ 64 = (r.x : ℝ) / 2 ^ 64 * ((W : ℝ) / 2 ^ 64) := by
    push_cast; ring
  rw [eR] at hR
  have h64 : (0 : ℝ) < 2 ^ 64 := by positivity
  apply comp_real ((r.x : ℝ) / 2 ^ 64) ((T : ℝ) / 2 ^ 64) ((D : ℝ) / (2 ^ 64 * 2 ^ e)) ((W : ℝ) / 2 ^ 64)
    ((c : ℝ) / (2 ^ 64 * 2 ^ e)) ((c : ℝ) / D) _ (dBound 5) uN uN_pos.le (by unfold uN; norm_num)
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_div_iff₀ h64 (by positivity)]; nlinarith
  · unfold uN
    rw [div_lt_iff₀ (by positivity)]
    have : (T : ℝ) / 2 ^ 64 + 1 / 2 ^ 64 = (T + 1) / 2 ^ 64 := by ring
    rw [this, div_mul_eq_mul_div, lt_div_iff₀ h64]
    nlinarith
  · exact hd
  · exact dBound_five
  · rw [div_le_div_iff₀ h64 (by positivity)]; nlinarith
  · unfold uN
    rw [div_lt_iff₀ (by positivity)]
    have : (W : ℝ) / 2 ^ 64 + 1 / 2 ^ 64 = (W + 1) / 2 ^ 64 := by ring
    rw [this, div_mul_eq_mul_div, lt_div_iff₀ h64]
    nlinarith
  · field_simp
  · unfold newtonRoundRoot; exact hR

end FalconQ64.Math.NewtonRoot
