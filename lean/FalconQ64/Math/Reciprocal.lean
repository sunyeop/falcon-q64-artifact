/-
Exact reciprocal and quotient digit.
Paper: `primitive.tex` §`app:expansion-division` ("Division at the root and internal nodes").
Notation of the paper: `H = 2^64`, `B = 2^63`, `Z = 2^126/d`, `v = d/2^63`, `ε = 5·2^-34`,
seed `s = Z(1+e)`.

Rust: `preparation::arith::{short_seed, short_newton, short_preinverse, preinverted_digit,
normalized_quotient}` (the node digit `normalized_quotient` is the lower
estimate `⌊4zN/H^2⌋` from the uncorrected Newton reciprocal `z = short_newton(d)`; the root
division uses the exact `short_preinverse`), specified line by line in `FalconQ64.Spec`
(Spec/Reciprocal.lean).
Also checked by the Rust tests in arith.rs.

Theorems, in the order of the paper:
  seedRoot_eq_affineSeed     the Spec seed line is `Math.affineSeed`
  seedE_raise, seedE_small   Q35 argument: raised by less than `2·2^-35`, magnitude `< 1/16`
  polynomial_floor           the factors `1+x+x^2+x^3` and `1+x^4` are lower bounds, losing at most
                             `(2+1/16)2^-35` and `(1+2(1/16)^2)2^-35`
  seedPoly_loss              product floor: total loss below `(17/4)2^-35`
  seed_relative_error        the two relative errors
  reciprocal_seed_bound      `|e| < ε` ("both below ε")
  preinvZ_deficit            `0 ≤ Z - z < Bε^2 + 2 + ε < 3`
  preinvZStar_eq             two unconditional corrections give `z_*` and `r`
  preinverse_formula         `⌊(H^2-1)/d⌋ = 4 z_* + ⌊(4r-1)/d⌋`
  preinverse_exact           `short_preinverse` returns `⌊(H^2-1)/d⌋ - H` (Rust doc comment)
  digit_trial_bounds, digit_estimate_window
                             the computed trial quotient `e` (two floors) has
                             `e d ≤ A < (e + 2) d`, i.e. `e ∈ {q - 1, q}`
  preinverted_digit_exact    one remainder correction gives `⌊(high·H + low)/d⌋`, `high < d`
  shortNewton_nat            `short_newton` is the uncorrected `z`: `0 ≤ 2^128/d - 4z < 12`
  normalizedQuotient_eq      `normalized_quotient N d = ⌊4zN/H^2⌋` for `N < dH`
  quotient_digit_lower       the node digit `q` (lower estimate from `z`, no correction) has
                             `q ≤ ⌊N/d⌋` and `N/d - q < 1 + 12N/H^2`
-/
import FalconQ64.Spec.Reciprocal
import FalconQ64.Math.ReciprocalSeed
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace FalconQ64.Math

open FalconQ64.Spec

/-! ### Integer helpers (casts, wrapping, floors) -/

/-- Floor division by `2^k` in `ℤ` (`Int.ediv`) seen in `ℚ`: it loses less than one. -/
theorem ediv_loss (x : ℤ) (k : ℕ) :
    ((x / 2 ^ k : ℤ) : ℚ) ≤ (x : ℚ) / 2 ^ k ∧ (x : ℚ) / 2 ^ k < ((x / 2 ^ k : ℤ) : ℚ) + 1 := by
  have hk : (0 : ℤ) < 2 ^ k := by positivity
  have h1 := Int.emod_add_mul_ediv x (2 ^ k)
  have h2 := Int.emod_nonneg x hk.ne'
  have h3 := Int.emod_lt_of_pos x hk
  have hk' : (0 : ℚ) < 2 ^ k := by positivity
  have e : (x : ℚ) = ((x % 2 ^ k : ℤ) : ℚ) + 2 ^ k * ((x / 2 ^ k : ℤ) : ℚ) := by
    exact_mod_cast h1.symm
  have m0 : (0 : ℚ) ≤ ((x % 2 ^ k : ℤ) : ℚ) := by exact_mod_cast h2
  have m1 : ((x % 2 ^ k : ℤ) : ℚ) < 2 ^ k := by exact_mod_cast h3
  rw [e]
  constructor
  · rw [le_div_iff₀ hk']; nlinarith
  · rw [div_lt_iff₀ hk']; nlinarith

/-- Floor division in `ℕ`, as two linear bounds. -/
theorem nat_div_bounds (x k : ℕ) (hk : 0 < k) : k * (x / k) ≤ x ∧ x < k * (x / k) + k := by
  have a := Nat.div_add_mod x k
  have b := Nat.mod_lt x hk
  constructor <;> omega

theorem asSigned_eq (k w : ℕ) (T : ℤ) (hmod : (w : ℤ) % 2 ^ (k + 1) = T % 2 ^ (k + 1))
    (hlo : -2 ^ k ≤ T) (hhi : T < 2 ^ k) : asSigned (k + 1) w = T := by
  unfold asSigned
  simp only [Nat.add_sub_cancel]
  have hp : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have hm : ((w % 2 ^ (k + 1) : ℕ) : ℤ) = T % 2 ^ (k + 1) := by push_cast; exact hmod
  by_cases hT : 0 ≤ T
  · have h0 : T % 2 ^ (k + 1) = T := Int.emod_eq_of_lt hT (by rw [hp]; linarith)
    rw [h0] at hm
    have hc : w % 2 ^ (k + 1) < 2 ^ k := by
      have : ((w % 2 ^ (k + 1) : ℕ) : ℤ) < 2 ^ k := by rw [hm]; exact hhi
      exact_mod_cast this
    rw [if_pos hc, hm]
  · have h2 : (T + 2 ^ (k + 1)) % 2 ^ (k + 1) = T + 2 ^ (k + 1) :=
      Int.emod_eq_of_lt (by rw [hp]; linarith) (by linarith)
    have h0 : T % 2 ^ (k + 1) = T + 2 ^ (k + 1) := by rw [← Int.add_emod_right, h2]
    rw [h0] at hm
    have hc : ¬ (w % 2 ^ (k + 1) < 2 ^ k) := by
      intro h
      have : ((w % 2 ^ (k + 1) : ℕ) : ℤ) < 2 ^ k := by exact_mod_cast h
      rw [hm, hp] at this
      linarith
    rw [if_neg hc, hm]
    ring

theorem asSigned64_eq (w : ℕ) (T : ℤ) (hmod : (w : ℤ) % 2 ^ 64 = T % 2 ^ 64)
    (hlo : -2 ^ 63 ≤ T) (hhi : T < 2 ^ 63) : asSigned 64 w = T :=
  asSigned_eq 63 w T hmod hlo hhi

theorem asSigned128_eq (w : ℕ) (T : ℤ) (hmod : (w : ℤ) % 2 ^ 128 = T % 2 ^ 128)
    (hlo : -2 ^ 127 ≤ T) (hhi : T < 2 ^ 127) : asSigned 128 w = T :=
  asSigned_eq 127 w T hmod hlo hhi

theorem asSigned64_of_lt (w : ℕ) (h : w < 2 ^ 63) : asSigned 64 w = w :=
  asSigned64_eq w w rfl (by have : (0 : ℤ) ≤ w := by positivity
                            linarith [show (0 : ℤ) ≤ 2 ^ 63 by positivity])
    (by exact_mod_cast h)

theorem asSigned128_of_lt (w : ℕ) (h : w < 2 ^ 127) : asSigned 128 w = w :=
  asSigned128_eq w w rfl (by have : (0 : ℤ) ≤ w := by positivity
                             linarith [show (0 : ℤ) ≤ 2 ^ 127 by positivity])
    (by exact_mod_cast h)

theorem asUnsigned_cast (n : ℕ) (z : ℤ) : ((asUnsigned n z : ℕ) : ℤ) = z % 2 ^ n := by
  unfold asUnsigned
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

/-! ### Seed -/

theorem seedRoot_eq_affineSeed (d : ℕ) : seedRoot d = affineSeed d := rfl

theorem seedRoot_range (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    0 < seedRoot d ∧ seedRoot d < 2 ^ 21 := affineSeed_range d h1 h2

theorem seedX_lt (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    d / 2 ^ 28 * seedRoot d / 2 ^ 21 < 2 ^ 36 := by
  have hR := (seedRoot_range d h1 h2).2
  have hx : d / 2 ^ 28 < 2 ^ 36 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num at h2 ⊢; omega
  have : d / 2 ^ 28 * seedRoot d < 2 ^ 36 * 2 ^ 21 := Nat.mul_lt_mul'' hx hR
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc _ < 2 ^ 36 * 2 ^ 21 := this
    _ ≤ 2 ^ 36 * 2 ^ 21 := le_refl _

theorem seedE_eq (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    seedE d = 2 ^ 35 - ((d / 2 ^ 28 * seedRoot d / 2 ^ 21 : ℕ) : ℤ) := by
  unfold seedE
  rw [asSigned64_of_lt _ (lt_of_lt_of_le (seedX_lt d h1 h2) (by norm_num))]

/-- The ideal argument `1 - v r / 2^21` with `v = d / 2^63`. -/
def seedArg (d : ℕ) : ℚ := 1 - (d : ℚ) * (seedRoot d : ℚ) / 2 ^ 84

/-- The computed Q35 argument `e / 2^35` of `short_seed`. -/
def seedT (d : ℕ) : ℚ := (seedE d : ℚ) / 2 ^ 35

/-- The paper's relative error `e` of the seed: `s = Z (1 + e)` with `Z = 2^126/d`. -/
def seedRel (d : ℕ) : ℚ := (shortSeed d : ℚ) * (d : ℚ) / 2 ^ 126 - 1

/-- `P_7(x) = ∑_{j=0}^7 x^j`. -/
def geomP7 (x : ℚ) : ℚ := 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7

/-- "Replacing `1 - v r/2^21` by the computed Q35 argument raises it by less than `2·2^-35`." -/
theorem seedE_raise (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    0 ≤ seedT d - seedArg d ∧ seedT d - seedArg d < 2 / 2 ^ 35 := by
  have hR1 := (seedRoot_range d h1 h2).2
  have hx := nat_div_bounds d (2 ^ 28) (by positivity)
  have hX := nat_div_bounds (d / 2 ^ 28 * seedRoot d) (2 ^ 21) (by positivity)
  have hE : seedT d = 1 - ((d / 2 ^ 28 * seedRoot d / 2 ^ 21 : ℕ) : ℚ) / 2 ^ 35 := by
    unfold seedT; rw [seedE_eq d h1 h2]
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]; field_simp
  rw [hE]
  unfold seedArg
  generalize d / 2 ^ 28 * seedRoot d / 2 ^ 21 = X at *
  generalize d / 2 ^ 28 = x at *
  generalize seedRoot d = R at *
  have qx1 : (2 : ℚ) ^ 28 * x ≤ d := by exact_mod_cast hx.1
  have qx2 : (d : ℚ) < 2 ^ 28 * x + 2 ^ 28 := by exact_mod_cast hx.2
  have qX1 : (2 : ℚ) ^ 21 * X ≤ x * R := by exact_mod_cast hX.1
  have qX2 : (x : ℚ) * R < 2 ^ 21 * X + 2 ^ 21 := by exact_mod_cast hX.2
  have qR0 : (0 : ℚ) ≤ R := by positivity
  have qR1 : (R : ℚ) < 2 ^ 21 := by exact_mod_cast hR1
  have m1 : (2 : ℚ) ^ 28 * x * R ≤ d * R := mul_le_mul_of_nonneg_right qx1 qR0
  have m2 : (d : ℚ) * R ≤ (2 ^ 28 * x + 2 ^ 28) * R := mul_le_mul_of_nonneg_right qx2.le qR0
  constructor
  · linarith
  · linarith

theorem seedArg_abs (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) : |seedArg d| ≤ 121 / 2048 := by
  have h := affineSeed_error d h1 h2
  rw [← seedRoot_eq_affineSeed] at h
  have hq : |(2 : ℚ) ^ 84 - (d : ℚ) * (seedRoot d : ℚ)| * 2048 ≤ 121 * 2 ^ 84 := by
    have h' := (Int.cast_le (R := ℚ)).mpr h
    simp only [Int.cast_mul, Int.cast_abs, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast] at h'
    exact h'
  have e : seedArg d = ((2 : ℚ) ^ 84 - d * seedRoot d) / 2 ^ 84 := by unfold seedArg; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 84), div_le_iff₀ (by positivity)]
  set A := |(2 : ℚ) ^ 84 - (d : ℚ) * (seedRoot d : ℚ)|
  linarith

/-- "... and leaves its magnitude below `1/16`." -/
theorem seedE_small (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    |seedT d| < 1 / 16 := by
  have r := seedE_raise d h1 h2
  have a := abs_le.mp (seedArg_abs d h1 h2)
  rw [abs_lt]
  constructor <;> norm_num at r a ⊢ <;> linarith [r.1, r.2, a.1, a.2]

/-! Polynomial lemmas on `|x| ≤ 1/16`. -/

-- the change of `x^(n+1)` between two arguments of magnitude at most `1/16`
theorem pow_change {a v : ℚ} (av : v ≤ a) (ha : |a| ≤ 1 / 16) (hv : |v| ≤ 1 / 16) (n : ℕ) :
    |a ^ (n + 1) - v ^ (n + 1)| ≤ (n + 1 : ℚ) * (1 / 16) ^ n * (a - v) := by
  induction n with
  | zero => simp [abs_of_nonneg (sub_nonneg.mpr av)]
  | succ n ih =>
    rw [show a ^ (n + 1 + 1) - v ^ (n + 1 + 1) = a * (a ^ (n + 1) - v ^ (n + 1)) + v ^ (n + 1) * (a - v) by
      rw [pow_succ, pow_succ]; ring]
    apply (abs_add_le _ _).trans
    have hn : 0 ≤ (n + 1 : ℚ) * (1 / 16) ^ n * (a - v) := by
      have := sub_nonneg.mpr av; positivity
    have hb : |v ^ (n + 1)| ≤ (1 / 16) ^ (n + 1) := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hv _
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr av)]
    calc
      _ ≤ (1 / 16) * ((n + 1 : ℚ) * (1 / 16) ^ n * (a - v)) + (1 / 16) ^ (n + 1) * (a - v) :=
        add_le_add (mul_le_mul ha ih (abs_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr av))
      _ = _ := by push_cast; rw [pow_succ]; ring

-- the change of `geomP7` between two arguments of magnitude at most `1/16`
theorem poly_change {a v : ℚ} (av : v ≤ a) (ha : |a| ≤ 1 / 16) (hv : |v| ≤ 1 / 16) :
    0 ≤ geomP7 a - geomP7 v ∧ geomP7 a - geomP7 v ≤ 2 * (a - v) := by
  have h2 := abs_le.mp (pow_change av ha hv 1)
  have h3 := abs_le.mp (pow_change av ha hv 2)
  have h4 := abs_le.mp (pow_change av ha hv 3)
  have h5 := abs_le.mp (pow_change av ha hv 4)
  have h6 := abs_le.mp (pow_change av ha hv 5)
  have h7 := abs_le.mp (pow_change av ha hv 6)
  dsimp [geomP7]
  norm_num at h2 h3 h4 h5 h6 h7
  constructor <;> linarith only [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2,
    h7.1, h7.2, av]

-- the four floors of the factored series are abstract numbers with their floor-loss bounds as
-- hypotheses, so that `Int.ediv` can be plugged in; the conclusion gives the two factor losses
-- and the total, with the paper's constants
theorem polynomial_floor (a s c w g : ℚ) (ha : |a| ≤ 1 / 16) (sp : 0 ≤ s) (wp : 0 ≤ w)
    (slo : 0 ≤ a * a - s) (shi : a * a - s ≤ 1 / 2 ^ 35)
    (clo : 0 ≤ a * s - c) (chi : a * s - c ≤ 1 / 2 ^ 35)
    (dlo : 0 ≤ s * s - w) (dhi : s * s - w ≤ 1 / 2 ^ 35)
    (glo : 0 ≤ (a + s + c) * w - g) (ghi : (a + s + c) * w - g < 1 / 2 ^ 35) :
    (0 ≤ (a + a ^ 2 + a ^ 3) - (a + s + c) ∧ (a + a ^ 2 + a ^ 3) - (a + s + c) ≤ (2 + 1 / 16) / 2 ^ 35) ∧
    (0 ≤ a ^ 4 - w ∧ a ^ 4 - w ≤ (1 + 2 * (1 / 16) ^ 2) / 2 ^ 35) ∧
    (0 ≤ geomP7 a - (1 + (a + s + c) + w + g) ∧
      geomP7 a - (1 + (a + s + c) + w + g) < (17 / 4) / 2 ^ 35) := by
  set f := a + s + c
  set F := a + a ^ 2 + a ^ 3
  have ha0 := abs_le.mp ha
  have ah : 0 ≤ 1 + a ∧ 1 + a ≤ 1 + 1 / 16 := by constructor <;> linarith only [ha0.1, ha0.2]
  have sh : s ≤ a ^ 2 := by nlinarith only [slo]
  have a2 : a ^ 2 ≤ (1 / 16) ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha _
  have a4 : a ^ 4 ≤ (1 / 16) ^ 4 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ a ^ 4), abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha _
  have a3 : |a ^ 3| ≤ (1 / 16) ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha _
  obtain ⟨a3lo, a3hi⟩ := abs_le.mp a3
  have FH : 0 ≤ 1 + F ∧ 1 + F ≤ 1 + (1 / 16 + (1 / 16) ^ 2 + (1 / 16) ^ 3) := by
    dsimp [F]
    constructor <;> nlinarith only [ha0.1, ha0.2, a2, sq_nonneg a, a3lo, a3hi]
  have feq : F - f = (1 + a) * (a * a - s) + (a * s - c) := by dsimp [F, f]; ring
  have fErr : 0 ≤ F - f ∧ F - f ≤ (2 + 1 / 16) / 2 ^ 35 := by
    rw [feq]
    refine ⟨add_nonneg (mul_nonneg ah.1 slo) clo, ?_⟩
    have := mul_le_mul ah.2 shi slo (by norm_num)
    have e : (1 + 1 / 16 : ℚ) * (1 / 2 ^ 35) + 1 / 2 ^ 35 = (2 + 1 / 16) / 2 ^ 35 := by ring
    linarith
  have deq : a ^ 4 - w = (a * a - s) * (a * a + s) + (s * s - w) := by ring
  have ss : 0 ≤ a * a + s := add_nonneg (mul_self_nonneg a) sp
  have dErr : 0 ≤ a ^ 4 - w ∧ a ^ 4 - w ≤ (1 + 2 * (1 / 16) ^ 2) / 2 ^ 35 := by
    rw [deq]
    refine ⟨add_nonneg (mul_nonneg slo ss) dlo, ?_⟩
    have S : a * a + s ≤ 2 * (1 / 16) ^ 2 := by nlinarith only [sh, a2]
    have := mul_le_mul shi S ss (by norm_num : (0 : ℚ) ≤ 1 / 2 ^ 35)
    have e : (1 / 2 ^ 35 : ℚ) * (2 * (1 / 16) ^ 2) + 1 / 2 ^ 35 = (1 + 2 * (1 / 16) ^ 2) / 2 ^ 35 := by
      ring
    linarith
  have dH : 1 + w ≤ 1 + (1 / 16) ^ 4 := by linarith only [dErr.1, a4]
  have peq : geomP7 a - (1 + f + w + g) = (F - f) * (1 + w) + (1 + F) * (a ^ 4 - w) + (f * w - g) := by
    dsimp [geomP7, F]; ring
  refine ⟨fErr, dErr, ?_⟩
  rw [peq]
  have dp1 : 0 ≤ 1 + w := by linarith only [wp]
  refine ⟨add_nonneg (add_nonneg (mul_nonneg fErr.1 dp1) (mul_nonneg FH.1 dErr.1)) glo, ?_⟩
  have p1 := mul_le_mul fErr.2 dH dp1 (by positivity)
  have p2 := mul_le_mul FH.2 dErr.2 dErr.1 (by positivity)
  have K : (2 + 1 / 16) / 2 ^ 35 * (1 + (1 / 16 : ℚ) ^ 4) +
      (1 + (1 / 16 + (1 / 16) ^ 2 + (1 / 16) ^ 3)) * ((1 + 2 * (1 / 16) ^ 2) / 2 ^ 35) +
      1 / 2 ^ 35 < (17 / 4) / 2 ^ 35 := by norm_num
  linarith

/-- One Q35 floor step: if `y = x / 2^70` then `y - ⌊x/2^35⌋/2^35 ∈ [0, 2^-35)`. -/
theorem q35_step (x : ℤ) (y : ℚ) (hy : y = (x : ℚ) / 2 ^ 70) :
    0 ≤ y - ((x / 2 ^ 35 : ℤ) : ℚ) / 2 ^ 35 ∧ y - ((x / 2 ^ 35 : ℤ) : ℚ) / 2 ^ 35 < 1 / 2 ^ 35 := by
  obtain ⟨l, h⟩ := ediv_loss x 35
  have e : y = ((x : ℚ) / 2 ^ 35) / 2 ^ 35 := by rw [hy]; ring
  rw [e]
  constructor
  · have := div_le_div_of_nonneg_right l (by positivity : (0 : ℚ) ≤ 2 ^ 35); linarith
  · have := div_lt_div_of_pos_right h (by positivity : (0 : ℚ) < 2 ^ 35)
    have e2 : (((x / 2 ^ 35 : ℤ) : ℚ) + 1) / 2 ^ 35 = ((x / 2 ^ 35 : ℤ) : ℚ) / 2 ^ 35 + 1 / 2 ^ 35 := by
      ring
    linarith

/-- The hypotheses of `polynomial_floor` for the integers of `short_seed`. -/
theorem seed_floors (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    let a := seedT d
    let s := (seedE2 d : ℚ) / 2 ^ 35
    let c := (seedE3 d : ℚ) / 2 ^ 35
    let w := (seedE4 d : ℚ) / 2 ^ 35
    let g := ((seedFirst d * seedE4 d / 2 ^ 35 : ℤ) : ℚ) / 2 ^ 35
    |a| ≤ 1 / 16 ∧ 0 ≤ s ∧ 0 ≤ w ∧
    (0 ≤ a * a - s ∧ a * a - s ≤ 1 / 2 ^ 35) ∧
    (0 ≤ a * s - c ∧ a * s - c ≤ 1 / 2 ^ 35) ∧
    (0 ≤ s * s - w ∧ s * s - w ≤ 1 / 2 ^ 35) ∧
    (0 ≤ (a + s + c) * w - g ∧ (a + s + c) * w - g < 1 / 2 ^ 35) ∧
    (2 ^ 35 + (seedFirst d : ℚ)) / 2 ^ 35 = 1 + (a + s + c) ∧
    (2 ^ 35 + (seedE4 d : ℚ)) / 2 ^ 35 = 1 + w ∧
    (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35 = 1 + (a + s + c) + w + g := by
  intro a s c w g
  have e2nn : 0 ≤ seedE2 d := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
  have e4nn : 0 ≤ seedE4 d := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
  have S1 := q35_step (seedE d * seedE d) (a * a) (by dsimp [a, seedT]; push_cast; ring)
  have S2 := q35_step (seedE d * seedE2 d) (a * s) (by dsimp [a, s, seedT]; push_cast; ring)
  have S3 := q35_step (seedE2 d * seedE2 d) (s * s) (by dsimp [s]; push_cast; ring)
  have S4 := q35_step (seedFirst d * seedE4 d) ((a + s + c) * w) (by
    dsimp [a, s, c, w, seedT]; unfold seedFirst; push_cast; ring)
  refine ⟨(seedE_small d h1 h2).le, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : s = ((seedE d * seedE d / 2 ^ 35 : ℤ) : ℚ) / 2 ^ 35 := rfl
    rw [this]; exact ⟨S1.1, S1.2.le⟩
  · have : c = ((seedE d * seedE2 d / 2 ^ 35 : ℤ) : ℚ) / 2 ^ 35 := rfl
    rw [this]; exact ⟨S2.1, S2.2.le⟩
  · have : w = ((seedE2 d * seedE2 d / 2 ^ 35 : ℤ) : ℚ) / 2 ^ 35 := rfl
    rw [this]; exact ⟨S3.1, S3.2.le⟩
  · exact S4
  · dsimp [a, s, c, seedT]; unfold seedFirst; push_cast; ring
  · dsimp [w]; field_simp
  · dsimp [a, s, c, w, g, seedT]; unfold seedCorrection seedFirst; push_cast; ring

/-- "The product floor therefore gives a total loss below `(17/4)2^-35`." -/
theorem seedPoly_loss (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    0 ≤ geomP7 (seedT d) - (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35 ∧
    geomP7 (seedT d) - (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35 < (17 / 4) / 2 ^ 35 := by
  obtain ⟨ha, sp, wp, S1, S2, S3, S4, -, -, E3⟩ := seed_floors d h1 h2
  have P := (polynomial_floor _ _ _ _ _ ha sp wp S1.1 S1.2 S2.1 S2.2 S3.1 S3.2 S4.1 S4.2).2.2
  rw [E3]
  exact P

/-- `P_7` on `|x| ≤ 1/16` lies in `[9/10, 107/100]`. -/
theorem geomP7_range (x : ℚ) (hx : |x| ≤ 1 / 16) : 9 / 10 ≤ geomP7 x ∧ geomP7 x ≤ 107 / 100 := by
  have h : ∀ n : ℕ, |x ^ n| ≤ (1 / 16) ^ n := fun n => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have h1 := abs_le.mp (h 1); have h2 := abs_le.mp (h 2); have h3 := abs_le.mp (h 3)
  have h4 := abs_le.mp (h 4); have h5 := abs_le.mp (h 5); have h6 := abs_le.mp (h 6)
  have h7 := abs_le.mp (h 7)
  simp only [pow_one] at h1
  unfold geomP7
  norm_num at h2 h3 h4 h5 h6 h7 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    h6.1, h6.2, h7.1, h7.2]

/-- `one + correction` is a positive Q35 word below `2^36`. -/
theorem seedPoly_range (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    0 < 2 ^ 35 + seedCorrection d ∧ 2 ^ 35 + seedCorrection d < 2 ^ 36 := by
  have L := seedPoly_loss d h1 h2
  have G := geomP7_range _ (seedE_small d h1 h2).le
  have q1 : (0 : ℚ) < (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35 := by
    norm_num at L G ⊢; linarith [L.1, L.2, G.1]
  have q2 : (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35 < 2 := by
    norm_num at L G ⊢; linarith [L.1, L.2, G.2]
  rw [div_pos_iff_of_pos_right (by positivity)] at q1
  rw [div_lt_iff₀ (by positivity)] at q2
  constructor
  · exact_mod_cast q1
  · have : (2 ^ 35 + (seedCorrection d : ℚ)) < 2 ^ 36 := by linarith
    exact_mod_cast this

/-- The seed word without its wrapping: `s = r · (one + correction) · 2^7`. -/
theorem shortSeed_cast (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    (shortSeed d : ℚ) = (seedRoot d : ℚ) * (2 ^ 35 + (seedCorrection d : ℚ)) * 2 ^ 7 := by
  obtain ⟨p0, p1⟩ := seedPoly_range d h1 h2
  have hR := (seedRoot_range d h1 h2).2
  have hU : asUnsigned 64 (2 ^ 35 + seedCorrection d) = (2 ^ 35 + seedCorrection d).toNat := by
    unfold asUnsigned
    rw [Int.emod_eq_of_lt p0.le (lt_trans p1 (by norm_num))]
  have hY : ((2 ^ 35 + seedCorrection d).toNat : ℤ) = 2 ^ 35 + seedCorrection d :=
    Int.toNat_of_nonneg p0.le
  have hY2 : (2 ^ 35 + seedCorrection d).toNat < 2 ^ 36 := by
    have : ((2 ^ 35 + seedCorrection d).toNat : ℤ) < 2 ^ 36 := by rw [hY]; exact p1
    exact_mod_cast this
  unfold shortSeed
  rw [hU]
  have hlt : seedRoot d * (2 ^ 35 + seedCorrection d).toNat * 2 ^ 7 < 2 ^ 64 := by
    have := Nat.mul_lt_mul'' hR hY2
    calc _ < 2 ^ 21 * 2 ^ 36 * 2 ^ 7 := Nat.mul_lt_mul_of_pos_right this (by positivity)
      _ = 2 ^ 64 := by norm_num
  rw [Nat.mod_eq_of_lt hlt]
  have hYq : (((2 ^ 35 + seedCorrection d).toNat : ℕ) : ℚ) = 2 ^ 35 + (seedCorrection d : ℚ) := by
    exact_mod_cast hY
  rw [Nat.cast_mul, Nat.cast_mul, hYq]
  norm_num

/-- "Using `(1-x)P_7(x) = 1-x^8` at the ideal argument bounds the two relative errors by
`(121/2048)^8 + (1+121/2048)(17/4)2^-35` and `4(1+121/2048)2^-35`." -/
theorem seed_relative_error (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    -((121 / 2048) ^ 8 + (1 + 121 / 2048) * (17 / 4) / 2 ^ 35) ≤ seedRel d ∧
    seedRel d ≤ 4 * (1 + 121 / 2048) / 2 ^ 35 := by
  -- the input step is `seedE_raise`; the two sides are proved separately
  set v := seedArg d with hv
  set a := seedT d
  set Y := (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35 with hY
  have vH : |v| ≤ 121 / 2048 := seedArg_abs d h1 h2
  obtain ⟨bl, bh⟩ := abs_le.mp vH
  have tr : 0 ≤ 1 - v ∧ 1 - v ≤ 1 + 121 / 2048 := by constructor <;> linarith only [bl, bh]
  have av := seedE_raise d h1 h2
  have va : v ≤ a := by linarith only [av.1]
  have aa : |a| ≤ 1 / 16 := (seedE_small d h1 h2).le
  have pc := poly_change va aa (vH.trans (by norm_num))
  have pf := seedPoly_loss d h1 h2
  change 0 ≤ geomP7 a - Y ∧ geomP7 a - Y < 17 / 4 / 2 ^ 35 at pf
  have vn : 0 ≤ v ^ 8 := by positivity
  have vh : v ^ 8 ≤ (121 / 2048) ^ 8 := by
    rw [← abs_of_nonneg vn, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) vH _
  have hrel : seedRel d = (1 - v) * Y - 1 := by
    unfold seedRel; rw [shortSeed_cast d h1 h2]
    rw [hv, hY]; unfold seedArg; ring
  have ident : 1 - (1 - v) * geomP7 v = v ^ 8 := by unfold geomP7; ring
  rw [show seedRel d = -(v ^ 8 + (1 - v) * (geomP7 a - Y) - (1 - v) * (geomP7 a - geomP7 v)) by
    rw [hrel]; linear_combination -ident]
  have up := mul_le_mul tr.2 pf.2.le pf.1 (by norm_num : (0 : ℚ) ≤ 1 + 121 / 2048)
  have dn := mul_le_mul tr.2 (pc.2.trans (by linarith only [av.2] : 2 * (a - v) ≤ 4 / 2 ^ 35))
    pc.1 (by norm_num : (0 : ℚ) ≤ 1 + 121 / 2048)
  have up0 := mul_nonneg tr.1 pf.1
  have dn0 := mul_nonneg tr.1 pc.1
  constructor
  · have e : (1 + 121 / 2048 : ℚ) * (17 / 4 / 2 ^ 35) = (1 + 121 / 2048) * (17 / 4) / 2 ^ 35 := by ring
    linarith only [vh, up, dn0, e]
  · have e : (1 + 121 / 2048 : ℚ) * (4 / 2 ^ 35) = 4 * (1 + 121 / 2048) / 2 ^ 35 := by ring
    linarith only [vn, up0, dn, e]

/-- "The root preinverse and the internal-node quotient start from the same Q35 seed
`s = Z(1+e)` with `|e| < ε = 5·2^-34`." -/
theorem reciprocal_seed_bound (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    |seedRel d| < 5 / 2 ^ 34 := by
  obtain ⟨lo, hi⟩ := seed_relative_error d h1 h2
  rw [abs_lt]
  constructor
  · have : -(5 / 2 ^ 34 : ℚ) < -((121 / 2048) ^ 8 + (1 + 121 / 2048) * (17 / 4) / 2 ^ 35) := by
      norm_num
    linarith
  · have : 4 * (1 + 121 / 2048) / 2 ^ 35 < (5 / 2 ^ 34 : ℚ) := by norm_num
    linarith

/-! ### Root preinverse -/

theorem nat_lt_of_rat {x k : ℕ} (h : (x : ℚ) < 2 ^ k) : x < 2 ^ k := by
  have : ((x : ℕ) : ℚ) < ((2 ^ k : ℕ) : ℚ) := by rw [Nat.cast_pow, Nat.cast_ofNat]; exact h
  exact Nat.cast_lt.mp this

theorem rat_of_two_pow_le {x k : ℕ} (h : 2 ^ k ≤ x) : (2 : ℚ) ^ k ≤ x := by
  have := (Nat.cast_le (α := ℚ)).mpr h
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

/-- `s d ∈ 2^126 (1 ± ε)` and `0 < s < 2^63 (1 + ε)`. -/
theorem seed_sd (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    (2 : ℚ) ^ 126 * (1 - 5 / 2 ^ 34) < (shortSeed d : ℚ) * d ∧
    (shortSeed d : ℚ) * d < 2 ^ 126 * (1 + 5 / 2 ^ 34) ∧
    0 < (shortSeed d : ℚ) ∧ (shortSeed d : ℚ) < 2 ^ 63 * (1 + 5 / 2 ^ 34) := by
  have h := abs_lt.mp (reciprocal_seed_bound d h1 h2)
  unfold seedRel at h
  obtain ⟨l, u⟩ := h
  have hd : (2 : ℚ) ^ 63 ≤ d := rat_of_two_pow_le h1
  have hs0 : (0 : ℚ) ≤ shortSeed d := by positivity
  have A : (1 - 5 / 2 ^ 34) * (2 : ℚ) ^ 126 < (shortSeed d : ℚ) * d :=
    (lt_div_iff₀ (by positivity)).1 (by linarith)
  have B : (shortSeed d : ℚ) * d < (1 + 5 / 2 ^ 34) * 2 ^ 126 :=
    (div_lt_iff₀ (by positivity)).1 (by linarith)
  have C := mul_le_mul_of_nonneg_left hd hs0
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · refine lt_of_le_of_ne hs0 (fun h => ?_)
    rw [← h, zero_mul] at A
    have : (0 : ℚ) < (1 - 5 / 2 ^ 34) * 2 ^ 126 := by norm_num
    linarith
  · have e : (2 : ℚ) ^ 126 = 2 ^ 63 * 2 ^ 63 := by norm_num
    linarith

theorem preinvProduct_eq (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    preinvProduct d = d * shortSeed d / 2 ^ 63 := by
  obtain ⟨-, hu, -, -⟩ := seed_sd d h1 h2
  have hq : ((d * shortSeed d : ℕ) : ℚ) < 2 ^ 127 := by
    rw [Nat.cast_mul]
    have : (2 : ℚ) ^ 126 * (1 + 5 / 2 ^ 34) < 2 ^ 127 := by norm_num
    linarith
  have hn := nat_lt_of_rat hq
  unfold preinvProduct
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc _ < 2 ^ 127 := hn
    _ = 2 ^ 64 * 2 ^ 63 := by norm_num

theorem preinvProduct_lt (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    preinvProduct d < 2 ^ 64 := by
  unfold preinvProduct; exact Nat.mod_lt _ (by positivity)

theorem preinvK_cast (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    ((2 ^ 64 - 1 - preinvProduct d : ℕ) : ℚ) = 2 ^ 64 - 1 - (preinvProduct d : ℚ) := by
  have hp := preinvProduct_lt d h1 h2
  have hp' : preinvProduct d ≤ 2 ^ 64 - 1 := by omega
  rw [Nat.cast_sub hp', Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem preinvZ_eq (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    preinvZ d = shortSeed d * (2 ^ 64 - 1 - preinvProduct d) / 2 ^ 63 := by
  obtain ⟨hl, -, hs0, hs1⟩ := seed_sd d h1 h2
  have hp := nat_div_bounds (d * shortSeed d) (2 ^ 63) (by positivity)
  rw [← preinvProduct_eq d h1 h2] at hp
  have p2 : (d : ℚ) * shortSeed d < 2 ^ 63 * preinvProduct d + 2 ^ 63 := by
    have := (Nat.cast_lt (α := ℚ)).mpr hp.2
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using this
  have hK := preinvK_cast d h1 h2
  have K0 : (0 : ℚ) ≤ ((2 ^ 64 - 1 - preinvProduct d : ℕ) : ℚ) := by positivity
  have K1 : ((2 ^ 64 - 1 - preinvProduct d : ℕ) : ℚ) < 2 ^ 63 * (1 + 5 / 2 ^ 34) := by
    rw [hK]; linarith
  have hq : ((shortSeed d * (2 ^ 64 - 1 - preinvProduct d) : ℕ) : ℚ) < 2 ^ 127 := by
    rw [Nat.cast_mul]
    have := mul_lt_mul'' hs1 K1 hs0.le K0
    have e : (2 : ℚ) ^ 63 * (1 + 5 / 2 ^ 34) * (2 ^ 63 * (1 + 5 / 2 ^ 34)) < 2 ^ 127 := by norm_num
    exact this.trans e
  have hn := nat_lt_of_rat hq
  unfold preinvZ shortNewton
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc _ < 2 ^ 127 := hn
    _ = 2 ^ 64 * 2 ^ 63 := by norm_num

/-- "Since `Z ≤ B`, the deficit satisfies `0 ≤ Z - z < Bε^2 + 2 + ε < 3`." -/
theorem preinvZ_deficit (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    0 ≤ (2 : ℚ) ^ 126 / d - preinvZ d ∧
    (2 : ℚ) ^ 126 / d - preinvZ d < 2 ^ 63 * (5 / 2 ^ 34) ^ 2 + 2 + 5 / 2 ^ 34 ∧
    (2 : ℚ) ^ 63 * (5 / 2 ^ 34) ^ 2 + 2 + 5 / 2 ^ 34 < 3 := by
  obtain ⟨-, -, hs0, hs1⟩ := seed_sd d h1 h2
  have hε := reciprocal_seed_bound d h1 h2
  have hd : (2 : ℚ) ^ 63 ≤ d := rat_of_two_pow_le h1
  have hd0 : (0 : ℚ) < d := by linarith [show (0 : ℚ) < 2 ^ 63 by positivity]
  have hp := nat_div_bounds (d * shortSeed d) (2 ^ 63) (by positivity)
  rw [← preinvProduct_eq d h1 h2] at hp
  have p1 : (2 : ℚ) ^ 63 * preinvProduct d ≤ d * shortSeed d := by
    have := (Nat.cast_le (α := ℚ)).mpr hp.1
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  have p2 : (d : ℚ) * shortSeed d < 2 ^ 63 * preinvProduct d + 2 ^ 63 := by
    have := (Nat.cast_lt (α := ℚ)).mpr hp.2
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using this
  have hz := nat_div_bounds (shortSeed d * (2 ^ 64 - 1 - preinvProduct d)) (2 ^ 63) (by positivity)
  rw [← preinvZ_eq d h1 h2] at hz
  have hK := preinvK_cast d h1 h2
  have z1 : (2 : ℚ) ^ 63 * preinvZ d ≤ shortSeed d * (2 ^ 64 - 1 - (preinvProduct d : ℚ)) := by
    have := (Nat.cast_le (α := ℚ)).mpr hz.1
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    rwa [hK] at this
  have z2 : (shortSeed d : ℚ) * (2 ^ 64 - 1 - (preinvProduct d : ℚ)) < 2 ^ 63 * preinvZ d + 2 ^ 63 := by
    have := (Nat.cast_lt (α := ℚ)).mpr hz.2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at this
    rwa [hK] at this
  set e := seedRel d with he
  set S := (shortSeed d : ℚ)
  set D := (d : ℚ)
  set P := (preinvProduct d : ℚ)
  set Z := (preinvZ d : ℚ)
  set q := (2 : ℚ) ^ 126 / D with hq
  have hsd : S * D = 2 ^ 126 * (1 + e) := by rw [he]; unfold seedRel; field_simp; ring
  have hqD : q * D = 2 ^ 126 := by rw [hq]; field_simp
  have hSq : S = q * (1 + e) := by
    have : q * (1 + e) * D = S * D := by rw [hsd, ← hqD]; ring
    exact (mul_right_cancel₀ hd0.ne' this).symm
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : q ≤ 2 ^ 63 := by
    rw [hq, div_le_iff₀ hd0]
    have : (2 : ℚ) ^ 126 = 2 ^ 63 * 2 ^ 63 := by norm_num
    linarith
  have e2 : e ^ 2 ≤ (5 / 2 ^ 34) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hε.le 2
  have hid : S * (1 - e) = q - q * e ^ 2 := by rw [hSq]; ring
  have qe0 : 0 ≤ q * e ^ 2 := by positivity
  have qe1 : q * e ^ 2 ≤ 2 ^ 63 * (5 / 2 ^ 34) ^ 2 :=
    mul_le_mul q1 e2 (sq_nonneg _) (by positivity)
  -- `P > 2^63 (1+e) - 1` and `P ≤ 2^63 (1+e)`
  have Pl : 2 ^ 63 * (1 + e) - 1 < P := by linarith
  have Pu : P ≤ 2 ^ 63 * (1 + e) := by linarith
  have K1 : S * (2 ^ 64 - 1 - P) ≤ S * (2 ^ 63 * (1 - e)) :=
    mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have K2 : S * (2 ^ 63 * (1 - e) - 1) ≤ S * (2 ^ 64 - 1 - P) :=
    mul_le_mul_of_nonneg_left (by linarith) hs0.le
  refine ⟨?_, ?_, by norm_num⟩
  · linarith
  · have : S / 2 ^ 63 < 1 + 5 / 2 ^ 34 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith

theorem preinvZ_nat (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    d * preinvZ d ≤ 2 ^ 126 ∧ 2 ^ 126 < d * preinvZ d + 3 * d := by
  obtain ⟨a, b, c⟩ := preinvZ_deficit d h1 h2
  have hd0 : (0 : ℚ) < d := by
    have := rat_of_two_pow_le h1; linarith [show (0 : ℚ) < 2 ^ 63 by positivity]
  have A : (preinvZ d : ℚ) * d ≤ 2 ^ 126 := (le_div_iff₀ hd0).1 (by linarith)
  have B : (2 : ℚ) ^ 126 < (preinvZ d + 3) * d := (div_lt_iff₀ hd0).1 (by linarith)
  constructor
  · have : ((d * preinvZ d : ℕ) : ℚ) ≤ ((2 ^ 126 : ℕ) : ℚ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; linarith
    exact Nat.cast_le.mp this
  · have : ((2 ^ 126 : ℕ) : ℚ) < ((d * preinvZ d + 3 * d : ℕ) : ℚ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; linarith
    exact Nat.cast_lt.mp this

/-! ### Quotient digit from the preinverse

Paper (`primitive.tex` §`app:expansion-division`, internal nodes): for a numerator `A < dH` the
unrounded trial quotient `AP/H^2` is at most `A/d` and differs from it by less than one, because
`0 < H^2 - dP ≤ d`; one remainder correction gives the exact digit. Rust
`arith::preinverted_digit` forms the trial quotient of `A = high·H + low` from
`P - H` with one inner floor (`limb_product(inverse, low) >> 64`) and one outer floor;
the two floors cost less than one more unit, so the estimate is `q - 1` or `q`. -/

/-- `short_newton` is the uncorrected `z` of the preinverse: `d z ≤ 2^126 < d z + 3d`, i.e.
`0 ≤ 2^128/d - 4z < 12` (arith.rs doc comment of `normalized_quotient`). -/
theorem shortNewton_nat (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    d * shortNewton d ≤ 2 ^ 126 ∧ 2 ^ 126 < d * shortNewton d + 3 * d :=
  preinvZ_nat d h1 h2

/-- The two limbs of `normalized_quotient` recombine: the computed digit is `⌊z N / 2^126⌋`
(`= ⌊4 z N / H^2⌋`), for `N < dH`. -/
theorem normalizedQuotient_eq (N d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64)
    (hN : N < d * 2 ^ 64) :
    normalizedQuotient N d = shortNewton d * N / 2 ^ 126 := by
  obtain ⟨hz1, -⟩ := shortNewton_nat d h1 h2
  have hsplit : shortNewton d * (N / 2 ^ 64) + shortNewton d * (N % 2 ^ 64) / 2 ^ 64 =
      shortNewton d * N / 2 ^ 64 := by
    have e : shortNewton d * N = shortNewton d * (N % 2 ^ 64) +
        2 ^ 64 * (shortNewton d * (N / 2 ^ 64)) := by
      conv_lhs => rw [← Nat.mod_add_div N (2 ^ 64)]
      ring
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm]
  unfold normalizedQuotient
  rw [hsplit, Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 64 * 2 ^ 62 = 2 ^ 126 by norm_num]
  apply Nat.mod_eq_of_lt
  -- `⌊z N / 2^126⌋ ≤ N / d < 2^64`
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have b : d * (shortNewton d * N) < d * (2 ^ 64 * 2 ^ 126) := by
    calc d * (shortNewton d * N) = (d * shortNewton d) * N := by ring
      _ ≤ 2 ^ 126 * N := Nat.mul_le_mul_right _ hz1
      _ < 2 ^ 126 * (d * 2 ^ 64) := Nat.mul_lt_mul_of_pos_left hN (by positivity)
      _ = d * (2 ^ 64 * 2 ^ 126) := by ring
  exact Nat.lt_of_mul_lt_mul_left b

/-- "An internal node divides one numerator `N < dH` by its normalized top limb `d` with the
uncorrected Newton reciprocal `z`: the digit `q = ⌊4zN/H^2⌋` never exceeds `⌊N/d⌋` and falls
below `N/d` by less than `1 + 12N/H^2`." The contract for Rust
`arith::normalized_quotient` (used by `strict_tree::rounded_pair`), in integers:
`q ≤ ⌊N/d⌋`, `qd ≤ N` and `H^2 N < H^2 (qd + d) + 12 N d`. -/
theorem quotient_digit_lower (N d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64)
    (hN : N < d * 2 ^ 64) :
    normalizedQuotient N d ≤ N / d ∧ normalizedQuotient N d * d ≤ N ∧
      2 ^ 128 * N < 2 ^ 128 * (normalizedQuotient N d * d + d) + 12 * N * d := by
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) h1
  obtain ⟨hz1, hz2⟩ := shortNewton_nat d h1 h2
  rw [normalizedQuotient_eq N d h1 h2 hN]
  set z := shortNewton d
  set q := z * N / 2 ^ 126
  have hq1 : q * 2 ^ 126 ≤ z * N := Nat.div_mul_le_self _ _
  have hq2 : z * N < (q + 1) * 2 ^ 126 := by
    rw [← Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hqd : q * d ≤ N := by
    have C : q * 2 ^ 126 * d ≤ z * N * d := Nat.mul_le_mul_right _ hq1
    have D : d * z * N ≤ 2 ^ 126 * N := Nat.mul_le_mul_right _ hz1
    have E : 2 ^ 126 * (q * d) ≤ 2 ^ 126 * N := by
      calc 2 ^ 126 * (q * d) = q * 2 ^ 126 * d := by ring
        _ ≤ z * N * d := C
        _ = d * z * N := by ring
        _ ≤ 2 ^ 126 * N := D
    exact Nat.le_of_mul_le_mul_left E (by positivity)
  refine ⟨(Nat.le_div_iff_mul_le hd0).2 hqd, hqd, ?_⟩
  have A : 2 ^ 126 * N ≤ (d * z + 3 * d) * N := Nat.mul_le_mul_right _ hz2.le
  have B : d * (z * N) < d * ((q + 1) * 2 ^ 126) := Nat.mul_lt_mul_of_pos_left hq2 hd0
  have e1 : (d * z + 3 * d) * N = d * (z * N) + 3 * (N * d) := by ring
  have e2 : d * ((q + 1) * 2 ^ 126) = 2 ^ 126 * (q * d + d) := by ring
  rw [e1] at A
  rw [e2] at B
  have e3 : (2 : ℕ) ^ 128 = 4 * 2 ^ 126 := by norm_num
  rw [e3]
  generalize d * (z * N) = X at A B
  generalize q * d + d = Y at B ⊢
  generalize (2 : ℕ) ^ 126 = K at A B ⊢
  have e4 : 12 * N * d = 4 * (3 * (N * d)) := by ring
  rw [e4]
  generalize N * d = W at A ⊢
  nlinarith

end FalconQ64.Math
