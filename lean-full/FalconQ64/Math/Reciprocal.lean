/-
Internal-node reciprocal and quotient digit, Appendix B.1 of the full paper.
Notation: H = 2^64, B = 2^63, Z = 2^126/d, v = d/2^63, w = 2^-35,
ε = 5 · 2^-34. The seed s satisfies s = Z(1 + e_s).

The functions in FalconQ64.Spec.Reciprocal model short_seed, short_newton
and normalized_quotient from preparation/arith.rs. At internal nodes the
digit is the lower estimate ⌊4zN/H²⌋ with no remainder correction.

Proof path:
  seedRoot_eq_affineSeed        the Spec seed line is Math.affineSeed
  seedE_raise, seedE_argument    raised by less than 2w, magnitude < 121/2048
  seed_floors_strict            the four losses in [0, w)
  seed_residual_identity        direct expansion of 1 - (1 - y)P
  seedPoly_residual             residual in [0, 10w) and 0 < P ≤ 16/15
  seed_relative_error_signed    -10w < e_s < 3w
  reciprocal_seed_bound        |e_s| < ε for the final Newton step
  preinvZ_deficit               0 ≤ Z - z < Bε² + 2 + ε < 3
  shortNewton_nat              0 ≤ 2^128/d - 4z < 12
  normalizedQuotient_eq        normalized_quotient N d = ⌊4zN/H²⌋ for N < dH
  quotient_digit_lower         q ≤ ⌊N/d⌋ and N/d - q < 1 + 12N/H²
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
    rw [ite_eq_left hc, hm]
  · have h2 : (T + 2 ^ (k + 1)) % 2 ^ (k + 1) = T + 2 ^ (k + 1) :=
      Int.emod_eq_of_lt (by rw [hp]; linarith) (by linarith)
    have h0 : T % 2 ^ (k + 1) = T + 2 ^ (k + 1) := by rw [← Int.add_emod_right, h2]
    rw [h0] at hm
    have hc : ¬ (w % 2 ^ (k + 1) < 2 ^ k) := by
      intro h
      have : ((w % 2 ^ (k + 1) : ℕ) : ℤ) < 2 ^ k := by exact_mod_cast h
      rw [hm, hp] at this
      linarith
    rw [ite_eq_right hc, hm]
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

/-- Ideal residual of the affine line, before the two Q35 truncations. -/
theorem seedArg_sharp (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    |seedArg d| < 1 / 17 + 3 / 2 ^ 21 := by
  have e : seedArg d = 1 - (d : ℚ) / 2 ^ 63 * ((affineSeed d : ℚ) / 2 ^ 21) := by
    rw [seedArg, seedRoot_eq_affineSeed]
    ring
  rw [e]
  exact affineSeed_ideal d h1 h2

theorem seedArg_abs (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) : |seedArg d| ≤ 121 / 2048 :=
  (seedArg_sharp d h1 h2).le.trans (by norm_num)

/-- Appendix B.1 bounds the *computed* argument by `121 / 2048`,
including both Q35 floors on top of the error of the line. -/
theorem seedE_argument (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    |seedT d| < 1 / 17 + 3 / 2 ^ 21 + 2 / 2 ^ 35 ∧
    1 / 17 + 3 / 2 ^ 21 + 2 / 2 ^ 35 < (121 / 2048 : ℚ) := by
  obtain ⟨h0, h⟩ := seedE_raise d h1 h2
  refine ⟨?_, by norm_num⟩
  calc
    |seedT d| = |seedArg d + (seedT d - seedArg d)| := by rw [add_sub_cancel]
    _ ≤ |seedArg d| + |seedT d - seedArg d| := abs_add_le _ _
    _ < _ := by
      rw [abs_of_nonneg h0]
      exact add_lt_add (seedArg_sharp d h1 h2) h

theorem seedE_abs (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    |seedT d| < 121 / 2048 := by
  obtain ⟨h, h'⟩ := seedE_argument d h1 h2
  exact h.trans h'

/-- The wider bound used for the signed-word range checks. -/
theorem seedE_small (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    |seedT d| < 1 / 16 := (seedE_abs d h1 h2).trans (by norm_num)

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
-- and the total in the earlier geometric-series estimate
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

/-- The four strictly bounded amounts discarded in `short_seed`. The last
discarded amount comes from `first * e4` because the other terms of the
expanded product are already exact multiples of the grid spacing. -/
theorem seed_floors_strict (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    let y := seedT d
    let a := (seedE2 d : ℚ) / 2 ^ 35
    let b := (seedE3 d : ℚ) / 2 ^ 35
    let c := (seedE4 d : ℚ) / 2 ^ 35
    let P := (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35
    |y| < 121 / 2048 ∧ 0 ≤ a ∧ 0 ≤ c ∧
    (0 ≤ y ^ 2 - a ∧ y ^ 2 - a < 1 / 2 ^ 35) ∧
    (0 ≤ y * a - b ∧ y * a - b < 1 / 2 ^ 35) ∧
    (0 ≤ a ^ 2 - c ∧ a ^ 2 - c < 1 / 2 ^ 35) ∧
    (0 ≤ (1 + y + a + b) * (1 + c) - P ∧
      (1 + y + a + b) * (1 + c) - P < 1 / 2 ^ 35) := by
  intro y a b c P
  have e2nn : 0 ≤ seedE2 d := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
  have e4nn : 0 ≤ seedE4 d := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
  refine ⟨seedE_abs d h1 h2, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · exact q35_step (seedE d * seedE d) (y ^ 2) (by dsimp [y, seedT]; push_cast; ring)
  · exact q35_step (seedE d * seedE2 d) (y * a) (by dsimp [y, a, seedT]; push_cast; ring)
  · exact q35_step (seedE2 d * seedE2 d) (a ^ 2) (by dsimp [a]; push_cast; ring)
  · have e : (1 + y + a + b) * (1 + c) - P =
        (y + a + b) * c - ((seedFirst d * seedE4 d / 2 ^ 35 : ℤ) : ℚ) / 2 ^ 35 := by
      dsimp only [y, a, b, c, P, seedT]
      unfold seedCorrection seedFirst
      push_cast
      ring
    rw [e]
    exact q35_step (seedFirst d * seedE4 d) ((y + a + b) * c) (by
      dsimp [y, a, b, c, seedT]; unfold seedFirst; push_cast; ring)

/-! ### Appendix B.1. Direct residual on the computed Q35 argument -/

/-- The exact identity for the four discarded quantities. It holds even
when the computed residual `y` and the rounded cube `b` are negative. -/
theorem seed_residual_identity (y a b c P : ℚ) :
    let δ₂ := y ^ 2 - a
    let δ₃ := y * a - b
    let δ₄ := a ^ 2 - c
    let δP := (1 + y + a + b) * (1 + c) - P
    1 - (1 - y) * P =
      c ^ 2 + (1 + c) * ((1 + a) * δ₂ + (1 - y) * δ₃ + δ₄) + (1 - y) * δP := by
  dsimp only
  ring

/-- Each coefficient of a floor loss is strictly between zero and `9 / 8`. -/
theorem seed_residual_coefficients (y a c : ℚ) (hy : |y| < 121 / 2048)
    (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (ha : a ≤ y ^ 2) (hc : c ≤ a ^ 2) :
    (0 < (1 + c) * (1 + a) ∧ (1 + c) * (1 + a) < 9 / 8) ∧
    (0 < (1 + c) * (1 - y) ∧ (1 + c) * (1 - y) < 9 / 8) ∧
    (0 < 1 + c ∧ 1 + c < 9 / 8) ∧
    (0 < 1 - y ∧ 1 - y < 9 / 8) := by
  have small : |y| ≤ 1 / 16 := hy.le.trans (by norm_num)
  have a2 : a ≤ (1 / 16) ^ 2 := by
    apply ha.trans
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) small _
  have c4 : c ≤ (1 / 16) ^ 4 :=
    hc.trans ((pow_le_pow_left₀ ha0 a2 2).trans (by norm_num))
  obtain ⟨yl, yu⟩ := abs_le.mp small
  have yp : 0 < 1 - y := by linarith only [yu]
  have cp : 0 < 1 + c := by positivity
  have ca : (1 + c) * (1 + a) ≤ (1 + (1 / 16) ^ 4) * (1 + (1 / 16) ^ 2) :=
    mul_le_mul (by linarith only [c4]) (by linarith only [a2]) (by positivity) (by norm_num)
  have cy : (1 + c) * (1 - y) ≤ (1 + (1 / 16) ^ 4) * (1 + 1 / 16) :=
    mul_le_mul (by linarith only [c4]) (by linarith only [yl]) yp.le (by norm_num)
  exact ⟨⟨by positivity, ca.trans_lt (by norm_num)⟩,
    ⟨mul_pos cp yp, cy.trans_lt (by norm_num)⟩,
    ⟨cp, by linarith only [c4]⟩, ⟨yp, by linarith only [yl]⟩⟩

/-- The part left after the four floor losses satisfies
`c² ≤ y⁸ ≤ (121/2048)⁸ < (11/2) · 2⁻³⁵`. -/
theorem seed_residual_tail (y a c : ℚ) (hy : |y| < 121 / 2048)
    (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (ha : a ≤ y ^ 2) (hc : c ≤ a ^ 2) :
    c ^ 2 ≤ y ^ 8 ∧ y ^ 8 ≤ (121 / 2048) ^ 8 ∧
    (121 / 2048 : ℚ) ^ 8 < (11 / 2) / 2 ^ 35 := by
  refine ⟨?_, ?_, by norm_num⟩
  · calc
      _ ≤ ((y ^ 2) ^ 2) ^ 2 :=
        pow_le_pow_left₀ hc0 (hc.trans (pow_le_pow_left₀ ha0 ha 2)) 2
      _ = _ := by ring
  · rw [← abs_of_nonneg (by positivity : 0 ≤ y ^ 8), abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hy.le _

private theorem seed_weighted_loss {t δ : ℚ} (ht : 0 < t ∧ t < 9 / 8)
    (hδ : 0 ≤ δ ∧ δ < 1 / 2 ^ 35) :
    0 ≤ t * δ ∧ t * δ < 9 / 8 / 2 ^ 35 := by
  refine ⟨mul_nonneg ht.1.le hδ.1, ?_⟩
  calc
    _ < t * (1 / 2 ^ 35) := mul_lt_mul_of_pos_left hδ.2 ht.1
    _ < _ := by linarith only [ht.2]

/-- Four losses of less than `(9/8)w` and a tail below `(11/2)w` give
`0 ≤ 1-(1-y)P < 10w`. The sign also bounds the rounded product itself.
The final inequality keeps the numerical tail for the earlier interface. -/
theorem seed_residual_bounds (y a b c P : ℚ) (hy : |y| < 121 / 2048)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h₂ : 0 ≤ y ^ 2 - a ∧ y ^ 2 - a < 1 / 2 ^ 35)
    (h₃ : 0 ≤ y * a - b ∧ y * a - b < 1 / 2 ^ 35)
    (h₄ : 0 ≤ a ^ 2 - c ∧ a ^ 2 - c < 1 / 2 ^ 35)
    (hP : 0 ≤ (1 + y + a + b) * (1 + c) - P ∧
      (1 + y + a + b) * (1 + c) - P < 1 / 2 ^ 35) :
    0 ≤ 1 - (1 - y) * P ∧ 1 - (1 - y) * P < 10 / 2 ^ 35 ∧
    0 < P ∧ P ≤ 16 / 15 ∧
    1 - (1 - y) * P < (121 / 2048) ^ 8 + (9 / 2) / 2 ^ 35 := by
  have hya := sub_nonneg.mp h₂.1
  have hac := sub_nonneg.mp h₄.1
  obtain ⟨t₂, t₃, t₄, tP⟩ := seed_residual_coefficients y a c hy ha hc hya hac
  obtain ⟨hcy, hy₈, htail⟩ := seed_residual_tail y a c hy ha hc hya hac
  obtain ⟨l₂, u₂⟩ := seed_weighted_loss t₂ h₂
  obtain ⟨l₃, u₃⟩ := seed_weighted_loss t₃ h₃
  obtain ⟨l₄, u₄⟩ := seed_weighted_loss t₄ h₄
  obtain ⟨lP, uP⟩ := seed_weighted_loss tP hP
  have loss : 0 ≤ 1 - (1 - y) * P ∧
      1 - (1 - y) * P < c ^ 2 + (9 / 2) / 2 ^ 35 := by
    rw [seed_residual_identity]
    constructor
    · linarith only [sq_nonneg c, l₂, l₃, l₄, lP]
    · linarith only [u₂, u₃, u₄, uP]
  have upper : 1 - (1 - y) * P < 10 / 2 ^ 35 := by
    linarith only [loss.2, hcy, hy₈, htail]
  have hp : 0 < P := pos_of_mul_pos_right (by linarith only [upper] : 0 < (1 - y) * P) tP.1.le
  have ym : 15 / 16 ≤ 1 - y := by linarith only [(abs_lt.mp hy).2]
  have hp' : P ≤ 16 / 15 := by
    linarith only [loss.1, mul_le_mul_of_nonneg_right ym hp.le]
  exact ⟨loss.1, upper, hp, hp', by linarith only [loss.2, hcy, hy₈]⟩

/-- The residual estimate for the actual signed Q35 operations in `short_seed`. -/
theorem seedPoly_residual (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    let y := seedT d
    let P := (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35
    0 ≤ 1 - (1 - y) * P ∧ 1 - (1 - y) * P < 10 / 2 ^ 35 ∧
    0 < P ∧ P ≤ 16 / 15 ∧
    1 - (1 - y) * P < (121 / 2048) ^ 8 + (9 / 2) / 2 ^ 35 := by
  obtain ⟨hy, ha, hc, h₂, h₃, h₄, hP⟩ := seed_floors_strict d h1 h2
  exact seed_residual_bounds _ _ _ _ _ hy ha hc h₂ h₃ h₄ hP

/-! ### Compatibility estimates for the factored geometric series -/

/-- The original interface for the two factors and their product. -/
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
  obtain ⟨ha, sp, wp, S1, S2, S3, S4⟩ := seed_floors_strict d h1 h2
  have E3 : (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35 = 1 + (a + s + c) + w + g := by
    dsimp [a, s, c, w, g, seedT]
    unfold seedCorrection seedFirst
    push_cast
    ring
  refine ⟨ha.le.trans (by norm_num), sp, wp, ?_, ⟨S2.1, S2.2.le⟩, ?_, ?_, ?_, ?_, E3⟩
  · rw [← sq]; exact ⟨S1.1, S1.2.le⟩
  · rw [← sq]; exact ⟨S3.1, S3.2.le⟩
  · rw [show (a + s + c) * w - g =
      (1 + a + s + c) * (1 + w) - (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35 by rw [E3]; ring]
    exact S4
  · dsimp [a, s, c, seedT]; unfold seedFirst; push_cast; ring
  · dsimp [w]; field_simp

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
  obtain ⟨-, -, q1, qp, -⟩ := seedPoly_residual d h1 h2
  have q2 : (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35 < 2 := qp.trans_lt (by norm_num)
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

/-- Split the relative error into the increase of the argument and the
nonnegative residual. Only the former contributes to the upper bound. -/
theorem seedRel_decomposition (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    let P := (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35
    seedRel d = (seedT d - seedArg d) * P - (1 - (1 - seedT d) * P) := by
  intro P
  rw [seedRel, shortSeed_cast d h1 h2]
  dsimp only [P, seedArg]
  ring

private theorem seedRel_bounds (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    (-10 / 2 ^ 35 < seedRel d ∧ seedRel d < 3 / 2 ^ 35) ∧
    -((121 / 2048) ^ 8 + (9 / 2) / 2 ^ 35) < seedRel d := by
  let P := (2 ^ 35 + (seedCorrection d : ℚ)) / 2 ^ 35
  obtain ⟨r0, r10, p0, p1, rsharp⟩ := seedPoly_residual d h1 h2
  obtain ⟨t0, t1⟩ := seedE_raise d h1 h2
  have step0 : 0 ≤ (seedT d - seedArg d) * P := mul_nonneg t0 p0.le
  have step1 : (seedT d - seedArg d) * P < 3 / 2 ^ 35 := by
    calc
      _ < (2 / 2 ^ 35) * P := mul_lt_mul_of_pos_right t1 p0
      _ ≤ (2 / 2 ^ 35) * (16 / 15) := mul_le_mul_of_nonneg_left p1 (by positivity)
      _ < _ := by norm_num
  dsimp only [P] at step0 step1
  rw [seedRel_decomposition d h1 h2]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith only [step0, r10]
  · linarith only [step1, r0]
  · linarith only [step0, rsharp]

/-- Appendix B.1, with `w = 2⁻³⁵`, gives the asymmetric bounds
`-10w < e_s < 3w` directly on the implemented seed. -/
theorem seed_relative_error_signed (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    -10 / 2 ^ 35 < seedRel d ∧ seedRel d < 3 / 2 ^ 35 :=
  (seedRel_bounds d h1 h2).1

/-- Compatibility bounds, using the unrounded upper bound on the eighth power. -/
theorem seed_relative_error (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    -((121 / 2048) ^ 8 + (1 + 121 / 2048) * (17 / 4) / 2 ^ 35) ≤ seedRel d ∧
    seedRel d ≤ 4 * (1 + 121 / 2048) / 2 ^ 35 := by
  obtain ⟨⟨-, hi⟩, lo⟩ := seedRel_bounds d h1 h2
  exact ⟨le_trans (by norm_num) lo.le, le_trans hi.le (by norm_num)⟩

/-- The initial error used by the final Newton step at internal nodes. -/
theorem reciprocal_seed_bound (d : ℕ) (h1 : 2 ^ 63 ≤ d) (h2 : d < 2 ^ 64) :
    |seedRel d| < 5 / 2 ^ 34 := by
  obtain ⟨lo, hi⟩ := seed_relative_error_signed d h1 h2
  rw [abs_lt]
  exact ⟨lt_of_le_of_lt (by norm_num) lo, lt_of_lt_of_le hi (by norm_num)⟩

/-! ### Final Newton step at internal nodes -/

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
  unfold preinvProduct
  exact Nat.mod_lt _ (lt_trans (by positivity : (0 : ℕ) < 2 ^ 63) (lt_of_le_of_lt h1 h2))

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
