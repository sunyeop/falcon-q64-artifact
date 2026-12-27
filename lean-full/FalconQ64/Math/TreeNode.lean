/-
Proposition `prop:newton-work` for the Rust node step `rounded_pair`.
Full paper, Proposition 1 and Appendix A.4.
The computed magnitude `ρ` satisfies `−(1+12|r|)u < ρ − |r| < 2|r|u` for `x ≠ y` and is zero
for `x = y`. Both represented children lie between the two inputs.
Appendix A.4 (eq. `prep-recur`) uses S = X+Y,
M = min(X,Y), p = (S−2M)/S, 16H < X,Y < 2^24 H, the normalizing shift, d = ⌊S2^k/H⌋ ≥ H/2, the
shifted numerator (S−2M)2^k < Hd, the quotient T from the uncorrected Newton reciprocal, left
child ⌊S/2⌋, right child M + R(MT/H) with MT/H ≤ S−2M, relative error below 13u/2 before the last
rounding; §`sec:expansion-word-ranges`: 1 − p = 2M/S > 2^-20, so T/H < 1 − 2u; the signed node
product rounds to magnitude strictly below one.
Rust: `preparation::strict_tree::rounded_pair`, `arith::rounded_product`.
Spec: `FalconQ64.Spec.TreeNode` (`roundedPair` and its line definitions).
Python: an independent oracle of the node step.

Admitted inputs (explicit hypotheses): `16 * 2^64 < x < 2^88` and the same for `y`, i.e. the
root word interval `DIAGONAL_MIN < x < DIAGONAL_MAX` (`preparation/mod.rs`, checked in
`strict_tree::build`), which `pair_children_admitted` propagates down the tree.
For the node word: `|phase| < 2^64` (comment in `rounded_pair`; the PHASE table entries
satisfy it, a fact about the table left to the caller) and `compact ≤ 1`; the code uses the compact cell,
`compact = 1`.

Rounding (code, arith.rs header): R(x) = ⌊x + 1/2⌋ (ties up).
Proof route: the child bounds in integers (`pair_floor_bounds`, `pair_sum_split`,
`pair_rounding_nat`), the quotient estimate in `pair_eta_upper`, the harmonic
increment in `pair_harmonic_step` and the node word by `nodeWord_eq` (two's complement cases) and `tn_round_floor`.
-/
import FalconQ64.Spec.TreeNode
import FalconQ64.Math.Reciprocal
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.IntervalCases

namespace FalconQ64.Math

open FalconQ64.Spec FalconQ64.Spec.TreeNode

/-! ### Helper lemmas (bit masks, logarithm) -/

theorem tn_mask_true : FalconQ64.Spec.InvSqrt.mask true = 2 ^ 64 - 1 := by
  unfold FalconQ64.Spec.InvSqrt.mask; norm_num

theorem tn_mask_false : FalconQ64.Spec.InvSqrt.mask false = 0 := by
  unfold FalconQ64.Spec.InvSqrt.mask; norm_num

theorem tn_selectionMask_eq (b : Bool) :
    FalconQ64.Spec.InvSqrt.selectionMask b = if b then 2 ^ 128 - 1 else 0 := by
  unfold FalconQ64.Spec.InvSqrt.selectionMask
  cases b
  · rw [tn_mask_false]; simp
  · rw [tn_mask_true]; decide +kernel

theorem tn_select_ones (keep take : ℕ) (hk : keep < 2 ^ 128) (ht : take < 2 ^ 128) :
    FalconQ64.Spec.InvSqrt.select keep take (2 ^ 128 - 1) = take := by
  unfold FalconQ64.Spec.InvSqrt.select
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hk ht),
    ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem tn_select_zero (keep take : ℕ) : FalconQ64.Spec.InvSqrt.select keep take 0 = keep := by
  unfold FalconQ64.Spec.InvSqrt.select
  simp

theorem tn_select_mask (b : Bool) (keep take : ℕ) (hk : keep < 2 ^ 128) (ht : take < 2 ^ 128) :
    FalconQ64.Spec.InvSqrt.select keep take (FalconQ64.Spec.InvSqrt.selectionMask b) =
      if b then take else keep := by
  rw [tn_selectionMask_eq]
  cases b
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact tn_select_zero keep take
  · rw [ite_eq_left rfl, ite_eq_left rfl]; exact tn_select_ones keep take hk ht

/-- `x ^^^ (2^n − 1) = 2^n − 1 − x` below `2^n`. -/
theorem tn_xor_ones (n x : ℕ) (hx : x < 2 ^ n) : x ^^^ (2 ^ n - 1) = 2 ^ n - 1 - x := by
  have h := @BitVec.toNat_not n (BitVec.ofNat n x)
  rw [BitVec.not_def, BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx] at h
  rw [Nat.xor_comm]; exact h

/-- Logarithm facts for a sum with a nonzero top limb. -/
theorem tn_log_facts (s : ℕ) (h1 : 2 ^ 64 ≤ s) (h2 : s < 2 ^ 128) :
    64 ≤ Nat.log 2 s ∧ Nat.log 2 s ≤ 127 ∧ 2 ^ Nat.log 2 s ≤ s ∧ s < 2 ^ (Nat.log 2 s + 1) := by
  have a := Nat.pow_log_le_self 2 (show s ≠ 0 by omega)
  have b := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s
  refine ⟨?_, ?_, a, b⟩
  · by_contra h
    have : 2 ^ (Nat.log 2 s + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · by_contra h
    have : 2 ^ 128 ≤ 2 ^ Nat.log 2 s := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-! ### Exact values of the line definitions -/

/-- `rounded_product` is `R(x t / 2^64)` with ties up (arith.rs doc comment), for all inputs. -/
theorem roundedProduct_eq (x t : ℕ) : roundedProduct x t = (x * t + 2 ^ 63) / 2 ^ 64 := by
  unfold roundedProduct FalconQ64.Spec.InvSqrt.roundUp
  have hx := Nat.div_add_mod x (2 ^ 64)
  have e : x * t = 2 ^ 64 * (x / 2 ^ 64 * t) + x % 2 ^ 64 * t := by
    conv_lhs => rw [← hx]
    ring
  rw [e]
  generalize x / 2 ^ 64 * t = C
  generalize x % 2 ^ 64 * t = B
  simp only [Bool.not_false, Bool.and_true]
  split_ifs with h <;> simp only [Bool.or_eq_true, decide_eq_true_eq] at h <;> omega

/-- `select(y, x, selection_mask(x < y))` is the smaller input. -/
theorem pairSmaller_eq (x y : ℕ) (hx : x < 2 ^ 128) (hy : y < 2 ^ 128) :
    pairSmaller x y = min x y := by
  unfold pairSmaller pairSwap
  rw [tn_select_mask _ y x hy hx]
  by_cases h : x < y
  · simp [h, min_eq_left h.le]
  · simp [h, min_eq_right (not_lt.1 h)]

/-- The normalizing shift is `127 − ⌊log₂ S⌋` once the top limb of `S` is nonzero. -/
theorem pairShift_eq (x y : ℕ) (h1 : 2 ^ 64 ≤ x + y) (h2 : x + y < 2 ^ 128) :
    pairShift x y = 127 - Nat.log 2 (x + y) := by
  obtain ⟨l1, l2, l3, l4⟩ := tn_log_facts (x + y) h1 h2
  set L := Nat.log 2 (x + y)
  unfold pairShift pairSum leadingZeros64
  have htop : (x + y) / 2 ^ 64 % 2 ^ 64 = (x + y) / 2 ^ 64 :=
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).2 (by
      calc x + y < 2 ^ 128 := h2
        _ = 2 ^ 64 * 2 ^ 64 := by norm_num))
  rw [htop]
  set top := (x + y) / 2 ^ 64
  have hlo : 2 ^ (L - 64) ≤ top := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, Nat.sub_add_cancel l1]; exact l3
  have hhi : top < 2 ^ (L - 64 + 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    calc x + y < 2 ^ (L + 1) := l4
      _ = 2 ^ (L - 64 + 1 + 64) := by congr 1; omega
  have hor1 : top ≤ top ||| 1 := Nat.left_le_or
  have hor2 : top ||| 1 < 2 ^ (L - 64 + 1) :=
    Nat.or_lt_two_pow hhi (Nat.one_lt_two_pow (by omega))
  have hne : top ||| 1 ≠ 0 := by
    have : 1 ≤ 2 ^ (L - 64) := Nat.one_le_two_pow
    omega
  rw [ite_eq_right hne]
  have hlog : Nat.log 2 (top ||| 1) = L - 64 :=
    Nat.log_eq_of_pow_le_of_lt_pow (le_trans hlo hor1) hor2
  rw [hlog]
  omega

/-- The shifted sum is normalized: `2^127 ≤ S 2^k < 2^128` (no bit is lost by `<<`). -/
theorem pair_sum_shift (x y : ℕ) (h1 : 2 ^ 64 ≤ x + y) (h2 : x + y < 2 ^ 128) :
    2 ^ 127 ≤ (x + y) * 2 ^ pairShift x y ∧ (x + y) * 2 ^ pairShift x y < 2 ^ 128 := by
  obtain ⟨l1, l2, l3, l4⟩ := tn_log_facts (x + y) h1 h2
  rw [pairShift_eq x y h1 h2]
  set L := Nat.log 2 (x + y)
  constructor
  · calc 2 ^ 127 = 2 ^ L * 2 ^ (127 - L) := by rw [← pow_add]; congr 1; omega
      _ ≤ (x + y) * 2 ^ (127 - L) := Nat.mul_le_mul_right _ l3
  · calc (x + y) * 2 ^ (127 - L) < 2 ^ (L + 1) * 2 ^ (127 - L) :=
          Nat.mul_lt_mul_of_pos_right l4 (by positivity)
      _ = 2 ^ 128 := by rw [← pow_add]; congr 1; omega

/-- The divisor is the top limb of the normalized sum, `d = ⌊S 2^k / H⌋ ∈ [2^63, 2^64)`. -/
theorem pair_divisor_eq (x y : ℕ) (h1 : 2 ^ 64 ≤ x + y) (h2 : x + y < 2 ^ 128) :
    pairDivisor x y = (x + y) * 2 ^ pairShift x y / 2 ^ 64 ∧
      2 ^ 63 ≤ pairDivisor x y ∧ pairDivisor x y < 2 ^ 64 := by
  obtain ⟨s1, s2⟩ := pair_sum_shift x y h1 h2
  have hlt : (x + y) * 2 ^ pairShift x y / 2 ^ 64 < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (by
      calc _ < 2 ^ 128 := s2
        _ = 2 ^ 64 * 2 ^ 64 := by norm_num)
  have heq : pairDivisor x y = (x + y) * 2 ^ pairShift x y / 2 ^ 64 := by
    unfold pairDivisor pairSum
    rw [Nat.mod_eq_of_lt s2, Nat.mod_eq_of_lt hlt]
  refine ⟨heq, ?_, heq ▸ hlt⟩
  rw [heq, Nat.le_div_iff_mul_le (by positivity)]
  calc 2 ^ 63 * 2 ^ 64 = 2 ^ 127 := by norm_num
    _ ≤ _ := s1

/-- The numerator is the shifted difference `(max − min) 2^k` (no bit is lost by `<<`). -/
theorem pair_numerator_eq (x y : ℕ) (h1 : 2 ^ 64 ≤ x + y) (h2 : x + y < 2 ^ 128) :
    pairNumerator x y = (max x y - min x y) * 2 ^ pairShift x y := by
  obtain ⟨s1, s2⟩ := pair_sum_shift x y h1 h2
  have hd : pairDelta x y = max x y - min x y := by
    unfold pairDelta pairSum
    rw [pairSmaller_eq x y (by omega) (by omega)]
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]; omega
    · rw [min_eq_right h, max_eq_left h]; omega
  unfold pairNumerator
  rw [hd]
  apply Nat.mod_eq_of_lt
  calc (max x y - min x y) * 2 ^ pairShift x y ≤ (x + y) * 2 ^ pairShift x y := by
        apply Nat.mul_le_mul_right
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_right h]; omega
        · rw [min_eq_right h, max_eq_left h]; omega
    _ < 2 ^ 128 := s2

/-! ### The caller obligation of `normalized_quotient` -/

/-- Caller obligation `numerator < divisor * 2^64` of `normalized_quotient` (arith.rs doc
comment, `Math.quotient_digit_lower`), general form: it holds whenever both inputs are at
least `2^63` (`2M 2^k > e` with `e < H`). Without a lower bound on `min x y` it fails:
`x = 1`, `y = 2^127 + 4` gives `numerator ≥ d 2^64`. -/
theorem pair_numerator_lt_of (x y : ℕ) (hx : 2 ^ 63 ≤ x) (hy : 2 ^ 63 ≤ y)
    (h2 : x + y < 2 ^ 128) :
    pairNumerator x y < pairDivisor x y * 2 ^ 64 := by
  have h1 : 2 ^ 64 ≤ x + y := by omega
  rw [pair_numerator_eq x y h1 h2, (pair_divisor_eq x y h1 h2).1]
  have hP : 1 ≤ 2 ^ pairShift x y := Nat.one_le_two_pow
  have hA : 2 ^ 64 ≤ (x + y) * 2 ^ pairShift x y := le_trans h1 (Nat.le_mul_of_pos_right _ hP)
  generalize 2 ^ pairShift x y = P at hP hA ⊢
  have hm : 2 ^ 63 ≤ min x y := le_min hx hy
  have hsum : min x y + max x y = x + y := min_add_max x y
  have hmP : min x y ≤ min x y * P := Nat.le_mul_of_pos_right _ hP
  have hsub : (max x y - min x y) * P = (x + y) * P - 2 * (min x y * P) := by
    rw [Nat.sub_mul, ← hsum]
    have : min x y ≤ max x y := min_le_max
    rw [show (min x y + max x y) * P - 2 * (min x y * P) = max x y * P - min x y * P by
      rw [add_mul]; omega]
  rw [hsub]
  have hdm := Nat.div_add_mod ((x + y) * P) (2 ^ 64)
  have hmod := Nat.mod_lt ((x + y) * P) (show 0 < 2 ^ 64 by positivity)
  generalize (x + y) * P = A at hdm hmod hA ⊢
  generalize min x y * P = B at hmP ⊢
  omega

/-- The caller obligation on admitted inputs (the root interval, preserved down the tree). -/
theorem pair_numerator_lt (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    pairNumerator x y < pairDivisor x y * 2 ^ 64 :=
  pair_numerator_lt_of x y (by omega) (by omega) (by omega)

/-- Hence the quotient digit is a lower estimate of the floor `⌊(max − min) 2^k / d⌋`
(`Math.quotient_digit_lower`; the uncorrected Newton reciprocal). -/
theorem pair_ratio_le_floor (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    pairRatio x y ≤ pairNumerator x y / pairDivisor x y := by
  obtain ⟨_, d1, d2⟩ := pair_divisor_eq x y (by omega) (by omega)
  exact (quotient_digit_lower _ _ d1 d2 (pair_numerator_lt x y hx1 hx2 hy1 hy2)).1

/-- Bounds of the quotient digit, with the numerator `N = (max − min) 2^k` in closed form:
`T d ≤ N` and `H^2 N < H^2 (T d + d) + 12 N d`. -/
theorem pair_floor_bounds (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    pairRatio x y * pairDivisor x y ≤ (max x y - min x y) * 2 ^ pairShift x y ∧
      2 ^ 128 * ((max x y - min x y) * 2 ^ pairShift x y) <
        2 ^ 128 * (pairRatio x y * pairDivisor x y + pairDivisor x y) +
          12 * ((max x y - min x y) * 2 ^ pairShift x y) * pairDivisor x y := by
  obtain ⟨_, d1, d2⟩ := pair_divisor_eq x y (by omega) (by omega)
  obtain ⟨_, a, b⟩ := quotient_digit_lower _ _ d1 d2 (pair_numerator_lt x y hx1 hx2 hy1 hy2)
  have a' : pairRatio x y * pairDivisor x y ≤ pairNumerator x y := a
  have b' : 2 ^ 128 * pairNumerator x y <
      2 ^ 128 * (pairRatio x y * pairDivisor x y + pairDivisor x y) +
        12 * pairNumerator x y * pairDivisor x y := b
  rw [pair_numerator_eq x y (by omega) (by omega)] at a' b'
  exact ⟨a', b'⟩

/-- The normalization remainder: `S 2^k = H d + e` with `e < H`. -/
theorem pair_sum_split (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    (x + y) * 2 ^ pairShift x y =
      2 ^ 64 * pairDivisor x y + (x + y) * 2 ^ pairShift x y % 2 ^ 64 := by
  rw [(pair_divisor_eq x y (by omega) (by omega)).1]
  exact (Nat.div_add_mod _ _).symm

/-! ### Proposition `prop:newton-work`, first sentence: the quotient estimate -/

/-- Proposition `prop:newton-work`, `x = y`: the computed magnitude is zero. -/
theorem pair_ratio_eq_zero (x : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88) :
    pairRatio x x = 0 := by
  have h := pair_ratio_le_floor x x hx1 hx2 hx1 hx2
  rw [pair_numerator_eq x x (by omega) (by omega)] at h
  simpa using h

/-- The two integer inequalities behind Proposition `prop:newton-work`: `H δ < (T+1) S + 12 δ` and
`T S < (H + 2) δ` for `δ = max − min > 0`. -/
theorem pair_rounding_nat (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    ((2 : ℚ) ^ 64 * ((max x y - min x y : ℕ) : ℚ) <
        ((pairRatio x y : ℚ) + 1) * ((x : ℚ) + y) + 12 * ((max x y - min x y : ℕ) : ℚ)) ∧
      ((max x y - min x y : ℕ) ≠ 0 →
        (pairRatio x y : ℚ) * ((x : ℚ) + y) < ((2 : ℚ) ^ 64 + 2) * ((max x y - min x y : ℕ) : ℚ)) := by
  obtain ⟨f1, f2⟩ := pair_floor_bounds x y hx1 hx2 hy1 hy2
  have hsplit := pair_sum_split x y hx1 hx2 hy1 hy2
  obtain ⟨_, d1, d2⟩ := pair_divisor_eq x y (by omega) (by omega)
  have he := Nat.mod_lt ((x + y) * 2 ^ pairShift x y) (show 0 < 2 ^ 64 by positivity)
  set P := 2 ^ pairShift x y
  set e := (x + y) * P % 2 ^ 64
  set d := pairDivisor x y
  set T := pairRatio x y
  set δ := max x y - min x y
  have qf1 : (T : ℚ) * d ≤ δ * P := by exact_mod_cast f1
  have qf2 : (2 : ℚ) ^ 128 * (δ * P) < 2 ^ 128 * (T * d + d) + 12 * (δ * P) * d := by
    exact_mod_cast f2
  have qs : ((x : ℚ) + y) * P = 2 ^ 64 * d + e := by exact_mod_cast hsplit
  have qe : (e : ℚ) < 2 ^ 64 := by exact_mod_cast he
  have qd1 : (2 : ℚ) ^ 63 ≤ d := by exact_mod_cast d1
  have qd2 : (d : ℚ) < 2 ^ 64 := by exact_mod_cast d2
  have qe0 : (0 : ℚ) ≤ e := Nat.cast_nonneg e
  have qδ0 : (0 : ℚ) ≤ δ := Nat.cast_nonneg δ
  have qs0 : (0 : ℚ) < (x : ℚ) + y := by positivity
  have qd0 : (0 : ℚ) < d := by linarith [show (0 : ℚ) < 2 ^ 63 by positivity]
  constructor
  · -- Multiply `qf2` by `S`: `H^2 δ (H d + e) < H^2 (T+1) d S + 12 δ d (H d + e)`, where
    -- `H d + e ≤ H^2` and `H^2 δ H d ≤ H^2 δ (H d + e)`; divide by `H^2 d`.
    have a : (2 : ℚ) ^ 128 * (δ * (2 ^ 64 * d + e)) <
        2 ^ 128 * ((T + 1) * d * ((x : ℚ) + y)) + 12 * δ * d * (2 ^ 64 * d + e) := by
      have h := mul_lt_mul_of_pos_right qf2 qs0
      have e1 : (2 : ℚ) ^ 128 * (δ * P) * ((x : ℚ) + y) =
          2 ^ 128 * (δ * (((x : ℚ) + y) * P)) := by ring
      have e2 : ((2 : ℚ) ^ 128 * (T * d + d) + 12 * (δ * P) * d) * ((x : ℚ) + y) =
          2 ^ 128 * ((T + 1) * d * ((x : ℚ) + y)) + 12 * δ * d * (((x : ℚ) + y) * P) := by ring
      rw [e1, e2, qs] at h
      exact h
    have hHd : (2 : ℚ) ^ 64 * d + e ≤ 2 ^ 128 := by
      have : (2 : ℚ) ^ 64 * d + e < 2 ^ 64 * (d + 1) := by linarith
      have h1 : (d : ℚ) + 1 ≤ 2 ^ 64 := by
        have : d < 2 ^ 64 := d2
        have : d + 1 ≤ 2 ^ 64 := this
        exact_mod_cast this
      nlinarith
    have b : 12 * (δ : ℚ) * d * (2 ^ 64 * d + e) ≤ 12 * δ * d * 2 ^ 128 :=
      mul_le_mul_of_nonneg_left hHd (by positivity)
    have c : (2 : ℚ) ^ 128 * (δ * (2 ^ 64 * d)) ≤ 2 ^ 128 * (δ * (2 ^ 64 * d + e)) := by
      have : δ * (2 ^ 64 * (d : ℚ)) ≤ δ * (2 ^ 64 * d + e) :=
        mul_le_mul_of_nonneg_left (by linarith) qδ0
      linarith
    have key : (2 : ℚ) ^ 128 * d * (2 ^ 64 * δ) <
        2 ^ 128 * d * ((T + 1) * ((x : ℚ) + y) + 12 * δ) := by nlinarith
    exact lt_of_mul_lt_mul_left key (by positivity)
  · intro hne
    have qδ : (0 : ℚ) < δ := by exact_mod_cast Nat.pos_of_ne_zero hne
    have a : (T : ℚ) * d * ((x : ℚ) + y) ≤ δ * P * ((x : ℚ) + y) :=
      mul_le_mul_of_nonneg_right qf1 qs0.le
    have b : (δ : ℚ) * P * ((x : ℚ) + y) = δ * (2 ^ 64 * d) + δ * e := by
      rw [mul_assoc, mul_comm (P : ℚ), qs]; ring
    have c : (δ : ℚ) * e < δ * (2 * d) := by
      apply mul_lt_mul_of_pos_left _ qδ; linarith
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_right hcon qd0.le
    nlinarith

theorem tn_cast_max_sub_min (x y : ℕ) :
    (((max x y : ℕ) : ℚ) - (min x y : ℕ)) = ((max x y - min x y : ℕ) : ℚ) := by
  rw [Nat.cast_sub min_le_max]

/-- Proposition `prop:newton-work`, `x ≠ y`, in units of `u = 2^-64`: with `p = |x − y|/(x + y)`,
`−(1 + 12p) < T − H p < 2p` (`−(1+12p)u < T/H − p < 2pu`). -/
theorem pair_rounding_bound (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) (hne : x ≠ y) :
    -(1 + 12 * ((((max x y : ℕ) : ℚ) - (min x y : ℕ)) / ((x : ℚ) + y))) <
        (pairRatio x y : ℚ) - 2 ^ 64 * (((max x y : ℕ) : ℚ) - (min x y : ℕ)) / ((x : ℚ) + y) ∧
      (pairRatio x y : ℚ) - 2 ^ 64 * (((max x y : ℕ) : ℚ) - (min x y : ℕ)) / ((x : ℚ) + y) <
        2 * ((((max x y : ℕ) : ℚ) - (min x y : ℕ)) / ((x : ℚ) + y)) := by
  obtain ⟨a, b⟩ := pair_rounding_nat x y hx1 hx2 hy1 hy2
  have hδ : max x y - min x y ≠ 0 := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]; omega
    · rw [min_eq_right h, max_eq_left h]; omega
  have b := b hδ
  rw [tn_cast_max_sub_min]
  have qs0 : (0 : ℚ) < (x : ℚ) + y := by positivity
  set δ : ℚ := ((max x y - min x y : ℕ) : ℚ)
  set T : ℚ := (pairRatio x y : ℚ)
  constructor
  · have : 2 ^ 64 * δ / ((x : ℚ) + y) < T + 1 + 12 * (δ / ((x : ℚ) + y)) := by
      have e : T + 1 + 12 * (δ / ((x : ℚ) + y)) =
          ((T + 1) * ((x : ℚ) + y) + 12 * δ) / ((x : ℚ) + y) := by field_simp
      rw [e, div_lt_div_iff_of_pos_right qs0]; linarith
    linarith
  · have : T < (2 ^ 64 * δ + 2 * δ) / ((x : ℚ) + y) := by rw [lt_div_iff₀ qs0]; linarith
    have e : (2 ^ 64 * δ + 2 * δ) / ((x : ℚ) + y) =
        2 ^ 64 * δ / ((x : ℚ) + y) + 2 * (δ / ((x : ℚ) + y)) := by ring
    linarith

/-- Proposition `prop:newton-work` as printed: `−(1 + 12|r|)u < ρ − |r| < 2|r|u` for `x ≠ y`
(`ρ = T/H`, `|r| = p`), stated with `p ≤ 1` as `−13u < ρ − |r| < 2u`. -/
theorem pair_rounding_bound_paper (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) (hne : x ≠ y) :
    -(13 / 2 ^ 64 : ℚ) < (pairRatio x y : ℚ) / 2 ^ 64 - |(x : ℚ) - y| / ((x : ℚ) + y) ∧
      (pairRatio x y : ℚ) / 2 ^ 64 - |(x : ℚ) - y| / ((x : ℚ) + y) < 2 / 2 ^ 64 := by
  obtain ⟨a, b⟩ := pair_rounding_bound x y hx1 hx2 hy1 hy2 hne
  have habs : |(x : ℚ) - y| = ((max x y : ℕ) : ℚ) - (min x y : ℕ) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg]
      simp only [sub_nonneg]; exact_mod_cast h
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg]
      simp only [sub_nonneg]; exact_mod_cast h
  rw [habs]
  have qs0 : (0 : ℚ) < (x : ℚ) + y := by positivity
  set p : ℚ := (((max x y : ℕ) : ℚ) - (min x y : ℕ)) / ((x : ℚ) + y)
  have hp1 : p ≤ 1 := by
    rw [div_le_one qs0]
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]; linarith [(Nat.cast_nonneg x : (0:ℚ) ≤ x)]
    · rw [min_eq_right h, max_eq_left h]; linarith [(Nat.cast_nonneg y : (0:ℚ) ≤ y)]
  have e : 2 ^ 64 * (((max x y : ℕ) : ℚ) - (min x y : ℕ)) / ((x : ℚ) + y) = 2 ^ 64 * p := by
    simp only [p]; ring
  rw [e] at a b
  have H0 : (0 : ℚ) < 2 ^ 64 := by positivity
  constructor
  · rw [show (pairRatio x y : ℚ) / 2 ^ 64 - p = ((pairRatio x y : ℚ) - 2 ^ 64 * p) / 2 ^ 64 by
      field_simp]
    rw [neg_div' , div_lt_div_iff_of_pos_right H0]; linarith
  · rw [show (pairRatio x y : ℚ) / 2 ^ 64 - p = ((pairRatio x y : ℚ) - 2 ^ 64 * p) / 2 ^ 64 by
      field_simp]
    rw [div_lt_div_iff_of_pos_right H0]; linarith

/-- Appendix A.4. For `p = (max − min)/(x+y)` we have `η ≤ p(1 + 2u)`,
including the zero quotient at equal parents. -/
theorem pair_eta_upper (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    (pairRatio x y : ℚ) / 2 ^ 64 ≤
      ((max x y - min x y : ℕ) : ℚ) / ((x : ℚ) + y) * (1 + 1 / 2 ^ 63) := by
  by_cases h : x = y
  · subst y
    simp [pair_ratio_eq_zero x hx1 hx2]
  have hu := (pair_rounding_bound x y hx1 hx2 hy1 hy2 h).2
  rw [tn_cast_max_sub_min, mul_div_assoc] at hu
  linarith only [hu]

/-- The missing fraction `1-p = 2 min(x,y)/(x+y)` is greater than `2^-20`. -/
theorem pair_ratio_gap (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    ((max x y - min x y : ℕ) : ℚ) / ((x : ℚ) + y) < 1 - 1 / 2 ^ 20 := by
  have hn : 2 ^ 20 * (max x y - min x y) < (2 ^ 20 - 1) * (x + y) := by omega
  have hq : (2 : ℚ) ^ 20 * ((max x y - min x y : ℕ) : ℚ) <
      (2 ^ 20 - 1) * ((x : ℚ) + y) := by
    generalize max x y - min x y = δ at hn ⊢
    norm_num at hn ⊢
    exact_mod_cast hn
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hq]

/-- Thus `η < 1 − 2u` as required for the signed projection. -/
theorem pair_ratio_lt (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    pairRatio x y + 2 < 2 ^ 64 := by
  have hn : (pairRatio x y : ℚ) + 2 < 2 ^ 64 := by
    linarith only [pair_eta_upper x y hx1 hx2 hy1 hy2, pair_ratio_gap x y hx1 hx2 hy1 hy2]
  exact_mod_cast hn

/-! ### Proposition `prop:newton-work`, second sentence: the two rounded children -/

/-- The left (arithmetic-mean) child is `⌊S/2⌋`. -/
theorem pair_left_eq (x y : ℕ) : pairLeft x y = (x + y) / 2 := by
  rfl

/-- The right (harmonic-mean) child is `M + R(M T / H)` (ties up). -/
theorem pair_right_eq (x y : ℕ) (hx : x < 2 ^ 128) (hy : y < 2 ^ 128) :
    pairRight x y = min x y + (min x y * pairRatio x y + 2 ^ 63) / 2 ^ 64 := by
  unfold pairRight
  rw [pairSmaller_eq x y hx hy, roundedProduct_eq]

/-- Proposition 1 before the final rounding. Multiply the quotient bound
by `m = min(x,y)` and use `m/(m+M) ≤ 1/2`. The difference and `m` are
expressed in grid units. -/
theorem pair_harmonic_step (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    let m : ℚ := (min x y : ℕ)
    let δ : ℚ := (max x y - min x y : ℕ)
    let z := m * ((pairRatio x y : ℚ) / 2 ^ 64)
    let b := m / ((x : ℚ) + y) * (1 + 1 / 2 ^ 63) * δ
    0 ≤ z ∧ z ≤ b ∧ b ≤ δ := by
  intro m δ z b
  have hm : 0 ≤ m := by unfold m; positivity
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have h2m : 2 * m ≤ (x : ℚ) + y := by
    unfold m
    exact_mod_cast (show 2 * min x y ≤ x + y by omega)
  have hhalf : m / ((x : ℚ) + y) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h2m]
  refine ⟨by unfold z; positivity, ?_, ?_⟩
  · calc z ≤ m * (δ / ((x : ℚ) + y) * (1 + 1 / 2 ^ 63)) :=
        mul_le_mul_of_nonneg_left (pair_eta_upper x y hx1 hx2 hy1 hy2) hm
      _ = b := by unfold b; ring
  · exact mul_le_of_le_one_left hδ (by linarith only [hhalf])

/-- The increment of the harmonic mean cannot pass the larger parent. -/
theorem pair_mT_le (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    min x y * pairRatio x y ≤ (max x y - min x y) * 2 ^ 64 := by
  obtain ⟨_, h, h'⟩ := pair_harmonic_step x y hx1 hx2 hy1 hy2
  have ht := h.trans h'
  rw [← mul_div_assoc, div_le_iff₀ (by norm_num)] at ht
  exact_mod_cast ht

/-- Proposition `prop:newton-work` (`pair_preserves_range`): both rounded children lie between the inputs. -/
theorem pair_preserves_range (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    min x y ≤ pairLeft x y ∧ pairLeft x y ≤ max x y ∧
      min x y ≤ pairRight x y ∧ pairRight x y ≤ max x y := by
  have hmT := pair_mT_le x y hx1 hx2 hy1 hy2
  rw [pair_left_eq, pair_right_eq x y (by omega) (by omega)]
  have hR : (min x y * pairRatio x y + 2 ^ 63) / 2 ^ 64 ≤ max x y - min x y := by
    apply Nat.lt_succ_iff.1
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    generalize min x y * pairRatio x y = Q at hmT
    rw [Nat.succ_mul]; omega
  generalize (min x y * pairRatio x y + 2 ^ 63) / 2 ^ 64 = R at hR
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h] at *; omega
  · rw [min_eq_right h, max_eq_left h] at *; omega

/-- The root word interval holds throughout the tree (both children lie between the inputs,
Proposition `prop:newton-work`). -/
theorem pair_children_admitted (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    16 * 2 ^ 64 < pairLeft x y ∧ pairLeft x y < 2 ^ 88 ∧
      16 * 2 ^ 64 < pairRight x y ∧ pairRight x y < 2 ^ 88 := by
  obtain ⟨a, b, c, d⟩ := pair_preserves_range x y hx1 hx2 hy1 hy2
  have h1 : 16 * 2 ^ 64 < min x y := lt_min hx1 hy1
  have h2 : max x y < 2 ^ 88 := max_lt hx2 hy2
  omega

/-! ### Errors of the children against the exact means (input to eq. prep-recur) -/

/-- The left child is the exact arithmetic mean rounded down: `0 ≤ S/2 − C ≤ 1/2`. -/
theorem pair_left_error (x y : ℕ) :
    0 ≤ ((x : ℚ) + y) / 2 - pairLeft x y ∧ ((x : ℚ) + y) / 2 - pairLeft x y ≤ 1 / 2 := by
  rw [pair_left_eq]
  have h := Nat.div_add_mod (x + y) 2
  have hr := Nat.mod_lt (x + y) (show 0 < 2 by norm_num)
  have hq : ((x : ℚ) + y) = 2 * (((x + y) / 2 : ℕ) : ℚ) + (((x + y) % 2 : ℕ) : ℚ) := by
    exact_mod_cast h.symm
  have hr' : (((x + y) % 2 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hr
  have hr0 : (0 : ℚ) ≤ (((x + y) % 2 : ℕ) : ℚ) := Nat.cast_nonneg _
  rw [hq]
  constructor <;> linarith

/-- The algebra of the right child's error, for `m ≤ M` and a digit `T` with the
Proposition `prop:newton-work` bound (or `T = 0`, `M = m`). -/
theorem tn_right_err_core (m M T : ℚ) (hm : 0 < m) (hmM : m ≤ M)
    (hb : (-(1 + 12 * ((M - m) / (m + M))) < T - 2 ^ 64 * (M - m) / (m + M) ∧
      T - 2 ^ 64 * (M - m) / (m + M) < 2 * ((M - m) / (m + M))) ∨ (T = 0 ∧ M = m)) :
    |m + m * T / 2 ^ 64 - 2 * m * M / (m + M)| < 13 / 2 * (2 * m * M / (m + M) / 2 ^ 64) := by
  have hs : 0 < m + M := by linarith
  set p := (M - m) / (m + M) with hp
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hs.le
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hs]; linarith
  have e1 : m + m * T / 2 ^ 64 - 2 * m * M / (m + M) = m / 2 ^ 64 * (T - 2 ^ 64 * p) := by
    rw [hp]; field_simp; ring
  have e2 : 2 * m * M / (m + M) / 2 ^ 64 = m / 2 ^ 64 * (1 + p) := by
    rw [hp]; field_simp; ring
  have e3 : 2 ^ 64 * (M - m) / (m + M) = 2 ^ 64 * p := by rw [hp]; ring
  rw [e1, e2, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < m / 2 ^ 64),
    show (13 : ℚ) / 2 * (m / 2 ^ 64 * (1 + p)) = m / 2 ^ 64 * (13 / 2 * (1 + p)) by ring]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [abs_lt]
  rcases hb with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · rw [e3] at b1 b2
    constructor <;> nlinarith
  · have : p = 0 := by rw [hp, b2]; simp
    rw [b1, this]; constructor <;> norm_num

/-- Before its last rounding the right child `M + M T/H` has relative error below `13u/2`
against the exact harmonic mean `2xy/(x+y) = M(1+p)`, since `max(1+12p, 2p)/(1+p) ≤ 13/2`. -/
theorem pair_right_error_unrounded (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    |((min x y : ℕ) : ℚ) + (min x y : ℕ) * (pairRatio x y : ℚ) / 2 ^ 64 -
        2 * x * y / ((x : ℚ) + y)| < 13 / 2 * (2 * x * y / ((x : ℚ) + y) / 2 ^ 64) := by
  have hx0 : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  have hy0 : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
  by_cases hxy : x = y
  · subst hxy
    rw [pair_ratio_eq_zero x hx1 hx2, min_self]
    have := tn_right_err_core x x 0 hx0 le_rfl (Or.inr ⟨rfl, rfl⟩)
    simpa using this
  have hb := pair_rounding_bound x y hx1 hx2 hy1 hy2 hxy
  rcases le_total x y with h | h
  · simp only [min_eq_left h, max_eq_right h] at hb ⊢
    exact tn_right_err_core x y _ hx0 (by exact_mod_cast h) (Or.inl hb)
  · simp only [min_eq_right h, max_eq_left h] at hb ⊢
    rw [add_comm (x : ℚ) y] at hb ⊢
    have e : 2 * (x : ℚ) * y = 2 * y * x := by ring
    rw [e]
    exact tn_right_err_core y x _ hy0 (by exact_mod_cast h) (Or.inl hb)

/-- Adding the last rounding,
`|H_child − 2xy/(x+y)| < (13u/2)·2xy/(x+y) + 1/2` (relative error `13u/2` plus half a word). -/
theorem pair_right_error (x y : ℕ) (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88) :
    |(pairRight x y : ℚ) - 2 * x * y / ((x : ℚ) + y)| <
      13 / 2 * (2 * x * y / ((x : ℚ) + y) / 2 ^ 64) + 1 / 2 := by
  have hu := pair_right_error_unrounded x y hx1 hx2 hy1 hy2
  rw [pair_right_eq x y (by omega) (by omega)]
  have h1 : (min x y * pairRatio x y + 2 ^ 63) / 2 ^ 64 * 2 ^ 64 ≤
      min x y * pairRatio x y + 2 ^ 63 := Nat.div_mul_le_self _ _
  have h2 : min x y * pairRatio x y + 2 ^ 63 <
      ((min x y * pairRatio x y + 2 ^ 63) / 2 ^ 64 + 1) * 2 ^ 64 := by
    rw [← Nat.div_lt_iff_lt_mul (by positivity)]; omega
  generalize hRdef : (min x y * pairRatio x y + 2 ^ 63) / 2 ^ 64 = R at h1 h2
  have q1 : (R : ℚ) * 2 ^ 64 ≤ (min x y : ℕ) * (pairRatio x y : ℚ) + 2 ^ 63 := by
    exact_mod_cast h1
  have q2 : (min x y : ℕ) * (pairRatio x y : ℚ) + 2 ^ 63 < (R + 1) * 2 ^ 64 := by
    exact_mod_cast h2
  set Q : ℚ := ((min x y : ℕ) : ℚ) * (pairRatio x y : ℚ)
  have hR : |(R : ℚ) - Q / 2 ^ 64| ≤ 1 / 2 := by
    rw [abs_le]; constructor
    · have : Q / 2 ^ 64 - 1 / 2 ≤ R := by
        rw [div_sub' (by positivity), div_le_iff₀ (by positivity)]; linarith
      linarith
    · have : (R : ℚ) ≤ Q / 2 ^ 64 + 1 / 2 := by
        rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]; linarith
      linarith
  have e : ((min x y : ℕ) : ℚ) + (R : ℚ) - 2 * x * y / ((x : ℚ) + y) =
      ((R : ℚ) - Q / 2 ^ 64) + (((min x y : ℕ) : ℚ) + (min x y : ℕ) * (pairRatio x y : ℚ) / 2 ^ 64 -
        2 * x * y / ((x : ℚ) + y)) := by simp only [Q]; ring
  rw [Nat.cast_add, e]
  calc _ ≤ |(R : ℚ) - Q / 2 ^ 64| + |((min x y : ℕ) : ℚ) +
        (min x y : ℕ) * (pairRatio x y : ℚ) / 2 ^ 64 - 2 * x * y / ((x : ℚ) + y)| :=
        abs_add_le _ _
    _ < 1 / 2 + 13 / 2 * (2 * x * y / ((x : ℚ) + y) / 2 ^ 64) := by linarith
    _ = _ := by ring

/-! ### The stored node coefficient (Algorithm `alg:expand`, line `ln:store`) -/

theorem phaseSign_eq (phase : ℤ) (h1 : -2 ^ 64 < phase) (h2 : phase < 2 ^ 64) :
    phaseSign phase = if phase < 0 then 2 ^ 128 - 1 else 0 := by
  unfold phaseSign asUnsigned
  split_ifs with hneg
  · have : phase / 2 ^ 127 = -1 := by
      have a : phase / 170141183460469231731687303715884105728 = -1 := by
        have := h1; norm_num at this; omega
      simpa using a
    rw [this]; decide +kernel
  · have : phase / 2 ^ 127 = 0 := by
      have a : phase / 170141183460469231731687303715884105728 = 0 := by
        have := h2; norm_num at this; omega
      simpa using a
    rw [this]; rfl

theorem phaseMagnitude_eq (phase : ℤ) (h1 : -2 ^ 64 < phase) (h2 : phase < 2 ^ 64) :
    phaseMagnitude phase = phase.natAbs := by
  unfold phaseMagnitude
  rw [phaseSign_eq phase h1 h2]
  have hb1 : -18446744073709551616 < phase := by norm_num at h1; exact h1
  have hb2 : phase < 18446744073709551616 := by norm_num at h2; exact h2
  split_ifs with hneg
  · have hu : asUnsigned 128 phase = 2 ^ 128 - phase.natAbs := by
      unfold asUnsigned
      have : phase % 2 ^ 128 = phase + 2 ^ 128 := by
        rw [show (2 : ℤ) ^ 128 = 340282366920938463463374607431768211456 by norm_num]; omega
      rw [this]; omega
    rw [hu, tn_xor_ones 128 _ (by omega)]
    unfold wrapSub
    have hn : 1 ≤ phase.natAbs := by omega
    have hn2 : phase.natAbs < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (show 2 ^ 128 - 1 < 2 ^ 128 by norm_num)]
    rw [show 2 ^ 128 - 1 - (2 ^ 128 - phase.natAbs) + (2 ^ 128 - (2 ^ 128 - 1)) = phase.natAbs by
      omega]
    exact Nat.mod_eq_of_lt (by omega)
  · have hu : asUnsigned 128 phase = phase.natAbs := by
      unfold asUnsigned
      have : phase % 2 ^ 128 = phase := by
        rw [show (2 : ℤ) ^ 128 = 340282366920938463463374607431768211456 by norm_num]; omega
      rw [this]; omega
    rw [hu, Nat.xor_zero]
    unfold wrapSub
    simp only [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem tn_wrap_zero (m : ℕ) (hm : m < 2 ^ 128) : wrapSub 128 (m ^^^ 0) 0 = m := by
  unfold wrapSub
  rw [Nat.xor_zero, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hm]

theorem tn_wrap_ones (m : ℕ) (hm : m < 2 ^ 128) :
    wrapSub 128 (m ^^^ (2 ^ 128 - 1)) (2 ^ 128 - 1) = (2 ^ 128 - m) % 2 ^ 128 := by
  unfold wrapSub
  rw [tn_xor_ones 128 m hm, Nat.mod_eq_of_lt (show 2 ^ 128 - 1 < 2 ^ 128 by norm_num)]
  congr 1
  omega

theorem tn_roundUp_case (r h s : ℕ) :
    (if FalconQ64.Spec.InvSqrt.roundUp (decide (r > h)) (decide (r = h)) (decide (s ≠ 0)) = true
      then 1 else 0) = (if r > h ∨ (r = h ∧ s = 0) then 1 else 0 : ℕ) := by
  unfold FalconQ64.Spec.InvSqrt.roundUp
  by_cases h1 : r > h <;> by_cases h2 : r = h <;> by_cases h3 : s = 0 <;> simp [h1, h2, h3]

/-- The node word as a function of the sign bit `b = (x < y)`: with `P = |phase| T`,
`D = 2^(64+c)` and `neg = (b ≠ (phase < 0))`, the rounded magnitude is
`mag = ⌊P/D⌋ + [r > D/2 ∨ (r = D/2 ∧ ¬neg)]` and the word is `mag` or its two's complement. -/
theorem nodeWord_eq (b : Bool) (T : ℕ) (phase : ℤ) (c : ℕ) (hT : T < 2 ^ 64)
    (h1 : -2 ^ 64 < phase) (h2 : phase < 2 ^ 64) (hc : c ≤ 1) :
    nodeWord (FalconQ64.Spec.InvSqrt.selectionMask b) T phase c =
      if (b != decide (phase < 0)) then
        (2 ^ 128 - (phase.natAbs * T / 2 ^ (64 + c) +
          if phase.natAbs * T % 2 ^ (64 + c) > 2 ^ (63 + c) then 1 else 0)) % 2 ^ 128
      else phase.natAbs * T / 2 ^ (64 + c) +
          if phase.natAbs * T % 2 ^ (64 + c) ≥ 2 ^ (63 + c) then 1 else 0 := by
  have hn2 : phase.natAbs < 2 ^ 64 := by omega
  have hP : phase.natAbs * T < 2 ^ 128 := by
    calc phase.natAbs * T < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hn2 hT
      _ = 2 ^ 128 := by norm_num
  have hhalf : 2 ^ (63 + c) % 2 ^ 128 = 2 ^ (63 + c) :=
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hfull : 2 ^ (63 + c) * 2 % 2 ^ 128 - 1 = 2 ^ (64 + c) - 1 := by
    rw [← pow_succ, show 63 + c + 1 = 64 + c by omega,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
  have hq : phase.natAbs * T / 2 ^ (64 + c) < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc phase.natAbs * T < 2 ^ 128 := hP
      _ ≤ 2 ^ 64 * 2 ^ (64 + c) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsign : ((if b = true then 2 ^ 128 - 1 else 0) ^^^ (if phase < 0 then 2 ^ 128 - 1 else 0)) =
      if (b != decide (phase < 0)) then 2 ^ 128 - 1 else 0 := by
    cases b <;> by_cases h : phase < 0 <;> simp [h]
  dsimp only [nodeWord]
  rw [phaseMagnitude_eq phase h1 h2, phaseSign_eq phase h1 h2, tn_selectionMask_eq, hhalf, hfull,
    Nat.and_two_pow_sub_one_eq_mod, hsign, tn_roundUp_case]
  have h64 : (2 : ℕ) ^ 64 < 2 ^ 128 := by norm_num
  generalize phase.natAbs * T = P at hP hq ⊢
  cases hneg : (b != decide (phase < 0))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [tn_wrap_zero _ (by split_ifs <;> omega)]
    congr 1
    simp only [and_true]
    split_ifs <;> omega
  · simp only [↓reduceIte]
    have hz : (2 : ℕ) ^ 128 - 1 ≠ 0 := by norm_num
    simp only [hz, and_false, or_false]
    rw [tn_wrap_ones _ (by split_ifs <;> omega)]

/-- Reading the two cases of `nodeWord_eq` as a signed `u128`. -/
theorem tn_asSigned_node (neg : Bool) (mag : ℕ) (hm : mag < 2 ^ 127) :
    asSigned 128 (if neg then (2 ^ 128 - mag) % 2 ^ 128 else mag) =
      if neg then -(mag : ℤ) else (mag : ℤ) := by
  unfold asSigned
  have hm' : mag < 170141183460469231731687303715884105728 := by norm_num at hm; exact hm
  cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> norm_num <;>
    split_ifs <;> omega

/-- Rounding `±P/D` to nearest with ties up (`D = 2h`). -/
theorem tn_round_floor (P h : ℕ) (hh : 0 < h) (neg : Bool) :
    ⌊((if neg then -1 else 1 : ℤ) : ℚ) * (P : ℚ) / (2 * h : ℕ) + 1 / 2⌋ =
      if neg then -((P / (2 * h) + if P % (2 * h) > h then 1 else 0 : ℕ) : ℤ)
      else ((P / (2 * h) + if P % (2 * h) ≥ h then 1 else 0 : ℕ) : ℤ) := by
  have hD0 : 0 < 2 * h := by omega
  have hsplit := Nat.div_add_mod P (2 * h)
  have hr := Nat.mod_lt P hD0
  generalize P / (2 * h) = q at hsplit ⊢
  generalize P % (2 * h) = r at hsplit hr ⊢
  have qP : (P : ℚ) = 2 * h * q + r := by exact_mod_cast hsplit.symm
  have qr : (r : ℚ) < 2 * h := by exact_mod_cast hr
  have qh : (0 : ℚ) < h := by exact_mod_cast hh
  have qr0 : (0 : ℚ) ≤ r := Nat.cast_nonneg r
  have qq0 : (0 : ℚ) ≤ q := Nat.cast_nonneg q
  rw [Int.floor_eq_iff, qP]
  have key : ∀ s : ℚ, s * (2 * h * q + r) / ((2 * h : ℕ) : ℚ) + 1 / 2 =
      (s * (2 * h * q + r) + h) / (2 * h) := fun s => by push_cast; field_simp
  rw [key]
  have h2 : (0 : ℚ) < 2 * h := by positivity
  cases neg
  · simp only [Bool.false_eq_true, ite_false, Int.cast_one, one_mul]
    by_cases hc : r ≥ h
    · have qc : (h : ℚ) ≤ r := by exact_mod_cast hc
      rw [ite_eq_left hc]; push_cast
      constructor
      · rw [le_div_iff₀ h2]; nlinarith
      · rw [div_lt_iff₀ h2]; nlinarith
    · have qc : (r : ℚ) < h := by exact_mod_cast (not_le.1 hc)
      rw [ite_eq_right hc]; push_cast
      constructor
      · rw [le_div_iff₀ h2]; nlinarith
      · rw [div_lt_iff₀ h2]; nlinarith
  · simp only [ite_true, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    by_cases hc : r > h
    · have qc : (h : ℚ) < r := by exact_mod_cast hc
      rw [ite_eq_left hc]; push_cast
      constructor
      · rw [le_div_iff₀ h2]; nlinarith
      · rw [div_lt_iff₀ h2]; nlinarith
    · have qc : (r : ℚ) ≤ h := by exact_mod_cast (not_lt.1 hc)
      rw [ite_eq_right hc]; push_cast
      constructor
      · rw [le_div_iff₀ h2]; nlinarith
      · rw [div_lt_iff₀ h2]; nlinarith

/-- Bound on the rounded magnitude: `⌊P/2^(64+c)⌋ + 1 < 2^(64−c)` for `P ≤ (2^64−1)(2^64−3)`. -/
theorem tn_mag_bound (P c : ℕ) (hc : c ≤ 1) (hP : P ≤ (2 ^ 64 - 1) * (2 ^ 64 - 3)) :
    P / 2 ^ (64 + c) + 1 < 2 ^ (64 - c) := by
  interval_cases c <;> norm_num at hP ⊢ <;> omega

theorem tn_node_P_le (x y : ℕ) (phase : ℤ)
    (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88) (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88)
    (hp1 : -2 ^ 64 < phase) (hp2 : phase < 2 ^ 64) :
    phase.natAbs * pairRatio x y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 3) := by
  have hT := pair_ratio_lt x y hx1 hx2 hy1 hy2
  have hn : phase.natAbs ≤ 2 ^ 64 - 1 := by omega
  exact Nat.mul_le_mul hn (by omega)

/-- The node word, read as a signed `u128`, is `R(s |phase| T / 2^(64+compact))` (ties up,
signed), with `s = −1` exactly when `x < y` and `phase < 0` differ, i.e. `R(sgn(x − y) ρ κ)`
with `κ = phase/2^64` on a cell of `64 − compact` fractional bits (oracle: `rnhu(sign t proj,
B << (64 − frac))`). -/
theorem pair_node_value (x y : ℕ) (phase : ℤ) (compact : ℕ)
    (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88) (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88)
    (hp1 : -2 ^ 64 < phase) (hp2 : phase < 2 ^ 64) (hc : compact ≤ 1) :
    asSigned 128 (nodeWord (pairSwap x y) (pairRatio x y) phase compact) =
      ⌊((if decide (x < y) = decide (phase < 0) then 1 else -1 : ℤ) * |phase| *
          (pairRatio x y : ℤ) : ℚ) / 2 ^ (64 + compact) + 1 / 2⌋ := by
  have hT := pair_ratio_lt x y hx1 hx2 hy1 hy2
  have hPle := tn_node_P_le x y phase hx1 hx2 hy1 hy2 hp1 hp2
  have hmb := tn_mag_bound _ compact hc hPle
  have h127 : 2 ^ (64 - compact) ≤ 2 ^ 127 := Nat.pow_le_pow_right (by norm_num) (by omega)
  show asSigned 128 (nodeWord (FalconQ64.Spec.InvSqrt.selectionMask (decide (x < y)))
    (pairRatio x y) phase compact) = _
  rw [nodeWord_eq _ _ _ _ (by omega) hp1 hp2 hc]
  have hD : (2 : ℚ) ^ (64 + compact) = ((2 * 2 ^ (63 + compact) : ℕ) : ℚ) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  have hA : ((if decide (x < y) = decide (phase < 0) then 1 else -1 : ℤ) : ℚ) * ((|phase| : ℤ) : ℚ) *
      (((pairRatio x y : ℕ) : ℤ) : ℚ) =
      ((if (decide (x < y) != decide (phase < 0)) then -1 else 1 : ℤ) : ℚ) *
        ((phase.natAbs * pairRatio x y : ℕ) : ℚ) := by
    have e1 : ((|phase| : ℤ) : ℚ) = ((phase.natAbs : ℕ) : ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs]
    rw [e1]
    by_cases h : decide (x < y) = decide (phase < 0)
    · rw [ite_eq_left h, show (decide (x < y) != decide (phase < 0)) = false by simp [h]]
      push_cast; ring
    · rw [ite_eq_right h, show (decide (x < y) != decide (phase < 0)) = true by simpa using h]
      push_cast; simp
  have hfl := tn_round_floor (phase.natAbs * pairRatio x y) (2 ^ (63 + compact)) (by positivity)
    (decide (x < y) != decide (phase < 0))
  have h2D : 2 * 2 ^ (63 + compact) = 2 ^ (64 + compact) := by
    rw [← pow_succ']; congr 1; omega
  rw [h2D] at hfl
  rw [hA, hD, h2D, hfl]
  cases hneg : (decide (x < y) != decide (phase < 0))
  · simp only [Bool.false_eq_true, ite_false]
    have hm : phase.natAbs * pairRatio x y / 2 ^ (64 + compact) +
        (if phase.natAbs * pairRatio x y % 2 ^ (64 + compact) ≥ 2 ^ (63 + compact) then 1 else 0)
        < 2 ^ 127 := by split_ifs <;> omega
    have := tn_asSigned_node false _ hm
    simpa using this
  · simp only [ite_true]
    have hm : phase.natAbs * pairRatio x y / 2 ^ (64 + compact) +
        (if phase.natAbs * pairRatio x y % 2 ^ (64 + compact) > 2 ^ (63 + compact) then 1 else 0)
        < 2 ^ 127 := by split_ifs <;> omega
    have := tn_asSigned_node true _ hm
    simpa using this

/-- The same reading in a 64-bit cell (compact layout). -/
theorem tn_asSigned_node64 (neg : Bool) (mag : ℕ) (hm : mag < 2 ^ 63) :
    asSigned 64 (if neg then (2 ^ 128 - mag) % 2 ^ 128 else mag) =
      if neg then -(mag : ℤ) else (mag : ℤ) := by
  unfold asSigned
  have hm' : mag < 9223372036854775808 := by norm_num at hm; exact hm
  cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> norm_num <;>
    split_ifs <;> omega

/-- The same reading in a 96-bit cell (full layout). -/
theorem tn_asSigned_node96 (neg : Bool) (mag : ℕ) (hm : mag < 2 ^ 95) :
    asSigned 96 (if neg then (2 ^ 128 - mag) % 2 ^ 128 else mag) =
      if neg then -(mag : ℤ) else (mag : ℤ) := by
  unfold asSigned
  have hm' : mag < 39614081257132168796771975168 := by norm_num at hm; exact hm
  cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> norm_num <;>
    split_ifs <;> omega

theorem tn_node_read (neg : Bool) (mag c : ℕ) (hc : c ≤ 1) (hm : mag < 2 ^ (64 - c)) :
    |asSigned 128 (if neg then (2 ^ 128 - mag) % 2 ^ 128 else mag)| < 2 ^ (64 - c) ∧
      asSigned (96 - 32 * c) (if neg then (2 ^ 128 - mag) % 2 ^ 128 else mag) =
        asSigned 128 (if neg then (2 ^ 128 - mag) % 2 ^ 128 else mag) := by
  have h127 : mag < 2 ^ 127 :=
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [tn_asSigned_node neg mag h127]
  constructor
  · have hm' : (mag : ℤ) < 2 ^ (64 - c) := by exact_mod_cast hm
    cases neg <;> simp [abs_of_nonneg, hm']
  · interval_cases c
    · rw [show 96 - 32 * 0 = 96 by norm_num, tn_asSigned_node96 neg mag (by
        have : (2 : ℕ) ^ 64 ≤ 2 ^ 95 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
        simp at hm; omega)]
    · rw [show 96 - 32 * 1 = 64 by norm_num, tn_asSigned_node64 neg mag (by simpa using hm)]

/-- §`sec:expansion-word-ranges`: the rounded node coefficient has magnitude strictly below one cell unit
(`|node| < 2^(64 − compact)`), so both signs fit and the stored cell (8 bytes compact,
12 bytes full, written by `put_word`) reads back the same signed value. -/
theorem pair_node_fits (x y : ℕ) (phase : ℤ) (compact : ℕ)
    (hx1 : 16 * 2 ^ 64 < x) (hx2 : x < 2 ^ 88) (hy1 : 16 * 2 ^ 64 < y) (hy2 : y < 2 ^ 88)
    (hp1 : -2 ^ 64 < phase) (hp2 : phase < 2 ^ 64) (hc : compact ≤ 1) :
    |asSigned 128 (nodeWord (pairSwap x y) (pairRatio x y) phase compact)| < 2 ^ (64 - compact) ∧
      asSigned (96 - 32 * compact) (nodeWord (pairSwap x y) (pairRatio x y) phase compact) =
        asSigned 128 (nodeWord (pairSwap x y) (pairRatio x y) phase compact) := by
  have hT := pair_ratio_lt x y hx1 hx2 hy1 hy2
  have hPle := tn_node_P_le x y phase hx1 hx2 hy1 hy2 hp1 hp2
  have hmb := tn_mag_bound _ compact hc hPle
  show |asSigned 128 (nodeWord (FalconQ64.Spec.InvSqrt.selectionMask (decide (x < y)))
    (pairRatio x y) phase compact)| < _ ∧ asSigned (96 - 32 * compact)
      (nodeWord (FalconQ64.Spec.InvSqrt.selectionMask (decide (x < y))) (pairRatio x y) phase
        compact) = asSigned 128 (nodeWord (FalconQ64.Spec.InvSqrt.selectionMask (decide (x < y)))
          (pairRatio x y) phase compact)
  rw [nodeWord_eq _ _ _ _ (by omega) hp1 hp2 hc]
  generalize phase.natAbs * pairRatio x y = P at hmb ⊢
  cases hneg : (decide (x < y) != decide (phase < 0))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := tn_node_read false (P / 2 ^ (64 + compact) +
      if P % 2 ^ (64 + compact) ≥ 2 ^ (63 + compact) then 1 else 0) compact hc
      (by split_ifs <;> omega)
    simpa using this
  · simp only [↓reduceIte]
    exact tn_node_read true _ compact hc (by split_ifs <;> omega)

end FalconQ64.Math
