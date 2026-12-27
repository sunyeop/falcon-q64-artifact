/-
Appendix B.2, one inverse square root per pair of leaves.
The normalized diagonal V is in [1/4, 9/16]. The exact extrema of the
seed polynomial give |r| < 1/25 including its floor. Keeping the two
rounding terms separate gives -49r²/32 - 3u < r' < 7u. Four iterations
and normalization cost less than 10u before the final rounding, hence
also meet the 12u allowance used in the expansion bounds.
Rust: preparation::strict_tree::rounded_leaf_isigmas, as specified in
FalconQ64.Spec.InvSqrt. Numerical tests: check80.py::check_divisions.

Words are reals `w / 2^64`. With `t_* = (8v)^(-1/2)` the relative error of a word
`t` is `t/t_* - 1 = t·√(8v) - 1`, which is irrational in general; it is therefore
real-valued here, and the bounds `b` are the rational ones of `Math.InvSqrt`.
The admitted range is that of `Spec.InvSqrt.normV`: `2^62 ≤ v ≤ 9·2^60`
(`1/4 ≤ v ≤ 9/16`).
-/
import FalconQ64.Math.InvSqrt
import FalconQ64.Spec.InvSqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order

namespace FalconQ64.Math
open FalconQ64.Spec.InvSqrt

/-- Relative error `t/t_* - 1` of the word `t` for the word `v`, with
`t_* = (8 v/2^64)^(-1/2)`. -/
noncomputable def relErr (v t : ℕ) : ℝ :=
  ((t : ℝ) / 2 ^ 64) * Real.sqrt (8 * ((v : ℝ) / 2 ^ 64)) - 1

/-- Relative error of the iterate after `j` updates from the Rust initial value. -/
noncomputable def err (v : ℕ) (j : ℕ) : ℝ := relErr v (iter v (seed v) j)

/-- The admitted range of the normalized diagonal, `1/4 ≤ v ≤ 9/16`. -/
def AdmittedV (v : ℕ) : Prop := 2 ^ 62 ≤ v ∧ v ≤ 9 * 2 ^ 60

theorem clampDiag_range (x : ℕ) : 8192 * 2 ^ 64 ≤ clampDiag x ∧ clampDiag x ≤ 18432 * 2 ^ 64 := by
  unfold clampDiag
  dsimp only
  split_ifs <;> omega

/-- `normV` is `R(x/2^15)` of the clamped diagonal: `⌊(x + 2^14)/2^15⌋`. -/
theorem normV_eq (x : ℕ) : normV x = (clampDiag x + 2 ^ 14) / 2 ^ 15 := by
  have hc := clampDiag_range x
  unfold normV
  generalize clampDiag x = c at hc ⊢
  simp only [roundUp, Bool.not_false, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
  split_ifs <;> omega

/-- The normalization of the clamped diagonal always lands in the admitted range. -/
theorem normV_admitted (x : ℕ) : AdmittedV (normV x) := by
  rw [normV_eq]
  have h := clampDiag_range x
  unfold AdmittedV
  omega

-- Floor bookkeeping: two-sided floor bounds for `ℕ`/`ℤ` divisions, the exact Newton identity
-- and `nlinarith only` on the relative error.

theorem natDiv_real (a n : ℕ) (hn : 0 < n) :
    ((a / n : ℕ) : ℝ) * n ≤ a ∧ (a : ℝ) < ((a / n : ℕ) + 1) * n := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self a n
  · have h : a < (a / n + 1) * n := by rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hn
    exact_mod_cast h

theorem intDiv_real (a n : ℤ) (hn : 0 < n) :
    ((a / n : ℤ) : ℝ) * n ≤ a ∧ (a : ℝ) < ((a / n : ℤ) + 1) * n := by
  constructor
  · exact_mod_cast Int.ediv_mul_le a hn.ne'
  · exact_mod_cast Int.lt_ediv_add_one_mul_self a hn

/-- The lower endpoint is attained at 9/16. The upper endpoint is
attained at 7/18, where the difference has a double root. -/
theorem initPoly_bounds (V : ℝ) (hV1 : 1 / 4 ≤ V) (hV2 : V ≤ 9 / 16) :
    7569 / 8192 ≤ 8 * V * (7 / 8 - 3 * V / 4) ^ 2 ∧
    8 * V * (7 / 8 - 3 * V / 4) ^ 2 ≤ 343 / 324 := by
  constructor
  · rw [← sub_nonneg, show 8 * V * (7 / 8 - 3 * V / 4) ^ 2 - 7569 / 8192 =
        (9 / 16 - V) * (35 / 512 + (V - 1 / 4) * (219 / 32 - 9 / 2 * V)) by ring]
    exact mul_nonneg (sub_nonneg.mpr hV2) (add_nonneg (by norm_num)
      (mul_nonneg (sub_nonneg.mpr hV1) (by linarith)))
  · rw [← sub_nonneg, show 343 / 324 - 8 * V * (7 / 8 - 3 * V / 4) ^ 2 =
        (V - 7 / 18) ^ 2 * (7 - 9 / 2 * V) by ring]
    exact mul_nonneg (sq_nonneg _) (by linarith)

theorem initPoly_lo (V : ℝ) (hV1 : 1 / 4 ≤ V) (hV2 : V ≤ 9 / 16) :
    (24 / 25 : ℝ) ^ 2 ≤ 8 * V * (7 / 8 - 3 * V / 4) ^ 2 := by
  exact le_trans (by norm_num) (initPoly_bounds V hV1 hV2).1

theorem initPoly_hi (V : ℝ) (hV1 : 1 / 4 ≤ V) (hV2 : V ≤ 9 / 16) :
    8 * V * (7 / 8 - 3 * V / 4) ^ 2 ≤ (26 / 25 : ℝ) ^ 2 := by
  exact (initPoly_bounds V hV1 hV2).2.trans (by norm_num)

/-- The word range of `v` as reals `1/4 ≤ v/2^64 ≤ 9/16`. -/
theorem admitted_real {v : ℕ} (hv : AdmittedV v) {N : ℝ} (hN : N = 2 ^ 64) :
    1 / 4 ≤ (v : ℝ) / N ∧ (v : ℝ) / N ≤ 9 / 16 := by
  obtain ⟨hv1, hv2⟩ := hv
  have hNpos : 0 < N := by rw [hN]; positivity
  have h1 : ((2 ^ 62 : ℕ) : ℝ) ≤ v := by exact_mod_cast hv1
  have h2 : (v : ℝ) ≤ ((9 * 2 ^ 60 : ℕ) : ℝ) := by exact_mod_cast hv2
  push_cast at h1 h2
  constructor
  · rw [le_div_iff₀ hNpos, hN]; linarith
  · rw [div_le_iff₀ hNpos, hN]; linarith

theorem update_eq (v t : ℕ) (ht : t < 2 ^ 64)
    (hz : v * (t * t / 2 ^ 64) / 2 ^ 64 < 2 ^ 61 + 2 ^ 63)
    (hlo : 0 ≤ (t : ℤ) + (t : ℤ) * (2 ^ 61 - ((v * (t * t / 2 ^ 64) / 2 ^ 64 : ℕ) : ℤ)) / 2 ^ 62)
    (hhi : (t : ℤ) + (t : ℤ) * (2 ^ 61 - ((v * (t * t / 2 ^ 64) / 2 ^ 64 : ℕ) : ℤ)) / 2 ^ 62
      < 2 ^ 64) :
    ((update v t : ℕ) : ℤ) =
      (t : ℤ) + (t : ℤ) * (2 ^ 61 - ((v * (t * t / 2 ^ 64) / 2 ^ 64 : ℕ) : ℤ)) / 2 ^ 62 := by
  have hsq : t * t / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.mul_lt_mul'' ht ht
  have hsq' : t * t / 2 ^ 64 % 2 ^ 64 = t * t / 2 ^ 64 := Nat.mod_eq_of_lt hsq
  have hz' : v * (t * t / 2 ^ 64) / 2 ^ 64 % 2 ^ 64 = v * (t * t / 2 ^ 64) / 2 ^ 64 :=
    Nat.mod_eq_of_lt (by omega)
  have herr : toI64 ((2 ^ 61 + 2 ^ 64 - v * (t * t / 2 ^ 64) / 2 ^ 64) % 2 ^ 64) =
      2 ^ 61 - ((v * (t * t / 2 ^ 64) / 2 ^ 64 : ℕ) : ℤ) := by
    unfold toI64
    split_ifs with h <;> omega
  simp only [update, hsq', hz', herr]
  generalize (t : ℤ) * (2 ^ 61 - ((v * (t * t / 2 ^ 64) / 2 ^ 64 : ℕ) : ℤ)) / 2 ^ 62 = c at *
  omega

/-- The initial floor increases the exact seed ratio by less than 3u. -/
theorem seed_ratio_bounds {v : ℕ} (hv : AdmittedV v) :
    Real.sqrt (7569 / 8192) ≤ 1 + err v 0 ∧
    1 + err v 0 ≤ Real.sqrt (343 / 324) + 3 * (u : ℝ) := by
  have hv' := hv
  obtain ⟨hv1, hv2⟩ := hv'
  have hf : 3 * v / 4 < 2 ^ 64 := by omega
  have hf7 : 3 * v / 4 ≤ 7 * 2 ^ 61 := by omega
  have hseed : (seed v : ℝ) = 7 * 2 ^ 61 - ((3 * v / 4 : ℕ) : ℝ) := by
    unfold seed
    rw [Nat.mod_eq_of_lt hf, Nat.cast_sub hf7]
    push_cast; ring
  obtain ⟨hf1, hf2⟩ := natDiv_real (3 * v) 4 (by norm_num)
  generalize 3 * v / 4 = f at hseed hf1 hf2
  push_cast at hf1 hf2
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 ^ 64 := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN]; positivity
  obtain ⟨hV1, hV2⟩ := admitted_real hv hN
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / N := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = v / N := ⟨_, rfl⟩
  rw [← hV] at hV1 hV2
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = f / N := ⟨_, rfl⟩
  have hF1 : F ≤ 3 * V / 4 := by
    rw [hF, hV, div_le_iff₀ hNpos]
    have : (v : ℝ) / N * N = v := div_mul_cancel₀ _ hNpos.ne'
    linarith
  have hF2 : 3 * V / 4 < F + e := by
    have h : 3 * V / 4 - (F + e) = (3 * (v : ℝ) / 4 - (f + 1)) / N := by
      rw [hF, hV, he]; ring
    have h' : (3 * (v : ℝ) / 4 - (f + 1)) / N < 0 :=
      div_neg_of_neg_of_pos (by linarith) hNpos
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (8 * V) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 8 * V := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hshi : s ≤ 32 / 15 := by nlinarith only [hs2, hs0, hV2]
  have hrel : err v 0 = (7 / 8 - F) * s - 1 := by
    simp only [err, iter, Function.iterate_zero, id, relErr]
    rw [hseed, ← hN, ← hV, ← hs, hF, hN]
    congr 2
    field_simp
    ring
  have hP0 : 0 ≤ (7 / 8 - 3 * V / 4) * s := mul_nonneg (by linarith) hs0
  have hP2 : ((7 / 8 - 3 * V / 4) * s) ^ 2 = 8 * V * (7 / 8 - 3 * V / 4) ^ 2 := by
    rw [mul_pow, hs2]; ring
  obtain ⟨hlo, hhi⟩ := initPoly_bounds V hV1 hV2
  rw [← hP2] at hlo hhi
  have hPlo := Real.sqrt_le_sqrt hlo
  have hPhi := Real.sqrt_le_sqrt hhi
  rw [Real.sqrt_sq hP0] at hPlo hPhi
  have hx0 : 0 ≤ (3 * V / 4 - F) * s := mul_nonneg (by linarith) hs0
  have hx1 : (3 * V / 4 - F) * s ≤ e * (32 / 15) :=
    mul_le_mul (by linarith) hshi hs0 he0.le
  have hcast : (u : ℝ) = e := by unfold u; push_cast; rw [he, hN]
  rw [hrel, hcast]
  constructor <;> linarith only [hPlo, hPhi, hx0, hx1, he0]

/-- Both extrema leave room for the floor inside the 1/25 seed bound. -/
theorem err_zero_full {v : ℕ} (hv : AdmittedV v) : |err v 0| < 1 / 25 := by
  obtain ⟨hlo, hhi⟩ := seed_ratio_bounds hv
  have hl : 1 - 1 / 25 < Real.sqrt (7569 / 8192) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hh : Real.sqrt (343 / 324) < 1 + 1 / 25 - 3 * (u : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num [u])]
    norm_num [u]
  rw [abs_lt]
  constructor <;> linarith

/-- Compatibility with the earlier seed allowance. -/
theorem err_zero {v : ℕ} (hv : AdmittedV v) : |err v 0| ≤ ((1 / 25 + 3 * u : ℚ) : ℝ) := by
  have h := err_zero_full hv
  push_cast
  exact h.le.trans (le_add_of_nonneg_right (by unfold u; positivity))

/-- Here a = V T² - Z comes from the two product floors and
b = 4 T (1/8 - Z) - C from the signed correction floor. Since
s = 1/t*, the correction contributes -b s to the new relative error. -/
theorem newton_floor_identity {V T Z C s : ℝ} (hs : s ^ 2 = 8 * V) :
    (T + C) * s - 1 =
      -(3 + (T * s - 1)) * (T * s - 1) ^ 2 / 2 +
        4 * (1 + (T * s - 1)) * (V * T ^ 2 - Z) - (4 * T * (1 / 8 - Z) - C) * s := by
  have h : V = s ^ 2 / 8 := by linarith
  rw [h]
  ring

/-- Keep the opposite signs of the discarded amounts. The negative
quadratic term only affects the lower endpoint. -/
theorem newton_floor_bounds {a b r r' s e : ℝ}
    (he : 0 < e) (hr : |r| ≤ 1 / 16) (hs0 : 0 ≤ s) (hs3 : s ≤ 3)
    (ha0 : 0 ≤ a) (ha1 : a < 25 / 16 * e) (hb0 : 0 ≤ b) (hb1 : b < e)
    (hid : r' = -(3 + r) * r ^ 2 / 2 + 4 * (1 + r) * a - b * s) :
    -(3 + r) * r ^ 2 / 2 - 3 * e < r' ∧ r' < 7 * e := by
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  have hb : b * s < 3 * e := by
    calc
      b * s ≤ b * 3 := mul_le_mul_of_nonneg_left hs3 hb0
      _ < 3 * e := by linarith
  have ha : 4 * (1 + r) * a < 7 * e := by
    calc
      _ ≤ 4 * (1 + 1 / 16) * (25 / 16 * e) :=
        mul_le_mul (by linarith) ha1.le ha0 (by norm_num)
      _ < _ := by linarith
  constructor
  · linarith only [hid, hb, mul_nonneg (show 0 ≤ 4 * (1 + r) by linarith) ha0]
  · have hneg : 0 ≤ (3 + r) * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith only [hid, ha, hneg, mul_nonneg hb0 hs0]

private theorem newton_lower {r r' e : ℝ} (hr : |r| ≤ 1 / 16)
    (h : -(3 + r) * r ^ 2 / 2 - 3 * e < r') :
    -(49 / 32) * r ^ 2 - 3 * e < r' := by
  linarith only [h, mul_le_mul_of_nonneg_right (abs_le.mp hr).2 (sq_nonneg r)]

/-- Actual word update with the two discarded amounts, before
bounding the quadratic coefficient by 49/32. No range hypothesis
on the input word is needed beyond its relative error. -/
theorem one_step_remainder {v t : ℕ} (hv : AdmittedV v) (ht : |relErr v t| ≤ 1 / 16) :
    -(3 + relErr v t) * relErr v t ^ 2 / 2 - 3 * (u : ℝ) < relErr v (update v t) ∧
    relErr v (update v t) < 7 * (u : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 ^ 64 := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN]; positivity
  have hNN : 0 < N * N := mul_pos hNpos hNpos
  have h64 : (18446744073709551616 : ℝ) = N := by rw [hN]; norm_num
  obtain ⟨hV1, hV2⟩ := admitted_real hv hN
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / N := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have heN : e * N = 1 := by rw [he]; field_simp
  have heNN : e * (N * N) = N := by rw [← mul_assoc, heN, one_mul]
  have hesmall : e ≤ 1 / 100 := by rw [he, hN]; norm_num
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = v / N := ⟨_, rfl⟩
  rw [← hV] at hV1 hV2
  have hvV : (v : ℝ) = V * N := by rw [hV, div_mul_cancel₀ _ hNpos.ne']
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (8 * V) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 8 * V := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hshi : s ≤ 32 / 15 := by nlinarith only [hs2, hs0, hV2]
  have hslo : 7 / 5 ≤ s := by nlinarith only [hs2, hs0, hV1]
  have hrel : ∀ w : ℕ, relErr v w = ((w : ℝ) / N) * s - 1 := by
    intro w; simp only [relErr]; rw [hs, hV, hN]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = t / N := ⟨_, rfl⟩
  have htT : (t : ℝ) = T * N := by rw [hT, div_mul_cancel₀ _ hNpos.ne']
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  rw [hrel, ← hT] at ht
  obtain ⟨hr1, hr2⟩ := abs_le.mp ht
  have hTs1 : 15 / 16 ≤ T * s := by linarith
  have hTs2 : T * s ≤ 17 / 16 := by linarith
  have hTlt : T ≤ 17 / 22 := by
    nlinarith only [hTs2, mul_le_mul_of_nonneg_left hslo hT0]
  have ht64 : t < 2 ^ 64 := by
    have h : (t : ℝ) < ((2 ^ 64 : ℕ) : ℝ) := by
      push_cast; rw [h64, htT]; nlinarith only [hTlt, hNpos]
    exact_mod_cast h
  -- the two products `sq` and `z`
  obtain ⟨hq1, hq2⟩ := natDiv_real (t * t) (2 ^ 64) (by positivity)
  obtain ⟨hz1, hz2⟩ := natDiv_real (v * (t * t / 2 ^ 64)) (2 ^ 64) (by positivity)
  generalize hS : t * t / 2 ^ 64 = S at hq1 hq2 hz1 hz2
  generalize hZ : v * S / 2 ^ 64 = z at hz1 hz2
  push_cast at hq1 hq2 hz1 hz2
  rw [h64] at hq1 hq2 hz1 hz2
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = S / N := ⟨_, rfl⟩
  have hSQ : (S : ℝ) = Q * N := by rw [hQ, div_mul_cancel₀ _ hNpos.ne']
  obtain ⟨Z, hZ'⟩ : ∃ Z : ℝ, Z = z / N := ⟨_, rfl⟩
  have hzZ : (z : ℝ) = Z * N := by rw [hZ', div_mul_cancel₀ _ hNpos.ne']
  have hZ0 : 0 ≤ Z := by rw [hZ']; positivity
  rw [hSQ, htT] at hq1 hq2
  rw [hzZ, hSQ, hvV] at hz1 hz2
  have hQ1 : Q ≤ T ^ 2 := by
    have : Q * (N * N) ≤ T ^ 2 * (N * N) := by linarith
    exact le_of_mul_le_mul_right this hNN
  have hQ2 : T ^ 2 < Q + e := by
    have : T ^ 2 * (N * N) < (Q + e) * (N * N) := by linarith
    exact lt_of_mul_lt_mul_right this hNN.le
  have hZ1 : Z ≤ V * Q := by
    have : Z * (N * N) ≤ (V * Q) * (N * N) := by linarith
    exact le_of_mul_le_mul_right this hNN
  have hZ2 : V * Q < Z + e := by
    have : (V * Q) * (N * N) < (Z + e) * (N * N) := by linarith
    exact lt_of_mul_lt_mul_right this hNN.le
  have hV0 : 0 ≤ V := by linarith
  have hVT : V * T ^ 2 = (T * s) ^ 2 / 8 := by rw [mul_pow, hs2]; ring
  have hTs2sq : (T * s) ^ 2 ≤ (17 / 16) ^ 2 := pow_le_pow_left₀ (by positivity) hTs2 2
  have hgap0 : 0 ≤ V * T ^ 2 - Z := by
    nlinarith only [hZ1, mul_le_mul_of_nonneg_left hQ1 hV0]
  have hgap1 : V * T ^ 2 - Z < 25 / 16 * e := by
    linarith only [hZ2, mul_le_mul_of_nonneg_left hQ2.le hV0,
      mul_le_mul_of_nonneg_right hV2 he0.le]
  have hz_lt : z < 2 ^ 61 + 2 ^ 63 := by
    have h : (z : ℝ) < ((2 ^ 61 + 2 ^ 63 : ℕ) : ℝ) := by
      have h5 : ((2 ^ 61 + 2 ^ 63 : ℕ) : ℝ) = 5 / 8 * N := by push_cast; rw [hN]; norm_num
      rw [h5, hzZ]
      have : Z < 5 / 8 := by nlinarith only [hgap0, hVT, hTs2sq]
      nlinarith only [this, hNpos]
    exact_mod_cast h
  -- the correction
  obtain ⟨hc1, hc2⟩ := intDiv_real ((t : ℤ) * (2 ^ 61 - (z : ℤ))) (2 ^ 62) (by norm_num)
  generalize hc : (t : ℤ) * (2 ^ 61 - (z : ℤ)) / 2 ^ 62 = c at hc1 hc2
  push_cast at hc1 hc2
  have h62 : (4611686018427387904 : ℝ) = N / 4 := by rw [hN]; norm_num
  have h61 : (2305843009213693952 : ℝ) = N / 8 := by rw [hN]; norm_num
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = c / N := ⟨_, rfl⟩
  have hcC : (c : ℝ) = C * N := by rw [hC, div_mul_cancel₀ _ hNpos.ne']
  rw [h62, h61, htT, hzZ, hcC] at hc1 hc2
  have hC1 : C ≤ 4 * T * (1 / 8 - Z) := by
    have : C * (N * N) ≤ (4 * T * (1 / 8 - Z)) * (N * N) := by linarith
    exact le_of_mul_le_mul_right this hNN
  have hC2 : 4 * T * (1 / 8 - Z) < C + e := by
    have : (4 * T * (1 / 8 - Z)) * (N * N) < (C + e) * (N * N) := by linarith
    exact lt_of_mul_lt_mul_right this hNN.le
  have herr := newton_floor_bounds he0 ht hs0 (by linarith only [hshi])
    hgap0 hgap1 (sub_nonneg.mpr hC1) (sub_lt_iff_lt_add'.mpr hC2)
    (newton_floor_identity hs2)
  -- These same signed bounds also rule out wrapping in the update.
  have hTC0 : 0 ≤ T + C := by
    have hsq := sq_le_sq' hr1 hr2
    have hpos : 0 < (T + C) * s := by
      linarith only [newton_lower ht herr.1, hsq, hesmall]
    exact nonneg_of_mul_nonneg_left hpos.le (by linarith only [hslo])
  have hTC1 : T + C < 1 := by
    linarith only [herr.2, mul_le_mul_of_nonneg_left hslo hTC0, hesmall]
  have hlo : 0 ≤ (t : ℤ) + c := by
    have h : (0 : ℝ) ≤ (t : ℝ) + (c : ℝ) := by
      rw [htT, hcC]; nlinarith only [hTC0, hNpos]
    exact_mod_cast h
  have hhi : (t : ℤ) + c < 2 ^ 64 := by
    have h : (t : ℝ) + (c : ℝ) < ((2 ^ 64 : ℤ) : ℝ) := by
      push_cast; rw [h64, htT, hcC]; nlinarith only [hTC1, hNpos]
    exact_mod_cast h
  have hu := update_eq v t ht64 (by rw [hS, hZ]; exact hz_lt) (by rw [hS, hZ, hc]; exact hlo)
    (by rw [hS, hZ, hc]; exact hhi)
  rw [hS, hZ, hc] at hu
  have huR : ((update v t : ℕ) : ℝ) = (t : ℝ) + (c : ℝ) := by exact_mod_cast hu
  have hcast : (u : ℝ) = e := by unfold u; push_cast; rw [he, hN]
  have hdiv : (T * N + C * N) / N = T + C := by field_simp
  rw [hrel, hrel, ← hT, huR, htT, hcC, hdiv, hcast]
  exact herr

/-- Appendix B.2, the two strict endpoints for one Rust word update. -/
theorem one_step_signed {v t : ℕ} (hv : AdmittedV v) (ht : |relErr v t| ≤ 1 / 16) :
    -(49 / 32) * relErr v t ^ 2 - 3 * (u : ℝ) < relErr v (update v t) ∧
    relErr v (update v t) < 7 * (u : ℝ) := by
  have h := one_step_remainder hv ht
  exact ⟨newton_lower ht h.1, h.2⟩

/-- The earlier absolute recurrence follows from the same signed calculation. -/
theorem one_step {v t : ℕ} (hv : AdmittedV v) (b : ℚ)
    (ht : |relErr v t| ≤ (b : ℝ)) (hb : b ≤ 1 / 16) :
    |relErr v (update v t)| ≤ ((newtonBound b : ℚ) : ℝ) := by
  have hb' : (b : ℝ) ≤ 1 / 16 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hb; push_cast at h; exact h
  have h := one_step_remainder hv (ht.trans hb')
  have hb0 : (0 : ℝ) ≤ b := (abs_nonneg _).trans ht
  obtain ⟨hr1, hr2⟩ := abs_le.mp ht
  have hR : (3 + relErr v t) * relErr v t ^ 2 ≤ (3 + (b : ℝ)) * (b : ℝ) ^ 2 :=
    mul_le_mul (by linarith) (sq_le_sq' hr1 hr2) (sq_nonneg _) (by positivity)
  have hu : 0 < (u : ℝ) := by norm_num [u]
  unfold newtonBound
  push_cast
  rw [abs_le]
  constructor
  · linarith only [h.1, hR, hu]
  · linarith only [h.2, hu, sq_nonneg (b : ℝ), pow_nonneg hb0 3]

/-- The hypothesis `step` of `four_updates_sharp`, for the Rust iterates. -/
theorem err_step {v : ℕ} (hv : AdmittedV v) :
    ∀ j (b : ℚ), |err v j| ≤ (b : ℝ) → b ≤ 1 / 16 →
      |err v (j + 1)| ≤ ((newtonBound b : ℚ) : ℝ) := by
  intro j b h hb
  have e : err v (j + 1) = relErr v (update v (iter v (seed v) j)) := by
    simp only [err, iter, Function.iterate_succ_apply']
  rw [e]
  exact one_step hv b h hb

theorem newtonBound_nonneg {b : ℚ} (hb : 0 ≤ b) : 0 ≤ newtonBound b := by
  have hu0 : (0 : ℚ) ≤ u := by unfold u; positivity
  unfold newtonBound
  have h2 := pow_nonneg hb 2
  have h3 := pow_nonneg hb 3
  linarith

/-- All five signed-chain bounds on the actual iterates, from the seed
to iteration four. Each of the four rational tests is checked in InvSqrt. -/
theorem invSqrt_err_chain {v : ℕ} (hv : AdmittedV v) (i : Fin 5) :
    |err v i.val| < (signedChain i : ℝ) := by
  induction i using Fin.induction with
  | zero =>
    change |err v 0| < ((1 / 25 : ℚ) : ℝ)
    push_cast
    exact err_zero_full hv
  | succ j ih =>
    obtain ⟨hb, hl, hu⟩ := signedChain_step j
    have hb' := (Rat.cast_le (K := ℝ)).mpr hb
    have hl' := (Rat.cast_lt (K := ℝ)).mpr hl
    have hu' := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hb' hl' hu'
    change |err v j.val| < (signedChain j.castSucc : ℝ) at ih
    have h := one_step_signed (t := iter v (seed v) j.val) hv (ih.le.trans hb')
    have hs := sq_le_sq' (abs_le.mp ih.le).1 (abs_le.mp ih.le).2
    change |relErr v ((update v)^[j.val + 1] (seed v))| < _
    rw [Function.iterate_succ_apply', abs_lt]
    change relErr v (iter v (seed v) j.val) ^ 2 ≤ (signedChain j.castSucc : ℝ) ^ 2 at hs
    constructor
    · refine lt_trans ?_ h.1
      linarith only [hs, hl']
    · exact lt_of_lt_of_le h.2 hu'

/-- Four iterations give a relative error strictly below 7u. -/
theorem invSqrt_relErr_full {v : ℕ} (hv : AdmittedV v) :
    |relErr v (invSqrt v)| < ((7 * u : ℚ) : ℝ) :=
  invSqrt_err_chain hv 4

theorem invSqrt_relErr_diag_full (x : ℕ) :
    |relErr (normV x) (invSqrt (normV x))| < ((7 * u : ℚ) : ℝ) :=
  invSqrt_relErr_full (normV_admitted x)

/-- Compatibility with the previous, weaker four-step bound. -/
theorem invSqrt_relErr_sharp {v : ℕ} (hv : AdmittedV v) :
    |relErr v (invSqrt v)| < ((1039 / 100 * u : ℚ) : ℝ) := by
  exact (invSqrt_relErr_full hv).trans ((Rat.cast_lt (K := ℝ)).mpr (by norm_num [u]))

/-- Compatibility with the previous bound for a clamped diagonal. -/
theorem invSqrt_relErr_diag_sharp (x : ℕ) :
    |relErr (normV x) (invSqrt (normV x))| < ((1039 / 100 * u : ℚ) : ℝ) :=
  invSqrt_relErr_sharp (normV_admitted x)

/-! ### The two words: one rounding `R` of the exact product -/

/-- `rounded_shift` with `shift = 55` is `R((head·2^64 + low)/2^119)`. -/
theorem roundedShift_55 (head low : ℕ) (hlow : low < 2 ^ 64) :
    roundedShift head low 55 = (head * 2 ^ 64 + low + 2 ^ 118) / 2 ^ 119 := by
  unfold roundedShift roundUp
  simp only [Bool.not_false, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Nat.reduceSub]
  split_ifs <;> omega

/-- `rounded_shift` with `shift = 6` is `R((head·2^64 + low)/2^70)`. -/
theorem roundedShift_6 (head low : ℕ) (hlow : low < 2 ^ 64) :
    roundedShift head low 6 = (head * 2 ^ 64 + low + 2 ^ 69) / 2 ^ 70 := by
  unfold roundedShift roundUp
  simp only [Bool.not_false, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Nat.reduceSub]
  split_ifs <;> omega

/-- The two limbs of `c·t` as the code forms them. -/
theorem limb_product (c t : ℕ) :
    (c / 2 ^ 64 * t + c % 2 ^ 64 * t / 2 ^ 64) * 2 ^ 64 + c % 2 ^ 64 * t % 2 ^ 64 = c * t := by
  have h1 := Nat.div_add_mod (c % 2 ^ 64 * t) (2 ^ 64)
  have h2 := Nat.div_add_mod c (2 ^ 64)
  generalize c % 2 ^ 64 * t / 2 ^ 64 = p at h1 ⊢
  generalize c % 2 ^ 64 * t % 2 ^ 64 = r at h1 ⊢
  generalize c / 2 ^ 64 = a at h2 ⊢
  generalize c % 2 ^ 64 = b at h1 h2 ⊢
  subst h2
  nlinarith [h1]

/-- The direct word is one rounding: `R(scale·v·t / 2^119)`. -/
theorem directWord_eq (v t scale : ℕ) :
    directWord v t scale = (scale * v * t + 2 ^ 118) / 2 ^ 119 := by
  unfold directWord
  simp only []
  rw [roundedShift_55 _ _ (Nat.mod_lt _ (by positivity)), limb_product]

/-- The mirror word is one rounding: `R(q·scale·t / 2^70)` with `q = 12289`. -/
theorem mirrorWord_eq (t scale : ℕ) :
    mirrorWord t scale = (12289 * scale * t + 2 ^ 69) / 2 ^ 70 := by
  unfold mirrorWord
  simp only []
  rw [roundedShift_6 _ _ (Nat.mod_lt _ (by positivity)), limb_product]

theorem directWord_lt {v t scale : ℕ} (hv : v < 2 ^ 64) (ht : t < 2 ^ 64)
    (hs : scale < 2 ^ 64) : directWord v t scale < 2 ^ 128 := by
  rw [directWord_eq]
  have h : scale * v * t < 2 ^ 64 * 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hs hv) ht
  omega

theorem mirrorWord_lt {t scale : ℕ} (ht : t < 2 ^ 64) (hs : scale < 2 ^ 64) :
    mirrorWord t scale < 2 ^ 128 := by
  rw [mirrorWord_eq]
  have h : 12289 * scale * t < 12289 * 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul'' (by omega) ht
  omega

/-! ### The whole `rounded_leaf_isigmas` -/

theorem select_mask (keep take : ℕ) (hk : keep < 2 ^ 128) (ht : take < 2 ^ 128) (c : Bool) :
    select keep take (selectionMask c) = if c then take else keep := by
  cases c
  · have h : selectionMask false = 0 := by decide +kernel
    simp [select, h]
  · have h : selectionMask true = 2 ^ 128 - 1 := by decide +kernel
    simp only [select, h, Nat.and_two_pow_sub_one_eq_mod, ite_true]
    rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hk ht), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- `clipped` on words is the clamp `min (max x lo) hi`. -/
theorem clipped_eq {x lo hi : ℕ} (hx : x < 2 ^ 128) (hlo : lo < 2 ^ 128) (hhi : hi < 2 ^ 128) :
    clipped x lo hi = min (max x lo) hi := by
  unfold clipped
  simp only []
  rw [select_mask x lo hx hlo]
  rw [select_mask _ hi (by split_ifs <;> assumption) hhi]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

theorem update_lt (v t : ℕ) : update v t < 2 ^ 64 := by
  unfold update; exact Nat.mod_lt _ (by positivity)

theorem invSqrt_lt (v : ℕ) : invSqrt v < 2 ^ 64 := by
  unfold invSqrt iter
  rw [Function.iterate_succ_apply']
  exact update_lt _ _

/-- `rounded_leaf_isigmas` runs the inverse square root on `v = normV x` from `seed v`,
and its two outputs are the clamped direct and mirror words built from `invSqrt (normV x)`. -/
theorem roundedLeafIsigmas_eq (x scale lo hi : ℕ) (hx : x < 2 ^ 128) (hscale : scale < 2 ^ 64)
    (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64) :
    roundedLeafIsigmas x scale lo hi =
      (min (max (directWord (normV x) (invSqrt (normV x)) scale) lo) hi,
       min (max (mirrorWord (invSqrt (normV x)) scale) lo) hi) := by
  have hcl : clipped x (8192 * 2 ^ 64) (18432 * 2 ^ 64) = clampDiag x := by
    rw [clipped_eq hx (by norm_num) (by norm_num)]
    simp only [clampDiag]
    split_ifs <;> omega
  have ht := invSqrt_lt (normV x)
  have hv : normV x < 2 ^ 64 := by have := normV_admitted x; unfold AdmittedV at this; omega
  have key : roundedLeafIsigmas x scale lo hi =
      (clipped (directWord (normV x) (invSqrt (normV x)) scale) lo hi,
       clipped (mirrorWord (invSqrt (normV x)) scale) lo hi) := by
    simp only [roundedLeafIsigmas]
    rw [hcl]
    simp only [normV, invSqrt, Nat.reducePow]
  rw [key, clipped_eq (directWord_lt hv ht hscale) (by omega) (by omega),
    clipped_eq (mirrorWord_lt ht hscale) (by omega) (by omega)]

/-- The same with the words in closed form: each output is the clamp of one rounding
`R` of the exact product, `R(scale·v·t/2^119)` and `R(12289·scale·t/2^70)`, with
`v = normV x = R(clampDiag x / 2^15)` and `t = invSqrt v`. -/
theorem roundedLeafIsigmas_closed (x scale lo hi : ℕ) (hx : x < 2 ^ 128)
    (hscale : scale < 2 ^ 64) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64) :
    roundedLeafIsigmas x scale lo hi =
      (min (max ((scale * normV x * invSqrt (normV x) + 2 ^ 118) / 2 ^ 119) lo) hi,
       min (max ((12289 * scale * invSqrt (normV x) + 2 ^ 69) / 2 ^ 70) lo) hi) := by
  rw [roundedLeafIsigmas_eq x scale lo hi hx hscale hlo hhi, directWord_eq, mirrorWord_eq]

/-! ### The direct and mirror factors before final rounding -/

/-- Relative error of the exact direct product `512·v·t` (before its single rounding)
against the exact factor `√D` of the clamped diagonal `D = clampDiag x / 2^64`
(the scaled standard deviation is this factor times `w_s`). -/
noncomputable def directRatio (x : ℕ) : ℝ :=
  512 * ((normV x : ℝ) / 2 ^ 64) * ((invSqrt (normV x) : ℝ) / 2 ^ 64) /
    Real.sqrt ((clampDiag x : ℝ) / 2 ^ 64) - 1

/-- Relative error of the exact mirror product `t/64` (before its single rounding)
against the exact factor `1/√D` (the scaled standard deviation is `q·w_s` times this factor). -/
noncomputable def mirrorRatio (x : ℕ) : ℝ :=
  ((invSqrt (normV x) : ℝ) / 2 ^ 64) * Real.sqrt ((clampDiag x : ℝ) / 2 ^ 64) / 64 - 1

/-- From `ρ² A = B (1+r)²` with `|A - B| ≤ e/2`, `A ≥ 1/4` and `|r| < 10.39e`: `|ρ - 1| < 12e`. -/
theorem ratio_bound {ρ A B r e : ℝ} (hρ : 0 ≤ ρ) (he : 0 < e) (he1 : e ≤ 1 / 1000)
    (hA : 1 / 4 ≤ A) (hA2 : A ≤ 1) (hBA : B ≤ A + e / 2) (hAB : A ≤ B + e / 2) (hr : |r| < 1039 / 100 * e)
    (heq : ρ ^ 2 * A = B * (1 + r) ^ 2) : |ρ - 1| < 12 * e := by
  obtain ⟨hr1, hr2⟩ := abs_lt.mp hr
  have hB0 : 0 ≤ B := by linarith
  have h1r0 : 0 ≤ 1 + r := by linarith
  have hsq_hi : (1 + r) ^ 2 ≤ (1 + 1039 / 100 * e) ^ 2 :=
    pow_le_pow_left₀ h1r0 (by linarith) 2
  have hsq_lo : (1 - 1039 / 100 * e) ^ 2 ≤ (1 + r) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [abs_lt]
  constructor
  · by_contra hcon
    replace hcon := not_lt.mp hcon
    have hρ1 : ρ ≤ 1 - 12 * e := by linarith
    have hρsq : ρ ^ 2 ≤ (1 - 12 * e) ^ 2 := pow_le_pow_left₀ hρ hρ1 2
    have hL : ρ ^ 2 * A ≤ (1 - 12 * e) ^ 2 * A := mul_le_mul_of_nonneg_right hρsq (by linarith)
    have hR : (A - e / 2) * (1 - 1039 / 100 * e) ^ 2 ≤ B * (1 + r) ^ 2 :=
      mul_le_mul (by linarith) hsq_lo (sq_nonneg _) hB0
    nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ e),
      mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ e * e),
      mul_le_mul_of_nonneg_left hA2 (by positivity : (0 : ℝ) ≤ e * e),
      mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ e),
      mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ e * e)]
  · by_contra hcon
    replace hcon := not_lt.mp hcon
    have hρ1 : 1 + 12 * e ≤ ρ := by linarith
    have hρsq : (1 + 12 * e) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by linarith) hρ1 2
    have hL : (1 + 12 * e) ^ 2 * A ≤ ρ ^ 2 * A := mul_le_mul_of_nonneg_right hρsq (by linarith)
    have hR : B * (1 + r) ^ 2 ≤ (A + e / 2) * (1 + 1039 / 100 * e) ^ 2 :=
      mul_le_mul hBA hsq_hi (sq_nonneg _) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ e),
      mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ e * e),
      mul_le_mul_of_nonneg_left hA2 (by positivity : (0 : ℝ) ≤ e * e),
      mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ e),
      mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ e * e)]

/-- The normalization `v = R(D/2^15)` in reals: `|v/2^64 - D/2^15| ≤ u/2`, `D = clampDiag x/2^64`. -/
theorem normV_real (x : ℕ) :
    ((normV x : ℝ) / 2 ^ 64) ≤ (clampDiag x : ℝ) / 2 ^ 64 / 32768 + 1 / 2 ^ 64 / 2 ∧
    (clampDiag x : ℝ) / 2 ^ 64 / 32768 ≤ (normV x : ℝ) / 2 ^ 64 + 1 / 2 ^ 64 / 2 := by
  have h1 : 32768 * normV x ≤ clampDiag x + 16384 := by rw [normV_eq]; omega
  have h2 : clampDiag x ≤ 32768 * normV x + 16384 := by rw [normV_eq]; omega
  have h1' : (32768 : ℝ) * normV x ≤ clampDiag x + 16384 := by exact_mod_cast h1
  have h2' : (clampDiag x : ℝ) ≤ 32768 * normV x + 16384 := by exact_mod_cast h2
  have hN : (0 : ℝ) < 2 ^ 64 := by positivity
  constructor
  · rw [div_le_iff₀ hN]
    have : ((clampDiag x : ℝ) / 2 ^ 64 / 32768 + 1 / 2 ^ 64 / 2) * 2 ^ 64 =
        ((clampDiag x : ℝ) + 16384) / 32768 := by field_simp; ring
    rw [this]; linarith
  · rw [← sub_nonneg]
    have : (normV x : ℝ) / 2 ^ 64 + 1 / 2 ^ 64 / 2 - (clampDiag x : ℝ) / 2 ^ 64 / 32768 =
        (32768 * (normV x : ℝ) + 16384 - clampDiag x) / (32768 * 2 ^ 64) := by field_simp; ring
    rw [this]
    apply div_nonneg (by linarith) (by positivity)

/-- Normalization in either direction. The normalized factor is between
sqrt(1 - 2u) and its reciprocal, and the latter gives the larger error. -/
theorem normalized_factor_bound {A B : ℝ} (hA : 1 / 4 ≤ A)
    (hBA : B ≤ A + (u : ℝ) / 2) (hAB : A ≤ B + (u : ℝ) / 2) :
    |Real.sqrt (B / A) - 1| ≤ 1 / Real.sqrt (1 - 2 * (u : ℝ)) - 1 ∧
      1 / Real.sqrt (1 - 2 * (u : ℝ)) - 1 < 2 * (u : ℝ) := by
  let e : ℝ := u
  have he : 0 < e := by norm_num [e, u]
  have hsmall : 0 < 1 - 2 * e := by norm_num [e, u]
  have hA0 : 0 < A := by linarith
  have hδ : e / 2 ≤ 2 * e * A := by
    linarith only [mul_le_mul_of_nonneg_left hA he.le]
  have hlo : 1 - 2 * e ≤ B / A := by
    rw [le_div_iff₀ hA0]
    change A ≤ B + e / 2 at hAB
    linarith only [hAB, hδ]
  have hhi : B / A ≤ 1 + 2 * e := by
    rw [div_le_iff₀ hA0]
    change B ≤ A + e / 2 at hBA
    linarith only [hBA, hδ]
  let s := Real.sqrt (1 - 2 * e)
  let t := Real.sqrt (B / A)
  have hs : 0 < s := Real.sqrt_pos.mpr hsmall
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - 2 * e := Real.sq_sqrt hsmall.le
  have ht2 : t ^ 2 = B / A := Real.sq_sqrt (hsmall.le.trans hlo)
  have hl : s ≤ t := Real.sqrt_le_sqrt hlo
  have hu : t ≤ 1 / s := by
    rw [le_div_iff₀ hs, ← pow_le_pow_iff_left₀ (mul_nonneg ht hs.le)
      (by norm_num) (by decide : (2 : ℕ) ≠ 0), mul_pow, hs2, ht2]
    calc
      _ ≤ (1 + 2 * e) * (1 - 2 * e) := mul_le_mul_of_nonneg_right hhi hsmall.le
      _ ≤ _ := by nlinarith only [sq_nonneg e]
  have hsum : 2 - s ≤ 1 / s := by
    rw [le_div_iff₀ hs]
    linarith only [sq_nonneg (s - 1)]
  change |t - 1| ≤ 1 / s - 1 ∧ 1 / s - 1 < 2 * e
  constructor
  · rw [abs_le]
    constructor <;> linarith only [hsum, hl, hu]
  · have h := (Rat.cast_lt (K := ℝ)).mpr leaf_normalization_tests.1
    push_cast at h
    rw [sub_lt_iff_lt_add', div_lt_iff₀ hs,
      ← pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (2 : ℕ) ≠ 0),
      mul_pow, hs2, one_pow]
    exact h

/-- If the exact ratio squared is B/A times the squared Newton
factor, its relative error is below (1+7u)(1+2u)-1, hence below 10u. -/
theorem ratio_bound_full {ρ A B r : ℝ} (hρ : 0 ≤ ρ) (hA : 1 / 4 ≤ A)
    (hBA : B ≤ A + (u : ℝ) / 2) (hAB : A ≤ B + (u : ℝ) / 2)
    (hr : |r| < 7 * (u : ℝ)) (heq : ρ ^ 2 * A = B * (1 + r) ^ 2) :
    |ρ - 1| < 10 * (u : ℝ) := by
  have he : (0 : ℝ) < u := by norm_num [u]
  have he1 : (u : ℝ) ≤ 1 / 1000 := by norm_num [u]
  have hA0 : 0 < A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hr0 : 0 ≤ 1 + r := by linarith [(abs_lt.mp hr).1]
  have hfac : ρ = Real.sqrt (B / A) * (1 + r) := by
    rw [← pow_left_inj₀ hρ (by positivity) (by decide : (2 : ℕ) ≠ 0), mul_pow,
      Real.sq_sqrt (div_nonneg hB0 hA0.le), div_mul_eq_mul_div, eq_div_iff hA0.ne']
    exact heq
  obtain ⟨hn, hn'⟩ := normalized_factor_bound hA hBA hAB
  have hmul : (1 + 7 * (u : ℝ)) * (1 + 2 * (u : ℝ)) - 1 < 10 * (u : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr leaf_normalization_tests.2
    push_cast at h
    exact h
  calc
    |ρ - 1| = |(Real.sqrt (B / A) - 1) * (1 + r) + r| := by
      rw [hfac]
      congr 1
      ring
    _ ≤ |Real.sqrt (B / A) - 1| * |1 + r| + |r| := by
      rw [← abs_mul]
      exact abs_add_le _ _
    _ ≤ 2 * (u : ℝ) * (1 + 7 * (u : ℝ)) + 7 * (u : ℝ) := by
      rw [abs_of_nonneg hr0]
      exact add_le_add (mul_le_mul (hn.trans hn'.le) (add_le_add_right
        (le_trans (le_abs_self r) hr.le) _) hr0 (by positivity)) hr.le
    _ = (1 + 7 * (u : ℝ)) * (1 + 2 * (u : ℝ)) - 1 := by ring
    _ < _ := hmul

/-- Both exact products are within 10u of their respective target
factors before the final word rounding. This includes normalization. -/
theorem leaf_allowance_full (x : ℕ) :
    |directRatio x| < ((10 * u : ℚ) : ℝ) ∧ |mirrorRatio x| < ((10 * u : ℚ) : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 ^ 64 := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN]; positivity
  have he : (u : ℝ) = 1 / N := by unfold u; push_cast; rw [hN]
  have hrel := invSqrt_relErr_diag_full x
  push_cast at hrel ⊢
  obtain ⟨hn1, hn2⟩ := normV_real x
  rw [← hN, ← he] at hn1 hn2
  obtain ⟨hV1, hV2⟩ := admitted_real (normV_admitted x) hN
  obtain ⟨hc1, hc2⟩ := clampDiag_range x
  have hc1' : 8192 * N ≤ (clampDiag x : ℝ) := by rw [hN]; exact_mod_cast hc1
  have hc2' : (clampDiag x : ℝ) ≤ 18432 * N := by rw [hN]; exact_mod_cast hc2
  unfold directRatio mirrorRatio
  rw [← hN]
  unfold relErr at hrel
  rw [← hN] at hrel
  generalize (normV x : ℝ) / N = V at hrel hn1 hn2 hV1 hV2 ⊢
  generalize (invSqrt (normV x) : ℝ) / N = T at hrel ⊢
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (clampDiag x : ℝ) / N := ⟨_, rfl⟩
  rw [← hD] at hn1 hn2 ⊢
  have hD1 : 8192 ≤ D := by rw [hD, le_div_iff₀ hNpos]; linarith
  have hD2 : D ≤ 18432 := by rw [hD, div_le_iff₀ hNpos]; linarith
  have hA : 1 / 4 ≤ D / 32768 := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (8 * V) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 8 * V := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  rw [← hs] at hrel
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Real.sqrt D := ⟨_, rfl⟩
  have hd2 : d ^ 2 = D := by rw [hd]; exact Real.sq_sqrt (by linarith)
  have hdpos : 0 < d := by rw [hd]; exact Real.sqrt_pos.mpr (by linarith)
  rw [← hd]
  have hT0 : 0 ≤ T := by
    by_contra h
    replace h := not_le.mp h
    have : T * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le hs0
    have := (abs_lt.mp hrel).1
    have : 7 * (u : ℝ) < 1 := by norm_num [u]
    linarith
  have hV0 : 0 ≤ V := by linarith
  constructor
  · -- ρ = 512 V T / d, ρ² (D/32768) = V (T s)²
    have hρ0 : 0 ≤ 512 * V * T / d := div_nonneg (by positivity) hdpos.le
    have heq : (512 * V * T / d) ^ 2 * (D / 32768) = V * (1 + (T * s - 1)) ^ 2 := by
      have h1 : (1 + (T * s - 1)) ^ 2 = T ^ 2 * (8 * V) := by rw [← hs2]; ring
      have hd0 : d ≠ 0 := hdpos.ne'
      rw [h1, div_pow, ← hd2]
      field_simp
      ring
    exact ratio_bound_full hρ0 hA hn1 hn2 hrel heq
  · -- μ = T d / 64, μ² V = (D/32768) (T s)²
    have hμ0 : 0 ≤ T * d / 64 := by positivity
    have heq : (T * d / 64) ^ 2 * V = D / 32768 * (1 + (T * s - 1)) ^ 2 := by
      have : (1 + (T * s - 1)) ^ 2 = T ^ 2 * (8 * V) := by rw [← hs2]; ring
      rw [this, div_pow, mul_pow, hd2]; ring
    exact ratio_bound_full hμ0 hV1 hn2 hn1 hrel heq

/-- The 12u allowance consumed by the expansion proof. -/
theorem leaf_allowance (x : ℕ) :
    |directRatio x| < ((12 * u : ℚ) : ℝ) ∧ |mirrorRatio x| < ((12 * u : ℚ) : ℝ) := by
  have h : ((10 * u : ℚ) : ℝ) < ((12 * u : ℚ) : ℝ) := by norm_num [u]
  obtain ⟨hd, hm⟩ := leaf_allowance_full x
  exact ⟨hd.trans h, hm.trans h⟩

end FalconQ64.Math
