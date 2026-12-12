/-
Certificate `Cert.DirectDecoder`: the interval layout of `direct_group.rs` (`STARTS_512`,
`STARTS_1024`, `descriptor`) as specified by `Spec.DirectGroup.cellIndex`, and the capacity of every
interval.

Python mirrored: `checks/kernels/samplerzac.py::certify_slots` (layout checks and the capacity
inequality `probability * (1 + 2^-48.01) < cells / 2^14`).

Contents.
* Tables (`tables_ok`): `starts deg 0 = 0`, `starts deg j = j` for `j ≤ 22`, strictly increasing,
  `starts deg 36 = 16384`.
* Decoder (`cellIndex_spec`, `cellIndex_eq_iff`): for every prefix `p < 2^20` the interval index
  `cellIndex deg p < 36` is the unique `j` with `64 · starts j ≤ p < 64 · starts (j+1)`, i.e. the
  largest `j` with `64 · starts j ≤ p` (kernel check over the 16384 cells of each degree). Hence the
  row `p - 64 · starts j` is below `64 · cellCount j` and the 36 intervals partition `[0, 2^20)`.
* Capacities (`capacity`): for every interval `j`, every admitted reciprocal standard deviation
  `v ∈ [V₋, V₊] / 2^64` of the degree and every distance `t ≥ dist_j` of the noncentral integer
  (`dist_j = k` on the far side, `k - 1/2` on the near side, `k = 18 - j/2`; `distQ` in quarters):
  `v/√(2π) · exp(-(v t)²/2) · (1 + 2^-48.01) < cellCount j / 2^14`. The maximum over `v` is at the
  admitted point closest to `1/dist_j` (`peak_dec`, `peak_inc`, `peak_mid`); its value is enclosed by
  directed dyadic arithmetic (`Cert.Online.Box`, `Cert.Budget.BoxX`, scale `2^180`) and compared with
  the cell count by the kernel (`cap_checks`).
-/
import FalconQ64.Spec.DirectGroup
import FalconQ64.Cert.Budget

set_option autoImplicit false

namespace FalconQ64.Cert.DirectDecoder

open FalconQ64.Spec FalconQ64.Spec.DirectGroup
open FalconQ64.Cert.Online (Box boxScale)
open FalconQ64.Cert.Budget.BoxX (expNeg piBox)

/-! ## Tables -/

/-- The table checks of `certify_slots`. -/
def tablesCheck (deg : Degree) : Bool :=
  (List.range 36).all (fun j => decide (starts deg j < starts deg (j + 1))) &&
    decide (starts deg 0 = 0) && decide (starts deg 36 = 16384) &&
    (List.range 23).all (fun j => decide (starts deg j = j))

theorem tables_ok (deg : Degree) : tablesCheck deg = true := by
  cases deg <;> decide +kernel

theorem starts_lt_succ (deg : Degree) (j : ℕ) (hj : j < 36) : starts deg j < starts deg (j + 1) := by
  have h := tables_ok deg
  simp only [tablesCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.1.1.1 j hj

theorem starts_last (deg : Degree) : starts deg 36 = 16384 := by
  have h := tables_ok deg
  simp only [tablesCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem starts_mono (deg : Degree) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 36) :
    starts deg i ≤ starts deg j := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (starts_lt_succ deg j (by omega)).le

/-! ## Decoder -/

/-- `cellIndex` as a function of the cell `prefix / 64`. -/
def cellIdx (deg : Degree) (c : ℕ) : ℕ :=
  min c 22 + ((List.range 13).filter fun i => starts deg (23 + i) ≤ c).length

theorem cellIndex_eq (deg : Degree) (p : ℕ) : cellIndex deg p = cellIdx deg (p / 64) := rfl

/-- The decoder check of one cell: its index names an interval that contains it. -/
def cellCheck (deg : Degree) (c : ℕ) : Bool :=
  decide (cellIdx deg c < 36) && decide (starts deg (cellIdx deg c) ≤ c) &&
    decide (c < starts deg (cellIdx deg c + 1))

theorem cells_ok (deg : Degree) : (List.range 16384).all (cellCheck deg) = true := by
  cases deg <;> decide +kernel

theorem cellIdx_spec (deg : Degree) (c : ℕ) (hc : c < 16384) :
    cellIdx deg c < 36 ∧ starts deg (cellIdx deg c) ≤ c ∧ c < starts deg (cellIdx deg c + 1) := by
  have h := List.all_eq_true.1 (cells_ok deg) c (List.mem_range.2 hc)
  simp only [cellCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The intervals are disjoint. -/
theorem interval_unique (deg : Degree) {i j c : ℕ} (hi : i < 36) (hj : j < 36)
    (h1 : starts deg i ≤ c) (h2 : c < starts deg (i + 1)) (h3 : starts deg j ≤ c)
    (h4 : c < starts deg (j + 1)) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := starts_mono deg (show i + 1 ≤ j by omega) (by omega); omega
  · have := starts_mono deg (show j + 1 ≤ i by omega) (by omega); omega

/-- **The decoder**: the interval of a prefix contains it. -/
theorem cellIndex_spec (deg : Degree) (p : ℕ) (hp : p < 2 ^ 20) :
    cellIndex deg p < 36 ∧ 64 * starts deg (cellIndex deg p) ≤ p ∧
      p < 64 * starts deg (cellIndex deg p + 1) := by
  rw [cellIndex_eq]
  obtain ⟨h1, h2, h3⟩ := cellIdx_spec deg (p / 64) (by omega)
  exact ⟨h1, by omega, by omega⟩

/-- **Uniqueness**: the interval of a prefix is the only one containing it. -/
theorem cellIndex_eq_iff (deg : Degree) (p i : ℕ) (hp : p < 2 ^ 20) (hi : i < 36) :
    cellIndex deg p = i ↔ 64 * starts deg i ≤ p ∧ p < 64 * starts deg (i + 1) := by
  obtain ⟨h1, h2, h3⟩ := cellIndex_spec deg p hp
  constructor
  · rintro rfl; exact ⟨h2, h3⟩
  · rintro ⟨h4, h5⟩
    exact interval_unique deg h1 hi (c := p / 64) (by omega) (by omega) (by omega) (by omega)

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

theorem cap_checks (deg : Degree) : (List.range 36).all (capCheck deg) = true := by
  cases deg <;> decide +kernel

/-- **Interval capacities** (`certify_slots`): for every interval, every admitted reciprocal standard deviation
`v ∈ [V₋, V₊]/2^64` and every distance `t ≥ dist` of the noncentral integer,
`v/√(2π) · exp(-(v t)²/2) · (1 + 2^-48.01) < cellCount / 2^14`. -/
theorem capacity (deg : Degree) (i : ℕ) (hi : i < 36) (v t : ℝ)
    (hv1 : ((isigmaBounds deg).1 : ℝ) / 2 ^ 64 ≤ v)
    (hv2 : v ≤ ((isigmaBounds deg).2 : ℝ) / 2 ^ 64) (ht : (distQ i : ℝ) / 4 ≤ t) :
    cellMass v t < (cellCount deg i : ℝ) / 16384 := by
  have hcheck : capCheck deg i = true := List.all_eq_true.1 (cap_checks deg) i (List.mem_range.2 hi)
  have hD := distQ_pos i hi
  set D := distQ i with hDdef
  set d : ℝ := (D : ℝ) / 4 with hd
  have hd0 : 0 < d := by rw [hd]; positivity
  set lo := (isigmaBounds deg).1 with hlo
  set hiw := (isigmaBounds deg).2 with hhiw
  have hlo0 : 0 < lo := by rw [hlo]; cases deg <;> decide
  have hv0 : 0 ≤ v := le_trans (by positivity) hv1
  have hs : 0 ≤ 1 / Real.sqrt (2 * Real.pi) := by positivity
  have hE : (0 : ℝ) ≤ 1 + (epsNum : ℝ) / 2 ^ 100 := by positivity
  -- reduce to `t = d` and to the dyadic `ε`
  have hred : cellMass v t ≤ 1 / Real.sqrt (2 * Real.pi) *
      (v * Real.exp (-((v * d) ^ 2) / 2)) * (1 + (epsNum : ℝ) / 2 ^ 100) := by
    unfold cellMass
    have h1 := exp_dist_anti (v := v) hd0.le ht
    have h2 := eps_le
    calc v / Real.sqrt (2 * Real.pi) * Real.exp (-((v * t) ^ 2) / 2) *
          (1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100))
        = 1 / Real.sqrt (2 * Real.pi) * (v * Real.exp (-((v * t) ^ 2) / 2)) *
          (1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100)) := by ring
      _ ≤ _ := by gcongr
  refine lt_of_le_of_lt hred ?_
  unfold capCheck at hcheck
  simp only [← hDdef, ← hlo, ← hhiw] at hcheck
  by_cases hA : 4 * 2 ^ 64 ≤ lo * D
  · rw [if_pos hA] at hcheck
    have hA' : 1 ≤ (lo : ℝ) / 2 ^ 64 * d := by
      rw [hd]; have : (4 * 2 ^ 64 : ℝ) ≤ lo * D := by exact_mod_cast hA
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]; linarith
    have hp := peak_dec (u := (lo : ℝ) / 2 ^ 64) (v := v) (d := d) (by positivity) hv1 hd0.le hA'
    have hc := boxBelow_sound _ _ hcheck
    rw [massBox_val _ _ _ (by positivity)] at hc
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hc
    rw [← hd] at hc
    calc 1 / Real.sqrt (2 * Real.pi) * (v * Real.exp (-((v * d) ^ 2) / 2)) *
          (1 + (epsNum : ℝ) / 2 ^ 100)
        ≤ 1 / Real.sqrt (2 * Real.pi) * ((lo : ℝ) / 2 ^ 64 *
            Real.exp (-(((lo : ℝ) / 2 ^ 64 * d) ^ 2) / 2)) * (1 + (epsNum : ℝ) / 2 ^ 100) := by
          gcongr
      _ < _ := hc
  rw [if_neg hA] at hcheck
  by_cases hB : hiw * D ≤ 4 * 2 ^ 64
  · rw [if_pos hB] at hcheck
    have hB' : (hiw : ℝ) / 2 ^ 64 * d ≤ 1 := by
      rw [hd]; have : (hiw : ℝ) * D ≤ 4 * 2 ^ 64 := by exact_mod_cast hB
      rw [div_mul_div_comm, div_le_iff₀ (by positivity)]; linarith
    have hp := peak_inc (u := (hiw : ℝ) / 2 ^ 64) (v := v) (d := d) hv0 hv2 hd0.le hB'
    have hc := boxBelow_sound _ _ hcheck
    rw [massBox_val _ _ _ (by positivity)] at hc
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hc
    rw [← hd] at hc
    calc 1 / Real.sqrt (2 * Real.pi) * (v * Real.exp (-((v * d) ^ 2) / 2)) *
          (1 + (epsNum : ℝ) / 2 ^ 100)
        ≤ 1 / Real.sqrt (2 * Real.pi) * ((hiw : ℝ) / 2 ^ 64 *
            Real.exp (-(((hiw : ℝ) / 2 ^ 64 * d) ^ 2) / 2)) * (1 + (epsNum : ℝ) / 2 ^ 100) := by
          gcongr
      _ < _ := hc
  · rw [if_neg hB, Bool.and_eq_true] at hcheck
    have hc := boxBelow_sound _ _ hcheck.2
    rw [midBox_val] at hc
    rw [← hd] at hc
    have hp := peak_mid (v := v) (d := d) hv0 hd0
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hs) hE) hc

end FalconQ64.Cert.DirectDecoder
