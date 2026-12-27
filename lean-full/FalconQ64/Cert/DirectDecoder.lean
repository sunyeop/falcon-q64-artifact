/-
Certificate `Cert.DirectDecoder`: the interval layout of `direct_group.rs` (`STARTS_512`,
`STARTS_1024`, `descriptor`) as specified by `Spec.DirectGroup.cellIndex`, and the capacity of every
interval.

Python mirrored: `checks/kernels/samplerzac.py::certify_slots` (layout checks and the capacity
inequality `probability * (1 + 2^-48.01) < cells / 2^14`).

Contents.
* Tables (`tables_ok` in `Cert.DecoderLayout`): `starts deg 0 = 0`, `starts deg j = j` for `j ≤ 22`, strictly increasing,
  `starts deg 36 = 16384`.
* Decoder (`cellIndex_spec`, `cellIndex_eq_iff`): for every prefix `p < 2^20` the interval index
  `cellIndex deg p < 36` is the unique `j` with `64 · starts j ≤ p < 64 · starts (j+1)`, i.e. the
  largest `j` with `64 · starts j ≤ p` (by induction on the 13 threshold tests). Hence the
  row `p - 64 · starts j` is below `64 · cellCount j` and the 36 intervals partition `[0, 2^20)`.
* Capacities (`capacity`): for every interval `j`, every admitted reciprocal standard deviation
  `v ∈ [V₋, V₊] / 2^64` of the degree and every distance `t ≥ dist_j` of the noncentral integer
  (`dist_j = k` on the far side, `k - 1/2` on the near side, `k = 18 - j/2`; `distQ` in quarters):
  `v/√(2π) · exp(-(v t)²/2) · (1 + 2^-48.01) < cellCount j / 2^14`. The maximum over `v` is at the
  admitted point closest to `1/dist_j` (`peak_dec`, `peak_inc`, `peak_mid`); its value is enclosed by
  directed dyadic arithmetic (`Cert.Online.Box`, `Cert.Budget.BoxX`, scale `2^180`) and compared with
  the certified ceiling and final allocation by the kernel (`cap_checks`).
-/
import FalconQ64.Cert.FullPartition

set_option autoImplicit false

namespace FalconQ64.Cert.DirectDecoder

open FalconQ64.Spec FalconQ64.Spec.DirectGroup

theorem cap_checks (deg : Degree) : (List.range 36).all (capCheck deg) = true := by
  exact List.all_eq_true.mpr fun j hj => FullPartition.capacity_check deg j (List.mem_range.mp hj)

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
  · rw [ite_eq_left hA] at hcheck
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
  rw [ite_eq_right hA] at hcheck
  by_cases hB : hiw * D ≤ 4 * 2 ^ 64
  · rw [ite_eq_left hB] at hcheck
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
  · rw [ite_eq_right hB, Bool.and_eq_true] at hcheck
    have hc := boxBelow_sound _ _ hcheck.2
    rw [midBox_val] at hc
    rw [← hd] at hc
    have hp := peak_mid (v := v) (d := d) hv0 hd0
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hs) hE) hc

end FalconQ64.Cert.DirectDecoder
