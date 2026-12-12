/-
Explicit cell masses of the operational kernel `K` (the input of `Cert.DirectMoment.CellMasses`).

With `margK deg h k z := dens ((K deg h k).map Prod.fst) z`, `h = (w, C)`, `C < 2^64`,
`m = C / 2^63` (`centreOf C`, the nearest integer, ties up):
* `margK_cell_pos`: `k > 0`, noncentral `z` (`z ≠ m`, `|z - m| ≤ 18`): `margK deg h k z = W z / 2^84`;
* `margK_cell_zero`: `k = 0`, noncentral `z`: `margK deg h 0 z = (W z / 2^64 : ℕ) / 2^20` (`= hi / 2^20`);
* nothing lies outside `m ± 18` and the center takes the rest (from `oneCore_eq`);
* `boundary_mass`: the total probability of a boundary prefix (`row = hi`) is at most `36 / 2^20`.

`W z = 2^64 hi + lo` (`Wz`, `cellW`) with `(hi, lo) = endpoint distance (scaledSquareOf w)
(scaleOf w)` for the `distance` computed in `oneCore` for the interval whose output is `z`
(`cellIdx`, `cellOut`, `distOf`).

Inputs: the layout certificate `Cert.DirectDecoder` (`cellIndex_spec`, `cellIndex_eq_iff`) and the
explicit hypothesis `EndpointFits deg w C`: every endpoint lies within its interval,
`W ≤ cellCount · 2^70` (proved in `Math.DirectEndpoint.endpointFits_of_admitted` from `CellApprox` and
`Cert.DirectDecoder.capacity`). Without it the interval would be truncated at its last row.

Proof: the output of `oneCore` is `cellOut C j` on a hit (`take`) of the decoded interval `j`, else
the center (`oneCore_eq`); `cellOut C` is injective on the 36 indices and avoids the center
(`cellOut_spec`); the prefixes of interval `i` are exactly `[64 starts i, 64 starts (i+1))`
(`cellIndex_eq_iff`); counting the (prefix, reserve word) pairs gives `2^64 hi + lo` (`sum_phi`).
-/
import FalconQ64.Math.DirectBlockMoment
import FalconQ64.Cert.DirectDecoder
import FalconQ64.Cert.DirectReserve

set_option autoImplicit false

namespace FalconQ64.Math.DirectCellMass

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.PathDist
open FalconQ64.Math.DirectBlockDist FalconQ64.Math.DirectBlockMoment
open FalconQ64.Cert.DirectDecoder
open scoped ENNReal

/-! ### Definitions -/

/-- Output marginal of the operational kernel. -/
noncomputable def margK (deg : Degree) (h : ℕ × ℕ) (k : ℕ) (z : ℤ) : ℝ :=
  dens ((K deg h k).map Prod.fst) z

/-- The center `m = C / 2^63` (`flip` of `oneCore`). -/
def centreOf (C : ℕ) : ℤ := ((C / 2 ^ 63 : ℕ) : ℤ)

/-- The distance word `d` of `oneCore` (distance of the center to `m`, in `2^-64`). -/
def dOf (C : ℕ) : ℕ := if C / 2 ^ 63 ≠ 0 then (2 ^ 64 - C) % 2 ^ 64 else C

/-- The `distance` argument of `endpoint` in `oneCore` for interval `i`. -/
def distOf (C i : ℕ) : ℕ :=
  ((18 - i / 2) * 2 ^ 58 + (if i % 2 ≠ 0 then (2 ^ 64 - dOf C / 2 ^ 6) % 2 ^ 64 else dOf C / 2 ^ 6))
    % 2 ^ 64

/-- The output of a hit in interval `i` (`oneCore` with `offset = radius`). -/
def cellOut (C i : ℕ) : ℤ :=
  ((C / 2 ^ 63 : ℕ) : ℤ) + (1 - 2 * (((C / 2 ^ 63) ^^^ (1 - i % 2) : ℕ) : ℤ)) * ((18 - i / 2 : ℕ) : ℤ)

/-- `(hi, lo)` of interval `i`. -/
def cellEnd (w C i : ℕ) : ℕ × ℕ := endpoint (distOf C i) (scaledSquareOf w) (scaleOf w)

/-- The 84-bit endpoint `W = 2^64 hi + lo` of interval `i`. -/
def cellW (w C i : ℕ) : ℕ := 2 ^ 64 * (cellEnd w C i).1 + (cellEnd w C i).2

/-- The interval whose output is the noncentral integer `z`. -/
def cellIdx (C : ℕ) (z : ℤ) : ℕ :=
  if centreOf C < z then 2 * (18 - (z - centreOf C).toNat) + (1 - C / 2 ^ 63)
  else 2 * (18 - (centreOf C - z).toNat) + C / 2 ^ 63

/-- The integer endpoint `W z = 2^64 hi + lo` of the interval with output `z`. -/
def Wz (w C : ℕ) (z : ℤ) : ℕ := cellW w C (cellIdx C z)

/-- **Endpoint fit** (proved in `Math.DirectEndpoint`): every endpoint fits in its interval,
`W ≤ cellCount · 2^70` (`64 · cellCount` rows of `2^64` values of the 84-bit uniform integer). -/
def EndpointFits (deg : Degree) (w C : ℕ) : Prop :=
  ∀ i < 36, cellW w C i ≤ cellCount deg i * 2 ^ 70

/-! ### The output map of one draw -/

theorem flip_le (C : ℕ) (hC : C < 2 ^ 64) : C / 2 ^ 63 ≤ 1 := by
  rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]; omega

/-- The interval index is below 36 for every argument (`min(·, 22)` plus at most 13). -/
theorem cellIndex_lt (deg : Degree) (p : ℕ) : cellIndex deg p < 36 := by
  unfold cellIndex
  have h1 := List.length_filter_le (fun i => decide (starts deg (23 + i) ≤ p / 64)) (List.range 13)
  rw [List.length_range] at h1
  have h2 : min (p / 64) 22 ≤ 22 := min_le_right _ _
  omega

theorem endpoint_lo_lt (d ss sc : ℕ) : (endpoint d ss sc).2 < 2 ^ 64 := by
  unfold endpoint
  dsimp only
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · exact Nat.mod_lt _ (by norm_num)
  · norm_num

/-- `oneCore`'s output, definitionally. -/
theorem oneCore_fst (deg : Degree) (C p ss sc s : ℕ) :
    (oneCore deg C p ss sc s).1 = centreOf C +
      (1 - 2 * (((C / 2 ^ 63) ^^^ (1 - cellIndex deg p % 2) : ℕ) : ℤ)) *
      ((if (decide (cellRow deg p < (endpoint (distOf C (cellIndex deg p)) ss sc).1) ||
          (decide (cellRow deg p = (endpoint (distOf C (cellIndex deg p)) ss sc).1) &&
            decide (s < (endpoint (distOf C (cellIndex deg p)) ss sc).2))) = true
        then 18 - cellIndex deg p / 2 else 0 : ℕ) : ℤ) := rfl

/-- `oneCore`'s output: `cellOut` of the decoded interval on a hit, else the center. -/
theorem oneCore_eq (deg : Degree) (C p ss sc s : ℕ) :
    (oneCore deg C p ss sc s).1 =
      if (cellRow deg p < (endpoint (distOf C (cellIndex deg p)) ss sc).1 ∨
          (cellRow deg p = (endpoint (distOf C (cellIndex deg p)) ss sc).1 ∧
            s < (endpoint (distOf C (cellIndex deg p)) ss sc).2))
      then cellOut C (cellIndex deg p) else centreOf C := by
  rw [oneCore_fst]
  unfold cellOut centreOf
  generalize cellIndex deg p = j
  generalize cellRow deg p = r
  generalize endpoint (distOf C j) ss sc = ep
  by_cases h : (r < ep.1 ∨ (r = ep.1 ∧ s < ep.2))
  · rw [if_pos h, if_pos (by simpa using h)]
  · rw [if_neg h, if_neg (by simpa using h)]
    simp

theorem cellOut_formula (C i : ℕ) (hf : C / 2 ^ 63 ≤ 1) :
    cellOut C i = centreOf C +
      (if i % 2 = 1 - C / 2 ^ 63 then (1 : ℤ) else -1) * ((18 - i / 2 : ℕ) : ℤ) := by
  unfold cellOut centreOf
  generalize C / 2 ^ 63 = f at *
  interval_cases f <;> rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

theorem cellOut_spec (C i : ℕ) (hC : C < 2 ^ 64) (hi : i < 36) :
    cellOut C i ≠ centreOf C ∧ centreOf C - 18 ≤ cellOut C i ∧ cellOut C i ≤ centreOf C + 18 ∧
      cellIdx C (cellOut C i) = i := by
  have hf := flip_le C hC
  rw [cellOut_formula C i hf]
  unfold cellIdx centreOf
  split_ifs <;> omega

theorem cellOut_inj (C : ℕ) (hC : C < 2 ^ 64) {i j : ℕ} (hi : i < 36) (hj : j < 36)
    (h : cellOut C i = cellOut C j) : i = j := by
  rw [← (cellOut_spec C i hC hi).2.2.2, ← (cellOut_spec C j hC hj).2.2.2, h]

theorem cellIdx_spec (C : ℕ) (hC : C < 2 ^ 64) (z : ℤ) (h0 : z ≠ centreOf C)
    (h1 : centreOf C - 18 ≤ z) (h2 : z ≤ centreOf C + 18) :
    cellIdx C z < 36 ∧ cellOut C (cellIdx C z) = z := by
  have hf := flip_le C hC
  refine ⟨?_, ?_⟩
  · unfold cellIdx; unfold centreOf at *; split_ifs <;> omega
  · rw [cellOut_formula _ _ hf]
    unfold cellIdx; unfold centreOf at *
    split_ifs <;> omega

/-- The (prefix, reserve word) pairs giving the output of interval `i`. -/
theorem out_eq_iff (deg : Degree) (C ss sc i p s : ℕ) (hC : C < 2 ^ 64) (hi : i < 36)
    (hp : p < 2 ^ 20) :
    (oneCore deg C p ss sc s).1 = cellOut C i ↔
      (64 * starts deg i ≤ p ∧ p < 64 * starts deg i + 64 * cellCount deg i) ∧
        (p - 64 * starts deg i < (endpoint (distOf C i) ss sc).1 ∨
          (p - 64 * starts deg i = (endpoint (distOf C i) ss sc).1 ∧
            s < (endpoint (distOf C i) ss sc).2)) := by
  rw [oneCore_eq]
  obtain ⟨hj, -, -⟩ := cellIndex_spec deg p hp
  have hcell := cellIndex_eq_iff deg p i hp hi
  have hrow : cellRow deg p = p - 64 * starts deg (cellIndex deg p) := rfl
  have hcnt : 64 * starts deg i + 64 * cellCount deg i = 64 * starts deg (i + 1) := by
    unfold cellCount; have := starts_lt_succ deg i hi; omega
  rw [hcnt, hrow]
  generalize hjdef : cellIndex deg p = j at hj hcell
  split_ifs with ht
  · constructor
    · intro he
      have hji : j = i := cellOut_inj C hC hj hi he
      subst hji
      exact ⟨hcell.1 rfl, ht⟩
    · rintro ⟨hbd, -⟩
      rw [hcell.2 hbd]
  · constructor
    · intro he
      exact absurd he.symm (cellOut_spec C i hC hi).1
    · rintro ⟨hbd, ht'⟩
      have hji := hcell.2 hbd
      subst hji
      exact absurd ht' ht

/-! ### Counting -/

theorem dens_map_uniform {α β : Type} [Fintype α] [Nonempty α] [DecidableEq β] (φ : α → β)
    (b : β) :
    dens ((uniformPMF α).map φ) b =
      ((∑ a, if φ a = b then 1 else 0 : ℕ) : ℝ) / Fintype.card α := by
  unfold dens
  rw [PMF.map_apply, tsum_fintype]
  rw [Finset.sum_congr rfl (g := fun a => ((if φ a = b then 1 else 0 : ℕ) : ℝ≥0∞) *
    ((Fintype.card α : ℝ≥0∞))⁻¹) (fun a _ => by
      rw [uniformPMF_apply]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp)]
  rw [← Finset.sum_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← Nat.cast_sum, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv]

theorem sum_lt_range (lo : ℕ) : ∀ N, ∑ s ∈ Finset.range N, (if s < lo then 1 else 0) = min lo N
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_lt_range lo N]
    split_ifs <;> omega

theorem sum_phi (N hi lo : ℕ) : ∀ L,
    ∑ r ∈ Finset.range L, (if r < hi then N else if r = hi then lo else 0) =
      N * min hi L + (if hi < L then lo else 0)
  | 0 => by simp
  | L + 1 => by
    rw [Finset.sum_range_succ, sum_phi N hi lo L]
    rcases lt_trichotomy L hi with h | h | h
    · rw [if_pos h, min_eq_right h.le, min_eq_right (show L + 1 ≤ hi by omega),
        if_neg (show ¬ hi < L by omega), if_neg (show ¬ hi < L + 1 by omega)]
      ring
    · rw [if_neg (show ¬ L < hi by omega), if_pos h, min_eq_left (show hi ≤ L by omega),
        min_eq_left (show hi ≤ L + 1 by omega), if_neg (show ¬ hi < L by omega),
        if_pos (show hi < L + 1 by omega)]
      ring
    · rw [if_neg (show ¬ L < hi by omega), if_neg (show ¬ L = hi by omega),
        min_eq_left (show hi ≤ L by omega), min_eq_left (show hi ≤ L + 1 by omega),
        if_pos h, if_pos (show hi < L + 1 by omega)]
      ring

theorem sum_lt (hi : ℕ) : ∀ L, ∑ r ∈ Finset.range L, (if r < hi then 1 else 0) = min hi L :=
  sum_lt_range hi

theorem sum_s (N lo rel hi : ℕ) (A : Prop) [Decidable A] (hlo : lo ≤ N) :
    ∑ s ∈ Finset.range N, (if A ∧ (rel < hi ∨ (rel = hi ∧ s < lo)) then 1 else 0) =
      if A then (if rel < hi then N else if rel = hi then lo else 0) else 0 := by
  by_cases hA : A
  · by_cases h1 : rel < hi
    · simp [hA, h1]
    · by_cases h2 : rel = hi
      · subst h2
        simp only [hA, lt_irrefl, true_and, false_or, if_true, if_false]
        rw [sum_lt_range lo N]
        omega
      · simp [hA, h1, h2]
  · simp [hA]

theorem sum_cell (a L M : ℕ) (hM : a + L ≤ M) (φ : ℕ → ℕ) :
    ∑ p ∈ Finset.range M, (if a ≤ p ∧ p < a + L then φ (p - a) else 0) =
      ∑ r ∈ Finset.range L, φ r := by
  rw [← Finset.sum_filter]
  have e : (Finset.range M).filter (fun p => a ≤ p ∧ p < a + L) = Finset.Ico a (a + L) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  simp

theorem cell_end_le (deg : Degree) (i : ℕ) (hi : i < 36) :
    64 * starts deg i + 64 * cellCount deg i ≤ 2 ^ 20 := by
  have h1 := starts_lt_succ deg i hi
  have h2 := starts_mono deg (show i + 1 ≤ 36 by omega) le_rfl
  rw [starts_last] at h2
  unfold cellCount; omega

/-- The number of (prefix, reserve word) pairs with output `cellOut C i` is `W`. -/
theorem count_pos (deg : Degree) (w C i : ℕ) (hC : C < 2 ^ 64) (hi : i < 36)
    (hfit : cellW w C i ≤ cellCount deg i * 2 ^ 70) :
    (∑ ps : Fin (2 ^ 20) × Fin (2 ^ 64),
      if (oneCore deg C ps.1 (scaledSquareOf w) (scaleOf w) ps.2).1 = cellOut C i then 1 else 0) =
      cellW w C i := by
  set ss := scaledSquareOf w
  set sc := scaleOf w
  set a := 64 * starts deg i with ha
  set L := 64 * cellCount deg i with hL
  set hi' := (endpoint (distOf C i) ss sc).1 with hhi
  set lo := (endpoint (distOf C i) ss sc).2 with hlo
  have hlo64 : lo < 2 ^ 64 := endpoint_lo_lt _ _ _
  have haL : a + L ≤ 2 ^ 20 := cell_end_le deg i hi
  rw [Fintype.sum_prod_type]
  calc (∑ p : Fin (2 ^ 20), ∑ s : Fin (2 ^ 64),
        if (oneCore deg C ↑p ss sc ↑s).1 = cellOut C i then 1 else 0)
      = ∑ p : Fin (2 ^ 20), ∑ s ∈ Finset.range (2 ^ 64),
          (if (oneCore deg C ↑p ss sc s).1 = cellOut C i then 1 else 0) :=
        Finset.sum_congr rfl fun p _ =>
          Fin.sum_univ_eq_sum_range (fun s => if (oneCore deg C ↑p ss sc s).1 = cellOut C i then 1 else 0) _
    _ = ∑ p ∈ Finset.range (2 ^ 20), ∑ s ∈ Finset.range (2 ^ 64),
          (if (oneCore deg C p ss sc s).1 = cellOut C i then 1 else 0) :=
        Fin.sum_univ_eq_sum_range (fun p => ∑ s ∈ Finset.range (2 ^ 64),
          (if (oneCore deg C p ss sc s).1 = cellOut C i then 1 else 0)) _
    _ = ∑ p ∈ Finset.range (2 ^ 20), ∑ s ∈ Finset.range (2 ^ 64),
          (if (a ≤ p ∧ p < a + L) ∧ (p - a < hi' ∨ (p - a = hi' ∧ s < lo)) then 1 else 0) :=
        Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun s _ =>
          if_congr (out_eq_iff deg C ss sc i p s hC hi (Finset.mem_range.1 hp)) rfl rfl
    _ = ∑ p ∈ Finset.range (2 ^ 20),
          (if a ≤ p ∧ p < a + L then
            (fun r => if r < hi' then 2 ^ 64 else if r = hi' then lo else 0) (p - a) else 0) :=
        Finset.sum_congr rfl fun p _ => sum_s _ _ _ _ _ hlo64.le
    _ = ∑ r ∈ Finset.range L, (if r < hi' then 2 ^ 64 else if r = hi' then lo else 0) :=
        sum_cell a L (2 ^ 20) haL (fun r => if r < hi' then 2 ^ 64 else if r = hi' then lo else 0)
    _ = 2 ^ 64 * min hi' L + (if hi' < L then lo else 0) := sum_phi _ _ _ L
    _ = cellW w C i := by
        have hW : cellW w C i = 2 ^ 64 * hi' + lo := rfl
        rw [hW] at hfit ⊢
        have h70 : cellCount deg i * 2 ^ 70 = 2 ^ 64 * L := by rw [hL]; ring
        rw [h70] at hfit
        by_cases hlt : hi' < L
        · rw [min_eq_left hlt.le, if_pos hlt]
        · rw [if_neg hlt]
          have h1 : 2 ^ 64 * L ≤ 2 ^ 64 * hi' := Nat.mul_le_mul_left _ (Nat.le_of_not_lt hlt)
          have hlo0 : lo = 0 := by linarith
          have h2 : hi' ≤ L := Nat.le_of_mul_le_mul_left (by linarith : 2 ^ 64 * hi' ≤ 2 ^ 64 * L)
            (by norm_num)
          rw [min_eq_left h2, hlo0]

/-- The number of prefixes with output `cellOut C i` when no reserve word remains is `hi`. -/
theorem count_zero (deg : Degree) (w C i : ℕ) (hC : C < 2 ^ 64) (hi : i < 36)
    (hfit : cellW w C i ≤ cellCount deg i * 2 ^ 70) :
    (∑ p : Fin (2 ^ 20),
      if (oneCore deg C p (scaledSquareOf w) (scaleOf w) reserveSentinel).1 = cellOut C i then 1
        else 0) =
      cellW w C i / 2 ^ 64 := by
  set ss := scaledSquareOf w
  set sc := scaleOf w
  set a := 64 * starts deg i with ha
  set L := 64 * cellCount deg i with hL
  set hi' := (endpoint (distOf C i) ss sc).1 with hhi
  set lo := (endpoint (distOf C i) ss sc).2 with hlo
  have hlo64 : lo < 2 ^ 64 := endpoint_lo_lt _ _ _
  have haL : a + L ≤ 2 ^ 20 := cell_end_le deg i hi
  have hW : cellW w C i = 2 ^ 64 * hi' + lo := rfl
  have hdiv : cellW w C i / 2 ^ 64 = hi' := by
    rw [hW, Nat.add_comm, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hlo64, zero_add]
  have hhiL : hi' ≤ L := by
    have h70 : cellCount deg i * 2 ^ 70 = 2 ^ 64 * L := by rw [hL]; ring
    rw [hW, h70] at hfit
    exact Nat.le_of_mul_le_mul_left (by linarith : 2 ^ 64 * hi' ≤ 2 ^ 64 * L) (by norm_num)
  rw [hdiv]
  calc (∑ p : Fin (2 ^ 20), if (oneCore deg C ↑p ss sc reserveSentinel).1 = cellOut C i then 1 else 0)
      = ∑ p ∈ Finset.range (2 ^ 20),
          (if (oneCore deg C p ss sc reserveSentinel).1 = cellOut C i then 1 else 0) :=
        Fin.sum_univ_eq_sum_range
          (fun p => if (oneCore deg C p ss sc reserveSentinel).1 = cellOut C i then 1 else 0) _
    _ = ∑ p ∈ Finset.range (2 ^ 20),
          (if a ≤ p ∧ p < a + L then (fun r => if r < hi' then 1 else 0) (p - a) else 0) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [if_congr (out_eq_iff deg C ss sc i p reserveSentinel hC hi (Finset.mem_range.1 hp)) rfl rfl]
        have hm : ¬ reserveSentinel < lo := by unfold reserveSentinel; omega
        clear_value ss sc a L hi' lo
        clear hfit hW hdiv hhiL haL hlo64
        dsimp only
        split_ifs <;> omega
    _ = ∑ r ∈ Finset.range L, (if r < hi' then 1 else 0) :=
        sum_cell a L (2 ^ 20) haL (fun r => if r < hi' then 1 else 0)
    _ = hi' := by rw [sum_lt, min_eq_left hhiL]

/-! ### The cell masses -/

theorem K_pos_map (deg : Degree) (h : ℕ × ℕ) (k : ℕ) (hk : k ≠ 0) :
    (K deg h k).map Prod.fst = (uniformPMF (Fin (2 ^ 20) × Fin (2 ^ 64))).map
      fun ps : Fin (2 ^ 20) × Fin (2 ^ 64) =>
        (oneCore deg h.2 ps.1 (scaledSquareOf h.1) (scaleOf h.1) ps.2).1 := by
  rw [K, if_neg hk, PMF.map_comp]
  rfl

theorem K_zero_map (deg : Degree) (h : ℕ × ℕ) :
    (K deg h 0).map Prod.fst = (uniformPMF (Fin (2 ^ 20))).map
      fun x : Fin (2 ^ 20) =>
        (oneCore deg h.2 x (scaledSquareOf h.1) (scaleOf h.1) reserveSentinel).1 := by
  rw [K, if_pos rfl, PMF.map_comp]
  change PMF.map _ ((uniformPMF (Fin (2 ^ 20))).bind fun a => PMF.pure (a : ℕ)) = _
  rw [PMF.map_bind, ← PMF.bind_pure_comp]
  congr 1
  funext x
  simp [PMF.pure_map]

/-- **`k > 0`, interval `i`**: `margK deg (w, C) k (cellOut C i) = W / 2^84`. -/
theorem margK_cell_pos_idx (deg : Degree) (w C k : ℕ) (hC : C < 2 ^ 64) (hk : k ≠ 0) (i : ℕ)
    (hi : i < 36) (hfit : cellW w C i ≤ cellCount deg i * 2 ^ 70) :
    margK deg (w, C) k (cellOut C i) = (cellW w C i : ℝ) / 2 ^ 84 := by
  unfold margK
  rw [K_pos_map _ _ _ hk, dens_map_uniform]
  simp only
  rw [count_pos deg w C i hC hi hfit]
  simp only [Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- **`k = 0`, interval `i`**: `margK deg (w, C) 0 (cellOut C i) = (W / 2^64 : ℕ) / 2^20`. -/
theorem margK_cell_zero_idx (deg : Degree) (w C : ℕ) (hC : C < 2 ^ 64) (i : ℕ) (hi : i < 36)
    (hfit : cellW w C i ≤ cellCount deg i * 2 ^ 70) :
    margK deg (w, C) 0 (cellOut C i) = ((cellW w C i / 2 ^ 64 : ℕ) : ℝ) / 2 ^ 20 := by
  unfold margK
  rw [K_zero_map, dens_map_uniform]
  simp only
  rw [count_zero deg w C i hC hi hfit]
  simp only [Fintype.card_fin]
  norm_num

/-- **`k > 0`, noncentral `z`**: `margK deg (w, C) k z = W z / 2^84`. -/
theorem margK_cell_pos (deg : Degree) (w C k : ℕ) (hC : C < 2 ^ 64) (hk : k ≠ 0)
    (hfit : EndpointFits deg w C)
    (z : ℤ) (h0 : z ≠ centreOf C) (h1 : centreOf C - 18 ≤ z) (h2 : z ≤ centreOf C + 18) :
    margK deg (w, C) k z = (Wz w C z : ℝ) / 2 ^ 84 := by
  obtain ⟨hi, hz⟩ := cellIdx_spec C hC z h0 h1 h2
  conv_lhs => rw [← hz]
  exact margK_cell_pos_idx deg w C k hC hk _ hi (hfit _ hi)

/-- **`k = 0`, noncentral `z`**: `margK deg (w, C) 0 z = (W z / 2^64 : ℕ) / 2^20` (`= hi / 2^20`). -/
theorem margK_cell_zero (deg : Degree) (w C : ℕ) (hC : C < 2 ^ 64) (hfit : EndpointFits deg w C)
    (z : ℤ) (h0 : z ≠ centreOf C) (h1 : centreOf C - 18 ≤ z) (h2 : z ≤ centreOf C + 18) :
    margK deg (w, C) 0 z = ((Wz w C z / 2 ^ 64 : ℕ) : ℝ) / 2 ^ 20 := by
  obtain ⟨hi, hz⟩ := cellIdx_spec C hC z h0 h1 h2
  conv_lhs => rw [← hz]
  exact margK_cell_zero_idx deg w C hC _ hi (hfit _ hi)

/-! ### Total boundary-prefix mass (for `H`)

A boundary prefix (`row = hi`) needs the prefix to be the row `hi` of its interval: at most one prefix per
interval, at most 36 prefixes, so the total boundary-prefix mass is at most `36/2^20` (no endpoint hypothesis
needed). With `q(z) ≤ ρ g(z)` this bounds the boundary prefix part of the moment by `36·2^-20·ρ^(β-1)`
(`samplerzac.py::group_deltas`' `hit`). -/

/-- The boundary prefix event of a prefix (`row = hi`), as a named predicate. -/
def boundaryP (deg : Degree) (C ss sc p : ℕ) : Prop :=
  cellRow deg p = (endpoint (distOf C (cellIndex deg p)) ss sc).1

instance (deg : Degree) (C ss sc p : ℕ) : Decidable (boundaryP deg C ss sc p) :=
  inferInstanceAs (Decidable (_ = _))

theorem oneCore_snd_boundary (deg : Degree) (C p ss sc s : ℕ) :
    (oneCore deg C p ss sc s).2 = decide (boundaryP deg C ss sc p) := rfl

theorem boundary_prefix_card (deg : Degree) (C ss sc : ℕ) :
    ((Finset.range (2 ^ 20)).filter (fun p => boundaryP deg C ss sc p)).card ≤ 36 := by
  have h := Finset.card_le_card_of_injOn (fun p => cellIndex deg p)
    (s := (Finset.range (2 ^ 20)).filter (fun p => boundaryP deg C ss sc p))
    (t := Finset.range 36) (fun p _ => Finset.mem_range.2 (cellIndex_lt deg p)) (by
      intro p hp p' hp' he
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hp hp'
      simp only at he
      unfold boundaryP cellRow at hp hp'
      obtain ⟨-, hlo, -⟩ := cellIndex_spec deg p hp.1
      obtain ⟨-, hlo', -⟩ := cellIndex_spec deg p' hp'.1
      rw [he] at hp hlo
      generalize starts deg (cellIndex deg p') = S at hp hp' hlo hlo'
      generalize (endpoint (distOf C (cellIndex deg p')) ss sc).1 = e at hp hp'
      omega)
  simpa using h

theorem boundary_count (deg : Degree) (C ss sc : ℕ) :
    (∑ ps : Fin (2 ^ 20) × Fin (2 ^ 64), if (oneCore deg C ps.1 ss sc ps.2).2 = true then 1 else 0) ≤
      36 * 2 ^ 64 := by
  rw [Fintype.sum_prod_type]
  simp only [oneCore_snd_boundary, decide_eq_true_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum]
  have hcard : (∑ p : Fin (2 ^ 20), if boundaryP deg C ss sc p then 1 else 0) ≤ 36 := by
    rw [Fin.sum_univ_eq_sum_range (fun p => if boundaryP deg C ss sc p then 1 else 0), Finset.sum_boole]
    first
      | exact boundary_prefix_card deg C ss sc
      | exact_mod_cast boundary_prefix_card deg C ss sc
  calc _ = (∑ p : Fin (2 ^ 20), if boundaryP deg C ss sc p then 1 else 0) * 2 ^ 64 := Nat.mul_comm _ _
    _ ≤ 36 * 2 ^ 64 := Nat.mul_le_mul_right _ hcard

/-- **Total boundary-prefix mass**: `Σ_z K(h,k)(z, k-1) ≤ 36/2^20` for `k > 0`. -/
theorem boundary_mass (deg : Degree) (w C k : ℕ) (hk : k ≠ 0) :
    ∑' z, dens (K deg (w, C) k) (z, k - 1) ≤ 36 / 2 ^ 20 := by
  have hsnd : ∀ b, ∑' z, K deg (w, C) k (z, b) = ((K deg (w, C) k).map Prod.snd) b := by
    intro b
    rw [PMF.map_apply, ENNReal.tsum_prod']
    refine tsum_congr fun z => ?_
    rw [tsum_eq_single b]
    · simp
    · intro b' hb'
      simp [Ne.symm hb']
  have hreal : ∑' z, dens (K deg (w, C) k) (z, k - 1) =
      dens ((K deg (w, C) k).map Prod.snd) (k - 1) := by
    unfold dens
    rw [← hsnd, ENNReal.tsum_toReal_eq (fun z => PMF.apply_ne_top _ _)]
  rw [hreal]
  have hmap : (K deg (w, C) k).map Prod.snd = (uniformPMF (Fin (2 ^ 20) × Fin (2 ^ 64))).map
      (fun ps : Fin (2 ^ 20) × Fin (2 ^ 64) =>
        if (oneCore deg C ps.1 (scaledSquareOf w) (scaleOf w) ps.2).2 then k - 1 else k) := by
    rw [K, if_neg hk, PMF.map_comp]
    rfl
  rw [hmap, dens_map_uniform]
  have hc : (∑ ps : Fin (2 ^ 20) × Fin (2 ^ 64),
      if (if (oneCore deg C ps.1 (scaledSquareOf w) (scaleOf w) ps.2).2 then k - 1 else k) = k - 1
        then 1 else 0) =
      ∑ ps : Fin (2 ^ 20) × Fin (2 ^ 64),
        if (oneCore deg C ps.1 (scaledSquareOf w) (scaleOf w) ps.2).2 = true then 1 else 0 :=
    Finset.sum_congr rfl fun ps _ => by
      cases (oneCore deg C ps.1 (scaledSquareOf w) (scaleOf w) ps.2).2 <;> simp <;> omega
  rw [hc]
  have h' : ((∑ ps : Fin (2 ^ 20) × Fin (2 ^ 64),
      if (oneCore deg C ps.1 (scaledSquareOf w) (scaleOf w) ps.2).2 = true then 1 else 0 : ℕ) : ℝ) ≤
      36 * 2 ^ 64 := by exact_mod_cast boundary_count deg C (scaledSquareOf w) (scaleOf w)
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc _ ≤ (36 * 2 ^ 64 : ℝ) / ((2 ^ 20 * 2 ^ 64 : ℕ) : ℝ) := by gcongr
    _ = 36 / 2 ^ 20 := by norm_num

end FalconQ64.Math.DirectCellMass
