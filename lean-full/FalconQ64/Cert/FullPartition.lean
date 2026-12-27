/-
Section 3.2 and Appendix C.1. Generate the partition from the Gaussian
envelope, then compare it with the stored table. The integer witnesses
are checked on both sides of every ceiling. The analytic statements do
not assume anything about the size or choice of the stored intervals.
-/
import FalconQ64.Cert.DirectPeak

set_option autoImplicit false

namespace FalconQ64.Cert.FullPartition

open FalconQ64.Spec FalconQ64.Spec.DirectGroup
open FalconQ64.Cert.DirectDecoder
open FalconQ64.Cert.Online (Box boxScale)
open Finset

noncomputable section

/-- Minimum distance of the candidate of interval j from the center. -/
def distance (j : ℕ) : ℝ := 18 - (j : ℝ) / 2

/-- The admissible reciprocal deviation closest to 1 / d_j. -/
def peak (deg : Degree) (j : ℕ) : ℝ :=
  min (max (1 / distance j) ((isigmaBounds deg).1 / (2 : ℝ) ^ 64))
    ((isigmaBounds deg).2 / (2 : ℝ) ^ 64)

/-- The argument of the ceiling, measured in units of the 14-bit table. -/
def envelope (deg : Degree) (j : ℕ) : ℝ :=
  2 ^ 14 * cellMass (peak deg j) (distance j)

theorem envelope_eq (deg : Degree) (j : ℕ) :
    envelope deg j =
      2 ^ 14 * (1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100)) *
        (peak deg j / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(peak deg j ^ 2 * distance j ^ 2) / 2) := by
  unfold envelope cellMass
  rw [mul_pow]
  ring

def basic (deg : Degree) (j : ℕ) : ℕ := ⌈envelope deg j⌉₊
def total (deg : Degree) : ℕ := ∑ j ∈ range 36, basic deg j
def spare (deg : Degree) : ℕ := 2 ^ 14 - total deg

/-- Only the last interval receives unused units. -/
def allocated (deg : Degree) (j : ℕ) : ℕ :=
  basic deg j + if j = 35 then spare deg else 0

/-- Start point in table units, with j = 36 denoting the right endpoint. -/
def start (deg : Degree) (j : ℕ) : ℕ := ∑ i ∈ range j, allocated deg i

theorem distance_eq (j : ℕ) (hj : j < 36) :
    distance j = (distQ j : ℝ) / 4 := by
  have h : distQ j + 2 * j = 72 := by unfold distQ; split <;> omega
  have hr : (distQ j : ℝ) + 2 * j = 72 := by exact_mod_cast h
  unfold distance
  linarith only [hr]

/-- The same three peak cases as the capacity check. The dyadic upper
bound on epsilon is used only inside the certificate. -/
def peakBox (deg : Degree) (j : ℕ) : Box :=
  let D := distQ j
  let lo := (isigmaBounds deg).1
  let hi := (isigmaBounds deg).2
  if 4 * 2 ^ 64 ≤ lo * D then massBox lo (2 ^ 64) D
  else if hi * D ≤ 4 * 2 ^ 64 then massBox hi (2 ^ 64) D
  else midBox D

private def density (v d : ℝ) : ℝ :=
  v / Real.sqrt (2 * Real.pi) * Real.exp (-((v * d) ^ 2) / 2)

private theorem peakBox_val (deg : Degree) (j : ℕ) (hj : j < 36) :
    (peakBox deg j).val = density (peak deg j) (distance j) *
      (1 + (epsNum : ℝ) / 2 ^ 100) := by
  unfold peakBox peak density
  rw [distance_eq j hj]
  dsimp only
  set D := distQ j
  set lo := (isigmaBounds deg).1
  set hi := (isigmaBounds deg).2
  have hd : 0 < D := distQ_pos _ hj
  have hd' : (0 : ℝ) < D / 4 := by positivity
  have hlo : lo ≤ hi := by unfold lo hi; cases deg <;> decide
  have hlu : (lo : ℝ) / 2 ^ 64 ≤ hi / 2 ^ 64 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by positivity)
  by_cases ha : 4 * 2 ^ 64 ≤ lo * D
  · have h : (1 : ℝ) / (D / 4) ≤ lo / 2 ^ 64 := by
      have h' : (4 : ℝ) * 2 ^ 64 ≤ lo * (D : ℝ) := by exact_mod_cast ha
      rw [div_le_div_iff₀ hd' (by positivity)]
      linarith only [h']
    rw [ite_eq_left ha, max_eq_right h, min_eq_left hlu, massBox_val _ _ _ (by positivity)]
    push_cast
    ring_nf
  rw [ite_eq_right ha]
  by_cases hb : hi * D ≤ 4 * 2 ^ 64
  · have h : (hi : ℝ) / 2 ^ 64 ≤ 1 / (D / 4) := by
      have h' : (hi : ℝ) * D ≤ 4 * 2 ^ 64 := by exact_mod_cast hb
      rw [div_le_div_iff₀ (by positivity) hd']
      linarith only [h']
    rw [ite_eq_left hb, max_eq_left (hlu.trans h), min_eq_right h,
      massBox_val _ _ _ (by positivity)]
    push_cast
    ring_nf
  have hm : (lo : ℝ) / 2 ^ 64 ≤ 1 / (D / 4) := by
    have h' : (lo : ℝ) * D < 4 * 2 ^ 64 := by exact_mod_cast lt_of_not_ge ha
    rw [div_le_div_iff₀ (by positivity) hd']
    linarith only [h']
  have hn : (1 : ℝ) / (D / 4) ≤ hi / 2 ^ 64 := by
    have h' : (4 : ℝ) * 2 ^ 64 < hi * (D : ℝ) := by exact_mod_cast lt_of_not_ge hb
    rw [div_le_div_iff₀ hd' (by positivity)]
    linarith only [h']
  rw [ite_eq_right hb, max_eq_left hm, min_eq_left hn, midBox_val,
    div_mul_cancel₀ _ hd'.ne', one_pow]
  ring

/-- The upper estimate uses epsilon rounded up. For the lower estimate
the density alone already clears the preceding integer. -/
def bracket (B : Box) (n : ℕ) : Bool :=
  boxBelow B n &&
    decide ((n - 1) * boxScale * (2 ^ 100 + epsNum) < B.low * 16384 * 2 ^ 100)

/-- Proposed basic lengths before the last interval is enlarged. -/
def lengths (deg : Degree) : List ℕ :=
  List.replicate 22 1 ++ match deg with
  | .n512 => [2, 4, 11, 27, 63, 137, 274, 505, 859, 1346, 1944, 2643, 3766, 4739]
  | .n1024 => [2, 5, 13, 31, 71, 150, 293, 529, 885, 1368, 1953, 2643, 3743, 4675]

def proposed (deg : Degree) (j : ℕ) : ℕ := (lengths deg).getD j 0

theorem checks (deg : Degree) :
    (List.range 36).all (fun j => bracket (peakBox deg j) (proposed deg j)) = true := by
  cases deg <;> decide +kernel

private theorem check (deg : Degree) (j : ℕ) (hj : j < 36) :
    bracket (peakBox deg j) (proposed deg j) = true :=
  List.all_eq_true.mp (checks deg) j (List.mem_range.mpr hj)

/-- A lower comparison after cancelling the dyadic inflation of the
box. No precision estimate on the lower side of epsilon is required. -/
private theorem bracket_lower (B : Box) (n : ℕ) (h : bracket B n = true) :
    ((n - 1 : ℕ) : ℝ) / 16384 * (1 + (epsNum : ℝ) / 2 ^ 100) < B.val := by
  simp only [bracket, boxBelow, Bool.and_eq_true, decide_eq_true_eq] at h
  have hS := Budget.BoxX.boxScale_posR
  have hn : ((n - 1 : ℕ) : ℝ) * boxScale * (2 ^ 100 + (epsNum : ℝ)) <
      (B.low : ℝ) * 16384 * 2 ^ 100 := by exact_mod_cast h.2
  refine lt_of_lt_of_le ?_ (B.encloses h.1.1).1
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) hS]
  linarith only [hn]

/-- Strict comparisons with the two integers surrounding each ceiling,
including the last interval before any spare units are assigned. -/
theorem bracket_envelope (deg : Degree) (j : ℕ) (hj : j < 36) :
    ((proposed deg j - 1 : ℕ) : ℝ) < envelope deg j ∧
      envelope deg j < (proposed deg j : ℝ) := by
  have ht := check deg j hj
  have hl := bracket_lower _ _ ht
  simp only [bracket, Bool.and_eq_true] at ht
  have hu := boxBelow_sound _ _ ht.1
  rw [peakBox_val _ _ hj] at hl hu
  have hp : (0 : ℝ) < 1 + (epsNum : ℝ) / 2 ^ 100 := by positivity
  have hd := lt_of_mul_lt_mul_right hl hp.le
  have hd0 : 0 ≤ density (peak deg j) (distance j) := le_trans (by positivity) hd.le
  have eh : (0 : ℝ) ≤ (2 : ℝ) ^ (-(4801 : ℝ) / 100) := by positivity
  have hlo := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100)
    from le_add_of_nonneg_right eh) hd0
  have hhi := mul_le_mul_of_nonneg_left (add_le_add_right eps_le 1) hd0
  change _ < 2 ^ 14 * (density (peak deg j) (distance j) *
    (1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100))) ∧
    2 ^ 14 * (density (peak deg j) (distance j) *
    (1 + (2 : ℝ) ^ (-(4801 : ℝ) / 100))) < _
  constructor <;> linarith only [hd, hlo, hhi, hu]

theorem basic_eq (deg : Degree) (j : ℕ) (hj : j < 36) :
    basic deg j = proposed deg j := by
  have hb := bracket_envelope deg j hj
  have hp : proposed deg j ≠ 0 := by
    have h := hb.1.trans hb.2
    intro hz
    rw [hz] at h
    norm_num at h
  exact (Nat.ceil_eq_iff hp).mpr ⟨hb.1, hb.2.le⟩

/-- The 36 lengths are recomputed from the ceiling expression. -/
theorem basic_lengths (deg : Degree) :
    (List.range 36).map (basic deg) = lengths deg := by
  calc
    _ = (List.range 36).map (proposed deg) :=
      List.map_congr_left fun j hj => basic_eq _ _ (List.mem_range.mp hj)
    _ = _ := by cases deg <;> decide +kernel

theorem total_eq (deg : Degree) :
    total deg = match deg with | .n512 => 16342 | .n1024 => 16383 := by
  have h : total deg = ∑ j ∈ range 36, proposed deg j :=
    sum_congr rfl fun j hj => basic_eq _ _ (mem_range.mp hj)
  rw [h]
  cases deg <;> decide +kernel

theorem spare_eq (deg : Degree) :
    spare deg = match deg with | .n512 => 42 | .n1024 => 1 := by
  rw [spare, total_eq]
  cases deg <;> rfl

/-- The stored widths follow from the ceiling, enlarged at j = 35. -/
theorem cellCount_eq (deg : Degree) (j : ℕ) (hj : j < 36) :
    cellCount deg j = allocated deg j := by
  have h : (List.range 36).all (fun i => decide (cellCount deg i = proposed deg i +
      if i = 35 then (match deg with | .n512 => 42 | .n1024 => 1) else 0)) = true := by
    cases deg <;> decide +kernel
  rw [allocated, basic_eq deg j hj, spare_eq]
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

/-- Cumulative starts agree through the right endpoint at 2^14. -/
theorem starts_eq (deg : Degree) (j : ℕ) (hj : j ≤ 36) :
    starts deg j = start deg j := by
  unfold start
  induction j with
  | zero => simp [starts_small deg 0 (by decide)]
  | succ j ih =>
    rw [sum_range_succ, ← ih (by omega), ← cellCount_eq deg j hj, cellCount,
      Nat.add_sub_of_le (starts_lt_succ _ _ hj).le]

/-- The extra units do not move any of the 36 left endpoints. -/
theorem cumulative (deg : Degree) (j : ℕ) (hj : j < 36) :
    starts deg j = ∑ i ∈ range j, basic deg i := by
  rw [starts_eq deg j hj.le, start]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [allocated, ite_eq_right (by omega : i ≠ 35), Nat.add_zero]

theorem allocated_total (deg : Degree) :
    ∑ j ∈ range 36, allocated deg j = 2 ^ 14 := by
  change start deg 36 = _
  rw [← starts_eq deg 36 le_rfl, starts_last]
  rfl

/-- The table length before and after the spare units are assigned. -/
theorem last_lengths :
    basic .n512 35 = 4739 ∧ cellCount .n512 35 = 4781 ∧
    basic .n1024 35 = 4675 ∧ cellCount .n1024 35 = 4676 := by
  rw [cellCount_eq _ _ (by decide), cellCount_eq _ _ (by decide), allocated, allocated,
    spare_eq, spare_eq, basic_eq _ _ (by decide), basic_eq _ _ (by decide)]
  decide +kernel

/-- The strict ceiling inequalities use the analytic value itself. -/
theorem ceiling_strict (deg : Degree) (j : ℕ) (hj : j < 36) :
    (basic deg j : ℝ) - 1 < envelope deg j ∧ envelope deg j < (basic deg j : ℝ) := by
  rw [basic_eq deg j hj]
  obtain ⟨hl,hu⟩ := bracket_envelope deg j hj
  have hp : 1 ≤ proposed deg j := by
    have h₀ : (0 : ℝ) < proposed deg j := lt_of_le_of_lt (by positivity) (hl.trans hu)
    exact_mod_cast h₀
  rw [Nat.cast_sub hp, Nat.cast_one] at hl
  exact ⟨hl,hu⟩

/-- The array of all left endpoints is generated before the spare units
are added. The last interval only moves the right endpoint. -/
theorem starts_list (deg : Degree) :
    startsList deg = (List.range 36).map (fun j => ∑ i ∈ range j, basic deg i) := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range]
    cases deg <;> rfl
  · intro i hi hi'
    have h : i < 36 := by simpa using hi'
    rw [List.getElem_map, List.getElem_range]
    rw [← cumulative deg i h, starts, List.getD_eq_getElem _ _ hi]

/-- The assertions of check_partition, including the assignment of the
unallocated units and the capacity of the final grid. -/
theorem check_partition (deg : Degree) :
    (∀ j < 36, (basic deg j : ℝ) - 1 < envelope deg j ∧ envelope deg j < (basic deg j : ℝ)) ∧
    (List.range 36).map (basic deg) = lengths deg ∧
    (total deg, spare deg) = (match deg with | .n512 => (16342, 42) | .n1024 => (16383, 1)) ∧
    total deg ≤ 2 ^ 14 ∧
    startsList deg = (List.range 36).map (fun j => ∑ i ∈ range j, basic deg i) ∧
    (∀ j < 36, cellCount deg j = basic deg j + if j = 35 then spare deg else 0) ∧
    (∑ j ∈ range 36, allocated deg j) = 2 ^ 14 := by
  refine ⟨ceiling_strict deg, basic_lengths deg, ?_, ?_, starts_list deg, cellCount_eq deg,
    allocated_total deg⟩
  · rw [total_eq, spare_eq]
    cases deg <;> rfl
  · rw [total_eq]
    cases deg <;> decide

/-- The existing capacity test now follows from the comparison for
the unpadded units together with the proved assignment rule. -/
theorem capacity_check (deg : Degree) (j : ℕ) (hj : j < 36) : capCheck deg j = true := by
  have hc := check deg j hj
  simp only [bracket, boxBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hu : proposed deg j ≤ cellCount deg j := by
    rw [cellCount_eq _ _ hj, allocated, basic_eq _ _ hj]
    exact Nat.le_add_right _ _
  have hb : boxBelow (peakBox deg j) (cellCount deg j) = true := by
    simp only [boxBelow, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc.1.1, hc.1.2.trans_le (Nat.mul_le_mul_right _ hu)⟩
  unfold capCheck
  unfold peakBox at hb
  dsimp only at hb ⊢
  split_ifs at hb ⊢ <;> first | exact hb | simp only [distQ_pos _ hj, decide_true, hb, Bool.and_self]

/-- A table unit spans 4 prefixes in independent80 and 64 in shared.
The index is the last start point not exceeding the input, and the
prefix offset stays inside the allocated interval. -/
theorem prefix_index (deg : Degree) (p span : ℕ) (hs : 0 < span)
    (hp : p / span < 16384) :
    let j := cellIdx deg (p / span)
    IsGreatest {i : ℕ | i < 36 ∧ span * start deg i ≤ p} j ∧
      p - span * start deg j < span * allocated deg j := by
  let j := cellIdx deg (p / span)
  obtain ⟨hj,hl,hu⟩ := cellIdx_spec deg (p / span) hp
  have lower : span * start deg j ≤ p := by
    rw [← starts_eq deg j hj.le, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hs).mp hl
  have upper : p < span * start deg j + span * allocated deg j := by
    have h := (Nat.div_lt_iff_lt_mul hs).mp hu
    rw [Nat.mul_comm (starts _ _) _, starts_eq deg (j+1) hj,
      start, sum_range_succ, Nat.mul_add] at h
    exact h
  refine ⟨⟨⟨hj, lower⟩, ?_⟩, by dsimp only [j] at *; omega⟩
  intro i hi
  by_contra! hgt
  have hmono := starts_mono deg (show j + 1 ≤ i from hgt) hi.1.le
  have hb : starts deg i ≤ p / span := by
    rw [starts_eq deg i hi.1.le, Nat.le_div_iff_mul_le hs, Nat.mul_comm]
    exact hi.2
  exact hu.not_ge (hmono.trans hb)

end
end FalconQ64.Cert.FullPartition
