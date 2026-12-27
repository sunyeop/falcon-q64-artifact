/-
Shared partition of the 14-bit cells. Its integer layout certificate
is independent of the real-valued capacity bound in Cert.DirectDecoder.
-/
import FalconQ64.Spec.DirectGroup

set_option autoImplicit false

namespace FalconQ64.Cert.DirectDecoder

open FalconQ64.Spec FalconQ64.Spec.DirectGroup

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

theorem starts_small (deg : Degree) (i : ℕ) (hi : i ≤ 22) : starts deg i = i := by
  have h := tables_ok deg
  simp only [tablesCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.2 i (by omega)

/-- The index after scanning the first n non-unit thresholds. -/
private def scan (deg : Degree) (c n : ℕ) : ℕ :=
  min c 22 + ((List.range n).filter fun i => starts deg (23 + i) ≤ c).length

private theorem scan_succ (deg : Degree) (c n : ℕ) :
    scan deg c (n + 1) =
      if starts deg (23 + n) ≤ c then scan deg c n + 1 else scan deg c n := by
  by_cases h : starts deg (23 + n) ≤ c <;> simp [scan, List.range_succ, h, Nat.add_assoc]

/-- The current interval contains c unless the scan has reached the last
threshold it has seen. This avoids enumerating all 16384 input cells. -/
private theorem scan_spec (deg : Degree) (c n : ℕ) (hn : n ≤ 13) :
    scan deg c n ≤ 22 + n ∧ starts deg (scan deg c n) ≤ c ∧
      (scan deg c n < 22 + n → c < starts deg (scan deg c n + 1)) := by
  induction n with
  | zero =>
    have h : scan deg c 0 = min c 22 := by simp [scan]
    rw [h, starts_small _ _ (by omega)]
    refine ⟨by omega, by omega, ?_⟩
    intro hi
    rw [starts_small _ _ (by omega)]
    omega
  | succ n ih =>
    obtain ⟨hib, hlo, hnext⟩ := ih (by omega)
    rw [scan_succ]
    split
    · rename_i h
      have he : scan deg c n = 22 + n := by
        by_contra hne
        have hm := starts_mono deg
          (show scan deg c n + 1 ≤ 23 + n by omega) (by omega)
        exact (hnext (by omega)).not_ge (hm.trans h)
      rw [show scan deg c n + 1 = 23 + n by omega]
      exact ⟨by omega, h, by omega⟩
    · rename_i h
      refine ⟨by omega, hlo, fun _ => ?_⟩
      rcases lt_or_eq_of_le hib with hlt | he
      · exact hnext hlt
      · rw [show scan deg c n + 1 = 23 + n by omega]
        exact Nat.lt_of_not_ge h

theorem cellIdx_spec (deg : Degree) (c : ℕ) (hc : c < 16384) :
    cellIdx deg c < 36 ∧ starts deg (cellIdx deg c) ≤ c ∧ c < starts deg (cellIdx deg c + 1) := by
  obtain ⟨hi, hlo, hnext⟩ := scan_spec deg c 13 le_rfl
  change scan deg c 13 < 36 ∧ starts deg (scan deg c 13) ≤ c ∧ c < starts deg (scan deg c 13 + 1)
  refine ⟨by omega, hlo, ?_⟩
  rcases lt_or_eq_of_le hi with h | h
  · exact hnext h
  · rw [show scan deg c 13 + 1 = 36 by omega, starts_last]
    exact hc

theorem cells_ok (deg : Degree) : (List.range 16384).all (cellCheck deg) = true := by
  refine List.all_eq_true.2 fun c hc => ?_
  obtain ⟨hi, hlo, hhi⟩ := cellIdx_spec deg c (List.mem_range.1 hc)
  simp only [cellCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hi, hlo⟩, hhi⟩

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

end FalconQ64.Cert.DirectDecoder
