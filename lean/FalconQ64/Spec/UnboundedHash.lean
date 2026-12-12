import FalconQ64.Spec.SignLoop

namespace FalconQ64.Spec.SignLoop

/-- Reading more words cannot change the first `n` accepted coefficients. -/
theorem hashToPoint_some_mono {n k l : ℕ} {f : ℕ → ℕ} {c : List ℕ}
    (h : hashToPoint n k f = some c) (hkl : k ≤ l) : hashToPoint n l f = some c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  obtain ⟨e, he⟩ := hashCoeffs_mono f k d
  unfold hashToPoint at h ⊢
  simp only at h ⊢
  split_ifs at h with hn
  rw [he, ite_eq_left (by simp only [List.length_append]; omega), List.take_append_of_le_length hn]
  exact h

/-- There is a finite prefix on which this call returns. The witness may depend on the stream. -/
def HashTerminates (n : ℕ) (f : ℕ → ℕ) : Prop := ∃ k c, hashToPoint n k f = some c

/-- The target of unbounded reading; `none` denotes divergence, not a retry. -/
noncomputable def hashToPointUnbounded (n : ℕ) (f : ℕ → ℕ) : Option (List ℕ) := by
  classical
  exact if h : HashTerminates n f then hashToPoint n h.choose f else none

theorem hashToPointUnbounded_eq_of_some {n k : ℕ} {f : ℕ → ℕ} {c : List ℕ}
    (h : hashToPoint n k f = some c) : hashToPointUnbounded n f = some c := by
  classical
  have ht : HashTerminates n f := ⟨k, c, h⟩
  rw [hashToPointUnbounded, dite_eq_left ht]
  obtain ⟨c', hc'⟩ := ht.choose_spec
  have a := hashToPoint_some_mono hc' (Nat.le_max_left ht.choose k)
  have b := hashToPoint_some_mono h (Nat.le_max_right ht.choose k)
  exact hc'.trans (a.symm.trans b)

theorem hashToPointUnbounded_some_iff {n : ℕ} {f : ℕ → ℕ} {c : List ℕ} :
    hashToPointUnbounded n f = some c ↔ ∃ k, hashToPoint n k f = some c := by
  classical
  constructor
  · intro h
    unfold hashToPointUnbounded at h
    split at h
    · exact ⟨_, h⟩
    · contradiction
  · rintro ⟨_, h⟩
    exact hashToPointUnbounded_eq_of_some h

end FalconQ64.Spec.SignLoop
