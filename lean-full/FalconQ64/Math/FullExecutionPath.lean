/-
Recover the individual attempts reached on one deterministic signing
call.  At the last counter the tape still has to satisfy the step
predicate, but its candidate cannot be released.
-/
import FalconQ64.Math.FullExecutionSafety

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Math.FullRetry (executeWithExit increment)

variable {σ α : Type}

private theorem callSafe_path_aux (observe : Observe σ α) (next : Update σ α)
    (safe : SafeStep σ α) (obs : List Reply) (r j : ℕ) (s : σ) (row : List α)
    (hlen : row.length = j + 1) (hsafe : callSafe observe next safe obs r s row) :
    let x := executeWithExit (observe obs) (next obs) r j s row
    ∃ (m : ℕ) (o : CandidateOutcome), m ≤ j ∧ (m < j → o ≠ .retry) ∧
      x.1.1 = m ∧ result x.1.2 = (if m < j then result o else none) ∧
      ∀ i ≤ m, ∃ z t, row[i]? = some z ∧ safe obs (r + i) t z ∧
        observe obs (r + i) t z = (if i < m then .retry else o) := by
  induction j generalizing r s row with
  | zero =>
    cases row with
    | nil => simp at hlen
    | cons z zs =>
      rw [callSafe] at hsafe
      refine ⟨0, observe obs r s z, le_rfl, by simp, rfl, rfl, ?_⟩
      intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact ⟨z, s, rfl, hsafe.1, rfl⟩
  | succ j ih =>
    cases row with
    | nil => simp at hlen
    | cons z zs =>
      rw [callSafe] at hsafe
      dsimp only
      rw [executeWithExit]
      by_cases h : observe obs r s z = .retry
      · rw [ite_eq_left h]
        have hl : zs.length = j + 1 := Nat.succ.inj hlen
        obtain ⟨m, o, hm, hn, hc, hr, hp⟩ :=
          ih (r + 1) (next obs r s z) zs hl (hsafe.2 h)
        refine ⟨m + 1, o, Nat.succ_le_succ hm, fun lt => hn (Nat.lt_of_succ_lt_succ lt),
          congrArg Nat.succ hc, ?_, ?_⟩
        · simpa only [increment, Nat.succ_lt_succ_iff] using hr
        intro i hi
        cases i with
        | zero => exact ⟨z, s, rfl, hsafe.1, by simpa using h⟩
        | succ i =>
          obtain ⟨w, t, hw, ht, he⟩ := hp i (Nat.le_of_succ_le_succ hi)
          simp only [show r + (i + 1) = r + 1 + i by omega, Nat.succ_lt_succ_iff,
            List.getElem?_cons_succ]
          exact ⟨w, t, hw, ht, he⟩
      · rw [ite_eq_right h]
        refine ⟨0, observe obs r s z, Nat.zero_le _, fun _ => h, rfl,
          by simp only [Nat.zero_lt_succ, ↓reduceIte], ?_⟩
        intro i hi
        obtain rfl := Nat.eq_zero_of_le_zero hi
        exact ⟨z, s, rfl, hsafe.1, rfl⟩

/-- The returned count is the last reached index. All earlier attempts
request a retry. At the final counter even a successful candidate is
reported as failure. Every reached tape, including this last one, is safe
at the corresponding attempt index and some private state. -/
theorem callSafe_path (observe : Observe σ α) (next : Update σ α)
    (safe : SafeStep σ α) (obs : List Reply) (s : σ) (row : List α)
    (hlen : row.length = lastCounter + 1) (hsafe : callSafe observe next safe obs 0 s row) :
    let x := executeWithExit (observe obs) (next obs) 0 lastCounter s row
    ∃ (m : ℕ) (o : CandidateOutcome), m ≤ lastCounter ∧ (m < lastCounter → o ≠ .retry) ∧
      x.1.1 = m ∧ result x.1.2 = (if m < lastCounter then result o else none) ∧
      ∀ i ≤ m, ∃ z t, row[i]? = some z ∧ safe obs i t z ∧
        observe obs i t z = (if i < m then .retry else o) := by
  simpa only [Nat.zero_add] using
    callSafe_path_aux observe next safe obs 0 lastCounter s row hlen hsafe

/-- Row lengths are fixed by the tape law, including for unused calls. -/
theorem queryTapes_rows (tape : PMF α) (q : ℕ) (rows : List (List α))
    (hr : rows ∈ (queryTapes tape q).support) :
    ∀ row ∈ rows, row.length = lastCounter + 1 := by
  unfold queryTapes at hr
  intro row hrow
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
  exact seqDist_length _ _ _ _ (seqDist_supported _ _ _ _ hr i hi)

end FalconQ64.Math.FullQueryProcess
