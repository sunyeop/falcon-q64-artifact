/-
Deterministic execution of checked calls with explicit, finite attempt
tapes. Unused tapes have no restrictions. A stop ends the adaptive
interaction without inspecting the next input.
-/
import FalconQ64.Math.CheckedCalls
import FalconQ64.Math.FullQueryExecution

set_option autoImplicit false

namespace FalconQ64.Math.CheckedCalls

open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Math.FullQueryProcess (Stop Observe Update lastCounter executeQueries result)
open FalconQ64.Math.FullRetry (executeWithExit increment)

variable {σ α : Type}

/-- Report the public pair in the same order as the signing experiment. -/
def report (x : FullRetry.Reply × σ) : Reply := (result x.1.2, x.1.1)

/-- Prove the result for all private buffers at once. Every reached
candidate must give the right observation in every permitted input state.
The next private state may be any function of the current state and tape. -/
theorem exit_of_path (observe : ℕ → σ → α → CandidateOutcome)
    (next : ℕ → σ → α → σ) (o : CandidateOutcome) (i j m : ℕ) (s : σ) (zs : List α)
    (hm : m ≤ j) (hs : m < j → o ≠ .retry)
    (ht : ∀ k ≤ m, ∃ z, zs[k]? = some z ∧
      ∀ b, observe (i+k) b z = if k < m then .retry else o) :
    (executeWithExit observe next i j s zs).1 =
      (m, if m < j then o else .arithmeticFailure) := by
  induction m generalizing i j s zs with
  | zero =>
    obtain ⟨z, hz, hall⟩ := ht 0 le_rfl
    cases zs with
    | nil => simp at hz
    | cons y ys =>
      have hy : y = z := Option.some.inj hz
      subst y
      cases j with
      | zero => rfl
      | succ j =>
        have he : observe i s z = o := by simpa using hall s
        simp [executeWithExit, he, hs (Nat.zero_lt_succ j)]
  | succ m ih =>
    obtain ⟨z, hz, hall⟩ := ht 0 (Nat.zero_le _)
    cases zs with
    | nil => simp at hz
    | cons y ys =>
      have hy : y = z := Option.some.inj hz
      subst y
      cases j with
      | zero => omega
      | succ j =>
        have he : observe i s z = .retry := by simpa using hall s
        have htail := ih (i + 1) j (next i s z) ys (by omega) (fun lt => hs (by omega))
          (fun k hk => by
            obtain ⟨u, hu, hb⟩ := ht (k + 1) (by omega)
            refine ⟨u, hu, fun b => ?_⟩
            rw [show i + 1 + k = i + (k + 1) by omega, hb]
            simp only [Nat.succ_lt_succ_iff])
        simp only [executeWithExit, he, ↓reduceIte, htail, increment, Nat.succ_lt_succ_iff]

/-- At the u64 cap the last attempt is executed but the return value
is failure even on a successful last candidate. -/
theorem report_of_path (observe : ℕ → σ → α → CandidateOutcome)
    (next : ℕ → σ → α → σ) (o : CandidateOutcome) (m : ℕ) (s : σ) (zs : List α)
    (hm : m + 1 ≤ 2 ^ 64) (hs : m + 1 < 2 ^ 64 → o ≠ .retry)
    (ht : ∀ k ≤ m, ∃ z, zs[k]? = some z ∧
      ∀ b, observe k b z = if k < m then .retry else o) :
    report (executeWithExit observe next 0 lastCounter s zs) = (returned m o, m) := by
  have hj : m ≤ lastCounter := by unfold lastCounter; omega
  have he : m < lastCounter ↔ m + 1 < 2 ^ 64 := by unfold lastCounter; omega
  have hx := exit_of_path observe next o 0 lastCounter m s zs hj
    (fun h => hs (he.mp h)) (by simpa only [Nat.zero_add] using ht)
  unfold report returned
  simp only [hx, he]
  split <;> cases o <;> rfl

/-- Adaptive composition of a deterministic public call. A completed
failure appears as a pair (none, r) within the list. The outer none
denotes an incomplete evaluation. -/
def publicCalls (call : List Reply → Option Reply) (stop : Stop) :
    ℕ → List Reply → Option (List Reply)
  | 0, obs => some obs
  | q + 1, obs =>
    if stop obs then some obs else
      (call obs).bind fun p => publicCalls call stop q (obs ++ [p])

/-- The path conditions are imposed only on the rows that the adaptive
interaction reaches. They are stated using mathematical responses. -/
def GoodRows (valid : List Reply → List α → Prop) (expected : List Reply → Reply) (stop : Stop) :
    List Reply → List (List α) → Prop
  | _, [] => True
  | obs, zs :: tail =>
    stop obs = false → valid obs zs ∧
      GoodRows valid expected stop (obs ++ [expected obs]) tail

/-- Per-call agreement implies agreement of the stopped adaptive
interaction, with the private state propagated exactly as in executeQueries. -/
theorem executeQueries_of_good (observe : Observe σ α) (next : Update σ α)
    (call : List Reply → Option Reply) (expected : List Reply → Reply)
    (valid : List Reply → List α → Prop) (stop : Stop)
    (h : ∀ obs zs, valid obs zs → call obs = some (expected obs) ∧
      ∀ s, report (executeWithExit (observe obs) (next obs) 0 lastCounter s zs) = expected obs)
    (obs : List Reply) (s : σ) (rows : List (List α))
    (hg : GoodRows valid expected stop obs rows) :
    publicCalls call stop rows.length obs = some (executeQueries observe next stop obs s rows) := by
  induction rows generalizing obs s with
  | nil => rfl
  | cons zs tail ih =>
    cases he : stop obs with
    | true => simp [publicCalls, executeQueries, he]
    | false =>
      obtain ⟨hv, hrest⟩ := hg he
      obtain ⟨hc, hs⟩ := h obs zs hv
      let x := executeWithExit (observe obs) (next obs) 0 lastCounter s zs
      have ha : (result x.1.2, x.1.1) = expected obs := hs s
      simp only [List.length_cons, publicCalls, executeQueries, he, Bool.false_eq_true, ↓reduceIte,
        hc, Option.bind_some]
      change publicCalls call stop tail.length (obs ++ [expected obs]) =
        some (executeQueries observe next stop (obs ++ [(result x.1.2, x.1.1)]) x.2 tail)
      rw [ha]
      exact ih _ _ hrest

end FalconQ64.Math.CheckedCalls
