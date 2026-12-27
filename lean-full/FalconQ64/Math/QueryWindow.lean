/-
The common deterministic stopping rule for the signing-query comparisons.
A retry consumes one attempt and does not complete a call. A failure
completes a call and discloses its retry count just like a signature.
-/
import FalconQ64.Math.QueryReplies

set_option autoImplicit false

namespace FalconQ64.Math.SigningQueries

open FalconQ64.Spec.Output (CandidateOutcome)

/-- Maximum number of signing queries, including calls that return failure. -/
def queryLimit : ℕ := 2^64

/-- Take the prefix through q completed calls, or the entire list if fewer calls finish. -/
def throughCalls : ℕ → List CandidateOutcome → List CandidateOutcome
  | 0, _ => []
  | _+1, [] => []
  | q+1, o :: xs => o :: throughCalls (if o = .retry then q+1 else q) xs

theorem throughCalls_append (q : ℕ) (xs ys : List CandidateOutcome)
    (h : q + xs.count .retry ≤ xs.length) :
    throughCalls q (xs ++ ys) = throughCalls q xs := by
  induction xs generalizing q with
  | nil =>
    have : q = 0 := by simpa using h
    simp [this, throughCalls]
  | cons x xs ih =>
    cases q with
    | zero => rfl
    | succ q =>
      simp only [List.cons_append, throughCalls]
      congr 1
      apply ih
      by_cases hx : x = .retry <;> simp [hx] at h ⊢ <;> omega

theorem throughCalls_retries_le (q : ℕ) (xs : List CandidateOutcome) :
    (throughCalls q xs).count .retry ≤ xs.count .retry := by
  induction xs generalizing q with
  | nil => cases q <;> simp [throughCalls]
  | cons x xs ih =>
    cases q with
    | zero => simp [throughCalls]
    | succ q =>
      simp only [throughCalls, List.count_cons]
      exact Nat.add_le_add_right (ih _) _

variable {Ω : Type}

/-- Either too few calls have finished or the prefix contains enough retries
to reach the final counter value within one call. Summing across calls gives
a conservative test for the latter event. -/
def limitReached (xs : List CandidateOutcome) : Prop :=
  xs.length < queryLimit + xs.count .retry ∨
    queryLimit - 1 ≤ (throughCalls queryLimit xs).count .retry

/-- Timely ideal outcomes in the event F. -/
def timelyEvent (F : Set (Ω × List CandidateOutcome)) : Set (Ω × List CandidateOutcome) :=
  {x | ¬limitReached x.2 ∧ (x.1, throughCalls queryLimit x.2) ∈ F}

/-- A conservative event for the implementation counts all runs that reach a limit. -/
def withLimitEvents (F : Set (Ω × List CandidateOutcome)) : Set (Ω × List CandidateOutcome) :=
  {x | limitReached x.2 ∨ (x.1, throughCalls queryLimit x.2) ∈ F}

open FalconQ64.Refine.RustQueries (Reply collectReplies replies replies_eq_scan replies_length)

/-- Projecting through the first q completed calls is the same as
truncating the list of already disclosed replies. -/
theorem collectReplies_throughCalls (q r : ℕ) (xs : List CandidateOutcome) :
    collectReplies r (throughCalls q xs) = (collectReplies r xs).take q := by
  induction xs generalizing q r with
  | nil => cases q <;> simp [throughCalls, collectReplies]
  | cons o xs ih =>
    cases q with
    | zero => simp [throughCalls, collectReplies]
    | succ q =>
      cases o <;> simp [throughCalls, collectReplies, ih]

theorem replies_throughCalls (q : ℕ) (xs : List CandidateOutcome) :
    replies (throughCalls q xs) = (replies xs).take q := by
  rw [replies_eq_scan, replies_eq_scan, collectReplies_throughCalls]

theorem throughCalls_retries_mono {q m : ℕ} (hq : q ≤ m) (xs : List CandidateOutcome) :
    (throughCalls q xs).count .retry ≤ (throughCalls m xs).count .retry := by
  induction xs generalizing q m with
  | nil => cases q <;> cases m <;> simp [throughCalls]
  | cons o xs ih =>
    cases q with
    | zero => simp [throughCalls]
    | succ q =>
      cases m with
      | zero => omega
      | succ m =>
        simp only [throughCalls, List.count_cons]
        apply Nat.add_le_add_right
        apply ih
        split <;> omega

/-- A forgery event inspecting only the first q exposed replies. -/
def firstReplies (q : ℕ) (F : Set (Ω × List Reply)) : Set (Ω × List CandidateOutcome) :=
  {x | (x.1, (replies x.2).take q) ∈ F}

/-- If the comparison stops in time, there are at least q complete calls,
fewer than 2^64−1 retries through them, and their first q replies are final. -/
theorem early_prefix {q : ℕ} (hq : q ≤ queryLimit) (xs : List CandidateOutcome)
    (hs : ¬ limitReached xs) :
    q ≤ (replies xs).length ∧ (throughCalls q xs).count .retry < queryLimit - 1 ∧
    (replies (throughCalls queryLimit xs)).take q = (replies xs).take q := by
  unfold limitReached at hs
  push Not at hs
  have hcount := replies_length xs
  refine ⟨by omega, (throughCalls_retries_mono hq xs).trans_lt hs.2, ?_⟩
  rw [replies_throughCalls, List.take_take, min_eq_left hq]

end FalconQ64.Math.SigningQueries
