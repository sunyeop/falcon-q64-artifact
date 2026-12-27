/-
Observations in both signing experiments. Only a completed call releases a
signature or failure and its retry count. An unfinished retry run remains
invisible to the next-request rule. Namespace names retain the established
Rust-facing API, while all declarations depend only on the mathematical model.
-/
import FalconQ64.Spec.Output

set_option autoImplicit false

namespace FalconQ64.Refine.RustForgery

open FalconQ64.Spec.Output (CandidateOutcome)

/-- A completed call exposes its signature (or failure) and the total number of attempts
through that completion, including all retries. -/
structure CallObservation where
  result : Option (List ℕ)
  totalAttempts : ℕ
  deriving DecidableEq, Repr

def observeCompleted : CandidateOutcome × ℕ → Option CallObservation
  | (.retry, _) => none
  | (.accept sig, i) => some ⟨some sig, i⟩
  | (.arithmeticFailure, i) => some ⟨none, i⟩

/-- The observations available when choosing a call. Trailing retries belong to a call whose
input has already been chosen; their cost becomes visible at its completion. -/
def callObservations (hist : List CandidateOutcome) : List CallObservation :=
  (hist.zipIdx 1).filterMap observeCompleted

@[simp] theorem callObservations_append_accept (hist : List CandidateOutcome) (sig : List ℕ) :
    callObservations (hist ++ [.accept sig]) =
      callObservations hist ++ [⟨some sig, hist.length + 1⟩] := by
  simp [callObservations, List.zipIdx_append, observeCompleted, Nat.add_comm]

@[simp] theorem callObservations_append_failure (hist : List CandidateOutcome) :
    callObservations (hist ++ [.arithmeticFailure]) =
      callObservations hist ++ [⟨none, hist.length + 1⟩] := by
  simp [callObservations, List.zipIdx_append, observeCompleted, Nat.add_comm]

@[simp] theorem callObservations_append_retry (hist : List CandidateOutcome) :
    callObservations (hist ++ [.retry]) = callObservations hist := by
  simp [callObservations, List.zipIdx_append, observeCompleted]

@[simp] theorem callObservations_append_retries (hist : List CandidateOutcome) (r : ℕ) :
    callObservations (hist ++ List.replicate r .retry) = callObservations hist := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.replicate_succ', ← List.append_assoc, callObservations_append_retry, ih]

end FalconQ64.Refine.RustForgery

namespace FalconQ64.Refine.RustQueries

open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustForgery

abbrev Reply := Option (List ℕ) × ℕ

/-- The cumulative index increases by one plus the retry count. -/
def repliesFrom (i : ℕ) : List CallObservation → List Reply
  | [] => []
  | o :: os => (o.result, o.totalAttempts - i - 1) :: repliesFrom o.totalAttempts os

/-- The completed calls, each paired with its own retry count. -/
def replies (hist : List CandidateOutcome) := repliesFrom 0 (callObservations hist)

theorem replies_append_retries (hist : List CandidateOutcome) (r : ℕ) :
    replies (hist ++ List.replicate r .retry) = replies hist := by
  simp [replies]

private def lastIndex (i : ℕ) : List CallObservation → ℕ
  | [] => i
  | o :: os => lastIndex o.totalAttempts os

private theorem repliesFrom_append (i : ℕ) (os : List CallObservation) (o : CallObservation) :
    lastIndex i (os ++ [o]) = o.totalAttempts ∧
    repliesFrom i (os ++ [o]) = repliesFrom i os ++
      [(o.result, o.totalAttempts - lastIndex i os - 1)] := by
  induction os generalizing i with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨h, e⟩ := ih x.totalAttempts
    exact ⟨h, by simp only [List.cons_append, repliesFrom, lastIndex, e]⟩

/-- At a call boundary, r retries followed by either kind of reply disclose
exactly r, including zero on first-attempt success. -/
theorem replies_append_call (hist : List CandidateOutcome)
    (boundary : hist = [] ∨ ∃ xs o, hist = xs ++ [o] ∧ o ≠ .retry)
    (r : ℕ) (result : Option (List ℕ)) :
    replies ((hist ++ List.replicate r .retry) ++
      [result.elim .arithmeticFailure CandidateOutcome.accept]) =
      replies hist ++ [(result, r)] := by
  have hb : lastIndex 0 (callObservations hist) = hist.length := by
    rcases boundary with rfl | ⟨xs, o, rfl, ho⟩
    · rfl
    cases o with
    | retry => exact False.elim (ho rfl)
    | accept sig =>
      rw [callObservations_append_accept, (repliesFrom_append ..).1]
      simp
    | arithmeticFailure =>
      rw [callObservations_append_failure, (repliesFrom_append ..).1]
      simp
  cases result <;> simp [-List.append_assoc, Option.elim, replies, (repliesFrom_append ..).2, hb] <;> omega

/-- Scan a transcript with `r` retries already made on the unfinished call.
Unlike the cumulative index representation, this form is structural in the
attempts and makes the per-call reset explicit. -/
def collectReplies (r : ℕ) : List CandidateOutcome → List Reply
  | [] => []
  | .retry :: xs => collectReplies (r + 1) xs
  | .accept sig :: xs => (some sig, r) :: collectReplies 0 xs
  | .arithmeticFailure :: xs => (none, r) :: collectReplies 0 xs

private theorem repliesFrom_scan (hist : List CandidateOutcome) (i r : ℕ) :
    repliesFrom i ((hist.zipIdx (i + r + 1)).filterMap observeCompleted) =
      collectReplies r hist := by
  induction hist generalizing i r with
  | nil => rfl
  | cons o hist ih =>
    cases o with
    | retry =>
      simpa [List.filterMap_cons, observeCompleted, collectReplies, Nat.add_assoc] using ih i (r + 1)
    | arithmeticFailure =>
      simp [observeCompleted, collectReplies, repliesFrom]
      exact ⟨by omega, ih (i + r + 1) 0⟩
    | accept sig =>
      simp [observeCompleted, collectReplies, repliesFrom]
      exact ⟨by omega, ih (i + r + 1) 0⟩

/-- Per-call observations equal the differences of the cumulative Rust indices. -/
theorem replies_eq_scan (hist : List CandidateOutcome) :
    replies hist = collectReplies 0 hist :=
  repliesFrom_scan hist 0 0

theorem collectReplies_length (hist : List CandidateOutcome) (r : ℕ) :
    (collectReplies r hist).length + hist.count .retry = hist.length := by
  induction hist generalizing r with
  | nil => simp [collectReplies]
  | cons o xs ih =>
    have h := ih 0
    have h' := ih (r + 1)
    cases o <;> simp [collectReplies] <;> omega

theorem replies_length (hist : List CandidateOutcome) :
    (replies hist).length + hist.count .retry = hist.length := by
  rw [replies_eq_scan, collectReplies_length]

theorem collectReplies_append (xs ys : List CandidateOutcome) (r : ℕ) :
    ∃ j, collectReplies r (xs ++ ys) = collectReplies r xs ++ collectReplies j ys := by
  induction xs generalizing r with
  | nil => exact ⟨r, rfl⟩
  | cons o xs ih =>
    cases o with
    | retry => exact ih (r + 1)
    | arithmeticFailure | accept =>
      obtain ⟨j, hj⟩ := ih 0
      exact ⟨j, by simp only [List.cons_append, collectReplies, hj]⟩

theorem replies_append_more (xs ys : List CandidateOutcome) :
    ∃ zs, replies (xs ++ ys) = replies xs ++ zs := by
  rw [replies_eq_scan, replies_eq_scan]
  obtain ⟨j, hj⟩ := collectReplies_append xs ys 0
  exact ⟨_, hj⟩

/-- Once q calls have completed, no future attempt can change their replies. -/
theorem replies_take_append (q : ℕ) (xs ys : List CandidateOutcome)
    (h : q ≤ (replies xs).length) :
    (replies (xs ++ ys)).take q = (replies xs).take q := by
  obtain ⟨zs, hz⟩ := replies_append_more xs ys
  rw [hz, List.take_append_of_le_length h]

end FalconQ64.Refine.RustQueries
