/-
From completed calls back to individual attempts. The caller sees the
signature or failure together with the number of retries in that call.
The final checked increment can fail even on an accepted candidate.
-/
import FalconQ64.Math.QueryWindow

set_option autoImplicit false

namespace FalconQ64.Math.CheckedCalls

open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustQueries
open FalconQ64.Math.SigningQueries

/-- A prefix ending between calls. -/
def Boundary (xs : List CandidateOutcome) : Prop :=
  xs = [] ∨ ∃ ys o, xs = ys ++ [o] ∧ o ≠ .retry

/-- The terminal candidate seen in a call completed before overflow. -/
def terminal (r : Option (List ℕ)) : CandidateOutcome :=
  r.elim .arithmeticFailure CandidateOutcome.accept

theorem terminal_ne (r : Option (List ℕ)) : terminal r ≠ .retry := by
  cases r <;> simp [terminal]

/-- Return value of a completed call. The control flow increments the
counter before inspecting the Boolean acceptance bit. -/
def returned (m : ℕ) (o : CandidateOutcome) : Option (List ℕ) :=
  if m + 1 < 2 ^ 64 then
    match o with
    | .accept sig => some sig
    | _ => none
  else none

theorem returned_at_limit (m : ℕ) (h : m + 1 = 2 ^ 64) (o : CandidateOutcome) :
    returned m o = none := by simp [returned, h]

theorem returned_terminal (m : ℕ) (h : m + 1 < 2 ^ 64) (r : Option (List ℕ)) :
    returned m (terminal r) = r := by
  unfold returned
  rw [ite_eq_left h]
  cases r <;> rfl

/-- A run ends at the first non-retry or at the checked increment failure,
whichever comes first. Even a sequence consisting entirely of retries has
a mathematically defined terminal attempt. -/
private theorem has_end (out : ℕ → CandidateOutcome) :
    ∃ j : ℕ, j + 1 = 2 ^ 64 ∨ out j ≠ .retry :=
  ⟨2 ^ 64 - 1, Or.inl (by norm_num)⟩

noncomputable def firstStop (out : ℕ → CandidateOutcome) : ℕ :=
  Nat.find (has_end out)

theorem firstStop_spec (out : ℕ → CandidateOutcome) :
    firstStop out + 1 ≤ 2 ^ 64 ∧
    (firstStop out + 1 < 2 ^ 64 → out (firstStop out) ≠ .retry) ∧
    ∀ k < firstStop out, out k = .retry := by
  have h : firstStop out ≤ 2 ^ 64 - 1 :=
    Nat.find_min' (has_end out) (Or.inl (by norm_num))
  have e : firstStop out + 1 = 2 ^ 64 ∨ out (firstStop out) ≠ .retry :=
    Nat.find_spec (has_end out)
  refine ⟨by omega, fun hlt => e.resolve_left hlt.ne, fun k hk => ?_⟩
  exact not_not.mp (fun hne => Nat.find_min (has_end out) hk (Or.inr hne))

/-- A supplied local retry count and an actual terminating outcome
determine the same index as the first-stop specification. -/
theorem firstStop_eq (out : ℕ → CandidateOutcome) (m : ℕ)
    (hm : m + 1 ≤ 2 ^ 64) (hs : m + 1 < 2 ^ 64 → out m ≠ .retry)
    (hr : ∀ k < m, out k = .retry) : firstStop out = m := by
  obtain ⟨_, hstop, hretry⟩ := firstStop_spec out
  rcases lt_trichotomy (firstStop out) m with h | h | h
  · exact False.elim (hstop (by omega) (hr _ h))
  · exact h
  · have := (firstStop_spec out).1
    exact False.elim (hs (by omega) (hretry _ h))

/-- A disclosure includes the exact local retry count. -/
noncomputable def reply (out : ℕ → CandidateOutcome) : Reply :=
  (returned (firstStop out) (out (firstStop out)), firstStop out)

theorem reply_exhausted (out : ℕ → CandidateOutcome)
    (h : ∀ k, k + 1 < 2 ^ 64 → out k = .retry) :
    reply out = (none, 2 ^ 64 - 1) := by
  have hstop := firstStop_eq out (2 ^ 64 - 1) (by norm_num)
    (fun hlt => False.elim (by omega)) (fun k hk => h k (by omega))
  unfold reply
  rw [hstop, returned_at_limit _ (by norm_num)]

private theorem first (xs : List CandidateOutcome) (m : ℕ) (p : Reply) (post : List Reply)
    (he : collectReplies m xs = p :: post) :
    m ≤ p.2 ∧ ∃ ys, xs = List.replicate (p.2 - m) .retry ++ terminal p.1 :: ys ∧
      replies ys = post := by
  induction xs generalizing m with
  | nil => simp [collectReplies] at he
  | cons x xs ih =>
    cases x with
    | retry =>
      obtain ⟨h, ys, hxs, hy⟩ := ih (m + 1) he
      refine ⟨by omega, ys, ?_, hy⟩
      rw [show p.2 - m = p.2 - (m + 1) + 1 by omega, List.replicate_succ, List.cons_append, hxs]
    | accept sig | arithmeticFailure =>
      simp only [collectReplies, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨le_rfl, xs, by simp [terminal], replies_eq_scan xs⟩

private theorem prepend_call (m : ℕ) (r : Option (List ℕ)) (xs : List CandidateOutcome) :
    replies (List.replicate m .retry ++ terminal r :: xs) = (r, m) :: replies xs := by
  have h : ∀ k i, collectReplies i (List.replicate k .retry ++ terminal r :: xs) =
      (r, i + k) :: collectReplies 0 xs := by
    intro k
    induction k with
    | zero => intro i; cases r <;> simp [collectReplies, terminal]
    | succ k ih =>
      intro i
      rw [List.replicate_succ, List.cons_append, collectReplies, ih, show i + 1 + k = i + (k + 1) by omega]
  rw [replies_eq_scan, h, Nat.zero_add, replies_eq_scan]

/-- Split at an arbitrary disclosed reply. Earlier attempts end at a call
boundary, so the count in p is exactly the local retry count. -/
theorem split_reply (xs : List CandidateOutcome) (pre : List Reply) (p : Reply) (post : List Reply)
    (he : replies xs = pre ++ p :: post) :
    ∃ A B, xs = A ++ (List.replicate p.2 .retry ++ terminal p.1 :: B) ∧
      Boundary A ∧ replies A = pre := by
  induction pre generalizing xs with
  | nil =>
    obtain ⟨_, ys, hxs, _⟩ := first xs 0 p post ((replies_eq_scan xs).symm.trans he)
    exact ⟨[], ys, by simpa using hxs, Or.inl rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨_, ys, hxs, hy⟩ := first xs 0 r (rs ++ p :: post) ((replies_eq_scan xs).symm.trans he)
    obtain ⟨A, B, heq, hA, hra⟩ := ih ys hy
    refine ⟨List.replicate r.2 .retry ++ terminal r.1 :: A, B, ?_, ?_, ?_⟩
    · simp only [hxs, heq, Nat.sub_zero, List.append_assoc, List.cons_append]
    · right
      rcases hA with rfl | ⟨zs, o, rfl, ho⟩
      · exact ⟨_, _, rfl, terminal_ne r.1⟩
      · exact ⟨List.replicate r.2 .retry ++ terminal r.1 :: zs, o, by simp, ho⟩
    · rw [prepend_call, hra]

private theorem through_prefix (q : ℕ) (xs : List CandidateOutcome) :
    ∃ ys, xs = throughCalls q xs ++ ys := by
  induction xs generalizing q with
  | nil => cases q <;> exact ⟨[], rfl⟩
  | cons x xs ih =>
    cases q with
    | zero => exact ⟨_, rfl⟩
    | succ q =>
      obtain ⟨ys, hy⟩ := ih (if x = .retry then q + 1 else q)
      exact ⟨ys, congrArg (x :: ·) hy⟩

/-- A timely window has exactly q completed calls. Every one of these calls
fits the checked u64 counter, even if the entire window is longer than 2^64. -/
theorem timely_split (xs : List CandidateOutcome) (q : ℕ) (hq : q ≤ queryLimit)
    (ht : ¬ limitReached xs) :
    (replies (throughCalls q xs)).length = q ∧
    ∀ (pre : List Reply) (p : Reply) (post : List Reply),
      replies (throughCalls q xs) = pre ++ p :: post →
      p.2 + 1 < 2 ^ 64 ∧ ∃ A B,
        xs = A ++ (List.replicate p.2 .retry ++ terminal p.1 :: B) ∧
        Boundary A ∧ replies A = pre := by
  obtain ⟨hl, hc, _⟩ := early_prefix hq xs ht
  refine ⟨by rw [replies_throughCalls, List.length_take, min_eq_left hl], ?_⟩
  intro pre p post he
  obtain ⟨A, B, h, hA, hr⟩ := split_reply _ pre p post he
  obtain ⟨ys, hy⟩ := through_prefix q xs
  refine ⟨?_, A, B ++ ys, ?_, hA, hr⟩
  · rw [h, List.count_append, List.count_append, List.count_replicate_self] at hc
    unfold queryLimit at hc
    omega
  · rw [h] at hy
    simpa only [List.append_assoc, List.cons_append] using hy

end FalconQ64.Math.CheckedCalls
