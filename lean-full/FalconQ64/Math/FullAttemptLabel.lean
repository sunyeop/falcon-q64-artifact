/-
Unsigned LEB128 for attempt counters in Appendix F.2. Uniqueness here
concerns the absorbed byte strings. It implies no randomness assumption
about the outputs of the external XOF.
-/
import FalconQ64.Spec.DirectModel

set_option autoImplicit false

namespace FalconQ64.Math.FullAttemptLabel

open FalconQ64.Spec.DirectSigner (attemptLabel)

/-- Consume one unsigned label and leave the suffix untouched. -/
def parse : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b :: bs =>
    if b < 128 then some (b, bs)
    else if b < 256 then (parse bs).map fun p => (b % 128 + 128 * p.1, p.2)
    else none

theorem parse_label (j : ℕ) (tail : List ℕ) :
    parse (attemptLabel j ++ tail) = some (j, tail) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [attemptLabel]
    split
    · rename_i h
      rw [List.cons_append, List.nil_append, parse, ite_eq_left h]
    · rename_i h
      rw [List.cons_append, parse, ite_eq_right (by omega), ite_eq_left (by omega),
        ih (j / 128) (by omega), Option.map_some]
      exact congrArg (fun a => some (a, tail)) (by dsimp; omega)

theorem distinct {i j : ℕ} {u v : List ℕ} (he : attemptLabel i ++ u = attemptLabel j ++ v) :
    i = j ∧ u = v := by
  have h := congrArg parse he
  rw [parse_label, parse_label] at h
  exact Prod.mk.inj (Option.some.inj h)

theorem prefix_free {i j : ℕ} (hp : (attemptLabel i).IsPrefix (attemptLabel j)) : i = j := by
  obtain ⟨u, hu⟩ := hp
  exact (distinct (v := []) (hu.trans (List.append_nil _).symm)).1

theorem stream_input {w v : List ℕ} (hw : w.length = 40) (hv : v.length = 40)
    (i j : ℕ) :
    w ++ attemptLabel i = v ++ attemptLabel j ↔ w = v ∧ i = j := by
  constructor
  · intro he
    have h := congrArg (List.take 40) he
    rw [List.take_left' hw, List.take_left' hv] at h
    subst v
    have hc := List.append_cancel_left he
    exact ⟨rfl, (distinct (u := []) (v := []) (by simp only [List.append_nil, hc])).1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The whole context is preceded by its one-byte length, so two
different message-context pairs give different inputs at the same key. -/
theorem message_input (pk u v m s : List ℕ) :
    pk ++ [0, u.length] ++ u ++ m = pk ++ [0, v.length] ++ v ++ s ↔
      u = v ∧ m = s := by
  constructor
  · intro he
    simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append,
      List.nil_append, List.cons.injEq, true_and] at he
    have h := congrArg (List.take u.length) he.2
    rw [List.take_left, List.take_left' he.1.symm] at h
    subst v
    exact ⟨rfl, List.append_cancel_left he.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end FalconQ64.Math.FullAttemptLabel
