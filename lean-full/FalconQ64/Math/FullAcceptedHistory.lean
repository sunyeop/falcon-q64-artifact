/-
Local checks along a stopped history. Each query is checked against the
request selected from its own prefix, including prior disclosed counts.
-/
import FalconQ64.Math.FullAcceptedStream
import FalconQ64.Math.FullExecutionLift

set_option autoImplicit false

namespace FalconQ64.Math.FullAccepted

open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Math.FullIdeal (Basis Xof weight replyMass)
open FalconQ64.Math.FullQueryProcess (Stop Requests feedback)

variable {n : ℕ} {α : Type}

/-- Every completed reply in a history satisfies a local predicate. -/
def Throughout (P : List Reply → Reply → Prop) (ys : List Reply) : Prop :=
  ∀ pre y post, ys = pre ++ y :: post → P pre y

/-- A segment starts at a possibly nonempty observed history. -/
def Segment (P : List Reply → Reply → Prop) (obs ys : List Reply) : Prop :=
  ∃ tail, ys = obs ++ tail ∧ Throughout (fun pre => P (obs ++ pre)) tail

variable {P : List Reply → Reply → Prop} {obs ys : List Reply} {y : Reply}

theorem Segment.here (P : List Reply → Reply → Prop) (obs : List Reply) :
    Segment P obs obs :=
  ⟨[], by simp, by simp [Throughout]⟩

theorem Segment.step (hs : Segment P (obs ++ [y]) ys) (hy : P obs y) :
    Segment P obs ys := by
  obtain ⟨tail, ht, hp⟩ := hs
  refine ⟨y :: tail, by simpa only [List.append_assoc, List.singleton_append] using ht, ?_⟩
  intro pre z post he
  cases pre with
  | nil =>
    obtain ⟨rfl, _⟩ := List.cons.inj he
    simpa using hy
  | cons x pre =>
    obtain ⟨rfl, e⟩ := List.cons.inj he
    simpa only [List.append_assoc, List.singleton_append] using hp pre z post e

theorem Segment.start (hs : Segment P [] ys) : Throughout P ys := by
  obtain ⟨t, ht, hp⟩ := hs
  rw [List.nil_append] at ht
  subst t
  simpa only [List.nil_append] using hp

theorem feedback_segment (api : List Reply → List α → Option Reply) (stop : Stop)
    (rows : List (List α)) (hc : ∀ pre row, row ∈ rows → ∀ z, api pre row = some z → P pre z)
    (he : feedback api stop obs rows = some ys) : Segment P obs ys := by
  induction rows generalizing obs with
  | nil =>
    have e : obs = ys := Option.some.inj he
    rw [e]
    exact Segment.here P ys
  | cons r rs ih =>
    rw [feedback] at he
    by_cases hb : stop obs = true
    · rw [ite_eq_left hb] at he
      rw [Option.some.inj he]
      exact Segment.here P ys
    rw [ite_eq_right hb] at he
    cases hv : api obs r with
    | none => rw [hv] at he; cases he
    | some z =>
      rw [hv] at he
      exact (ih (obs := obs ++ [z])
        (fun pre row hr => hc pre row (List.mem_cons_of_mem _ hr)) he).step
        (hc obs r (by simp) z hv)

theorem weight_segment (a : Requests) (stop : Stop)
    (hc : ∀ pre j sig, CandidateOutcome.accept sig ∈ (a pre).support →
      P pre (some sig, j)) (q : ℕ) (he : weight a stop q obs ys ≠ 0) :
    Segment P obs ys := by
  classical
  have at_stop (pre : List Reply) (h : (if pre = ys then (1 : ENNReal) else 0) ≠ 0) :
      Segment P pre ys := by
    have heq : pre = ys := by simpa using h
    rw [heq]
    exact Segment.here P ys
  induction q generalizing obs with
  | zero => exact at_stop obs he
  | succ q ih =>
    rw [weight] at he
    split at he
    · exact at_stop obs he
    have hex : ∃ js : ℕ × List ℕ, replyMass (a obs) js.1 js.2 *
        weight a stop q (obs ++ [(some js.2, js.1)]) ys ≠ 0 := by
      by_contra! hn
      exact he (by simp only [hn, tsum_zero])
    obtain ⟨⟨j, sig⟩, hj⟩ := hex
    change replyMass (a obs) j sig * weight a stop q (obs ++ [(some sig,j)]) ys ≠ 0 at hj
    have hs : CandidateOutcome.accept sig ∈ (a obs).support := by
      change a obs (.accept sig) ≠ 0
      intro hz
      exact hj (by simp [replyMass, hz])
    exact (ih (obs := obs ++ [(some sig,j)]) (fun hz => hj (by rw [hz, mul_zero]))).step
      (hc obs j sig hs)

/-- There is no finite cut on the retry count of the integer oracle. -/
theorem ideal_history (hn : n = 512 ∨ n = 1024) {b : Basis n} {h : Fin n → ZMod 12289}
    (hh : b.PublicEquations h) (X : Xof) (M : List Reply → List ℕ)
    (stop : Stop) (q : ℕ) (ys : List Reply)
    (he : weight (fun pre => b.attempt X (M pre)) stop q [] ys ≠ 0) :
    Throughout (fun pre r => ∃ sig, r.1 = some sig ∧ Valid h X (M pre) sig) ys :=
  (weight_segment _ _ (P := fun pre r => ∃ sig, r.1 = some sig ∧ Valid h X (M pre) sig)
    (fun pre _ sig hs => ⟨sig, rfl, ideal hn hh X (M pre) sig hs⟩) q he).start

end FalconQ64.Math.FullAccepted
