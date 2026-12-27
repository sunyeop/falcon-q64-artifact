/-
Congruence of stopped signing experiments on actually queried histories.
The ideal and implementation histories are generated separately. A next
history may extend only through a reply with positive mass. An execution
error ends the interaction and cannot produce a new query.
-/
import FalconQ64.Math.FullExecutionLift
import FalconQ64.Math.StreamDist

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist
open FalconQ64.Refine.RustQueries (Reply)

/-- Prefixes of public histories before or at an adversarial stop. -/
inductive Reach (next : List Reply → Set Reply) (stop : Stop) : List Reply → Prop
  | start : Reach next stop []
  | step {obs y} (h : Reach next stop obs) (hc : stop obs = false)
      (hy : y ∈ next obs) : Reach next stop (obs ++ [y])

theorem Reach.first {next : List Reply → Set Reply} {stop : Stop} {obs : List Reply}
    (h : Reach next stop obs) (hc : stop obs = false) : stop [] = false := by
  induction h with
  | start => exact hc
  | step _ h0 _ ih => exact ih h0

def traceNext (T : Traces) (obs : List Reply) : Set Reply :=
  (fun x : FullRetry.Reply => (result x.2, x.1)) '' (T obs 0).support

/-- Only transitions chosen at reached inputs influence the ideal
stopped law. In particular no constraint is imposed beyond its horizon. -/
theorem stopped_congr_live (T U : Traces) (stop : Stop) (q : ℕ)
    (same : ∀ obs, Reach (traceNext T) stop obs → obs.length < q →
      stop obs = false → T obs 0 = U obs 0) :
    stopped T stop q [] = stopped U stop q [] := by
  suffices ∀ (j : ℕ) (obs : List Reply), Reach (traceNext T) stop obs →
      j + obs.length ≤ q → stopped T stop j obs = stopped U stop j obs from
    this q [] .start (by simp)
  intro j
  induction j with
  | zero => intros; simp [stopped]
  | succ j ih =>
    intro obs hobs hlen
    cases hs : stop obs with
    | true => simp [stopped, hs]
    | false =>
      simp only [stopped, hs, Bool.false_eq_true, ite_false,
        ← same obs hobs (by omega) hs]
      apply bind_congr_support
      intro x hx
      exact ih _ (hobs.step hs ⟨x, hx, rfl⟩) (by simp; omega)

variable {α : Type}

def tapedNext (api : List Reply → List α → Option Reply) (tape : PMF α)
    (obs : List Reply) : Set Reply :=
  {y | ∃ row ∈ (seqDist (fun _ => tape) (lastCounter+1) []).support, api obs row = some y}

/-- A stopped tape execution depends only on the calls it can make.
The same support condition is used for all independent rows. -/
theorem feedback_congr_live (a b : List Reply → List α → Option Reply)
    (stop : Stop) (tape : PMF α) (q : ℕ)
    (same : ∀ obs, Reach (tapedNext a tape) stop obs → obs.length < q →
      stop obs = false → a obs = b obs)
    (rows : List (List α)) (hr : rows ∈ (queryTapes tape q).support) :
    feedback a stop [] rows = feedback b stop [] rows := by
  have hl : rows.length = q := seqDist_length _ _ _ _ hr
  have hall : ∀ row ∈ rows, row ∈ (seqDist (fun _ => tape) (lastCounter + 1) []).support := by
    intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    exact seqDist_supported _ _ _ _ hr i hi
  clear hr
  suffices ∀ (obs : List Reply), Reach (tapedNext a tape) stop obs →
      rows.length + obs.length ≤ q → feedback a stop obs rows = feedback b stop obs rows from
    this [] .start (by simp [hl])
  clear hl
  induction rows with
  | nil => intros; rfl
  | cons row rows ih =>
    intro obs hobs hlen
    rw [List.length_cons] at hlen
    cases hs : stop obs with
    | true => simp [feedback, hs]
    | false =>
      have ha := same obs hobs (by omega) hs
      rw [feedback, feedback, ← ha]
      cases hx : a obs row with
      | none => simp [hs]
      | some y =>
        simp only [hs, Bool.false_eq_true, ite_false]
        exact ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)) _
          (hobs.step hs ⟨row, hall row List.mem_cons_self, hx⟩)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)

end FalconQ64.Math.FullQueryProcess
