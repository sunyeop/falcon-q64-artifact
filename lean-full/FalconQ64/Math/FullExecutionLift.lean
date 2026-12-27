/-
Public signing calls with feedback from the completed replies. A missing
result marks a failure of the execution itself. An announced signing
failure, including its retry counter, is an ordinary reply.
-/
import FalconQ64.Math.FullExecutionSafety
import FalconQ64.Math.TargetCoset

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Math.FullRetry (executeWithExit)

variable {α σ : Type}

/-- Each live request consumes one row. A stopped observer receives the
history already produced, including the counters of failed calls. -/
def feedback (api : List Reply → List α → Option Reply) (stop : Stop) :
    List Reply → List (List α) → Option (List Reply)
  | obs, [] => some obs
  | obs, row :: rows =>
    if stop obs then some obs
    else
      match api obs row with
      | none => none
      | some reply => feedback api stop (obs ++ [reply]) rows

/-- The API need agree only on a safe call. The next private state is
the one computed by the checked attempt evaluator on that same row. -/
theorem feedback_of_safe (api : List Reply → List α → Option Reply)
    (observe : Observe σ α) (next : Update σ α) (safe : SafeStep σ α)
    (stop : Stop) (obs : List Reply) (s : σ) (rows : List (List α))
    (hqs : queriesSafe observe next safe stop obs s rows)
    (hlens : ∀ row ∈ rows, row.length = lastCounter + 1)
    (hagrees : ∀ (obs' : List Reply) (s' : σ) (row : List α),
      row.length = lastCounter + 1 →
      callSafe observe next safe obs' 0 s' row →
      let x := executeWithExit (observe obs') (next obs') 0 lastCounter s' row
      api obs' row = some (result x.1.2, x.1.1)) :
    feedback api stop obs rows = some (executeQueries observe next stop obs s rows) := by
  induction rows generalizing obs s with
  | nil => rfl
  | cons row rows ih =>
    cases halt : stop obs with
    | true => simp only [feedback, executeQueries, halt, ite_true]
    | false =>
      obtain ⟨hrow, htail⟩ := hqs halt
      have ha := hagrees obs s row (hlens row List.mem_cons_self) hrow
      simp only [feedback, executeQueries, halt, Bool.false_eq_true, ite_false, ha]
      exact ih _ _ htail (fun zs hz => hlens zs (List.mem_cons_of_mem _ hz))

/-- Count an execution error as part of the event. On supported good
inputs this event can occur only when the original observation is in F. -/
theorem lifted_event_le {A B : Type} (p : PMF A) (run : A → B) (lifted : A → Option B)
    (good : Set A) (agree : ∀ x ∈ p.support, x ∈ good → lifted x = some (run x))
    (F : Set B) :
    prob (p.map lifted) {v | ∀ y, v = some y → y ∈ F} ≤
      prob (p.map run) F + prob p goodᶜ := by
  rw [FullRegular.prob_map, FullRegular.prob_map]
  let E := lifted ⁻¹' {v | ∀ y, v = some y → y ∈ F}
  have he : prob p E = prob p (E ∩ p.support) := by
    apply FullRegular.prob_congr_support
    intro x hx
    exact ⟨fun h => ⟨h, hx⟩, And.left⟩
  refine he.trans_le ((TargetCoset.a6_prob_mono p ?_).trans
    (TargetCoset.a6_prob_union p (run ⁻¹' F) goodᶜ))
  intro x hx
  by_cases hg : x ∈ good
  · exact Or.inl (hx.1 (run x) (agree x hx.2 hg))
  · exact Or.inr hg

end FalconQ64.Math.FullQueryProcess
