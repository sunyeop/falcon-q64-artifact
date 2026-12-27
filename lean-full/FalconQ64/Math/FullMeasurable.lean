/-
Countable actions at each fixed history suffice. No countability
assumption is imposed on the source of an observer's random coins.
-/
import FalconQ64.Math.FullMixtureLaw
import FalconQ64.Math.FullExecutionLift
import FalconQ64.Math.CheckedExecution
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false

namespace FalconQ64.Math.FullMeasurable

open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.CheckedCalls (publicCalls)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω α β : Type} [MeasurableSpace Ω]

/-- Measurability of the preimage of each individual value. -/
def Fibers (f : Ω → α) : Prop := ∀ a, MeasurableSet {x | f x = a}

theorem fibers_const (a : α) : Fibers (fun _ : Ω => a) := by
  intro b
  by_cases h : a = b <;> simp [h]

theorem Fibers.prod {f : Ω → α} {g : Ω → β} (hf : Fibers f) (hg : Fibers g) :
    Fibers (fun x => (f x, g x)) := by
  rintro ⟨a, b⟩
  simpa only [Prod.mk.injEq, Set.ofPred_and] using (hf a).inter (hg b)

/-- Selection from a countable family of possibly different events.
The selected event may depend on the same coins as the index. -/
theorem Fibers.select [Countable α] {f : Ω → α} (hf : Fibers f) (P : α → Ω → Prop)
    (hP : ∀ a, MeasurableSet {x | P a x}) :
    MeasurableSet {x | P (f x) x} := by
  have he : {x | P (f x) x} = ⋃ a, {x | f x = a} ∩ {x | P a x} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun a => (hf a).inter (hP a)

theorem Fibers.bind [Countable α] {f : Ω → α} (hf : Fibers f) (g : α → Ω → β)
    (hg : ∀ a, Fibers (g a)) : Fibers (fun x => g (f x) x) :=
  fun b => hf.select (fun a x => g a x = b) fun a => hg a b

/-- Every function constant on each member of the countable partition
has measurable fibers, even when the target has no measurable structure. -/
theorem Fibers.factor [Countable α] {f : Ω → α} (hf : Fibers f) (g : Ω → β)
    (h : ∀ x y, f x = f y → g x = g y) : Fibers g := by
  intro b
  have he : {x | g x = b} = ⋃ a, {x | f x = a} ∩ {x : Ω | ∃ y, f y = a ∧ g y = b} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx => ⟨f x, rfl, x, rfl, hx⟩,
      fun ⟨_, hx, y, hy, hb⟩ => (h x y (hx.trans hy.symm)).trans hb⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro a
  apply (hf a).inter
  by_cases h : ∃ y, f y = a ∧ g y = b <;> simp [h]

theorem Fibers.measurable_factor [Countable α] [MeasurableSpace β] {f : Ω → α}
    (hf : Fibers f) (g : Ω → β) (h : ∀ x y, f x = f y → g x = g y) :
    Measurable g := by
  intro s _
  have he := hf.factor (fun x => g x ∈ s) (fun x y he => by rw [h x y he]) True
  simpa [Set.preimage] using he

/-- The conditional mass and the event can both vary with the observer's
coins. ENNReal sums handle all countable histories without truncation. -/
theorem measurable_prob [Countable α] (law : Ω → PMF α)
    (hm : ∀ a, Measurable (fun x => law x a))
    (E : Ω → Set α) (he : ∀ a, MeasurableSet {x | a ∈ E x}) :
    Measurable (fun x => prob (law x) (E x)) := by
  unfold prob
  apply Measurable.ennreal_toReal
  simp_rw [PMF.toOuterMeasure_apply]
  refine Measurable.tsum (f := fun a x => (E x).indicator (law x) a) ?_
  intro a
  have heq : (fun x => (E x).indicator (law x) a) =
      {x | a ∈ E x}.indicator (fun x => law x a) := by
    funext x
    by_cases hx : a ∈ E x <;> simp [Set.indicator, hx]
  rw [heq]
  exact (hm a).indicator (he a)

theorem measurable_pure_prob (a : Ω → α) (E : Set α)
    (he : MeasurableSet {x | a x ∈ E}) : Measurable (fun x => prob (PMF.pure (a x)) E) := by
  unfold prob
  apply Measurable.ennreal_toReal
  simp_rw [PMF.toOuterMeasure_pure_apply]
  exact Measurable.ite he measurable_const measurable_const

private theorem outcomes_countable : Countable CandidateOutcome := by
  let encode : CandidateOutcome → Option (Option (List ℕ))
    | .arithmeticFailure => none
    | .retry => some none
    | .accept s => some (some s)
  have hinj : Function.Injective encode := by
    intro x y h
    cases x <;> cases y <;> simp_all [encode]
  exact hinj.countable

theorem stopped_mass (T : Ω → Traces) (stop : Ω → Stop)
    (ht : ∀ obs y, Measurable (fun ω => T ω obs 0 y))
    (hs : ∀ obs, Fibers (fun ω => stop ω obs)) (q : ℕ) (obs ys : List Reply) :
    Measurable (fun ω => stopped (T ω) (stop ω) q obs ys) := by
  let _ : Countable CandidateOutcome := outcomes_countable
  induction q generalizing obs with
  | zero => simp only [stopped]; exact measurable_const
  | succ q ih =>
    have h (ω : Ω) : stopped (T ω) (stop ω) (q+1) obs ys =
        if stop ω obs then PMF.pure obs ys
        else ∑' y, T ω obs 0 y *
          stopped (T ω) (stop ω) q (obs ++ [(result y.2, y.1)]) ys := by
      rw [stopped]
      split
      · rfl
      · rw [PMF.bind_apply]
    simp_rw [h]
    refine Measurable.ite (hs obs true) measurable_const ?_
    exact Measurable.tsum (f := fun y ω => T ω obs 0 y *
      stopped (T ω) (stop ω) q (obs ++ [(result y.2, y.1)]) ys)
      (fun y => (ht obs y).mul (ih _))

theorem publicCalls_fibers (call : Ω → List Reply → Option Reply) (stop : Ω → Stop)
    (hc : ∀ obs, Fibers (fun ω => call ω obs))
    (hs : ∀ obs, Fibers (fun ω => stop ω obs)) (q : ℕ) (obs : List Reply) :
    Fibers (fun ω => publicCalls (call ω) (stop ω) q obs) := by
  induction q generalizing obs with
  | zero => simp only [publicCalls]; exact fibers_const _
  | succ q ih =>
    simp only [publicCalls]
    refine (hs obs).bind (fun b ω => if b then some obs else
      (call ω obs).bind (fun y => publicCalls (call ω) (stop ω) q (obs ++ [y]))) ?_
    rintro (_ | _)
    · refine (hc obs).bind (fun z ω => z.bind
        (fun y => publicCalls (call ω) (stop ω) q (obs ++ [y]))) ?_
      rintro (_ | y)
      · exact fibers_const _
      · exact ih _
    · exact fibers_const _

theorem feedback_fibers (call : Ω → List Reply → List α → Option Reply) (stop : Ω → Stop)
    (hc : ∀ obs row, Fibers (fun ω => call ω obs row))
    (hs : ∀ obs, Fibers (fun ω => stop ω obs)) (obs : List Reply) (rows : List (List α)) :
    Fibers (fun ω => feedback (call ω) (stop ω) obs rows) := by
  induction rows generalizing obs with
  | nil => simp only [feedback]; exact fibers_const _
  | cons row rows ih =>
    simp only [feedback]
    refine (hs obs).bind (fun b ω => if b then some obs else
      match call ω obs row with
      | none => none
      | some y => feedback (call ω) (stop ω) (obs ++ [y]) rows) ?_
    rintro (_ | _)
    · refine (hc obs row).bind (fun z ω => match z with
        | none => none
        | some y => feedback (call ω) (stop ω) (obs ++ [y]) rows) ?_
      rintro (_ | y)
      · exact fibers_const _
      · exact ih _
    · exact fibers_const _

end FalconQ64.Math.FullMeasurable
