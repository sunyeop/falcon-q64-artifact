/-
Measurability before assigning a probability law to the observer. A
countable partition is chosen separately for each possible history.
A common countable refinement of the partitions need not exist.
-/
import FalconQ64.Math.FullMeasurable
import FalconQ64.Refine.FullAverageGame

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open MeasureTheory
open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Math FalconQ64.Math.FullMeasurable
open FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.CheckedCalls (publicCalls)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω C : Type} [MeasurableSpace Ω] {n : ℕ}

/-- Each history has a separate, countably valued measurable label
determining the key and request. No assumption on a transcript law
or on the cryptographic quality of the stream enters this condition. -/
structure Actions (p : Public Ω n) (code : List Reply → Ω → C) : Prop where
  stop : ∀ obs, Fibers (fun ω => p.stop ω obs)
  fibers : ∀ obs, Fibers (code obs)
  determines : ∀ obs x y, code obs x = code obs y →
    p.input x = p.input y ∧ p.ask x obs = p.ask y obs

/-- Holding a whole output history fixed, including the possibility
of an execution error, leaves an event in the environment. -/
def Sections (E : Set (Option (Ω × List Reply))) : Prop :=
  ∀ z : Option (List Reply), MeasurableSet {ω | z.map (Prod.mk ω) ∈ E}

variable (p : Public Ω n) (q : ℕ)

omit [MeasurableSpace Ω] in
theorem idealAt_formula (F : Set (Ω × List Reply)) (ω : Ω) :
    p.idealAt q F ω =
      prob (stopped (p.referenceTrace ω) (p.stop ω) q []) {ys | (ω, ys) ∈ F} := by
  unfold idealAt reference stoppedCalls Spec.PathDist.experiment
  rw [show (p.fixedAt ω).coins = PMF.pure ω from rfl, PMF.pure_bind, FullRegular.prob_map]
  rfl

omit [MeasurableSpace Ω] in
theorem freshAt_formula (E : Set (Option (Ω × List Reply))) (ω : Ω) :
    p.freshAt q E ω =
      prob (queryTapes (tapes (p.experiment.key ω) 0) q)
        {rows | (feedback (p.byteReply ω) (p.stop ω) [] rows).map (Prod.mk ω) ∈ E} := by
  rw [freshAt, freshBytes_bind, show (p.fixedAt ω).coins = PMF.pure ω from rfl,
    PMF.pure_bind, byteConditional, FullRegular.prob_map]
  rfl

omit [MeasurableSpace Ω] in
theorem originalAt_formula (E : Set (Option (Ω × List Reply))) (ω : Ω) :
    p.originalAt q E ω = prob (PMF.pure (p.deployedRun q ω)) E := by
  rw [originalAt, deployed, show (p.fixedAt ω).coins = PMF.pure ω from rfl, PMF.pure_map]
  rfl

namespace Actions

variable {p : Public Ω n} {code : List Reply → Ω → C} (a : p.Actions code)
include a

theorem key_eq (obs : List Reply) (x y : Ω) (h : code obs x = code obs y) :
    p.experiment.key x = p.experiment.key y := by
  exact congrArg (install p.preparation) (a.determines obs x y h).1

variable [Countable C]

theorem trace_mass (obs : List Reply) (y : FullRetry.Reply) :
    Measurable (fun ω => p.referenceTrace ω obs 0 y) := by
  apply (a.fibers obs).measurable_factor
  intro x z h
  have hk : p.experiment.returned x = p.experiment.returned z :=
    congrArg RustForgery.PreparedKey.mathKey (a.key_eq obs x z h)
  have hm : p.experiment.M x obs = p.experiment.M z obs := by
    change message p.X (p.experiment.key x) SignEntry.domain (p.ask x obs).raw =
      message p.X (p.experiment.key z) SignEntry.domain (p.ask z obs).raw
    rw [a.key_eq obs x z h, (a.determines obs x z h).2]
  unfold referenceTrace FullSigningQueries.idealLaw
  rw [hk, hm]

/-- Countable summation covers every retry count of the ideal signer. -/
theorem ideal (q : ℕ) (F : Set (Ω × List Reply))
    (hf : ∀ ys, MeasurableSet {ω | (ω, ys) ∈ F}) :
    Measurable (p.idealAt q F) := by
  rw [funext (p.idealAt_formula q F)]
  exact measurable_prob _ (stopped_mass _ _ a.trace_mass a.stop q []) _ hf

theorem reply (obs : List Reply) (row : List (List ℕ)) :
    Fibers (fun ω => p.byteReply ω obs row) := by
  apply (a.fibers obs).factor
  intro x y h
  unfold byteReply byteInput
  rw [a.key_eq obs x y h, (a.determines obs x y h).2]

theorem call (obs : List Reply) :
    Fibers (fun ω => CheckedOutput.execute (p.input ω).raw (p.ask ω obs)) := by
  apply (a.fibers obs).factor
  intro x y h
  rw [(a.determines obs x y h).1, (a.determines obs x y h).2]

/-- Each finite byte array is held fixed while proving measurability
of feedback. Then its mass is included in the countable sum. -/
theorem fresh (q : ℕ) (E : Set (Option (Ω × List Reply))) (he : Sections E) :
    Measurable (p.freshAt q E) := by
  rw [funext (p.freshAt_formula q E)]
  apply measurable_prob
  · intro rows
    apply (a.fibers []).measurable_factor
    intro x y h
    rw [a.key_eq [] x y h]
  · intro rows
    exact (feedback_fibers _ _ a.reply a.stop [] rows).select
      (fun z ω => z.map (Prod.mk ω) ∈ E) he

/-- The point mass uses the extracted public entry point on its
unmodified deterministic SHAKE path, including a possible error. -/
theorem original (q : ℕ) (E : Set (Option (Ω × List Reply))) (he : Sections E) :
    Measurable (p.originalAt q E) := by
  rw [funext (p.originalAt_formula q E)]
  apply measurable_pure_prob
  exact (publicCalls_fibers _ _ a.call a.stop q []).select
    (fun z ω => z.map (Prod.mk ω) ∈ E) he

theorem event (q : ℕ) (μ : Measure Ω) (E : Set (Option (Ω × List Reply))) (he : Sections E) :
    p.MeasurableEvent q μ E :=
  ⟨(a.fresh q E he).aemeasurable, (a.original q E he).aemeasurable⟩

end Actions
end FalconQ64.Refine.FullRust.Public
