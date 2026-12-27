/-
Main text, Randomness. The deterministic program uses the extracted
pseudorandom_stream. The comparison game changes only that initializer,
keeping the key, adversary, adaptive feedback, hash and checked retry
counter fixed. No upper bound on the stream advantage is presumed.
-/
import FalconQ64.Refine.FullRustPublic
import FalconQ64.Refine.CheckedSupport

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math FalconQ64.Math.CheckedCalls
open FalconQ64.Math.FullQueryProcess (Stop feedback queryTapes)
open RustQueries (Reply)
open WithSource (Source fromRow)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

/-- A public interaction defined directly by sign_prepared with the
original deterministic stream generator. No external reader, success
condition, mathematical sampler or derived bound occurs in its body. -/
noncomputable def deployedRun (q : ℕ) (ω : Ω) : Option (Ω × List Reply) :=
  (publicCalls (fun obs => CheckedOutput.execute (p.input ω).raw (p.ask ω obs))
    (p.stop ω) q []).map (Prod.mk ω)

noncomputable def deployed (q : ℕ) : PMF (Option (Ω × List Reply)) :=
  p.coins.map (p.deployedRun q)

/-- The test can replace a whole stream service for any given public
call. Only the checked label of the current attempt selects bytes within
that call. Suppressed calls and unused attempts never reach the observer. -/
abbrev Service := ℕ → List (List ℕ) → Source

noncomputable def originalService : Service :=
  fun _ _ => signing.pseudorandom_stream

noncomputable def freshService (read : p.Reader) : Service :=
  fun _ => fromRow read.get

noncomputable def serviceCall (service : Service) (ω : Ω) (obs : List Reply)
    (row : List (List ℕ)) : Option Reply :=
  p.observe (service obs.length row) ω obs

noncomputable def serviceRun (service : Service) (x : Ω × List (List (List ℕ))) :
    Option (Ω × List Reply) :=
  (feedback (p.serviceCall service x.1) (p.stop x.1) [] x.2).map (Prod.mk x.1)

/-- The event in the distinguishing game. The only argument exchanged
between the two games is the stream initializer inside serviceCall. -/
noncomputable def serviceTest (service : Service) (F : Set (Option (Ω × List Reply))) :
    Set (Ω × List (List (List ℕ))) :=
  p.serviceRun service ⁻¹' F

theorem feedback_original (ω : Ω) (obs : List Reply) (rows : List (List (List ℕ))) :
    feedback (p.serviceCall originalService ω) (p.stop ω) obs rows =
      publicCalls (fun pre => CheckedOutput.execute (p.input ω).raw (p.ask ω pre))
        (p.stop ω) rows.length obs := by
  induction rows generalizing obs with
  | nil => rfl
  | cons row rows ih =>
    rw [feedback, List.length_cons, publicCalls]
    cases halt : p.stop ω obs with
    | true => simp
    | false =>
      have hr : p.serviceCall originalService ω obs row =
          CheckedOutput.execute (p.input ω).raw (p.ask ω obs) :=
        p.observe_original ω obs
      rw [hr]
      cases CheckedOutput.execute (p.input ω).raw (p.ask ω obs) with
      | none => rfl
      | some y => exact ih (obs ++ [y])

theorem serviceRun_original (x : Ω × List (List (List ℕ))) :
    p.serviceRun originalService x = p.deployedRun x.2.length x.1 := by
  unfold serviceRun deployedRun
  rw [feedback_original]

theorem serviceRun_fresh (read : p.Reader) :
    p.serviceRun (p.freshService read) = p.evaluate read := rfl

private theorem map_agrees {α β : Type} (μ : PMF α) (f g : α → β)
    (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact bind_congr_support μ _ _ fun a ha => congrArg PMF.pure (h a ha)

/-- Fresh unused rows are immaterial in the original game. This equality
is unconditional, including the cases where no public evaluation is
witnessed, a failure returns, or the caller stops immediately. -/
theorem original_law (q : ℕ) :
    (p.experiment.environments q).map (p.serviceRun originalService) = p.deployed q := by
  unfold Experiment.environments PathDist.experiment deployed
  rw [PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure_comp]
  congr 1
  funext ω
  rw [PMF.map_comp]
  let μ := queryTapes (tapes (p.experiment.key ω) 0) q
  refine (map_agrees μ _ (Function.const _ (p.deployedRun q ω)) ?_).trans (PMF.map_const _ _)
  intro rows hr
  have hl : rows.length = q := seqDist_length _ _ _ _ hr
  simp only [Function.comp_apply, serviceRun_original, hl, Function.const_apply]

theorem fresh_law (read : p.Reader) (q : ℕ) :
    (p.experiment.environments q).map (p.serviceRun (p.freshService read)) =
      p.queries read q := rfl

/-- Absolute distinguishing advantage for this specific adaptive test.
The underlying probability space is the same in both games. In the
first game the program uses the actual SHAKE streams, even on a repeated
hedged seed. In the second every attempt has its own uniform bytes. -/
noncomputable def streamAdvantage (read : p.Reader) (q : ℕ)
    (F : Set (Option (Ω × List Reply))) : ℝ :=
  |prob (p.experiment.environments q) (p.serviceTest originalService F) -
   prob (p.experiment.environments q) (p.serviceTest (p.freshService read) F)|

theorem streamAdvantage_eq (read : p.Reader) (q : ℕ) (F : Set (Option (Ω × List Reply))) :
    p.streamAdvantage read q F = |prob (p.deployed q) F - prob (p.queries read q) F| := by
  unfold streamAdvantage serviceTest
  rw [← FullRegular.prob_map, ← FullRegular.prob_map, original_law, fresh_law]

theorem deployed_event_le (read : p.Reader) (q : ℕ) (F : Set (Option (Ω × List Reply))) :
    prob (p.deployed q) F ≤ prob (p.queries read q) F + p.streamAdvantage read q F := by
  rw [streamAdvantage_eq, add_comm]
  exact sub_le_iff_le_add.mp (le_abs_self _)

/-- A deterministic interaction can be witnessed in the support of the
fresh tape interpreter if its reached hashes terminate and reconstruction
is regular. This does not remove the distinguishing term. -/
theorem deployed_supported (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (initial : Ω → State n) (q : ℕ) (ω : Ω) (hω : ω ∈ p.coins.support) :
    let key := p.experiment.key ω
    CheckedOutput.SafeQueries p.X key.mathKey.t (p.ask ω) (CheckedOutput.need key.mathKey.t)
      (p.stop ω) q [] →
    ∃ ys, p.deployedRun q ω = some (ω, ys) ∧
      (ω, ys) ∈ (p.experiment.rustQueries read initial q).support := by
  intro key hs
  obtain ⟨ys, he, hm⟩ := CheckedOutput.supported_registered p.X hX hc p.preparation
    (p.input ω) (p.ask ω) read.get (p.stop ω) (initial ω) q (read.delivers ω) hs
  refine ⟨ys, ?_, ?_⟩
  · rw [deployedRun, he]
    rfl
  · rw [Experiment.execution_law, FullQueryProcess.stoppedCallsWithState, PathDist.experiment,
      PMF.support_bind]
    refine Set.mem_iUnion₂.mpr ⟨ω, hω, ?_⟩
    rw [PMF.support_map]
    exact ⟨ys, hm, rfl⟩

end FalconQ64.Refine.FullRust.Public
