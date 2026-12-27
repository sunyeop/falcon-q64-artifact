/-
The actual public Rust entry point under the fresh sampling-stream model.
Requests have the exact context, message and 40-byte seed types of the
generated function. In particular there is no extra hypothesis about
the value of a message representative or the supplied working storage.
-/
import FalconQ64.Refine.WithSourceExecution
import FalconQ64.Refine.FullRustSafety
import FalconQ64.Math.FullExecutionPath
import FalconQ64.Math.FullExecutionLift

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (ShakeRefines prepXof XofStreams ClearOk)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess
open FalconQ64.Refine.RustQueries (Reply)
open WithSource (Source fromRow)

/-- A family of adaptive callers, with common adversarial coins, initial
keys and optional early stopping. Calls use the domain fixed by Rust. -/
structure Public (Ω : Type) (n : ℕ) where
  coins : PMF Ω
  X : List ℕ → ℕ → ℕ
  preparation : ShakeRefines (prepXof X)
  input : Ω → KeyInput n X
  ask : Ω → List Reply → CheckedOutput.Request
  stop : Ω → Stop

namespace Public

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

def experiment (p : Public Ω n) : Experiment Ω n :=
  ⟨p.coins, p.X, p.preparation, p.input, SignEntry.domain,
    fun ω obs => (p.ask ω obs).raw, p.stop⟩

abbrev Reader := p.experiment.Reader

abbrev Assumptions := p.experiment.HashAssumptions

/-- On the original deterministic stream this is the operational
observation of the actual public function with its retry count. -/
noncomputable def observe (src : Source) (ω : Ω) (obs : List Reply) : Option Reply :=
  WithSource.execute src (p.input ω).raw (p.ask ω obs)

theorem observe_original (ω : Ω) (obs : List Reply) :
    p.observe signing.pseudorandom_stream ω obs =
      CheckedOutput.execute (p.input ω).raw (p.ask ω obs) :=
  WithSource.execute_original _ _

noncomputable def api (read : p.Reader) (ω : Ω) (obs : List Reply)
    (row : List (List ℕ)) : Option Reply :=
  p.observe (fromRow read.get row) ω obs

theorem bytes_injective (xs ys : List Std.U8)
    (h : Spec.DirectSigner.bytesOf xs = Spec.DirectSigner.bytesOf ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Spec.DirectSigner.bytesOf]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Spec.DirectSigner.bytesOf] at h
    | cons y ys =>
      obtain ⟨hxy, ht⟩ := List.cons.inj h
      exact congrArg₂ List.cons (UScalar.eq_of_val_eq hxy) (ih ys ht)

theorem returned_eq (m : ℕ) (o : CandidateOutcome) :
    CheckedCalls.returned m o = if m < lastCounter then result o else none := by
  unfold CheckedCalls.returned
  have he : m + 1 < 2^64 ↔ m < lastCounter := by unfold lastCounter; omega
  simp only [he]
  cases o <;> rfl

/-- The same supported row works for all initial contents of the Rust
workspace. The relation uses exactly the counters reached on that row. -/
theorem api_of_safe (hX : XofStreams p.X) (read : p.Reader) (ω : Ω) (obs : List Reply)
    (s : State n) (row : List (List ℕ)) (hlen : row.length = lastCounter + 1)
    (hsafe : callSafe (p.experiment.publicResult read ω) (p.experiment.retained read ω)
      (p.experiment.validTrial read ω) obs 0 s row) :
    let x := FullRetry.executeWithExit (p.experiment.publicResult read ω obs)
      (p.experiment.retained read ω obs) 0 lastCounter s row
    p.api read ω obs row = some (result x.1.2, x.1.1) := by
  intro x
  let k := p.experiment.key ω
  let a := p.ask ω obs
  let src := fromRow read.get row
  obtain ⟨m, o, hm, hstop, hx, ho, hp⟩ := callSafe_path _ _ _ _ _ _ hlen hsafe
  have path : WithSource.Path src k p.X a m o := by
    refine ⟨by unfold lastCounter at hm; omega,
      fun h => hstop (by unfold lastCounter; omega), ?_⟩
    intro mu he hmu _ i hi counter hcounter b hb
    obtain ⟨z, t, hz, good, hobs⟩ := hp i hi
    have em : mu = representative k.runtimeKey a.raw := by
      apply Aeneas.Std.Array.ext
      exact bytes_injective _ _ (hmu.trans
        (hashRequest_spec p.X hX _ _ k.view a.raw SignEntry.domain).2.symm)
    have hbn : DirectOutput.BufOK n b := by
      rw [CandidateDist.tn_eq k.mathKey.setup] at hb
      exact hb
    have hresult : expected k p.X (a.input k.mathKey.t) z =
        (if i < m then .retry else o) := (CorrectReturn.observe (good t)).symm.trans hobs
    unfold src
    rw [em, WithSource.sample_attempt_eq,
      WithSource.fromRow_at read.get row he counter b.salt z (by rw [hcounter]; exact hz), ← hresult]
    have h := good (⟨b, hbn⟩ : State n)
    rw [CandidateDist.tn_eq k.mathKey.setup]
    exact h
  obtain ⟨v, hv, _, hk⟩ := key_entry p.preparation (p.input ω)
  have done := path.execute_eq hX _ v hv hk
  rw [returned_eq] at done
  change x.1.1 = m at hx
  change result x.1.2 = _ at ho
  rw [ho, hx]
  exact done

/-- The outer none marks an execution error. A normal failure is a reply
with an empty signature field and a definite retry count. -/
noncomputable def evaluate (read : p.Reader) (x : Ω × List (List (List ℕ))) :
    Option (Ω × List Reply) :=
  (feedback (p.api read x.1) (p.stop x.1) [] x.2).map (Prod.mk x.1)

noncomputable def queries (read : p.Reader) (q : ℕ) : PMF (Option (Ω × List Reply)) :=
  (p.experiment.environments q).map (p.evaluate read)

theorem evaluate_of_valid (hX : XofStreams p.X) (read : p.Reader) (initial : Ω → State n)
    (q : ℕ) (x : Ω × List (List (List ℕ))) (hx : x ∈ (p.experiment.environments q).support)
    (hg : x ∈ p.experiment.validRun read initial) :
    p.evaluate read x = some (p.experiment.run read initial x) := by
  have hl : ∀ row ∈ x.2, row.length = lastCounter + 1 := by
    rw [Experiment.environments, PathDist.experiment, PMF.support_bind] at hx
    obtain ⟨ω, _, hx'⟩ := Set.mem_iUnion₂.mp hx
    rw [PMF.support_map] at hx'
    obtain ⟨rows, hr, rfl⟩ := hx'
    exact queryTapes_rows _ _ _ hr
  have hc := feedback_of_safe (p.api read x.1) (p.experiment.publicResult read x.1)
    (p.experiment.retained read x.1) (p.experiment.validTrial read x.1) (p.stop x.1)
    [] (initial x.1) x.2 hg hl (p.api_of_safe hX read x.1)
  unfold evaluate
  rw [hc]
  rfl

/-- Every evaluation error is charged, even if it would not have led to
an observable forgery. Ordinary signing failures are observable replies. -/
def includeErrors (F : Set (Ω × List Reply)) : Set (Option (Ω × List Reply)) :=
  {v | ∀ y, v = some y → y ∈ F}

theorem event_le (hX : XofStreams p.X) (hc : ClearOk)
    (h : p.Assumptions) (read : p.Reader) (initial : Ω → State n)
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply)) :
    prob (p.queries read q) (includeErrors F) ≤
      prob (p.experiment.rustQueries read initial q) F + (2 : ℝ)^(-(1718 : ℝ)) := by
  rw [p.experiment.rustQueries_eq_run]
  exact (lifted_event_le _ _ _ _ (p.evaluate_of_valid hX read initial q) F).trans
    (add_le_add le_rfl (p.experiment.execution_error_le hX hc h read initial q hq))

end Public
end FalconQ64.Refine.FullRust
