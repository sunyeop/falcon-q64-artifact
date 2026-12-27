/-
End-to-end coverage of all reached attempts. The event here is an error
of evaluation or of correspondence with the specification. It is distinct
from a properly reported signing failure or a request for another attempt.
-/
import FalconQ64.Refine.FullRustQueries
import FalconQ64.Refine.FullRustReturn
import FalconQ64.Math.FullExecutionSafety

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Experiment

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (e : Experiment Ω n)

noncomputable def publicResult (read : e.Reader) (ω : Ω) : Observe (State n) (List ℕ) :=
  fun obs _ s z => (fresh (e.key ω) (e.ask ω obs) read.get s z).1

noncomputable def retained (read : e.Reader) (ω : Ω) : Update (State n) (List ℕ) :=
  fun obs _ s z => (fresh (e.key ω) (e.ask ω obs) read.get s z).2

def validTrial (read : e.Reader) (ω : Ω) : SafeStep (State n) (List ℕ) :=
  fun obs _ _ z =>
    let k := e.key ω
    let a := e.ask ω obs
    ∀ s : State n, CorrectReturn n k.mathKey.t.logn (expected k e.X (a.input k.mathKey.t e.domain) z)
      (rawTrial k a s (read.get z))

/-- All rows of independent random bytes. Queries suppressed by a stop
and attempts suppressed by termination are ignored by the execution. -/
noncomputable def environments (q : ℕ) : PMF (Ω × List (List (List ℕ))) :=
  experiment e.coins fun ω => queryTapes (tapes (e.key ω) 0) q

/-- The exact deterministic observation from the common draw and tapes. -/
noncomputable def run (read : e.Reader) (initial : Ω → State n)
    (x : Ω × List (List (List ℕ))) : Ω × List Reply :=
  (x.1, executeQueries (e.publicResult read x.1) (e.retained read x.1)
    (e.stop x.1) [] (initial x.1) x.2)

theorem rustQueries_eq_run (read : e.Reader) (initial : Ω → State n) (q : ℕ) :
    e.rustQueries read initial q = (e.environments q).map (e.run read initial) := by
  unfold rustQueries execution environments experiment
  rw [PMF.map_bind]
  congr 1
  funext ω
  rw [PMF.map_comp, PMF.map_comp]
  rfl

def validRun (read : e.Reader) (initial : Ω → State n) : Set (Ω × List (List (List ℕ))) :=
  {x | queriesSafe (e.publicResult read x.1) (e.retained read x.1)
    (e.validTrial read x.1) (e.stop x.1) [] (initial x.1) x.2}

/-- Even a final censored attempt must be an actual ok result in validRun.
This bound is for the whole execution, including queries after the
comparison window. -/
theorem execution_error_le (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.HashAssumptions) (read : e.Reader) (initial : Ω → State n)
    (q : ℕ) (hq : q ≤ 2^64) :
    prob (e.environments q) (e.validRun read initial)ᶜ ≤ (2 : ℝ)^(-(1718 : ℝ)) := by
  refine experiment_fault e.coins (fun ω => tapes (e.key ω) 0)
    (e.publicResult read) (e.retained read) (e.validTrial read)
    ?_ ?_ e.stop initial q hq
  · intro ω obs _ _
    exact rawTrial_uniform_error_le (e.key ω) e.X hX hc (e.ask ω obs) e.domain
      (h.terminates ω obs) read.get (read.delivers ω)
  · intro ω obs _ s
    have hs := (e.proposition3 hX hc h read ω obs s).first.le.trans (FullRetry.firstLimit_le n)
    have hb := (QueryRetry.retry_le_noSignature _).trans hs
    unfold steps trial at hb
    rw [FullRetry.tapeStep_marginal, FullRegular.prob_map] at hb
    exact hb

end FalconQ64.Refine.FullRust.Experiment
