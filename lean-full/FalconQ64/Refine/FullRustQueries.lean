/-
Full paper b4413e1, Theorem 5 on the selected Rust extraction. The
environment omega can contain the common key draw and all adversarial
coins. A request and a stop decision can use every returned signature,
failure, and per-call retry count. Fresh random tapes are drawn inside
trial, independently of this environment and the retained buffers.
-/
import FalconQ64.Refine.FullRustRegistration
import FalconQ64.Refine.FullRustState
import FalconQ64.Math.FullSigningQueriesState
import FalconQ64.Math.FullQueryExecution

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std Result
open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk ShakeRefines prepXof)
open FalconQ64.Spec.WalkSampler (distQd)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess FalconQ64.Math.FullSigningQueries
open FalconQ64.Math.SigningQueries (queryLimit)
open FalconQ64.Math.ForgeryBound (lamTable ReturnedKey)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open RustQueries (Reply)
open RustForgery (PreparedKey)

variable {Ω : Type} {n : ℕ}

/-- Common public inputs. The choice of evaluation strategy for Rust
buffers and the supplied reader do not enter the ideal oracle. -/
structure Experiment (Ω : Type) (n : ℕ) where
  coins : PMF Ω
  X : List ℕ → ℕ → ℕ
  preparation : ShakeRefines (prepXof X)
  input : Ω → KeyInput n X
  domain : Std.Array Std.U8 8#usize
  ask : Ω → List Reply → Request
  stop : Ω → Stop

namespace Experiment

variable (e : Experiment Ω n)

noncomputable def key (ω : Ω) : PreparedKey n := install e.preparation (e.input ω)
noncomputable def returned (ω : Ω) : ReturnedKey n := (e.key ω).mathKey
noncomputable def paths (ω : Ω) : PathLaw := distQd (e.returned ω).S (e.returned ω).t
noncomputable def M (ω : Ω) (obs : List Reply) : List ℕ :=
  message e.X (e.key ω) e.domain (e.ask ω obs)

theorem installed (ω : Ω) : Installed (e.input ω) (e.key ω) :=
  install_spec e.preparation (e.input ω)

theorem paths_bound (ω : Ω) : CandidateBound (e.returned ω) (e.paths ω) :=
  sampler_comparison (e.returned ω)

/-- The two public hash hypotheses of Proposition 3. The hash test
looks at the first 4n bytes and does not learn the challenge salt. -/
structure HashAssumptions : Prop where
  terminates : ∀ ω obs, QueryHash.Terminates (e.returned ω) e.X (e.M ω obs)
  one_query : ∀ ω obs, FullRetry.OneQueryBound (e.returned ω) (e.paths ω) e.X (e.M ω obs)

/-- A reader interpreting the supported fresh tapes at the external
SHAKE boundary. No hypothesis identifies a fixed deterministic output
of SHAKE with the entire uniform distribution. -/
structure Reader where
  get : List ℕ → shake.Shake256Reader
  delivers : ∀ ω, Delivers (e.key ω) 0 get

noncomputable def idealTraces (h : e.HashAssumptions) (ω : Ω) : Traces :=
  ideal (idealLaw (e.returned ω) e.X (e.M ω))
    (ideal_retry_lt (e.returned ω) (e.paths ω) (e.paths_bound ω) e.X (e.M ω)
      (h.terminates ω) (h.one_query ω))

noncomputable def idealQueries (h : e.HashAssumptions) (q : ℕ) : PMF (Ω × List Reply) :=
  stoppedCalls e.coins (e.idealTraces h) e.stop q

/-- The retry counter is enforced by traceWithExit. The current input
and sampler law are unchanged by a retry. The private buffers can change. -/
noncomputable def steps (read : e.Reader) (ω : Ω) : Stateful (State n) :=
  fun obs _ => trial (e.key ω) (e.ask ω obs) read.get

/-- Run a deterministic implementation on an array of independent tapes.
Unused attempts and calls after a stop do not affect the observation. -/
noncomputable def rustQueries (read : e.Reader) (initial : Ω → State n) (q : ℕ) :
    PMF (Ω × List Reply) :=
  execution e.coins (fun ω => tapes (e.key ω) 0)
    (fun ω obs _ s z => (fresh (e.key ω) (e.ask ω obs) read.get s z).1)
    (fun ω obs _ s z => (fresh (e.key ω) (e.ask ω obs) read.get s z).2)
    initial e.stop q

theorem execution_law (read : e.Reader) (initial : Ω → State n) (q : ℕ) :
    e.rustQueries read initial q =
      stoppedCallsWithState e.coins (e.steps read) initial e.stop q := by
  rw [rustQueries, execution_eq]
  rfl

theorem query_count (read : e.Reader) (initial : Ω → State n) (q : ℕ)
    (out : Ω × List Reply) (ho : out ∈ (e.rustQueries read initial q).support) :
    out.2.length ≤ q := by
  rw [e.execution_law] at ho
  exact stoppedCallsWithState_length e.coins (e.steps read) initial e.stop q out ho

theorem conditional_tv (hX : XofStreams e.X) (hc : ClearOk) (h : e.HashAssumptions)
    (read : e.Reader) (ω : Ω) :
    ConditionalTV (fixedLaw (e.returned ω) (e.paths ω) e.X (e.M ω))
      (e.steps read ω) ((2 : ℝ)^(-(1783 : ℝ))) := by
  intro obs r _ s
  exact trial_tv (e.key ω) e.X hX hc (e.ask ω obs) e.domain
    (h.terminates ω obs) read.get (read.delivers ω) s

/-- Proposition 3 after registration, at any fixed history and private
state. The counter starts afresh for each request. -/
theorem proposition3 (hX : XofStreams e.X) (hc : ClearOk) (h : e.HashAssumptions)
    (read : e.Reader) (ω : Ω) (obs : List Reply) (s : State n) :
    FullRetry.CheckedSuccess n (e.steps read ω obs 0) s :=
  checked_signing_success (e.key ω) e.X hX hc (e.ask ω obs) e.domain
    (h.terminates ω obs) (h.one_query ω obs) read.get (read.delivers ω) s

/-- Conditional security for up to q completed queries, even when the
adversary stops early. This theorem is compiled separately against each
profile. Its only ideal-security premise concerns the same stopped event. -/
theorem theorem5 (hn : n = 512 ∨ n = 1024) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.HashAssumptions) (read : e.Reader) (initial : Ω → State n)
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (e.idealQueries h q) F ≤ (2 : ℝ)^(-lam)) :
    prob (e.rustQueries read initial q) F ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  rw [e.execution_law]
  exact stateful_stopped_bound n hn e.coins e.returned e.paths e.paths_bound e.X e.M
    h.terminates h.one_query (e.steps read) initial (e.conditional_tv hX hc h read)
    e.stop q hq F lam hlam.2 hideal

/-- All three guarantees use the same result of key preparation. -/
theorem combined (hn : n = 512 ∨ n = 1024) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.HashAssumptions) (read : e.Reader) (initial : Ω → State n)
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (e.idealQueries h q) F ≤ (2 : ℝ)^(-lam)) :
    (∀ ω, Installed (e.input ω) (e.key ω)) ∧
    (∀ ω obs s, FullRetry.CheckedSuccess n (e.steps read ω obs 0) s) ∧
    prob (e.rustQueries read initial q) F ≤ (2 : ℝ)^(-(lam - lossLimit n)) :=
  ⟨e.installed, e.proposition3 hX hc h read,
    e.theorem5 hn hX hc h read initial q hq F lam hlam hideal⟩

end Experiment

/-- The loss in bits is 198/1000, for any common key law and stopping
rule, at every ideal level from zero through 128. -/
theorem theorem5_512 (e : Experiment Ω 512) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.HashAssumptions) (read : e.Reader)
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : prob (e.idealQueries h q) F ≤ (2 : ℝ)^(-lam)) :
    prob (e.rustQueries read (fun _ => start 512 (Or.inl rfl)) q) F ≤
      (2 : ℝ)^(-(lam - 198/1000)) :=
  e.theorem5 (Or.inl rfl) hX hc h read _ q hq F lam hlam hideal

/-- The corresponding loss is 560/1000 bits through level 256. -/
theorem theorem5_1024 (e : Experiment Ω 1024) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.HashAssumptions) (read : e.Reader)
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : prob (e.idealQueries h q) F ≤ (2 : ℝ)^(-lam)) :
    prob (e.rustQueries read (fun _ => start 1024 (Or.inr rfl)) q) F ≤
      (2 : ℝ)^(-(lam - 560/1000)) :=
  e.theorem5 (Or.inr rfl) hX hc h read _ q hq F lam hlam hideal

end FalconQ64.Refine.FullRust
