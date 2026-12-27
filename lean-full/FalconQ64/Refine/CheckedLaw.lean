/-
A direct probability statement for the deterministic public Rust interface.
The distribution of registered keys, requests and adversary coins can be
arbitrary. The mathematical side uses the same labeled SHAKE streams.
No identification of these streams with independent random tapes occurs.
-/
import FalconQ64.Refine.CheckedLabels
import FalconQ64.Math.FullTransferStream
import FalconQ64.Math.FullRetryComparison

set_option autoImplicit false

namespace FalconQ64.Refine.CheckedOutput

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk ShakeRefines prepXof saltLen
  attemptStreamPrefix directCodeTables)
open FalconQ64.Spec.WalkSampler (directStreamLen directStreamRegular)
open FalconQ64.Math (tvPMF)
open FalconQ64.Math.CheckedCalls
open FalconQ64.Math.FullQueryProcess (Stop)
open RustForgery (attemptTargetUnbounded PreparedKey)
open RustQueries (Reply)

variable {n : ℕ} {Ω : Type}

/-- Minimal length of one candidate tape including its salt. -/
def need (t : Storage.ExpandedKey) : ℕ := saltLen + directStreamLen t.n

/-- Either the actual reached hash has no terminating prefix or some
reached reconstruction is exceptional. No other case is discarded. -/
def BadCall (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (a : Request) : Prop :=
  let I := a.input t
  ∃ k, k < 2 ^ 64 ∧ (∀ j < k, outcomes X t I (need t) j = .retry) ∧
    let z := attemptStreamPrefix X I k (need t)
    (¬SignLoop.HashTerminates t.n (X (z.take saltLen ++ I.mu X))) ∨
      ∃ st, attemptTargetUnbounded X t I (z.take saltLen) = some st ∧
        ¬directStreamRegular directCodeTables t st (z.drop saltLen)

theorem reached_iff (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (a : Request) :
    Reached X t (a.input t) (need t) ↔ ¬BadCall X t a := by
  constructor
  · intro h hb
    obtain ⟨k, hk, hp, hb⟩ := hb
    obtain ⟨hh, hr⟩ := h k hk hp
    rcases hb with hn | ⟨st, ht, hn⟩
    · exact hn hh
    · exact hn (hr st ht)
  · intro h k hk hp
    constructor
    · by_contra hn
      exact h ⟨k, hk, hp, Or.inl hn⟩
    · intro st ht
      by_contra hn
      exact h ⟨k, hk, hp, Or.inr ⟨st, ht, hn⟩⟩

noncomputable def predicted (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (a : Request) : Reply :=
  reply (outcomes X t (a.input t) (need t))

theorem execute_registered (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hc : ClearOk)
    (hP : ShakeRefines (prepXof X)) (x : FullRust.KeyInput n X) (a : Request) :
    let key := FullRust.install hP x
    ¬BadCall X key.mathKey.t a →
      execute x.raw a = some (predicted X key.mathKey.t a) := by
  intro key h
  obtain ⟨v, hv, _, hk⟩ := FullRust.key_entry hP x
  have hn := DirectOutput.inRange_n _ key.mathKey.setup.guarantee.in_range
  have hr := run_of_reached X _ hn (a.input key.mathKey.t) _ le_rfl ((reached_iff _ _ _).mpr h)
  exact execute_of_run key X hX hc x.raw v hv hk a hr

/-- Total variation for the actual signature or failure together with
its observed retry count. No uniformity of the outer coins is required. -/
theorem public_call_tv (μ : PMF Ω) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hc : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : Ω → FullRust.KeyInput n X) (ask : Ω → Request) :
    let t ω := (FullRust.install hP (input ω)).mathKey.t
    tvPMF (μ.map fun ω => execute (input ω).raw (ask ω))
      (μ.map fun ω => some (predicted X (t ω) (ask ω))) ≤
      prob μ {ω | BadCall X (t ω) (ask ω)} := by
  intro t
  exact Math.FullRegular.tv_of_agrees μ _ _ _ fun ω _ h =>
    execute_registered X hX hc hP (input ω) (ask ω) h

/-- Both a returned failure and an execution with no witnessed result
are counted as no signature. The only discrepancy charge is the explicit
reached-path exception above. -/
theorem public_failure_le (μ : PMF Ω) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hc : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : Ω → FullRust.KeyInput n X) (ask : Ω → Request) :
    let t ω := (FullRust.install hP (input ω)).mathKey.t
    prob μ {ω | (execute (input ω).raw (ask ω)).bind Prod.fst = none} ≤
      prob μ {ω | (predicted X (t ω) (ask ω)).1 = none} +
      prob μ {ω | BadCall X (t ω) (ask ω)} := by
  intro t
  have h := Math.FullRetry.event_of_tv {r : Option Reply | r.bind Prod.fst = none}
    (public_call_tv μ X hX hc hP input ask)
  rw [Math.FullRegular.prob_map, Math.FullRegular.prob_map] at h
  exact h

/-- Deterministic public call sequence and mathematical responses for the
same inputs. All the counters are local, even if the adversary never stops. -/
theorem public_calls_eq (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hc : ClearOk)
    (hP : ShakeRefines (prepXof X)) (x : FullRust.KeyInput n X)
    (adv : List Reply → Request) (stop : Stop) (q : ℕ) (obs : List Reply) :
    let t := (FullRust.install hP x).mathKey.t
    SafeQueries X t adv (need t) stop q obs →
      publicCalls (fun pre => execute x.raw (adv pre)) stop q obs =
        publicCalls (fun pre => some (predicted X t (adv pre))) stop q obs := by
  induction q generalizing obs with
  | zero => intro _ _; rfl
  | succ q ih =>
    intro t hs
    cases he : stop obs with
    | true => simp [publicCalls, he]
    | false =>
      obtain ⟨ha, ht⟩ := hs he
      have h := execute_registered X hX hc hP x (adv obs) ((reached_iff _ _ _).mp ha)
      simp only [publicCalls, he, Bool.false_eq_true, ↓reduceIte, h, Option.bind_some]
      exact ih _ ht

/-- Joint law of the common input and the adaptive public transcript.
All replies and the choice to stop remain visible to arbitrary events. -/
theorem public_queries_tv (μ : PMF Ω) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hc : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : Ω → FullRust.KeyInput n X) (adv : Ω → List Reply → Request)
    (stop : Ω → Stop) (q : ℕ) :
    let t ω := (FullRust.install hP (input ω)).mathKey.t
    tvPMF (μ.map fun ω =>
      (ω, publicCalls (fun pre => execute (input ω).raw (adv ω pre)) (stop ω) q []))
      (μ.map fun ω =>
        (ω, publicCalls (fun pre => some (predicted X (t ω) (adv ω pre))) (stop ω) q [])) ≤
    prob μ {ω | ¬SafeQueries X (t ω) (adv ω) (need (t ω)) (stop ω) q []} := by
  intro t
  apply Math.FullRegular.tv_of_agrees
  intro ω _ h
  have hs : SafeQueries X (t ω) (adv ω) (need (t ω)) (stop ω) q [] := not_not.mp h
  exact congrArg (fun r => (ω, r)) (public_calls_eq X hX hc hP (input ω) (adv ω) (stop ω) q [] hs)

end FalconQ64.Refine.CheckedOutput
