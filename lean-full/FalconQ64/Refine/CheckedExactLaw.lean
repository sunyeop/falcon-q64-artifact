/-
An exact deterministic realization of the public API on finite labeled
byte arrays, including both forms of failure. Replacing the array law
by fresh uniform bytes gives precisely the stream distinguishing game.
-/
import FalconQ64.Refine.CheckedSource
import FalconQ64.Refine.CheckedExactCall

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.CheckedCalls (publicCalls)
open FalconQ64.Math.FullQueryProcess (feedback map_congr_support)
open CheckedOutput (need labelRows labelRows_supported expectedReplies)
open RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

/-- Require termination only for salted hashes reached before this
interaction stops, including a last attempt with arithmetic overflow. -/
def hashesThrough (ω : Ω) : ℕ → List Reply → Prop
  | 0, _ => True
  | q + 1, obs => p.stop ω obs = false →
      p.reachedHashes ω obs ∧ ∀ y, p.labeledReply ω obs = some y →
        hashesThrough ω q (obs ++ [y])

def ReachedHashes (q : ℕ) : Prop :=
  ∀ ω ∈ p.coins.support, p.hashesThrough ω q []

theorem hashes_of_terminates (hX : XofStreams p.X) (q : ℕ)
    (ht : ∀ ω obs, Math.QueryHash.Terminates (p.experiment.returned ω) p.X
      (p.experiment.M ω obs)) : p.ReachedHashes q := by
  intro ω _
  suffices ∀ pre, p.hashesThrough ω q pre from this []
  induction q with
  | zero => intro _; trivial
  | succ q ih =>
    intro pre _
    exact ⟨p.reachedHashes_of_terminates hX ω pre (ht ω pre), fun _ _ => ih _⟩

/-- The mathematical reply specification, the actual Rust entry point,
and the tape API all agree. No regularity or hash-prefix budget is used. -/
theorem feedback_exact (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (ω : Ω) (q : ℕ) (obs : List Reply) (hh : p.hashesThrough ω q obs) :
    let t := (p.experiment.key ω).mathKey.t
    let rows := labelRows p.X t (p.ask ω) (need t) q obs
    let model := publicCalls (p.labeledReply ω) (p.stop ω) q obs
    publicCalls (fun pre => CheckedOutput.execute (p.input ω).raw (p.ask ω pre))
        (p.stop ω) q obs = model ∧
      feedback (p.api read ω) (p.stop ω) obs rows = model := by
  induction q generalizing obs with
  | zero => exact ⟨rfl, rfl⟩
  | succ q ih =>
    let t := (p.experiment.key ω).mathKey.t
    cases hs : p.stop ω obs with
    | true => simp only [publicCalls, labelRows, feedback, hs, ite_true, and_self]
    | false =>
      obtain ⟨hh, hnext⟩ := hh hs
      have he := (p.original_exact hX hc ω obs hh).1
      have ha := p.api_labeled hX hc read ω obs hh
      simp only [publicCalls, labelRows, feedback, hs, Bool.false_eq_true, ite_false, he, ha]
      cases hr : p.labeledReply ω obs with
      | none => exact ⟨rfl, rfl⟩
      | some y =>
        have hre : expectedReplies p.X t (p.ask ω) (need t) obs = y :=
          CheckedExact.labels_returned p.X t ((p.ask ω obs).input t) y hr
        rw [hre]
        exact ih _ (hnext y hr)

/-- The finite arrays use the exact Rust labels for the reached requests.
After a stop, their entries are merely padding and never inspected. -/
noncomputable def labeledArrays (q : ℕ) (ω : Ω) : Ω × List (List (List ℕ)) :=
  let t := (p.experiment.key ω).mathKey.t
  (ω, labelRows p.X t (p.ask ω) (need t) q [])

noncomputable def labeledLaw (q : ℕ) : PMF (Ω × List (List (List ℕ))) :=
  p.coins.map (p.labeledArrays q)

/-- Distributional support follows from delivery of finite byte values.
The weights of individual arrays are not compared here. -/
theorem labeledLaw_support (hX : XofStreams p.X) (q : ℕ) :
    (p.labeledLaw q).support ⊆ (p.experiment.environments q).support := by
  intro x hx
  rw [labeledLaw, PMF.support_map] at hx
  obtain ⟨ω, hω, rfl⟩ := hx
  rw [Experiment.environments, Spec.PathDist.experiment, PMF.support_bind]
  refine Set.mem_iUnion₂.mpr ⟨ω, hω, ?_⟩
  rw [PMF.support_map]
  exact ⟨_, labelRows_supported (p.experiment.key ω) p.X hX (p.ask ω) q [], rfl⟩

/-- A distributional identity for the unmodified extracted public Rust
function. The test uses the same table of readers for both byte laws. -/
theorem deployed_eq_labeled (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (q : ℕ) (hh : p.ReachedHashes q) :
    p.deployed q = (p.labeledLaw q).map (p.evaluate read) := by
  rw [deployed, labeledLaw, PMF.map_comp]
  apply map_congr_support
  intro ω hω
  obtain ⟨hr, hf⟩ := p.feedback_exact hX hc read ω q [] (hh ω hω)
  exact congrArg (Option.map (Prod.mk ω)) (hr.trans hf.symm)

/-- This includes execution errors as well as signature and failure
replies. Neither probabilistic closeness nor independent real streams
are inferred from support membership. -/
theorem deployed_support (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (q : ℕ) (hh : p.ReachedHashes q) :
    (p.deployed q).support ⊆ (p.queries read q).support := by
  rw [p.deployed_eq_labeled hX hc read q hh, queries, PMF.support_map, PMF.support_map]
  exact Set.image_mono (p.labeledLaw_support hX q)

/-- The identical experiment on two byte-array laws. The accepted
records, discarded queries, retries and execution errors remain part
of the same adaptive observation function. -/
theorem streamAdvantage_labeled (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (q : ℕ) (hh : p.ReachedHashes q) (F : Set (Option (Ω × List Reply))) :
    p.streamAdvantage read q F =
      |prob (p.labeledLaw q) (p.evaluate read ⁻¹' F) -
        prob (p.experiment.environments q) (p.evaluate read ⁻¹' F)| := by
  rw [streamAdvantage_eq, p.deployed_eq_labeled hX hc read q hh, queries,
    Math.FullRegular.prob_map, Math.FullRegular.prob_map]

end FalconQ64.Refine.FullRust.Public
