/-
Connect the pure integer oracle to the reference used by the public
Rust forgery experiment. This identifies the two probability spaces
down to each completed history, under the local hash premises alone.
-/
import FalconQ64.Math.FullIdealAttempt
import FalconQ64.Refine.FullExternal

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (bytesOf prepXof)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.FullSigningQueries (idealLaw ideal_retry_lt)
open FalconQ64.Refine.RustQueries (Reply)

variable {n : ℕ} {X : List ℕ → ℕ → ℕ} {K R : Type}

def KeyInput.basis (x : KeyInput n X) : FullIdeal.Basis n :=
  ⟨x.f, x.g, x.F, x.G⟩

namespace Forgery

def Adversary.policy (a : Adversary R) : FullIdeal.Policy R where
  ask pk r ys := (a.ask pk r ys).pair
  stop := a.stop
  guess pk r ys := (a.output pk r ys).map fun x => (x.query.pair, bytesOf x.signature.val)

theorem Adversary.policy_wins (a : Adversary R) (pk : List ℕ) (r : R) (v : Verifier)
    (ys : List Reply) : a.policy.wins pk r v ys ↔ a.Wins pk r v ys := by
  constructor
  · rintro ⟨x, s, h, hf, hv⟩
    obtain ⟨guess, hg, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨guess, hg, hf, hv⟩
  · rintro ⟨guess, hg, hf, hv⟩
    exact ⟨_, _, Option.map_eq_some_iff.mpr ⟨guess, hg, rfl⟩, hf, hv⟩

/-- Remove Rust arrays, key preparation, signing entropy and the feature
selection. The ideal signing computation only sees the exact basis. -/
def Game.integer (g : Game K R n) : FullIdeal.Game K R n :=
  ⟨fun s => (g.key s).basis, g.adversary.policy, g.X⟩

namespace Game

variable (g : Game K R n)

theorem integer_forges (v : Verifier) : g.integer.forges v = g.forges v := by
  ext z
  exact g.adversary.policy_wins (g.pk z.1.1) z.1.2 v z.2

theorem integer_basis (ω : K × R) :
    FullIdeal.basisOf (g.api.experiment.returned ω) = g.integer.key ω.1 := by
  obtain ⟨hf, hg, hF, hG, _⟩ := (g.api.experiment.installed ω).polynomials
  change FullIdeal.basisOf (g.api.experiment.key ω).mathKey = _
  rw [FullIdeal.basisOf, hf, hg, hF, hG]
  rfl

theorem integer_message (ω : K × R) (ys : List Reply) :
    g.api.experiment.M ω ys = g.integer.message ω ys := by
  let k := g.api.experiment.key ω
  let x := g.adversary.ask (g.pk ω.1) ω.2 ys
  have hp : k.mathKey.t.hashPub = prepXof g.X (g.pk ω.1) 64 := by
    rw [k.mathKey.setup.guarantee.hashPub_eq, (g.api.experiment.installed ω).input]
    exact (g.key ω.1).hash
  change SignLoop.prefixBytes
    (g.X (k.mathKey.t.hashPub ++ [0, x.pair.2.length] ++ x.pair.2 ++ x.pair.1)) 64 = _
  rw [hp]
  rfl

theorem integer_attempt (ω : K × R) (ys : List Reply) :
    idealLaw (g.api.experiment.returned ω) g.api.X (g.api.experiment.M ω) ys =
      g.integer.attempts ω ys := by
  rw [idealLaw, FullIdeal.attempt_exact, g.integer_basis, g.integer_message]
  rfl

variable (q : ℕ) (hc : g.api.HashCalls q)

include hc

/-- The total extension for unqueried histories is absent from the
mass formula. A hash request is made only on a live prefix. -/
theorem integer_models (ω : K × R) (hw : ω ∈ g.world.support) :
    FullIdeal.Models (g.integer.attempts ω) (g.integer.stop ω) q (g.api.referenceTrace ω) := by
  constructor
  intro ys hr hl hs
  have live : g.api.ByteLive q ω ys := ⟨hw, hl, hs, Or.inl hr⟩
  have ha := (g.api.hashCalls_iff q).mp hc
  let e := g.api.experiment
  have hp : prob (idealLaw (g.api.experiment.returned ω) g.api.X
      (g.api.experiment.M ω) ys) {.retry} < 1 :=
    ideal_retry_lt (e.returned ω) (e.paths ω) (e.paths_bound ω) e.X (fun _ => e.M ω ys)
      (fun _ => ha.terminates ω ys live) (fun _ => ha.one_query ω ys live) []
  refine ⟨FullIdeal.Basis.no_failure _ _ _, ?_⟩
  rw [← g.integer_attempt ω ys]
  refine ⟨hp, ?_⟩
  unfold Public.referenceTrace Public.geometric
  rw [dite_eq_left hp]

theorem integer_history (ω : K × R) (hw : ω ∈ g.world.support) (ys : List Reply) :
    stopped (g.api.referenceTrace ω) (g.api.stop ω) q [] ys =
      FullIdeal.weight (g.integer.attempts ω) (g.integer.stop ω) q [] ys :=
  (g.integer_models q hc ω hw).stopped_mass q [] ys .start (by simp)

theorem integer_total (ω : K × R) (hw : ω ∈ g.world.support) :
    ∑' ys, FullIdeal.weight (g.integer.attempts ω) (g.integer.stop ω) q [] ys = 1 :=
  (g.integer_models q hc ω hw).total

theorem integer_reference (v : Verifier) :
    prob (g.api.reference q) (g.forges v) = g.integer.success g.world q v := by
  rw [← g.integer_forges]
  exact FullIdeal.prob_stopped g.world g.integer.attempts g.api.referenceTrace
    g.integer.stop q (g.integer.forges v) (g.integer_models q hc)

end Game
end Forgery
end FalconQ64.Refine.FullRust
