/-
Public key and message formulation of the hash hypotheses. Prove
equivalence for reached calls before using the per-key assumptions.
-/
import FalconQ64.Math.FullPublicTest
import FalconQ64.Refine.IntegerGame

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (bytesOf prepXof directCodeTables)
open FalconQ64.Math.FullPublicTest (Requirements termination_iff advantage_iff)
open FalconQ64.Refine.RustQueries (Reply)

variable {n : ℕ} {X : List ℕ → ℕ → ℕ} {K R : Type}

/-- Depends only on the input key, public query and selected algorithm. -/
def KeyInput.HashFor (x : KeyInput n X) (a : Forgery.Query) : Prop :=
  Requirements active n directCodeTables Prepare.codeTables X (bytesOf x.raw.val)
    (x.basis.representative X a.pair)

def KeyInput.AllQueries (x : KeyInput n X) : Prop :=
  ∀ a : Forgery.Query, x.HashFor a

namespace Forgery.Game

variable (g : Game K R n) (q : ℕ)

/-- The newly defined public test is the same experiment on the exact
bytes for this call, including the input key's public hash. -/
theorem hash_for_iff (ω : K × R) (ys : List Reply) :
    (g.key ω.1).HashFor (g.adversary.ask (g.pk ω.1) ω.2 ys) ↔
    Math.QueryHash.Terminates (g.api.experiment.returned ω) g.X (g.api.experiment.M ω ys) ∧
    Math.FullSigningQueries.TestBound active (g.api.experiment.returned ω)
      g.X (g.api.experiment.M ω ys) := by
  rw [g.integer_message]
  let k := g.api.experiment.returned ω
  let M := g.integer.message ω ys
  have hp : Expand.prepare (prepXof g.X) Prepare.codeTables true
      (bytesOf (g.key ω.1).raw.val) = some k.t :=
    (g.api.experiment.installed ω).admission.prepared
  have hs : k.S = directCodeTables := (g.api.experiment.key ω).tables
  constructor
  · intro h
    refine ⟨(termination_iff k g.X M).mp h.termination, (advantage_iff active k g.X M).mp ?_⟩
    rw [hs]
    exact h.prf k.t hp
  · rintro ⟨ht, hb⟩
    refine ⟨(termination_iff k g.X M).mpr ht, ?_⟩
    intro t he
    have hh : k.t = t := Option.some.inj (hp.symm.trans he)
    have htest := (advantage_iff active k g.X M).mpr hb
    rw [hs, hh] at htest
    exact htest

theorem hash_calls_iff :
    g.api.HashCalls q ↔ ∀ ω ys, g.api.ByteLive q ω ys →
      (g.key ω.1).HashFor (g.adversary.ask (g.pk ω.1) ω.2 ys) := by
  constructor
  · intro h ω ys hl
    exact (g.hash_for_iff ω ys).mpr ⟨h.terminates ω ys hl, h.test ω ys hl⟩
  · intro h
    exact ⟨fun ω ys hl => ((g.hash_for_iff ω ys).mp (h ω ys hl)).1,
      fun ω ys hl => ((g.hash_for_iff ω ys).mp (h ω ys hl)).2⟩

theorem hash_calls (h : ∀ s ∈ g.secrets.support, (g.key s).AllQueries) :
    g.api.HashCalls q := by
  refine (g.hash_calls_iff q).mpr fun ω ys hl => ?_
  have hω : ω ∈ g.world.support := hl.1
  obtain ⟨s, hs, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hω
  obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  exact h s hs _

end Forgery.Game
end FalconQ64.Refine.FullRust
