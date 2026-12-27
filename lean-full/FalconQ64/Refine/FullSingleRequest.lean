/-
Proposition 3 at an arbitrary prior transcript. A single request
requires only its own public test and termination. No forgery bound,
support membership or delivery of arbitrary tapes is assumed.
-/
import FalconQ64.Refine.FullPublicHash

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω K R : Type} {n : ℕ}

namespace Public

/-- Evaluate the next request as a new one-call experiment, keeping
the same key, seed, message and context. -/
noncomputable def singleRequest (p : Public Ω n) (ω : Ω) (ys : List Reply) : Public Unit n :=
  ⟨PMF.pure (), p.X, p.preparation, fun _ => p.input ω, fun _ _ => p.ask ω ys,
    fun _ _ => false⟩

theorem at_request (p : Public Ω n) (hX : XofStreams p.X) (hc : ClearOk)
    (ω : Ω) (ys : List Reply)
    (ht : Math.QueryHash.Terminates (p.experiment.returned ω) p.X (p.experiment.M ω ys))
    (hp : Math.FullSigningQueries.TestBound active (p.experiment.returned ω)
      p.X (p.experiment.M ω ys)) : p.ByteCall ω ys := by
  let a := p.singleRequest ω ys
  have ha : a.HashCalls 1 := ⟨fun _ _ _ => ht, fun _ _ _ => hp⟩
  have hl : a.ByteLive 1 () [] := by
    refine ⟨?_, by simp, rfl, Or.inl .start⟩
    simp [a, singleRequest]
  have h := a.byte_call hX hc 1 ((a.hashCalls_iff 1).mp ha) () [] hl
  exact ⟨h.ideal_first, h.ideal_cost, h.ideal_accept, h.reply, h.cost, h.actual, h.returns⟩

end Public

/-- Arbitrary caller coins and prior transcript. The public test is
for the very next request on that transcript and registered key. -/
theorem Forgery.Game.proposition3 (g : Forgery.Game K R n)
    (hX : XofStreams g.X) (hc : ClearOk) (ω : K × R) (ys : List Reply)
    (h : (g.key ω.1).HashFor (g.adversary.ask (g.pk ω.1) ω.2 ys)) :
    g.api.ByteCall ω ys := by
  obtain ⟨ht, hp⟩ := (g.hash_for_iff ω ys).mp h
  exact g.api.at_request hX hc ω ys ht hp

end FalconQ64.Refine.FullRust
