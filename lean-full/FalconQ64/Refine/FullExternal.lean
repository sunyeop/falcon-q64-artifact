/-
The final theorem with the outside calls and the one-query test explicit.
The preparation SHAKE wrapper and the original signer's computation are
both derived from their translated bodies.
-/
import FalconQ64.Refine.FullGame
import FalconQ64.Math.FullQueryTapes

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std
open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Math.FullSigningQueries (TestBound)
open FalconQ64.Math.QueryHash (Terminates)
open FalconQ64.Cert.FullQueryLoss (lossLimit)

variable {Ω K R : Type} {n : ℕ}

/-- Hash-to-point reads as many bytes as are necessary. The hypothesis
about the public rejection test uses exactly its first 4n bytes. -/
structure Public.HashCalls (p : Public Ω n) (q : ℕ) : Prop where
  terminates : ∀ ω obs, p.ByteLive q ω obs →
    Terminates (p.experiment.returned ω) p.X (p.experiment.M ω obs)
  test : ∀ ω obs, p.ByteLive q ω obs →
    TestBound active (p.experiment.returned ω) p.X (p.experiment.M ω obs)

theorem Public.hashCalls_iff (p : Public Ω n) (q : ℕ) :
    p.HashCalls q ↔ p.OnByteCalls q := by
  constructor
  · intro h
    exact ⟨h.terminates, fun ω obs hl => (h.test ω obs hl).oneQuery⟩
  · intro h
    exact ⟨h.terminates, fun ω obs hl =>
      (Math.FullRetry.oneQueryBound_iff active _ _ _).mp (h.one_query ω obs hl)⟩

namespace Forgery

/-- K contains any common private entropy and the registered key.
The adversary uses separate coins and sees the encoded public key. -/
structure Inputs (K R : Type) (n : ℕ) (X : List ℕ → ℕ → ℕ) where
  secrets : PMF K
  coins : PMF R
  key : K → KeyInput n X
  seed : K → ℕ → Std.Array Std.U8 40#usize
  adversary : Adversary R

variable {X : List ℕ → ℕ → ℕ} (d : Inputs K R n X)

/-- Use the four external preparation operations to prove the contract of
the generated SHAKE wrapper. -/
def Inputs.game (hp : FullExpansion.ExternalPrefix X) : Game K R n :=
  ⟨d.secrets, d.coins, X, hp.refines, d.key, d.seed, d.adversary⟩

/-- The same byte test is used in both source experiments. Only the
probability assigned to the byte rows changes. The bounds concern the
actual completed forgery event. The stronger bound charging every
execution error is included in verified. -/
structure Game.Conclusion (g : Game K R n) (q : ℕ) (verify : Verifier)
    (lam loss : ℝ) : Prop where
  verified : g.api.Verified q (g.forges verify) lam
  original : prob (g.api.deployed q) (g.completed verify) =
    prob (g.api.labeledLaw q) (g.byteTest verify)
  uniform : prob (g.api.freshBytes q) (g.completed verify) =
    prob (g.api.experiment.environments q) (g.byteTest verify)
  fresh_bound : prob (g.api.freshBytes q) (g.completed verify) ≤ (2 : ℝ)^(-(lam - loss))
  deployed_bound : prob (g.api.deployed q) (g.completed verify) ≤ (2 : ℝ)^(-(lam - loss)) +
    |prob (g.api.labeledLaw q) (g.byteTest verify) -
      prob (g.api.experiment.environments q) (g.byteTest verify)|

theorem Inputs.full (hn : n = 512 ∨ n = 1024) (hp : FullExpansion.ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (d.game hp).api.HashCalls q) (verify : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob ((d.game hp).api.reference q) ((d.game hp).forges verify) ≤ (2 : ℝ)^(-lam)) :
    (d.game hp).Conclusion q verify lam (lossLimit n) := by
  let g := d.game hp
  have ha := (g.api.hashCalls_iff q).mp h
  obtain ⟨hv, hf, hb⟩ := g.full hn hX hc q hq ha verify lam hlam hideal
  obtain ⟨ho, hu⟩ := g.source_probabilities hX hc q ha verify
  exact ⟨hv, ho, hu, hf, hb⟩

theorem Inputs.full_512 (e : Inputs K R 512 X) (hp : FullExpansion.ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (e.game hp).api.HashCalls q) (verify : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : prob ((e.game hp).api.reference q) ((e.game hp).forges verify) ≤ (2 : ℝ)^(-lam)) :
    (e.game hp).Conclusion q verify lam (198/1000) :=
  e.full (Or.inl rfl) hp hX hc q hq h verify lam hlam hideal

theorem Inputs.full_1024 (e : Inputs K R 1024 X) (hp : FullExpansion.ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (e.game hp).api.HashCalls q) (verify : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : prob ((e.game hp).api.reference q) ((e.game hp).forges verify) ≤ (2 : ℝ)^(-lam)) :
    (e.game hp).Conclusion q verify lam (560/1000) :=
  e.full (Or.inr rfl) hp hX hc q hq h verify lam hlam hideal

end Forgery
end FalconQ64.Refine.FullRust
