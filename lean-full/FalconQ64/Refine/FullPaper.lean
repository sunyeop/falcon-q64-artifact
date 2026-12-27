/-
Full-paper entry points. In each extraction profile, this module uses
the numerical statements about the same record returned by preparation,
the selected leaf implementation and the original signing entry point.
-/
import FalconQ64.Refine.FullPreparation
import FalconQ64.Refine.FullLeafProfile
import FalconQ64.Refine.ByteHybridGame
import FalconQ64.Refine.FullAverageGame

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Forgery

open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Spec.DirectSigner (directCodeTables XofStreams ClearOk)
open FalconQ64.Math.FullExpansion.Factor (Certificate)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.FullExpansion (ExternalPrefix Preparation)

variable {K R : Type} {n : ℕ} {X : List ℕ → ℕ → ℕ}

/-- Common implementation results, independent of any security parameter
or assumption on the probability of forgery. -/
structure Game.Implementation (g : Game K R n) : Prop where
  expansion : Preparation g.X
  leaves : LeafProfile
  keys : ∀ ω, KeyGuarantee (g.api.input ω) (g.api.experiment.key ω)
  factors : ∀ ω,
    let x := g.api.input ω
    Certificate directCodeTables (g.api.experiment.key ω).mathKey.t x.f x.g x.F x.G

theorem Inputs.implementation (d : Inputs K R n X) (hp : ExternalPrefix X) :
    (d.game hp).Implementation :=
  ⟨hp.preparation, leaf_profile, (d.game hp).api.key_guarantee,
    fun ω => (hp.install_with_factors (d.key ω.1)).2⟩

/-- Complete guarantee for a probability mass function of keys and
caller coins. The baseline includes the exact probabilities of the
byte test, the original Rust call and the fresh-byte experiment.
The hybrid conclusions supply the per-query source comparison. -/
structure Game.Paper (g : Game K R n) (q : ℕ) (verify : Verifier)
    (lam loss : ℝ) : Prop where
  implementation : g.Implementation
  security : g.HybridConclusion q verify lam loss

theorem Inputs.paper (d : Inputs K R n X) (hn : n = 512 ∨ n = 1024)
    (hp : ExternalPrefix X) (hX : XofStreams X) (hc : ClearOk)
    (q : ℕ) (hq : q ≤ 2^64) (h : (d.game hp).api.HashCalls q) (verify : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob ((d.game hp).api.reference q) ((d.game hp).forges verify) ≤ (2 : ℝ)^(-lam)) :
    (d.game hp).Paper q verify lam (lossLimit n) :=
  ⟨d.implementation hp, d.full_hybrid hn hp hX hc q hq h verify lam hlam hideal⟩

theorem Inputs.paper_512 (d : Inputs K R 512 X) (hp : ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (d.game hp).api.HashCalls q) (verify : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : prob ((d.game hp).api.reference q) ((d.game hp).forges verify) ≤ (2 : ℝ)^(-lam)) :
    (d.game hp).Paper q verify lam (198/1000) :=
  d.paper (Or.inl rfl) hp hX hc q hq h verify lam hlam hideal

theorem Inputs.paper_1024 (d : Inputs K R 1024 X) (hp : ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (d.game hp).api.HashCalls q) (verify : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : prob ((d.game hp).api.reference q) ((d.game hp).forges verify) ≤ (2 : ℝ)^(-lam)) :
    (d.game hp).Paper q verify lam (560/1000) :=
  d.paper (Or.inr rfl) hp hX hc q hq h verify lam hlam hideal

end FalconQ64.Refine.FullRust.Forgery
