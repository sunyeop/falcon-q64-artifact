/-
Specialize the integral forgery theorem to independent private and
public random tapes. Each observation is determined by some finite
prefix, whose length may depend on the particular execution.
-/
import FalconQ64.Refine.FullOracle
import FalconQ64.Math.FullMeasurableTape

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Forgery.Oracle

open MeasureTheory
open FalconQ64.Math.FullMeasurable (FiniteRead)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.FullExpansion (ExternalPrefix)
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)

variable {α β : Type} {n : ℕ} {X : List ℕ → ℕ → ℕ}
  (d : Oracle (ℕ → α) (ℕ → β) n X)

structure ReadsFinite (d : Oracle (ℕ → α) (ℕ → β) n X) : Prop where
  key : FiniteRead d.key
  seed : ∀ i, FiniteRead (fun s => d.seed s i)
  ask : ∀ pk ys, FiniteRead (fun r => d.adversary.ask pk r ys)
  stop : ∀ pk ys, FiniteRead (fun r => d.adversary.stop pk r ys)
  output : ∀ pk ys, FiniteRead (fun r => d.adversary.output pk r ys)

variable [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]

theorem regular_of_reads (hr : d.ReadsFinite) : d.Regular :=
  ⟨hr.key.fibers, fun i => (hr.seed i).fibers,
    fun pk ys => (hr.ask pk ys).fibers, fun pk ys => (hr.stop pk ys).fibers,
    fun pk ys => (hr.output pk ys).fibers⟩

/-- Each tape has its own law. The laws need not have finite support.
This product only separates key and caller coins. The randomness used
for the sampler in the transfer theorem is provided inside the game. -/
theorem product_tapes (hp : ExternalPrefix X) (q : ℕ)
    (μ : Measure (ℕ → α)) (ν : Measure (ℕ → β))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hn : n = 512 ∨ n = 1024) (hX : XofStreams X) (hc : ClearOk)
    (hq : q ≤ 2^64) (hr : d.ReadsFinite)
    (h : ∀ᵐ ω ∂(μ.prod ν), (d.gameAt hp ω).api.HashCalls q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : (∫ ω, d.ideal hp q verify ω ∂(μ.prod ν)) ≤ (2 : ℝ)^(-lam)) :
    d.Conclusion hp q (μ.prod ν) verify lam (lossLimit n) :=
  d.paper hp q (μ.prod ν) hn hX hc hq (d.regular_of_reads hr) h verify lam hlam hideal

end FalconQ64.Refine.FullRust.Forgery.Oracle
