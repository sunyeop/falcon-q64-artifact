/-
Conditional probabilities given a private environment and adversary
coins. The total probability is their integral with respect to a
common probability law. In particular, random coins may be nonatomic.
-/
import FalconQ64.Refine.FullAverage

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open MeasureTheory
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.FullMixture (integrable_probability)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Math.FullRetry (failedHistory)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ}

namespace Public

/-- Only the scalar conditional probabilities need to be measurable. -/
structure MeasurableEvent (p : Public Ω n) (q : ℕ) (μ : Measure Ω)
    (E : Set (Option (Ω × List Reply))) : Prop where
  fresh : AEMeasurable (p.freshAt q E) μ
  original : AEMeasurable (p.originalAt q E) μ

structure AverageEstimate (p : Public Ω n) (q : ℕ) (μ : Measure Ω)
    (E : Set (Option (Ω × List Reply))) (bound : ℝ) : Prop where
  integrable : Integrable (p.freshAt q E) μ ∧ Integrable (p.originalAt q E) μ
  fresh : (∫ ω, p.freshAt q E ω ∂μ) ≤ bound
  deployed : (∫ ω, p.originalAt q E ω ∂μ) ≤ bound + p.testGap q μ E

variable (p : Public Ω n) (q : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem average_estimate (hX : XofStreams p.X) (hc : ClearOk)
    (h : ∀ᵐ ω ∂μ, (p.fixedAt ω).HashCalls q)
    (E : Set (Option (Ω × List Reply))) (b : ℝ)
    (hm : p.MeasurableEvent q μ E)
    (hs : ∀ ω, (p.fixedAt ω).OnByteCalls q → p.freshAt q E ω ≤ b) :
    p.AverageEstimate q μ E b := by
  have hf := integrable_probability (fun ω => (p.fixedAt ω).freshBytes q) E hm.fresh
  have hi : (∫ ω, p.freshAt q E ω ∂μ) ≤ b := by
    have hu : p.freshAt q E ≤ᵐ[μ] (fun _ => b) :=
      h.mono fun ω hω => hs ω (((p.fixedAt ω).hashCalls_iff q).mp hω)
    simpa [freshAt] using integral_mono_ae hf (integrable_const b) hu
  refine ⟨⟨hf, integrable_probability (fun ω => (p.fixedAt ω).deployed q) E hm.original⟩, hi, ?_⟩
  rw [p.gap_eq q μ hX hc h E]
  linarith only [hi, le_abs_self ((∫ ω, p.originalAt q E ω ∂μ) - ∫ ω, p.freshAt q E ω ∂μ)]

end Public

namespace Forgery

variable {K R : Type} [MeasurableSpace K] [MeasurableSpace R]

/-- The initial seed and coins are fixed inside each conditional probability.
For the usual independent setup choose the product of the private law and
the adversary's coin law as μ. -/
structure Game.Events (g : Game K R n) (q : ℕ) (μ : Measure (K × R))
    (verify : Verifier) : Prop where
  ideal : AEMeasurable (g.api.idealAt q (g.forges verify)) μ
  completed : g.api.MeasurableEvent q μ (g.completed verify)
  failure : g.api.MeasurableEvent q μ (Public.includeErrors {x | failedHistory x.2})
  fault : g.api.MeasurableEvent q μ {none}

/-- The conditional laws retain the pointwise key and execution
guarantees. The probability bounds apply after integration. -/
structure Game.AverageConclusion (g : Game K R n) (q : ℕ) (μ : Measure (K × R))
    (verify : Verifier) (lam loss : ℝ) : Prop where
  keys : ∀ ω, KeyGuarantee (g.api.input ω) (g.api.experiment.key ω)
  calls : ∀ᵐ ω ∂μ, ∀ obs, (g.api.fixedAt ω).ByteLive q ω obs →
    (g.api.fixedAt ω).ByteCall ω obs
  completed : g.api.AverageEstimate q μ (g.completed verify) ((2 : ℝ)^(-(lam - loss)))
  failure : g.api.AverageEstimate q μ
    (Public.includeErrors {x | failedHistory x.2}) ((q : ℝ) * (1 / 2^868))
  fault : g.api.AverageEstimate q μ {none}
    ((2 : ℝ)^(-(if n = 512 then 8146199/100 else 3940599/100 : ℝ)))

variable (g : Game K R n) (q : ℕ) (μ : Measure (K × R)) [IsProbabilityMeasure μ]

theorem Game.average (hn : n = 512 ∨ n = 1024) (hq : q ≤ 2^64)
    (hX : XofStreams g.X) (hc : ClearOk)
    (h : ∀ᵐ ω ∂μ, (g.api.fixedAt ω).HashCalls q)
    (verify : Verifier) (hm : g.Events q μ verify)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : (∫ ω, g.api.idealAt q (g.forges verify) ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    g.AverageConclusion q μ verify lam (lossLimit n) := by
  let p := g.api
  have hE : g.completed verify ⊆ Public.includeErrors (g.forges verify) := by
    rintro _ ⟨x, hx, rfl⟩ z hz
    exact Option.some.inj hz ▸ hx
  obtain ⟨hi, hf, ho⟩ := p.average_original q μ hn hq hX hc h _ _ hE hm.ideal
    hm.completed.fresh hm.completed.original lam hlam hideal
  refine ⟨p.key_guarantee, ?_, ⟨⟨?_, hi⟩, hf, ho⟩, ?_, ?_⟩
  · exact h.mono fun ω hω obs hl => (p.fixedAt ω).byte_call hX hc q
      (((p.fixedAt ω).hashCalls_iff q).mp hω) ω obs hl
  · exact integrable_probability (fun ω => (p.fixedAt ω).freshBytes q) _ hm.completed.fresh
  · exact p.average_estimate q μ hX hc h _ _ hm.failure
      (fun ω hω => ((p.fixedAt ω).freshBytes_failures_on_calls q hω).1)
  · exact p.average_estimate q μ hX hc h _ _ hm.fault
      (fun ω hω => (p.fixedAt ω).freshBytes_fault_window q hq hω)

variable {X : List ℕ → ℕ → ℕ}

theorem Inputs.average_512 (d : Inputs K R 512 X) (hp : FullExpansion.ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (hq : q ≤ 2^64)
    (h : ∀ᵐ ω ∂μ, ((d.game hp).api.fixedAt ω).HashCalls q)
    (verify : Verifier) (hm : (d.game hp).Events q μ verify)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : (∫ ω, (d.game hp).api.idealAt q ((d.game hp).forges verify) ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    (d.game hp).AverageConclusion q μ verify lam (198/1000) :=
  (d.game hp).average q μ (Or.inl rfl) hq hX hc h verify hm lam hlam hideal

theorem Inputs.average_1024 (d : Inputs K R 1024 X) (hp : FullExpansion.ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (hq : q ≤ 2^64)
    (h : ∀ᵐ ω ∂μ, ((d.game hp).api.fixedAt ω).HashCalls q)
    (verify : Verifier) (hm : (d.game hp).Events q μ verify)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : (∫ ω, (d.game hp).api.idealAt q ((d.game hp).forges verify) ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    (d.game hp).AverageConclusion q μ verify lam (560/1000) :=
  (d.game hp).average q μ (Or.inr rfl) hq hX hc h verify hm lam hlam hideal

end Forgery
end FalconQ64.Refine.FullRust
