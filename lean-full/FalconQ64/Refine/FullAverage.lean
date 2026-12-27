/-
Transfer of the actual per-environment public observations, integrated
over a common probability law, including a nonatomic law. We require
measurability of the conditional event probabilities and assume the
ideal bound only for their overall average.
-/
import FalconQ64.Refine.FullEnvironment

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open MeasureTheory
open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Math.FullMixture (integrable_probability)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)

variable {Ω : Type} {n : ℕ} (p : Public Ω n) (q : ℕ)

noncomputable def idealAt (F : Set (Ω × List Reply)) (ω : Ω) : ℝ :=
  prob ((p.fixedAt ω).reference q) F

noncomputable def freshAt (E : Set (Option (Ω × List Reply))) (ω : Ω) : ℝ :=
  prob ((p.fixedAt ω).freshBytes q) E

noncomputable def originalAt (E : Set (Option (Ω × List Reply))) (ω : Ω) : ℝ :=
  prob ((p.fixedAt ω).deployed q) E

/-- Evaluate the same byte test with either the labeled or the independent
tape law. Neither the input nor the request rule depends on the source. -/
noncomputable def testAt (labeled : Bool) (E : Set (Option (Ω × List Reply))) (ω : Ω) : ℝ :=
  let a := p.fixedAt ω
  prob (if labeled then a.labeledLaw q else a.experiment.environments q)
    (a.byteObservation ⁻¹' E)

theorem freshAt_eq (E : Set (Option (Ω × List Reply))) :
    p.freshAt q E = p.testAt q false E := by
  funext ω
  exact Math.FullRegular.prob_map _ _ _

theorem originalAt_eq (hX : XofStreams p.X) (hc : ClearOk) (ω : Ω)
    (h : (p.fixedAt ω).HashCalls q) (E : Set (Option (Ω × List Reply))) :
    p.originalAt q E ω = p.testAt q true E ω := by
  let a := p.fixedAt ω
  change prob (a.deployed q) E = _
  rw [a.deployed_byteLaw hX hc q ((a.hashCalls_iff q).mp h), Math.FullRegular.prob_map]
  rfl

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- This is a difference of averages for the common distinguishing test.
The absolute value is taken after averaging over the shared environment. -/
noncomputable def testGap (E : Set (Option (Ω × List Reply))) : ℝ :=
  |(∫ ω, p.testAt q true E ω ∂μ) - ∫ ω, p.testAt q false E ω ∂μ|

omit [IsProbabilityMeasure μ] in
theorem gap_eq (hX : XofStreams p.X) (hc : ClearOk)
    (h : ∀ᵐ ω ∂μ, (p.fixedAt ω).HashCalls q) (E : Set (Option (Ω × List Reply))) :
    p.testGap q μ E =
      |(∫ ω, p.originalAt q E ω ∂μ) - ∫ ω, p.freshAt q E ω ∂μ| := by
  have he : p.originalAt q E =ᵐ[μ] p.testAt q true E :=
    h.mono fun ω hω => p.originalAt_eq q hX hc ω hω E
  rw [integral_congr_ae he, p.freshAt_eq q E]
  rfl

/-- A request rule may have an arbitrary common source of coins,
including an infinite sequence of independent random bits. -/
theorem average_fresh (hn : n = 512 ∨ n = 1024) (hq : q ≤ 2^64)
    (h : ∀ᵐ ω ∂μ, (p.fixedAt ω).HashCalls q)
    (F : Set (Ω × List Reply)) (E : Set (Option (Ω × List Reply))) (hE : E ⊆ includeErrors F)
    (hi : AEMeasurable (p.idealAt q F) μ) (hf : AEMeasurable (p.freshAt q E) μ)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : (∫ ω, p.idealAt q F ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    (∫ ω, p.freshAt q E ω ∂μ) ≤ (2 : ℝ)^(-(lam - lossLimit n)) :=
  (p.pair_transfer hn q hq F E hE lam hlam).average h
    (integrable_probability (fun ω => (p.fixedAt ω).reference q) F hi)
    (integrable_probability (fun ω => (p.fixedAt ω).freshBytes q) E hf) hideal

/-- The event probability in the deployed Rust implementation differs
by at most the advantage of the very same test on its byte inputs. -/
theorem average_original (hn : n = 512 ∨ n = 1024) (hq : q ≤ 2^64)
    (hX : XofStreams p.X) (hc : ClearOk) (h : ∀ᵐ ω ∂μ, (p.fixedAt ω).HashCalls q)
    (F : Set (Ω × List Reply)) (E : Set (Option (Ω × List Reply))) (hE : E ⊆ includeErrors F)
    (hi : AEMeasurable (p.idealAt q F) μ) (hf : AEMeasurable (p.freshAt q E) μ)
    (ho : AEMeasurable (p.originalAt q E) μ)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : (∫ ω, p.idealAt q F ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    Integrable (p.originalAt q E) μ ∧
    (∫ ω, p.freshAt q E ω ∂μ) ≤ (2 : ℝ)^(-(lam - lossLimit n)) ∧
    (∫ ω, p.originalAt q E ω ∂μ) ≤ (2 : ℝ)^(-(lam - lossLimit n)) + p.testGap q μ E := by
  have hb := p.average_fresh q μ hn hq h F E hE hi hf lam hlam hideal
  refine ⟨integrable_probability (fun ω => (p.fixedAt ω).deployed q) E ho, hb, ?_⟩
  rw [p.gap_eq q μ hX hc h E]
  linarith only [hb, le_abs_self ((∫ ω, p.originalAt q E ω ∂μ) - ∫ ω, p.freshAt q E ω ∂μ)]

end FalconQ64.Refine.FullRust.Public
