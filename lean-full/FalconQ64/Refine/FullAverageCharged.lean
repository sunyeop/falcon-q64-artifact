/-
Charge every missing execution history to the adversary, even on
general probability spaces. This gives a separate bound for a more
conservative success test than the ordinary completed forgery event.
-/
import FalconQ64.Refine.FullMeasurableKey

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Forgery.Game

open Aeneas Aeneas.Std
open MeasureTheory
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Math.FullMixture (integrable_probability)

variable {n : ℕ} {K R : Type} [MeasurableSpace K] [MeasurableSpace R]

theorem MeasurableSecrets.charged {g : Game K R n} (hk : g.MeasurableSecrets)
    (q : ℕ) (μ : Measure (K × R)) (v : Verifier) (h : g.adversary.MeasurableActions) :
    g.api.MeasurableEvent q μ (Public.includeErrors (g.forges v)) := by
  let _ : Countable Query := query_countable
  let _ : Countable (KeyInput n g.X) := input_countable
  let _ : Countable (Std.Array Std.U8 40#usize) := seed_countable
  refine (hk.actions h).event q μ _ ?_
  rintro (_ | ys)
  · simp [Public.includeErrors]
  · change MeasurableSet {ω : K × R | some (ω, ys) ∈ Public.includeErrors (g.forges v)}
    have he (ω : K × R) : some (ω, ys) ∈ Public.includeErrors (g.forges v) ↔
        (ω, ys) ∈ g.forges v :=
      ⟨fun h => h _ rfl, fun h z hz => Option.some.inj hz ▸ h⟩
    simp_rw [he]
    exact hk.forges_sections v h ys

theorem average_charged (g : Game K R n) (q : ℕ) (μ : Measure (K × R)) [IsProbabilityMeasure μ]
    (hn : n = 512 ∨ n = 1024) (hq : q ≤ 2^64) (hX : XofStreams g.X) (hc : ClearOk)
    (h : ∀ᵐ ω ∂μ, (g.api.fixedAt ω).HashCalls q)
    (v : Verifier) (hk : g.MeasurableSecrets) (ha : g.adversary.MeasurableActions)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : (∫ ω, g.api.idealAt q (g.forges v) ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    g.api.AverageEstimate q μ (Public.includeErrors (g.forges v))
      ((2 : ℝ)^(-(lam - lossLimit n))) := by
  have hm := hk.charged q μ v ha
  obtain ⟨hi, hf, ho⟩ := g.api.average_original q μ hn hq hX hc h (g.forges v)
    (Public.includeErrors (g.forges v)) (Set.Subset.refl _)
    (hk.events q μ v ha).ideal hm.fresh hm.original lam hlam hideal
  exact ⟨⟨integrable_probability (fun ω => (g.api.fixedAt ω).freshBytes q) _ hm.fresh,
    hi⟩, hf, ho⟩

end FalconQ64.Refine.FullRust.Forgery.Game
