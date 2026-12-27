/-
Final conditional forgery bounds. The ideal probability in the premise
contains no expanded key, selected sampler or machine implementation.
The conclusion includes the translated entry point and its byte test.
-/
import FalconQ64.Refine.IntegerGame
import FalconQ64.Refine.FullOracle
import FalconQ64.Refine.FullAverageCharged

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Forgery

open MeasureTheory
open FalconQ64.Spec.PathDist (prob dens)
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.FullExpansion (ExternalPrefix)
open FalconQ64.Math.FullQueryProcess (stopped)

variable {n : ℕ} {X : List ℕ → ℕ → ℕ} {K R : Type}

namespace Inputs

variable (d : Inputs K R n X) (hp : ExternalPrefix X)

def idealGame : Math.FullIdeal.Game K R n :=
  ⟨fun s => (d.key s).basis, d.adversary.policy, X⟩

noncomputable def prior : PMF (K × R) :=
  d.secrets.bind fun s => d.coins.map (Prod.mk s)

theorem prior_apply (s : K) (r : R) :
    d.prior (s, r) = d.secrets s * d.coins r := by
  classical
  rw [prior, PMF.bind_apply, tsum_eq_single s, PMF.map_apply, tsum_eq_single r]
  · simp
  · intro r' hr'
    simp [Ne.symm hr']
  · intro s' hs'
    rw [PMF.map_apply]
    have he : ∀ r', (s, r) ≠ (s', r') := fun _ h => hs' (Prod.mk.inj h).1.symm
    simp [he]

/-- The ideal side gives the same unconditional probability. -/
theorem reference_eq (q : ℕ) (h : (d.game hp).api.HashCalls q) (v : Verifier) :
    prob ((d.game hp).api.reference q) ((d.game hp).forges v) =
      d.idealGame.success d.prior q v :=
  (d.game hp).integer_reference q h v

/-- The normalization and pointwise equality refer only to the reached
ideal experiment. The forgery bound uses one average over the prior. -/
structure IntegerResult (d : Inputs K R n X) (hp : ExternalPrefix X) (q : ℕ) (v : Verifier)
    (lam loss : ℝ) : Prop where
  normalized : ∀ ω ∈ d.prior.support,
    ∑' ys, Math.FullIdeal.weight (d.idealGame.attempts ω) (d.idealGame.stop ω) q [] ys = 1
  history : ∀ ω ∈ d.prior.support, ∀ ys,
    stopped ((d.game hp).api.referenceTrace ω) ((d.game hp).api.stop ω) q [] ys =
      Math.FullIdeal.weight (d.idealGame.attempts ω) (d.idealGame.stop ω) q [] ys
  reference : prob ((d.game hp).api.reference q) ((d.game hp).forges v) =
    d.idealGame.success d.prior q v
  paper : (d.game hp).Paper q v lam loss

theorem integer (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (d.game hp).api.HashCalls q) (v : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : d.idealGame.success d.prior q v ≤ (2 : ℝ)^(-lam)) :
    d.IntegerResult hp q v lam (lossLimit n) :=
  ⟨(d.game hp).integer_total q h, (d.game hp).integer_history q h,
    d.reference_eq hp q h v, d.paper hn hp hX hc q hq h v lam hlam
      ((d.reference_eq hp q h v).trans_le hideal)⟩

theorem integer_512 (e : Inputs K R 512 X) (hp : ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (e.game hp).api.HashCalls q) (v : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : e.idealGame.success e.prior q v ≤ (2 : ℝ)^(-lam)) :
    e.IntegerResult hp q v lam (198/1000) :=
  e.integer hp (Or.inl rfl) hX hc q hq h v lam hlam hideal

theorem integer_1024 (e : Inputs K R 1024 X) (hp : ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (e.game hp).api.HashCalls q) (v : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : e.idealGame.success e.prior q v ≤ (2 : ℝ)^(-lam)) :
    e.IntegerResult hp q v lam (560/1000) :=
  e.integer hp (Or.inr rfl) hX hc q hq h v lam hlam hideal

end Inputs

namespace Oracle

variable (d : Oracle K R n X) (hp : ExternalPrefix X)

def idealGame : Math.FullIdeal.Game K R n :=
  ⟨fun s => (d.key s).basis, d.adversary.policy, X⟩

theorem prior_eq (ω : K × R) : (d.inputAt ω).prior = PMF.pure ω := by
  change (PMF.pure ω.1).bind (fun s => (PMF.pure ω.2).map (Prod.mk s)) = _
  rw [PMF.pure_bind, PMF.pure_map]

theorem ideal_eq_conditional (q : ℕ) (v : Verifier) (ω : K × R)
    (h : (d.gameAt hp ω).api.HashCalls q) :
    d.ideal hp q v ω = d.idealGame.conditional q v ω := by
  classical
  change prob (((d.inputAt ω).game hp).api.reference q)
    (((d.inputAt ω).game hp).forges v) = _
  rw [(d.inputAt ω).reference_eq hp q h v, d.prior_eq, Math.FullIdeal.Game.success,
    tsum_eq_single ω]
  · simp [dens]
    rfl
  · intro z he
    simp [dens, PMF.pure_apply, he]

variable [MeasurableSpace K] [MeasurableSpace R] (μ : Measure (K × R))

structure IntegerResult (d : Oracle K R n X) (hp : ExternalPrefix X) (q : ℕ)
    (μ : Measure (K × R)) (v : Verifier) (lam loss : ℝ) : Prop where
  normalized : ∀ᵐ ω ∂μ,
    ∑' ys, Math.FullIdeal.weight (d.idealGame.attempts ω) (d.idealGame.stop ω) q [] ys = 1
  history : ∀ᵐ ω ∂μ, ∀ ys,
    stopped ((d.gameAt hp ω).api.referenceTrace ω) ((d.gameAt hp ω).api.stop ω) q [] ys =
      Math.FullIdeal.weight (d.idealGame.attempts ω) (d.idealGame.stop ω) q [] ys
  reference : ∀ᵐ ω ∂μ, d.ideal hp q v ω = d.idealGame.conditional q v ω
  charged : d.Estimate hp q μ (Public.includeErrors (d.forges v)) ((2 : ℝ)^(-(lam - loss)))
  integrable : Integrable (d.idealGame.conditional q v) μ
  paper : d.Conclusion hp q μ v lam loss

variable [IsProbabilityMeasure μ]

theorem integer (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (hr : d.Regular) (h : ∀ᵐ ω ∂μ, (d.gameAt hp ω).api.HashCalls q) (v : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : (∫ ω, d.idealGame.conditional q v ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    d.IntegerResult hp q μ v lam (lossLimit n) := by
  have he : d.ideal hp q v =ᵐ[μ] d.idealGame.conditional q v :=
    h.mono fun ω hw => d.ideal_eq_conditional hp q v ω hw
  have hi : Integrable (d.ideal hp q v) μ := by
    obtain ⟨u, _⟩ := h.exists
    have hs : (d.gameAt hp u).MeasurableSecrets := ⟨hr.key, hr.seed⟩
    rw [← d.ideal_eq hp q u v]
    exact Math.FullMixture.integrable_probability
      (fun ω => ((d.gameAt hp u).api.fixedAt ω).reference q)
      _ (hs.events q μ v hr.actions).ideal
  have hI := (integral_congr_ae he).trans_le hideal
  have hw (ω : K × R) : ω ∈ (d.gameAt hp ω).world.support := by
    change ω ∈ (d.inputAt ω).prior.support
    rw [d.prior_eq]
    simp
  refine ⟨h.mono fun ω hω => (d.gameAt hp ω).integer_total q hω ω (hw ω),
    h.mono fun ω hω => (d.gameAt hp ω).integer_history q hω ω (hw ω), he,
    ?_, hi.congr he, d.paper hp q μ hn hX hc hq hr h v lam hlam hI⟩
  obtain ⟨u, _⟩ := h.exists
  have hs : (d.gameAt hp u).MeasurableSecrets := ⟨hr.key, hr.seed⟩
  have ha : ∀ᵐ ω ∂μ, ((d.gameAt hp u).api.fixedAt ω).HashCalls q :=
    h.mono fun ω hω => by rw [d.fixedAt_game hp u ω]; exact hω
  rw [← d.ideal_eq hp q u v] at hI
  exact d.estimate hp q _ μ u ((d.gameAt hp u).average_charged q μ hn hq hX hc ha
    v hs hr.actions lam hlam hI)

theorem integer_512 (e : Oracle K R 512 X) (hp : ExternalPrefix X)
    (μ : Measure (K × R)) [IsProbabilityMeasure μ]
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (hr : e.Regular) (h : ∀ᵐ ω ∂μ, (e.gameAt hp ω).api.HashCalls q) (v : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : (∫ ω, e.idealGame.conditional q v ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    e.IntegerResult hp q μ v lam (198/1000) :=
  e.integer hp μ (Or.inl rfl) hX hc q hq hr h v lam hlam hideal

theorem integer_1024 (e : Oracle K R 1024 X) (hp : ExternalPrefix X)
    (μ : Measure (K × R)) [IsProbabilityMeasure μ]
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (hr : e.Regular) (h : ∀ᵐ ω ∂μ, (e.gameAt hp ω).api.HashCalls q) (v : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : (∫ ω, e.idealGame.conditional q v ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    e.IntegerResult hp q μ v lam (560/1000) :=
  e.integer hp μ (Or.inr rfl) hX hc q hq hr h v lam hlam hideal

end Oracle
end FalconQ64.Refine.FullRust.Forgery
