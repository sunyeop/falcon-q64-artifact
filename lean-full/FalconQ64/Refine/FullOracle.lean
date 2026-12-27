/-
Public forgery with arbitrary measurable random tapes. A fixed
environment consists of the private draw and the adversary's coins.
The outer law can be a product of two nonatomic probability measures.
Only the chosen key, each individual seed and each public action need
measurable fibers. Conditional success probabilities are derived.
-/
import FalconQ64.Refine.FullPaper
import FalconQ64.Refine.FullMeasurableKey

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Forgery

open Aeneas Aeneas.Std
open MeasureTheory
open FalconQ64.Spec.KeyDomain (logn encodePublic publicKey)
open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.FullMeasurable (Fibers)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Math.FullRetry (failedHistory)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Refine.FullExpansion (ExternalPrefix)

/-- The secret source and the adversary's random tape may be uncountable.
Each action only observes the public key, the tape and past replies. -/
structure Oracle (K R : Type) (n : ℕ) (X : List ℕ → ℕ → ℕ) where
  key : K → KeyInput n X
  seed : K → ℕ → Std.Array Std.U8 40#usize
  adversary : Adversary R

namespace Oracle

variable {K R : Type} {n : ℕ} {X : List ℕ → ℕ → ℕ}
  (d : Oracle K R n X) (hp : ExternalPrefix X)

noncomputable def inputAt (ω : K × R) : Inputs K R n X :=
  ⟨PMF.pure ω.1, PMF.pure ω.2, d.key, d.seed, d.adversary⟩

noncomputable def gameAt (ω : K × R) : Game K R n :=
  (d.inputAt ω).game hp

def pk (s : K) : List ℕ :=
  encodePublic (logn n) (List.ofFn (publicKey n (d.key s).f (d.key s).g))

def forges (verify : Verifier) : Set ((K × R) × List Reply) :=
  {x | d.adversary.Wins (d.pk x.1.1) x.1.2 verify x.2}

def completed (verify : Verifier) : Set (Option ((K × R) × List Reply)) :=
  {x | ∃ y ∈ d.forges verify, x = some y}

/-- A degenerate PMF fixes both kinds of coins and the returned game
has no dependence on an auxiliary initial draw. -/
theorem fixedAt_game (u ω : K × R) :
    (d.gameAt hp u).api.fixedAt ω = (d.gameAt hp ω).api := by
  have hw : (d.gameAt hp ω).world = PMF.pure ω := by
    change (PMF.pure ω.1).bind (fun s => (PMF.pure ω.2).map (Prod.mk s)) = _
    rw [PMF.pure_bind, PMF.pure_map]
  unfold Game.api
  rw [hw]
  rfl

variable (q : ℕ)

/-- The sole ideal security premise is on the integral of this function. -/
noncomputable def ideal (verify : Verifier) (ω : K × R) : ℝ :=
  prob ((d.gameAt hp ω).api.reference q) (d.forges verify)

variable (E : Set (Option ((K × R) × List Reply)))

noncomputable def fresh (ω : K × R) : ℝ :=
  prob ((d.gameAt hp ω).api.freshBytes q) E

noncomputable def deployed (ω : K × R) : ℝ :=
  prob ((d.gameAt hp ω).api.deployed q) E

noncomputable def test (label : Bool) (ω : K × R) : ℝ :=
  let a := (d.gameAt hp ω).api
  prob (if label then a.labeledLaw q else a.experiment.environments q)
    (a.byteObservation ⁻¹' E)

theorem ideal_eq (u : K × R) (verify : Verifier) :
    (d.gameAt hp u).api.idealAt q ((d.gameAt hp u).forges verify) = d.ideal hp q verify := by
  funext ω
  rw [Public.idealAt, d.fixedAt_game hp u ω]
  rfl

theorem fresh_eq (u : K × R) :
    (d.gameAt hp u).api.freshAt q E = d.fresh hp q E := by
  funext ω
  rw [Public.freshAt, d.fixedAt_game hp u ω]
  rfl

theorem deployed_eq (u : K × R) :
    (d.gameAt hp u).api.originalAt q E = d.deployed hp q E := by
  funext ω
  rw [Public.originalAt, d.fixedAt_game hp u ω]
  rfl

theorem test_eq (u : K × R) (label : Bool) :
    (d.gameAt hp u).api.testAt q label E = d.test hp q E label := by
  funext ω
  rw [Public.testAt, d.fixedAt_game hp u ω]
  rfl

variable [MeasurableSpace K] [MeasurableSpace R] (μ : Measure (K × R))

structure Regular (d : Oracle K R n X) : Prop where
  key : Fibers d.key
  seed : ∀ i, Fibers (fun s => d.seed s i)
  actions : d.adversary.MeasurableActions

/-- The absolute difference is over the joint experiment. It has
probability units and is specific to the event E. -/
noncomputable def gap : ℝ :=
  |(∫ ω, d.test hp q E true ω ∂μ) - ∫ ω, d.test hp q E false ω ∂μ|


structure Estimate (d : Oracle K R n X) (hp : ExternalPrefix X) (q : ℕ)
    (μ : Measure (K × R)) (E : Set (Option ((K × R) × List Reply))) (b : ℝ) : Prop where
  integrable : Integrable (d.fresh hp q E) μ ∧ Integrable (d.deployed hp q E) μ
  fresh : (∫ ω, d.fresh hp q E ω ∂μ) ≤ b
  deployed : (∫ ω, d.deployed hp q E ω ∂μ) ≤ b + d.gap hp q E μ

theorem estimate (u : K × R) {b : ℝ} (h : (d.gameAt hp u).api.AverageEstimate q μ E b) :
    d.Estimate hp q μ E b := by
  obtain ⟨hi,hf,ho⟩ := h
  rw [Public.testGap, d.test_eq hp q E u true, d.test_eq hp q E u false] at ho
  rw [d.fresh_eq hp q E u, d.deployed_eq hp q E u] at hi
  rw [d.fresh_eq hp q E u] at hf
  rw [d.deployed_eq hp q E u] at ho
  exact ⟨hi,hf,ho⟩

/-- The exact extracted code and the three event estimates with a
common outer probability space. The fault event is a separate outcome
from an ordinary call that returns failure after the retry cap. -/
structure Conclusion (d : Oracle K R n X) (hp : ExternalPrefix X) (q : ℕ)
    (μ : Measure (K × R)) (verify : Verifier) (lam loss : ℝ) : Prop where
  implementation : ∀ ω, (d.gameAt hp ω).Implementation
  calls : ∀ᵐ ω ∂μ, ∀ obs, (d.gameAt hp ω).api.ByteLive q ω obs →
    (d.gameAt hp ω).api.ByteCall ω obs
  completed : d.Estimate hp q μ (d.completed verify) ((2 : ℝ)^(-(lam - loss)))
  failure : d.Estimate hp q μ
    (Public.includeErrors {x | failedHistory x.2}) ((q : ℝ) * (1 / 2^868))
  fault : d.Estimate hp q μ {none}
    ((2 : ℝ)^(-(if n = 512 then 8146199/100 else 3940599/100 : ℝ)))

variable [IsProbabilityMeasure μ]

theorem paper (hn : n = 512 ∨ n = 1024) (hX : XofStreams X) (hc : ClearOk)
    (hq : q ≤ 2^64) (hr : d.Regular) (h : ∀ᵐ ω ∂μ, (d.gameAt hp ω).api.HashCalls q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : (∫ ω, d.ideal hp q verify ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    d.Conclusion hp q μ verify lam (lossLimit n) := by
  obtain ⟨u,_⟩ := h.exists
  have hs : (d.gameAt hp u).MeasurableSecrets := ⟨hr.key, hr.seed⟩
  have ha : ∀ᵐ ω ∂μ, ((d.gameAt hp u).api.fixedAt ω).HashCalls q :=
    h.mono fun ω hh => by rw [d.fixedAt_game hp u ω]; exact hh
  rw [← d.ideal_eq hp q u verify] at hideal
  have hv := (d.gameAt hp u).average q μ hn hq hX hc ha verify
    (hs.events q μ verify hr.actions) lam hlam hideal
  refine ⟨fun ω => (d.inputAt ω).implementation hp, ?_,
    d.estimate hp q _ μ u hv.completed, d.estimate hp q _ μ u hv.failure,
    d.estimate hp q _ μ u hv.fault⟩
  exact hv.calls.mono fun ω hh => by rw [d.fixedAt_game hp u ω] at hh; exact hh

theorem paper_512 (d : Oracle K R 512 X) (hp : ExternalPrefix X)
    (q : ℕ) (μ : Measure (K × R)) [IsProbabilityMeasure μ]
    (hX : XofStreams X) (hc : ClearOk) (hq : q ≤ 2^64)
    (hr : d.Regular) (h : ∀ᵐ ω ∂μ, (d.gameAt hp ω).api.HashCalls q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : (∫ ω, d.ideal hp q verify ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    d.Conclusion hp q μ verify lam (198/1000) :=
  d.paper hp q μ (Or.inl rfl) hX hc hq hr h verify lam hlam hideal

theorem paper_1024 (d : Oracle K R 1024 X) (hp : ExternalPrefix X)
    (q : ℕ) (μ : Measure (K × R)) [IsProbabilityMeasure μ]
    (hX : XofStreams X) (hc : ClearOk) (hq : q ≤ 2^64)
    (hr : d.Regular) (h : ∀ᵐ ω ∂μ, (d.gameAt hp ω).api.HashCalls q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : (∫ ω, d.ideal hp q verify ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    d.Conclusion hp q μ verify lam (560/1000) :=
  d.paper hp q μ (Or.inr rfl) hX hc hq hr h verify lam hlam hideal

end Oracle
end FalconQ64.Refine.FullRust.Forgery
