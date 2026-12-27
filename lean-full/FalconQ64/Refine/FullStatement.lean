/-
Theorem 5 for both degrees and either sampler. The same verifier and the same
distribution of keys and adversary randomness enter the ideal and Rust games.
`Inputs` uses probability mass functions and `Oracle` allows general measures.

Start with `theorem5_reached_512` or `theorem5_reached_1024`. The `uniform`
field bounds forgery with fresh attempt bytes. The `original` field charges
the additional distinguishing advantage of the deployed byte source.
-/
import FalconQ64.Math.FullIdealOutput
import FalconQ64.Refine.FullSingleRequest
import FalconQ64.Refine.FullLevels
import FalconQ64.Refine.FullVerify
import FalconQ64.Refine.IntegerPaper

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open MeasureTheory
open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.FullExpansion (ExternalPrefix)

variable {n : ℕ} {X : List ℕ → ℕ → ℕ} {K R : Type}

/-- One public polynomial works for all salt and target choices, even
when the history is outside the finite machine range. -/
structure IdealKey (x : KeyInput n X) : Prop where
  equations : ∃ h, x.basis.PublicEquations h
  coset : ∀ c zs, ∃ u v : Spec.KeyDomain.Poly n, x.basis.candidate c zs =
    (Math.GateEvents.cPoly c + (Spec.KeyDomain.negMul u x.g + Spec.KeyDomain.negMul v x.G),
      -(Spec.KeyDomain.negMul u x.f + Spec.KeyDomain.negMul v x.F))

theorem KeyInput.ideal_key (x : KeyInput n X) : IdealKey x :=
  ⟨x.basis.public_equations x.conditions x.unit, x.basis.coset x.conditions⟩

/-- The hash test at the next request after a history supported by the
ideal or fresh-byte signer. Termination must hold at every possible salt
for this request. `ByteLive` also checks the budget and stopping rule. -/
def Forgery.Game.ReachedTests (g : Forgery.Game K R n) (q : ℕ) : Prop :=
  ∀ ω ys, g.api.ByteLive q ω ys →
    (g.key ω.1).HashFor (g.adversary.ask (g.pk ω.1) ω.2 ys)

namespace Forgery.Inputs

/-- The public PMF formulation. The two event probabilities below use
the same definition of a completed forgery. The implementation field
also contains the conservative bound charging all execution errors.
-/
structure Theorem5 (d : Inputs K R n X) (hp : ExternalPrefix X) (q : ℕ)
    (v : Verifier) (lam loss : ℝ) : Prop where
  ideal_keys : ∀ s, IdealKey (d.key s)
  signed : ∀ s, (d.key s).SignedOutputs
  levels : ∀ s,
    let x := d.key s
    let k := install hp.refines x
    FullExpansion.Levels k.runtimeKey k.mathKey.t x.f x.g x.F x.G
  calls : ∀ ω ys, (d.game hp).api.ByteLive q ω ys → (d.game hp).api.ByteCall ω ys
  signatures : ∀ ω, (d.game hp).VerifiedSignatures q ω
  replies : ∀ ω, ∃ h, (d.game hp).PublicReplies q ω h
  implementation : d.IntegerResult hp q v lam loss
  uniform : prob ((d.game hp).api.freshBytes q) ((d.game hp).completed v) ≤
    (2 : ℝ)^(-(lam - loss))
  original : prob ((d.game hp).api.deployed q) ((d.game hp).completed v) ≤
    (2 : ℝ)^(-(lam - loss)) + (d.game hp).api.byteAdvantage q ((d.game hp).completed v)

/-- Conditional forgery bound with hash assumptions only at reached requests.
The budget `q` counts signing queries. Each completed call reveals its retry
count, even when the reply is a failure. -/
theorem theorem5_reached (d : Inputs K R n X) (hn : n = 512 ∨ n = 1024)
    (hp : ExternalPrefix X) (hX : XofStreams X) (hc : ClearOk)
    (q : ℕ) (hq : q ≤ 2^64) (h : (d.game hp).ReachedTests q)
    (v : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : d.idealGame.success d.prior q v ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q v lam (lossLimit n) := by
  have hcalls := ((d.game hp).hash_calls_iff q).mpr h
  have hI := d.integer hp hn hX hc q hq hcalls v lam hlam hideal
  exact ⟨fun s => (d.key s).ideal_key, fun s => (d.key s).signed_outputs hp hX hc,
    fun s => hp.install_levels (d.key s),
    fun ω ys hl => (d.game hp).proposition3 hX hc ω ys (h ω ys hl),
    (d.game hp).verified_signatures hX hc q hcalls,
    (d.game hp).public_replies hX hc q hcalls, hI,
    hI.paper.security.base.fresh_bound, hI.paper.security.base.deployed_bound⟩

/-- Falcon-512 with fresh bytes loses at most 0.198 bits for an ideal exponent in `[0, 128]`. -/
theorem theorem5_reached_512 (d : Inputs K R 512 X) (hp : ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (d.game hp).ReachedTests q)
    (v : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : d.idealGame.success d.prior q v ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q v lam (198/1000) :=
  d.theorem5_reached (Or.inl rfl) hp hX hc q hq h v lam hlam hideal

/-- Falcon-1024 with fresh bytes loses at most 0.560 bits for an ideal exponent in `[0, 256]`. -/
theorem theorem5_reached_1024 (d : Inputs K R 1024 X) (hp : ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (d.game hp).ReachedTests q)
    (v : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : d.idealGame.success d.prior q v ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q v lam (560/1000) :=
  d.theorem5_reached (Or.inr rfl) hp hX hc q hq h v lam hlam hideal

/-- A sufficient condition is to check the hash assumptions for all valid requests. -/
theorem theorem5 (d : Inputs K R n X) (hn : n = 512 ∨ n = 1024)
    (hp : ExternalPrefix X) (hX : XofStreams X) (hc : ClearOk)
    (q : ℕ) (hq : q ≤ 2^64) (h : ∀ s ∈ d.secrets.support, (d.key s).AllQueries)
    (v : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : d.idealGame.success d.prior q v ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q v lam (lossLimit n) := by
  have ht := ((d.game hp).hash_calls_iff q).mp ((d.game hp).hash_calls q h)
  exact d.theorem5_reached hn hp hX hc q hq ht v lam hlam hideal

theorem theorem5_512 (d : Inputs K R 512 X) (hp : ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : ∀ s ∈ d.secrets.support, (d.key s).AllQueries)
    (v : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : d.idealGame.success d.prior q v ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q v lam (198/1000) :=
  d.theorem5 (Or.inl rfl) hp hX hc q hq h v lam hlam hideal

theorem theorem5_1024 (d : Inputs K R 1024 X) (hp : ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : ∀ s ∈ d.secrets.support, (d.key s).AllQueries)
    (v : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : d.idealGame.success d.prior q v ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q v lam (560/1000) :=
  d.theorem5 (Or.inr rfl) hp hX hc q hq h v lam hlam hideal

/-- Specialize the common predicate to the public format and signing gates. -/
theorem theorem5_public (d : Inputs K R n X) (hn : n = 512 ∨ n = 1024)
    (hp : ExternalPrefix X) (hX : XofStreams X) (hc : ClearOk)
    (q : ℕ) (hq : q ≤ 2^64) (h : (d.game hp).ReachedTests q)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : d.idealGame.success d.prior q (Math.FullPublicSignature.verify n X) ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q (Math.FullPublicSignature.verify n X) lam (lossLimit n) :=
  d.theorem5_reached hn hp hX hc q hq h _ lam hlam hideal

end Forgery.Inputs

namespace Forgery.Oracle

variable [MeasurableSpace K] [MeasurableSpace R]

/-- Non-atomic probability spaces are allowed. Each security probability
is integrated over the same measure on private and adversarial coins. -/
structure Theorem5 (d : Oracle K R n X) (hp : ExternalPrefix X) (q : ℕ)
    (μ : Measure (K × R)) (v : Verifier) (lam loss : ℝ) : Prop where
  ideal_keys : ∀ s, IdealKey (d.key s)
  signed : ∀ s, (d.key s).SignedOutputs
  levels : ∀ s,
    let x := d.key s
    let k := install hp.refines x
    FullExpansion.Levels k.runtimeKey k.mathKey.t x.f x.g x.F x.G
  calls : ∀ᵐ ω ∂μ, ∀ ys, (d.gameAt hp ω).api.ByteLive q ω ys →
    (d.gameAt hp ω).api.ByteCall ω ys
  signatures : ∀ᵐ ω ∂μ, (d.gameAt hp ω).VerifiedSignatures q ω
  replies : ∀ᵐ ω ∂μ, ∃ h, (d.gameAt hp ω).PublicReplies q ω h
  implementation : d.IntegerResult hp q μ v lam loss
  uniform : (∫ ω, d.fresh hp q (d.completed v) ω ∂μ) ≤ (2 : ℝ)^(-(lam - loss))
  original : (∫ ω, d.deployed hp q (d.completed v) ω ∂μ) ≤
    (2 : ℝ)^(-(lam - loss)) + d.gap hp q (d.completed v) μ

omit [MeasurableSpace K] [MeasurableSpace R] in
theorem hash_calls (d : Oracle K R n X) (hp : ExternalPrefix X) (q : ℕ) (ω : K × R)
    (h : (d.key ω.1).AllQueries) : (d.gameAt hp ω).api.HashCalls q := by
  refine (d.gameAt hp ω).hash_calls q ?_
  intro s hs
  change s ∈ (PMF.pure ω.1).support at hs
  simp at hs
  subst s
  exact h

/-- Conditional forgery bound with hash assumptions only at reached requests.
The budget `q` counts signing queries. Each completed call reveals its retry
count, even when the reply is a failure. -/
theorem theorem5_reached (d : Oracle K R n X) (hn : n = 512 ∨ n = 1024)
    (hp : ExternalPrefix X) (μ : Measure (K × R)) [IsProbabilityMeasure μ]
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (hr : d.Regular) (h : ∀ᵐ ω ∂μ, (d.gameAt hp ω).ReachedTests q)
    (v : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : (∫ ω, d.idealGame.conditional q v ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q μ v lam (lossLimit n) := by
  have hcalls := h.mono fun ω hω => ((d.gameAt hp ω).hash_calls_iff q).mpr hω
  have hI := d.integer hp μ hn hX hc q hq hr hcalls v lam hlam hideal
  exact ⟨fun s => (d.key s).ideal_key, fun s => (d.key s).signed_outputs hp hX hc,
    fun s => hp.install_levels (d.key s),
    h.mono fun ω hω ys hl => (d.gameAt hp ω).proposition3 hX hc ω ys (hω ω ys hl),
    hcalls.mono fun ω hω => (d.gameAt hp ω).verified_signatures hX hc q hω ω,
    hcalls.mono fun ω hω => (d.gameAt hp ω).public_replies hX hc q hω ω, hI,
    hI.paper.completed.fresh, hI.paper.completed.deployed⟩

/-- Falcon-512 with fresh bytes loses at most 0.198 bits for an ideal exponent in `[0, 128]`. -/
theorem theorem5_reached_512 (d : Oracle K R 512 X) (hp : ExternalPrefix X)
    (μ : Measure (K × R)) [IsProbabilityMeasure μ]
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (hr : d.Regular) (h : ∀ᵐ ω ∂μ, (d.gameAt hp ω).ReachedTests q)
    (v : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : (∫ ω, d.idealGame.conditional q v ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q μ v lam (198/1000) :=
  d.theorem5_reached (Or.inl rfl) hp μ hX hc q hq hr h v lam hlam hideal

/-- Falcon-1024 with fresh bytes loses at most 0.560 bits for an ideal exponent in `[0, 256]`. -/
theorem theorem5_reached_1024 (d : Oracle K R 1024 X) (hp : ExternalPrefix X)
    (μ : Measure (K × R)) [IsProbabilityMeasure μ]
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (hr : d.Regular) (h : ∀ᵐ ω ∂μ, (d.gameAt hp ω).ReachedTests q)
    (v : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : (∫ ω, d.idealGame.conditional q v ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q μ v lam (560/1000) :=
  d.theorem5_reached (Or.inr rfl) hp μ hX hc q hq hr h v lam hlam hideal

/-- A sufficient condition is to check the hash assumptions for all valid requests. -/
theorem theorem5 (d : Oracle K R n X) (hn : n = 512 ∨ n = 1024)
    (hp : ExternalPrefix X) (μ : Measure (K × R)) [IsProbabilityMeasure μ]
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (hr : d.Regular) (h : ∀ᵐ ω ∂μ, (d.key ω.1).AllQueries)
    (v : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : (∫ ω, d.idealGame.conditional q v ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q μ v lam (lossLimit n) := by
  have ht := h.mono fun ω hω => ((d.gameAt hp ω).hash_calls_iff q).mp (d.hash_calls hp q ω hω)
  exact d.theorem5_reached hn hp μ hX hc q hq hr ht v lam hlam hideal

theorem theorem5_512 (d : Oracle K R 512 X) (hp : ExternalPrefix X)
    (μ : Measure (K × R)) [IsProbabilityMeasure μ]
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (hr : d.Regular) (h : ∀ᵐ ω ∂μ, (d.key ω.1).AllQueries)
    (v : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : (∫ ω, d.idealGame.conditional q v ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q μ v lam (198/1000) :=
  d.theorem5 (Or.inl rfl) hp μ hX hc q hq hr h v lam hlam hideal

theorem theorem5_1024 (d : Oracle K R 1024 X) (hp : ExternalPrefix X)
    (μ : Measure (K × R)) [IsProbabilityMeasure μ]
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (hr : d.Regular) (h : ∀ᵐ ω ∂μ, (d.key ω.1).AllQueries)
    (v : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : (∫ ω, d.idealGame.conditional q v ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q μ v lam (560/1000) :=
  d.theorem5 (Or.inr rfl) hp μ hX hc q hq hr h v lam hlam hideal

/-- Specialize the common predicate to the public format and signing gates. -/
theorem theorem5_public (d : Oracle K R n X) (hn : n = 512 ∨ n = 1024)
    (hp : ExternalPrefix X) (μ : Measure (K × R)) [IsProbabilityMeasure μ]
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (hr : d.Regular) (h : ∀ᵐ ω ∂μ, (d.gameAt hp ω).ReachedTests q)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : (∫ ω, d.idealGame.conditional q (Math.FullPublicSignature.verify n X) ω ∂μ) ≤ (2 : ℝ)^(-lam)) :
    d.Theorem5 hp q μ (Math.FullPublicSignature.verify n X) lam (lossLimit n) :=
  d.theorem5_reached hn hp μ hX hc q hq hr h _ lam hlam hideal

end Forgery.Oracle
end FalconQ64.Refine.FullRust
