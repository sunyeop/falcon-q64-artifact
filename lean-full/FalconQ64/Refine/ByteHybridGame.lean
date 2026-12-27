/-
The byte comparison only assumes a per-query distinguishing bound when
converting the sum to a product. The three observation events (completed
forgery, failed signing history, execution fault) have separate tests.
-/
import FalconQ64.Refine.ByteHybridLive
import FalconQ64.Refine.FullExternal

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Math.FullRetry (failedHistory)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω K R : Type} {n : ℕ}

namespace Public

/-- The probability bound for one event, transferred from fresh bytes
to the original executable. The product bound is conditional on the
row comparison for this same test at every challenged call. -/
structure ByteEstimate (p : Public Ω n) (q : ℕ) (E : Set (Option (Ω × List Reply)))
    (bound : ℝ) : Prop where
  fresh : prob (p.freshBytes q) E ≤ bound
  summed : prob (p.deployed q) E ≤
    bound + ∑ j ∈ Finset.range q, p.byteSingleAdvantage q j E
  uniform : ∀ ε : ℝ, (∀ j < q, p.byteSingleAdvantage q j E ≤ ε) →
    prob (p.deployed q) E ≤ bound + (q : ℝ) * ε
  stopped : ∀ m ≤ q, (∀ ω obs, p.ByteLive q ω obs → obs.length < m) →
    ∀ ε : ℝ, (∀ j < m, p.byteSingleAdvantage q j E ≤ ε) →
      prob (p.deployed q) E ≤ bound + (m : ℝ) * ε

variable (p : Public Ω n)

/-- No ideal byte reader is needed for the transfer. -/
theorem byteEstimate_of_fresh (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (h : p.OnByteCalls q) (E : Set (Option (Ω × List Reply))) (bound : ℝ)
    (hb : prob (p.freshBytes q) E ≤ bound) : p.ByteEstimate q E bound := by
  have hd := p.deployed_byteDelta hX hc q h E
  exact ⟨hb, hd.trans (add_le_add hb (p.byteAdvantage_le_sum q E)),
    fun ε hs => hd.trans (add_le_add hb (p.byteAdvantage_le_mul q E ε hs)),
    fun m hm hs ε he => hd.trans (add_le_add hb (p.byteAdvantage_le_live_mul q m hm E hs ε he))⟩

/-- An announced signing failure anywhere in the replies. This test
also charges the failure to obtain an execution result. -/
theorem deployed_byteFailure_hybrid (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (h : p.OnByteCalls q) :
    p.ByteEstimate q (includeErrors {x | failedHistory x.2}) ((q : ℝ) * (1 / 2^868)) :=
  p.byteEstimate_of_fresh hX hc q h _ _ (p.freshBytes_failures_on_calls q h).1

/-- A failure reported by a completed call, in a run returning its
history. The test alone does not include the missing-history event. -/
def reportedFailure (Ω : Type) : Set (Option (Ω × List Reply)) :=
  {y | ∃ x : Ω × List Reply, failedHistory x.2 ∧ y = some x}

theorem deployed_byteReportedFailure_hybrid (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (h : p.OnByteCalls q) :
    p.ByteEstimate q (reportedFailure Ω) ((q : ℝ) * (1 / 2^868)) := by
  refine p.byteEstimate_of_fresh hX hc q h _ _ ?_
  refine LE.le.trans ?_ (p.freshBytes_failures_on_calls q h).1
  apply Math.TargetCoset.a6_prob_mono
  rintro y ⟨x, hx, rfl⟩ z hz
  exact Option.some.inj hz ▸ hx

/-- An execution fault alone, without counting returned failures. -/
theorem deployed_byteFault_hybrid (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (h : p.OnByteCalls q) :
    p.ByteEstimate q {none} ((q : ℝ) * byteBudget n) :=
  p.byteEstimate_of_fresh hX hc q h _ _ (p.freshBytes_failures_on_calls q h).2

theorem deployed_byteFault_window_hybrid (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (hq : q ≤ 2^64) (h : p.OnByteCalls q) :
    p.ByteEstimate q {none}
      ((2 : ℝ)^(-(if n = 512 then 8146199/100 else 3940599/100 : ℝ))) :=
  p.byteEstimate_of_fresh hX hc q h _ _ (p.freshBytes_fault_window q hq h)

end Public

namespace Forgery

variable (g : Game K R n)

/-- Each hybrid applies the same verifier and freshness test, with all
the adaptive replies reconstructed from the selected byte array. -/
theorem Game.byteSingleAdvantage_completed (q j : ℕ) (verify : Verifier) :
    g.api.byteSingleAdvantage q j (g.completed verify) =
      |prob (g.api.byteHybridLaw g.api.labeledRow q j) (g.byteTest verify) -
        prob (g.api.byteHybridLaw Public.uniformRow q j) (g.byteTest verify)| := rfl

theorem Game.completed_hybrid (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X)
    (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64) (h : g.api.OnByteCalls q) (verify : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.reference q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    g.api.ByteEstimate q (g.completed verify) ((2 : ℝ)^(-(lam - lossLimit n))) :=
  g.api.byteEstimate_of_fresh hX hc q h _ _
    (g.full hn hX hc q hq h verify lam hlam hideal).2.1

/-- The source bounds for completion and for completion-or-error are
listed separately. In each field the additive cost is in probability.
The loss in the exponent is the loss for independent bytes. -/
structure Game.HybridConclusion (g : Game K R n) (q : ℕ) (verify : Verifier)
    (lam loss : ℝ) : Prop where
  base : g.Conclusion q verify lam loss
  completed : g.api.ByteEstimate q (g.completed verify) ((2 : ℝ)^(-(lam - loss)))
  charged : g.api.ByteEstimate q (Public.includeErrors (g.forges verify)) ((2 : ℝ)^(-(lam - loss)))
  failure : g.api.ByteEstimate q (Public.includeErrors {x | failedHistory x.2})
    ((q : ℝ) * (1 / 2^868))
  reported : g.api.ByteEstimate q (Public.reportedFailure (K × R)) ((q : ℝ) * (1 / 2^868))
  fault : g.api.ByteEstimate q {none} ((q : ℝ) * Public.byteBudget n)
  fault_window : g.api.ByteEstimate q {none}
    ((2 : ℝ)^(-(if n = 512 then 8146199/100 else 3940599/100 : ℝ)))

variable {X : List ℕ → ℕ → ℕ} (d : Inputs K R n X)

theorem Inputs.full_hybrid (hn : n = 512 ∨ n = 1024) (hp : FullExpansion.ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (d.game hp).api.HashCalls q) (verify : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob ((d.game hp).api.reference q) ((d.game hp).forges verify) ≤ (2 : ℝ)^(-lam)) :
    (d.game hp).HybridConclusion q verify lam (lossLimit n) := by
  let p := (d.game hp).api
  have ha := (p.hashCalls_iff q).mp h
  have hb := d.full hn hp hX hc q hq h verify lam hlam hideal
  exact ⟨hb, p.byteEstimate_of_fresh hX hc q ha _ _ hb.fresh_bound,
    p.byteEstimate_of_fresh hX hc q ha _ _ hb.verified.fresh_bound,
    p.deployed_byteFailure_hybrid hX hc q ha, p.deployed_byteReportedFailure_hybrid hX hc q ha,
    p.deployed_byteFault_hybrid hX hc q ha,
    p.deployed_byteFault_window_hybrid hX hc q hq ha⟩

theorem Inputs.full_hybrid_512 (e : Inputs K R 512 X) (hp : FullExpansion.ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (e.game hp).api.HashCalls q) (verify : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : prob ((e.game hp).api.reference q) ((e.game hp).forges verify) ≤ (2 : ℝ)^(-lam)) :
    (e.game hp).HybridConclusion q verify lam (198/1000) :=
  e.full_hybrid (Or.inl rfl) hp hX hc q hq h verify lam hlam hideal

theorem Inputs.full_hybrid_1024 (e : Inputs K R 1024 X) (hp : FullExpansion.ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : (e.game hp).api.HashCalls q) (verify : Verifier)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : prob ((e.game hp).api.reference q) ((e.game hp).forges verify) ≤ (2 : ℝ)^(-lam)) :
    (e.game hp).HybridConclusion q verify lam (560/1000) :=
  e.full_hybrid (Or.inr rfl) hp hX hc q hq h verify lam hlam hideal

end Forgery
end FalconQ64.Refine.FullRust
