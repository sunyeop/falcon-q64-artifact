/-
Checked registration, exact byte laws, retry and execution failure,
and the conditional bound under the same local hypotheses.
-/
import FalconQ64.Refine.CheckedByteForgery
import FalconQ64.Refine.FullRustFinal

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Math.FullRetry (failedHistory)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ}

/-- Both failure forms are counted. Apart from the stream test, the
bound counts completed queries, including requests that needed retries. -/
theorem Public.failure_bytes (p : Public Ω n) (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader) (q : ℕ)
    (h : p.OnCalls read q) :
    prob (p.deployed q) (Public.includeErrors {x | failedHistory x.2}) ≤
      (q : ℝ) * (1 / 2^868) + p.byteAdvantage q (Public.includeErrors {x | failedHistory x.2}) := by
  rw [← p.streamAdvantage_bytes hX hc read q h.terminates]
  exact (p.deployed_event_le read q _).trans
    (add_le_add (p.failure_on_calls hn hX hc read q h) le_rfl)

/-- Both operational experiments identify with the same deterministic
map of byte arrays. The remaining stream term is an additive difference
of probabilities under the two input laws for that map. -/
theorem Public.full_byte_guarantee (p : Public Ω n) (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (h : p.OnCalls read q) (F : Set (Ω × List Reply)) (lam : ℝ)
    (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (p.reference q) F ≤ (2 : ℝ)^(-lam)) :
    (∀ ω, Installed (p.input ω) (p.experiment.key ω)) ∧
    (∀ ω obs, p.Live read q ω obs → p.CallGuarantee read ω obs) ∧
    p.queries read q = (p.experiment.environments q).map p.byteObservation ∧
    p.deployed q = (p.labeledLaw q).map p.byteObservation ∧
    prob (p.queries read q) (Public.includeErrors {x | failedHistory x.2}) ≤
      (q : ℝ) * (1 / 2^868) ∧
    prob (p.deployed q) (Public.includeErrors {x | failedHistory x.2}) ≤
      (q : ℝ) * (1 / 2^868) + p.byteAdvantage q (Public.includeErrors {x | failedHistory x.2}) ∧
    prob (p.queries read q) (Public.includeErrors F) ≤ (2 : ℝ)^(-(lam - lossLimit n)) ∧
    prob (p.deployed q) (Public.includeErrors F) ≤
      (2 : ℝ)^(-(lam - lossLimit n)) + p.byteAdvantage q (Public.includeErrors F) := by
  obtain ⟨hk, hr, hf, hfresh, hreal⟩ := p.full_guarantee hn hX hc read q hq h F lam hlam hideal
  rw [p.streamAdvantage_bytes hX hc read q h.terminates] at hreal
  exact ⟨hk, hr, p.queries_bytes_on_calls hX hc read q h.terminates,
    p.deployed_on_bytes hX hc q (p.hashes_on_calls hX hc read q h.terminates),
    hf, p.failure_bytes hn hX hc read q h, hfresh, hreal⟩

end FalconQ64.Refine.FullRust
