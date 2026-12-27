/-
Theorem 5 plus the explicit stream distinguishing term for the deployed
Rust signer. The fresh-stream loss alone remains theorem5 in
FullRustGuarantee. The distinguishing advantage is additive in
probability, not a further loss in bits.
-/
import FalconQ64.Refine.CheckedHybrid
import FalconQ64.Refine.FullRustSuccess

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Math.FullRetry (failedHistory)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

/-- This bound applies to the original stream initializer, with no
distributional hypothesis on its output. It charges every missing
execution witness as well as the event on completed replies. -/
theorem deployed_bound (hn : n = 512 ∨ n = 1024) (hX : XofStreams p.X) (hc : ClearOk)
    (h : p.Assumptions) (read : p.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (F : Set (Ω × List Reply)) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (p.experiment.idealQueries h q) F ≤ (2 : ℝ)^(-lam)) :
    prob (p.deployed q) (includeErrors F) ≤
      (2 : ℝ)^(-(lam - lossLimit n)) + p.streamAdvantage read q (includeErrors F) :=
  (p.deployed_event_le read q _).trans
    (add_le_add (p.theorem5 hn hX hc h read q hq F lam hlam hideal) le_rfl)

theorem deployed_bound_512 (e : Public Ω 512) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.Assumptions) (read : e.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (F : Set (Ω × List Reply)) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : prob (e.experiment.idealQueries h q) F ≤ (2 : ℝ)^(-lam)) :
    prob (e.deployed q) (includeErrors F) ≤
      (2 : ℝ)^(-(lam - 198/1000)) + e.streamAdvantage read q (includeErrors F) :=
  e.deployed_bound (Or.inl rfl) hX hc h read q hq F lam hlam hideal

theorem deployed_bound_1024 (e : Public Ω 1024) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.Assumptions) (read : e.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (F : Set (Ω × List Reply)) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : prob (e.experiment.idealQueries h q) F ≤ (2 : ℝ)^(-lam)) :
    prob (e.deployed q) (includeErrors F) ≤
      (2 : ℝ)^(-(lam - 560/1000)) + e.streamAdvantage read q (includeErrors F) :=
  e.deployed_bound (Or.inr rfl) hX hc h read q hq F lam hlam hideal

/-- Every hybrid replacement concerns one adaptive signing request. The
test itself includes all its actual u64-labeled attempts. -/
theorem deployed_single_bound (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (h : p.Assumptions) (read : p.Reader)
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (p.experiment.idealQueries h q) F ≤ (2 : ℝ)^(-lam)) :
    prob (p.deployed q) (includeErrors F) ≤ (2 : ℝ)^(-(lam - lossLimit n)) +
      ∑ j ∈ Finset.range q, p.singleAdvantage read q j (includeErrors F) :=
  (p.deployed_bound hn hX hc h read q hq F lam hlam hideal).trans
    (add_le_add le_rfl (p.streamAdvantage_le_sum read q _))

/-- A failure returned by the checked Rust function is a completed reply.
The event below only records missing operational results. -/
theorem deployed_error_bound (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (h : p.Assumptions) (read : p.Reader)
    (q : ℕ) (hq : q ≤ 2^64) :
    prob (p.deployed q) {none} ≤
      (2 : ℝ)^(-(1718 : ℝ)) + p.streamAdvantage read q {none} :=
  (p.deployed_event_le read q _).trans
    (add_le_add (p.error_bound hn hX hc h read q hq) le_rfl)

/-- Failed replies and missing evaluations together. The charge for the
real initializer uses exactly this failure event as the output test. -/
theorem deployed_failure (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (h : p.Assumptions) (read : p.Reader)
    (q : ℕ) :
    prob (p.deployed q) (includeErrors {x | failedHistory x.2}) ≤
      (q : ℝ) * (1 / 2^868) +
        p.streamAdvantage read q (includeErrors {x | failedHistory x.2}) :=
  (p.deployed_event_le read q _).trans
    (add_le_add (p.failure hn hX hc h read q) le_rfl)

theorem deployed_failure_window (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (h : p.Assumptions) (read : p.Reader)
    (q : ℕ) (hq : q ≤ 2^64) :
    prob (p.deployed q) (includeErrors {x | failedHistory x.2}) ≤
      1 / 2^804 + p.streamAdvantage read q (includeErrors {x | failedHistory x.2}) :=
  (p.deployed_event_le read q _).trans
    (add_le_add (p.failure_window hn hX hc h read q hq) le_rfl)

end FalconQ64.Refine.FullRust.Public
