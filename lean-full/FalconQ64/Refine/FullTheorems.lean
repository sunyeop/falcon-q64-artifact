/-
Joint full-paper theorem for the active sampler in Rust 359357a.
The primary result is independent of any representation of arbitrary
random tapes by finite SHAKE states. The operational fresh-source
interpretation is an additional conclusion for any supplied reader.
-/
import FalconQ64.Refine.ByteCount
import FalconQ64.Refine.FullRustKey

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Math FalconQ64.Math.FullQueryProcess FalconQ64.Math.FullSigningQueries
open FalconQ64.Math.FullRetry (rowDist failedHistory executeWithExit)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)

/-- Call-level guarantees include the exact count on faults and the
original executable measurement on its deterministic labeled row. -/
structure ByteCall (p : Public Ω n) (ω : Ω) (obs : List Reply) : Prop where
  ideal_first : prob (idealLaw (p.experiment.returned ω) p.X (p.experiment.M ω) obs)
    {.retry} < FullRetry.firstLimit n
  ideal_cost : FullRetry.CallBound (p.referenceTrace ω obs 0)
  ideal_accept : prob (p.referenceTrace ω obs 0) {x | ∃ sig, x.2 = .accept sig} = 1
  reply : FullRetry.ApiSuccess n
    ((rowDist (tapes (p.experiment.key ω) 0)).map (p.byteReply ω obs))
  cost : FullRetry.PublicSuccess (p.byteTrace ω obs)
  actual :
    let t := (p.experiment.key ω).mathKey.t
    let a := p.ask ω obs
    let row := CheckedOutput.labelRow p.X t a (CheckedOutput.need t)
    WithSource.Measured falcon_scalar.signing.pseudorandom_stream (p.input ω).raw a
      (p.byteMeasurement ω obs row)
  returns : CheckedOutput.execute (p.input ω).raw (p.ask ω obs) = p.labeledReply ω obs

theorem byte_call (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (h : p.OnByteCalls q) (ω : Ω) (obs : List Reply) (hl : p.ByteLive q ω obs) :
    p.ByteCall ω obs := by
  let e := p.experiment
  have ht := h.terminates ω obs hl
  have hh := p.reachedHashes_of_terminates hX ω obs ht
  have hsig := FullRetry.signing_success (e.returned ω) (e.paths ω) (e.paths_bound ω) p.X
    (e.M ω obs) ht (h.one_query ω obs hl)
  have hlt : prob (idealLaw (p.experiment.returned ω) p.X (p.experiment.M ω) obs)
      {.retry} < 1 := hsig.ideal_lt_one
  have hu : p.referenceTrace ω obs 0 =
      FullRetry.ordinaryTrace (idealLaw (p.experiment.returned ω) p.X (p.experiment.M ω) obs) hlt := by
    unfold referenceTrace geometric
    exact dite_eq_left hlt
  exact ⟨hsig.first_ideal, hu.symm ▸ hsig.ideal, hu.symm ▸ hsig.ideal_accept,
    (p.freshBytes_call q h ω obs hl).1, p.byte_cost q h ω obs hl,
    p.byteMeasurement_original hX hc ω obs hh, (p.original_exact hX hc ω obs hh).1⟩

/-- A single collection of numerical, functional and distributional
guarantees, with no universal-reader assumption. -/
structure Verified (p : Public Ω n) (q : ℕ) (F : Set (Ω × List Reply)) (lam : ℝ) : Prop where
  keys : ∀ ω, KeyGuarantee (p.input ω) (p.experiment.key ω)
  calls : ∀ ω obs, p.ByteLive q ω obs → p.ByteCall ω obs
  law : p.deployed q = (p.labeledLaw q).map p.byteObservation
  support : (p.deployed q).support ⊆ (p.freshBytes q).support
  counts : ∀ ω ys, some (ω, ys) ∈ (p.deployed q).support →
    Accounting q ys ∧ ∀ pre y post, ys = pre ++ y :: post →
      p.stop ω pre = false ∧ CheckedOutput.Operational (p.input ω).raw (p.ask ω pre) y
  fresh_failure : prob (p.freshBytes q) (includeErrors {x | failedHistory x.2}) ≤
    (q : ℝ) * (1 / 2^868)
  fresh_fault : prob (p.freshBytes q) {none} ≤
    (2 : ℝ)^(-(if n = 512 then 8146199/100 else 3940599/100 : ℝ))
  deployed_failure : prob (p.deployed q) (includeErrors {x | failedHistory x.2}) ≤
    (q : ℝ) * (1 / 2^868) + p.byteAdvantage q (includeErrors {x | failedHistory x.2})
  deployed_fault : prob (p.deployed q) {none} ≤
    (q : ℝ) * byteBudget n + p.byteAdvantage q {none}
  fresh_bound : prob (p.freshBytes q) (includeErrors F) ≤ (2 : ℝ)^(-(lam - lossLimit n))
  deployed_bound : prob (p.deployed q) (includeErrors F) ≤
    (2 : ℝ)^(-(lam - lossLimit n)) + p.byteAdvantage q (includeErrors F)

/-- The final comparison uses q signing requests. One completed request
reveals a retry count and a signature or failure. The fixed attempt
comparison within the proof has its own larger accounting budget. -/
theorem verified (hn : n = 512 ∨ n = 1024) (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (hq : q ≤ 2^64) (h : p.OnByteCalls q)
    (F : Set (Ω × List Reply)) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (p.reference q) F ≤ (2 : ℝ)^(-lam)) :
    p.Verified q F lam :=
  ⟨p.key_guarantee, p.byte_call hX hc q h, p.deployed_byteLaw hX hc q h,
    p.deployed_byteSupport hX hc q h, p.deployed_calls q,
    (p.freshBytes_failures_on_calls q h).1, p.freshBytes_fault_window q hq h,
    p.deployed_byteFailure hX hc q h, p.deployed_byteFault hX hc q h,
    p.freshBytes_bound_on_calls hn q hq h F lam hlam hideal,
    p.deployed_byteBound hn hX hc q hq h F lam hlam hideal⟩

/-- The independent-stream interpretation of the extracted public
function has the exact same law as the finite-byte experiment. -/
theorem verified_with_source (hn : n = 512 ∨ n = 1024) (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (hq : q ≤ 2^64) (h : p.OnByteCalls q)
    (F : Set (Ω × List Reply)) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (p.reference q) F ≤ (2 : ℝ)^(-lam)) :
    p.Verified q F lam ∧ ∀ read : p.Reader,
      p.queries read q = p.freshBytes q ∧
      (∀ ω obs, p.ByteLive q ω obs → p.CallGuarantee read ω obs) ∧
      prob (p.queries read q) (includeErrors {x | failedHistory x.2}) ≤ (q : ℝ) * (1 / 2^868) ∧
      prob (p.queries read q) (includeErrors F) ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  have hv := p.verified hn hX hc q hq h F lam hlam hideal
  refine ⟨hv, fun read => ?_⟩
  have he := p.freshBytes_eq hX hc read q h
  have ha := (p.onCalls_iff_bytes hX hc read q).mpr h
  refine ⟨he, fun ω obs hl => ?_, he.symm ▸ hv.fresh_failure, he.symm ▸ hv.fresh_bound⟩
  exact p.proposition3_on_calls hn hX hc read q ha ω obs
    ((p.live_iff_bytes hX hc read q h ω obs).mpr hl)

end FalconQ64.Refine.FullRust.Public
