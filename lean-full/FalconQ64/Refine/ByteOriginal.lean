/-
The unchanged Rust entry point under a deterministic SHAKE primitive.
Only the probabilities of a single explicit byte test change between
the deployed and uniform sources. No assumption that a finite SHAKE
state can encode arbitrary uniform tapes is made.
-/
import FalconQ64.Refine.ByteLocal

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

theorem byteHashes_reached (hX : XofStreams p.X) (q : ℕ)
    (h : p.OnByteCalls q) : p.ReachedHashes q := by
  intro ω hω
  let k := p.experiment.key ω
  let next := tapedNext (p.byteReply ω) (tapes k 0)
  suffices ∀ (j : ℕ) (obs : List Reply), Reach next (p.stop ω) obs →
      j + obs.length ≤ q → p.hashesThrough ω j obs from this q [] .start (by simp)
  intro j
  induction j with
  | zero => intro _ _ _; trivial
  | succ j ih =>
    intro obs hr hl hs
    have live : p.ByteLive q ω obs := ⟨hω, by omega, hs, Or.inr hr⟩
    refine ⟨p.reachedHashes_of_terminates hX ω obs (h.terminates ω obs live), ?_⟩
    intro y hy
    refine ih _ (hr.step hs ?_) (by simp; omega)
    exact ⟨_, CheckedOutput.labelRow_supported k p.X hX (p.ask ω obs),
      (p.labeled_response ω obs).trans hy⟩

theorem deployed_byteLaw (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (h : p.OnByteCalls q) :
    p.deployed q = (p.labeledLaw q).map p.byteObservation :=
  p.deployed_on_bytes hX hc q (p.byteHashes_reached hX q h)

/-- A bound for an arbitrary event of the original executable. The
only source-comparison term is a probability difference on bytes. -/
theorem deployed_byteDelta (hX : XofStreams p.X) (hc : ClearOk) (q : ℕ)
    (h : p.OnByteCalls q) (E : Set (Option (Ω × List Reply))) :
    prob (p.deployed q) E ≤ prob (p.freshBytes q) E + p.byteAdvantage q E := by
  rw [p.deployed_byteLaw hX hc q h, freshBytes, FullRegular.prob_map,
    FullRegular.prob_map, byteAdvantage]
  linarith only [le_abs_self (prob (p.labeledLaw q) (p.byteObservation ⁻¹' E) -
    prob (p.experiment.environments q) (p.byteObservation ⁻¹' E))]

theorem deployed_byteBound (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (q : ℕ) (hq : q ≤ 2^64)
    (h : p.OnByteCalls q) (F : Set (Ω × List Reply)) (lam : ℝ)
    (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (p.reference q) F ≤ (2 : ℝ)^(-lam)) :
    prob (p.deployed q) (includeErrors F) ≤
      (2 : ℝ)^(-(lam - lossLimit n)) + p.byteAdvantage q (includeErrors F) :=
  (p.deployed_byteDelta hX hc q h _).trans
    (add_le_add (p.freshBytes_bound_on_calls hn q hq h F lam hlam hideal) le_rfl)

theorem deployed_byteFailure (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (h : p.OnByteCalls q) :
    let E := includeErrors {x : Ω × List Reply | failedHistory x.2}
    prob (p.deployed q) E ≤ (q : ℝ) * (1 / 2^868) + p.byteAdvantage q E :=
  (p.deployed_byteDelta hX hc q h _).trans
    (add_le_add (p.freshBytes_failures_on_calls q h).1 le_rfl)

theorem deployed_byteFault (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (h : p.OnByteCalls q) :
    prob (p.deployed q) {none} ≤ (q : ℝ) * byteBudget n + p.byteAdvantage q {none} :=
  (p.deployed_byteDelta hX hc q h _).trans
    (add_le_add (p.freshBytes_failures_on_calls q h).2 le_rfl)

/-- The original and fresh byte laws have the same transition function.
All reached labeled histories are supported by the uniform experiment. -/
theorem deployed_byteSupport (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (h : p.OnByteCalls q) :
    (p.deployed q).support ⊆ (p.freshBytes q).support := by
  rw [p.deployed_byteLaw hX hc q h, freshBytes, PMF.support_map, PMF.support_map]
  exact Set.image_mono (p.labeledLaw_support hX q)

end FalconQ64.Refine.FullRust.Public
