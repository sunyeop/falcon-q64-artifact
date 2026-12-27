/-
A forgery event for the original deterministic stream initializer. The
extra term is an absolute difference of probabilities in a separate game.
No bound on this difference is inferred from the salted hash test.
-/
import FalconQ64.Refine.FullRustForgery
import FalconQ64.Refine.CheckedGuarantee

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Forgery.Game

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)

variable {K R : Type} {n : ℕ} (g : Game K R n)

/-- Charge missing execution witnesses in the distinguishing game too. -/
theorem deployed_charged (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (h : g.api.Assumptions) (read : g.api.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.experiment.idealQueries h q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (g.api.deployed q) (Public.includeErrors (g.forges verify)) ≤
      (2 : ℝ)^(-(lam - lossLimit n)) +
        g.api.streamAdvantage read q (Public.includeErrors (g.forges verify)) :=
  g.api.deployed_bound hn hX hc h read q hq (g.forges verify) lam hlam hideal

/-- Here the distinguisher checks exactly the same completed forgery
event in the two stream experiments. -/
theorem deployed_bound (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (h : g.api.Assumptions) (read : g.api.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.experiment.idealQueries h q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (g.api.deployed q) (g.completed verify) ≤
      (2 : ℝ)^(-(lam - lossLimit n)) + g.api.streamAdvantage read q (g.completed verify) :=
  (g.api.deployed_event_le read q (g.completed verify)).trans
    (add_le_add (g.forgery_bound hn hX hc h read q hq verify lam hlam hideal) le_rfl)

theorem deployed_bound_512 (e : Game K R 512) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.api.Assumptions) (read : e.api.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : prob (e.api.experiment.idealQueries h q) (e.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (e.api.deployed q) (e.completed verify) ≤
      (2 : ℝ)^(-(lam - 198/1000)) + e.api.streamAdvantage read q (e.completed verify) :=
  e.deployed_bound (Or.inl rfl) hX hc h read q hq verify lam hlam hideal

theorem deployed_bound_1024 (e : Game K R 1024) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.api.Assumptions) (read : e.api.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : prob (e.api.experiment.idealQueries h q) (e.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (e.api.deployed q) (e.completed verify) ≤
      (2 : ℝ)^(-(lam - 560/1000)) + e.api.streamAdvantage read q (e.completed verify) :=
  e.deployed_bound (Or.inr rfl) hX hc h read q hq verify lam hlam hideal

/-- The hybrid ranges over adaptive signing calls. A call's challenge
includes each of the attempt streams actually used in that call. -/
theorem deployed_single_bound (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (h : g.api.Assumptions) (read : g.api.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.experiment.idealQueries h q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (g.api.deployed q) (g.completed verify) ≤ (2 : ℝ)^(-(lam - lossLimit n)) +
      ∑ j ∈ Finset.range q, g.api.singleAdvantage read q j (g.completed verify) :=
  (g.deployed_bound hn hX hc h read q hq verify lam hlam hideal).trans
    (add_le_add le_rfl (g.api.streamAdvantage_le_sum read q _))

end FalconQ64.Refine.FullRust.Forgery.Game
