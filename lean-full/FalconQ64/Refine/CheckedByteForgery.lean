/-
The forgery event as a single test on mathematical sampler bytes.
The test is independent of the signing entropy function once its byte
arrays are supplied. Its two input laws remain separate.
-/
import FalconQ64.Refine.CheckedByteLaw
import FalconQ64.Refine.FullForgeryLocal

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std
open FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω K R : Type} {n : ℕ}

namespace Forgery.Game

variable (g : Game K R n)

/-- One common deterministic test applied to the arrays of bytes from
both sources. It recomputes the same adaptive queries and retry counts. -/
noncomputable def byteTest (verify : Verifier) :
    Set ((K × R) × List (List (List ℕ))) :=
  g.api.byteObservation ⁻¹' g.completed verify

/-- Changing the signing entropy function leaves the deterministic byte
test untouched. The labeled array law can depend on the function. -/
theorem byteTest_private (verify : Verifier) (seed : K → ℕ → Std.Array Std.U8 40#usize) :
    ({g with seed := seed}).byteTest verify = g.byteTest verify := rfl

theorem byteTest_fresh (verify : Verifier) (w : K × R) (rows : List (List (List ℕ))) :
    (w, rows) ∈ g.byteTest verify ↔
      ∃ ys, g.api.byteObservation (w, rows) = some (w, ys) ∧
        ∃ guess, g.adversary.output (g.pk w.1) w.2 ys = some guess ∧
          (∀ i < ys.length, (g.adversary.ask (g.pk w.1) w.2 (ys.take i)).pair ≠
            guess.query.pair) ∧
          verify (g.pk w.1) guess.query.pair (Spec.DirectSigner.bytesOf guess.signature.val) := by
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨ys, _, rfl⟩ := Option.map_eq_some_iff.mp he
    exact ⟨ys, he, (g.forges_iff verify w ys).mp hx⟩
  · rintro ⟨ys, he, hw⟩
    exact ⟨(w, ys), (g.forges_iff verify w ys).mpr hw, he⟩

theorem byteTest_laws (hX : XofStreams g.X) (hc : ClearOk) (read : g.api.Reader)
    (q : ℕ) (ht : g.api.LiveHashes read q) (verify : Verifier) :
    prob (g.api.deployed q) (g.completed verify) = prob (g.api.labeledLaw q) (g.byteTest verify) ∧
    prob (g.api.queries read q) (g.completed verify) =
        prob (g.api.experiment.environments q) (g.byteTest verify) := by
  rw [g.api.deployed_on_bytes hX hc q (g.api.hashes_on_calls hX hc read q ht),
    g.api.queries_bytes_on_calls hX hc read q ht,
    Math.FullRegular.prob_map, Math.FullRegular.prob_map]
  exact ⟨rfl, rfl⟩

/-- A single-call reduction for the actual byte-test gap. One challenge
call includes all its attempts. No uniformity assumption about the
deterministic SHAKE outputs is made. -/
theorem byteTest_single (hX : XofStreams g.X) (hc : ClearOk) (read : g.api.Reader)
    (q : ℕ) (ht : g.api.LiveHashes read q) (verify : Verifier) :
    |prob (g.api.labeledLaw q) (g.byteTest verify) -
      prob (g.api.experiment.environments q) (g.byteTest verify)| ≤
        ∑ j ∈ Finset.range q, g.api.singleAdvantage read q j (g.completed verify) := by
  have he := g.api.streamAdvantage_le_sum read q (g.completed verify)
  rw [g.api.streamAdvantage_bytes hX hc read q ht] at he
  exact he

/-- Original and fresh public entry points with the same verification
predicate. Only the original initializer incurs the extra probability
term for the two byte sources. -/
theorem byteTest_bound (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (read : g.api.Reader) (q : ℕ) (hq : q ≤ 2^64) (h : g.api.OnCalls read q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.reference q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (g.api.queries read q) (g.completed verify) ≤ (2 : ℝ)^(-(lam - lossLimit n)) ∧
    prob (g.api.deployed q) (g.completed verify) ≤
      (2 : ℝ)^(-(lam - lossLimit n)) +
      |prob (g.api.labeledLaw q) (g.byteTest verify) -
        prob (g.api.experiment.environments q) (g.byteTest verify)| := by
  have hd := g.deployed_on_calls hn hX hc read q hq h verify lam hlam hideal
  rw [g.api.streamAdvantage_bytes hX hc read q h.terminates] at hd
  exact ⟨g.forgery_on_calls hn hX hc read q hq h verify lam hlam hideal, hd⟩

theorem byteTest_bound_512 (e : Game K R 512) (hX : XofStreams e.X) (hc : ClearOk)
    (read : e.api.Reader) (q : ℕ) (hq : q ≤ 2^64) (h : e.api.OnCalls read q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : prob (e.api.reference q) (e.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (e.api.queries read q) (e.completed verify) ≤ (2 : ℝ)^(-(lam - 198/1000)) ∧
    prob (e.api.deployed q) (e.completed verify) ≤
      (2 : ℝ)^(-(lam - 198/1000)) +
      |prob (e.api.labeledLaw q) (e.byteTest verify) -
        prob (e.api.experiment.environments q) (e.byteTest verify)| :=
  e.byteTest_bound (Or.inl rfl) hX hc read q hq h verify lam hlam hideal

theorem byteTest_bound_1024 (e : Game K R 1024) (hX : XofStreams e.X) (hc : ClearOk)
    (read : e.api.Reader) (q : ℕ) (hq : q ≤ 2^64) (h : e.api.OnCalls read q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : prob (e.api.reference q) (e.forges verify) ≤ (2 : ℝ)^(-lam)) :
    prob (e.api.queries read q) (e.completed verify) ≤ (2 : ℝ)^(-(lam - 560/1000)) ∧
    prob (e.api.deployed q) (e.completed verify) ≤
      (2 : ℝ)^(-(lam - 560/1000)) +
      |prob (e.api.labeledLaw q) (e.byteTest verify) -
        prob (e.api.experiment.environments q) (e.byteTest verify)| :=
  e.byteTest_bound (Or.inr rfl) hX hc read q hq h verify lam hlam hideal

end Forgery.Game
end FalconQ64.Refine.FullRust
