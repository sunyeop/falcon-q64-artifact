/-
Public-key forgery, instantiated at both degrees. The success event uses
the same verifier in both experiments and excludes every previous query,
including calls that completed with a failure. The uniform-byte and
source-parameterized experiments agree for every supplied ideal reader.
-/
import FalconQ64.Refine.FullTheorems

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Forgery.Game

open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Math.FullRetry (failedHistory)
open FalconQ64.Refine.RustQueries (Reply)

variable {K R : Type} {n : ℕ} (g : Game K R n)

/-- This event is the common mathematical test, on uniformly chosen
tapes and on the actual labeled streams of the deployed signer. -/
theorem source_probabilities (hX : XofStreams g.X) (hc : ClearOk)
    (q : ℕ) (h : g.api.OnByteCalls q) (verify : Verifier) :
    prob (g.api.deployed q) (g.completed verify) =
      prob (g.api.labeledLaw q) (g.byteTest verify) ∧
    prob (g.api.freshBytes q) (g.completed verify) =
      prob (g.api.experiment.environments q) (g.byteTest verify) := by
  rw [g.api.deployed_byteLaw hX hc q h, Public.freshBytes,
    Math.FullRegular.prob_map, Math.FullRegular.prob_map]
  exact ⟨rfl, rfl⟩

/-- The mathematical byte test and the unchanged Rust implementation
both have proofs without a reader for arbitrary uniform byte strings.
A fresh source can also be installed at the translated stream boundary. -/
theorem full (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (q : ℕ) (hq : q ≤ 2^64) (h : g.api.OnByteCalls q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.reference q) (g.forges verify) ≤ (2 : ℝ)^(-lam)) :
    g.api.Verified q (g.forges verify) lam ∧
    prob (g.api.freshBytes q) (g.completed verify) ≤ (2 : ℝ)^(-(lam - lossLimit n)) ∧
    prob (g.api.deployed q) (g.completed verify) ≤ (2 : ℝ)^(-(lam - lossLimit n)) +
      |prob (g.api.labeledLaw q) (g.byteTest verify) -
        prob (g.api.experiment.environments q) (g.byteTest verify)| := by
  have hv := g.api.verified hn hX hc q hq h (g.forges verify) lam hlam hideal
  have hf := (g.completed_le verify _).trans hv.fresh_bound
  exact ⟨hv, hf, (g.api.deployed_byteDelta hX hc q h (g.completed verify)).trans
    (add_le_add hf le_rfl)⟩

/-- One additional interpretation of the proof at the open stream
boundary, with a reader only for this independent-stream experiment. -/
theorem with_source (hn : n = 512 ∨ n = 1024) (hX : XofStreams g.X) (hc : ClearOk)
    (q : ℕ) (hq : q ≤ 2^64) (h : g.api.OnByteCalls q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (g.api.reference q) (g.forges verify) ≤ (2 : ℝ)^(-lam))
    (read : g.api.Reader) :
    g.api.queries read q = g.api.freshBytes q ∧
    (∀ ω obs, g.api.ByteLive q ω obs → g.api.CallGuarantee read ω obs) ∧
    prob (g.api.queries read q) (Public.includeErrors {x | failedHistory x.2}) ≤
      (q : ℝ) * (1 / 2^868) ∧
    prob (g.api.queries read q) (g.completed verify) ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  obtain ⟨he, hc', hf, hb⟩ := (g.api.verified_with_source hn hX hc q hq h (g.forges verify)
    lam hlam hideal).2 read
  exact ⟨he, hc', hf, (g.completed_le verify _).trans hb⟩

/-- Full Theorems 1–5 for Falcon-512, through 128 ideal bits. -/
theorem full_512 (e : Game K R 512) (hX : XofStreams e.X) (hc : ClearOk)
    (q : ℕ) (hq : q ≤ 2^64) (h : e.api.OnByteCalls q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : prob (e.api.reference q) (e.forges verify) ≤ (2 : ℝ)^(-lam)) :
    e.api.Verified q (e.forges verify) lam ∧
    prob (e.api.freshBytes q) (e.completed verify) ≤ (2 : ℝ)^(-(lam - 198/1000)) ∧
    prob (e.api.deployed q) (e.completed verify) ≤ (2 : ℝ)^(-(lam - 198/1000)) +
      |prob (e.api.labeledLaw q) (e.byteTest verify) -
        prob (e.api.experiment.environments q) (e.byteTest verify)| :=
  e.full (Or.inl rfl) hX hc q hq h verify lam hlam hideal

/-- Full Theorems 1–5 for Falcon-1024, through 256 ideal bits. -/
theorem full_1024 (e : Game K R 1024) (hX : XofStreams e.X) (hc : ClearOk)
    (q : ℕ) (hq : q ≤ 2^64) (h : e.api.OnByteCalls q)
    (verify : Verifier) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : prob (e.api.reference q) (e.forges verify) ≤ (2 : ℝ)^(-lam)) :
    e.api.Verified q (e.forges verify) lam ∧
    prob (e.api.freshBytes q) (e.completed verify) ≤ (2 : ℝ)^(-(lam - 560/1000)) ∧
    prob (e.api.deployed q) (e.completed verify) ≤ (2 : ℝ)^(-(lam - 560/1000)) +
      |prob (e.api.labeledLaw q) (e.byteTest verify) -
        prob (e.api.experiment.environments q) (e.byteTest verify)| :=
  e.full (Or.inr rfl) hX hc q hq h verify lam hlam hideal

end FalconQ64.Refine.FullRust.Forgery.Game
