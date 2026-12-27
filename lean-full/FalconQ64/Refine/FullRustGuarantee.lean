/-
Conditional transfer at the public Rust interface. The outer none is
charged as an error, in addition to the selected event on returned
histories. A returned failure and the number of retries in that call
are observed before the next adaptive choice.
-/
import FalconQ64.Refine.FullRustPublic
import FalconQ64.Math.FullQuerySlack

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math FalconQ64.Math.FullSigningQueries
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

/-- Theorem 5 under fresh independent sampling streams. Each request
is passed to the translated public entry point. The security assumption
concerns only the corresponding stopped ideal oracle. -/
theorem theorem5 (hn : n = 512 ∨ n = 1024) (hX : XofStreams p.X) (hc : ClearOk)
    (h : p.Assumptions) (read : p.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (F : Set (Ω × List Reply)) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (p.experiment.idealQueries h q) F ≤ (2 : ℝ)^(-lam)) :
    prob (p.queries read q) (includeErrors F) ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  let e := p.experiment
  let initial := fun _ : Ω => start n hn
  refine (p.event_le hX hc h read initial q hq F).trans ?_
  rw [p.experiment.execution_law]
  exact stateful_stopped_with_slack n hn e.coins e.returned e.paths e.paths_bound e.X e.M
    h.terminates h.one_query (e.steps read) initial (e.conditional_tv hX hc h read)
    e.stop q hq F lam hlam.2 hideal

/-- At degree 512, for every ideal level in [0, 128] bits. -/
theorem theorem5_512 (e : Public Ω 512) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.Assumptions) (read : e.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (F : Set (Ω × List Reply)) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 128)
    (hideal : prob (e.experiment.idealQueries h q) F ≤ (2 : ℝ)^(-lam)) :
    prob (e.queries read q) (includeErrors F) ≤ (2 : ℝ)^(-(lam - 198/1000)) :=
  e.theorem5 (Or.inl rfl) hX hc h read q hq F lam hlam hideal

/-- At degree 1024, for every ideal level in [0, 256] bits. -/
theorem theorem5_1024 (e : Public Ω 1024) (hX : XofStreams e.X) (hc : ClearOk)
    (h : e.Assumptions) (read : e.Reader) (q : ℕ) (hq : q ≤ 2^64)
    (F : Set (Ω × List Reply)) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 256)
    (hideal : prob (e.experiment.idealQueries h q) F ≤ (2 : ℝ)^(-lam)) :
    prob (e.queries read q) (includeErrors F) ≤ (2 : ℝ)^(-(lam - 560/1000)) :=
  e.theorem5 (Or.inr rfl) hX hc h read q hq F lam hlam hideal

/-- This separate bound concerns execution errors or a missing retry
observation. A returned signature failure is still a completed call. -/
theorem error_bound (hn : n = 512 ∨ n = 1024) (hX : XofStreams p.X) (hc : ClearOk)
    (h : p.Assumptions) (read : p.Reader) (q : ℕ) (hq : q ≤ 2^64) :
    prob (p.queries read q) {none} ≤ (2 : ℝ)^(-(1718 : ℝ)) := by
  have he : includeErrors (∅ : Set (Ω × List Reply)) = {none} := by
    ext x
    cases x with
    | none => simp [includeErrors]
    | some y => exact iff_of_false (fun hv => hv y rfl) (by simp)
  have hb := p.event_le hX hc h read (fun _ => start n hn) q hq ∅
  rw [he] at hb
  simpa [prob] using hb

end FalconQ64.Refine.FullRust.Public
