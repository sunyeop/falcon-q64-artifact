/-
Appendix C.5 applied to the actual Rust decoder and pair functions.
The Gaussian comparison uses the full integer support of gaussBlockDist.
-/
import FalconQ64.Refine.DirectGroupArray
import FalconQ64.Refine.DirectGroupSalt
import FalconQ64.Refine.DirectGroupMoment
import FalconQ64.Refine.DirectGroupRemaining
import FalconQ64.Refine.DirectGroupPacked
import FalconQ64.Math.FullBlock
import FalconQ64.Math.FullTransferBase

set_option autoImplicit false
open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.DirectGroupBlock

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner
open FalconQ64.Math

/-- At the full-paper orders, the loss is strictly below 128 · 7 · 2⁻⁸¹ nats.
No arithmetic failure is dropped when forming the PMF. -/
theorem outputs_divergence (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) :
    (∀ b, execute deg π b = ok (outputs deg π (wordInputs_of_admitted hπ) b)) ∧
    renyiNatPMF (FullLeaf.betaN deg : ℝ)
      (uniformBlock.map (outputs deg π (wordInputs_of_admitted hπ))) (gaussBlockDist π) <
        128 * (7 / 2 ^ 81) := by
  refine ⟨outputs_spec deg π _, ?_⟩
  rw [outputs_uniform]
  exact FullBlock.block_divergence deg π hπ

/-- The full Rust result, with every possible failure still in the ambient type.
The reference PMF labels each Gaussian list as a successful return. -/
theorem execute_divergence (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) :
    renyiNatPMF (FullLeaf.betaN deg : ℝ) (uniformBlock.map (execute deg π))
      ((gaussBlockDist π).map ok) < 128 * (7 / 2 ^ 81) := by
  have hb : (FullLeaf.betaN deg : ℝ) ≠ 0 := by cases deg <;> norm_num [FullLeaf.betaN]
  rw [execute_renyi_eq _ _ (wordInputs_of_admitted hπ) hb]
  exact FullBlock.block_divergence deg π hπ

/-- The comparison also records absolute continuity and summability.
Only the sampler has finite support. The Gaussian has its full support. -/
theorem execute_comparison (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) :
    FullTransfer.Comparison (FullLeaf.betaN deg : ℝ) (128 * (7 / 2 ^ 81))
      (uniformBlock.map (execute deg π)) ((gaussBlockDist π).map ok) := by
  exact ⟨execute_ac _ _ hπ,
    execute_summable _ _ (wordInputs_of_admitted hπ) (by cases deg <;> norm_num [FullLeaf.betaN]),
    (execute_divergence _ _ hπ).le⟩

open FalconQ64.Cert.FullReserve in
/-- C.5's reserve potential for the likelihood moment of the actual result. -/
theorem execute_potential (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) :
    likMoment (FullLeaf.betaN deg : ℝ) (PathDist.dens (uniformBlock.map (execute deg π)))
      (PathDist.dens ((gaussBlockDist π).map ok)) ≤
        A (FullLeaf.betaN deg : ℝ) ^ 128 * (1 + E 128 7) := by
  have hβ : 1 < (FullLeaf.betaN deg : ℝ) := by cases deg <;> norm_num [FullLeaf.betaN]
  have hab : A (FullLeaf.betaN deg : ℝ) ≤ B := by cases deg <;> norm_num [A, B, FullLeaf.betaN]
  rw [execute_moment_eq _ _ hπ hβ]
  exact FullBlock.F_bound deg π hβ hab (FullLeafShared.bounds deg) hπ 128 []

/-- The same numerical result on the raw Rust arrays. Each concrete byte
array has probability 2⁻³⁰⁰⁸, independent of the initial descriptor cells. -/
theorem invoke_divergence (n : Std.Usize) (hn : n.val = 9 ∨ n.val = 10)
    (π : Policy) (hπ : PolicyAdmitted (Storage.degreeOf n.val) π) (init : Cells) :
    renyiNatPMF (FullLeaf.betaN (Storage.degreeOf n.val) : ℝ)
      (uniformArray.map (invoke n π init)) ((gaussBlockDist π).map ok) < 128 * (7 / 2 ^ 81) := by
  rw [invoke_uniform n hn π (wordInputs_of_admitted hπ)]
  exact execute_divergence _ _ hπ

end FalconQ64.Refine.DirectGroupBlock

namespace FalconQ64.Refine.DirectGroupReader

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.Storage (degreeOf)
open FalconQ64.Math FalconQ64.Refine.DirectGroupBlock

/-- Conditional on stream delivery, the full 64-pair sequence from
`signing.LeafGroup.draw` satisfies Appendix C.5 in nats. -/
theorem readerBlock_divergence (π : Policy) (g : signing.LeafGroup)
    (reader : Block376 → shake.Shake256Reader) (tail : Block376 → List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hr : ∀ b, streamDelivers (reader b) (tapeOf b ++ tail b))
    (hπ : PolicyAdmitted (degreeOf g.logn.val) π) :
    renyiNatPMF (FullLeaf.betaN (degreeOf g.logn.val) : ℝ)
      (uniformBlock.map (fun b => observe π g (reader b))) ((gaussBlockDist π).map ok) <
      128 * (7 / 2 ^ 81) := by
  rw [observe_law π (wordInputs_of_admitted hπ) g reader tail hg hr uniformBlock]
  exact execute_divergence _ π hπ

end FalconQ64.Refine.DirectGroupReader

namespace FalconQ64.Refine.DirectGroupSource

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner
open FalconQ64.Math FalconQ64.Refine.DirectGroupBlock

/-- The only probabilistic condition here is the law of the one external
read. The Rust initializer and all 64 pair calls are included in `sample`. -/
theorem sample_divergence (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π)
    (μ : PMF shake.Shake256Reader) (hμ : μ.map readBlock = uniformBlock.map ok) :
    PathDist.prob (μ.map (sample deg π)) {r | ¬ ∃ xs, r = ok xs ∧ xs.length = 128} = 0 ∧
      renyiNatPMF (FullLeaf.betaN deg : ℝ) (μ.map (sample deg π))
        ((gaussBlockDist π).map ok) < 128 * (7 / 2 ^ 81) := by
  rw [sample_law _ _ (wordInputs_of_admitted hπ) μ _ hμ]
  exact ⟨execute_failure_zero _ _ (wordInputs_of_admitted hπ) _, execute_divergence _ _ hπ⟩

theorem sample_comparison (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π)
    (μ : PMF shake.Shake256Reader) (hμ : μ.map readBlock = uniformBlock.map ok) :
    FullTransfer.Comparison (FullLeaf.betaN deg : ℝ) (128 * (7 / 2 ^ 81))
      (μ.map (sample deg π)) ((gaussBlockDist π).map ok) := by
  rw [sample_law _ _ (wordInputs_of_admitted hπ) μ _ hμ]
  exact execute_comparison _ _ hπ

end FalconQ64.Refine.DirectGroupSource

namespace FalconQ64.Refine.DirectGroupSalt

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner
open FalconQ64.Math FalconQ64.Refine.DirectGroupBlock

/-- Revealing the salt alongside the first 128 integers costs no extra
divergence. Each salt selects its own adaptive policy. -/
theorem saltAndBlock_comparison {Ω : Type} (μ : PMF Ω) (ρ : PMF (List ℕ)) (deg : Degree)
    (π : SaltPolicy) (hπ : ∀ s, PolicyAdmitted deg (π s)) (r : Ω → shake.Shake256Reader)
    (buf : Ω → Slice Std.U8)
    (hu : μ.map (fun ω => inputs (r ω) (buf ω)) =
      ρ.bind fun s => uniformBlock.map fun b => ok (s, b)) :
    FullTransfer.Comparison (FullLeaf.betaN deg : ℝ) (128 * (7 / 2 ^ 81))
      (μ.map (fun ω => saltAndBlock deg π (r ω) (buf ω)))
      (ρ.bind fun s => (gaussBlockDist (π s)).map fun xs => ok (s, xs)) := by
  have hβ : 1 < (FullLeaf.betaN deg : ℝ) := by cases deg <;> norm_num [FullLeaf.betaN]
  rw [saltAndBlock_dist _ _ _ _ (fun s => wordInputs_of_admitted (hπ s)) _ _ hu]
  refine FullTransfer.Comparison.bind hβ (by norm_num) ρ _ _ fun s => ?_
  let tag : Result (List ℤ) → Result (List ℕ × List ℤ) :=
    fun z => z >>= fun xs => ok (s, xs)
  have ht (ν : PMF (List ℤ)) : (ν.map ok).map tag = ν.map (fun xs => ok (s, xs)) := by
    rw [PMF.map_comp]
    apply congrArg (fun f => ν.map f)
    funext xs
    exact bind_ok xs (fun ys => ok (s, ys))
  have h := (execute_comparison deg (π s) (hπ s)).map hβ tag
  rw [execute_uniform _ _ (wordInputs_of_admitted (hπ s)), ht, ht] at h
  exact h

end FalconQ64.Refine.DirectGroupSalt
