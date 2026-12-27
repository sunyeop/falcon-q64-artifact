/-
Shared SamplerZAC at the extracted Rust interface. The input PMF is uniform
on the 376-byte block, and the observations are the 128 output integers.
The actual function returns a Result. We prove that its entire measure is on
successful results before forgetting that wrapper.
-/
import FalconQ64.Refine.DirectGroupReader
import FalconQ64.Math.InjectiveDivergence
import FalconQ64.Math.DirectBlockDist

set_option autoImplicit false
open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.DirectGroupBlock

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner

theorem wordInputs_of_admitted {deg : Degree} {π : Policy} (hπ : PolicyAdmitted deg π) :
    WordInputs π := by
  intro xs
  obtain ⟨-, hw, hc0, hc1⟩ := hπ xs
  exact ⟨hw.trans_lt (by cases deg <;> norm_num [isigmaBounds]), hc0, hc1⟩

/-- Equality of the full Result law, with the hidden counter projected away
only after the last draw. No random oracle model is used at this layer. -/
theorem execute_uniform (deg : Degree) (π : Policy) (hπ : WordInputs π) :
    uniformBlock.map (execute deg π) = (blockDist deg π).map ok := by
  rw [← Math.DirectBlockDist.uniform_block_dist_holds deg π, PMF.map_comp]
  exact congrArg (PMF.map · uniformBlock) (funext (execute_ok deg π hπ))

theorem execute_support (deg : Degree) (π : Policy) (hπ : WordInputs π)
    {r : Result (List ℤ)} (hr : r ∈ (uniformBlock.map (execute deg π)).support) :
    ∃ xs, r = ok xs ∧ xs.length = 128 := by
  rw [PMF.support_map] at hr
  obtain ⟨b, -, rfl⟩ := hr
  exact ⟨_, execute_ok deg π hπ b, runBlock_length deg π b⟩

/-- The PMF on the actual lists returned by the extracted calls. -/
theorem outputs_uniform (deg : Degree) (π : Policy) (hπ : WordInputs π) :
    uniformBlock.map (outputs deg π hπ) = blockDist deg π := by
  rw [outputs_eq]
  exact Math.DirectBlockDist.uniform_block_dist_holds deg π

/-- Appending the successful-result tag to both laws preserves the Rényi
divergence at every nonzero order, for any reference PMF. -/
theorem execute_renyi_eq (deg : Degree) (π : Policy) (hπ : WordInputs π)
    {α : ℝ} (hα : α ≠ 0) (P : PMF (List ℤ)) :
    Math.renyiNatPMF α (uniformBlock.map (execute deg π)) (P.map ok) =
      Math.renyiNatPMF α (blockDist deg π) P := by
  rw [execute_uniform deg π hπ, Math.renyiNatPMF_map_injective Result.ok_injective hα]

end FalconQ64.Refine.DirectGroupBlock

namespace FalconQ64.Refine.DirectGroupReader

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.Storage (degreeOf)
open FalconQ64.Math FalconQ64.Refine.DirectGroupBlock

/-- The reader-facing Rust block has the same full Result law. -/
theorem readerBlock_dist (π : Policy) (hπ : WordInputs π) (g : signing.LeafGroup)
    (reader : Block376 → shake.Shake256Reader) (tail : Block376 → List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hr : ∀ b, streamDelivers (reader b) (tapeOf b ++ tail b)) :
    uniformBlock.map (fun b => observe π g (reader b)) = (blockDist (degreeOf g.logn.val) π).map ok := by
  rw [observe_law π hπ g reader tail hg hr uniformBlock]
  exact execute_uniform _ π hπ

/-- In particular, the full Result law has exactly the divergence of the
integer block distribution. The suffix remains unconstrained. -/
theorem observe_renyi_eq (π : Policy) (hπ : WordInputs π) (g : signing.LeafGroup)
    (reader : Block376 → shake.Shake256Reader) (tail : Block376 → List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hr : ∀ b, streamDelivers (reader b) (tapeOf b ++ tail b))
    {α : ℝ} (hα : α ≠ 0) (P : PMF (List ℤ)) :
    renyiNatPMF α (uniformBlock.map (fun b => observe π g (reader b))) (P.map ok) =
      renyiNatPMF α (blockDist (degreeOf g.logn.val) π) P := by
  rw [observe_law π hπ g reader tail hg hr uniformBlock]
  exact execute_renyi_eq _ π hπ hα P

end FalconQ64.Refine.DirectGroupReader
