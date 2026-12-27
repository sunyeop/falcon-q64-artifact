/-
Full-paper statements for the shared block with all possible result
constructors retained. These statements apply directly to raw Rust arrays.
-/
import FalconQ64.Refine.SelectedLeaves
import FalconQ64.Refine.FullWeight

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std Result
open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.PathDist (prob dens)
open FalconQ64.Math
open FalconQ64.Cert.FullReserve (A E)
open FalconQ64.Refine.DirectGroupBlock
open FalconQ64.Refine.FullLeafRequests (atLeast decoded malformed)

structure LeafProfile : Prop where
  prefix_bits : falcon_scalar.direct_group.PREFIX_BITS.val = 20
  endpoint : FalconQ64.Refine.DirectGroup.EndpointProof
  format : active = .shared ∧ positions = 128 ∧ blockBytes = 376 ∧
    directStreamLen 512 = 3008 ∧ directStreamLen 1024 = 6016
  block : ∀ n : Std.Usize, n.val = 9 ∨ n.val = 10 →
    ∀ π : Policy, PolicyAdmitted (Storage.degreeOf n.val) π → ∀ init : Cells,
      renyiNatPMF (FullLeaf.betaN (Storage.degreeOf n.val) : ℝ)
        (uniformArray.map (invoke n π init)) ((gaussBlockDist π).map ok) < 128 * (7 / 2 ^ 81)
  moment : ∀ deg : Degree, ∀ π : Policy, PolicyAdmitted deg π →
    likMoment (FullLeaf.betaN deg : ℝ) (dens (uniformBlock.map (DirectGroupBlock.execute deg π)))
      (dens ((gaussBlockDist π).map ok)) ≤ A (FullLeaf.betaN deg : ℝ)^128 * (1 + E 128 7)
  total : ∀ deg : Degree, ∀ π : Policy, WordInputs π → ∀ ν : PMF Block376,
    prob (ν.map (decoded deg π)) malformed = 0
  eighth : ∀ deg : Degree, ∀ π : Policy, WordInputs π →
    prob (uniformBlock.map (decoded deg π)) (atLeast 8) < 1 / 2 ^ 78

theorem leaf_profile : LeafProfile :=
  ⟨by decide +kernel, FalconQ64.Refine.DirectGroup.endpoint_proof,
    selected_format, invoke_divergence, execute_potential,
    FullLeafRequests.decoded_failure_zero, FullLeafRequests.decoded_eighth⟩

end FalconQ64.Refine.FullRust
