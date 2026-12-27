/-
Full-paper statements for the independent eighty-bit profile. The
per-position and adaptive bounds both refer to the extracted routines.
-/
import FalconQ64.Refine.SelectedLeaves
import FalconQ64.Refine.FullWeight

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std Result
open FalconQ64.Spec (Degree isigmaBounds)
open FalconQ64.Spec.PathDist (seqDist)
open FalconQ64.Spec.WalkSampler (directStreamLen)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.DirectGroup (drawParams uniformPMF)
open FalconQ64.Spec.DirectSigner (gaussKernel)
open FalconQ64.Refine.IndependentLaw
open FalconQ64.Refine.IndependentWords (readWord Word80)
open FalconQ64.Refine.IndependentBound (WidthsOK)
open FalconQ64.Refine.IndependentAdaptiveBound (conditional historyMass)
open FalconQ64.Math (renyiNatPMF renyiNatT discreteGaussian)
open FalconQ64.Math.FullLeaf (betaN delta)
open FalconQ64.Math.CandidateDist (gaussPMF)
open FalconQ64.Math.IndependentLeafAlgorithm (fraction intPart)

structure LeafProfile : Prop where
  prefix_bits : falcon_scalar.direct_group.PREFIX_BITS.val = 16
  endpoint : FalconQ64.Refine.DirectGroup.EndpointProof
  format : active = .independent80 ∧ positions = 64 ∧ blockBytes = 640 ∧
    directStreamLen 512 = 10240 ∧ directStreamLen 1024 = 20480
  read : ∀ (a : Std.Array Std.U8 640#usize) (i : Fin 64),
    readWord a i = ok (pack80 (decodeBlock (Block640.ofArray a) i))
  product : ∀ x : Fin 64 → Word80,
    (uniformBlock.map byteArray).map readWord (fun i => ok (x i)) =
      ∏ i : Fin 64, uniformPMF Word80 (x i)
  position : ∀ (deg : Degree) (w : Std.U64) (c : Fin 2 → ℤ)
    (slot : Std.Usize) (j : Fin 2) (init : Cells),
    (isigmaBounds deg).1 ≤ w.val → w.val ≤ (isigmaBounds deg).2 →
    renyiNatPMF (betaN deg : ℝ)
      ((uniformBlock.map byteArray).map (IndependentPosition.rustPosition deg w c slot j init))
      ((gaussPMF ((c j : ℝ) / 2 ^ 64) ((w.val : ℝ) / 2 ^ 64)).map ok) < delta deg
  adaptive : ∀ (deg : Degree) (π : WordPolicy) (init : Cells), WidthsOK deg π →
    ∀ zs : List ℤ, zs.length < 64 →
    historyMass (uniformBlock.map (extractedBlock deg π init)) zs ≠ 0 →
    ∀ c : ℤ, (drawParams (policy π) zs).2 = fraction c →
    renyiNatT (betaN deg : ℝ)
      (fun z => conditional (uniformBlock.map (extractedBlock deg π init)) zs (z - intPart c))
      (discreteGaussian ((c : ℝ) / 2 ^ 64) (((drawParams (policy π) zs).1 : ℝ) / 2 ^ 64)) <
        delta deg
  block : ∀ (deg : Degree) (π : WordPolicy) (init : Cells), WidthsOK deg π →
    renyiNatPMF (betaN deg : ℝ)
      (uniformBlock.map (extractedBlock deg π init))
      ((seqDist (gaussKernel (policy π)) 64 []).map ok) < 64 * delta deg

theorem leaf_profile : LeafProfile :=
  ⟨by decide +kernel, FalconQ64.Refine.DirectGroup.endpoint_proof,
    selected_format, IndependentWords.readWord_eq, IndependentWords.readWords_product,
    IndependentPosition.rustPosition_divergence, IndependentAdaptiveBound.extracted_signed_divergence,
    IndependentBound.extractedBlock_divergence_lt⟩

end FalconQ64.Refine.FullRust
