/-
Full-paper Proposition 2 for the input/output behavior of the extract.
The source PMF samples a whole 640-byte block. The returned integer can be
observed by itself or with Aeneas' success tag retained.
-/
import FalconQ64.Refine.IndependentSalt
import FalconQ64.Refine.IndependentPolicy
import FalconQ64.Math.IndependentBlockMoment
import FalconQ64.Math.FullTransferBase

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentBound

open Aeneas Aeneas.Std Result
open FalconQ64.Spec (Degree isigmaBounds)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Math (renyiNatPMF)
open FalconQ64.Math.DirectBlockMoment (gaussAt gaussAt_ne_zero)
open FalconQ64.Math.FullLeaf (betaN betaN_two delta)
open FalconQ64.Refine.IndependentLaw
open FalconQ64.Math.FullTransfer (Comparison)
open FalconQ64.Spec.DirectSigner (PolicyAdmitted gaussKernel streamDelivers)
open FalconQ64.Spec.DirectGroup (Policy)
open FalconQ64.Math.IndependentBlockMoment (byte_support byte_summable byte_divergence)
open FalconQ64.Spec.PathDist (seqDist)
open FalconQ64.Refine.IndependentReader (observe tapeOf readerBlock_dist)
open falcon_scalar

/-- The mathematical reference law has all integers in its support.
No assumption about a common finite support enters this comparison. -/
theorem returnedValue_divergence_lt (deg : Degree) (w : Std.U64) (cs : Centers)
    (slot : Std.Usize) (j : Fin 2) (init : Cells)
    (hw1 : (isigmaBounds deg).1 ≤ w.val) (hw2 : w.val ≤ (isigmaBounds deg).2) :
    renyiNatPMF (betaN deg : ℝ)
      (uniformBlock.map (returnedValue deg w cs slot j init))
      (gaussAt (w.val, center cs j.val)) < delta deg := by
  rw [returnedValue_dist]
  exact FalconQ64.Math.FullLeafIndependent.divergence_lt deg w.val (center cs j.val)
    hw1 hw2 (center_lt cs j.val)

/-- Applied directly to the observed extracted result with the success tag,
the order is 2680 or 3840 and the limit is in nats per draw. -/
theorem decodedPosition_divergence_lt (deg : Degree) (w : Std.U64) (cs : Centers)
    (slot : Std.Usize) (j : Fin 2) (init : Cells)
    (hw1 : (isigmaBounds deg).1 ≤ w.val) (hw2 : w.val ≤ (isigmaBounds deg).2) :
    renyiNatPMF (betaN deg : ℝ)
      (uniformBlock.map (decodedPosition deg w cs slot j init))
      ((gaussAt (w.val, center cs j.val)).map Result.ok) < delta deg := by
  have hβ : 1 < (betaN deg : ℝ) := by exact_mod_cast (show 1 < betaN deg from betaN_two deg)
  let h := (w.val, center cs j.val)
  have hw : 0 < h.1 := lt_of_lt_of_le
    (FalconQ64.Math.DirectBlockMoment.isigmaBounds_pos deg) hw1
  have hac : (K deg h).support ⊆ (gaussAt h).support :=
    fun z _ => (PMF.mem_support_iff _ _).2 (gaussAt_ne_zero h hw z)
  have hfin : (K deg h).support.Finite := by
    rw [K, PMF.support_map]
    exact (Set.toFinite _).image _
  rw [decodedPosition_dist]
  exact lt_of_le_of_lt
    (FalconQ64.Math.renyiNatPMF_map_le hβ Result.ok _ _ hac
      (FalconQ64.Math.CandidateDist.k4_summable_of_finite _ _ hfin (by linarith)))
    (FalconQ64.Math.FullLeafIndependent.divergence_lt deg w.val (center cs j.val)
      hw1 hw2 (center_lt cs j.val))

private theorem order_gt (deg : Degree) : 1 < (betaN deg : ℝ) := by
  exact_mod_cast (show 1 < betaN deg from betaN_two deg)

/-- The untagged comparison can be used with any output map. -/
theorem blockValue_comparison (deg : Degree) (π : WordPolicy) (hπ : WidthsOK deg π) :
    Comparison (betaN deg : ℝ) (64 * delta deg)
      (blockDist deg (policy π)) (seqDist (gaussKernel (policy π)) 64 []) := by
  rw [← FalconQ64.Math.IndependentBlockDist.uniform_block_dist_holds]
  exact ⟨byte_support deg (policy π) (policy_admitted hπ), byte_summable deg (policy π),
    (byte_divergence deg (policy π) (policy_admitted hπ)).le⟩

/-- Comparison of the adaptive 64-draw block with the Gaussian kernel on
all integers. The observed tag is explicit on each side. -/
theorem block_comparison (deg : Degree) (π : WordPolicy) (hπ : WidthsOK deg π) :
    Comparison (betaN deg : ℝ) (64 * delta deg)
      ((blockDist deg (policy π)).map Result.ok)
      ((seqDist (gaussKernel (policy π)) 64 []).map Result.ok) :=
  (blockValue_comparison deg π hπ).map (order_gt deg) Result.ok

theorem block_divergence_lt (deg : Degree) (π : WordPolicy) (hπ : WidthsOK deg π) :
    renyiNatPMF (betaN deg : ℝ)
      ((blockDist deg (policy π)).map Result.ok)
      ((seqDist (gaussKernel (policy π)) 64 []).map Result.ok) < 64 * delta deg := by
  rw [← FalconQ64.Math.IndependentBlockDist.uniform_block_dist_holds]
  exact lt_of_le_of_lt
    (FalconQ64.Math.renyiNatPMF_map_le (order_gt deg) Result.ok _ _
      (byte_support deg (policy π) (policy_admitted hπ)) (byte_summable deg (policy π)))
    (byte_divergence deg (policy π) (policy_admitted hπ))

/-- The complete distributional bound on one concrete decoding and 32
adaptive calls to the extracted draw_pair function. -/
theorem extractedBlock_comparison (deg : Degree) (π : WordPolicy) (init : Cells)
    (hπ : WidthsOK deg π) :
    Comparison (betaN deg : ℝ) (64 * delta deg)
      (uniformBlock.map (extractedBlock deg π init))
      ((seqDist (gaussKernel (policy π)) 64 []).map Result.ok) := by
  rw [extractedBlock_dist]
  exact block_comparison deg π hπ

/-- The same comparison for 32 calls to the extracted LeafGroup.draw with a
reader supplying the random block followed by an arbitrary suffix. -/
theorem readerBlock_comparison (π : WordPolicy) (g : signing.LeafGroup)
    (reader : Block640 → shake.Shake256Reader) (tail : Block640 → List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hr : ∀ b, streamDelivers (reader b) (tapeOf b ++ tail b))
    (hπ : WidthsOK (FalconQ64.Spec.Storage.degreeOf g.logn.val) π) :
    let deg := FalconQ64.Spec.Storage.degreeOf g.logn.val
    Comparison (betaN deg : ℝ) (64 * delta deg)
      (uniformBlock.map (fun b => observe π g (reader b)))
      ((seqDist (gaussKernel (policy π)) 64 []).map Result.ok) := by
  dsimp only
  rw [readerBlock_dist π g reader tail hg hr]
  exact block_comparison _ π hπ

/-- Strict bound for the extracted pair loop, including its result tag. -/
theorem extractedBlock_divergence_lt (deg : Degree) (π : WordPolicy) (init : Cells)
    (hπ : WidthsOK deg π) :
    renyiNatPMF (betaN deg : ℝ)
      (uniformBlock.map (extractedBlock deg π init))
      ((seqDist (gaussKernel (policy π)) 64 []).map Result.ok) < 64 * delta deg := by
  rw [extractedBlock_dist]
  exact block_divergence_lt deg π hπ

/-- Every policy admitted by the mathematical signing proof is representable,
so there is no additional word-range premise at the extraction boundary. -/
theorem codedBlock_divergence_lt (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π)
    (init : Cells) :
    renyiNatPMF (betaN deg : ℝ)
      (uniformBlock.map (extractedBlock deg (wordPolicy π hπ) init))
      ((seqDist (gaussKernel π) 64 []).map Result.ok) < 64 * delta deg := by
  have h := extractedBlock_divergence_lt deg (wordPolicy π hπ) init (wordPolicy_widthsOK π hπ)
  rw [policy_wordPolicy] at h
  exact h

/-- The same strict bound for arbitrary external reader states with a
uniform 640-byte marginal, allowing an input-dependent suffix and buffers. -/
theorem readerBlock_divergence_lt {Ω : Type} (μ : PMF Ω) (deg : Degree) (π : WordPolicy)
    (g : Ω → signing.LeafGroup) (r : Ω → shake.Shake256Reader) (tape : Ω → List ℕ)
    (hg : ∀ ω ∈ μ.support, (g ω).logn.val = 9 ∨ (g ω).logn.val = 10)
    (hd : ∀ ω ∈ μ.support, FalconQ64.Spec.Storage.degreeOf (g ω).logn.val = deg)
    (hr : ∀ ω ∈ μ.support, streamDelivers (r ω) (tape ω))
    (hl : ∀ ω ∈ μ.support, blockBytes ≤ (tape ω).length)
    (hu : μ.map (fun ω => Block640.ofList ((tape ω).take blockBytes)) = uniformBlock)
    (hπ : WidthsOK deg π) :
    renyiNatPMF (betaN deg : ℝ) (μ.map (fun ω => observe π (g ω) (r ω)))
      ((seqDist (gaussKernel (policy π)) 64 []).map Result.ok) < 64 * delta deg := by
  rw [IndependentStream.readerBlock_uniform μ deg π g r tape hg hd hr hl hu]
  exact block_divergence_lt deg π hπ

/-- Revealing the 40-byte salt together with the 64 outputs. The comparison
uses the same salt law and the Gaussian kernels at the salt-dependent policy. -/
theorem saltAndBlock_comparison {Ω : Type} (μ : PMF Ω) (ρ : PMF (List ℕ)) (deg : Degree)
    (π : IndependentSalt.SaltPolicy) (g : Ω → signing.LeafGroup)
    (r : Ω → shake.Shake256Reader) (buf : Ω → Slice Std.U8) (tape : Ω → List ℕ)
    (hg : ∀ ω ∈ μ.support, (g ω).logn.val = 9 ∨ (g ω).logn.val = 10)
    (hd : ∀ ω ∈ μ.support, FalconQ64.Spec.Storage.degreeOf (g ω).logn.val = deg)
    (hb : ∀ ω ∈ μ.support, (buf ω).length = 40)
    (hr : ∀ ω ∈ μ.support, streamDelivers (r ω) (tape ω))
    (hl : ∀ ω ∈ μ.support, 40 + blockBytes ≤ (tape ω).length)
    (hu : μ.map (IndependentSalt.inputs ∘ tape) = ρ.bind fun s => uniformBlock.map (Prod.mk s))
    (hπ : ∀ s, WidthsOK deg (π s)) :
    Comparison (betaN deg : ℝ) (64 * delta deg)
      (μ.map (fun ω => IndependentSalt.saltAndBlock π (g ω) (r ω) (buf ω)))
      (ρ.bind fun s => (seqDist (gaussKernel (policy (π s))) 64 []).map
        fun zs => Result.ok (s, zs)) := by
  rw [IndependentSalt.saltAndBlock_dist μ ρ deg π g r buf tape hg hd hb hr hl hu]
  have hδ : 0 ≤ 64 * delta deg := by cases deg <;> norm_num [delta]
  refine Comparison.bind (order_gt deg) hδ ρ _ _ fun s => ?_
  exact (blockValue_comparison deg (π s) (hπ s)).map (order_gt deg)
    (fun zs => Result.ok (s, zs))

end FalconQ64.Refine.IndependentBound
