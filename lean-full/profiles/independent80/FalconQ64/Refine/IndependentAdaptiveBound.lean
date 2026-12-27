/-
Adaptive independent80 blocks, retaining the Aeneas Result tag.

For direct_group the sampled input is a uniform byte array. For LeafGroup
the reader is required to deliver this array followed by any suffix.
Neither theorem treats SHAKE as an implementation of ideal randomness.
-/
import FalconQ64.Refine.IndependentWords
import FalconQ64.Refine.IndependentPolicy
import FalconQ64.Refine.IndependentStream
import FalconQ64.Math.IndependentProposition
import FalconQ64.Math.IndependentBlockConditional
import FalconQ64.Math.InjectiveDivergence

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentAdaptiveBound

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec (Degree)
open FalconQ64.Spec.PathDist (dens)
open FalconQ64.Spec.DirectGroup (drawParams)
open FalconQ64.Spec.Storage (degreeOf)
open FalconQ64.Spec.DirectSigner (streamDelivers)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Refine.IndependentLaw
open FalconQ64.Refine.IndependentBound (WidthsOK policy_admitted)
open FalconQ64.Refine.IndependentReader
open FalconQ64.Math (renyiNatT dens_map_injective discreteGaussian)
open FalconQ64.Math.IndependentLeafAlgorithm (fraction intPart inputLaw shift_density proposition_two)
open FalconQ64.Math.IndependentBlockDist (history fresh_given_history output_given_history
  uniform_block_dist_holds)
open FalconQ64.Math.DirectBlockMoment (drawParams_admitted gaussAt)
open FalconQ64.Math.FullLeaf (betaN delta)

/-- All 32 calls to the extracted draw_pair succeed after one decode.
This is a deterministic fact and does not need the width restriction. -/
theorem extractedBlock_success (deg : Degree) (π : WordPolicy) (init : Cells) (b : Block640) :
    ∃ zs : List ℤ, extractedBlock deg π init b = ok zs ∧ zs.length = 64 :=
  ⟨_, extractedBlock_eq deg π init b, runBlock_length deg (policy π) b⟩

-- Conditional statements keep the success constructor in both prefix events.

def takeResult (n : ℕ) (r : Result (List ℤ)) : Result (List ℤ) := do
  let zs ← r
  ok (zs.take n)

noncomputable def historyMass (q : PMF (Result (List ℤ))) (zs : List ℤ) : ℝ :=
  dens (q.map (takeResult zs.length)) (ok zs)

noncomputable def conditional (q : PMF (Result (List ℤ))) (zs : List ℤ) (z : ℤ) : ℝ :=
  historyMass q (zs ++ [z]) / historyMass q zs

theorem historyMass_block (deg : Degree) (π : WordPolicy) (zs : List ℤ) :
    historyMass ((blockDist deg (policy π)).map Result.ok) zs =
      dens (uniformBlock.map (history deg (policy π) zs.length)) zs := by
  have he : ((blockDist deg (policy π)).map Result.ok).map (takeResult zs.length) =
      (uniformBlock.map (history deg (policy π) zs.length)).map Result.ok := by
    rw [← uniform_block_dist_holds, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    apply congrArg (fun f => uniformBlock.map f)
    funext b
    simp only [Function.comp_apply, takeResult, bind_ok, history]
  rw [historyMass, he, dens_map_injective Result.ok_injective]

theorem conditional_eq (deg : Degree) (π : WordPolicy) (zs : List ℤ)
    (hn : zs.length < 64) (hz : historyMass ((blockDist deg (policy π)).map Result.ok) zs ≠ 0) :
    conditional ((blockDist deg (policy π)).map Result.ok) zs =
      dens (K deg (drawParams (policy π) zs)) := by
  rw [historyMass_block] at hz
  funext z
  rw [conditional, historyMass_block, historyMass_block, List.length_append, List.length_cons,
    List.length_nil]
  exact output_given_history deg (policy π) zs.length hn zs hz z

private def tagInput (p : List ℤ × Input80) : Result (List ℤ) × Result (Fin (2 ^ 80)) :=
  (ok p.1, ok (pack80 p.2))

private theorem tagInput_injective : Function.Injective tagInput := by
  intro x y h
  exact Prod.ext (Result.ok_injective (congrArg Prod.fst h))
    (pack80.injective (Result.ok_injective (congrArg Prod.snd h)))

/-- Even conditioning on all earlier extracted outputs, the high part and
low_word at the next position form a uniform 80-bit integer. No width
hypothesis is needed for this independence result. -/
theorem extracted_input_fresh (deg : Degree) (π : WordPolicy) (init : Cells)
    (zs : List ℤ) (i : Fin 64) (hi : zs.length = i.val)
    (hz : historyMass (uniformBlock.map (extractedBlock deg π init)) zs ≠ 0)
    (u : Fin (2 ^ 80)) :
    dens (uniformBlock.map (fun b =>
      (takeResult i.val (extractedBlock deg π init b), IndependentWords.readWord (byteArray b) i)))
      (ok zs, ok u) / historyMass (uniformBlock.map (extractedBlock deg π init)) zs = 1 / 2 ^ 80 := by
  obtain ⟨x, rfl⟩ := pack80.surjective u
  let pairs := fun b => (history deg (policy π) i.val b, decodeBlock b i)
  have he : (fun b => (takeResult i.val (extractedBlock deg π init b),
      IndependentWords.readWord (byteArray b) i)) = tagInput ∘ pairs := by
    funext b
    simp only [extractedBlock_eq, takeResult, bind_ok, IndependentWords.readWord_eq,
      ofArray_byteArray, Function.comp_apply, tagInput, pairs, history]
  rw [extractedBlock_dist, historyMass_block, hi] at hz ⊢
  rw [he, ← PMF.map_comp]
  change dens ((uniformBlock.map pairs).map tagInput) (tagInput (zs, x)) / _ = _
  rw [dens_map_injective tagInput_injective]
  exact fresh_given_history deg (policy π) i zs hz x

theorem conditional_divergence (deg : Degree) (π : WordPolicy) (hw : WidthsOK deg π)
    (zs : List ℤ) (hn : zs.length < 64)
    (hz : historyMass ((blockDist deg (policy π)).map Result.ok) zs ≠ 0) :
    renyiNatT (betaN deg : ℝ) (conditional ((blockDist deg (policy π)).map Result.ok) zs)
      (dens (gaussAt (drawParams (policy π) zs))) < delta deg := by
  rw [conditional_eq deg π zs hn hz]
  obtain ⟨hw₁, hw₂, hc⟩ := drawParams_admitted (policy_admitted hw) zs
  exact FalconQ64.Math.FullLeafIndependent.divergence_lt deg _ _ hw₁ hw₂ hc

/-- Every revealed prefix with nonzero probability, including one ending
in the first coordinate of a pair, leaves the next output within budget. -/
theorem extracted_conditional_divergence (deg : Degree) (π : WordPolicy) (init : Cells)
    (hw : WidthsOK deg π) (zs : List ℤ) (hn : zs.length < 64)
    (hz : historyMass (uniformBlock.map (extractedBlock deg π init)) zs ≠ 0) :
    renyiNatT (betaN deg : ℝ) (conditional (uniformBlock.map (extractedBlock deg π init)) zs)
      (dens (gaussAt (drawParams (policy π) zs))) < delta deg := by
  rw [extractedBlock_dist] at hz ⊢
  exact conditional_divergence deg π hw zs hn hz

/-- The caller adds the integer part of its signed Q64 center. In absolute
coordinates the conditional law is exactly the paper's 80-bit algorithm.
Only the fractional part is supplied to draw_pair. -/
theorem extracted_conditional_signed (deg : Degree) (π : WordPolicy) (init : Cells)
    (zs : List ℤ) (hn : zs.length < 64)
    (hz : historyMass (uniformBlock.map (extractedBlock deg π init)) zs ≠ 0)
    (c : ℤ) (hc : (drawParams (policy π) zs).2 = fraction c) :
    (fun z => conditional (uniformBlock.map (extractedBlock deg π init)) zs (z - intPart c)) =
      dens (inputLaw deg (drawParams (policy π) zs).1 c) := by
  have hw : (drawParams (policy π) zs).1 < 2 ^ 64 := by
    dsimp only [drawParams, policy]
    scalar_tac
  rw [extractedBlock_dist] at hz ⊢
  rw [conditional_eq deg π zs hn hz]
  funext z
  have ht := shift_density deg _ c (z - intPart c) hw
  rw [show intPart c + (z - intPart c) = z by omega, ← hc] at ht
  exact ht.symm

/-- The actual, conditional, translated output density compared with a
normalized discrete Gaussian over ℤ, for any signed Q64 center. -/
theorem extracted_signed_divergence (deg : Degree) (π : WordPolicy) (init : Cells)
    (hw : WidthsOK deg π) (zs : List ℤ) (hn : zs.length < 64)
    (hz : historyMass (uniformBlock.map (extractedBlock deg π init)) zs ≠ 0)
    (c : ℤ) (hc : (drawParams (policy π) zs).2 = fraction c) :
    renyiNatT (betaN deg : ℝ)
      (fun z => conditional (uniformBlock.map (extractedBlock deg π init)) zs (z - intPart c))
      (discreteGaussian ((c : ℝ) / 2 ^ 64) (((drawParams (policy π) zs).1 : ℝ) / 2 ^ 64)) <
        delta deg := by
  obtain ⟨hw₁, hw₂, -⟩ := drawParams_admitted (policy_admitted hw) zs
  have hwpos := (FalconQ64.Math.DirectBlockMoment.isigmaBounds_pos deg).trans_le hw₁
  have hv : ((drawParams (policy π) zs).1 : ℝ) / 2 ^ 64 ≠ 0 := by positivity
  rw [extracted_conditional_signed deg π init zs hn hz c hc,
    ← funext (FalconQ64.Math.CandidateDist.gaussPMF_dens _ _ hv)]
  exact proposition_two deg _ c hw₁ hw₂

/-- Reader state and unread suffix may be correlated with the observed
block. The ideal randomness hypothesis concerns only its 640-byte marginal. -/
theorem reader_conditional_divergence {Ω : Type} (μ : PMF Ω) (deg : Degree) (π : WordPolicy)
    (g : Ω → signing.LeafGroup) (r : Ω → shake.Shake256Reader) (tape : Ω → List ℕ)
    (hg : ∀ ω ∈ μ.support, (g ω).logn.val = 9 ∨ (g ω).logn.val = 10)
    (hd : ∀ ω ∈ μ.support, degreeOf (g ω).logn.val = deg)
    (hr : ∀ ω ∈ μ.support, streamDelivers (r ω) (tape ω))
    (hl : ∀ ω ∈ μ.support, blockBytes ≤ (tape ω).length)
    (hu : μ.map (fun ω => Block640.ofList ((tape ω).take blockBytes)) = uniformBlock)
    (hw : WidthsOK deg π) (zs : List ℤ) (hn : zs.length < 64)
    (hz : historyMass (μ.map (fun ω => observe π (g ω) (r ω))) zs ≠ 0) :
    renyiNatT (betaN deg : ℝ) (conditional (μ.map (fun ω => observe π (g ω) (r ω))) zs)
      (dens (gaussAt (drawParams (policy π) zs))) < delta deg := by
  rw [IndependentStream.readerBlock_uniform μ deg π g r tape hg hd hr hl hu] at hz ⊢
  exact conditional_divergence _ π hw zs hn hz

end FalconQ64.Refine.IndependentAdaptiveBound
