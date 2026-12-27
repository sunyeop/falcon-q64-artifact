/-
Transfer from byte streams to the actual independent80 calls. The deterministic
equations do not assume uniformity. An arbitrary law on external reader states
induces the pushforward by its next 640 bytes. Uniformity, when used, is an
additional hypothesis on that byte marginal.
-/
import FalconQ64.Refine.IndependentReader
import FalconQ64.Spec.DirectSignerCommon

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentStream

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Storage (degreeOf)
open FalconQ64.Spec.DirectSigner (bytesOf streamDelivers streamDelivers_read XofStreams
  streams_streamDelivers length_prefixBytes)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Refine.IndependentGroup (ofArray_byte)
open FalconQ64.Refine.IndependentLaw
open FalconQ64.Refine.IndependentReader

theorem tapeOf_ofArray (a : Std.Array Std.U8 640#usize) :
    tapeOf (Block640.ofArray a) = bytesOf a.val := by
  apply List.ext_getElem
  · rw [tapeOf_length, bytesOf, List.length_map]
    simp [blockBytes]
  · intro i hi hi'
    rw [tapeOf_length] at hi
    have h : i < 640 := hi
    simp only [tapeOf, List.getElem_ofFn, bytesOf, List.getElem_map]
    simpa only [Block640.byte, h, _root_.dite_true] using ofArray_byte a i h

/-- The reader hypothesis already ensures that the consumed part of the
tape contains actual bytes. No further range hypothesis on the tape is needed. -/
theorem consumed_bytes (g : signing.LeafGroup) (r : shake.Shake256Reader) (tape : List ℕ)
    (hr : streamDelivers r tape) (hl : blockBytes ≤ tape.length) :
    tapeOf (Block640.ofList (tape.take blockBytes)) = tape.take blockBytes := by
  have h640 : (Array.to_slice g.bytes).length = blockBytes := by
    simp [Array.to_slice, blockBytes]
  obtain ⟨_, out, _, hout, hval, _⟩ :=
    streamDelivers_read hr (Array.to_slice g.bytes) (by rw [h640]; exact hl)
  rw [h640] at hout hval
  have hbytes : bytesOf (Array.from_slice g.bytes out).val = tape.take blockBytes := by
    rw [Array.from_slice_val _ _ (by rw [← Slice.length, hout]; rfl)]
    exact hval
  rw [← hbytes]
  exact tapeOf_ofArray _

/-- Reading a concrete stream matches the direct byte-array experiment.
The 32 actual calls work for every suffix, including an empty suffix. -/
theorem observe_eq_extractedBlock (π : WordPolicy) (g : signing.LeafGroup)
    (r : shake.Shake256Reader) (tape : List ℕ) (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hr : streamDelivers r tape) (hl : blockBytes ≤ tape.length) :
    observe π g r = extractedBlock (degreeOf g.logn.val) π g.cells
      (Block640.ofList (tape.take blockBytes)) := by
  have h : streamDelivers r
      (tapeOf (Block640.ofList (tape.take blockBytes)) ++ tape.drop blockBytes) := by
    rw [consumed_bytes g r tape hr hl, List.take_append_drop]
    exact hr
  obtain ⟨g', r', he, _⟩ :=
    readerBlock_eq π g r (Block640.ofList (tape.take blockBytes)) (tape.drop blockBytes) hg h
  rw [observe, he, bind_ok, extractedBlock_eq]
  rfl

theorem map_eq_on_support {Ω T : Type} (μ : PMF Ω) (f g : Ω → T)
    (h : ∀ ω ∈ μ.support, f ω = g ω) : μ.map f = μ.map g := by
  ext z
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro ω
  by_cases hw : ω ∈ μ.support
  · rw [h ω hw]
  · have hz : μ ω = 0 := by simpa [PMF.mem_support_iff] using hw
    simp [hz]

/-- The law with an arbitrary distribution of external inputs, reader
states and initial arrays. Neither independence from the suffix nor a
unique reader realizing each input block is required. -/
theorem readerBlock_law {Ω : Type} (μ : PMF Ω) (deg : Degree) (π : WordPolicy)
    (g : Ω → signing.LeafGroup) (r : Ω → shake.Shake256Reader) (tape : Ω → List ℕ)
    (hg : ∀ ω ∈ μ.support, (g ω).logn.val = 9 ∨ (g ω).logn.val = 10)
    (hd : ∀ ω ∈ μ.support, degreeOf (g ω).logn.val = deg)
    (hr : ∀ ω ∈ μ.support, streamDelivers (r ω) (tape ω))
    (hl : ∀ ω ∈ μ.support, blockBytes ≤ (tape ω).length) :
    μ.map (fun ω => observe π (g ω) (r ω)) =
      (μ.map (fun ω => Block640.ofList ((tape ω).take blockBytes))).map
        (fun b => Result.ok (runBlock deg (policy π) b)) := by
  rw [PMF.map_comp]
  apply map_eq_on_support
  intro ω hw
  rw [observe_eq_extractedBlock π _ _ _ (hg ω hw) (hr ω hw) (hl ω hw), hd ω hw,
    extractedBlock_eq]
  rfl

/-- Only the next block is assumed uniform. The state from prior calls
may be arbitrarily correlated with the reader. -/
theorem readerBlock_uniform {Ω : Type} (μ : PMF Ω) (deg : Degree) (π : WordPolicy)
    (g : Ω → signing.LeafGroup) (r : Ω → shake.Shake256Reader) (tape : Ω → List ℕ)
    (hg : ∀ ω ∈ μ.support, (g ω).logn.val = 9 ∨ (g ω).logn.val = 10)
    (hd : ∀ ω ∈ μ.support, degreeOf (g ω).logn.val = deg)
    (hr : ∀ ω ∈ μ.support, streamDelivers (r ω) (tape ω))
    (hl : ∀ ω ∈ μ.support, blockBytes ≤ (tape ω).length)
    (hu : μ.map (fun ω => Block640.ofList ((tape ω).take blockBytes)) = uniformBlock) :
    μ.map (fun ω => observe π (g ω) (r ω)) = (blockDist deg (policy π)).map Result.ok := by
  rw [readerBlock_law μ deg π g r tape hg hd hr hl, hu,
    ← FalconQ64.Math.IndependentBlockDist.uniform_block_dist_holds deg (policy π), PMF.map_comp]
  rfl

/-- Start from an actual extracted call to signing.xof. -/
noncomputable def xofObserve (π : WordPolicy) (g : signing.LeafGroup)
    (parts : Slice (Slice Std.U8)) : Result (List ℤ) := do
  let r ← signing.xof parts
  observe π g r

/-- The external XOF model identifies the bytes read by the calls. This
equation does not treat a deterministic hash output as uniform randomness. -/
theorem xofObserve_eq (X : List ℕ → ℕ → ℕ) (hx : XofStreams X) (π : WordPolicy)
    (g : signing.LeafGroup) (parts : Slice (Slice Std.U8))
    (hg : g.logn.val = 9 ∨ g.logn.val = 10) :
    xofObserve π g parts = extractedBlock (degreeOf g.logn.val) π g.cells
      (Block640.ofList (FalconQ64.Spec.SignLoop.prefixBytes
        (X (parts.val.flatMap fun p => bytesOf p.val)) blockBytes)) := by
  obtain ⟨r, he, hs⟩ := hx parts
  have h := streams_streamDelivers hs blockBytes
  have heq := observe_eq_extractedBlock π g r _ hg h (by rw [length_prefixBytes])
  rw [List.take_of_length_le (by rw [length_prefixBytes])] at heq
  rw [xofObserve, he, bind_ok]
  exact heq

end FalconQ64.Refine.IndependentStream
