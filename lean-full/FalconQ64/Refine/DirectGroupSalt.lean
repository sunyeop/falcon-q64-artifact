/-
The public 40-byte salt and the first shared block of an attempt. The
block policy may depend on both the salt and previously returned integers.
This isolates the two SHAKE reads and the extracted leaf calls. Hash-to-point,
the rest of the walk, and retry control flow belong to separate statements.
-/
import FalconQ64.Refine.DirectGroupSource
import FalconQ64.Spec.DirectSignerCommon

set_option autoImplicit false
open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.DirectGroupSalt

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner
open FalconQ64.Refine.DirectGroupBlock FalconQ64.Refine.DirectGroupSource

abbrev SaltPolicy := List ℕ → Policy

/-- Both external reads, without any use of a leaf output. -/
noncomputable def inputs (r : shake.Shake256Reader) (buf : Slice Std.U8) :
    Result (List ℕ × Block376) := do
  let z ← shake.Shake256Reader.read r buf
  let b ← readBlock z.1
  ok (bytesOf z.2.val, b)

/-- The same salt read followed by Rust initialization and all 64 pairs. -/
noncomputable def saltAndBlock (deg : Degree) (π : SaltPolicy)
    (r : shake.Shake256Reader) (buf : Slice Std.U8) : Result (List ℕ × List ℤ) := do
  let z ← shake.Shake256Reader.read r buf
  let s := bytesOf z.2.val
  let xs ← sample deg (π s) z.1
  ok (s, xs)

def output (deg : Degree) (π : SaltPolicy) (p : List ℕ × Block376) : List ℕ × List ℤ :=
  (p.1, runBlock deg (π p.1) p.2)

theorem saltAndBlock_factor (deg : Degree) (π : SaltPolicy) (hπ : ∀ s, WordInputs (π s))
    (r : shake.Shake256Reader) (buf : Slice Std.U8) :
    saltAndBlock deg π r buf = (inputs r buf >>= fun p => ok (output deg π p)) := by
  have hs := fun s => sample_eq deg (π s) (hπ s)
  have he := fun s => execute_ok deg (π s) (hπ s)
  simp only [saltAndBlock, inputs, hs, he, bind_tc_eq, Std.bind_assoc, bind_ok, output]

def firstInputs (tape : List ℕ) : List ℕ × Block376 :=
  (tape.take saltLen, Block376.ofList ((tape.drop saltLen).take blockBytes))

/-- The consumed bytes are exactly positions 0 to 39 and 40 to 415. -/
theorem inputs_stream (r : shake.Shake256Reader) (buf : Slice Std.U8) (tape : List ℕ)
    (hb : buf.length = saltLen) (hr : streamDelivers r tape)
    (hl : saltLen + blockBytes ≤ tape.length) :
    inputs r buf = ok (firstInputs tape) := by
  obtain ⟨r', out, ho, -, hv, hs⟩ := streamDelivers_read hr buf (by omega)
  rw [hb] at hv hs
  have hlen : blockBytes ≤ (tape.drop saltLen).length := by rw [List.length_drop]; omega
  simp only [inputs, ho, bind_ok, readBlock_stream r' _ hs hlen, hv, firstInputs]

theorem xof_saltAndBlock (X : List ℕ → ℕ → ℕ) (hx : XofStreams X)
    (deg : Degree) (π : SaltPolicy) (hπ : ∀ s, WordInputs (π s))
    (parts : Slice (Slice Std.U8)) (buf : Slice Std.U8) (hb : buf.length = saltLen) :
    let tape := SignLoop.prefixBytes (X (parts.val.flatMap fun p => bytesOf p.val))
      (saltLen + blockBytes)
    (do let r ← signing.xof parts
        saltAndBlock deg π r buf) = ok (output deg π (firstInputs tape)) := by
  obtain ⟨r, he, hs⟩ := hx parts
  have hread := inputs_stream r buf _ hb (streams_streamDelivers hs (saltLen + blockBytes))
    (length_prefixBytes _ _).ge
  rw [he, bind_ok, saltAndBlock_factor _ _ hπ, hread, bind_tc_ok]

/-- The hypothesis only concerns the law of the salt and the 376 input
bytes, with successful reads. The salt distribution itself is arbitrary. -/
theorem saltAndBlock_dist {Ω : Type} (μ : PMF Ω) (ρ : PMF (List ℕ)) (deg : Degree)
    (π : SaltPolicy) (hπ : ∀ s, WordInputs (π s)) (r : Ω → shake.Shake256Reader)
    (buf : Ω → Slice Std.U8)
    (hu : μ.map (fun ω => inputs (r ω) (buf ω)) =
      ρ.bind fun s => uniformBlock.map fun b => ok (s, b)) :
    μ.map (fun ω => saltAndBlock deg π (r ω) (buf ω)) =
      ρ.bind fun s => (blockDist deg (π s)).map fun xs => ok (s, xs) := by
  let f : Result (List ℕ × Block376) → Result (List ℕ × List ℤ) :=
    fun z => z >>= fun p => ok (output deg π p)
  have he : (fun ω => saltAndBlock deg π (r ω) (buf ω)) =
      f ∘ (fun ω => inputs (r ω) (buf ω)) :=
    funext fun ω => saltAndBlock_factor deg π hπ _ _
  rw [he, ← PMF.map_comp, hu, PMF.map_bind]
  apply congrArg (fun k => ρ.bind k)
  funext s
  rw [← Math.DirectBlockDist.uniform_block_dist_holds, PMF.map_comp, PMF.map_comp]
  apply congrArg (fun k => uniformBlock.map k)
  funext b
  exact bind_ok (s, b) (fun p => ok (output deg π p))

end FalconQ64.Refine.DirectGroupSalt
