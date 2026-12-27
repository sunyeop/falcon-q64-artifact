/-
A signature attempt reads its 40-byte salt before drawing the first block.
Keep the salt in the output and allow the entire leaf policy to depend on it.
These statements concern the read and leaf calls in isolation. Hash-to-point,
candidate checks and retries are handled by the signing proofs.
-/
import FalconQ64.Refine.IndependentStream

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentSalt

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Storage (degreeOf)
open FalconQ64.Spec.DirectSigner (bytesOf streamDelivers streamDelivers_read XofStreams
  streams_streamDelivers length_prefixBytes)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Refine.IndependentLaw
open FalconQ64.Refine.IndependentReader (observe)
open FalconQ64.Refine.IndependentStream (observe_eq_extractedBlock map_eq_on_support)

abbrev SaltPolicy := List ℕ → WordPolicy

def inputs (tape : List ℕ) : List ℕ × Block640 :=
  (tape.take 40, Block640.ofList ((tape.drop 40).take blockBytes))

noncomputable def saltAndBlock (π : SaltPolicy) (g : signing.LeafGroup)
    (r : shake.Shake256Reader) (buf : Slice Std.U8) : Result (List ℕ × List ℤ) := do
  let data ← shake.Shake256Reader.read r buf
  let salt := bytesOf data.2.val
  let zs ← observe (π salt) g data.1
  ok (salt, zs)

/-- Only delivery of the first 680 bytes is needed. The original salt
buffer and the initial contents of the leaf group are unrestricted. -/
theorem saltAndBlock_eq (π : SaltPolicy) (g : signing.LeafGroup) (r : shake.Shake256Reader)
    (buf : Slice Std.U8) (tape : List ℕ) (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hb : buf.length = 40) (hr : streamDelivers r tape) (hl : 40 + blockBytes ≤ tape.length) :
    saltAndBlock π g r buf = ok ((inputs tape).1,
      runBlock (degreeOf g.logn.val) (policy (π (inputs tape).1)) (inputs tape).2) := by
  obtain ⟨r', out, hread, _, hval, hrest⟩ := streamDelivers_read hr buf (by omega)
  rw [hb] at hval hrest
  have hlen : blockBytes ≤ (tape.drop 40).length := by rw [List.length_drop]; omega
  rw [saltAndBlock, hread, bind_ok]
  dsimp only
  rw [hval, observe_eq_extractedBlock _ _ _ _ hg hrest hlen, extractedBlock_eq, bind_ok]
  rfl

/-- Starting with the XOF call and its first salt read, the remaining
reader supplies bytes 40 through 679 to the actual leaf calls. -/
theorem xof_saltAndBlock_eq (X : List ℕ → ℕ → ℕ) (hx : XofStreams X) (π : SaltPolicy)
    (g : signing.LeafGroup) (parts : Slice (Slice Std.U8)) (buf : Slice Std.U8)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10) (hb : buf.length = 40) :
    let tape := FalconQ64.Spec.SignLoop.prefixBytes
      (X (parts.val.flatMap fun p => bytesOf p.val)) (40 + blockBytes)
    (do
      let r ← signing.xof parts
      saltAndBlock π g r buf) = ok ((inputs tape).1,
        runBlock (degreeOf g.logn.val) (policy (π (inputs tape).1)) (inputs tape).2) := by
  obtain ⟨r, he, hs⟩ := hx parts
  rw [he, bind_ok]
  exact saltAndBlock_eq π g r buf _ hg hb (streams_streamDelivers hs (40 + blockBytes))
    (by rw [length_prefixBytes])

/-- The ideal input hypothesis is purely about the salt and the next
640 bytes. In particular its statement is independent of any leaf outputs.
A salt-dependent adaptive policy need not be independent of the salt. -/
theorem saltAndBlock_dist {Ω : Type} (μ : PMF Ω) (ρ : PMF (List ℕ)) (deg : Degree)
    (π : SaltPolicy) (g : Ω → signing.LeafGroup) (r : Ω → shake.Shake256Reader)
    (buf : Ω → Slice Std.U8) (tape : Ω → List ℕ)
    (hg : ∀ ω ∈ μ.support, (g ω).logn.val = 9 ∨ (g ω).logn.val = 10)
    (hd : ∀ ω ∈ μ.support, degreeOf (g ω).logn.val = deg)
    (hb : ∀ ω ∈ μ.support, (buf ω).length = 40)
    (hr : ∀ ω ∈ μ.support, streamDelivers (r ω) (tape ω))
    (hl : ∀ ω ∈ μ.support, 40 + blockBytes ≤ (tape ω).length)
    (hu : μ.map (inputs ∘ tape) = ρ.bind fun s => uniformBlock.map (Prod.mk s)) :
    μ.map (fun ω => saltAndBlock π (g ω) (r ω) (buf ω)) =
      ρ.bind fun s => (blockDist deg (policy (π s))).map fun zs => Result.ok (s, zs) := by
  let evaluate (b : List ℕ × Block640) : Result (List ℕ × List ℤ) :=
    Result.ok (b.1, runBlock deg (policy (π b.1)) b.2)
  have he : μ.map (fun ω => saltAndBlock π (g ω) (r ω) (buf ω)) =
      (μ.map (inputs ∘ tape)).map evaluate := by
    rw [PMF.map_comp]
    apply map_eq_on_support
    intro ω hω
    rw [saltAndBlock_eq π _ _ _ _ (hg ω hω) (hb ω hω) (hr ω hω) (hl ω hω), hd ω hω]
    rfl
  rw [he, hu, PMF.map_bind]
  apply congrArg (fun k => ρ.bind k)
  funext s
  rw [← FalconQ64.Math.IndependentBlockDist.uniform_block_dist_holds, PMF.map_comp, PMF.map_comp]
  rfl

end FalconQ64.Refine.IndependentSalt
