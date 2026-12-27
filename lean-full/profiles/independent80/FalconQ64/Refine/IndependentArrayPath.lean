/-
The whole independent80 leaf experiment with concrete Rust arrays.
Every input is a list of 16 or 32 independently uniform 640-byte arrays.
The policy and integer lift are computed by the mathematical traversal.
The decoder and all pair calls are the extracted functions. No SHAKE
assumption is involved in the input-array theorems.
-/
import FalconQ64.Refine.IndependentPath

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentArrayPath

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (PolicyAdmitted streamDelivers)
open FalconQ64.Spec.DirectGroup (Policy)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.IndependentSigner (directStreamLen distQd attQd)
open FalconQ64.Math.DirectTransfer (polOf polOf_admitted liftZ bind_congr_support)
open FalconQ64.Math.IndependentCandidate (blockOut candFrom candBlocks candPath evalCandidate
  candPath_dist evalCandidate_dist ofList_append streamDist_block streamDist_add)
open FalconQ64.Refine.IndependentBound (wordPolicy codedBlock_eq)
open FalconQ64.Refine.IndependentLaw (Cells byteArray ofArray_byteArray byteArray_ofArray
  extractedBlock extractedSteps logn)
open FalconQ64.Refine.IndependentPath (readCandidate readCandidate_eq)

abbrev Bytes := Std.Array Std.U8 640#usize

/-- Inputs of the candidate experiment. These are independent draws from
the law whose concrete masses are computed by byteArray_uniform. -/
noncomputable def uniformArrays : ℕ → PMF (List Bytes)
  | 0 => PMF.pure []
  | b+1 => (uniformBlock.map byteArray).bind fun a => (uniformArrays b).map (a :: ·)

def splitArrays : ℕ → List ℕ → List Bytes
  | 0, _ => []
  | b+1, u => byteArray (Block640.ofList u) :: splitArrays b (u.drop blockBytes)

/-- Uniform arrays are exactly the result of splitting a uniform byte tape.
Each block conversion consumes eight low bytes per draw and the full header. -/
theorem split_uniform : ∀ b,
    (streamDist (blockBytes * b)).map (splitArrays b) = uniformArrays b
  | 0 => by rw [Nat.mul_zero, streamDist, PMF.pure_map]; rfl
  | b+1 => by
    rw [show blockBytes * (b+1) = blockBytes + blockBytes * b by ring,
      streamDist_add, PMF.map_bind, uniformArrays, ← split_uniform b,
      ← streamDist_block, PMF.bind_map, PMF.bind_map]
    refine bind_congr_support _ _ _ fun u hu => ?_
    have h := (Math.StreamWalk.streamDist_support_length _ _ hu).1
    simp only [Function.comp_apply, PMF.map_comp]
    apply congrArg (fun f => (streamDist (blockBytes * b)).map f)
    funext v
    simp only [Function.comp_apply, splitArrays, ofList_append u v h.ge, List.drop_left' h]

def arrayBlock (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) (init : Cells)
    (a : Bytes) : Result (List ℤ) := do
  let cells ← direct_group.decode_block a (logn deg) init
  extractedSteps (wordPolicy π hπ) (Block640.ofArray a) cells 32

theorem arrayBlock_eq (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) (init : Cells)
    (a : Bytes) :
    arrayBlock deg π hπ init a = ok (runBlock deg π (Block640.ofArray a)) := by
  have he := codedBlock_eq deg π hπ init (Block640.ofArray a)
  rw [extractedBlock, byteArray_ofArray] at he
  exact he

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- All decoder slots are overwritten before use, so the initial cells may
even depend on all earlier values. -/
noncomputable def arrayBlocks (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (init : List ℤ → Cells) : List ℤ → List Bytes → Result (List ℤ)
  | H, [] => ok H
  | H, a :: rest => do
    let zs ← arrayBlock _ (polOf S t tg H) (polOf_admitted hs tg H) (init H) a
    arrayBlocks hs tg init (H ++ liftZ S t tg H zs) rest

theorem arrayBlocks_eq (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (init : List ℤ → Cells) : ∀ (b : ℕ) (H : List ℤ) (u : List ℕ),
    arrayBlocks hs tg init H (splitArrays b u) = ok (candFrom S t tg b H u)
  | 0, _, _ => rfl
  | b+1, H, u => by
    rw [splitArrays, arrayBlocks, arrayBlock_eq, ofArray_byteArray, bind_ok,
      Math.CandidateDist.degOf_eq hs]
    exact arrayBlocks_eq hs tg init b (H ++ blockOut S t tg H (Block640.ofList u))
      (u.drop blockBytes)

noncomputable def arrayCandidate (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) (init : List ℤ → Cells) (bytes : List Bytes) : Result CandidateOutcome := do
  let zs ← arrayBlocks hs st.tg init [] bytes
  ok (candidateMap S t st zs)

theorem arrayCandidate_eq (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) (init : List ℤ → Cells) (u : List ℕ) :
    arrayCandidate hs st init (splitArrays (candBlocks t.n) u) = ok (evalCandidate S t st u) := by
  rw [arrayCandidate, arrayBlocks_eq, bind_ok]
  rfl

/-- The two extracted experiments agree on every valid tape and every
suffix, independently of the initial state of either decoder. -/
theorem arrayCandidate_reader (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) (init : List ℤ → Cells) (group : signing.LeafGroup)
    (r : shake.Shake256Reader) (u tail : List ℕ) (hg : group.logn.val = t.logn)
    (hu : u.length = directStreamLen t.n) (hr : streamDelivers r (u ++ tail)) :
    arrayCandidate hs st init (splitArrays (candBlocks t.n) u) = readCandidate hs st group r := by
  rw [arrayCandidate_eq, (readCandidate_eq hs st group r u tail hg hu hr).1]

theorem arrayPath_dist (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (init : List ℤ → Cells) :
    (uniformArrays (candBlocks t.n)).map (arrayBlocks hs tg init []) =
      (distQd S t tg).map Result.ok := by
  rw [← split_uniform, PMF.map_comp, ← candPath_dist hs tg, PMF.map_comp]
  apply congrArg (fun f => (streamDist (directStreamLen t.n)).map f)
  funext u
  exact arrayBlocks_eq hs tg init (candBlocks t.n) [] u

theorem arrayCandidate_dist (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) (init : List ℤ → Cells) :
    (uniformArrays (candBlocks t.n)).map (arrayCandidate hs st init) =
      (attQd S t st).map Result.ok := by
  rw [← split_uniform, PMF.map_comp, ← evalCandidate_dist hs st, PMF.map_comp]
  apply congrArg (fun f => (streamDist (directStreamLen t.n)).map f)
  exact funext (arrayCandidate_eq hs st init)

end FalconQ64.Refine.IndependentArrayPath
