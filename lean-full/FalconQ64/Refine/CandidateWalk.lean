/-
Couple the actual sample_pair result to all the extracted per-pair draws and
one selected physical input. The observers replay pure Aeneas evaluations
on a common initial reader. They neither add reads to the signature run nor
condition on success. In particular, a normal range failure retains the
coordinates written by Rust and the same fixed-length tape consumption.
-/
import FalconQ64.Refine.CandidateWord
import FalconQ64.Refine.WalkTotal

set_option autoImplicit false

namespace FalconQ64.Refine.CandidateWalk

open Aeneas Aeneas.Std Result
open falcon_scalar FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (streamDelivers directCodeTables)
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Math.CandidateDist (fxCenter)
open FalconQ64.Refine.CandidateReader (path path_eq Source)
open FalconQ64.Refine.CandidateBlock (candPath candPath_dist directStreamLen distQd)
open FalconQ64.Refine.CandidateInputs (wordAt joint)
open FalconQ64.Refine.CandidateWord (Prior Sample Low Context seen low model)
open FalconQ64.Refine.WalkTotal (Input pathView coordinates sample_pair_total)
open scoped ENNReal

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey} {Ω : Type}

/-- Start with the group created inside sample_pair. -/
theorem initial (I : Input t) :
    ∃ gr, signing.LeafGroup.new I.key.logn = ok gr ∧ gr.logn.val = t.logn := by
  exact ⟨WalkSampler.initialGroup I.key.logn, rfl, I.keyView.1⟩

/-- At each of the two trees the descending cursor is decremented
before taking its complement. The extracted mask yields the pair used by
the observer, and the two internal positions are the consecutive cells. -/
theorem cursor_index {n : ℕ} (hn : n = 512 ∨ n = 1024) (i : Fin (2*n)) (cursor : Std.Usize)
    (hc : cursor.val = n/2 - 1 - (i.val % n)/2) :
    direct_group.PAIR_MASK = ok WalkSampler.pairMask ∧
      ((~~~cursor) &&& WalkSampler.pairMask).val = CandidateReader.slot i ∧
      2 * ((~~~cursor) &&& WalkSampler.pairMask).val + i.val % 2 =
        i.val % direct_group.BLOCK_DRAWS.val := by
  refine ⟨DirectWalkLeaf.pair_mask_eq, ?_⟩
  rw [DirectWalkLeaf.slot_code, hc]
  have he : direct_group.BLOCK_DRAWS.val = 2 * WalkSampler.pairsPerBlock := by
    simp [direct_group.BLOCK_DRAWS, WalkSampler.pairsPerBlock]
  have hp : CandidateBlock.positions = 2 * WalkSampler.pairsPerBlock := by decide
  rw [he, CandidateReader.slot, hp]
  rcases hn with h | h <;> subst n <;> simp only [WalkSampler.pairsPerBlock] <;> omega

/-- Both trees start at a refill and the second one continues exactly
where the first tree left off. -/
theorem tree_boundary {n : ℕ} (hn : n = 512 ∨ n = 1024) :
    CandidateReader.slot 0 = 0 ∧ CandidateReader.slot n = 0 ∧
      2 * CandidateReader.block n = CandidateBlock.candBlocks n := by
  rcases hn with h | h <;> subst n <;> decide

abbrev Output := Option Unit × List ℤ
abbrev Record := List ℤ × Sample × Output

/-- The observed draw path and input are paired with the return and
writes of the translated sample_pair on the identical initial reader. -/
noncomputable def execute (hs : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (i : Fin (2 * t.n)) (r : shake.Shake256Reader) : Result Record := do
  let gr ← signing.LeafGroup.new I.key.logn
  let zs ← path hs I.target gr r
  let w ← wordAt hs I.target i gr r
  let out ← signing.sample_pair I.key I.z0 I.z1 I.buffers r
  ok (zs, w, out.1, coordinates t.n out.2.1 out.2.2.1)

noncomputable def record (I : Input t) (i : Fin (2 * t.n)) (u : List ℕ) : Record :=
  let zs := candPath directCodeTables t I.target u
  (zs, model directCodeTables t I.target i u, pathView t I.target zs)

/-- The exact suffix of the actual run, including the case in which the
integer-part test fails. Neither the candidate nor sample_pair is assumed
to have returned. -/
theorem coupled (hs : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (i : Fin (2 * t.n)) (r : shake.Shake256Reader) (u tail : List ℕ)
    (hu : u.length = directStreamLen t.n) (hr : streamDelivers r (u ++ tail)) :
    ∃ flag z0 z1 buf r',
      signing.sample_pair I.key I.z0 I.z1 I.buffers r = ok (flag, z0, z1, buf, r') ∧
      streamDelivers r' tail ∧ (flag, coordinates t.n z0 z1) = (record I i u).2.2 ∧
      execute hs I i r = ok (record I i u) := by
  obtain ⟨gr, hnew, hg⟩ := initial I
  obtain ⟨flag, z0, z1, buf, r', he, hsuf, _, _, _, hv⟩ := sample_pair_total hs I r u tail hu hr
  refine ⟨flag, z0, z1, buf, r', he, hsuf, hv, ?_⟩
  rw [execute, hnew, bind_ok, path_eq hs I.target gr r u tail hg hr hu, bind_ok,
    CandidateWord.read hs I.target i gr r u tail hg hr hu, bind_ok, he, bind_ok]
  exact congrArg Result.ok (Prod.ext rfl (Prod.ext rfl hv))

theorem execute_eq (hs : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (i : Fin (2 * t.n)) (r : shake.Shake256Reader) (u tail : List ℕ)
    (hu : u.length = directStreamLen t.n) (hr : streamDelivers r (u ++ tail)) :
    execute hs I i r = ok (record I i u) := by
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := coupled hs I i r u tail hu hr
  exact he

/-- No premise about groups, successful walks, draws, or output laws.
Only the consumed input prefix has a specified distribution. -/
structure Tapes (Ω : Type) (t : Storage.ExpandedKey) where
  law : PMF Ω
  reader : Ω → shake.Shake256Reader
  tape : Ω → List ℕ
  tail : Ω → List ℕ
  delivers : ∀ ω ∈ law.support, streamDelivers (reader ω) (tape ω ++ tail ω)
  uniform : law.map tape = streamDist (directStreamLen t.n)

noncomputable def Tapes.source (src : Tapes Ω t) (I : Input t) : Source Ω t where
  law := src.law
  group := fun _ => (initial I).choose
  reader := src.reader
  tape := src.tape
  tail := src.tail
  logn := fun _ _ => (initial I).choose_spec.2
  delivers := src.delivers
  uniform := src.uniform

noncomputable def distribution (hs : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (src : Tapes Ω t) (i : Fin (2 * t.n)) : PMF (Result Record) :=
  src.law.map (execute hs I i ∘ src.reader)

theorem distribution_eq (hs : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (src : Tapes Ω t) (i : Fin (2 * t.n)) :
    distribution hs I src i = ((streamDist (directStreamLen t.n)).map (record I i)).map Result.ok :=
  (src.source I).transfer_ok _ _ (fun ω hω =>
    execute_eq hs I i _ _ _ ((src.source I).length ω hω) (src.delivers ω hω))

/-- The actual Rust writes and flag jointly with the virtual path. -/
def report (r : Result Record) : Result (List ℤ × Output) := do
  let e ← r
  ok (e.1, e.2.2)

theorem report_law (hs : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (src : Tapes Ω t) (i : Fin (2 * t.n)) :
    (distribution hs I src i).map report =
      (distQd directCodeTables t I.target).map (fun zs => ok (zs, pathView t I.target zs)) := by
  rw [distribution_eq, ← candPath_dist hs I.target, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  congr 1
  funext u
  simp only [Function.comp_apply, report, bind_ok]
  rfl

/-- Keep the complete prior virtual path, its current center and the
sampled input. No later output or flag is part of this conditioning. -/
noncomputable def inputView {α : Type} (I : Input t) (i : Fin (2 * t.n))
    (obs : Prior → Sample → α) (r : Result Record) : Result α := do
  let e ← r
  let pre := e.1.take i
  ok (obs (pre, fxCenter directCodeTables t I.target pre) e.2.1)

theorem input_law {α : Type} (hs : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (src : Tapes Ω t) (i : Fin (2 * t.n)) (obs : Prior → Sample → α) :
    (distribution hs I src i).map (inputView I i obs) =
      joint hs I.target (src.source I) i obs := by
  unfold distribution joint
  rw [PMF.map_comp]
  unfold PMF.map
  refine Math.DirectTransfer.bind_congr_support _ _ _ fun ω hω => ?_
  have hu := (src.source I).length ω hω
  have hr := src.delivers ω hω
  have hg := (src.source I).logn ω hω
  apply congrArg PMF.pure
  simp only [Function.comp_apply]
  erw [execute_eq hs I i _ _ _ hu hr, inputView, bind_ok, path_eq hs I.target _ _ _ _ hg hr hu,
    bind_ok, CandidateWord.read hs I.target i _ _ _ _ hg hr hu, bind_ok]
  rfl

/-- Conditional low-word law for the run that includes the actual
sample_pair. In shared mode the context contains the remaining count and
the law at count zero is a point mass. In independent80 the context ends
at the high 16 bits and the law is uniform at every position. -/
theorem low_given_prefix (hs : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (src : Tapes Ω t) (i : Fin (2 * t.n)) (y : Context)
    (hy : (distribution hs I src i).map (inputView I i seen) (ok y) ≠ 0) (a : Low) :
    (distribution hs I src i).map (inputView I i (fun z w => (seen z w, low w))) (ok (y, a)) /
      (distribution hs I src i).map (inputView I i seen) (ok y) = CandidateWord.law y a := by
  rw [input_law] at hy
  rw [input_law, input_law]
  exact CandidateWord.low_given_prefix hs I.target (src.source I) i y hy a

end FalconQ64.Refine.CandidateWalk
