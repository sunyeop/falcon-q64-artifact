/-
The independent80 input law at every coordinate of an entire candidate.
The observer uses the group returned by the extracted pair containing
the coordinate. In particular the low word comes from the extracted
direct_group.low_word applied to the retained byte array.
-/
import FalconQ64.Refine.CandidateReader
import FalconQ64.Math.IndependentHistory

set_option autoImplicit false

namespace FalconQ64.Refine.CandidateInputs

open Aeneas Aeneas.Std Result
open falcon_scalar FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Spec.DirectSigner (streamDelivers)
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.IndependentSigner (directStreamLen)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.DirectGroup (uniformPMF)
open FalconQ64.Math.CandidateDist (fxCenter)
open FalconQ64.Math.IndependentCandidate (blockAt highStart lowStart prefix_on_tape lowWord_on_tape
  linearTape80 prior80 priorPrefix80)
open FalconQ64.Refine.CandidateReader
open FalconQ64.Refine.IndependentWords (Word80 position position_val high high_eq readWord readWord_eq)
open scoped ENNReal

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey} {Ω : Type}

/-- The group index used by low_word and the predecoded cell at the same position. -/
def index (i : ℕ) : Fin 64 := ⟨i % positions, Nat.mod_lt _ (by decide : 0 < positions)⟩

theorem index_slot (i : ℕ) : (index i).val = 2 * slot i + i % 2 := by
  have h := (coordinate i).1
  have d := Nat.div_add_mod i positions
  unfold block at h
  change i % positions = _
  omega

/-- A second path construction starts each block after consuming the
preceding one. The two observers agree on the very same reader. -/
theorem path_agrees (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (u tail : List ℕ) (hg : group.logn.val = t.logn) (hr : streamDelivers r (u ++ tail))
    (hu : u.length = directStreamLen t.n) :
    path hs tg group r = IndependentPath.readPath hs tg group r := by
  rw [path_eq hs tg group r u tail hg hr hu, IndependentPath.readPath_eq hs tg group r u tail hg hu hr]

/-- The position in the returned array, the decoded cells, and the exact
original byte ranges for both the header and low-word load. -/
theorem reads_at (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (i : Fin (2 * t.n)) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (u tail : List ℕ) (hg : group.logn.val = t.logn) (hr : streamDelivers r (u ++ tail))
    (hu : u.length = directStreamLen t.n) :
    ∃ zs gr rr lo, inspect hs tg i group r = ok (zs, gr, rr) ∧
      streamDelivers rr (u.drop (blockBytes * (block i + 1)) ++ tail) ∧
      IndependentSigner.CellsDecoded (Storage.degreeOf t.logn) gr.bytes gr.cells ∧
      direct_group.low_word gr.bytes (position (index i)) = ok lo ∧
      (high gr.bytes (index i)).val = Storage.leValue
        ((List.range 2).map fun j => u.getD (highStart i + j) 0 % 256) ∧
      lo.val = Storage.leValue ((List.range 8).map fun j => u.getD (lowStart i + j) 0 % 256) := by
  obtain ⟨gr, rr, he, _, hsuf, hb, hd, _⟩ := inspect_eq hs tg i group r u tail hg hr hu
  obtain ⟨lo, hread, hv⟩ := IndependentGroup.low_word_spec_holds gr.bytes (position (index i))
    (by rw [position_val]; exact (index i).isLt)
  change Block640.ofArray gr.bytes = blockAt u (i.val / positions) at hb
  refine ⟨_, gr, rr, lo, he, hsuf, hd, hread, ?_, ?_⟩
  · rw [high_eq, hb]
    exact prefix_on_tape u i
  · rw [hv, position_val, hb]
    exact lowWord_on_tape u i

/-- Join the two read fields of the actual returned group. -/
noncomputable def wordAt (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (i : Fin (2 * t.n)) (group : signing.LeafGroup) (r : shake.Shake256Reader) :
    Result Word80 := do
  let state ← inspect hs tg i group r
  readWord state.2.1.bytes (index i)

theorem wordAt_eq (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (i : Fin (2 * t.n)) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (u tail : List ℕ) (hg : group.logn.val = t.logn) (hr : streamDelivers r (u ++ tail))
    (hu : u.length = directStreamLen t.n) :
    wordAt hs tg i group r = ok (linearTape80 (2 * t.n) u i) := by
  obtain ⟨gr, rr, he, _, _, hb, _⟩ := inspect_eq hs tg i group r u tail hg hr hu
  change Block640.ofArray gr.bytes = blockAt u (i.val / positions) at hb
  rw [wordAt, he, bind_ok]
  dsimp only
  rw [readWord_eq, hb]
  rfl

/-- All 2n extracted word reads have the product law, even when the initial
group or reader suffix depends on the sampler's random bytes. -/
theorem wordAt_product (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) (x : Fin (2 * t.n) → Word80) :
    src.law.map (fun ω i => wordAt hs tg i (src.group ω) (src.reader ω)) (fun i => ok (x i)) =
      ∏ i : Fin (2 * t.n), uniformPMF Word80 (x i) := by
  let tag : (Fin (2 * t.n) → Word80) → Fin (2 * t.n) → Result Word80 := fun d i => ok (d i)
  have he := src.transfer (fun ω i => wordAt hs tg i (src.group ω) (src.reader ω))
    (tag ∘ linearTape80 (2 * t.n)) (fun ω hω => funext fun i =>
      wordAt_eq hs tg i _ _ _ _ (src.logn ω hω) (src.delivers ω hω) (src.length ω hω))
  rw [he, ← PMF.map_comp, PMF.map_apply, tsum_eq_single x]
  · rw [ite_eq_left rfl]
    exact Math.IndependentCandidate.candidate_inputs_product t.n (degree hs) x
  · intro y hy
    refine ite_eq_right (fun hxy => hy ?_)
    exact funext fun i => Result.ok_injective (congrFun hxy i).symm

/-- Joint observation from a common initial reader. The prior consists of
the earlier lifted leaf outputs and the center recomputed from them. The
second argument of F is the retained block's physical input at i. -/
noncomputable def joint {α : Type} (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) (i : Fin (2 * t.n))
    (F : (List ℤ × ℤ) → Word80 → α) : PMF (Result α) :=
  src.law.map fun ω => do
    let zs ← path hs tg (src.group ω) (src.reader ω)
    let w ← wordAt hs tg i (src.group ω) (src.reader ω)
    let pre := zs.take i
    ok (F (pre, fxCenter S t tg pre) w)

theorem joint_apply {α : Type} (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) (i : Fin (2 * t.n))
    (obs : (List ℤ × ℤ) → Word80 → α) (a : α) :
    joint hs tg src i obs (ok a) =
      (streamDist (directStreamLen t.n)).map
        (fun u => obs (prior80 S t tg i u) (linearTape80 (2 * t.n) u i)) a := by
  unfold joint
  rw [← mass_ok _ a]
  refine congrArg (fun p : PMF (Result α) => p (ok a)) (src.transfer_ok _ _ ?_)
  intro ω hω
  rw [path_eq hs tg _ _ _ _ (src.logn ω hω) (src.delivers ω hω) (src.length ω hω), bind_ok,
    wordAt_eq hs tg i _ _ _ _ (src.logn ω hω) (src.delivers ω hω) (src.length ω hω), bind_ok]
  rfl

/-- Given all earlier outputs of the extracted pairs and the resulting
center, every 80-bit value has its exact uniform conditional mass. -/
theorem input_given_history (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) (i : Fin (2 * t.n)) (y : List ℤ × ℤ)
    (hy : joint hs tg src i (fun z _ => z) (ok y) ≠ 0) (w : Word80) :
    joint hs tg src i Prod.mk (ok (y, w)) / joint hs tg src i (fun z _ => z) (ok y) =
      ((2 : ℝ≥0∞) ^ 80)⁻¹ := by
  rw [joint_apply] at hy
  rw [joint_apply, joint_apply]
  exact Math.IndependentCandidate.input_given_history S t tg (degree hs) i y hy w

/-- Even after observing the particular 16-bit prefix, the low word read
by the extracted code remains uniform at this position of this candidate. -/
theorem low_given_prefix (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) (i : Fin (2 * t.n)) (y : (List ℤ × ℤ) × Fin (2 ^ 16))
    (hy : joint hs tg src i (fun z w => (z, (pack80.symm w).1)) (ok y) ≠ 0) (lo : Fin (2 ^ 64)) :
    joint hs tg src i (fun z w => ((z, (pack80.symm w).1), (pack80.symm w).2)) (ok (y, lo)) /
      joint hs tg src i (fun z w => (z, (pack80.symm w).1)) (ok y) =
        ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
  rw [joint_apply] at hy
  rw [joint_apply, joint_apply]
  exact Math.IndependentCandidate.low_given_prefix S t tg (degree hs) i y hy lo

end FalconQ64.Refine.CandidateInputs
