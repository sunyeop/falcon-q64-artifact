/-
Helpers for the traversal driven by a leaf oracle (`Spec.Walk.drive`, `driveTree`), used by the
pseudorandom stream analysis of the SamplerZAC signer (`Math.DirectCandidate`, `Math.DirectTransfer`).

Paper: `signing.tex` Algorithm `alg:sign`, the `Traverse` step (the `2n` leaf draws of a candidate).
Rust: `signing/mod.rs` `walk`, `walk_bottom`, `leaf`, `sample_pair` (through `Spec.Walk.drive`).

Statements.
* The center fraction handed to the leaf sampler is below `2^64` (`centerFrac_lt`).
* List and visit helpers (`k3_getD_take`, `k3_getD_shift`, `k3_centers_getD`), the support of
  `streamDist` (`streamDist_support_length`), `map_const'`.
* Leaf and node pieces of the traversal and the definitional unfoldings `driveTree_zero_eq`,
  `driveTree_succ_eq`.
* Consequences of `Storage.InRange` (`inRange_n`, `inRange_leaf`).
-/
import FalconQ64.Spec.WalkDist
import FalconQ64.Spec.Storage
import FalconQ64.Math.StreamDist
import FalconQ64.Math.Walk

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace FalconQ64.Math.StreamWalk

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.WalkDist Filter
open scoped ENNReal Topology

/-! ### The center fraction -/

/-- The center fraction handed to the sampler is below `H = 2^64`. -/
theorem centerFrac_lt (c : ℤ) : (c % 2 ^ 64).toNat < H := by
  have h1 := Int.emod_nonneg c (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
  have h2 := Int.emod_lt_of_pos c (by norm_num : (0 : ℤ) < 2 ^ 64)
  have hH : (H : ℤ) = 2 ^ 64 := by simp [H]
  have : ((c % 2 ^ 64).toNat : ℤ) = c % 2 ^ 64 := Int.toNat_of_nonneg h1
  omega

/-! ### Helpers -/

theorem k3_getD_take (l : List ℤ) (N j : ℕ) (h : j < N) : (l.take N).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Slot and center of a visit do not change under a coordinate shift. -/
theorem k3_getD_shift {α : Type} (l : List (Visit α)) (n i : ℕ) (dv : Visit α) :
    ((l.map fun v => { v with coord := n + v.coord }).getD i dv).slot = (l.getD i dv).slot ∧
    ((l.map fun v => { v with coord := n + v.coord }).getD i dv).center = (l.getD i dv).center := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> exact ⟨rfl, rfl⟩

/-- Center `i` of a traversal is the center of visit `i`. -/
theorem k3_centers_getD {α : Type} (A : Arith α) (n i : ℕ) (w : WalkOut α) :
    (w.centers n).getD i A.zero = ((w.visits n).getD i ⟨0, 0, A.zero⟩).center :=
  List.getD_map (w.visits n) ⟨0, 0, A.zero⟩ (fun v => v.center)

/-! #### Generic tools -/

theorem streamDist_support_length (n : ℕ) (l : List ℕ) (hl : l ∈ (streamDist n).support) :
    l.length = n ∧ ∀ b ∈ l, b < 256 := by
  rw [PMF.mem_support_iff, streamDist_apply] at hl
  by_contra hc
  exact hl (if_neg hc)

theorem map_const' {α β : Type} (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const p b

/-! #### Leaf and node pieces of the traversal (definitional unfoldings) -/

section Pieces
variable {α : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)

/-- Stored slot of the leaf at position `p`. -/
def leafSlot (p : ℕ) : ℕ := if tree then n / 2 + p else p

/-- Centers of the two coordinates of a leaf with input `t`. -/
def leafC0 (p : ℕ) (t : WalkPoly α) : α := A.center (t 0) (res (leafCoord n p))
def leafC1 (p : ℕ) (t : WalkPoly α) : α := A.center (t 1) (res (leafCoord n p + n / 2))

/-- The subtree result of a leaf with drawn integers `z0, z1`. -/
def leafOut (p : ℕ) (t : WalkPoly α) (z0 z1 : ℤ) : SubOut α :=
  { visits := [⟨leafCoord n p, leafSlot n tree p, leafC0 A n res p t⟩,
      ⟨leafCoord n p + n / 2, leafSlot n tree p, leafC1 A n res p t⟩]
    ret := fun i => if i = 0 then A.ret (leafC0 A n res p t) z0 else A.ret (leafC1 A n res p t) z1
    temps := [leafC0 A n res p t, leafC1 A n res p t, A.ret (leafC0 A n res p t) z0,
      A.ret (leafC1 A n res p t) z1] }

/-- Input of the even child of an internal node, given the odd child's result `R`. -/
def nodeTL (k d p : ℕ) (t : WalkPoly α) (R : SubOut α) : WalkPoly α := fun i =>
  if tree then A.sub ((A.split (2 ^ (k + 2)) t).1 i)
      (A.correct (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) R.ret i)
  else A.add ((A.split (2 ^ (k + 2)) t).1 i)
      (A.correct (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) R.ret i)

/-- Result of an internal node from its two children's results. -/
def nodeOut (k d p : ℕ) (t : WalkPoly α) (R L : SubOut α) : SubOut α :=
  let m := 2 ^ (k + 2)
  let ps := if tree then 2 ^ d - 1 - p else p
  let corr := A.correct m d ps R.ret
  let rL : WalkPoly α := fun i => if tree then A.add (L.ret i) (corr i) else A.sub (L.ret i) (corr i)
  { visits := R.visits ++ L.visits
    ret := A.merge m rL R.ret
    temps := A.splitT m t ++ R.temps ++ A.correctT m d ps R.ret ++
      (List.range (2 ^ (k + 1))).map (nodeTL A tree k d p t R) ++ L.temps ++
      (List.range (2 ^ (k + 1))).map rL ++ A.mergeT m rL R.ret }

theorem driveTree_zero_eq {σ : Type} (draw : σ → ℕ → α → Draw σ) (d p : ℕ) (t : WalkPoly α) (s : σ) :
    driveTree A n tree res draw 0 d p t s =
      match draw s (leafSlot n tree p) (leafC0 A n res p t) with
      | .stop => .stop
      | .stuck => .stuck
      | .ok z0 s1 =>
        match draw s1 (leafSlot n tree p) (leafC1 A n res p t) with
        | .stop => .stop
        | .stuck => .stuck
        | .ok z1 s2 => .ok (leafOut A n tree res p t z0 z1) [z0, z1] s2 := rfl

theorem driveTree_succ_eq {σ : Type} (draw : σ → ℕ → α → Draw σ) (k d p : ℕ) (t : WalkPoly α)
    (s : σ) :
    driveTree A n tree res draw (k + 1) d p t s =
      match driveTree A n tree res draw k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2 s with
      | .stop => .stop
      | .stuck => .stuck
      | .ok R zR s1 =>
        match driveTree A n tree res draw k (d + 1) (2 * p) (nodeTL A tree k d p t R) s1 with
        | .stop => .stop
        | .stuck => .stuck
        | .ok L zL s2 => .ok (nodeOut A tree k d p t R L) (zR ++ zL) s2 := rfl

end Pieces

/-! #### Deterministic helpers -/

theorem inRange_n (t : Storage.ExpandedKey) (hin : Storage.InRange t) :
    t.n = 2 ^ (t.logn - 1 + 1) ∧ t.leaves.length = t.n := by
  refine ⟨?_, hin.2.2.2.2.2.1⟩
  unfold Storage.ExpandedKey.n
  rcases hin.1 with h | h <;> rw [h]

theorem inRange_leaf (t : Storage.ExpandedKey) (hin : Storage.InRange t) (slot : ℕ)
    (hs : slot < t.n) :
    (isigmaBounds (Storage.degreeOf t.logn)).1 ≤ t.leaves.getD slot 0 ∧
      t.leaves.getD slot 0 ≤ (isigmaBounds (Storage.degreeOf t.logn)).2 := by
  have hl := (inRange_n t hin).2
  have hmem : t.leaves.getD slot 0 ∈ t.leaves := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  exact hin.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hmem

end FalconQ64.Math.StreamWalk
