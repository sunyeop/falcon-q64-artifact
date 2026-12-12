/-
`Refine.DirectWalk`: the traversal of the signer (`signing/mod.rs`: `walk`, `walk_bottom`, `leaf`,
`node_multipliers`, `adjust_branch`, with the walk state `WalkState`) refines the machine traversal
`Spec.Walk.driveTree (Spec.Fixed.fixedArith S et)` driven by the grouped direct leaf oracle
`Spec.DirectSigner.directDraw (Storage.degreeOf et.logn)`.

Structure (`walk_all`, by induction on the level): `walk` / `walk_bottom` at a node of `2^(k+1)`
words, depth `d`, position `p` are `driveTree … k d p`; the leaf group carries the key's `logn`
and inside a block it holds the decoded cells of the block; right child before left child;
`walk_bottom`'s two leaves are the generic recursion at level one. The code computes at run time
`zero = right_tree ∧ node = 2^d − 1` (the first path of the right tree, whose input is the zero
polynomial: the split is skipped, which is exact because the machine split of zero is zero,
`DirectWalkAux.split_zero`) and `need_output = right_tree ∨ node ≠ 0` (on the leftmost path of
the left tree the merge is skipped and the contents of `t` afterwards are NOT claimed). The
bit-reversed `j` is the output coordinate (`leafCoord`), the decreasing cursor the isigma slot,
`(!cursor) & 63` the pair slot (`n/2` is a multiple of 64, so slot 0, a fresh block, starts each half
tree). A bad center gives the integer part 0 in the written coordinate only: the draw, the
feedback and the reader progress are those of the oracle, and the flag `bad_center` of the walk
state records it.

The walk state is passed by mutable reference: each call returns the new state and a backward
function for its borrowed fields (`z`, reader, leaf group); `BackOK` (every backward function hands
these fields back unchanged) is part of the postcondition, so the final `z` is the field of the
returned state.

Buffer loops (`Refine.FixedBuffers`): `SplitSpec`, `MergeSpec`, `CorrectSpec` below are the
statements of `Refine.FixedBuffers`' `split_into_spec` / `split_body_spec`, `merge_corrected_spec` /
`merge_body_spec`, `correct_spec` / `correct_body_spec` with their per-word hypotheses discharged;
they are explicit hypotheses here (not axioms), instantiated in `Refine/DirectWalkInst.lean` with
the theorems of `Refine.FixedBuffersInst`. The leaf draw enters through
`Spec.DirectSigner.leafgroup_draw_spec` (hypothesis `hD`), the key reads through
`DirectWalkAux.node_multipliers_spec` and `DirectWalkAux.leaf_inv`, the per-word arithmetic
through `Refine.FixedLimb`.
-/
import FalconQ64.Refine.DirectWalkLeaf

open Aeneas Aeneas.Std Result

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace FalconQ64.Refine.DirectWalk
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner
open FalconQ64.Refine.FixedLimb (twVal twAt)
open FalconQ64.Refine.DirectWalkLeaf (mbad ZAfter GroupRel leaf_spec slice_set_getD BackOK)
open FalconQ64.Spec.Storage (ExpandedKey InRange)

/-! ### Hypotheses on the buffer loops (`Refine.FixedBuffers`) -/

/-- `FixedBuffers.split_body_spec` / `split_into_spec`: the two child polynomials are `Spec.Fixed.split`. -/
def SplitSpec (S : Tables)
    (op : Slice signing.fixed.TreeWord → Slice signing.fixed.TreeWord → Slice signing.fixed.TreeWord →
      Result (Slice signing.fixed.TreeWord × Slice signing.fixed.TreeWord)) : Prop :=
  ∀ (f f0 f1 : Slice signing.fixed.TreeWord) (hn : ℕ),
    (hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512)) →
    f.length = 2 * hn → f0.length = hn → f1.length = hn →
    ∃ g0 g1, op f f0 f1 = ok (g0, g1) ∧ g0.length = hn ∧ g1.length = hn ∧
      ∀ i < hn, twAt g0 i = (Spec.Fixed.split S (2 * hn) (twAt f)).1 i ∧
        twAt g1 i = (Spec.Fixed.split S (2 * hn) (twAt f)).2 i

/-- `FixedBuffers.merge_body_spec` / `merge_corrected_spec`: restore the left child with the
correction held in the first half of `f` (`FixedBuffers.restored`), then `Spec.Fixed.merge`. -/
def MergeSpec (S : Tables)
    (op : Slice signing.fixed.TreeWord → Slice signing.fixed.TreeWord → Slice signing.fixed.TreeWord →
      Bool → Result (Slice signing.fixed.TreeWord)) : Prop :=
  ∀ (f f0 f1 : Slice signing.fixed.TreeWord) (add_back : Bool) (hn : ℕ),
    (hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512)) →
    f.length = 2 * hn → f0.length = hn → f1.length = hn →
    ∃ f', op f f0 f1 add_back = ok f' ∧ f'.length = 2 * hn ∧
      ∀ i < 2 * hn, twAt f' i = Spec.Fixed.merge S (2 * hn)
        (fun i => Spec.Fixed.adjust (!add_back) (twAt f0 i) (twAt f i)) (twAt f1) i

/-- `FixedBuffers.correct_body_spec` / `correct_spec`: the correction from the 8-byte node cells
read from `gamma` is `Spec.Fixed.correct`. -/
def CorrectSpec (S : Tables)
    (op : Slice signing.fixed.TreeWord → Slice signing.fixed.TreeWord → Slice Std.U8 →
      Result (Slice signing.fixed.TreeWord)) : Prop :=
  ∀ (dst a : Slice signing.fixed.TreeWord) (gamma : Slice Std.U8)
    (t : Storage.ExpandedKey) (d p h : ℕ), h ≤ 256 → (h = 1 ∨ h % 2 = 0) →
    a.length = 2 * h → dst.length = 2 * h → 8 * h ≤ gamma.length →
    (∀ i < h, Spec.Storage.nodeOnline true
        (Spec.Storage.readNode true (Spec.Storage.segment (bytesOf gamma.val) (8 * i) 8)) =
          nodeWord t d p i) →
    ∃ dst', op dst a gamma = ok dst' ∧ dst'.length = 2 * h ∧
      ∀ i < 2 * h, twAt dst' i = Spec.Fixed.correct S t (4 * h) d p (twAt a) i

/-- All buffer hypotheses for the tables `S`. -/
structure BufferSpecs (S : Tables) : Prop where
  split_into : SplitSpec S signing.fixed.split_into
  split_body : SplitSpec S signing.fixed.split_body
  merge_corrected : MergeSpec S signing.fixed.merge_corrected
  merge_body : MergeSpec S signing.fixed.merge_body
  correct : CorrectSpec S signing.fixed.correct
  correct_body : CorrectSpec S signing.fixed.correct_body

/-! ### Postcondition of a subtree, bookkeeping lemmas -/

/-- Postcondition of `walk` / `walk_bottom` on the subtree at level `k`, position `p`, for the input
state `st`: the flag records every failed integer-part check, the tree side is kept, the leaf group
and reader follow the oracle, the cursor is down to `p·2^k`, the visited coordinates hold the
machine integers, the backward function hands the borrowed fields back, the lengths are kept, and
the returned polynomial is in `t` only when `need`. -/
def WalkPost (logn : ℕ) (st : signing.WalkState) (need : Bool) (k p : ℕ) (t work : Slice signing.fixed.TreeWord)
    (R : SubOut ℤ) (zR : List ℤ) (s' : DirectState)
    (r : signing.WalkState × (signing.WalkState → signing.WalkState) × Slice signing.fixed.TreeWord ×
      Slice signing.fixed.TreeWord) : Prop :=
  r.1.bad_center = (st.bad_center || mbad R.visits) ∧ r.1.right_tree = st.right_tree ∧
    GroupRel logn r.1.group r.1.stream s' ∧ r.1.cursor.val = p * 2 ^ k ∧
    ZAfter st.z r.1.z R.visits zR ∧ BackOK r.2.1 ∧ r.2.2.1.length = t.length ∧ r.2.2.2.length = work.length ∧
    (need = true → ∀ i < 2 ^ (k + 1), twAt r.2.2.1 i = R.ret i)

theorem ZAfter_out (z z' : Slice Std.I16) (vs : List (Visit ℤ)) (zs : List ℤ) (h : ZAfter z z' vs zs) :
    ∀ j, (∀ v ∈ vs, v.coord ≠ j) → z'.val.getD j 0#i16 = z.val.getD j 0#i16 := by
  intro j hj
  by_cases hjl : j < z.length
  · exact h.2.2 j hjl hj
  · have h1 : z.val.length ≤ j := by simp only [Slice.length] at hjl; omega
    have h2 : z'.val.length ≤ j := by have := h.1; simp only [Slice.length] at this; omega
    rw [List.getD_eq_default _ _ h1, List.getD_eq_default _ _ h2]

theorem ZAfter_append (z z1 z2 : Slice Std.I16) (vs1 vs2 : List (Visit ℤ)) (zs1 zs2 : List ℤ)
    (h1 : ZAfter z z1 vs1 zs1) (h2 : ZAfter z1 z2 vs2 zs2) (hl : zs1.length = vs1.length)
    (hd : ∀ v ∈ vs1, ∀ w ∈ vs2, w.coord ≠ v.coord) :
    ZAfter z z2 (vs1 ++ vs2) (zs1 ++ zs2) := by
  refine ⟨h2.1.trans h1.1, fun i hi => ?_, fun j hj hv => ?_⟩
  · by_cases hi1 : i < vs1.length
    · rw [List.getD_append _ _ _ _ hi1, List.getD_append _ _ _ _ (by omega)]
      have hmem : vs1.getD i ⟨0, 0, 0⟩ ∈ vs1 := by
        rw [List.getD_eq_getElem _ _ hi1]; exact List.getElem_mem _
      rw [ZAfter_out z1 z2 vs2 zs2 h2 _ (fun w hw => hd _ hmem w hw)]
      exact h1.2.1 i hi1
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl]
      exact h2.2.1 _ (by simp only [List.length_append] at hi; omega)
  · rw [h2.2.2 j (by rw [h1.1]; exact hj) (fun v hv' => hv v (List.mem_append_right _ hv')),
      h1.2.2 j hj (fun v hv' => hv v (List.mem_append_left _ hv'))]

theorem mbad_append (a b : List (Visit ℤ)) (bad : Bool) :
    ((bad || mbad a) || mbad b) = (bad || mbad (a ++ b)) := by
  simp [mbad, List.any_append, Bool.or_assoc]

/-- The prefix written back by an `index_mut` of a `RangeTo`: `twAt (setSlice! 0 c) i = twAt c i`
below the length of `c`. -/
theorem twAt_setSlice0 (s c t1 : Slice signing.fixed.TreeWord) (hc : c.length ≤ s.length)
    (ht1 : t1.val = s.val.setSlice! 0 c.val) (i : ℕ) (hi : i < c.length) : twAt t1 i = twAt c i := by
  have := FixedLimb.twAt_setSlice s 0 c.val i (by simpa using hc)
  rw [show twAt t1 i = twAt (s.setSlice! 0 c.val) i by unfold twAt; rw [ht1, Slice.setSlice!_val], this,
    if_pos ⟨Nat.zero_le _, by simpa using hi⟩, FixedLimb.twAt_eq]
  simp

theorem setSlice0_length (s c t1 : Slice signing.fixed.TreeWord) (ht1 : t1.val = s.val.setSlice! 0 c.val) :
    t1.length = s.length := by
  simp only [Slice.length, ht1, List.length_setSlice!]

/-- Disjointness of the coordinates of the right and left children of a node. -/
theorem children_disjoint {σ : Type} (A : Arith ℤ) (et : ExpandedKey) (hlog : et.logn = 9 ∨ et.logn = 10)
    (tree : Bool) (res : ℕ → ℤ) (draw : σ → ℕ → ℤ → Draw σ) (k d p : ℕ) (hpk : (p + 1) * 2 ^ (k + 1) ≤ et.n / 2)
    (tR tL : WalkPoly ℤ) (s s1 s1' s2 : σ) (Rr Lr : SubOut ℤ) (zR zL : List ℤ)
    (hR : driveTree A et.n tree res draw k (d + 1) (2 * p + 1) tR s = .ok Rr zR s1)
    (hL : driveTree A et.n tree res draw k (d + 1) (2 * p) tL s1' = .ok Lr zL s2) :
    ∀ v ∈ Rr.visits, ∀ w ∈ Lr.visits, w.coord ≠ v.coord := by
  have hn : et.n = 2 ^ et.logn := rfl
  obtain ⟨hLL, hn2⟩ := FalconQ64.Math.Walk.mw_leafLevel (et.logn - 1) et.n (by rw [hn]; congr 1; omega)
  intro v hv w hw
  obtain ⟨q, b1, b2, b3⟩ := DirectWalkAux.driveTree_coords _ _ _ _ _ k (d + 1) (2 * p + 1) _ _ _ _ _ hR v hv
  obtain ⟨q', c1, c2, c3⟩ := DirectWalkAux.driveTree_coords _ _ _ _ _ k (d + 1) (2 * p) _ _ _ _ _ hL w hw
  have e1 := (DirectWalkAux.range_split p k q).1 b1 b2
  have e2 := (DirectWalkAux.range_split p k q').2 c1 c2
  exact DirectWalkAux.coord_ne et.n (et.logn - 1) hLL hn2 q' q (by rw [← hn2]; omega) (by rw [← hn2]; omega)
    (by have : (2 * p) * 2 ^ k ≤ q' := c1; have : q' < (2 * p + 1) * 2 ^ k := c2
        have : (2 * p + 1) * 2 ^ k ≤ q := b1; omega) _ _ c3 b3

/-- The residues of the left child are untouched by the right child. -/
theorem left_res {σ : Type} (A : Arith ℤ) (et : ExpandedKey) (hlog : et.logn = 9 ∨ et.logn = 10)
    (tree : Bool) (res : ℕ → ℤ) (draw : σ → ℕ → ℤ → Draw σ) (k d p : ℕ) (hpk : (p + 1) * 2 ^ (k + 1) ≤ et.n / 2)
    (tR : WalkPoly ℤ) (s s1 : σ) (Rr : SubOut ℤ) (zR : List ℤ)
    (hR : driveTree A et.n tree res draw k (d + 1) (2 * p + 1) tR s = .ok Rr zR s1)
    (z z1 : Slice Std.I16) (hZ : ZAfter z z1 Rr.visits zR)
    (hres : ∀ q, p * 2 ^ (k + 1) ≤ q → q < (p + 1) * 2 ^ (k + 1) →
      resOf z (leafCoord et.n q) = res (leafCoord et.n q) ∧
      resOf z (leafCoord et.n q + et.n / 2) = res (leafCoord et.n q + et.n / 2)) :
    ∀ q, (2 * p) * 2 ^ k ≤ q → q < (2 * p + 1) * 2 ^ k →
      resOf z1 (leafCoord et.n q) = res (leafCoord et.n q) ∧
      resOf z1 (leafCoord et.n q + et.n / 2) = res (leafCoord et.n q + et.n / 2) := by
  have hn : et.n = 2 ^ et.logn := rfl
  obtain ⟨hLL, hn2⟩ := FalconQ64.Math.Walk.mw_leafLevel (et.logn - 1) et.n (by rw [hn]; congr 1; omega)
  intro q h1 h2
  obtain ⟨a1, a2⟩ := (DirectWalkAux.range_split p k q).2 h1 h2
  have hne : ∀ c, (c = leafCoord et.n q ∨ c = leafCoord et.n q + et.n / 2) →
      ∀ v ∈ Rr.visits, v.coord ≠ c := by
    intro c hcq v hv
    obtain ⟨q'', b1, b2, b3⟩ := DirectWalkAux.driveTree_coords _ _ _ _ _ k (d + 1) (2 * p + 1) _ _ _ _ _ hR v hv
    have := (DirectWalkAux.range_split p k q'').1 b1 b2
    exact DirectWalkAux.coord_ne et.n (et.logn - 1) hLL hn2 q'' q (by rw [← hn2]; omega) (by rw [← hn2]; omega)
      (by omega) _ _ b3 hcq
  unfold resOf
  rw [ZAfter_out z z1 _ _ hZ _ (hne _ (Or.inl rfl)), ZAfter_out z z1 _ _ hZ _ (hne _ (Or.inr rfl))]
  exact hres q a1 a2

/-! ### `walk_bottom` (level one) -/

theorem clone_spec (v : signing.fixed.TreeWord) :
    signing.fixed.TreeWord.Insts.CoreCloneClone.clone v ⦃ v' => v' = v ⦄ := by
  rw [show signing.fixed.TreeWord.Insts.CoreCloneClone.clone v = ok v from rfl]; simp

theorem twAt_fill (left left1 : Slice signing.fixed.TreeWord) (v : signing.fixed.TreeWord)
    (hv : twVal v = 0) (h : left1.val = List.replicate left.length v) (i : ℕ) : twAt left1 i = 0 := by
  rw [FixedLimb.twAt_eq, h]
  by_cases hil : i < left.length
  · rw [List.getElem?_replicate_of_lt hil]; exact hv
  · rw [List.getElem?_eq_none (by simp only [List.length_replicate]; omega)]; rfl

theorem default_tw : twVal ⟨core.default.DefaultU64.default, core.default.DefaultI32.default⟩ = 0 := by
  simp [twVal, Spec.Fixed.unpack, core.default.DefaultU64.default, core.default.DefaultI32.default] <;>
    first | rfl | decide

/-- Every oracle draw advances the draw counter by one: a subtree at level `k` makes `2^(k+1)`
draws. -/
theorem driveTree_count (A : Arith ℤ) (n : ℕ) (tree : Bool) (res : ℕ → ℤ) (leaves : List ℕ)
    {deg : Degree} (k : ℕ) : ∀ (d p : ℕ) (t : WalkPoly ℤ) (s s' : DirectState) (out : SubOut ℤ) (zs : List ℤ),
      driveTree A n tree res (directDraw deg leaves) k d p t s = .ok out zs s' →
      s'.count = s.count + 2 ^ (k + 1) := by
  induction k with
  | zero =>
    intro d p t s s' out zs h
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    rename_i z0 s1 hd0
    split at h <;> try (simp at h; done)
    rename_i z1 s2 hd1
    simp only [Driven.ok.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    rw [directDraw_count _ _ _ _ _ _ _ hd1, directDraw_count _ _ _ _ _ _ _ hd0]
    norm_num
  | succ k ih =>
    intro d p t s s' out zs h
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    rename_i R zR s1 hR
    split at h <;> try (simp at h; done)
    rename_i L zL s2 hL
    simp only [Driven.ok.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    rw [ih _ _ _ _ _ _ _ hL, ih _ _ _ _ _ _ _ hR, pow_succ 2 (k + 1)]
    ring

theorem spec3 {α β γ : Type} {m : Result (α × β × γ)} {a : α} {b : β} {c : γ} (h : m = ok (a, b, c)) :
    m ⦃ a' b' c' => a' = a ∧ b' = b ∧ c' = c ⦄ := by
  rw [h]; simp

theorem spec4 {α β γ δ : Type} {m : Result (α × β × γ × δ)} {a : α} {b : β} {c : γ} {d : δ}
    (h : m = ok (a, b, c, d)) :
    m ⦃ a' b' c' d' => a' = a ∧ b' = b ∧ c' = c ∧ d' = d ⦄ := by
  rw [h]; simp

/-- The backward function of a node with one call below it hands the borrowed fields back. -/
theorem backOK_one (st1 : signing.WalkState) (lb : signing.WalkState → signing.WalkState) (h : BackOK lb)
    (back : signing.WalkState → signing.WalkState)
    (hb : ∀ x, (back x).z = (lb { st1 with z := x.z, stream := x.stream, group := x.group }).z ∧
      (back x).stream = (lb { st1 with z := x.z, stream := x.stream, group := x.group }).stream ∧
      (back x).group = (lb { st1 with z := x.z, stream := x.stream, group := x.group }).group) :
    BackOK back := by
  unfold BackOK; intro x
  obtain ⟨e1, e2, e3⟩ := hb x
  rw [e1, e2, e3]
  simp only [h.z, h.stream, h.group, and_self]

/-- The inner state handed to the first backward function by the backward function of a node with
two calls below it. -/
def inner2 (st1 st2 : signing.WalkState) (lb2 : signing.WalkState → signing.WalkState) (x : signing.WalkState) :
    signing.WalkState :=
  { st1 with
    z := (lb2 { st2 with z := x.z, stream := x.stream, group := x.group }).z,
    stream := (lb2 { st2 with z := x.z, stream := x.stream, group := x.group }).stream,
    group := (lb2 { st2 with z := x.z, stream := x.stream, group := x.group }).group }

/-- The backward function of a node with two calls below it (right child, then left child) hands
the borrowed fields back. -/
theorem backOK_two (st1 st2 : signing.WalkState) (lb1 lb2 : signing.WalkState → signing.WalkState)
    (h1 : BackOK lb1) (h2 : BackOK lb2) (back : signing.WalkState → signing.WalkState)
    (hb : ∀ x, (back x).z = (lb1 (inner2 st1 st2 lb2 x)).z ∧
      (back x).stream = (lb1 (inner2 st1 st2 lb2 x)).stream ∧
      (back x).group = (lb1 (inner2 st1 st2 lb2 x)).group) :
    BackOK back := by
  unfold BackOK; intro x
  obtain ⟨e1, e2, e3⟩ := hb x
  rw [e1, e2, e3]
  simp only [inner2, h1.z, h1.stream, h1.group, h2.z, h2.stream, h2.group, and_self]

/-- The zero path of the right tree at depth `d`: position `2^d − 1`. -/
theorem zero_child (d p : ℕ) :
    (decide (2 * p + 1 = 2 ^ (d + 1) - 1) = decide (p = 2 ^ d - 1)) ∧ decide (2 * p = 2 ^ (d + 1) - 1) = false := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rw [pow_succ]
  constructor
  · by_cases h : p = 2 ^ d - 1
    · simp [h]; omega
    · simp [h]; omega
  · simp; omega

set_option maxHeartbeats 32000000 in
/-- **`walk_bottom`**: a node of four words; its children are leaves, sampled right before left
as in the generic recursion at level one. -/
theorem bottom_spec (hD : leafgroup_draw_spec) (S : Tables) (B : BufferSpecs S) (key : signing.SigningKey)
    (et : ExpandedKey) (hkey : KeyView key et) (hin : InRange et) (res : ℕ → ℤ) (hresb : ∀ q, |res q| ≤ 6144)
    (d p : ℕ) (hkd : d + 1 + 1 = et.logn) (hp : p < 2 ^ d)
    (st : signing.WalkState) (hz : st.z.length = et.n)
    (hres : ∀ q, p * 2 ^ 1 ≤ q → q < (p + 1) * 2 ^ 1 →
      resOf st.z (leafCoord et.n q) = res (leafCoord et.n q) ∧
      resOf st.z (leafCoord et.n q + et.n / 2) = res (leafCoord et.n q + et.n / 2))
    (s : DirectState) (hG : GroupRel et.logn st.group st.stream s)
    (hcnt : s.count % positions = 2 * ((et.n / 2 - (p + 1) * 2 ^ 1) % 64))
    (hcur : st.cursor.val = (p + 1) * 2 ^ 1) (node : Std.Usize) (hnode : node.val = p)
    (t work : Slice signing.fixed.TreeWord) (ht : t.length = 2 ^ (1 + 1)) (hw : work.length = 2 ^ (1 + 1))
    (u : WalkPoly ℤ) (hu : ∀ i < 2 ^ (1 + 1), u i = if (st.right_tree && decide (p = 2 ^ d - 1)) then 0 else twAt t i)
    (R : SubOut ℤ) (zR : List ℤ) (s' : DirectState)
    (hdrive : driveTree (Spec.Fixed.fixedArith S et) et.n st.right_tree res
      (directDraw (Storage.degreeOf et.logn) et.leaves) (0 + 1) d p u s = .ok R zR s') :
    ∃ r, signing.SigningKey.walk_bottom key st node t work = ok r ∧
      WalkPost et.logn st (st.right_tree || decide (p ≠ 0)) 1 p t work R zR s' r := by
  have hlog : et.logn = 9 ∨ et.logn = 10 := hin.1
  have hn : et.n = 2 ^ et.logn := rfl
  have hnv : et.n = 512 ∨ et.n = 1024 := by rw [hn]; rcases hlog with h | h <;> rw [h] <;> norm_num
  obtain ⟨hLL, hn2⟩ := FalconQ64.Math.Walk.mw_leafLevel (et.logn - 1) et.n (by rw [hn]; congr 1; omega)
  have hkl : key.logn.val = et.logn := hkey.1
  have hzl : st.z.len.val = et.n := by rw [Slice.len_val, hz]
  have hP : 2 ^ d * 2 = et.n / 2 := by
    rw [hn2, show et.logn - 1 = d + 1 by omega, pow_succ]
  have hpk : (p + 1) * 2 ^ (0 + 1) ≤ et.n / 2 := by
    rw [← hP]; simp only [zero_add, pow_one]; exact Nat.mul_le_mul_right _ hp
  have hp2 : 2 * p + 1 < et.n / 2 := by simp at hpk; omega
  have hmax := DirectWalkAux.usize_max_ge
  have hus := DirectWalkAux.usize_size_ge
  have hnb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  have hn4 : et.n / 4 = 2 ^ (et.logn - 2) := by
    rw [hn]; rcases hlog with h | h <;> rw [h] <;> norm_num
  have hpos : positions = 128 := rfl
  have hn64 : et.n / 2 % 64 = 0 := by rcases hnv with h | h <;> rw [h]
  have h2d : 2 ^ d ≤ 256 := le_trans (Nat.pow_le_pow_right (by norm_num) (show d ≤ 8 by omega)) (by norm_num)
  -- the specification side
  rw [driveTree.eq_2] at hdrive
  simp only [FalconQ64.Math.Walk.fiA_split, FalconQ64.Math.Walk.fiA_correct, FalconQ64.Math.Walk.fiA_add,
    FalconQ64.Math.Walk.fiA_sub, FalconQ64.Math.Walk.fiA_merge] at hdrive
  split at hdrive <;> try (simp at hdrive; done)
  rename_i Rr zRr s1 hR
  split at hdrive <;> try (simp at hdrive; done)
  rename_i Lr zLr s2 hL
  simp only [Driven.ok.injEq] at hdrive
  obtain ⟨hRe, rfl, rfl⟩ := hdrive
  have hRv : R.visits = Rr.visits ++ Lr.visits := by rw [← hRe]
  have hRret : R.ret = Spec.Fixed.merge S (2 ^ (0 + 2))
      (fun i => if st.right_tree = true then
          Spec.Fixed.adjust false (Lr.ret i)
            (Spec.Fixed.correct S et (2 ^ (0 + 2)) d (if st.right_tree = true then 2 ^ d - 1 - p else p) Rr.ret i)
        else
          Spec.Fixed.adjust true (Lr.ret i)
            (Spec.Fixed.correct S et (2 ^ (0 + 2)) d (if st.right_tree = true then 2 ^ d - 1 - p else p) Rr.ret i))
      Rr.ret := by rw [← hRe]
  have hc1 := driveTree_count _ _ _ _ _ _ _ _ _ _ _ _ _ hR
  have hlenR := FalconQ64.Math.Walk.driveTree_len _ _ _ _ _ _ _ _ _ _ _ _ _ hR
  have hdisj := children_disjoint _ et hlog st.right_tree res _ 0 d p hpk _ _ _ _ _ _ _ _ _ _ hR hL
  have hu4 : ∀ i < 2 ^ (0 + 2), u i = if (st.right_tree && decide (p = 2 ^ d - 1)) then 0 else twAt t i := hu
  have htl4 : t.length = 2 * 2 := by rw [ht]; norm_num
  set ZI := (st.right_tree && decide (p = 2 ^ d - 1)) with hZId
  have hsplitC : ∀ i < 2, (Spec.Fixed.split S (2 ^ (0 + 2)) u).1 i =
      (Spec.Fixed.split S (2 ^ (0 + 2)) (fun i => if ZI then 0 else twAt t i)).1 i ∧
      (Spec.Fixed.split S (2 ^ (0 + 2)) u).2 i =
      (Spec.Fixed.split S (2 ^ (0 + 2)) (fun i => if ZI then 0 else twAt t i)).2 i :=
    fun i hi => DirectWalkAux.fsplit_congr S (2 ^ (0 + 2)) (by norm_num) u _ hu4 i (by norm_num; omega)
  have hsplitZ : ZI = true → ∀ i < 2, (Spec.Fixed.split S (2 ^ (0 + 2)) u).1 i = 0 ∧
      (Spec.Fixed.split S (2 ^ (0 + 2)) u).2 i = 0 := by
    intro hZ i hi
    rw [(hsplitC i hi).1, (hsplitC i hi).2]
    simp only [hZ, if_true]
    rw [DirectWalkAux.split_zero]; exact ⟨rfl, rfl⟩
  have hsplitN : ZI = false → ∀ (g0 g1 : Slice signing.fixed.TreeWord),
      (∀ i < 2, twAt g0 i = (Spec.Fixed.split S (2 * 2) (twAt t)).1 i ∧
        twAt g1 i = (Spec.Fixed.split S (2 * 2) (twAt t)).2 i) →
      ∀ i < 2, (Spec.Fixed.split S (2 ^ (0 + 2)) u).1 i = twAt g0 i ∧
        (Spec.Fixed.split S (2 ^ (0 + 2)) u).2 i = twAt g1 i := by
    intro hZ g0 g1 hsv i hi
    rw [(hsplitC i hi).1, (hsplitC i hi).2, (hsv i hi).1, (hsv i hi).2]
    simp only [hZ, Bool.false_eq_true, if_false]
    exact ⟨(DirectWalkAux.fsplit_congr S (2 ^ (0 + 2)) (by norm_num) _ _ (fun j hj => by simp) i (by norm_num; omega)).1,
      (DirectWalkAux.fsplit_congr S (2 ^ (0 + 2)) (by norm_num) _ _ (fun j hj => by simp) i (by norm_num; omega)).2⟩
  have hcntR : s.count % positions = 2 * ((et.n / 2 - 1 - (2 * p + 1)) % 64) := by
    rw [hcnt]; congr 2; simp only [pow_one]; omega
  have hcntL : s1.count % positions = 2 * ((et.n / 2 - 1 - 2 * p) % 64) := by
    rw [hc1, hpos]; rw [hpos] at hcnt; simp only [pow_one, zero_add] at hcnt ⊢; omega
  -- the code: the common part after the split, for the input words `left1`, `rin` of the children
  have tail : ∀ (ZL : Bool) (left1 rin : Slice signing.fixed.TreeWord) (base i3 : Std.Usize),
      left1.length = 2 → rin.length = 2 →
      (∀ i < 2, (Spec.Fixed.split S (2 ^ (0 + 2)) u).1 i = twAt left1 i) →
      (∀ i < 2, (Spec.Fixed.split S (2 ^ (0 + 2)) u).2 i = if ZL then 0 else twAt rin i) →
      base.val = leafCoord et.n (2 * p) → i3.val = leafCoord et.n (2 * p + 1) →
      ∃ st1 lb1 right1, signing.SigningKey.leaf key st ZL i3 rin = ok (st1, lb1, right1) ∧
        st1.bad_center = (st.bad_center || mbad Rr.visits) ∧ st1.right_tree = st.right_tree ∧
        st1.cursor.val = 2 * p + 1 ∧ GroupRel et.logn st1.group st1.stream s1 ∧ ZAfter st.z st1.z Rr.visits zRr ∧
        BackOK lb1 ∧ right1.length = 2 ∧ (∀ i < 2, twAt right1 i = Rr.ret i) ∧
      ∀ (correction : Slice signing.fixed.TreeWord), correction.length = 2 →
      ∃ gam c1 left2, signing.SigningKey.node_multipliers key st1.right_tree node 2#usize = ok gam ∧
        signing.fixed.correct_body correction right1 gam = ok c1 ∧
        signing.adjust_branch left1 c1 st1.right_tree = ok left2 ∧ c1.length = 2 ∧
        (∀ i < 2, twAt c1 i =
          Spec.Fixed.correct S et (2 ^ (0 + 2)) d (if st.right_tree = true then 2 ^ d - 1 - p else p) Rr.ret i) ∧
      ∃ st2 lb2 left3, signing.SigningKey.leaf key st1 false base left2 = ok (st2, lb2, left3) ∧
        st2.bad_center = (st.bad_center || mbad R.visits) ∧ st2.right_tree = st.right_tree ∧
        st2.cursor.val = 2 * p ∧ GroupRel et.logn st2.group st2.stream s2 ∧ ZAfter st.z st2.z R.visits (zRr ++ zLr) ∧
        BackOK lb2 ∧ left3.length = 2 ∧ (∀ i < 2, twAt left3 i = Lr.ret i) := by
    intro ZL left1 rin base i3 hl1l hrinl hL1 hR1 hbv hi3v
    obtain ⟨-, st1, lb1, right1, hle1, hbad1, hrt1, hcur1, hG1, hZ1, hbk1, hrl1, hret1⟩ :=
      leaf_spec hD S key et hkey hin res hresb ZL (d + 1) (2 * p + 1) hp2 st hz
        (hres (2 * p + 1) (by omega) (by omega)) s hG hcntR (by rw [hcur]; ring) i3 hi3v rin hrinl _
        hR1 Rr zRr s1 hR
    refine ⟨st1, lb1, right1, hle1, hbad1, hrt1, hcur1, hG1, hZ1, hbk1, hrl1, hret1, fun correction hcl => ?_⟩
    obtain ⟨gam, hnm, hgl, hgv⟩ := DirectWalkAux.node_multipliers_spec key et hkey hin st1.right_tree node 2#usize
      0 d p (by omega) hp hnode (by simp)
    obtain ⟨c1, hce, hcl1, hcv⟩ := B.correct_body correction right1 gam et d
      (if st1.right_tree then 2 ^ d - 1 - p else p) 1 (by norm_num) (Or.inl rfl) (by rw [hrl1]) (by rw [hcl])
      (by simpa using hgl) (fun i hi => hgv i (by simpa using hi))
    have hcorr : ∀ i < 2, twAt c1 i =
        Spec.Fixed.correct S et (2 ^ (0 + 2)) d (if st.right_tree = true then 2 ^ d - 1 - p else p) Rr.ret i := by
      intro i hi
      rw [hcv i (by simpa using hi), hrt1]
      exact DirectWalkAux.fcorrect_congr S et (2 ^ (0 + 2)) d _ (by norm_num) _ _
        (fun j hj => hret1 j (by norm_num at hj; omega)) i (by norm_num; omega)
    obtain ⟨left2, hae, hal, hav⟩ := FixedLimb.adjust_branch_spec left1 c1 st1.right_tree
    refine ⟨gam, c1, left2, hnm, hce, hae, by rw [hcl1], hcorr, ?_⟩
    have htL : ∀ i < 2, (fun i => if st.right_tree = true then
          Spec.Fixed.adjust true ((Spec.Fixed.split S (2 ^ (0 + 2)) u).1 i)
            (Spec.Fixed.correct S et (2 ^ (0 + 2)) d (if st.right_tree = true then 2 ^ d - 1 - p else p) Rr.ret i)
        else
          Spec.Fixed.adjust false ((Spec.Fixed.split S (2 ^ (0 + 2)) u).1 i)
            (Spec.Fixed.correct S et (2 ^ (0 + 2)) d (if st.right_tree = true then 2 ^ d - 1 - p else p) Rr.ret i)) i =
        if false = true then 0 else twAt left2 i := by
      intro i hi
      simp only [Bool.false_eq_true, if_false]
      rw [hav i (by rw [hl1l]; exact hi), if_pos (show i < c1.length by rw [hcl1]; simpa using hi), ← hL1 i hi,
        hcorr i hi, hrt1]
      cases st.right_tree <;> rfl
    have hresL := left_res _ et hlog st.right_tree res _ 0 d p hpk _ s s1 Rr zRr hR st.z st1.z hZ1 hres
    have hrtL : st1.right_tree = st.right_tree := hrt1
    obtain ⟨-, st2, lb2, left3, hle2, hbad2, hrt2, hcur2, hG2, hZ2, hbk2, hll3, hret2⟩ :=
      leaf_spec hD S key et hkey hin res hresb false (d + 1) (2 * p) (by omega) st1 (by rw [hZ1.1, hz])
        (hresL (2 * p) (by simp) (by simp)) s1 hG1 hcntL (by rw [hcur1]) base hbv left2 (by rw [hal, hl1l]) _
        htL Lr zLr s2 (by rw [hrtL]; exact hL)
    refine ⟨st2, lb2, left3, hle2, ?_, by rw [hrt2, hrt1], hcur2, hG2, ?_, hbk2, hll3, hret2⟩
    · rw [hbad2, hbad1, hRv, mbad_append]
    · rw [hRv]; exact ZAfter_append st.z st1.z st2.z _ _ _ _ hZ1 hZ2 (by rw [hlenR.1, hlenR.2]) hdisj
  -- the code
  have key2 : signing.SigningKey.walk_bottom key st node t work ⦃ r =>
      WalkPost et.logn st (st.right_tree || decide (p ≠ 0)) 1 p t work R (zRr ++ zLr) s2 r ⦄ := by
    unfold signing.SigningKey.walk_bottom
    step as ⟨pd, hpd⟩
    have hpdv : pd.val = d := by rw [hpd, hkl]; omega
    have hd8 : d ≤ 8 := by omega
    have hpdb : pd.val < System.Platform.numBits := by rw [hpdv]; omega
    have hbase : ∀ base : Std.Usize, base.val = KeyDomain.bitRev pd.val node.val →
        base.val = leafCoord et.n (2 * p) ∧ ∀ i2 : Std.Usize, i2.val = st.z.len.val / 4 →
          ∃ i3 : Std.Usize, base + i2 = ok i3 ∧ i3.val = leafCoord et.n (2 * p + 1) := by
      intro base hb
      have hch := DirectWalkAux.bitRev_children (et.logn - 2) p
      have hbl : base.val < 2 ^ (et.logn - 2) := by
        rw [hb, hpdv, hnode, show d = et.logn - 2 by omega]; exact FalconQ64.Math.Gram.bitRev_lt _ _
      refine ⟨?_, fun i2 hi2 => ?_⟩
      · rw [hb, hpdv, hnode, show d = et.logn - 2 by omega]; unfold leafCoord
        rw [hLL, show et.logn - 1 = et.logn - 2 + 1 by omega, hch.1]
      · have hi2v : i2.val = 2 ^ (et.logn - 2) := by rw [hi2, hzl, hn4]
        apply FalconQ64.Refine.exists_ok_of_spec
        step as ⟨i3, i3_post⟩
        rw [i3_post, hb, hpdv, hnode, hi2v, show d = et.logn - 2 by omega]; unfold leafCoord
        rw [hLL, show et.logn - 1 = et.logn - 2 + 1 by omega, hch.2]; ring
    by_cases htree : st.right_tree = true
    · -- right tree: the zero path (`node = 2^d − 1`) skips the split; the merge is always needed
      simp only [htree, ↓reduceIte]
      have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      step as ⟨i, hi⟩
      have hiv : i.val = 2 ^ d := by
        rw [hi, Nat.shiftLeft_eq, one_mul, hpdv, Nat.mod_eq_of_lt (by omega)]
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = 2 ^ d - 1 := by rw [hi1, hiv]
      have hZI : ZI = decide (node = i1) := by
        rw [hZId, htree]
        by_cases h : p = 2 ^ d - 1
        · have : node = i1 := by apply (UScalar.eq_equiv _ _).2; rw [hnode, hi1v, h]
          simp [h, this]
        · have : ¬ node = i1 := fun e => h (by rw [← hnode, ← hi1v, e])
          simp [h, this]
      step with DirectWalkAux.reverse_low_bits_spec node pd (by omega) as ⟨base, hbs⟩
      obtain ⟨hbv, hi3⟩ := hbase base hbs
      step as ⟨left, rest, sback⟩
      rename_i hl1 hl2 hl3 hl4 hl5
      step as ⟨right, iback⟩
      rename_i hr1 hr2 hr3
      have hll : left.length = 2 := hl1
      have hrl : right.length = 2 := hr3
      -- the two inputs of the children (zero path: `fill`, else `split_body`)
      obtain ⟨left1, rin, hL1, hR1, hl1l, hrinl, hpre⟩ : ∃ left1 rin : Slice signing.fixed.TreeWord,
          (∀ i < 2, (Spec.Fixed.split S (2 ^ (0 + 2)) u).1 i = twAt left1 i) ∧
          (∀ i < 2, (Spec.Fixed.split S (2 ^ (0 + 2)) u).2 i = if decide (node = i1) then 0 else twAt rin i) ∧
          left1.length = 2 ∧ rin.length = 2 ∧
          (∀ (Q : Slice signing.fixed.TreeWord → Slice signing.fixed.TreeWord → Result
              (signing.WalkState × (signing.WalkState → signing.WalkState) × Slice signing.fixed.TreeWord ×
                Slice signing.fixed.TreeWord)) P,
            (Q left1 rin ⦃ P ⦄) →
            (if node = i1 then do
                let tw ← signing.fixed.TreeWord.Insts.CoreDefaultDefault.default
                let left1 ← core.slice.Slice.fill signing.fixed.TreeWord.Insts.CoreCloneClone left tw
                Q left1 right
              else do
                let (left1, right1) ← signing.fixed.split_body t left right
                Q left1 right1) ⦃ P ⦄) := by
        by_cases hzn : node = i1
        · have hZ : ZI = true := by rw [hZI]; simp [hzn]
          let v : signing.fixed.TreeWord := ⟨core.default.DefaultU64.default, core.default.DefaultI32.default⟩
          obtain ⟨l1, hfe, hfl, hfv⟩ := FalconQ64.Refine.exists_ok_of_spec
            (core.slice.Slice.fill.spec signing.fixed.TreeWord.Insts.CoreCloneClone left v (clone_spec v))
          refine ⟨l1, right, fun i hi => ?_, fun i hi => ?_, by rw [hfl, hll], hrl, fun Q P hQ => ?_⟩
          · rw [(hsplitZ hZ i hi).1, twAt_fill left l1 v default_tw hfv]
          · rw [(hsplitZ hZ i hi).2]; simp [hzn]
          · rw [if_pos hzn]
            rw [show signing.fixed.TreeWord.Insts.CoreDefaultDefault.default = ok v from rfl, Std.bind_ok, hfe,
              Std.bind_ok]
            exact hQ
        · have hZ : ZI = false := by rw [hZI]; simp [hzn]
          obtain ⟨g0, g1, hse, hg0, hg1, hsv⟩ := B.split_body t left right 2 (Or.inl rfl) htl4 hll hrl
          have hs2 := hsplitN hZ g0 g1 hsv
          refine ⟨g0, g1, fun i hi => (hs2 i hi).1, fun i hi => ?_, hg0, hg1, fun Q P hQ => ?_⟩
          · rw [(hs2 i hi).2]; simp [hzn]
          · rw [if_neg hzn, hse, Std.bind_ok]; exact hQ
      apply hpre
      step as ⟨i2, hi2⟩
      obtain ⟨i3, hi3e, hi3v⟩ := hi3 i2 hi2
      rw [hi3e, Std.bind_ok]
      obtain ⟨st1, lb1, right1, hle1, hbad1, hrt1, hcur1, hG1, hZ1, hbk1, hrl1, hret1, rest2⟩ :=
        tail (decide (node = i1)) left1 rin base i3 hl1l hrinl hL1 hR1 hbv hi3v
      step with spec3 hle1 as ⟨st1', lb1', right1', e1, e2, e3⟩
      subst st1' lb1' right1'
      have ht2 : (2#usize : Std.Usize) ≤ t.length := by
        show (2#usize : Std.Usize).val ≤ t.length; rw [ht]; simp
      step as ⟨correction, iback1⟩
      rename_i hib1 hiv1 hil1
      obtain ⟨gam, c1, left2, hnm, hce, hae, hcl1, hcorr, st2, lb2, left3, hle2, hbad2, hrt2, hcur2, hG2, hZ2, hbk2,
        hll3, hret2⟩ := rest2 correction (by simp [hil1])
      rw [hnm, Std.bind_ok, hce, Std.bind_ok, hae, Std.bind_ok]
      step with spec3 hle2 as ⟨st2', lb2', left3', f1, f2, f3⟩
      subst st2' lb2' left3'
      have ht1l : (iback1 c1).length = t.length := setSlice0_length t c1 _ (hib1 c1)
      obtain ⟨t2, hme, hml, hmv⟩ := B.merge_body (iback1 c1) left3 right1 st2.right_tree 2 (Or.inl rfl)
        (by rw [ht1l, ht]; norm_num) hll3 hrl1
      try dsimp only
      rw [hme, Std.bind_ok]
      simp only [WP.spec_ok]
      have hrestl : (iback right1).length = work.length - 2 := by
        rw [← hl2]; exact setSlice0_length rest right1 _ (hr1 right1)
      have hwl : (sback (left3, iback right1)).length = work.length :=
        (hl5 left3 (iback right1) hll3 hrestl).2
      unfold WalkPost
      try dsimp only
      refine ⟨hbad2, hrt2, hG2, by rw [hcur2]; ring, hZ2, ?_, by rw [hml, ht]; norm_num, hwl, fun _ i hi => ?_⟩
      · exact backOK_two st1 st2 lb1 lb2 hbk1 hbk2 _ (fun x => ⟨rfl, rfl, rfl⟩)
      · rw [hmv i (by norm_num at hi ⊢; omega), hRret]
        refine DirectWalkAux.fmerge_congr S (2 ^ (0 + 2)) (by norm_num) _ _ _ _ (fun j hj => ⟨?_, ?_⟩) i
          (by norm_num at hi ⊢; omega)
        · have hj2 : j < 2 := by norm_num at hj; omega
          rw [hret2 j hj2, twAt_setSlice0 t c1 _ (by rw [hcl1, ht]; norm_num) (hib1 c1) j (by rw [hcl1]; simpa using hj2),
            hcorr j hj2, hrt2, htree]
          all_goals rfl
        · exact hret1 j (by norm_num at hj; omega)
    · -- left tree: always split; the merge only when `node ≠ 0`
      have htf : st.right_tree = false := by simpa using htree
      have hZ : ZI = false := by rw [hZId, htf]; rfl
      simp only [htf, Bool.false_eq_true, ↓reduceIte]
      step with DirectWalkAux.reverse_low_bits_spec node pd (by omega) as ⟨base, hbs⟩
      obtain ⟨hbv, hi3⟩ := hbase base hbs
      step as ⟨left, rest, sback⟩
      rename_i hl1 hl2 hl3 hl4 hl5
      step as ⟨right, iback⟩
      rename_i hr1 hr2 hr3
      have hll : left.length = 2 := hl1
      have hrl : right.length = 2 := hr3
      obtain ⟨g0, g1, hse, hg0, hg1, hsv⟩ := B.split_body t left right 2 (Or.inl rfl) htl4 hll hrl
      have hs2 := hsplitN hZ g0 g1 hsv
      rw [hse, Std.bind_ok]
      step as ⟨i2, hi2⟩
      obtain ⟨i3, hi3e, hi3v⟩ := hi3 i2 hi2
      rw [hi3e, Std.bind_ok]
      obtain ⟨st1, lb1, right1, hle1, hbad1, hrt1, hcur1, hG1, hZ1, hbk1, hrl1, hret1, rest2⟩ :=
        tail false g0 g1 base i3 hg0 hg1 (fun i hi => (hs2 i hi).1) (fun i hi => by rw [(hs2 i hi).2]; rfl)
          hbv hi3v
      step with spec3 hle1 as ⟨st1', lb1', right1', e1, e2, e3⟩
      subst st1' lb1' right1'
      have ht2 : (2#usize : Std.Usize) ≤ t.length := by
        show (2#usize : Std.Usize).val ≤ t.length; rw [ht]; simp
      step as ⟨correction, iback1⟩
      rename_i hib1 hiv1 hil1
      obtain ⟨gam, c1, left2, hnm, hce, hae, hcl1, hcorr, st2, lb2, left3, hle2, hbad2, hrt2, hcur2, hG2, hZ2, hbk2,
        hll3, hret2⟩ := rest2 correction (by simp [hil1])
      rw [hnm, Std.bind_ok, hce, Std.bind_ok, hae, Std.bind_ok]
      step with spec3 hle2 as ⟨st2', lb2', left3', f1, f2, f3⟩
      subst st2' lb2' left3'
      have ht1l : (iback1 c1).length = t.length := setSlice0_length t c1 _ (hib1 c1)
      have hrestl : (iback right1).length = work.length - 2 := by
        rw [← hl2]; exact setSlice0_length rest right1 _ (hr1 right1)
      have hwl : (sback (left3, iback right1)).length = work.length :=
        (hl5 left3 (iback right1) hll3 hrestl).2
      by_cases hp0 : p = 0
      · have hn0 : (node != 0#usize) = false := by
          simp only [bne_eq_false_iff_eq]; apply (UScalar.eq_equiv _ _).2; rw [hnode, hp0]; rfl
        simp only [hn0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        unfold WalkPost
        try dsimp only
        refine ⟨hbad2, hrt2, hG2, by rw [hcur2, hp0]; ring, hZ2, ?_, ht1l, hwl, ?_⟩
        · exact backOK_two st1 st2 lb1 lb2 hbk1 hbk2 _ (fun x => ⟨rfl, rfl, rfl⟩)
        · intro h; simp [htf, hp0] at h
      · have hn0 : (node != 0#usize) = true := by
          simp only [bne_iff_ne, ne_eq]; intro e; apply hp0; rw [← hnode, e]; rfl
        simp only [hn0, ↓reduceIte]
        obtain ⟨t2, hme, hml, hmv⟩ := B.merge_body (iback1 c1) left3 right1 st2.right_tree 2 (Or.inl rfl)
          (by rw [ht1l, ht]; norm_num) hll3 hrl1
        try dsimp only
        rw [hme, Std.bind_ok]
        simp only [WP.spec_ok]
        unfold WalkPost
        try dsimp only
        refine ⟨hbad2, hrt2, hG2, by rw [hcur2]; ring, hZ2, ?_, by rw [hml, ht]; norm_num, hwl, fun _ i hi => ?_⟩
        · exact backOK_two st1 st2 lb1 lb2 hbk1 hbk2 _ (fun x => ⟨rfl, rfl, rfl⟩)
        · rw [hmv i (by norm_num at hi ⊢; omega), hRret]
          refine DirectWalkAux.fmerge_congr S (2 ^ (0 + 2)) (by norm_num) _ _ _ _ (fun j hj => ⟨?_, ?_⟩) i
            (by norm_num at hi ⊢; omega)
          · have hj2 : j < 2 := by norm_num at hj; omega
            rw [hret2 j hj2, twAt_setSlice0 t c1 _ (by rw [hcl1, ht]; norm_num) (hib1 c1) j (by rw [hcl1]; simpa using hj2),
              hcorr j hj2, hrt2, htf]
            all_goals rfl
          · exact hret1 j (by norm_num at hj; omega)
  exact FalconQ64.Refine.exists_ok_of_spec key2

/-! ### `walk` (all levels) -/

theorem twAt_append' (u a b : Slice signing.fixed.TreeWord) (hu : u.val = a.val ++ b.val) (q : ℕ)
    (hq : q < a.length) : twAt u q = twAt a q := by
  unfold twAt; rw [hu, List.getD_append _ _ _ _ hq]

/-- The statement of `walk` at level `k` (`t.len() = 2^(k+1)`, `level = k + 1`): the zero input
on the first path of the right tree (`zero`) and the needed output (`need_output`) are the ones the
code computes from the tree side and the node position. -/
def WalkSpecAt (hD : leafgroup_draw_spec) (S : Tables) (key : signing.SigningKey) (et : ExpandedKey)
    (res : ℕ → ℤ) (k : ℕ) : Prop :=
  (∀ q, |res q| ≤ 6144) →
  ∀ (d p : ℕ), d + k + 1 = et.logn → p < 2 ^ d →
  ∀ (st : signing.WalkState), st.z.length = et.n →
  (∀ q, p * 2 ^ k ≤ q → q < (p + 1) * 2 ^ k →
    resOf st.z (leafCoord et.n q) = res (leafCoord et.n q) ∧
    resOf st.z (leafCoord et.n q + et.n / 2) = res (leafCoord et.n q + et.n / 2)) →
  ∀ (s : DirectState), GroupRel et.logn st.group st.stream s →
  s.count % positions = 2 * ((et.n / 2 - (p + 1) * 2 ^ k) % 64) →
  st.cursor.val = (p + 1) * 2 ^ k →
  ∀ (level node : Std.Usize), level.val = k + 1 → node.val = p →
  ∀ (t work : Slice signing.fixed.TreeWord), t.length = 2 ^ (k + 1) → work.length = 2 ^ (k + 1) →
  ∀ (u : WalkPoly ℤ), (∀ i < 2 ^ (k + 1), u i = if (st.right_tree && decide (p = 2 ^ d - 1)) then 0 else twAt t i) →
  ∀ (R : SubOut ℤ) (zR : List ℤ) (s' : DirectState),
    driveTree (Spec.Fixed.fixedArith S et) et.n st.right_tree res
      (directDraw (Storage.degreeOf et.logn) et.leaves) k d p u s = .ok R zR s' →
    ∃ r, signing.SigningKey.walk key st level node t work = ok r ∧
      WalkPost et.logn st (st.right_tree || decide (p ≠ 0)) k p t work R zR s' r

set_option maxHeartbeats 16000000 in
theorem walk_level1 (hD : leafgroup_draw_spec) (S : Tables) (B : BufferSpecs S) (key : signing.SigningKey)
    (et : ExpandedKey) (hkey : KeyView key et) (hin : InRange et) (res : ℕ → ℤ) :
    WalkSpecAt hD S key et res 1 := by
  intro hresb d p hkd hp st hz hres s hG hcnt hcur level node hlevel hnode t work ht hw u hu R zR s' hdrive
  obtain ⟨r, hbe, hbp⟩ := bottom_spec hD S B key et hkey hin res hresb d p hkd hp st hz hres s hG hcnt hcur node
    hnode t work ht hw u hu R zR s' hdrive
  obtain ⟨st1, wbb, t1, work1⟩ := r
  have hkl : key.logn.val = et.logn := hkey.1
  have hlog : et.logn = 9 ∨ et.logn = 10 := hin.1
  have hl2 : level = 2#usize := (UScalar.eq_equiv _ _).2 (by rw [hlevel]; rfl)
  have key2 : signing.SigningKey.walk key st level node t work ⦃ r =>
      WalkPost et.logn st (st.right_tree || decide (p ≠ 0)) 1 p t work R zR s' r ⦄ := by
    rw [signing.SigningKey.walk.eq_1]
    have hnb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
    step as ⟨pd, hpd⟩
    have hpdv : pd.val = d := by rw [hpd, hkl, hlevel]; omega
    have hd8 : d ≤ 8 := by omega
    have h2d : 2 ^ d ≤ 256 := le_trans (Nat.pow_le_pow_right (by norm_num) hd8) (by norm_num)
    have hus := DirectWalkAux.usize_size_ge
    have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := hbp
    have hfin : (do
        let (st1', walk_bottom_back, t1', work1') ← signing.SigningKey.walk_bottom key st node t work
        let back := fun (st2 : signing.WalkState) => { st with
          z := (walk_bottom_back { st1' with z := st2.z, stream := st2.stream, group := st2.group }).z,
          stream := (walk_bottom_back { st1' with z := st2.z, stream := st2.stream, group := st2.group }).stream,
          group := (walk_bottom_back { st1' with z := st2.z, stream := st2.stream, group := st2.group }).group }
        ok (st1', back, t1', work1')) ⦃ r =>
        WalkPost et.logn st (st.right_tree || decide (p ≠ 0)) 1 p t work R zR s' r ⦄ := by
      step with spec4 hbe as ⟨st1', wbb', t1', work1', e1, e2, e3, e4⟩
      subst st1' wbb' t1' work1'
      try simp only [WP.spec_ok]
      unfold WalkPost
      try dsimp only
      exact ⟨hb1, hb2, hb3, hb4, hb5, backOK_one st1 wbb hb6 _ (fun x => ⟨rfl, rfl, rfl⟩), hb7, hb8, hb9⟩
    by_cases htree : st.right_tree = true
    · simp only [htree, ↓reduceIte]
      step as ⟨i, hi⟩
      have hiv : i.val = 2 ^ d := by
        rw [hi, Nat.shiftLeft_eq, one_mul, hpdv, Nat.mod_eq_of_lt (by omega)]
      step as ⟨i1, hi1⟩
      rw [if_pos hl2]
      rw [htree] at hfin
      exact hfin
    · have htf : st.right_tree = false := by simpa using htree
      simp only [htf, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos hl2]
      rw [htf] at hfin
      exact hfin
  exact FalconQ64.Refine.exists_ok_of_spec key2

set_option maxHeartbeats 32000000 in
/-- **`walk`, one level up**: split (skipped on the zero path), the right child first (its output
is needed), its correction (`node_multipliers`, `correct`) added to / subtracted from the left
child's input, the left child, and the merge only when the output is needed. -/
theorem walk_succ (hD : leafgroup_draw_spec) (S : Tables) (B : BufferSpecs S) (key : signing.SigningKey)
    (et : ExpandedKey) (hkey : KeyView key et) (hin : InRange et) (res : ℕ → ℤ) (k : ℕ)
    (ih : WalkSpecAt hD S key et res (k + 1)) : WalkSpecAt hD S key et res (k + 1 + 1) := by
  intro hresb d p hkd hp st hz hres s hG hcnt hcur level node hlevel hnode t work ht hw u hu R zR s' hdrive
  have hlog : et.logn = 9 ∨ et.logn = 10 := hin.1
  have hn : et.n = 2 ^ et.logn := rfl
  have hnv : et.n = 512 ∨ et.n = 1024 := by rw [hn]; rcases hlog with h | h <;> rw [h] <;> norm_num
  obtain ⟨hLL, hn2⟩ := FalconQ64.Math.Walk.mw_leafLevel (et.logn - 1) et.n (by rw [hn]; congr 1; omega)
  have hkl : key.logn.val = et.logn := hkey.1
  have hzl : st.z.len.val = et.n := by rw [Slice.len_val, hz]
  have e2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
  have e3 : 2 ^ (k + 1 + 1 + 1) = 2 * 2 ^ (k + 1 + 1) := by ring
  have hA1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hP : 2 ^ d * 2 ^ (k + 1 + 1) = et.n / 2 := by rw [← pow_add, hn2]; congr 1; omega
  have hpk : (p + 1) * 2 ^ (k + 1 + 1) ≤ et.n / 2 := by rw [← hP]; exact Nat.mul_le_mul_right _ hp
  have hk8 : k + 2 ≤ 9 := by omega
  have h2k : 2 ^ (k + 1 + 1) ≤ 512 := le_trans (Nat.pow_le_pow_right (by norm_num) hk8) (by norm_num)
  have h2k1 : 2 ^ (k + 1) ≤ 256 := le_trans (Nat.pow_le_pow_right (by norm_num) (show k + 1 ≤ 8 by omega)) (by norm_num)
  have hpos : positions = 128 := rfl
  have hmax := DirectWalkAux.usize_max_ge
  have hus := DirectWalkAux.usize_size_ge
  have hnb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  have hd8 : d ≤ 8 := by omega
  have h2d : 2 ^ d ≤ 256 := le_trans (Nat.pow_le_pow_right (by norm_num) hd8) (by norm_num)
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hm4 : 2 ^ (k + 1 + 2) % 4 = 0 := by rw [show k + 1 + 2 = k + 1 + 2 from rfl, pow_add]; simp
  have hm2 : 2 ^ (k + 1 + 2) / 2 = 2 ^ (k + 1 + 1) := by
    rw [show k + 1 + 2 = (k + 1 + 1) + 1 from rfl, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have hmm : 2 * 2 ^ (k + 1 + 1) = 2 ^ (k + 1 + 2) := by ring
  have h4 : 4 * 2 ^ (k + 1) = 2 ^ (k + 1 + 2) := by ring
  -- the specification side
  rw [driveTree.eq_2] at hdrive
  simp only [FalconQ64.Math.Walk.fiA_split, FalconQ64.Math.Walk.fiA_correct, FalconQ64.Math.Walk.fiA_add,
    FalconQ64.Math.Walk.fiA_sub, FalconQ64.Math.Walk.fiA_merge] at hdrive
  split at hdrive <;> try (simp at hdrive; done)
  rename_i Rr zRr s1 hR
  split at hdrive <;> try (simp at hdrive; done)
  rename_i Lr zLr s2 hL
  simp only [Driven.ok.injEq] at hdrive
  obtain ⟨hRe, rfl, rfl⟩ := hdrive
  have hRv : R.visits = Rr.visits ++ Lr.visits := by rw [← hRe]
  have hRret : R.ret = Spec.Fixed.merge S (2 ^ (k + 1 + 2))
      (fun i => if st.right_tree = true then
          Spec.Fixed.adjust false (Lr.ret i)
            (Spec.Fixed.correct S et (2 ^ (k + 1 + 2)) d (if st.right_tree = true then 2 ^ d - 1 - p else p) Rr.ret i)
        else
          Spec.Fixed.adjust true (Lr.ret i)
            (Spec.Fixed.correct S et (2 ^ (k + 1 + 2)) d (if st.right_tree = true then 2 ^ d - 1 - p else p) Rr.ret i))
      Rr.ret := by rw [← hRe]
  have hcnt1 := driveTree_count _ _ _ _ _ _ _ _ _ _ _ _ _ hR
  have hlenR := FalconQ64.Math.Walk.driveTree_len _ _ _ _ _ _ _ _ _ _ _ _ _ hR
  have hdisj := children_disjoint _ et hlog st.right_tree res _ (k + 1) d p hpk _ _ _ _ _ _ _ _ _ _ hR hL
  have htl : t.length = 2 * 2 ^ (k + 1 + 1) := by rw [ht, e3]
  set ZI := (st.right_tree && decide (p = 2 ^ d - 1)) with hZId
  have hu' : ∀ i < 2 ^ (k + 1 + 2), u i = (fun i => if ZI then 0 else twAt t i) i := fun i hi => hu i hi
  have hsplitC : ∀ i < 2 ^ (k + 1 + 1), (Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).1 i =
      (Spec.Fixed.split S (2 ^ (k + 1 + 2)) (fun i => if ZI then 0 else twAt t i)).1 i ∧
      (Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).2 i =
      (Spec.Fixed.split S (2 ^ (k + 1 + 2)) (fun i => if ZI then 0 else twAt t i)).2 i :=
    fun i hi => DirectWalkAux.fsplit_congr S (2 ^ (k + 1 + 2)) hm4 u _ hu' i (by rw [hm2]; exact hi)
  have hsplitZ : ZI = true → ∀ i < 2 ^ (k + 1 + 1), (Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).1 i = 0 ∧
      (Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).2 i = 0 := by
    intro hZ i hi
    rw [(hsplitC i hi).1, (hsplitC i hi).2]
    simp only [hZ, if_true]
    rw [DirectWalkAux.split_zero]; exact ⟨rfl, rfl⟩
  have hsplitN : ZI = false → ∀ (g0 g1 : Slice signing.fixed.TreeWord),
      (∀ i < 2 ^ (k + 1 + 1), twAt g0 i = (Spec.Fixed.split S (2 ^ (k + 1 + 2)) (twAt t)).1 i ∧
        twAt g1 i = (Spec.Fixed.split S (2 ^ (k + 1 + 2)) (twAt t)).2 i) →
      ∀ i < 2 ^ (k + 1 + 1), (Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).1 i = twAt g0 i ∧
        (Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).2 i = twAt g1 i := by
    intro hZ g0 g1 hsv i hi
    rw [(hsplitC i hi).1, (hsplitC i hi).2, (hsv i hi).1, (hsv i hi).2]
    simp only [hZ, Bool.false_eq_true, if_false]
    first
      | exact ⟨trivial, trivial⟩
      | exact ⟨(DirectWalkAux.fsplit_congr S (2 ^ (k + 1 + 2)) hm4 _ _ (fun j hj => by simp) i (by rw [hm2]; exact hi)).1,
          (DirectWalkAux.fsplit_congr S (2 ^ (k + 1 + 2)) hm4 _ _ (fun j hj => by simp) i (by rw [hm2]; exact hi)).2⟩
  have q1 : (p + 1) * 2 ^ (k + 1 + 1) = 2 * (p * 2 ^ (k + 1)) + 2 * 2 ^ (k + 1) := by ring
  have q2 : (2 * p + 1 + 1) * 2 ^ (k + 1) = 2 * (p * 2 ^ (k + 1)) + 2 * 2 ^ (k + 1) := by ring
  have q3 : (2 * p + 1) * 2 ^ (k + 1) = 2 * (p * 2 ^ (k + 1)) + 2 ^ (k + 1) := by ring
  have hzc := zero_child d p
  -- the common part after the split: right child, correction, left child
  have tail : ∀ (left1 rin child_work correction : Slice signing.fixed.TreeWord) (lv i3 i4 : Std.Usize),
      left1.length = 2 ^ (k + 1 + 1) → rin.length = 2 ^ (k + 1 + 1) →
      child_work.length = 2 ^ (k + 1 + 1) → correction.length = 2 ^ (k + 1 + 1) →
      (∀ i < 2 ^ (k + 1 + 1), (Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).1 i = twAt left1 i) →
      (∀ i < 2 ^ (k + 1 + 1), (Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).2 i = if ZI then 0 else twAt rin i) →
      lv.val = k + 1 + 1 → i3.val = 2 * p → i4.val = 2 * p + 1 →
      ∃ st1 wb1 right2 cw1, signing.SigningKey.walk key st lv i4 rin child_work = ok (st1, wb1, right2, cw1) ∧
        st1.bad_center = (st.bad_center || mbad Rr.visits) ∧ st1.right_tree = st.right_tree ∧
        st1.cursor.val = (2 * p + 1) * 2 ^ (k + 1) ∧ GroupRel et.logn st1.group st1.stream s1 ∧
        ZAfter st.z st1.z Rr.visits zRr ∧ BackOK wb1 ∧ right2.length = 2 ^ (k + 1 + 1) ∧
        cw1.length = 2 ^ (k + 1 + 1) ∧ (∀ i < 2 ^ (k + 1 + 1), twAt right2 i = Rr.ret i) ∧
      ∃ gam c1 left2, signing.SigningKey.node_multipliers key st1.right_tree node level = ok gam ∧
        signing.fixed.correct correction right2 gam = ok c1 ∧
        signing.adjust_branch left1 c1 st1.right_tree = ok left2 ∧ c1.length = 2 ^ (k + 1 + 1) ∧
        (∀ j < 2 ^ (k + 1 + 1), twAt c1 j =
          Spec.Fixed.correct S et (2 ^ (k + 1 + 2)) d (if st.right_tree = true then 2 ^ d - 1 - p else p) Rr.ret j) ∧
      ∃ st2 wb2 left3 cw2, signing.SigningKey.walk key st1 lv i3 left2 cw1 = ok (st2, wb2, left3, cw2) ∧
        st2.bad_center = (st.bad_center || mbad R.visits) ∧ st2.right_tree = st.right_tree ∧
        st2.cursor.val = p * 2 ^ (k + 1 + 1) ∧ GroupRel et.logn st2.group st2.stream s2 ∧
        ZAfter st.z st2.z R.visits (zRr ++ zLr) ∧ BackOK wb2 ∧ left3.length = 2 ^ (k + 1 + 1) ∧
        cw2.length = 2 ^ (k + 1 + 1) ∧
        ((st.right_tree || decide (p ≠ 0)) = true → ∀ i < 2 ^ (k + 1 + 1), twAt left3 i = Lr.ret i) := by
    intro left1 rin child_work correction lv i3 i4 hl1l hrinl hcwl hcl hL1 hR1 hlv hi3v hi4v
    have hR1' : ∀ i < 2 ^ (k + 1 + 1), (Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).2 i =
        if (st.right_tree && decide (2 * p + 1 = 2 ^ (d + 1) - 1)) then 0 else twAt rin i := by
      intro i hi; rw [hR1 i hi, hZId, hzc.1]
    obtain ⟨r1, hr1e, hr1p⟩ := ih hresb (d + 1) (2 * p + 1) (by omega) (by rw [pow_succ]; omega) st hz
      (fun q h1 h2 => by obtain ⟨a1, a2⟩ := (DirectWalkAux.range_split p (k + 1) q).1 h1 h2; exact hres q a1 a2)
      s hG (by rw [hcnt, q1, q2]) (by rw [hcur, q1, q2]) lv i4 hlv hi4v rin child_work hrinl hcwl _ hR1'
      Rr zRr s1 hR
    obtain ⟨st1, wb1, right2, cw1⟩ := r1
    obtain ⟨hbad1, hrt1, hG1, hcur1, hZ1, hbk1, hrl2, hcwl1, hret1⟩ := hr1p
    have hret1' := hret1 (by simp)
    dsimp only at hbad1 hrt1 hG1 hcur1 hZ1 hbk1 hrl2 hcwl1 hret1'
    refine ⟨st1, wb1, right2, cw1, hr1e, hbad1, hrt1, hcur1, hG1, hZ1, hbk1, by rw [hrl2, hrinl],
      by rw [hcwl1, hcwl], hret1', ?_⟩
    obtain ⟨gam, hnm, hgl, hgv⟩ := DirectWalkAux.node_multipliers_spec key et hkey hin st1.right_tree node level
      (k + 1) d p (by omega) hp hnode (by rw [hlevel])
    obtain ⟨c1, hce, hcl1, hcv⟩ := B.correct correction right2 gam et d
      (if st1.right_tree then 2 ^ d - 1 - p else p) (2 ^ (k + 1)) h2k1 (Or.inr (by rw [pow_succ]; simp))
      (by rw [hrl2, hrinl, e2]) (by rw [hcl, e2]) hgl hgv
    have hcorr : ∀ j < 2 ^ (k + 1 + 1), twAt c1 j =
        Spec.Fixed.correct S et (2 ^ (k + 1 + 2)) d (if st.right_tree = true then 2 ^ d - 1 - p else p) Rr.ret j := by
      intro j hj
      rw [hcv j (by rw [← e2]; exact hj), h4, hrt1]
      exact DirectWalkAux.fcorrect_congr S et (2 ^ (k + 1 + 2)) d _ hm4 _ _
        (fun i hi => hret1' i (by rw [hm2] at hi; exact hi)) j (by rw [hm2]; exact hj)
    obtain ⟨left2, hae, hal, hav⟩ := FixedLimb.adjust_branch_spec left1 c1 st1.right_tree
    refine ⟨gam, c1, left2, hnm, hce, hae, by rw [hcl1, e2], hcorr, ?_⟩
    have htL : ∀ j < 2 ^ (k + 1 + 1), (fun j => if st.right_tree = true then
          Spec.Fixed.adjust true ((Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).1 j)
            (Spec.Fixed.correct S et (2 ^ (k + 1 + 2)) d (if st.right_tree = true then 2 ^ d - 1 - p else p) Rr.ret j)
        else
          Spec.Fixed.adjust false ((Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).1 j)
            (Spec.Fixed.correct S et (2 ^ (k + 1 + 2)) d (if st.right_tree = true then 2 ^ d - 1 - p else p) Rr.ret j)) j =
        if (st1.right_tree && decide (2 * p = 2 ^ (d + 1) - 1)) then 0 else twAt left2 j := by
      intro j hj
      rw [hzc.2, Bool.and_false]
      simp only [Bool.false_eq_true, if_false]
      rw [hav j (by rw [hl1l]; exact hj), if_pos (show j < c1.length by rw [hcl1, ← e2]; exact hj), ← hL1 j hj,
        hcorr j hj, hrt1]
      cases st.right_tree <;> rfl
    have hresL := left_res _ et hlog st.right_tree res _ (k + 1) d p hpk _ s s1 Rr zRr hR st.z st1.z hZ1 hres
    have hcntL : s1.count % positions = 2 * ((et.n / 2 - (2 * p + 1) * 2 ^ (k + 1)) % 64) := by
      rw [hcnt1, hpos]; rw [hpos, q1] at hcnt; rw [q3]; rw [q1] at hpk
      have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := e2
      omega
    obtain ⟨r2, hr2e, hr2p⟩ := ih hresb (d + 1) (2 * p) (by omega) (by rw [pow_succ]; omega) st1
      (by rw [hZ1.1, hz]) hresL s1 hG1 hcntL (by rw [hcur1]) lv i3 hlv hi3v left2 cw1
      (by rw [hal, hl1l]) (by rw [hcwl1, hcwl]) _ htL Lr zLr s2 (by rw [hrt1]; exact hL)
    obtain ⟨st2, wb2, left3, cw2⟩ := r2
    obtain ⟨hbad2, hrt2, hG2, hcur2, hZ2, hbk2, hll3, hcwl2, hret2⟩ := hr2p
    dsimp only at hbad2 hrt2 hG2 hcur2 hZ2 hbk2 hll3 hcwl2 hret2
    refine ⟨st2, wb2, left3, cw2, hr2e, ?_, by rw [hrt2, hrt1], by rw [hcur2, e2]; ring, hG2, ?_, hbk2,
      by rw [hll3, hal, hl1l], by rw [hcwl2, hcwl1, hcwl], fun hneed i hi => ?_⟩
    · rw [hbad2, hbad1, hRv, mbad_append]
    · rw [hRv]; exact ZAfter_append st.z st1.z st2.z _ _ _ _ hZ1 hZ2 (by rw [hlenR.1, hlenR.2]) hdisj
    · apply hret2 _ i hi
      rw [hrt1]
      by_cases hp0 : p = 0
      · subst hp0; simpa using hneed
      · simp [hp0]
  -- the code
  have key2 : signing.SigningKey.walk key st level node t work ⦃ r =>
      WalkPost et.logn st (st.right_tree || decide (p ≠ 0)) (k + 1 + 1) p t work R (zRr ++ zLr) s2 r ⦄ := by
    rw [signing.SigningKey.walk.eq_1]
    have hl2 : ¬ (level = 2#usize) := by
      intro h; have := congrArg (·.val) h; simp only [hlevel] at this; simp at this
    step as ⟨pd, hpd⟩
    have hpdv : pd.val = d := by rw [hpd, hkl, hlevel]; omega
    have hpdb : pd.val < System.Platform.numBits := by rw [hpdv]; omega
    by_cases htree : st.right_tree = true
    · -- right tree: the zero path (`node = 2^d − 1`) skips the split; the merge is always needed
      simp only [htree, ↓reduceIte]
      step as ⟨i, hi⟩
      have hiv : i.val = 2 ^ d := by
        rw [hi, Nat.shiftLeft_eq, one_mul, hpdv, Nat.mod_eq_of_lt (by omega)]
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = 2 ^ d - 1 := by rw [hi1, hiv]
      have hZI : ZI = decide (node = i1) := by
        rw [hZId, htree]
        by_cases h : p = 2 ^ d - 1
        · have : node = i1 := by apply (UScalar.eq_equiv _ _).2; rw [hnode, hi1v, h]
          simp [h, this]
        · have : ¬ node = i1 := fun e => h (by rw [← hnode, ← hi1v, e])
          simp [h, this]
      rw [if_neg hl2]
      step as ⟨lv, hlv⟩
      have hlvv : lv.val = k + 1 + 1 := by rw [hlv, hlevel]; rfl
      step as ⟨half, hhalf⟩
      have hhv : half.val = 2 ^ (k + 1 + 1) := by
        rw [hhalf, Nat.shiftLeft_eq, one_mul, hlvv, Nat.mod_eq_of_lt (by omega)]
      step as ⟨left, right, sback⟩
      rename_i hl1 hl2' hl3 hl4 hl5
      have hll : left.length = 2 ^ (k + 1 + 1) := by rw [hl1, hhv]
      have hrl : right.length = 2 ^ (k + 1 + 1) := by rw [hl2', hw, hhv, e3]; omega
      obtain ⟨left1, rin, hL1, hR1, hl1l, hrinl, hpre⟩ : ∃ left1 rin : Slice signing.fixed.TreeWord,
          (∀ i < 2 ^ (k + 1 + 1), (Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).1 i = twAt left1 i) ∧
          (∀ i < 2 ^ (k + 1 + 1), (Spec.Fixed.split S (2 ^ (k + 1 + 2)) u).2 i = if ZI then 0 else twAt rin i) ∧
          left1.length = 2 ^ (k + 1 + 1) ∧ rin.length = 2 ^ (k + 1 + 1) ∧
          (∀ (Q : Slice signing.fixed.TreeWord → Slice signing.fixed.TreeWord → Result
              (signing.WalkState × (signing.WalkState → signing.WalkState) × Slice signing.fixed.TreeWord ×
                Slice signing.fixed.TreeWord)) P,
            (Q left1 rin ⦃ P ⦄) →
            (if node = i1 then do
                let tw ← signing.fixed.TreeWord.Insts.CoreDefaultDefault.default
                let left1 ← core.slice.Slice.fill signing.fixed.TreeWord.Insts.CoreCloneClone left tw
                Q left1 right
              else do
                let (left1, right1) ← signing.fixed.split_into t left right
                Q left1 right1) ⦃ P ⦄) := by
        by_cases hzn : node = i1
        · have hZ : ZI = true := by rw [hZI]; simp [hzn]
          let v : signing.fixed.TreeWord := ⟨core.default.DefaultU64.default, core.default.DefaultI32.default⟩
          obtain ⟨l1, hfe, hfl, hfv⟩ := FalconQ64.Refine.exists_ok_of_spec
            (core.slice.Slice.fill.spec signing.fixed.TreeWord.Insts.CoreCloneClone left v (clone_spec v))
          refine ⟨l1, right, fun i hi => ?_, fun i hi => ?_, by rw [hfl, hll], hrl, fun Q P hQ => ?_⟩
          · rw [(hsplitZ hZ i hi).1, twAt_fill left l1 v default_tw hfv]
          · rw [(hsplitZ hZ i hi).2, hZ]; rfl
          · rw [if_pos hzn]
            rw [show signing.fixed.TreeWord.Insts.CoreDefaultDefault.default = ok v from rfl, Std.bind_ok, hfe,
              Std.bind_ok]
            exact hQ
        · have hZ : ZI = false := by rw [hZI]; simp [hzn]
          obtain ⟨g0, g1, hse, hg0, hg1, hsv⟩ := B.split_into t left right (2 ^ (k + 1 + 1))
            (Or.inr ⟨by rw [e2, pow_succ]; omega, by rw [e2]; omega, h2k⟩) htl hll hrl
          rw [hmm] at hsv
          have hs2 := hsplitN hZ g0 g1 hsv
          refine ⟨g0, g1, fun i hi => (hs2 i hi).1, fun i hi => ?_, hg0, hg1, fun Q P hQ => ?_⟩
          · rw [(hs2 i hi).2, hZ]; rfl
          · rw [if_neg hzn, hse, Std.bind_ok]; exact hQ
      apply hpre
      have hht : half ≤ t.length := by
        show half.val ≤ t.length; rw [hhv, htl]; omega
      step as ⟨correction, child_work, sback1⟩
      rename_i hc1 hc2 hc3 hc4 hc5
      have hcl : correction.length = 2 ^ (k + 1 + 1) := by rw [hc1, hhv]
      have hcwl : child_work.length = 2 ^ (k + 1 + 1) := by rw [hc2, htl, hhv]; omega
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hi3v : i3.val = 2 * p := by rw [hi3, hnode]
      have hi4v : i4.val = 2 * p + 1 := by rw [hi4, hi3v]
      obtain ⟨st1, wb1, right2, cw1, hr1e, hbad1, hrt1, hcur1, hG1, hZ1, hbk1, hrl2, hcwl1, hret1, gam, c1, left2,
        hnm, hce, hae, hcl1, hcorr, st2, wb2, left3, cw2, hr2e, hbad2, hrt2, hcur2, hG2, hZ2, hbk2, hll3, hcwl2,
        hret2⟩ := tail left1 rin child_work correction lv i3 i4 hl1l hrinl hcwl hcl hL1 hR1
          hlvv hi3v hi4v
      step with spec4 hr1e as ⟨st1', wb1', right2', cw1', e1, e2', e3', e4'⟩
      subst st1' wb1' right2' cw1'
      rw [hnm, Std.bind_ok, hce, Std.bind_ok, hae, Std.bind_ok]
      step with spec4 hr2e as ⟨st2', wb2', left3', cw2', f1, f2, f3, f4⟩
      subst st2' wb2' left3' cw2'
      have hb1 := hc5 c1 cw2 (by rw [hcl1, hhv]) (by rw [hcwl2, htl, hhv]; omega)
      obtain ⟨t2, hme, hml, hmv⟩ := B.merge_corrected (sback1 (c1, cw2)) left3 right2 st2.right_tree (2 ^ (k + 1 + 1))
        (Or.inr ⟨by rw [e2, pow_succ]; omega, by rw [e2]; omega, h2k⟩) (by rw [hb1.2, htl]) hll3 hrl2
      try dsimp only
      rw [hme, Std.bind_ok]
      simp only [WP.spec_ok]
      have hwl : (sback (left3, right2)).length = work.length :=
        (hl5 left3 right2 (by rw [hll3, hhv]) (by rw [hrl2, hw, hhv, e3]; omega)).2
      unfold WalkPost
      try dsimp only
      refine ⟨hbad2, hrt2, hG2, hcur2, hZ2, backOK_two st1 st2 wb1 wb2 hbk1 hbk2 _ (fun x => ⟨rfl, rfl, rfl⟩),
        by rw [hml, htl], hwl, fun _ j hj => ?_⟩
      rw [hmv j (by rw [hmm]; exact hj), hRret, ← hmm]
      refine DirectWalkAux.fmerge_congr S (2 * 2 ^ (k + 1 + 1)) (by rw [hmm]; exact hm4) _ _ _ _
        (fun i hi => ⟨?_, ?_⟩) j (by rw [hmm]; exact hj)
      · have hi2 : i < 2 ^ (k + 1 + 1) := by omega
        rw [hret2 (by rw [htree]; rfl) i hi2, twAt_append' _ c1 cw2 hb1.1 i (by rw [hcl1]; exact hi2), hcorr i hi2,
          hmm, hrt2, htree]
        all_goals rfl
      · exact hret1 i (by omega)
    · -- left tree: always split; the merge only when `node ≠ 0`
      have htf : st.right_tree = false := by simpa using htree
      have hZ : ZI = false := by rw [hZId, htf]; rfl
      simp only [htf, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg hl2]
      step as ⟨lv, hlv⟩
      have hlvv : lv.val = k + 1 + 1 := by rw [hlv, hlevel]; rfl
      step as ⟨half, hhalf⟩
      have hhv : half.val = 2 ^ (k + 1 + 1) := by
        rw [hhalf, Nat.shiftLeft_eq, one_mul, hlvv, Nat.mod_eq_of_lt (by omega)]
      step as ⟨left, right, sback⟩
      rename_i hl1 hl2' hl3 hl4 hl5
      have hll : left.length = 2 ^ (k + 1 + 1) := by rw [hl1, hhv]
      have hrl : right.length = 2 ^ (k + 1 + 1) := by rw [hl2', hw, hhv, e3]; omega
      obtain ⟨g0, g1, hse, hg0, hg1, hsv⟩ := B.split_into t left right (2 ^ (k + 1 + 1))
        (Or.inr ⟨by rw [e2, pow_succ]; omega, by rw [e2]; omega, h2k⟩) htl hll hrl
      rw [hmm] at hsv
      have hs2 := hsplitN hZ g0 g1 hsv
      rw [hse, Std.bind_ok]
      have hht : half ≤ t.length := by
        show half.val ≤ t.length; rw [hhv, htl]; omega
      step as ⟨correction, child_work, sback1⟩
      rename_i hc1 hc2 hc3 hc4 hc5
      have hcl : correction.length = 2 ^ (k + 1 + 1) := by rw [hc1, hhv]
      have hcwl : child_work.length = 2 ^ (k + 1 + 1) := by rw [hc2, htl, hhv]; omega
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hi3v : i3.val = 2 * p := by rw [hi3, hnode]
      have hi4v : i4.val = 2 * p + 1 := by rw [hi4, hi3v]
      obtain ⟨st1, wb1, right2, cw1, hr1e, hbad1, hrt1, hcur1, hG1, hZ1, hbk1, hrl2, hcwl1, hret1, gam, c1, left2,
        hnm, hce, hae, hcl1, hcorr, st2, wb2, left3, cw2, hr2e, hbad2, hrt2, hcur2, hG2, hZ2, hbk2, hll3, hcwl2,
        hret2⟩ := tail g0 g1 child_work correction lv i3 i4 hg0 hg1 hcwl hcl (fun i hi => (hs2 i hi).1)
          (fun i hi => by rw [(hs2 i hi).2, hZ]; rfl) hlvv hi3v hi4v
      step with spec4 hr1e as ⟨st1', wb1', right2', cw1', e1, e2', e3', e4'⟩
      subst st1' wb1' right2' cw1'
      rw [hnm, Std.bind_ok, hce, Std.bind_ok, hae, Std.bind_ok]
      step with spec4 hr2e as ⟨st2', wb2', left3', cw2', f1, f2, f3, f4⟩
      subst st2' wb2' left3' cw2'
      have hb1 := hc5 c1 cw2 (by rw [hcl1, hhv]) (by rw [hcwl2, htl, hhv]; omega)
      have hwl : (sback (left3, right2)).length = work.length :=
        (hl5 left3 right2 (by rw [hll3, hhv]) (by rw [hrl2, hw, hhv, e3]; omega)).2
      by_cases hp0 : p = 0
      · have hn0 : (node != 0#usize) = false := by
          simp only [bne_eq_false_iff_eq]; apply (UScalar.eq_equiv _ _).2; rw [hnode, hp0]; rfl
        simp only [hn0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        unfold WalkPost
        try dsimp only
        refine ⟨hbad2, hrt2, hG2, hcur2, hZ2, backOK_two st1 st2 wb1 wb2 hbk1 hbk2 _ (fun x => ⟨rfl, rfl, rfl⟩),
          hb1.2, hwl, ?_⟩
        intro h; simp [htf, hp0] at h
      · have hn0 : (node != 0#usize) = true := by
          simp only [bne_iff_ne, ne_eq]; intro e; apply hp0; rw [← hnode, e]; rfl
        simp only [hn0, ↓reduceIte]
        obtain ⟨t2, hme, hml, hmv⟩ := B.merge_corrected (sback1 (c1, cw2)) left3 right2 st2.right_tree
          (2 ^ (k + 1 + 1)) (Or.inr ⟨by rw [e2, pow_succ]; omega, by rw [e2]; omega, h2k⟩) (by rw [hb1.2, htl])
          hll3 hrl2
        try dsimp only
        rw [hme, Std.bind_ok]
        simp only [WP.spec_ok]
        unfold WalkPost
        try dsimp only
        refine ⟨hbad2, hrt2, hG2, hcur2, hZ2, backOK_two st1 st2 wb1 wb2 hbk1 hbk2 _ (fun x => ⟨rfl, rfl, rfl⟩),
          by rw [hml, htl], hwl, fun _ j hj => ?_⟩
        rw [hmv j (by rw [hmm]; exact hj), hRret, ← hmm]
        refine DirectWalkAux.fmerge_congr S (2 * 2 ^ (k + 1 + 1)) (by rw [hmm]; exact hm4) _ _ _ _
          (fun i hi => ⟨?_, ?_⟩) j (by rw [hmm]; exact hj)
        · have hi2 : i < 2 ^ (k + 1 + 1) := by omega
          rw [hret2 (by rw [htf]; simp [hp0]) i hi2, twAt_append' _ c1 cw2 hb1.1 i (by rw [hcl1]; exact hi2),
            hcorr i hi2, hmm, hrt2, htf]
          all_goals rfl
        · exact hret1 i (by omega)
  exact FalconQ64.Refine.exists_ok_of_spec key2

/-- **`walk` at every level** `k + 1 ≥ 1` (by induction: `walk_bottom` at level one). -/
theorem walk_all (hD : leafgroup_draw_spec) (S : Tables) (B : BufferSpecs S) (key : signing.SigningKey)
    (et : ExpandedKey) (hkey : KeyView key et) (hin : InRange et) (res : ℕ → ℤ) :
    ∀ k, WalkSpecAt hD S key et res (k + 1)
  | 0 => walk_level1 hD S B key et hkey hin res
  | k + 1 => walk_succ hD S B key et hkey hin res k (walk_all hD S B key et hkey hin res k)

set_option maxHeartbeats 16000000 in
/-- **`sample_pair` on the machine traversal**: the right polynomial `z₁` from the zero input (walk
state on the right tree, output needed), the root multiplication, the left polynomial `z₀` (walk
state on the left tree, cursor reset to `n/2`; the leaf group continues, and slot 0 at the start of
the left half tree reads a fresh block), `None` when some integer-part check failed. The returned
`z₀`, `z₁` and reader are the fields handed back by the backward functions of the two walks. -/
theorem sample_pair_machine (hD : leafgroup_draw_spec) (S : Tables) (B : BufferSpecs S)
    (key : signing.SigningKey) (et : ExpandedKey) (hkey : KeyView key et) (hin : InRange et)
    (z0 z1 : Slice Std.I16) (hz0 : z0.length = et.n) (hz1 : z1.length = et.n)
    (htg : ∀ j, |resOf z0 j| ≤ 6144 ∧ |resOf z1 j| ≤ 6144)
    (buffers : Slice signing.fixed.TreeWord) (hb : buffers.length = 2 * et.n)
    (rng : shake.Shake256Reader) (tape : List ℕ) (hdel : streamDelivers rng tape) (out : WalkOut ℤ)
    (zs : List ℤ) (s' : DirectState)
    (hdrive : drive (Spec.Fixed.fixedArith S et) et.n ⟨resOf z0, resOf z1⟩ (directDraw (Storage.degreeOf et.logn) et.leaves)
      (directStart tape) = .ok out zs s') :
    ∃ z0' z1' buf' rng', signing.sample_pair key z0 z1 buffers rng =
        ok ((if mbad (out.visits et.n) then none else some ()), z0', z1', buf', rng') ∧
      streamDelivers rng' s'.stream ∧ buf'.length = buffers.length ∧
      ZAfter z1 z1' out.right.visits (zs.take et.n) ∧ ZAfter z0 z0' out.left.visits (zs.drop et.n) := by
  have hlog : et.logn = 9 ∨ et.logn = 10 := hin.1
  have hn : et.n = 2 ^ et.logn := rfl
  have hnv : et.n = 512 ∨ et.n = 1024 := by rw [hn]; rcases hlog with h | h <;> rw [h] <;> norm_num
  obtain ⟨hLL, hn2⟩ := FalconQ64.Math.Walk.mw_leafLevel (et.logn - 1) et.n (by rw [hn]; congr 1; omega)
  have hL : leafLevel et.n = et.logn - 2 + 1 := by rw [hLL]; omega
  have hn2' : et.n / 2 = 2 ^ (et.logn - 2 + 1) := by rw [hn2]; congr 1; omega
  have hnn : 2 ^ (et.logn - 2 + 1 + 1) = et.n := by rw [hn]; congr 1; omega
  have hpos : positions = 128 := rfl
  have hn64 : et.n / 2 % 64 = 0 := by rcases hnv with h | h <;> rw [h]
  have hn128 : et.n % 128 = 0 := by rcases hnv with h | h <;> rw [h]
  have hmax := DirectWalkAux.usize_max_ge
  have hkl : key.logn.val = et.logn := hkey.1
  -- the specification side
  unfold drive at hdrive
  split at hdrive <;> try (simp at hdrive; done)
  rename_i Rr zR s1 hR
  dsimp only at hdrive
  split at hdrive <;> try (simp at hdrive; done)
  rename_i Lr zL s2 hLd
  simp only [Driven.ok.injEq] at hdrive
  obtain ⟨rfl, rfl, rfl⟩ := hdrive
  rw [hL] at hR hLd
  have hcnt1 := driveTree_count _ _ _ _ _ _ _ _ _ _ _ _ _ hR
  have hlenR := FalconQ64.Math.Walk.driveTree_len _ _ _ _ _ _ _ _ _ _ _ _ _ hR
  rw [hnn] at hlenR
  have hzn : zR.length = et.n := hlenR.1
  -- the code
  have key2 : signing.sample_pair key z0 z1 buffers rng ⦃ r =>
      r.1 = (if mbad (WalkOut.visits ⟨Rr, (Spec.Fixed.fixedArith S et).rootMul Rr.ret, Lr⟩ et.n) then none
        else some ()) ∧
      streamDelivers r.2.2.2.2 s2.stream ∧ r.2.2.2.1.length = buffers.length ∧
      ZAfter z1 r.2.2.1 Rr.visits ((zR ++ zL).take et.n) ∧ ZAfter z0 r.2.1 Lr.visits ((zR ++ zL).drop et.n) ⦄ := by
    unfold signing.sample_pair
    simp only [signing.LeafGroup.new, Std.bind_ok]
    have hnb : (Slice.len z0) ≤ buffers.length := by
      show (Slice.len z0).val ≤ buffers.length; rw [Slice.len_val, hz0, hb]; omega
    step as ⟨tree, work, sback⟩
    rename_i hs1 hs2 hs3 hs4 hs5
    step as ⟨off, hoff⟩
    have hz0l : (Slice.len z0).val = et.n := by rw [Slice.len_val, hz0]
    have hoffv : off.val = (0 + 1) * 2 ^ (et.logn - 2 + 1) := by rw [hoff, hz0l, hn2']; ring
    have htl : tree.length = 2 ^ (et.logn - 2 + 1 + 1) := by rw [hs1, hz0l, hnn]
    have hwl : work.length = 2 ^ (et.logn - 2 + 1 + 1) := by rw [hs2, hb, hz0l, hnn]; omega
    -- the right polynomial
    obtain ⟨r1, hr1e, hr1p⟩ := walk_all hD S B key et hkey hin (resOf z1) (et.logn - 2)
      (fun j => (htg j).2) 0 0 (by omega) (by norm_num)
      (⟨z1, rng, ⟨Std.Array.repeat 376#usize 0#u8, Std.Array.repeat 128#usize 0#u32, 0#u32, key.logn⟩,
        off, true, false⟩ : signing.WalkState) hz1 (fun q _ _ => ⟨rfl, rfl⟩) (directStart tape)
      ⟨hdel, hkl, fun h => absurd rfl h⟩ (by show 0 % positions = _; rw [hn2']; simp) hoffv key.logn 0#usize
      (by rw [hkl]; omega) rfl tree work htl hwl (fun _ => (Spec.Fixed.fixedArith S et).zero)
      (fun i _ => by simp [Spec.Fixed.fixedArith]) Rr zR s1 hR
    obtain ⟨ws, wb, tree1, work1⟩ := r1
    step with spec4 hr1e as ⟨ws', wb', tree1', work1', e1, e2, e3, e4⟩
    subst ws' wb' tree1' work1'
    obtain ⟨hbad1, hrt1, hG1, -, hZ1, hbk1, htl1, hwl1, hret1⟩ := hr1p
    dsimp only at hbad1 hrt1 hG1 hZ1 hbk1 htl1 hwl1 hret1
    have hret1' := hret1 rfl
    -- the root multiplication
    obtain ⟨tree2, hme, hml, hmv⟩ := FixedLimb.mul_root_spec tree1 key.root et hin hkey.2.2.2.2.1
      (by rw [htl1, htl, hnn])
    rw [hme]
    simp only [Std.bind_ok]
    have hu2 : ∀ i < 2 ^ (et.logn - 2 + 1 + 1),
        (Spec.Fixed.fixedArith S et).rootMul Rr.ret i = if (false && decide (0 = 2 ^ 0 - 1)) then 0 else twAt tree2 i := by
      intro i hi
      rw [hnn] at hi
      simp only [Bool.false_and, Bool.false_eq_true, if_false]
      rw [hmv i hi]
      exact DirectWalkAux.fmulRoot_congr et (by rcases hnv with h | h <;> rw [h]) _ _
        (fun j hj => (hret1' j (by rw [hnn]; exact hj)).symm) i hi
    -- the left polynomial: the state handed back by the right walk, on the left tree
    have hG1' : GroupRel et.logn (wb ws).group (wb ws).stream s1 := by
      rw [hbk1.group, hbk1.stream]; exact hG1
    obtain ⟨r2, hr2e, hr2p⟩ := walk_all hD S B key et hkey hin (resOf z0) (et.logn - 2)
      (fun j => (htg j).1) 0 0 (by omega) (by norm_num)
      { wb ws with z := z0, cursor := off, right_tree := false, bad_center := ws.bad_center } hz0
      (fun q _ _ => ⟨rfl, rfl⟩) s1 hG1'
      (by rw [hcnt1, hpos, hnn, hn2']; simp [directStart, hn128]) hoffv key.logn 0#usize
      (by rw [hkl]; omega) rfl tree2 work1 (by rw [hml, htl1, htl]) (by rw [hwl1, hwl]) _ hu2 Lr zL s2 hLd
    obtain ⟨ws1, wb1, tree3, work2⟩ := r2
    step with spec4 hr2e as ⟨ws1', wb1', tree3', work2', f1, f2, f3, f4⟩
    subst ws1' wb1' tree3' work2'
    obtain ⟨hbad2, -, hG2, -, hZ2, hbk2, htl3, hwl2, -⟩ := hr2p
    dsimp only at hbad2 hG2 hZ2 hbk2 htl3 hwl2
    have hbl : (sback (tree3, work2)).length = buffers.length :=
      (hs5 tree3 work2 (by rw [htl3, hml, htl1, hs1]) (by rw [hwl2, hwl1, hs2])).2
    have hflag : ws1.bad_center =
        mbad (WalkOut.visits ⟨Rr, (Spec.Fixed.fixedArith S et).rootMul Rr.ret, Lr⟩ et.n) := by
      rw [hbad2, hbad1]; unfold WalkOut.visits; simp [mbad, List.any_map, List.any_append, Function.comp_def]
    have htake : (zR ++ zL).take et.n = zR := by rw [List.take_append_of_le_length (by rw [hzn]), ← hzn, List.take_length]
    have hdrop : (zR ++ zL).drop et.n = zL := by rw [← hzn, List.drop_left]
    have hS2 : streamDelivers (wb1 ws1).stream s2.stream := by rw [hbk2.stream]; exact hG2.1
    have hZ1' : ZAfter z1 (wb ws).z Rr.visits ((zR ++ zL).take et.n) := by rw [hbk1.z, htake]; exact hZ1
    have hZ0' : ZAfter z0 (wb1 ws1).z Lr.visits ((zR ++ zL).drop et.n) := by rw [hbk2.z, hdrop]; exact hZ2
    by_cases hbad : ws1.bad_center = true
    · simp only [hbad, ↓reduceIte]
      rw [WP.spec_ok]
      exact ⟨by rw [← hflag, hbad]; rfl, hS2, hbl, hZ1', hZ0'⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      rw [WP.spec_ok]
      exact ⟨by rw [← hflag]; simp [hbad], hS2, hbl, hZ1', hZ0'⟩
  obtain ⟨⟨o, z0', z1', buf', rng'⟩, he, ho, hd, hbl, hZ1, hZ0⟩ := FalconQ64.Refine.exists_ok_of_spec key2
  simp only at ho
  subst ho
  exact ⟨z0', z1', buf', rng', he, hd, hbl, hZ1, hZ0⟩

/-! ### From the machine traversal to the virtual one (supported paths) -/

/-- An answer of the grouped direct oracle is `⌊c/2^64⌋ + o` with `o` one of the 37 outputs
`[-18, 19]` (`oneCore_out_mem`), inside Theorem `thm:adaptive-moment`'s forty offsets (`directOffsets_subset`). -/
theorem directDraw_offset (deg : Degree) (leaves : List ℕ) (s : DirectState) (slot : ℕ) (c z : ℤ)
    (s' : DirectState) (h : directDraw deg leaves s slot c = .ok z s') :
    z - c / 2 ^ 64 ∈ FalconQ64.Math.offsets := by
  unfold directDraw at h
  dsimp only at h
  split_ifs at h <;> simp only [Draw.ok.injEq] at h <;> obtain ⟨rfl, -⟩ := h <;>
  · apply directOffsets_subset
    simp only [directOffsets, Finset.mem_Icc, one, add_sub_cancel_left]
    exact oneCore_out_mem _ _ _ _ _ _ (by
      have h0 := Int.emod_nonneg c (show (2 : ℤ) ^ 64 ≠ 0 by norm_num)
      have h1 := Int.emod_lt_of_pos c (show (0 : ℤ) < 2 ^ 64 by norm_num)
      omega)

/-- Every visited center is a range-relevant value of its subtree. -/
theorem driveTree_center_mem {α σ : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (draw : σ → ℕ → α → Draw σ) (k : ℕ) :
    ∀ (d p : ℕ) (t : WalkPoly α) (s s' : σ) (out : SubOut α) (zs : List ℤ),
      driveTree A n tree res draw k d p t s = .ok out zs s' → ∀ v ∈ out.visits, v.center ∈ out.temps := by
  induction k with
  | zero =>
    intro d p t s s' out zs h
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    split at h <;> try (simp at h; done)
    simp only [Driven.ok.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp
  | succ k ih =>
    intro d p t s s' out zs h
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    rename_i R zR s1 hR
    split at h <;> try (simp at h; done)
    rename_i L zL s2 hL
    simp only [Driven.ok.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    intro v hv
    simp only [List.mem_append] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (ih _ _ _ _ _ _ _ hR v hv))))))
    · exact Or.inl (Or.inl (Or.inr (ih _ _ _ _ _ _ _ hL v hv)))

/-- The parts of a successful driven traversal. -/
theorem drive_parts {α σ : Type} (A : Arith α) (L n : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target)
    (draw : σ → ℕ → α → Draw σ) (s s' : σ) (out : WalkOut α) (zs : List ℤ)
    (h : drive A n tg draw s = .ok out zs s') :
    out.right.visits.length = n ∧ out.left.visits.length = n ∧
    (∀ v ∈ out.visits n, v.center ∈ WalkOut.temps A out) ∧
    ∃ zR zL, zs = zR ++ zL ∧ zR.length = n ∧ zL.length = n := by
  obtain ⟨hLL, -⟩ := FalconQ64.Math.Walk.mw_leafLevel L n hn
  unfold drive at h
  split at h <;> try (simp at h; done)
  rename_i R zR s1 hR
  dsimp only at h
  split at h <;> try (simp at h; done)
  rename_i Lt zL s2 hLt
  simp only [Driven.ok.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rw [hLL] at hR hLt
  have a := FalconQ64.Math.Walk.driveTree_len _ _ _ _ _ _ _ _ _ _ _ _ _ hR
  have b := FalconQ64.Math.Walk.driveTree_len _ _ _ _ _ _ _ _ _ _ _ _ _ hLt
  rw [← hn] at a b
  refine ⟨a.2, b.2, fun v hv => ?_, zR, zL, rfl, a.1, b.1⟩
  unfold WalkOut.visits at hv
  unfold WalkOut.temps
  simp only [List.mem_append, List.mem_map] at hv ⊢
  rcases hv with ⟨w, hw, rfl⟩ | hv
  · exact Or.inl (Or.inl (driveTree_center_mem _ _ _ _ _ _ _ _ _ _ _ _ _ hR w hw))
  · exact Or.inr (driveTree_center_mem _ _ _ _ _ _ _ _ _ _ _ _ _ hLt v hv)

theorem visits_getD_right {α : Type} (out : WalkOut α) (n i : ℕ) (hl : out.right.visits.length = n) (hi : i < n)
    (dv : Visit α) : (out.visits n).getD i dv =
      { out.right.visits.getD i dv with coord := n + (out.right.visits.getD i dv).coord } := by
  unfold WalkOut.visits
  rw [List.getD_append _ _ _ _ (by simp [hl, hi]), List.getD_eq_getElem _ _ (by simp [hl, hi]), List.getElem_map,
    List.getD_eq_getElem _ _ (by simp [hl, hi])]

theorem visits_getD_left {α : Type} (out : WalkOut α) (n i : ℕ) (hl : out.right.visits.length = n) (hi : n ≤ i)
    (dv : Visit α) : (out.visits n).getD i dv = out.left.visits.getD (i - n) dv := by
  unfold WalkOut.visits
  rw [List.getD_append_right _ _ _ _ (by simp [hl, hi])]
  simp [hl]

/-- **`direct_walk_refines_supported`** (statement of `Spec/DirectCode.lean`), under the buffer-loop
statements `BufferSpecs` and the statement `leafgroup_draw_spec` of the leaf draw. -/
theorem direct_walk_refines_supported_of (hD : leafgroup_draw_spec) (B : BufferSpecs directCodeTables) :
    direct_walk_refines_supported := by
  intro key et hkey xof tabs P compact n raw f g F G h hS z0 z1 hz0 hz1 htg buffers hb rng tape hdel out zs s'
    hdrive
  have hin := hS.guarantee.in_range
  have hlog : et.logn = 9 ∨ et.logn = 10 := hin.1
  have hlog1 : 1 ≤ et.logn := by rcases hlog with h | h <;> omega
  have hn : et.n = 2 ^ (et.logn - 1 + 1) := by unfold Spec.Storage.ExpandedKey.n; congr 1; omega
  -- the driven history is supported
  have hQ := FalconQ64.Math.Walk.drive_draw_invariant (fxArith directCodeTables et) (et.logn - 1) et.n hn
    ⟨resOf z0, resOf z1⟩ (directDraw (Storage.degreeOf et.logn) et.leaves) (fun c z => z - c / 2 ^ 64 ∈ FalconQ64.Math.offsets)
    (fun s slot c z s' hd => directDraw_offset (Storage.degreeOf et.logn) et.leaves s slot c z s' hd) (directStart tape) s' out zs hdrive
  have hw := FalconQ64.Math.Walk.virtual_walk_recurrence (fxArith directCodeTables et) (et.logn - 1) et.n hn
    ⟨resOf z0, resOf z1⟩ (directDraw (Storage.degreeOf et.logn) et.leaves) (directStart tape) s' out zs hdrive
  have hsup : FalconQ64.Math.WordRange.Supported directCodeTables et ⟨resOf z0, resOf z1⟩ (fun i => zs.getD i 0) := by
    intro i hi
    have := hQ i hi
    unfold cFx
    rw [hw.2]
    exact this
  have hT : ∀ x ∈ WalkOut.temps (fxArith directCodeTables et) out, Spec.Fixed.InWord x := by
    rw [← hw.2]
    exact (FalconQ64.Math.WordRange.supported_walk_no_overflow et hS ⟨resOf z0, resOf z1⟩ htg _ hsup).1
  -- the machine traversal is the virtual one
  have hres : ∀ x : ℤ, |x| ≤ 6144 → -2 ^ 15 ≤ x ∧ x < 2 ^ 15 := by
    intro x hx; rw [abs_le] at hx; constructor <;> linarith
  obtain ⟨out', hd', hvis, -, -, -⟩ := FalconQ64.Math.Walk.fixed_drive_full_eq_virtual directCodeTables et hlog1
    ⟨resOf z0, resOf z1⟩ (directDraw (Storage.degreeOf et.logn) et.leaves) (directStart tape) s' out zs (fun j => hres _ (htg j).1)
    (fun j => hres _ (htg j).2) hS.slope_words (FalconQ64.Math.Walk.nodeWord_inWord et hin)
    (FalconQ64.Math.Walk.rootWord_inWord et hin) hdrive hT
  obtain ⟨hRl, hLl, hcm, zR, zL, hzs, hzR, hzL⟩ := drive_parts _ (et.logn - 1) et.n hn _ _ _ _ _ _ hdrive
  obtain ⟨hRl', -, -, -⟩ := drive_parts _ (et.logn - 1) et.n hn _ _ _ _ _ _ hd'
  have hcw : ∀ v ∈ out.visits et.n, Spec.Fixed.InWord v.center := fun v hv => hT _ (hcm v hv)
  -- the code
  obtain ⟨z0', z1', buf', rng', he, hdl, hbl, hZ1, hZ0⟩ := sample_pair_machine hD directCodeTables B key et hkey hin
    z0 z1 hz0 hz1 htg buffers hb rng tape hdel out' zs s' hd'
  have hflag : mbad (out'.visits et.n) = SignAttempt.rangeFails (out.visits et.n) := by
    rw [hvis]
    unfold mbad SignAttempt.rangeFails
    have key : ∀ l : List (Visit ℤ), (∀ v ∈ l, Spec.Fixed.InWord v.center) →
        l.any (fun v => (Spec.Fixed.leafInteger v.center).2) =
          l.any (fun v => !decide (intRangeOk (v.center / 2 ^ 64))) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.any_cons]
        rw [(FalconQ64.Math.Walk.leaf_machine_output a.center 0 (hl a (by simp)) (by norm_num) (by norm_num)).2.2,
          ih (fun v hv => hl v (by simp [hv]))]
    exact key _ hcw
  refine ⟨z0', z1', buf', rng', by rw [he, hflag], hdl, hbl, hZ0.1, hZ1.1, fun i hi => ?_⟩
  have hcoord := ((FalconQ64.Math.Walk.walk_visit_coords (fxArith directCodeTables et) (et.logn - 1) et.n hn
    ⟨resOf z0, resOf z1⟩ (fun i => zs.getD i 0)).2 i hi).1
  rw [hw.2] at hcoord
  have hz := hQ i hi
  have hcen : (out.centers et.n).getD i 0 = ((out'.visits et.n).getD i ⟨0, 0, 0⟩).center := by
    unfold WalkOut.centers; rw [hvis, show (0 : ℤ) = (⟨0, 0, 0⟩ : Visit ℤ).center from rfl, List.getD_map]
  have hcw' : Spec.Fixed.InWord ((out.centers et.n).getD i 0) := by
    rw [hcen, hvis]
    have hl : i < (out.visits et.n).length := by
      unfold WalkOut.visits; simp [hRl, hLl]; omega
    rw [List.getD_eq_getElem _ _ hl]
    exact hcw _ (List.getElem_mem hl)
  have hfin : ∀ c zz : ℤ, Spec.Fixed.InWord c → zz - c / 2 ^ 64 ∈ FalconQ64.Math.offsets →
      Spec.Fixed.leafZ c (zz - c / 2 ^ 64) = machineZ c zz := by
    intro c zz hc ho
    rw [FalconQ64.Math.WordRange.leafZ_supported c _ hc ho]; congr 1; ring
  have hzz : (fxArith directCodeTables et).zero = 0 := rfl
  rw [hzz] at hz
  by_cases hin' : i < et.n
  · rw [if_pos hin']
    have hv := visits_getD_right out' et.n i hRl' hin' ⟨0, 0, 0⟩
    have hco : (out'.right.visits.getD i ⟨0, 0, 0⟩).coord = stepCoord et.n i - et.n := by
      have : ((out'.visits et.n).getD i ⟨0, 0, 0⟩).coord = stepCoord et.n i := by
        rw [hvis]; exact hcoord
      rw [hv] at this; simp only at this; omega
    have hce : (out'.right.visits.getD i ⟨0, 0, 0⟩).center = (out.centers et.n).getD i 0 := by
      rw [hcen, hv]
    have := hZ1.2.1 i (by rw [hRl']; exact hin')
    have htk : (List.take et.n zs).getD i 0 = zs.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hin', ← List.getD_eq_getElem?_getD]
    rw [hco, hce, htk] at this
    rw [this]
    exact hfin _ _ hcw' hz
  · rw [if_neg hin']
    have hv := visits_getD_left out' et.n i hRl' (by omega) ⟨0, 0, 0⟩
    have hco : (out'.left.visits.getD (i - et.n) ⟨0, 0, 0⟩).coord = stepCoord et.n i := by
      rw [← hv, hvis]; exact hcoord
    have hce : (out'.left.visits.getD (i - et.n) ⟨0, 0, 0⟩).center = (out.centers et.n).getD i 0 := by
      rw [hcen, hv]
    have hLl' : out'.left.visits.length = et.n := by
      have := congrArg List.length hvis
      unfold WalkOut.visits at this; simp [hRl', hRl, hLl] at this; omega
    have := hZ0.2.1 (i - et.n) (by rw [hLl']; omega)
    have hdr : (List.drop et.n zs).getD (i - et.n) 0 = zs.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
        show et.n + (i - et.n) = i by omega]
    rw [hco, hce, hdr] at this
    rw [this]
    exact hfin _ _ hcw' hz

end FalconQ64.Refine.DirectWalk
