import FalconQ64.Math.FullSlotLayout
import FalconQ64.Refine.FullGram
import FalconQ64.Refine.DirectWalkAux

/-!
# The extracted writer and reader at the addresses of Appendix B.4

The physical layout records one tree. At an internal level the reader
uses the stored path directly or reverses its index for the other tree.
All results concern the returned values and bytes.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.Tree

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.Tree FalconQ64.Spec.Storage
open FalconQ64.Math.Storage (NodeIndex nodeSlot_lt visit_slot_layout segment_flatMap leBytes_length)

/-- The stored multiplier produced from one pair of the current level. -/
def pathWord (dv : List ℤ) (L d p j : ℕ) : ℕ :=
  let k := hw L d
  let i := 2 * p * k + 2 * j
  (TreeNode.roundedPair ((Wk dv L d).getD i 0) ((Wk dv L d).getD (i + 1) 0)
    (phaseTable (k + j)) 1).2.2

/-- The two leaf words derived from the same terminal diagonal. -/
def pathLeaves (dv : List ℤ) (L p : ℕ) : ℕ × ℕ :=
  let deg := treeDegree (2 ^ (L + 1))
  InvSqrt.roundedLeafIsigmas ((Wk dv L L).getD p 0) (isigmaScale deg)
    (isigmaBounds deg).1 (isigmaBounds deg).2

/-- Exact characterisation of the two output arrays. Uniqueness refers
to the coordinate of a slot, even if the stored integers repeat. -/
structure WrittenSlots (dv : List ℤ) (L : ℕ) (leaves nodes : List ℕ) : Prop where
  leaf_size : leaves.length = 8 * 2 ^ (L + 1)
  node_size : nodes.length = 8 * numNodes (L + 1)
  leaf_pair : ∀ p < 2 ^ L,
    segment leaves (8 * p) 8 = leBytes 8 (pathLeaves dv L p).1 ∧
    segment leaves (8 * (2 ^ (L + 1) - 1 - p)) 8 = leBytes 8 (pathLeaves dv L p).2
  write : ∀ d p j, NodeIndex (L + 1) d p j →
    segment nodes (8 * nodeSlot (L + 1) d p j) 8 = leBytes 8 (pathWord dv L d p j)
  partition : ∀ s < numNodes (L + 1), ∃! x : ℕ × ℕ × ℕ,
    NodeIndex (L + 1) x.1 x.2.1 x.2.2 ∧ nodeSlot (L + 1) x.1 x.2.1 x.2.2 = s ∧
    segment nodes (8 * s) 8 = leBytes 8 (pathWord dv L x.1 x.2.1 x.2.2)

private theorem cell8 (a : List ℕ) {j : ℕ} (h : j < a.length) :
    segment (a.flatMap (leBytes 8)) (8 * j) 8 = leBytes 8 (a.getD j 0) := by
  rw [segment_flatMap _ _ _ (leBytes_length 8) _ h, List.getD_eq_getElem _ _ h]

private theorem written (dv : List ℤ) (L : ℕ) (hL : dv.length = 2 ^ L) (hL1 : 1 ≤ L) :
    WrittenSlots dv L ((buildLayout phaseTable true dv).leaves.flatMap (leBytes 8))
      ((buildLayout phaseTable true dv).nodes.flatMap (leBytes 8)) := by
  obtain ⟨hlv, hnd⟩ := Math.buildLayout_shape phaseTable true dv L hL hL1
  have hwrite : ∀ d p j, NodeIndex (L + 1) d p j →
      segment ((buildLayout phaseTable true dv).nodes.flatMap (leBytes 8))
        (8 * nodeSlot (L + 1) d p j) 8 = leBytes 8 (pathWord dv L d p j) := by
    intro d p j hi
    rw [cell8 _ (by rw [hnd]; exact nodeSlot_lt hi), Math.buildLayout_node _ _ _ _ hL hL1 _ _ _ hi]
    rfl
  refine ⟨?_, ?_, ?_, hwrite, ?_⟩
  · rw [Math.Storage.length_flatMap_const _ _ _ (leBytes_length 8), hlv]
  · rw [Math.Storage.length_flatMap_const _ _ _ (leBytes_length 8), hnd]
  · intro p hp
    have hn : 2 ^ (L + 1) = 2 ^ L * 2 := pow_succ 2 L
    rw [cell8 _ (by rw [hlv]; omega), cell8 _ (by rw [hlv]; omega)]
    obtain ⟨a, b⟩ := Math.buildLayout_leaf phaseTable true dv L hL p hp
    exact ⟨congrArg (leBytes 8) a, congrArg (leBytes 8) b⟩
  · intro s hs
    obtain ⟨x, ⟨hx, hxs⟩, hu⟩ := (visit_slot_layout (L + 1) s).mp hs
    exact ⟨x, ⟨hx, hxs, by rw [← hxs]; exact hwrite _ _ _ hx⟩,
      fun y hy => hu y ⟨hy.1, hy.2.1⟩⟩

/-- Both supported sizes, with the actual bytes of the successful
`strict_tree.build` return. No SHAKE hypothesis is used. -/
theorem build_slot_layout (diag : Slice Std.I128) (leaves nodes : Slice Std.U8)
    (work : Slice Std.I128) (hd : diag.length = 256 ∨ diag.length = 512)
    (hl : leaves.length = 8 * (2 * diag.length))
    (hn : nodes.length = 8 * numNodes (Nat.log2 (2 * diag.length)))
    (hwk : work.length = 2 * diag.length) :
    ∃ bad l nd w, preparation.strict_tree.build diag leaves nodes work = ok (bad, l, nd, w) ∧
      bad.val = (buildLayout phaseTable true (diag.val.map (·.val))).bad.toNat ∧
      (bad.val = 0 → WrittenSlots (diag.val.map (·.val)) (Nat.log2 diag.length)
        (bytesOf l.val) (bytesOf nd.val)) := by
  obtain ⟨bad, l, nd, w, he, -, -, -, hb, hs⟩ := build_spec diag leaves nodes work hd hl hn hwk
  refine ⟨bad, l, nd, w, he, hb, fun hz => ?_⟩
  rw [(hs hz).1, (hs hz).2]
  apply written
  · rw [List.length_map, ← Slice.length]
    rcases hd with h | h <;> rw [h] <;> decide
  · rcases hd with h | h <;> rw [h] <;> decide

end FalconQ64.Refine.Tree

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.Storage
open FalconQ64.Math.Storage (NodeIndex CompactLayout nodeSlot_lt tree_nodeIndex)

variable {raw : Slice Std.U8} {n : ℕ} {t : ExpandedKey}
variable {v : alloc.vec.Vec Std.U8} {key : signing.SigningKey}

/-- The byte layout of the exact vector returned by the allocating entry. -/
theorem CodeSuccess.slot_layout (hc : CodeSuccess raw n t v key) (ht : InRange t) :
    CompactLayout t (bytesOf v.val) := by
  rw [hc.bytes]
  exact Math.Storage.encode_compact_layout t ht hc.view.2.1

/-- Reading an already expanded record uses no external hash contract. -/
structure ReaderLayout (key : signing.SigningKey) (t : ExpandedKey) (data : List ℕ) : Prop where
  view : KeyView key t
  range : InRange t
  layout : CompactLayout t data

/-- This covers every byte slice the extracted parser accepts. It
only describes the representation, without asserting key validity. -/
theorem from_prepared_layout (input : Slice Std.U8)
    (h : signing.SigningKey.from_prepared input = ok (some key)) :
    ∃ t, ReaderLayout key t (bytesOf input.val) := by
  obtain ⟨r, hr, hp⟩ := exists_ok_of_spec (StorageAux.fp_main input)
  have he := Result.ok_injective (hr.symm.trans h)
  subst r
  unfold StorageAux.FPPost at hp
  cases hd : Storage.decode (bytesOf input.val) with
  | none => simp [hd] at hp
  | some t =>
    rw [hd] at hp
    obtain ⟨k, hk, hv, -⟩ := hp
    cases hk
    obtain ⟨ht, hb⟩ := Math.Storage.decode_some _ (StorageAux.bytesOf_lt _) _ hd
    refine ⟨t, hv, ht, ?_⟩
    rw [← hb]
    exact Math.Storage.encode_compact_layout t ht hv.2.1

variable {data : List ℕ}

/-- The extracted leaf load agrees with the corresponding eight
bytes of the input expansion, for each direct or mirrored leaf slot. -/
theorem ReaderLayout.leaf_slot (hc : ReaderLayout key t data)
    (i : ℕ) (hi : i < t.n) (st en : Std.Usize)
    (hst : st.val = 8 * i) (hen : en.val = st.val + 8) :
    ∃ s a, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        key.leaves { start := st, «end» := en } = ok s ∧
      core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s = ok (.Ok a) ∧
      (core.num.U64.from_le_bytes a).val = readLeaf (segment data (leafOffset t.n + 8 * i) 8) := by
  obtain ⟨s, a, hs, ha, hread⟩ := DirectWalkAux.leaf_inv key t hc.view hc.range i hi st en
    (by rw [hc.layout.compact]; exact hst) hen
  exact ⟨s, a, hs, ha, hread.trans (hc.layout.leaves i hi).2.symm⟩

/-- Reading a node from either tree returns the very bytes at the
corresponding absolute offset of the original expanded key. The online
multiplier is twice the signed stored word in the compact format. -/
theorem ReaderLayout.node_slot (hc : ReaderLayout key t data)
    (right : Bool) (node level : Std.Usize) {d p j : ℕ} (hi : NodeIndex t.logn d p j)
    (hn : node.val = p) (hl : level.val = t.logn - d) :
    let path := if right then 2 ^ d - 1 - p else p
    let s := nodeSlot t.logn d path j
    let b := segment data (nodeOffset 8 t.n + 8 * s) 8
    ∃ row, signing.SigningKey.node_multipliers key right node level = ok row ∧
      segment (bytesOf row.val) (8 * j) 8 = b ∧
      nodeOnline true (readNode true b) = 2 * t.nodes.getD s 0 := by
  intro path s b
  let k := t.logn - (d + 2)
  have hkd : d + k + 2 = t.logn := by have := hi.1; unfold k; omega
  have hj : j < 2 ^ k := by
    have h := hi.2.2
    rw [Math.tl_pow_div _ _ hi.1] at h
    exact h
  obtain ⟨row, he, hlen, hread⟩ := DirectWalkAux.node_multipliers_spec key t hc.view hc.range right
    node level k d p hkd hi.2.1 hn (by omega)
  have hs : s < numNodes t.logn := nodeSlot_lt (tree_nodeIndex hi right)
  have hb := hc.layout.nodes _ hs
  refine ⟨row, he, ?_, ?_⟩
  · let cell := segment (bytesOf row.val) (8 * j) 8
    have heq := hread j hj
    unfold Walk.nodeWord at heq
    rw [hc.view.2.1] at heq
    change 2 * readNode true cell = 2 * t.nodes.getD s 0 at heq
    have hr : readNode true cell = t.nodes.getD s 0 := by omega
    have hc8 : cell.length = slotBytes true := by
      apply Math.Storage.segment_length
      rw [StorageAux.bytesOf_length, ← Slice.length]
      omega
    have hcell := Math.Storage.nodeCell_readNode true cell hc8
      (fun _ h => StorageAux.bytesOf_lt _ _ (Math.Storage.mem_segment h))
    exact hcell.symm.trans ((congrArg (nodeCell true) hr).trans hb.1.symm)
  · change 2 * readNode true b = _
    exact congrArg (fun z : ℤ => 2 * z) hb.2

/-- The preparation and reader agree on the same bytes. -/
theorem CodeSuccess.reader_layout (hc : CodeSuccess raw n t v key) (ht : InRange t) :
    ReaderLayout key t (bytesOf v.val) :=
  ⟨hc.view, ht, hc.slot_layout ht⟩

/-- All successful raw inputs produce this layout, with the reader and
the byte vector tied to the same extracted preparation call. -/
theorem ExternalPrefix.slot_layout {X : List ℕ → ℕ → ℕ} (hx : ExternalPrefix X)
    (h : preparation.prepare_key_q64 raw = ok (some v)) :
    ∃ n t k, CodeSuccess raw n t v k ∧ prepareAndRead raw = ok (some k) ∧
      InRange t ∧ CompactLayout t (bytesOf v.val) ∧
      t.logn = KeyDomain.logn n ∧
      (∀ s < numNodes t.logn, ∃! x : ℕ × ℕ × ℕ,
        NodeIndex t.logn x.1 x.2.1 x.2.2 ∧ nodeSlot t.logn x.1 x.2.1 x.2.2 = s ∧
        readNode true (segment (bytesOf v.val) (nodeOffset 8 t.n + 8 * s) 8) =
          t.nodes.getD (nodeSlot t.logn x.1 x.2.1 x.2.2) 0) := by
  obtain ⟨n, f, g, F, G, t, k, ha, hc, hk⟩ := hx.accepted h
  have hs := Prepare.shakeRefines_seedBytes (fun m a => SignLoop.prefixBytes (X m) a) hx.refines
  have ht := ha.in_range hs Tree.phaseTable_bounded
  have ly := hc.slot_layout ht
  refine ⟨n, t, k, hc, hk, ht, ly, ha.logn_eq, ?_⟩
  intro s hlt
  obtain ⟨x, ⟨hx, hxs⟩, hu⟩ := (Math.Storage.visit_slot_layout t.logn s).mp hlt
  exact ⟨x, ⟨hx, hxs, by rw [hxs]; exact (ly.nodes s hlt).2⟩,
    fun y hy => hu y ⟨hy.1, hy.2.1⟩⟩

end FalconQ64.Refine.FullExpansion
