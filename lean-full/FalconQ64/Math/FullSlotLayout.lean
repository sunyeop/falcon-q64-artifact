import FalconQ64.Math.TreeLayout

/-!
# The expanded-key slot partition (Appendix B.4)

Here `l = log₂ n`, the degree at depth `d` is `n / 2^d` and the number of
stored words per path is a quarter of that degree. A coordinate names
a *stored* node. A mirrored use of a multiplier does not allocate a second
copy. The two leaf words of a terminal path do occupy distinct slots.
-/

set_option autoImplicit false

namespace FalconQ64.Math.Storage

open FalconQ64.Spec FalconQ64.Spec.Storage

/-- The paper's `k`, in the form used by `nodeSlot`. -/
def nodeWidth (l d : ℕ) : ℕ := 2 ^ l / 2 ^ (d + 2)

theorem nodeWidth_degree (l d : ℕ) : nodeWidth l d = (2 ^ l / 2 ^ d) / 4 := by
  rw [nodeWidth, Nat.div_div_eq_div_mul, pow_add]
  rfl

/-- Exactly the internal depths have degree at least four. -/
theorem internal_depth (l d : ℕ) : 4 ≤ 2 ^ l / 2 ^ d ↔ d + 2 ≤ l := by
  rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm 4,
    show 2 ^ d * 4 = 2 ^ (d + 2) by rw [pow_add]; rfl]
  exact Nat.pow_le_pow_iff_right (by decide : 1 < 2)

theorem nodeIndex_degree (l d p j : ℕ) : NodeIndex l d p j ↔
    4 ≤ 2 ^ l / 2 ^ d ∧ p < 2 ^ d ∧ j < (2 ^ l / 2 ^ d) / 4 := by
  rw [internal_depth, ← nodeWidth_degree]
  rfl

theorem nodeSlot_degree (l d p j : ℕ) :
    nodeSlot l d p j = d * (2 ^ l / 4) + p * ((2 ^ l / 2 ^ d) / 4) + j := by
  rw [← nodeWidth_degree]
  rfl

theorem nodeWidth_pos {l d : ℕ} (hd : d + 2 ≤ l) : 0 < nodeWidth l d := by
  rw [nodeWidth, Math.tl_pow_div _ _ hd]
  positivity

theorem level_size {l d : ℕ} (hd : d + 2 ≤ l) :
    2 ^ d * nodeWidth l d = 2 ^ l / 4 := by
  rw [nodeWidth, Math.tl_pow_div _ _ hd, ← pow_add,
    show 4 = 2 ^ 2 by decide, Math.tl_pow_div _ _ (by omega)]
  congr 1
  omega

/-- Consecutive, disjoint, exhaustive path intervals within one depth.
The upper endpoint belongs to the next path, or to the next depth. -/
theorem path_partition {l d : ℕ} (hd : d + 2 ≤ l) (s : ℕ) :
    let q := 2 ^ l / 4
    let k := (2 ^ l / 2 ^ d) / 4
    (d * q ≤ s ∧ s < (d + 1) * q) ↔
      ∃! p : Fin (2 ^ d), d * q + p.val * k ≤ s ∧ s < d * q + (p.val + 1) * k := by
  intro q k
  have hk : 0 < k := by rw [show k = nodeWidth l d from (nodeWidth_degree l d).symm]; exact nodeWidth_pos hd
  have hq : 2 ^ d * k = q := by
    rw [show k = nodeWidth l d from (nodeWidth_degree l d).symm]
    exact level_size hd
  rw [Nat.succ_mul]
  constructor
  · rintro ⟨hlo, hhi⟩
    let z := s - d * q
    have hz : z < 2 ^ d * k := by rw [hq]; unfold z; omega
    have hp : z / k < 2 ^ d := (Nat.div_lt_iff_lt_mul hk).mpr hz
    have hlo' := Nat.div_mul_le_self z k
    have hhi' := Nat.lt_mul_div_succ z hk
    rw [Nat.mul_comm] at hhi'
    refine ⟨⟨z / k, hp⟩, ?_, ?_⟩
    · change d * q + z / k * k ≤ s ∧ s < d * q + (z / k + 1) * k
      unfold z at *
      omega
    · intro p hp'
      apply Fin.ext
      exact (Nat.div_eq_of_lt_le (show p.val * k ≤ z by unfold z; omega)
        (show z < (p.val + 1) * k by unfold z; omega)).symm
  · rintro ⟨p, hp, -⟩
    have ht : (p.val + 1) * k ≤ 2 ^ d * k := Nat.mul_le_mul_right k p.isLt
    rw [hq] at ht
    omega

/-- Ordinary triples with exactly the existing `NodeIndex` validity predicate. -/
abbrev NodeAddress (l : ℕ) := {x : ℕ × ℕ × ℕ // NodeIndex l x.1 x.2.1 x.2.2}

private def coordinateEquiv (l : ℕ) : NodeAddress l ≃
    Σ d : Fin (l - 1), Fin (2 ^ d.val) × Fin (nodeWidth l d.val) where
  toFun x := ⟨⟨x.val.1, by have := x.property.1; omega⟩,
    ⟨x.val.2.1, x.property.2.1⟩, ⟨x.val.2.2, x.property.2.2⟩⟩
  invFun x := ⟨(x.1.val, x.2.1.val, x.2.2.val), by
    exact ⟨by have := x.1.isLt; omega, x.2.1.isLt, x.2.2.isLt⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pairing path and frequency exhausts the `n / 4` slots at this depth. -/
def depthSlotEquiv (l : ℕ) (d : Fin (l - 1)) :
    Fin (2 ^ d.val) × Fin (nodeWidth l d.val) ≃ Fin (2 ^ l / 4) :=
  finProdFinEquiv.trans (finCongr (level_size (by have := d.isLt; omega)))

/-- The inverse uses quotient and remainder twice, first by the number
of slots per depth, then by the number of slots per path. -/
def nodeSlotEquiv (l : ℕ) : NodeAddress l ≃ Fin (numNodes l) :=
  (((coordinateEquiv l).trans (Equiv.sigmaCongrRight (depthSlotEquiv l))).trans
    (Equiv.sigmaEquivProd (Fin (l - 1)) (Fin (2 ^ l / 4)))).trans finProdFinEquiv

theorem nodeSlotEquiv_apply {l : ℕ} (x : NodeAddress l) :
    (nodeSlotEquiv l x).val = nodeSlot l x.val.1 x.val.2.1 x.val.2.2 := by
  change x.val.2.2 + nodeWidth l x.val.1 * x.val.2.1 + (2 ^ l / 4) * x.val.1 = _
  unfold nodeWidth nodeSlot
  ac_rfl

theorem nodeSlot_lt {l d p j : ℕ} (h : NodeIndex l d p j) :
    nodeSlot l d p j < numNodes l := by
  have e := (nodeSlotEquiv l ⟨(d, p, j), h⟩).isLt
  rw [nodeSlotEquiv_apply] at e
  exact e

/-- Every stored index comes from exactly one valid triple, and no
other integer is the slot of a valid triple. -/
theorem visit_slot_layout (l s : ℕ) : s < numNodes l ↔
    ∃! x : ℕ × ℕ × ℕ, NodeIndex l x.1 x.2.1 x.2.2 ∧ nodeSlot l x.1 x.2.1 x.2.2 = s := by
  constructor
  · intro hs
    let x := (nodeSlotEquiv l).symm ⟨s, hs⟩
    have e : (nodeSlotEquiv l x).val = s := congrArg Fin.val ((nodeSlotEquiv l).apply_symm_apply ⟨s, hs⟩)
    refine ⟨x.val, ⟨x.property, (nodeSlotEquiv_apply x).symm.trans e⟩, ?_⟩
    rintro y ⟨hy, hsy⟩
    have hxy : (⟨y, hy⟩ : NodeAddress l) = x := by
      apply (nodeSlotEquiv l).injective
      apply Fin.ext
      rw [nodeSlotEquiv_apply, e]
      exact hsy
    exact congrArg Subtype.val hxy
  · rintro ⟨x, ⟨hi, rfl⟩, -⟩
    exact nodeSlot_lt hi

/-- Terminal path `p` uses one final diagonal for two distinct slots.
The second half is addressed in reverse order. -/
def leafSlotEquiv (l : ℕ) (hl : 1 ≤ l) : Fin (2 ^ l / 2) × Bool ≃ Fin (2 ^ l) :=
  have hn : 2 ^ l = 2 * (2 ^ l / 2) := by
    rw [show 2 ^ l / 2 = 2 ^ l / 2 ^ 1 by rfl, Math.tl_pow_div _ _ hl, ← pow_succ']
    congr 1
    omega
  { toFun := fun x => ⟨if x.2 then 2 ^ l - 1 - x.1.val else x.1.val, by
      have := x.1.isLt
      split <;> omega⟩
    invFun := fun i => if h : i.val < 2 ^ l / 2 then (⟨i.val, h⟩, false)
      else (⟨2 ^ l - 1 - i.val, by omega⟩, true)
    left_inv := by
      rintro ⟨p, b⟩
      have := p.isLt
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        split <;> try omega
      all_goals apply Prod.ext <;> first | rfl | apply Fin.ext; dsimp; omega
    right_inv := by
      intro i
      apply Fin.ext
      dsimp only
      by_cases hi : i.val < 2 ^ l / 2
      · simp [hi]
      · simp [hi]
        omega }

theorem leafSlotEquiv_apply {l : ℕ} (hl : 1 ≤ l) (p : Fin (2 ^ l / 2)) (b : Bool) :
    (leafSlotEquiv l hl (p, b)).val = if b then 2 ^ l - 1 - p.val else p.val := rfl

/-- Extend a slot bijection to the actual half-open byte interval.
Every byte in the interval has a unique slot and byte number. -/
private def cellBytesEquiv {α : Type} {m : ℕ} (e : α ≃ Fin m) (w b : ℕ) :
    α × Fin w ≃ {a : ℕ // b ≤ a ∧ a < b + w * m} :=
  ((e.prodCongr (Equiv.refl (Fin w))).trans finProdFinEquiv).trans
    { toFun := fun s => ⟨b + s.val, by have := s.isLt; rw [Nat.mul_comm w]; omega⟩
      invFun := fun a => ⟨a.val - b, by have := a.property; rw [Nat.mul_comm m]; omega⟩
      left_inv := by intro s; apply Fin.ext; exact Nat.add_sub_cancel_left b s.val
      right_inv := by intro a; apply Subtype.ext; exact Nat.add_sub_of_le a.property.1 }

/-- No inter-slot padding in the node block, ending exactly where the hash begins. -/
def nodeByteEquiv (l w : ℕ) :
    NodeAddress l × Fin w ≃ {a : ℕ // nodeOffset w (2 ^ l) ≤ a ∧ a < hashOffset l w} :=
  cellBytesEquiv (nodeSlotEquiv l) w (nodeOffset w (2 ^ l))

theorem nodeByteEquiv_apply {l w : ℕ} (x : NodeAddress l) (i : Fin w) :
    (nodeByteEquiv l w (x, i)).val =
      nodeOffset w (2 ^ l) + w * nodeSlot l x.val.1 x.val.2.1 x.val.2.2 + i.val := by
  change nodeOffset w (2 ^ l) + (i.val + w * (nodeSlotEquiv l x).val) = _
  rw [nodeSlotEquiv_apply, Nat.add_comm i.val, Nat.add_assoc]

/-- The two slots per terminal path fill the leaf block, ending at the node block. -/
def leafByteEquiv (l w : ℕ) (hl : 1 ≤ l) :
    (Fin (2 ^ l / 2) × Bool) × Fin w ≃
      {a : ℕ // leafOffset (2 ^ l) ≤ a ∧ a < nodeOffset w (2 ^ l)} :=
  cellBytesEquiv (leafSlotEquiv l hl) w (leafOffset (2 ^ l))

theorem leafByteEquiv_apply {l w : ℕ} (hl : 1 ≤ l) (p : Fin (2 ^ l / 2)) (b : Bool) (i : Fin w) :
    (leafByteEquiv l w hl ((p, b), i)).val =
      leafOffset (2 ^ l) + w * (if b then 2 ^ l - 1 - p.val else p.val) + i.val := by
  change leafOffset (2 ^ l) + (i.val + w * (leafSlotEquiv l hl (p, b)).val) = _
  rw [leafSlotEquiv_apply, Nat.add_comm i.val, Nat.add_assoc]

/-! ## Values at the byte addresses of the compact format -/

theorem leafOffset_paper (n : ℕ) : leafOffset n = 1 + 14 * n := by
  unfold leafOffset rootOffset rootCellBytes
  omega

theorem nodeOffset_paper (n : ℕ) : nodeOffset 8 n = 1 + 14 * n + 8 * n := by
  rw [nodeOffset, leafOffset_paper]

theorem numNodes_paper (l : ℕ) (hl : 2 ≤ l) :
    numNodes l = (l - 1) * 2 ^ l / 4 :=
  (Nat.mul_div_assoc (l - 1) (show 4 ∣ 2 ^ l from Nat.pow_dvd_pow 2 hl)).symm

private theorem cell_at {α : Type} (xs : List α) (f : α → List ℕ) (z : α)
    (b : List ℕ) (base w m : ℕ) (hl : xs.length = m)
    (hf : ∀ x, (f x).length = w)
    (hb : segment b base (w * m) = xs.flatMap f) (i : ℕ) (hi : i < m) :
    segment b (base + w * i) w = f (xs.getD i z) := by
  have hi' : i < xs.length := by rw [hl]; exact hi
  have hw : w * i + w ≤ w * m := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left w hi
  rw [← segment_segment b base (w * m) _ _ hw, hb,
    segment_flatMap xs f w hf i hi', List.getD_eq_getElem _ _ hi']

/-- The paper's eight-byte layout, with the hash and seed immediately
following the internal slots. The bytes are parameterized so the same
statement can directly describe the result of the extracted writer. -/
structure CompactLayout (t : ExpandedKey) (b : List ℕ) : Prop where
  compact : t.compact = true
  header : b.head? = some (0x70 + t.logn)
  public_words : segment b 1 (2 * t.n) = t.h.flatMap hCell
  small : segment b (1 + 2 * t.n) t.n = t.f.map (twos 8)
  large : segment b (1 + 3 * t.n) t.n = t.bigF.map (twos 8)
  roots : ∀ i < t.n,
    let cell := segment b (1 + 4 * t.n + 10 * i) 10
    cell = leBytes 10 (twos 80 (t.roots.getD i 0)) ∧ readRoot cell = t.roots.getD i 0
  leaves : ∀ i < t.n,
    let cell := segment b (leafOffset t.n + 8 * i) 8
    cell = leBytes 8 (t.leaves.getD i 0) ∧ readLeaf cell = t.leaves.getD i 0
  nodes : ∀ i < numNodes t.logn,
    let cell := segment b (nodeOffset 8 t.n + 8 * i) 8
    cell = leBytes 8 (twos 64 (t.nodes.getD i 0)) ∧ readNode true cell = t.nodes.getD i 0
  hash : segment b (hashOffset t.logn 8) 64 = t.hashPub
  seed : segment b (hashOffset t.logn 8 + 64) 40 = t.seed
  size : b.length = hashOffset t.logn 8 + 104

theorem encode_compact_layout (t : ExpandedKey) (ht : InRange t) (hc : t.compact = true) :
    CompactLayout t (encode t) := by
  obtain ⟨hh, hf, hF, hr, hl, hn, hp, hs⟩ := encode_blocks t ht
  have hz := encode_header t
  have hlen := encode_length t ht
  obtain ⟨hlog, -, -, -, hrl, hll, hnl, -, -, -, -, -, hrb, hlb, hnb, -⟩ := ht
  rw [hc] at hz hl hn hp hs hlen hnb
  refine ⟨hc, hz, hh, hf, hF, ?_, ?_, ?_, hp, hs, ?_⟩
  · intro i hi
    have e := cell_at t.roots rootCell 0 _ _ _ _ hrl rootCell_length hr i hi
    refine ⟨e, ?_⟩
    change readRoot (segment (encode t) (rootOffset t.n + rootCellBytes * i) rootCellBytes) = _
    rw [e, List.getD_eq_getElem _ _ (by rw [hrl]; exact hi)]
    exact readRoot_rootCell _ (hrb _ (List.getElem_mem _))
  · intro i hi
    have e := cell_at t.leaves (leafCell true) 0 _ _ _ _ hll (leafCell_length true) hl i hi
    refine ⟨e, ?_⟩
    change readLeaf (segment (encode t) (leafOffset t.n + slotBytes true * i) (slotBytes true)) = _
    rw [e, List.getD_eq_getElem _ _ (by rw [hll]; exact hi)]
    exact readLeaf_leafCell true _ ((hlb _ (List.getElem_mem _)).2.trans_lt (isigmaBounds_lt _))
  · intro i hi
    have e := cell_at t.nodes (nodeCell true) 0 _ _ _ _ hnl (nodeCell_length true) hn i hi
    refine ⟨e, ?_⟩
    change readNode true (segment (encode t) (nodeOffset (slotBytes true) t.n +
      slotBytes true * i) (slotBytes true)) = _
    rw [e, List.getD_eq_getElem _ _ (by rw [hnl]; exact hi)]
    exact readNode_nodeCell true _ (hnb _ (List.getElem_mem _))
  · exact hlen.trans (hashOffset_add t.logn 8 (by omega)).symm

/-- The address formula in terms of the degree at depth `d`, with
a signed read back from exactly those eight bytes. -/
theorem CompactLayout.visit {t : ExpandedKey} {b : List ℕ} (h : CompactLayout t b)
    {d p j : ℕ} (hi : NodeIndex t.logn d p j) :
    let s := d * (t.n / 4) + p * ((t.n / 2 ^ d) / 4) + j
    let cell := segment b (1 + 14 * t.n + 8 * t.n + 8 * s) 8
    let word := t.nodes.getD (nodeSlot t.logn d p j) 0
    cell = leBytes 8 (twos 64 word) ∧ readNode true cell = word := by
  have e := h.nodes _ (nodeSlot_lt hi)
  dsimp only at e ⊢
  rw [nodeOffset_paper, nodeSlot_degree] at e
  rw [nodeSlot_degree]
  exact e

/-- The reader reuses the same stored array for the two trees.
Path reversal is a permutation of the paths at each depth. -/
def rightPathEquiv (d : ℕ) : Fin (2 ^ d) ≃ Fin (2 ^ d) where
  toFun p := ⟨2 ^ d - 1 - p.val, by omega⟩
  invFun p := ⟨2 ^ d - 1 - p.val, by omega⟩
  left_inv p := by apply Fin.ext; dsimp; omega
  right_inv p := by apply Fin.ext; dsimp; omega

theorem tree_nodeIndex {l d p j : ℕ} (hi : NodeIndex l d p j) (right : Bool) :
    NodeIndex l d (if right then 2 ^ d - 1 - p else p) j := by
  refine ⟨hi.1, ?_, hi.2.2⟩
  split
  · exact (rightPathEquiv d ⟨p, hi.2.1⟩).isLt
  · exact hi.2.1

theorem CompactLayout.root_pair {t : ExpandedKey} {b : List ℕ} (h : CompactLayout t b)
    (i : ℕ) (hi : i < t.n / 2) :
    readRoot (segment b (1 + 4 * t.n + 10 * i) 10) = t.roots.getD i 0 ∧
    readRoot (segment b (1 + 4 * t.n + 10 * (t.n / 2 + i)) 10) =
      t.roots.getD (t.n / 2 + i) 0 :=
  ⟨(h.roots i (by omega)).2, (h.roots _ (by omega)).2⟩

/-- The two leaf slots for one path are ordered from opposite ends of the array. -/
theorem CompactLayout.leaf_pair {t : ExpandedKey} {b : List ℕ} (h : CompactLayout t b)
    (p : ℕ) (hp : p < t.n / 2) :
    p < t.n - 1 - p ∧
    readLeaf (segment b (1 + 14 * t.n + 8 * p) 8) = t.leaves.getD p 0 ∧
    readLeaf (segment b (1 + 14 * t.n + 8 * (t.n - 1 - p)) 8) =
      t.leaves.getD (t.n - 1 - p) 0 := by
  rw [← leafOffset_paper]
  exact ⟨by omega, (h.leaves p (by omega)).2, (h.leaves _ (by omega)).2⟩

end FalconQ64.Math.Storage
