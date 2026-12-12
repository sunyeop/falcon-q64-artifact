/-
Word storage (`compact_decode_exact`, `layout_roundtrip`) and the expanded-key layout
(`visit_slot_layout`).

Paper: primitive.tex §`app:expanded-key-layout`; preparation.tex (sizes); implementation.tex (cell
formats); online.tex (reader).
Rust: lib.rs (`write_root`, `read_root`, `expanded_key_len`), preparation/strict_tree.rs
(`put_word`, `descend` slot formula), signing/mod.rs (`SigningKey::from_prepared`),
signing/fixed.rs (`gamma_word`).

The compact size is `105 + (2 log2 n + 20) n` bytes (preparation.tex). The lemmas are stated for
the generic Spec format flag; the reader accepts `compact = true` only (`decode_encode`,
`decode_compact`).
-/
import FalconQ64.Spec.Storage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace FalconQ64.Math.Storage

open FalconQ64.Spec FalconQ64.Spec.Storage

/-! ### Helpers on lists -/

theorem length_flatMap_const {α : Type _} (l : List α) (f : α → List ℕ) (k : ℕ)
    (hf : ∀ a, (f a).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]
    ring

theorem map_eq_self {α : Type _} (l : List α) (f : α → α) (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h a (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem a hx))⟩

theorem flatMap_congr' {α β : Type _} (l : List α) (f g : α → List β) (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem segment_length (b : List ℕ) (o len : ℕ) (h : o + len ≤ b.length) :
    (segment b o len).length = len := by
  simp [segment]; omega

theorem mem_segment {b : List ℕ} {o len x : ℕ} (h : x ∈ segment b o len) : x ∈ b :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem segment_append_right (A B : List ℕ) (o len : ℕ) :
    segment (A ++ B) (A.length + o) len = segment B o len := by
  unfold segment
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

theorem segment_cons (a : ℕ) (B : List ℕ) (o len : ℕ) : segment (a :: B) (1 + o) len = segment B o len := by
  simp [segment, Nat.add_comm 1 o]

theorem segment_head (B C : List ℕ) : segment (B ++ C) 0 B.length = B := by
  simp [segment]

theorem segment_all (B : List ℕ) (o : ℕ) (h : B.length ≤ o) : segment B 0 o = B := by
  simp [segment, List.take_of_length_le h]

theorem segment_segment (b : List ℕ) (o len o' len' : ℕ) (h : o' + len' ≤ len) :
    segment (segment b o len) o' len' = segment b (o + o') len' := by
  unfold segment
  rw [List.drop_take, List.drop_drop, List.take_take]
  congr 1
  omega

theorem drop_eq_segment_append (b : List ℕ) (o len : ℕ) : b.drop o = segment b o len ++ b.drop (o + len) := by
  unfold segment
  rw [← List.drop_drop, List.take_append_drop]

theorem segment_flatMap {α : Type _} (l : List α) (f : α → List ℕ) (k : ℕ) (hf : ∀ a, (f a).length = k)
    (j : ℕ) (hj : j < l.length) : segment (l.flatMap f) (k * j) k = f l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      simp only [segment, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      exact List.take_left' (hf a)
    | succ j =>
      have e : k * (j + 1) = (f a).length + k * j := by rw [hf]; ring
      rw [e, segment_append_right, List.getElem_cons_succ]
      exact ih j (by simp at hj; omega)

theorem length_cells (k : ℕ) (l : List ℕ) : (cells k l).length = l.length / k := by
  simp [cells]

theorem getElem_cells (k : ℕ) (l : List ℕ) (i : ℕ) (h : i < (cells k l).length) :
    (cells k l)[i] = segment l (k * i) k := by
  simp [cells, segment]

theorem length_of_mem_cells {k : ℕ} {l c : List ℕ} (h : c ∈ cells k l) : c.length = k := by
  simp only [cells, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  have h1 : k * (i + 1) ≤ l.length := le_trans (Nat.mul_le_mul_left k hi) (Nat.mul_div_le l.length k)
  rw [Nat.mul_succ] at h1
  simp; omega

theorem mem_of_mem_cells {k : ℕ} {l c : List ℕ} {x : ℕ} (h : c ∈ cells k l) (hx : x ∈ c) : x ∈ l := by
  simp only [cells, List.mem_map, List.mem_range] at h
  obtain ⟨i, _, rfl⟩ := h
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem cells_flatMap {α : Type _} (l : List α) (f : α → List ℕ) (k : ℕ) (hk : 0 < k)
    (hf : ∀ a, (f a).length = k) : cells k (l.flatMap f) = l.map f := by
  apply List.ext_getElem
  · simp [length_cells, length_flatMap_const l f k hf, Nat.mul_div_cancel_left _ hk]
  · intro i h1 h2
    rw [getElem_cells, List.getElem_map]
    exact segment_flatMap l f k hf i (by simpa using h2)

theorem flatMap_range_segments (s : List ℕ) (k m : ℕ) :
    (List.range m).flatMap (fun i => segment s (k * i) k) = s.take (k * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, segment]
    rw [Nat.mul_succ, List.take_add]

theorem cells_flatMap_inv (k : ℕ) (s : List ℕ) (g : List ℕ → List ℕ) (hk : 0 < k) (hdiv : k ∣ s.length)
    (hg : ∀ c ∈ cells k s, g c = c) : (cells k s).flatMap g = s := by
  rw [flatMap_congr' _ g (fun c => c) hg]
  have e : (cells k s).flatMap (fun c => c) = (List.range (s.length / k)).flatMap (fun i => segment s (k * i) k) := by
    simp only [cells, List.flatMap_map]
    rfl
  rw [e, flatMap_range_segments, Nat.mul_div_cancel' hdiv, List.take_length]

/-! ### Little-endian bytes and two's complement -/

theorem leBytes_succ (k x : ℕ) : leBytes (k + 1) x = x % 256 :: leBytes k (x / 256) := by
  unfold leBytes
  rw [List.range_succ_eq_map]
  simp [Function.comp_def, pow_succ', Nat.div_div_eq_div_mul]

theorem pow256 (k : ℕ) : (256 : ℕ) ^ k = 2 ^ (8 * k) := by
  rw [pow_mul]; norm_num

theorem leBytes_length (k x : ℕ) : (leBytes k x).length = k := by simp [leBytes]

/-- Only the low `k` bytes of `x` are written. -/
theorem leBytes_mod (k x : ℕ) : leBytes k (x % 256 ^ k) = leBytes k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [leBytes_succ, leBytes_succ, pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

theorem leValue_leBytes (k x : ℕ) (hx : x < 256 ^ k) : leValue (leBytes k x) = x := by
  induction k generalizing x with
  | zero => simp at hx; subst hx; rfl
  | succ k ih =>
    rw [leBytes_succ]
    simp only [leValue]
    rw [ih (x / 256) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hx))]
    omega

theorem leBytes_leValue (l : List ℕ) (hl : ∀ b ∈ l, b < 256) : leBytes l.length (leValue l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb := hl b List.mem_cons_self
    simp only [List.length_cons, leValue]
    rw [leBytes_succ]
    have e1 : (b + 256 * leValue l) % 256 = b := by omega
    have e2 : (b + 256 * leValue l) / 256 = leValue l := by omega
    rw [e1, e2, ih (fun x hx => hl x (List.mem_cons_of_mem b hx))]

theorem leValue_lt (l : List ℕ) (hl : ∀ b ∈ l, b < 256) : leValue l < 256 ^ l.length := by
  induction l with
  | nil => simp [leValue]
  | cons b l ih =>
    have hb := hl b List.mem_cons_self
    have := ih (fun x hx => hl x (List.mem_cons_of_mem b hx))
    simp only [leValue, List.length_cons, pow_succ']
    omega

theorem leBytes_add (j k x : ℕ) : leBytes (j + k) x = leBytes j x ++ leBytes k (x / 256 ^ j) := by
  induction j generalizing x with
  | zero => simp [leBytes]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega, leBytes_succ, leBytes_succ, ih, pow_succ',
      Nat.div_div_eq_div_mul]
    rfl

/-- In the Spec format `compact = false`, a leaf word below `2^64` carries four zero padding
bytes. -/
theorem leBytes_pad (x : ℕ) (hx : x < 2 ^ 64) : leBytes 12 x = leBytes 8 x ++ [0, 0, 0, 0] := by
  rw [show (12 : ℕ) = 8 + 4 from rfl, leBytes_add, Nat.div_eq_of_lt (lt_of_lt_of_eq hx (by norm_num))]
  rfl

theorem twos_cast (bits : ℕ) (x : ℤ) : (twos bits x : ℤ) = x % 2 ^ bits :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem twos_lt (bits : ℕ) (x : ℤ) : twos bits x < 2 ^ bits := by
  have h := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 ^ bits by positivity)
  rw [← twos_cast] at h
  exact_mod_cast h

/-- The low bits of a wider two's complement word are the two's complement of the narrower width
(Rust: the low bytes of `i128::to_le_bytes` / of the `u128` word `node`). -/
theorem twos_twos (k bits : ℕ) (x : ℤ) (h : bits ≤ k) : twos k x % 2 ^ bits = twos bits x := by
  have key : ((twos k x % 2 ^ bits : ℕ) : ℤ) = (twos bits x : ℤ) := by
    push_cast [twos_cast]
    exact Int.emod_emod_of_dvd x (pow_dvd_pow 2 h)
  exact_mod_cast key

theorem twos_nonneg_eq (b : ℕ) (x : ℤ) (h0 : 0 ≤ x) (h1 : x < 2 ^ b) : (twos b x : ℤ) = x := by
  rw [twos_cast]; exact Int.emod_eq_of_lt h0 h1

theorem twos_neg_eq (b : ℕ) (x : ℤ) (h0 : x < 0) (h1 : -2 ^ b ≤ x) : (twos b x : ℤ) = x + 2 ^ b := by
  rw [twos_cast]
  have e : (x + 2 ^ b) % 2 ^ b = x + 2 ^ b := Int.emod_eq_of_lt (by linarith) (by linarith)
  rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod] at e
  exact e

/-- Signed round trip of a `bits`-bit cell, for the full two's complement range. -/
theorem signExtend_twos (bits : ℕ) (hb : 1 ≤ bits) (x : ℤ)
    (hx : -(2 : ℤ) ^ (bits - 1) ≤ x ∧ x < 2 ^ (bits - 1)) : signExtend bits (twos bits x) = x := by
  obtain ⟨c, rfl⟩ : ∃ c, bits = c + 1 := ⟨bits - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hx
  have h2 : (2 : ℤ) ^ (c + 1) = 2 * 2 ^ c := by ring
  have hP : (0 : ℤ) < 2 ^ c := by positivity
  unfold signExtend
  simp only [Nat.add_sub_cancel]
  rcases le_or_gt 0 x with h0 | h0
  · have ht := twos_nonneg_eq (c + 1) x h0 (by linarith)
    split_ifs with hw
    · exact ht
    · exfalso
      have : (2 : ℤ) ^ c ≤ (twos (c + 1) x : ℤ) := by exact_mod_cast (not_lt.mp hw)
      linarith
  · have ht := twos_neg_eq (c + 1) x h0 (by linarith)
    split_ifs with hw
    · exfalso
      have : (twos (c + 1) x : ℤ) < 2 ^ c := by exact_mod_cast hw
      linarith
    · rw [ht]; ring

theorem twos_signExtend (bits : ℕ) (hb : 1 ≤ bits) (w : ℕ) (hw : w < 2 ^ bits) :
    twos bits (signExtend bits w) = w := by
  obtain ⟨c, rfl⟩ : ∃ c, bits = c + 1 := ⟨bits - 1, by omega⟩
  have h2 : (2 : ℤ) ^ (c + 1) = 2 * 2 ^ c := by ring
  have hw' : (w : ℤ) < 2 ^ (c + 1) := by exact_mod_cast hw
  unfold signExtend
  simp only [Nat.add_sub_cancel]
  split_ifs with h
  · have := twos_nonneg_eq (c + 1) (w : ℤ) (by positivity) hw'
    exact_mod_cast this
  · have hge : (2 : ℤ) ^ c ≤ (w : ℤ) := by exact_mod_cast (not_lt.mp h)
    have := twos_neg_eq (c + 1) ((w : ℤ) - 2 ^ (c + 1)) (by linarith) (by linarith)
    have e : (twos (c + 1) ((w : ℤ) - 2 ^ (c + 1)) : ℤ) = (w : ℤ) := by rw [this]; ring
    exact_mod_cast e

theorem signExtend_range (bits : ℕ) (hb : 1 ≤ bits) (w : ℕ) (hw : w < 2 ^ bits) :
    -(2 : ℤ) ^ (bits - 1) ≤ signExtend bits w ∧ signExtend bits w < 2 ^ (bits - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, bits = c + 1 := ⟨bits - 1, by omega⟩
  have h2 : (2 : ℤ) ^ (c + 1) = 2 * 2 ^ c := by ring
  have hP : (0 : ℤ) < 2 ^ c := by positivity
  have hw' : (w : ℤ) < 2 ^ (c + 1) := by exact_mod_cast hw
  unfold signExtend
  simp only [Nat.add_sub_cancel]
  split_ifs with h
  · have : (w : ℤ) < 2 ^ c := by exact_mod_cast h
    constructor <;> linarith [(Nat.cast_nonneg w : (0 : ℤ) ≤ w)]
  · have : (2 : ℤ) ^ c ≤ (w : ℤ) := by exact_mod_cast (not_lt.mp h)
    constructor <;> linarith

/-! ### Root cells (signed Q16.64, ten bytes) -/

theorem rootCell_length (x : ℤ) : (rootCell x).length = rootCellBytes := leBytes_length _ _

/-- Rust `write_root` stores the low ten bytes of `i128::to_le_bytes(x)`. -/
theorem rootCell_wide (x : ℤ) : leBytes rootCellBytes (twos 128 x) = rootCell x := by
  unfold rootCell
  rw [← leBytes_mod, pow256]
  congr 1
  exact twos_twos _ _ _ (by norm_num [rootCellBytes])

/-- Round trip of a signed 80-bit cell with sign extension, on the whole cell range. -/
theorem readRoot_rootCell (x : ℤ) (hx : -rootLimit ≤ x ∧ x < rootLimit) : readRoot (rootCell x) = x := by
  unfold readRoot rootCell
  rw [List.take_of_length_le (by rw [leBytes_length]),
    leValue_leBytes _ _ (by rw [pow256]; exact twos_lt _ _)]
  exact signExtend_twos _ (by norm_num [rootCellBytes]) x (by simpa only [rootLimit] using hx)

theorem rootCell_readRoot (c : List ℕ) (hc : c.length = rootCellBytes) (hb : ∀ b ∈ c, b < 256) :
    rootCell (readRoot c) = c := by
  unfold rootCell readRoot
  rw [List.take_of_length_le (by omega),
    twos_signExtend _ (by norm_num [rootCellBytes]) _ (by rw [← pow256, ← hc]; exact leValue_lt c hb), ← hc]
  exact leBytes_leValue c hb

theorem leValue_take_lt (c : List ℕ) (hb : ∀ b ∈ c, b < 256) (k : ℕ) :
    leValue (c.take k) < 2 ^ (8 * k) := by
  rw [← pow256]
  calc leValue (c.take k) < 256 ^ (c.take k).length :=
        leValue_lt _ (fun b hb' => hb b (List.mem_of_mem_take hb'))
    _ ≤ 256 ^ k := Nat.pow_le_pow_right (by norm_num) (List.length_take_le _ _)

theorem readRoot_range (c : List ℕ) (hb : ∀ b ∈ c, b < 256) :
    -rootLimit ≤ readRoot c ∧ readRoot c < rootLimit := by
  unfold readRoot rootLimit
  exact signExtend_range _ (by norm_num [rootCellBytes]) _ (leValue_take_lt c hb _)

/-! ### Internal words -/

theorem nodeBits_pos (c : Bool) : 1 ≤ nodeBits c := by cases c <;> decide

theorem nodeCell_length (c : Bool) (m : ℤ) : (nodeCell c m).length = slotBytes c := leBytes_length _ _

/-- `put_word` (`w` bytes) on the two's complement `u128` word of a signed `m` writes `nodeCell`. -/
theorem nodeCell_wide (c : Bool) (m : ℤ) : leBytes (slotBytes c) (twos 128 m) = nodeCell c m := by
  unfold nodeCell
  rw [← leBytes_mod, pow256]
  congr 1
  exact twos_twos 128 (nodeBits c) m (by cases c <;> decide)

theorem readNode_nodeCell (c : Bool) (m : ℤ)
    (hm : -(2 : ℤ) ^ (nodeBits c - 1) ≤ m ∧ m < 2 ^ (nodeBits c - 1)) : readNode c (nodeCell c m) = m := by
  unfold readNode nodeCell
  rw [List.take_of_length_le (by rw [leBytes_length]),
    leValue_leBytes _ _ (by rw [pow256]; exact twos_lt _ _)]
  exact signExtend_twos _ (nodeBits_pos c) m hm

theorem nodeCell_readNode (c : Bool) (cell : List ℕ) (hc : cell.length = slotBytes c)
    (hb : ∀ b ∈ cell, b < 256) : nodeCell c (readNode c cell) = cell := by
  unfold nodeCell readNode
  rw [List.take_of_length_le (by omega),
    twos_signExtend _ (nodeBits_pos c) _ (by
      show leValue cell < 2 ^ (8 * slotBytes c)
      rw [← pow256, ← hc]; exact leValue_lt cell hb), ← hc]
  exact leBytes_leValue cell hb

theorem readNode_range (c : Bool) (cell : List ℕ) (hb : ∀ b ∈ cell, b < 256) :
    -(2 : ℤ) ^ (nodeBits c - 1) ≤ readNode c cell ∧ readNode c cell < 2 ^ (nodeBits c - 1) := by
  unfold readNode
  exact signExtend_range _ (nodeBits_pos c) _ (leValue_take_lt cell hb _)

/-! ### Leaves -/

theorem leafCell_length (c : Bool) (v : ℕ) : (leafCell c v).length = slotBytes c := leBytes_length _ _

theorem leafCell_full (v : ℕ) (hv : v < 2 ^ 64) : leafCell false v = leBytes 8 v ++ [0, 0, 0, 0] :=
  leBytes_pad v hv

theorem leafCell_take (c : Bool) (v : ℕ) (hv : v < 2 ^ 64) : (leafCell c v).take 8 = leBytes 8 v := by
  cases c with
  | true => exact List.take_of_length_le (by simp [leafCell, slotBytes, leBytes_length])
  | false => rw [leafCell_full v hv]; exact List.take_left' (leBytes_length _ _)

theorem readLeaf_leafCell (c : Bool) (v : ℕ) (hv : v < 2 ^ 64) : readLeaf (leafCell c v) = v := by
  unfold readLeaf
  rw [leafCell_take c v hv]
  exact leValue_leBytes 8 v (lt_of_lt_of_eq hv (by norm_num))

theorem isigmaBounds_lt (d : Degree) : (isigmaBounds d).2 < 2 ^ 64 := by
  cases d <;> simp [isigmaBounds]

theorem leafValid_leafCell (c : Bool) (d : Degree) (v : ℕ)
    (hv : (isigmaBounds d).1 ≤ v ∧ v ≤ (isigmaBounds d).2) :
    leafValid d c (leafCell c v) = true := by
  have hlt : v < 2 ^ 64 := lt_of_le_of_lt hv.2 (isigmaBounds_lt d)
  unfold leafValid
  rw [readLeaf_leafCell c v hlt]
  cases c with
  | true => simp [hv.1, hv.2]
  | false =>
    rw [leafCell_full v hlt, List.drop_left' (leBytes_length _ _)]
    simp [hv.1, hv.2]

/-! ### Sizes and offsets -/

theorem hashOffset_add (logn w : ℕ) (h : 2 ≤ logn) : hashOffset logn w + 104 = expandedKeyLen logn w := by
  simp only [hashOffset, nodeOffset, expandedKeyLen, numNodes]; ring

/-- Lengths of the blocks of `encode`. -/
theorem block_lengths (t : ExpandedKey) :
    (t.h.flatMap hCell).length = 2 * t.h.length ∧
    (t.roots.flatMap rootCell).length = rootCellBytes * t.roots.length ∧
    (t.leaves.flatMap (leafCell t.compact)).length = slotBytes t.compact * t.leaves.length ∧
    (t.nodes.flatMap (nodeCell t.compact)).length = slotBytes t.compact * t.nodes.length :=
  ⟨length_flatMap_const _ _ _ (fun _ => leBytes_length _ _),
   length_flatMap_const _ _ _ rootCell_length,
   length_flatMap_const _ _ _ (leafCell_length _),
   length_flatMap_const _ _ _ (nodeCell_length _)⟩

theorem encode_length (t : ExpandedKey) (ht : InRange t) :
    (encode t).length = expandedKeyLen t.logn (slotBytes t.compact) := by
  obtain ⟨_, hh, hf, hF, hr, hlv, hn, hhp, hs, -⟩ := ht
  obtain ⟨L1, L2, L3, L4⟩ := block_lengths t
  simp only [encode, List.length_append, List.length_singleton, List.length_map, L1, L2, L3, L4,
    hh, hf, hF, hr, hlv, hn, hhp, hs, ExpandedKey.n, expandedKeyLen, leafOffset, rootOffset, numNodes]
  ring

/-! ### Byte positions in `encode` (paper primitive.tex §`app:expanded-key-layout`) -/

theorem slotBytes_pos (c : Bool) : 0 < slotBytes c := by cases c <;> decide

theorem slotBytes_ge8 (c : Bool) : 8 ≤ slotBytes c := by cases c <;> decide

theorem encode_cons (t : ExpandedKey) :
    encode t = (tagOf t.compact + t.logn) :: (t.h.flatMap hCell ++ (t.f.map (twos 8) ++
      (t.bigF.map (twos 8) ++ (t.roots.flatMap rootCell ++ (t.leaves.flatMap (leafCell t.compact) ++
      (t.nodes.flatMap (nodeCell t.compact) ++ (t.hashPub ++ t.seed))))))) := by
  simp [encode]

theorem segment_chain (a : ℕ) (B1 B2 B3 B4 B5 B6 B7 B8 : List ℕ) :
    segment (a :: (B1 ++ (B2 ++ (B3 ++ (B4 ++ (B5 ++ (B6 ++ (B7 ++ B8)))))))) 1 B1.length = B1 ∧
    segment (a :: (B1 ++ (B2 ++ (B3 ++ (B4 ++ (B5 ++ (B6 ++ (B7 ++ B8))))))))
      (1 + B1.length) B2.length = B2 ∧
    segment (a :: (B1 ++ (B2 ++ (B3 ++ (B4 ++ (B5 ++ (B6 ++ (B7 ++ B8))))))))
      (1 + B1.length + B2.length) B3.length = B3 ∧
    segment (a :: (B1 ++ (B2 ++ (B3 ++ (B4 ++ (B5 ++ (B6 ++ (B7 ++ B8))))))))
      (1 + B1.length + B2.length + B3.length) B4.length = B4 ∧
    segment (a :: (B1 ++ (B2 ++ (B3 ++ (B4 ++ (B5 ++ (B6 ++ (B7 ++ B8))))))))
      (1 + B1.length + B2.length + B3.length + B4.length) B5.length = B5 ∧
    segment (a :: (B1 ++ (B2 ++ (B3 ++ (B4 ++ (B5 ++ (B6 ++ (B7 ++ B8))))))))
      (1 + B1.length + B2.length + B3.length + B4.length + B5.length) B6.length = B6 ∧
    segment (a :: (B1 ++ (B2 ++ (B3 ++ (B4 ++ (B5 ++ (B6 ++ (B7 ++ B8))))))))
      (1 + B1.length + B2.length + B3.length + B4.length + B5.length + B6.length) B7.length = B7 ∧
    segment (a :: (B1 ++ (B2 ++ (B3 ++ (B4 ++ (B5 ++ (B6 ++ (B7 ++ B8))))))))
      (1 + B1.length + B2.length + B3.length + B4.length + B5.length + B6.length + B7.length)
      B8.length = B8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (1 : ℕ) = 1 + 0 by rfl, segment_cons, segment_head]
  · rw [show 1 + B1.length = 1 + (B1.length + 0) by ring, segment_cons, segment_append_right, segment_head]
  · rw [show 1 + B1.length + B2.length = 1 + (B1.length + (B2.length + 0)) by ring, segment_cons,
      segment_append_right, segment_append_right, segment_head]
  · rw [show 1 + B1.length + B2.length + B3.length = 1 + (B1.length + (B2.length + (B3.length + 0))) by ring,
      segment_cons, segment_append_right, segment_append_right, segment_append_right, segment_head]
  · rw [show 1 + B1.length + B2.length + B3.length + B4.length =
        1 + (B1.length + (B2.length + (B3.length + (B4.length + 0)))) by ring,
      segment_cons, segment_append_right, segment_append_right, segment_append_right, segment_append_right,
      segment_head]
  · rw [show 1 + B1.length + B2.length + B3.length + B4.length + B5.length =
        1 + (B1.length + (B2.length + (B3.length + (B4.length + (B5.length + 0))))) by ring,
      segment_cons, segment_append_right, segment_append_right, segment_append_right, segment_append_right,
      segment_append_right, segment_head]
  · rw [show 1 + B1.length + B2.length + B3.length + B4.length + B5.length + B6.length =
        1 + (B1.length + (B2.length + (B3.length + (B4.length + (B5.length + (B6.length + 0)))))) by ring,
      segment_cons, segment_append_right, segment_append_right, segment_append_right, segment_append_right,
      segment_append_right, segment_append_right, segment_head]
  · rw [show 1 + B1.length + B2.length + B3.length + B4.length + B5.length + B6.length + B7.length =
        1 + (B1.length + (B2.length + (B3.length + (B4.length + (B5.length + (B6.length +
          (B7.length + 0))))))) by ring,
      segment_cons, segment_append_right, segment_append_right, segment_append_right, segment_append_right,
      segment_append_right, segment_append_right, segment_append_right, segment_all _ _ le_rfl]

/-- The eight blocks of `encode`, at their offsets. -/
theorem encode_blocks (t : ExpandedKey) (ht : InRange t) :
    segment (encode t) 1 (2 * t.n) = t.h.flatMap hCell ∧
    segment (encode t) (1 + 2 * t.n) t.n = t.f.map (twos 8) ∧
    segment (encode t) (1 + 3 * t.n) t.n = t.bigF.map (twos 8) ∧
    segment (encode t) (rootOffset t.n) (rootCellBytes * t.n) = t.roots.flatMap rootCell ∧
    segment (encode t) (leafOffset t.n) (slotBytes t.compact * t.n) = t.leaves.flatMap (leafCell t.compact) ∧
    segment (encode t) (nodeOffset (slotBytes t.compact) t.n) (slotBytes t.compact * numNodes t.logn) =
      t.nodes.flatMap (nodeCell t.compact) ∧
    segment (encode t) (hashOffset t.logn (slotBytes t.compact)) 64 = t.hashPub ∧
    segment (encode t) (hashOffset t.logn (slotBytes t.compact) + 64) 40 = t.seed := by
  obtain ⟨_, hh, hf, hF, hr, hlv, hn, hhp, hs, -⟩ := ht
  obtain ⟨L1, L2, L3, L4⟩ := block_lengths t
  have Lf : (t.f.map (twos 8)).length = t.n := by simp [hf]
  have LF : (t.bigF.map (twos 8)).length = t.n := by simp [hF]
  obtain ⟨C1, C2, C3, C4, C5, C6, C7, C8⟩ := segment_chain (tagOf t.compact + t.logn) (t.h.flatMap hCell)
    (t.f.map (twos 8)) (t.bigF.map (twos 8)) (t.roots.flatMap rootCell) (t.leaves.flatMap (leafCell t.compact))
    (t.nodes.flatMap (nodeCell t.compact)) t.hashPub t.seed
  rw [← encode_cons] at C1 C2 C3 C4 C5 C6 C7 C8
  simp only [L1, L2, L3, L4, Lf, LF, hh, hr, hlv, hn, hhp, hs] at C1 C2 C3 C4 C5 C6 C7 C8
  refine ⟨C1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact C2
  · convert C3 using 2; ring
  · convert C4 using 2; simp only [rootOffset]; ring
  · convert C5 using 2; simp only [leafOffset, rootOffset]; ring
  · convert C6 using 2; simp only [nodeOffset, leafOffset, rootOffset]; ring
  · convert C7 using 2; simp only [hashOffset, nodeOffset, leafOffset, rootOffset, ExpandedKey.n]; ring
  · convert C8 using 2; simp only [hashOffset, nodeOffset, leafOffset, rootOffset, ExpandedKey.n]; ring

theorem encode_header (t : ExpandedKey) : (encode t).head? = some (tagOf t.compact + t.logn) := by
  rw [encode_cons]; rfl

/-! ### Slot partition (`visit_slot_layout`) -/

/-- Depth `d ≤ log2 n - 2`, path `p < 2^d`, frequency `j < m/2 = n / 2^(d+2)`. -/
def NodeIndex (logn d p j : ℕ) : Prop := d + 2 ≤ logn ∧ p < 2 ^ d ∧ j < 2 ^ logn / 2 ^ (d + 2)

/-! ### The codec (`layout_roundtrip`) -/

theorem headerLayout_lt (b0 : ℕ) (hb : b0 < 256) : headerLayout b0 =
    if b0 = 0x79 then some (9, true) else if b0 = 0x7a then some (10, true) else none := by
  revert b0; decide +kernel

theorem headerLayout_eq_some (b0 logn : ℕ) (c : Bool) (hb : b0 < 256) :
    headerLayout b0 = some (logn, c) ↔ (logn = 9 ∨ logn = 10) ∧ c = true ∧ b0 = tagOf c + logn := by
  rw [headerLayout_lt b0 hb]
  cases c <;> split_ifs <;> simp_all [tagOf, tagCompact, tagFull] <;> omega

/-- The body of `decode` after the header (a copy of the definition, for rewriting). -/
def decodeBody (b : List ℕ) (logn : ℕ) (compact : Bool) : Option ExpandedKey :=
  let n := 2 ^ logn
  let w := slotBytes compact
  if b.length ≠ expandedKeyLen logn w then none
  else
    let hBytes := segment b 1 (2 * n)
    let leafBytes := segment b (leafOffset n) (w * n)
    if (cells 2 hBytes).all hValid && (cells w leafBytes).all (leafValid (degreeOf logn) compact) then
      some
        { logn := logn
          compact := compact
          h := (cells 2 hBytes).map leValue
          f := (segment b (1 + 2 * n) n).map (signExtend 8)
          bigF := (segment b (1 + 3 * n) n).map (signExtend 8)
          roots := (cells rootCellBytes (segment b (rootOffset n) (rootCellBytes * n))).map readRoot
          leaves := (cells w leafBytes).map readLeaf
          nodes := (cells w (segment b (nodeOffset w n) (w * numNodes logn))).map (readNode compact)
          hashPub := segment b (hashOffset logn w) 64
          seed := segment b (hashOffset logn w + 64) 40 }
    else none

theorem decode_cons (b0 : ℕ) (rest : List ℕ) (logn : ℕ) (c : Bool) (h : headerLayout b0 = some (logn, c)) :
    decode (b0 :: rest) = decodeBody (b0 :: rest) logn c := by
  simp only [Spec.Storage.decode, h]
  rfl

theorem tagOf_add_lt (c : Bool) (logn : ℕ) (h : logn = 9 ∨ logn = 10) : tagOf c + logn < 256 := by
  cases c <;> rcases h with h | h <;> simp [tagOf, tagCompact, tagFull, h]

/-- `decode` inverts `encode` on in-range records of the compact format (the only format the
reader accepts). -/
theorem decode_encode (t : ExpandedKey) (ht : InRange t) (hc : t.compact = true) :
    decode (encode t) = some t := by
  have hlen := encode_length t ht
  obtain ⟨B1, B2, B3, B4, B5, B6, B7, B8⟩ := encode_blocks t ht
  obtain ⟨hlog, hh, hf, hF, hr, hlv, hn, hhp, hs, Rh, Rf, RF, Rr, Rl, Rn, Rhp, Rs⟩ := ht
  simp only [ExpandedKey.n] at B1 B2 B3 B4 B5 B6
  have hhead : headerLayout (tagOf t.compact + t.logn) = some (t.logn, t.compact) :=
    (headerLayout_eq_some _ _ _ (tagOf_add_lt _ _ hlog)).2 ⟨hlog, hc, rfl⟩
  have hall1 : t.h.all (hValid ∘ hCell) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2⟩ := Rh x hx
    have : leValue (hCell x) = x := leValue_leBytes 2 x (by norm_num; simp only [keyQ] at h2; omega)
    have hx0 : x ≠ 0 := by omega
    show hValid (hCell x) = true
    unfold hValid
    rw [this]
    simp [hx0, h2]
  have hall2 : t.leaves.all (leafValid (degreeOf t.logn) t.compact ∘ leafCell t.compact) = true := by
    rw [List.all_eq_true]
    intro x hx
    simp only [Function.comp_apply]
    exact leafValid_leafCell _ _ _ (Rl x hx)
  have Eh : List.map leValue (List.map hCell t.h) = t.h := by
    rw [List.map_map]
    apply map_eq_self
    intro x hx
    simp only [Function.comp_apply]
    have := (Rh x hx).2
    exact leValue_leBytes 2 x (by norm_num; simp only [keyQ] at this; omega)
  have Ef : List.map (signExtend 8) (List.map (twos 8) t.f) = t.f := by
    rw [List.map_map]
    exact map_eq_self _ _ (fun x hx => by
      simp only [Function.comp_apply]; exact signExtend_twos 8 (by norm_num) x (by norm_num; exact Rf x hx))
  have EF : List.map (signExtend 8) (List.map (twos 8) t.bigF) = t.bigF := by
    rw [List.map_map]
    exact map_eq_self _ _ (fun x hx => by
      simp only [Function.comp_apply]; exact signExtend_twos 8 (by norm_num) x (by norm_num; exact RF x hx))
  have Er : List.map readRoot (List.map rootCell t.roots) = t.roots := by
    rw [List.map_map]
    exact map_eq_self _ _ (fun x hx => by simp only [Function.comp_apply]; exact readRoot_rootCell x (Rr x hx))
  have El : List.map readLeaf (List.map (leafCell t.compact) t.leaves) = t.leaves := by
    rw [List.map_map]
    exact map_eq_self _ _ (fun x hx => by
      simp only [Function.comp_apply]
      exact readLeaf_leafCell _ x (lt_of_le_of_lt (Rl x hx).2 (isigmaBounds_lt _)))
  have En : List.map (readNode t.compact) (List.map (nodeCell t.compact) t.nodes) = t.nodes := by
    rw [List.map_map]
    exact map_eq_self _ _ (fun x hx => by simp only [Function.comp_apply]; exact readNode_nodeCell _ x (Rn x hx))
  have hE := encode_cons t
  rw [hE, decode_cons _ _ _ _ hhead, ← hE]
  unfold decodeBody
  simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, B1, B2, B3, B4, B5, B6, B7, B8,
    cells_flatMap t.h hCell 2 (by norm_num) (fun _ => leBytes_length _ _),
    cells_flatMap t.roots rootCell rootCellBytes (by decide) rootCell_length,
    cells_flatMap t.leaves (leafCell t.compact) _ (slotBytes_pos _) (leafCell_length _),
    cells_flatMap t.nodes (nodeCell t.compact) _ (slotBytes_pos _) (nodeCell_length _),
    List.all_map, hall1, hall2, Bool.and_self, Eh, Ef, EF, Er, El, En]

theorem leafCell_readLeaf (c : Bool) (d : Degree) (cell : List ℕ) (hlen : cell.length = slotBytes c)
    (hb : ∀ x ∈ cell, x < 256) (hv : leafValid d c cell = true) : leafCell c (readLeaf cell) = cell := by
  cases c with
  | true =>
    have h8 : cell.length = 8 := hlen
    show leBytes 8 (leValue (cell.take 8)) = cell
    rw [List.take_of_length_le (by omega)]
    have := leBytes_leValue cell hb
    rwa [h8] at this
  | false =>
    have h12 : cell.length = 12 := hlen
    have hpad : cell.drop 8 = [0, 0, 0, 0] := by
      simp only [leafValid, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.2
    have ht8 : (cell.take 8).length = 8 := by simp; omega
    show leBytes 12 (leValue (cell.take 8)) = cell
    rw [leBytes_pad _ (by have := leValue_take_lt cell hb 8; simpa using this), ← hpad]
    conv_rhs => rw [← List.take_append_drop 8 cell]
    congr 1
    have := leBytes_leValue (cell.take 8) (fun x hx => hb x (List.mem_of_mem_take hx))
    rwa [ht8] at this

theorem drop_eq_segment_append' (b : List ℕ) (o len o' : ℕ) (h : o + len = o') :
    b.drop o = segment b o len ++ b.drop o' := by
  rw [drop_eq_segment_append b o len, h]

theorem decode_some (b : List ℕ) (hb : ∀ x ∈ b, x < 256) (t : ExpandedKey) (h : decode b = some t) :
    InRange t ∧ encode t = b := by
  cases b with
  | nil => simp [Spec.Storage.decode] at h
  | cons b0 rest =>
    have hb0 : b0 < 256 := hb b0 List.mem_cons_self
    cases hH : headerLayout b0 with
    | none => simp [Spec.Storage.decode, hH] at h
    | some p =>
      obtain ⟨logn, c⟩ := p
      obtain ⟨hlog, -, hb0eq⟩ := (headerLayout_eq_some b0 logn c hb0).1 hH
      have hlog2 : 2 ≤ logn := by omega
      rw [decode_cons _ _ _ _ hH] at h
      unfold decodeBody at h
      simp only at h
      split_ifs at h with hlen hval <;> try (exact Option.noConfusion h)
      simp only [Bool.and_eq_true] at hval
      obtain ⟨hvh, hvl⟩ := hval
      rw [List.all_eq_true] at hvh hvl
      injection h with h
      subst h
      generalize hbdef : b0 :: rest = b at *
      have hL : b.length = expandedKeyLen logn (slotBytes c) := not_not.1 hlen
      have hwpos := slotBytes_pos c
      have hL' : b.length = 1 + 14 * 2 ^ logn + slotBytes c * 2 ^ logn + slotBytes c * numNodes logn + 104 := by
        rw [hL, ← hashOffset_add logn _ hlog2]
        simp only [hashOffset, nodeOffset, leafOffset, rootOffset, rootCellBytes]; ring
      have sl : ∀ o len, o + len ≤ b.length → (segment b o len).length = len :=
        fun o len hol => segment_length b o len hol
      have s1 : (segment b 1 (2 * 2 ^ logn)).length = 2 * 2 ^ logn := sl _ _ (by omega)
      have s2 : (segment b (1 + 2 * 2 ^ logn) (2 ^ logn)).length = 2 ^ logn := sl _ _ (by omega)
      have s3 : (segment b (1 + 3 * 2 ^ logn) (2 ^ logn)).length = 2 ^ logn := sl _ _ (by omega)
      have s4 : (segment b (rootOffset (2 ^ logn)) (rootCellBytes * 2 ^ logn)).length =
          rootCellBytes * 2 ^ logn := sl _ _ (by simp only [rootOffset, rootCellBytes]; omega)
      have s5 : (segment b (leafOffset (2 ^ logn)) (slotBytes c * 2 ^ logn)).length = slotBytes c * 2 ^ logn :=
        sl _ _ (by simp only [leafOffset, rootOffset, rootCellBytes]; omega)
      have s6 : (segment b (nodeOffset (slotBytes c) (2 ^ logn)) (slotBytes c * numNodes logn)).length =
          slotBytes c * numNodes logn :=
        sl _ _ (by simp only [nodeOffset, leafOffset, rootOffset, rootCellBytes]; omega)
      have s7 : (segment b (hashOffset logn (slotBytes c)) 64).length = 64 :=
        sl _ _ (by simp only [hashOffset, nodeOffset, leafOffset, rootOffset, rootCellBytes]; omega)
      have s8 : (segment b (hashOffset logn (slotBytes c) + 64) 40).length = 40 :=
        sl _ _ (by simp only [hashOffset, nodeOffset, leafOffset, rootOffset, rootCellBytes]; omega)
      have cellbytes : ∀ {k o len : ℕ} {cell : List ℕ}, cell ∈ cells k (segment b o len) → ∀ x ∈ cell, x < 256 :=
        fun hc x hx => hb x (mem_segment (mem_of_mem_cells hc hx))
      refine ⟨?_, ?_⟩
      unfold InRange
      refine ⟨hlog, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ExpandedKey.n, List.length_map, length_cells, s1]; omega
      · simp only [ExpandedKey.n, List.length_map, s2]
      · simp only [ExpandedKey.n, List.length_map, s3]
      · simp only [ExpandedKey.n, List.length_map, length_cells, s4]; simp only [rootCellBytes]; omega
      · simp only [ExpandedKey.n, List.length_map, length_cells, s5]
        exact Nat.mul_div_cancel_left _ hwpos
      · simp only [List.length_map, length_cells, s6]
        exact Nat.mul_div_cancel_left _ hwpos
      · exact s7
      · exact s8
      · intro x hx
        obtain ⟨cell, hcell, rfl⟩ := List.mem_map.1 hx
        have := hvh cell hcell
        simp only [hValid, Bool.and_eq_true, decide_eq_true_eq] at this
        simp only [keyQ] at this ⊢
        omega
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := signExtend_range 8 (by norm_num) y (by have := hb y (mem_segment hy); simpa using this)
        norm_num at this
        exact this
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := signExtend_range 8 (by norm_num) y (by have := hb y (mem_segment hy); simpa using this)
        norm_num at this
        exact this
      · intro x hx
        obtain ⟨cell, hcell, rfl⟩ := List.mem_map.1 hx
        exact readRoot_range cell (cellbytes hcell)
      · intro x hx
        obtain ⟨cell, hcell, rfl⟩ := List.mem_map.1 hx
        have := hvl cell hcell
        simp only [leafValid, Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨this.1.1, this.1.2⟩
      · intro x hx
        obtain ⟨cell, hcell, rfl⟩ := List.mem_map.1 hx
        exact readNode_range c cell (cellbytes hcell)
      · intro x hx; exact hb x (mem_segment hx)
      · intro x hx; exact hb x (mem_segment hx)
      · -- encode (decode b) = b
        have E1 : List.flatMap hCell (List.map leValue (cells 2 (segment b 1 (2 * 2 ^ logn)))) =
            segment b 1 (2 * 2 ^ logn) := by
          rw [List.flatMap_map]
          apply cells_flatMap_inv 2 _ _ (by norm_num) (by rw [s1]; exact Dvd.intro _ rfl)
          intro cell hcell
          have hl2 := length_of_mem_cells hcell
          have := leBytes_leValue cell (cellbytes hcell)
          rw [hl2] at this
          exact this
        have E2 : ∀ o, List.map (twos 8) (List.map (signExtend 8) (segment b o (2 ^ logn))) =
            segment b o (2 ^ logn) := by
          intro o
          rw [List.map_map]
          apply map_eq_self
          intro y hy
          simp only [Function.comp_apply]
          exact twos_signExtend 8 (by norm_num) y (by have := hb y (mem_segment hy); simpa using this)
        have E4 : List.flatMap rootCell (List.map readRoot
            (cells rootCellBytes (segment b (rootOffset (2 ^ logn)) (rootCellBytes * 2 ^ logn)))) =
            segment b (rootOffset (2 ^ logn)) (rootCellBytes * 2 ^ logn) := by
          rw [List.flatMap_map]
          apply cells_flatMap_inv _ _ _ (by decide)
            (by rw [s4]; exact Dvd.intro _ rfl)
          intro cell hcell
          exact rootCell_readRoot cell (length_of_mem_cells hcell) (cellbytes hcell)
        have E5 : List.flatMap (leafCell c) (List.map readLeaf
            (cells (slotBytes c) (segment b (leafOffset (2 ^ logn)) (slotBytes c * 2 ^ logn)))) =
            segment b (leafOffset (2 ^ logn)) (slotBytes c * 2 ^ logn) := by
          rw [List.flatMap_map]
          apply cells_flatMap_inv _ _ _ hwpos
            (by rw [s5]; exact Dvd.intro _ rfl)
          intro cell hcell
          exact leafCell_readLeaf c _ cell (length_of_mem_cells hcell) (cellbytes hcell) (hvl cell hcell)
        have E6 : List.flatMap (nodeCell c) (List.map (readNode c)
            (cells (slotBytes c) (segment b (nodeOffset (slotBytes c) (2 ^ logn))
              (slotBytes c * numNodes logn)))) =
            segment b (nodeOffset (slotBytes c) (2 ^ logn)) (slotBytes c * numNodes logn) := by
          rw [List.flatMap_map]
          apply cells_flatMap_inv _ _ _ hwpos
            (by rw [s6]; exact Dvd.intro _ rfl)
          intro cell hcell
          exact nodeCell_readNode c cell (length_of_mem_cells hcell) (cellbytes hcell)
        have hnil : b.drop (hashOffset logn (slotBytes c) + 104) = [] :=
          List.drop_eq_nil_of_le (le_of_eq (by rw [hashOffset_add logn _ hlog2, hL]))
        have D : b.drop 1 = segment b 1 (2 * 2 ^ logn) ++ (segment b (1 + 2 * 2 ^ logn) (2 ^ logn) ++
            (segment b (1 + 3 * 2 ^ logn) (2 ^ logn) ++
            (segment b (rootOffset (2 ^ logn)) (rootCellBytes * 2 ^ logn) ++
            (segment b (leafOffset (2 ^ logn)) (slotBytes c * 2 ^ logn) ++
            (segment b (nodeOffset (slotBytes c) (2 ^ logn)) (slotBytes c * numNodes logn) ++
            (segment b (hashOffset logn (slotBytes c)) 64 ++
              segment b (hashOffset logn (slotBytes c) + 64) 40)))))) := by
          rw [drop_eq_segment_append' b 1 (2 * 2 ^ logn) (1 + 2 * 2 ^ logn) rfl,
            drop_eq_segment_append' b (1 + 2 * 2 ^ logn) (2 ^ logn) (1 + 3 * 2 ^ logn) (by ring),
            drop_eq_segment_append' b (1 + 3 * 2 ^ logn) (2 ^ logn) (rootOffset (2 ^ logn))
              (by simp only [rootOffset]; ring),
            drop_eq_segment_append' b (rootOffset (2 ^ logn)) (rootCellBytes * 2 ^ logn) (leafOffset (2 ^ logn)) rfl,
            drop_eq_segment_append' b (leafOffset (2 ^ logn)) (slotBytes c * 2 ^ logn)
              (nodeOffset (slotBytes c) (2 ^ logn)) rfl,
            drop_eq_segment_append' b (nodeOffset (slotBytes c) (2 ^ logn)) (slotBytes c * numNodes logn)
              (hashOffset logn (slotBytes c)) rfl,
            drop_eq_segment_append' b (hashOffset logn (slotBytes c)) 64 (hashOffset logn (slotBytes c) + 64) rfl,
            drop_eq_segment_append' b (hashOffset logn (slotBytes c) + 64) 40
              (hashOffset logn (slotBytes c) + 104) (by ring),
            hnil, List.append_nil]
        rw [encode_cons]
        simp only [E1, E2, E4, E5, E6]
        subst hbdef
        rw [← hb0eq]
        congr 1
        exact D.symm

/-- Every record that `decode` returns has the compact format. -/
theorem decode_compact (b : List ℕ) (t : ExpandedKey) (h : decode b = some t) : t.compact = true := by
  cases b with
  | nil => simp [Spec.Storage.decode] at h
  | cons b0 rest =>
    cases hH : headerLayout b0 with
    | none => simp [Spec.Storage.decode, hH] at h
    | some p =>
      obtain ⟨logn, c⟩ := p
      have hc : c = true := by
        unfold headerLayout at hH
        split_ifs at hH <;> simp_all
      rw [decode_cons _ _ _ _ hH] at h
      unfold decodeBody at h
      simp only at h
      split_ifs at h <;> try (exact Option.noConfusion h)
      injection h with h
      subst h
      exact hc

end FalconQ64.Math.Storage
