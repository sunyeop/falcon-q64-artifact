/-
The extracted writers and readers of the expanded-key format implement
`Spec.Storage.encode` / `Spec.Storage.decode`.

Rust: lib.rs (`KEY_TAG`, `WORD_BYTES`, `ROOT_LIMIT`, `root_offset`, `leaf_offset`,
`expanded_key_len`, `write_root`, `read_root`); preparation/mod.rs (`write_public`,
`write_roots`, `clear_words`); preparation/strict_tree.rs (`put_word`); signing/mod.rs
(`SigningKey::from_prepared`, `valid_entries`).
Paper: primitive.tex §`app:expanded-key-layout`; preparation.tex (sizes).

Pattern as in `Refine/Scalar.lean`: `∃ r, f args = ok r ∧ <r in terms of Spec>`, hypotheses only
for what the callers guarantee. Bytes of a slice or vector are compared through `bytesOf`.
The code has the compact format only: `from_prepared` accepts tag `KEY_TAG = 0x70` and returns a
key whose `KeyView` record has `compact = true`.

The signer runs `mq.small_to_int`, `mq.int_to_ntt`, `mq2.small_to_int`, `mq2.int_to_ntt` on the
bytes of `f` and `F`; the triples `StorageAux.mq2_*_triple` here (every coefficient stays a
residue word in `[0, q]`, so no checked operation overflows) are used by `Refine.DirectOutputAux`.
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.Storage
import FalconQ64.Math.Storage
import FalconQ64.Refine.Scalar

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf)

/-- The bytes of a slice, vector or array, as natural numbers. -/
def bytesOf (l : List Std.U8) : List ℕ := l.map (·.val)

/-- The degree tag of the code as a Spec degree. -/
def specDegree : scalar.Degree → Spec.Degree
  | .N512 => .n512
  | .N1024 => .n1024

namespace StorageAux

open FalconQ64.Math.Storage

theorem bytesOf_append (a b : List Std.U8) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  simp [bytesOf]

theorem bytesOf_take (a : List Std.U8) (k : ℕ) : bytesOf (a.take k) = (bytesOf a).take k := by
  simp [bytesOf, List.map_take]

theorem bytesOf_drop (a : List Std.U8) (k : ℕ) : bytesOf (a.drop k) = (bytesOf a).drop k := by
  simp [bytesOf, List.map_drop]

theorem bytesOf_length (a : List Std.U8) : (bytesOf a).length = a.length := by simp [bytesOf]

theorem bytesOf_mk (l : List (BitVec 8)) : bytesOf (l.map (@UScalar.mk UScalarTy.U8)) = l.map BitVec.toNat := by
  unfold bytesOf; rw [List.map_map]; rfl

theorem bytesOf_slice (a : List Std.U8) (i j : ℕ) : bytesOf (List.slice i j a) = segment (bytesOf a) i (j - i) := by
  simp [List.slice, segment, bytesOf_take, bytesOf_drop]

theorem setSlice_eq {α : Type _} (s s' : List α) (i : ℕ) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  unfold List.setSlice!
  have : min s'.length (s.length - i) = s'.length := by omega
  simp only [this, List.take_of_length_le le_rfl]

/-- `BitVec.toLEBytes` is `leBytes`. -/
theorem toLEBytes_toNat (w : ℕ) (b : BitVec w) (hw : 8 ∣ w) :
    b.toLEBytes.map BitVec.toNat = leBytes (w / 8) b.toNat := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp [BitVec.toLEBytes, leBytes]
    · have hw8 : 8 ≤ w := Nat.le_of_dvd h0 hw
      rw [BitVec.toLEBytes]
      simp only [gt_iff_lt, h0, ↓reduceIte, List.map_cons]
      rw [ih (w - 8) (by omega) _ (Nat.dvd_sub hw (dvd_refl 8)),
        show w / 8 = (w - 8) / 8 + 1 by omega, Math.Storage.leBytes_succ]
      congr 1
      · simp [BitVec.toNat_setWidth]
      · congr 1
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        apply Nat.mod_eq_of_lt
        have := b.isLt
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show w - 8 + 8 = w by omega]
        simpa using this

/-- `Refine.StreamAux.fromLEBytes_toNat` with `leValue` of the byte values. -/
theorem fromLEBytes_toNat' (l : List (BitVec 8)) : (BitVec.fromLEBytes l).toNat = leValue (l.map BitVec.toNat) := by
  induction l with
  | nil => simp [BitVec.fromLEBytes, leValue]
  | cons b l ih =>
    rw [BitVec.fromLEBytes]
    simp only [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, ih, leValue,
      List.length_cons, List.map_cons]
    have hb := b.isLt
    have hl : leValue (l.map BitVec.toNat) < 2 ^ (8 * l.length) := by
      have := Math.Storage.leValue_lt (l.map BitVec.toNat) (by simp; intro x _; exact x.isLt)
      rw [Math.Storage.pow256] at this; simpa using this
    have hlt : leValue (l.map BitVec.toNat) < 2 ^ (8 * (l.length + 1)) :=
      lt_of_lt_of_le hl (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)) :
      b.toNat < 2 ^ (8 * (l.length + 1))), Nat.mod_eq_of_lt hlt,
      Nat.shiftLeft_eq]
    have hlt2 : leValue (l.map BitVec.toNat) * 2 ^ 8 < 2 ^ (8 * (l.length + 1)) := by
      rw [show 8 * (l.length + 1) = 8 * l.length + 8 by ring, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hl (by norm_num)
    rw [Nat.mod_eq_of_lt hlt2, Nat.lor_comm]
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (show b.toNat < 2 ^ 8 by omega) (leValue (l.map BitVec.toNat))
    rw [Nat.shiftLeft_eq] at this
    omega

theorem I128_toNat (x : Std.I128) : x.bv.toNat = twos 128 x.val := by
  have h : x.val = (x.bv.toNat : ℤ).bmod (2 ^ 128) := by
    show x.bv.toInt = _
    rw [BitVec.toInt_eq_toNat_bmod]
  have hlt := x.bv.isLt
  unfold twos
  rw [h]
  have := @Int.bmod_emod (x.bv.toNat : ℤ) (2 ^ 128)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at this
  rw [this, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
  simp

/-- `bmod` of a `w`-bit word is its sign extension. -/
theorem bmod_eq_signExtend (w N : ℕ) (hw : 1 ≤ w) (hN : N < 2 ^ w) :
    (N : ℤ).bmod (2 ^ w) = signExtend w N := by
  obtain ⟨c, rfl⟩ : ∃ c, w = c + 1 := ⟨w - 1, by omega⟩
  rw [Int.bmod_def]
  have hN' : (N : ℤ) < 2 ^ (c + 1) := by exact_mod_cast hN
  have e1 : (N : ℤ) % ((2 ^ (c + 1) : ℕ) : ℤ) = N := by
    push_cast; exact Int.emod_eq_of_lt (by positivity) hN'
  rw [e1]
  have e2 : (((2 ^ (c + 1) : ℕ) : ℤ) + 1) / 2 = 2 ^ c := by
    push_cast; rw [pow_succ]; omega
  rw [e2]
  unfold signExtend
  simp only [Nat.add_sub_cancel]
  push_cast
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; norm_cast at *; try omega)

end StorageAux

end FalconQ64.Refine

namespace FalconQ64.Refine
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf)

namespace StorageAux
open FalconQ64.Math.Storage

theorem take_leBytes (j k x : ℕ) (h : j ≤ k) : (leBytes k x).take j = leBytes j x := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  rw [Math.Storage.leBytes_add]
  exact List.take_left' (Math.Storage.leBytes_length _ _)

theorem u8_bytes (l : List Std.U8) : (l.map U8.bv).map BitVec.toNat = bytesOf l := by
  rw [List.map_map]; rfl

theorem bytesOf_lt (l : List Std.U8) : ∀ b ∈ bytesOf l, b < 256 := by
  intro b hb
  simp only [bytesOf, List.mem_map] at hb
  obtain ⟨x, _, rfl⟩ := hb
  have := x.hBounds
  simpa using this

end StorageAux

open StorageAux FalconQ64.Math.Storage

/-- `write_root` overwrites the first ten bytes of its slice with `rootCell x`. -/
theorem write_root_spec (cell : Slice Std.U8) (x : Std.I128) (hc : rootCellBytes ≤ cell.length) :
    ∃ c, write_root cell x = ok c ∧
      bytesOf c.val = rootCell x.val ++ (bytesOf cell.val).drop rootCellBytes := by
  apply exists_ok_of_spec
  unfold write_root
  simp only [ROOT_CELL_BYTES]
  step*
  · simpa [rootCellBytes] using hc
  · rw [s_post2, s2_post]
    have hs1 : s1.val.length = 10 := s1_post1
    rw [setSlice_eq _ _ _ (by simp only [Slice.length] at hc; simp [rootCellBytes] at hc; omega)]
    simp only [List.take_zero, List.nil_append, zero_add, bytesOf_append, bytesOf_drop, hs1]
    rw [s1_post, Array.val_to_slice, a_post, bytesOf_slice, bytesOf_mk,
      toLEBytes_toNat 128 x.bv (by norm_num), I128_toNat]
    simp only [segment, List.drop_zero, Nat.sub_zero]
    rw [take_leBytes _ _ _ (by norm_num), ← Math.Storage.rootCell_wide]
    rfl

end FalconQ64.Refine

namespace FalconQ64.Refine
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf)
open StorageAux FalconQ64.Math.Storage

theorem sto_U128_toNat (x : Std.U128) : x.bv.toNat = x.val := rfl

/-- `put_word(out, j, x)` overwrites bytes `[8 j, 8 j + 8)` with the low eight bytes of `x`
(`WORD_BYTES = 8`). -/
theorem put_word_spec (out : Slice Std.U8) (j : Std.Usize) (x : Std.U128)
    (hj : 8 * j.val + 8 ≤ out.length) :
    ∃ o, preparation.strict_tree.put_word out j x = ok o ∧
      bytesOf o.val = (bytesOf out.val).take (8 * j.val) ++ leBytes 8 x.val ++
        (bytesOf out.val).drop (8 * j.val + 8) := by
  apply exists_ok_of_spec
  unfold preparation.strict_tree.put_word
  have hW : (WORD_BYTES : Std.Usize).val = 8 := by simp [WORD_BYTES]
  generalize hWd : (WORD_BYTES : Std.Usize) = W at *
  rw [← hW] at hj ⊢
  step*
  · simp only [Slice.length] at s_post1 s1_post1 ⊢; omega
  · rw [s_post2, s2_post]
    have hl1 : s1.val.length = W.val := s1_post1
    have hsv : (out.setSlice! offset.val s1.val).val = out.val.setSlice! offset.val s1.val := by
      simp [Slice.setSlice!]
    rw [hsv]
    rw [setSlice_eq _ _ _ (by simp only [Slice.length] at hj; omega), bytesOf_append, bytesOf_append,
      bytesOf_take, bytesOf_drop, hl1, offset_post]
    congr 2
    rw [s1_post, Array.val_to_slice, a_post, bytesOf_slice, bytesOf_mk,
      toLEBytes_toNat 128 x.bv (by norm_num), sto_U128_toNat]
    simp only [segment, List.drop_zero, Nat.sub_zero]
    exact take_leBytes _ _ _ (by omega)

end FalconQ64.Refine

namespace FalconQ64.Refine
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf)
open StorageAux FalconQ64.Math.Storage

theorem root_offset_spec (n : Std.Usize) (hn : n.val ≤ 1024) :
    ∃ r, root_offset n = ok r ∧ r.val = rootOffset n.val := by
  apply exists_ok_of_spec
  unfold root_offset
  step*
  simp_all [rootOffset]

theorem sto_root_offset_triple (n : Std.Usize) (hn : n.val ≤ 1024) :
    root_offset n ⦃ r => r.val = rootOffset n.val ⦄ := by
  obtain ⟨r, h1, h2⟩ := root_offset_spec n hn
  rw [h1, WP.spec_ok]; exact h2

attribute [local step] sto_root_offset_triple

theorem leaf_offset_spec (n : Std.Usize) (hn : n.val ≤ 1024) :
    ∃ r, leaf_offset n = ok r ∧ r.val = leafOffset n.val := by
  apply exists_ok_of_spec
  unfold leaf_offset
  simp only [ROOT_CELL_BYTES]
  step*
  · simp only [rootOffset] at i_post; scalar_tac
  · rw [v_post, i_post, i1_post]; simp [leafOffset, rootCellBytes]

theorem sto_leaf_offset_triple (n : Std.Usize) (hn : n.val ≤ 1024) :
    leaf_offset n ⦃ r => r.val = leafOffset n.val ⦄ := by
  obtain ⟨r, h1, h2⟩ := leaf_offset_spec n hn
  rw [h1, WP.spec_ok]; exact h2

attribute [local step] sto_leaf_offset_triple

theorem sto_shl_one_usize (logn : Std.Usize) (h : logn.val ≤ 10) :
    (1#usize <<< logn : Result Std.Usize) ⦃ n => n.val = 2 ^ logn.val ⦄ := by
  have := System.Platform.numBits_eq
  step*
  · omega
  · rw [n_post, Nat.shiftLeft_eq, one_mul]
    apply Nat.mod_eq_of_lt
    have : 2 ^ logn.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) h
    scalar_tac

attribute [local step] sto_shl_one_usize

/-- `expanded_key_len(logn)` with `WORD_BYTES = 8`. -/
theorem expanded_key_len_spec (logn : Std.Usize) (hl : logn.val = 9 ∨ logn.val = 10) :
    ∃ r, expanded_key_len logn = ok r ∧ r.val = expandedKeyLen logn.val 8 := by
  apply exists_ok_of_spec
  unfold expanded_key_len
  simp only [WORD_BYTES]
  rcases hl with hl | hl <;>
  · step*
    all_goals (simp_all [leafOffset, rootOffset, rootCellBytes, expandedKeyLen]; try scalar_tac)

end FalconQ64.Refine

namespace FalconQ64.Refine
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf)
open StorageAux FalconQ64.Math.Storage

namespace StorageAux

theorem loop_cont' {α β : Type} (body : α → Result (ControlFlow α β)) (x x' : α)
    (h : body x = ok (.cont x')) : loop body x = loop body x' := by
  rw [loop.eq_1, h]; simp

theorem loop_done' {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop.eq_1, h]; simp

theorem try_from_ok {T : Type} (N : Std.Usize) (c : core.marker.Copy T) (s : Slice T) (h : s.length = N.val) :
    ∃ a : Std.Array T N, core.array.TryFromArrayCopySlice.try_from N c s = ok (.Ok a) ∧ a.val = s.val := by
  unfold core.array.TryFromArrayCopySlice.try_from
  rw [dif_pos h]
  exact ⟨_, rfl, Array.from_val _ _⟩

theorem try_from_shared_ok {T : Type} (N : Std.Usize) (s : Slice T) (h : s.length = N.val) :
    ∃ a : Std.Array T N, core.array.TryFromSharedArraySlice.try_from N s = ok (.Ok a) ∧ a.val = s.val := by
  unfold core.array.TryFromSharedArraySlice.try_from
  rw [dif_pos (by apply UScalar.eq_of_val_eq; rw [Slice.len_val]; exact h)]
  exact ⟨_, rfl, Array.from_val _ _⟩
theorem U16_from_le_bytes_val (a : Std.Array Std.U8 2#usize) :
    (core.num.U16.from_le_bytes a).val = leValue (bytesOf a.val) := by
  have h1 : (core.num.U16.from_le_bytes a).val = (core.num.U16.from_le_bytes a).bv.toNat := rfl
  have e : (core.num.U16.from_le_bytes a).bv = (BitVec.fromLEBytes (List.map U8.bv a.val)).cast (by simp) := rfl
  rw [h1, e, BitVec.toNat_cast, fromLEBytes_toNat', u8_bytes]

theorem U64_from_le_bytes_val (a : Std.Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = leValue (bytesOf a.val) := by
  have h1 : (core.num.U64.from_le_bytes a).val = (core.num.U64.from_le_bytes a).bv.toNat := rfl
  have e : (core.num.U64.from_le_bytes a).bv = (BitVec.fromLEBytes (List.map U8.bv a.val)).cast (by simp) := rfl
  rw [h1, e, BitVec.toNat_cast, fromLEBytes_toNat', u8_bytes]

theorem cells_cons (k : ℕ) (L : List ℕ) (hk : 0 < k) (hL : k ≤ L.length) :
    cells k L = L.take k :: cells k (L.drop k) := by
  unfold cells
  rw [show L.length / k = (L.drop k).length / k + 1 by
    rw [List.length_drop, Nat.div_eq_sub_div hk hL], List.range_succ_eq_map]
  simp only [List.map_cons, Nat.mul_zero, List.drop_zero, List.map_map, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.drop_drop, Nat.mul_succ]
  rw [Nat.add_comm (k * i) k]

theorem cells_short (k : ℕ) (L : List ℕ) (hL : L.length < k) : cells k L = [] := by
  simp [cells, Nat.div_eq_of_lt hL]

theorem chunks_cells (k : ℕ) (hk : 0 < k) (l : List Std.U8) :
    (List.toChunksExact k hk l).1.map bytesOf = cells k (bytesOf l) := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    unfold List.toChunksExact
    split_ifs with hlt
    · simp [cells_short k (bytesOf l) (by rw [bytesOf_length]; exact hlt)]
    · rcases hc : List.toChunksExact k hk (l.drop k) with ⟨chunks, rem⟩
      have := ih (l.drop k).length (by simp; omega) (l.drop k) rfl
      rw [hc] at this
      simp only [List.map_cons]
      rw [this, cells_cons k (bytesOf l) hk (by rw [bytesOf_length]; omega), bytesOf_take, bytesOf_drop]

theorem chunks_exact_spec (s : Slice Std.U8) (k : Std.Usize) (hk : 0 < k.val) :
    ∃ it, core.slice.Slice.chunks_exact s k = ok it ∧
      it.chunks.map (fun c => bytesOf c.val) = cells k.val (bytesOf s.val) := by
  unfold core.slice.Slice.chunks_exact
  rw [dif_pos hk]
  refine ⟨_, rfl, ?_⟩
  rw [← chunks_cells k.val hk s.val]
  simp [List.map_map, Function.comp_def, Slice.from_val]

end StorageAux

end FalconQ64.Refine

namespace FalconQ64.Refine
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf keyQ readLeaf)
open StorageAux FalconQ64.Math.Storage

namespace StorageAux

theorem Q_val : (Q : Std.U32).val = 12289 := by simp [Q]

/-- Entry `i` of the reader check of `valid_entries`: the public coefficient `i` (two bytes) and
the leaf word `i` (eight bytes). -/
def entryOk (h lw : List ℕ) (lo hi : ℕ) (i : ℕ) : Bool :=
  hValid (segment h (2 * i) 2) &&
    (decide (lo ≤ readLeaf (segment lw (8 * i) 8)) && decide (readLeaf (segment lw (8 * i) 8) ≤ hi))

theorem byte_getD' (data : Slice Std.U8) (j : ℕ) (hj : j < data.val.length) :
    (data.val[j]'hj).val = (bytesOf data.val).getD j 0 := by
  rw [List.getD_eq_getElem?_getD, show bytesOf data.val = data.val.map (·.val) from rfl,
    List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

theorem leValue_segment2 (b : List ℕ) (k : ℕ) (hk : k + 2 ≤ b.length) :
    leValue (segment b k 2) = b.getD k 0 + 256 * b.getD (k + 1) 0 := by
  have e : segment b k 2 = [b.getD k 0, b.getD (k + 1) 0] := by
    unfold segment
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_drop]
    rcases i with _ | _ | i
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < b.length by omega)]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + 1 < b.length by omega)]
    · simp
  rw [e]; simp [leValue]

/-- The public-coefficient test of `valid_entries`: `v.wrapping_sub(1) >= Q` on `u32` fails exactly
for `v ∈ [1, q]`. -/
theorem wsub_pub (v : ℕ) (hv : v < 65536) :
    12289 ≤ (v + 4294967295) % 4294967296 ↔ ¬(v ≠ 0 ∧ v ≤ 12289) := by
  constructor <;> intro H <;> omega

/-- The leaf test of `valid_entries`: `leaf.wrapping_sub(lo) > hi - lo` on `u64` fails exactly
for `leaf ∈ [lo, hi]`. -/
theorem wsub_leaf (w lo hi : ℕ) (hw : w < 18446744073709551616) (hlo : lo ≤ hi)
    (hhi : hi < 18446744073709551616) :
    hi - lo < (w + (18446744073709551616 - lo)) % 18446744073709551616 ↔ ¬(lo ≤ w ∧ w ≤ hi) := by
  constructor <;> intro H <;> omega

set_option maxHeartbeats 2000000 in
theorem valid_entries_body (h lw : Slice Std.U8) (lo span : Std.U64) (hi : ℕ) (width : Std.Usize)
    (n : ℕ) (hwd : width.val = 8) (hsp : lo.val + span.val = hi) (hhi : hi < 18446744073709551616)
    (hh : h.length = 2 * n) (hl : lw.length = 8 * n) (hn : n ≤ 1024)
    (it : core.ops.range.Range Std.Usize) (bad : Bool) (he : it.end.val = n) (hs : it.start.val ≤ n)
    (hv : bad = !(List.range it.start.val).all (entryOk (bytesOf h.val) (bytesOf lw.val) lo.val hi)) :
    signing.valid_entries_loop.body h lw lo span width it bad ⦃ r =>
      match r with
      | .done v => v = !(List.range n).all (entryOk (bytesOf h.val) (bytesOf lw.val) lo.val hi)
      | .cont x => (x.1.end.val = n ∧ x.1.start.val ≤ n ∧
          x.2 = !(List.range x.1.start.val).all (entryOk (bytesOf h.val) (bytesOf lw.val) lo.val hi)) ∧
          x.1.end.val - x.1.start.val < it.end.val - it.start.val ⦄ := by
  unfold signing.valid_entries_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, it1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift, bind_ok]
    have hk : it.start.val < n := by omega
    have hhl : h.val.length = 2 * n := hh
    have hlwl : lw.val.length = 8 * n := hl
    step as ⟨i1, hi1⟩
    step as ⟨b0, hb0⟩
    step as ⟨i4, hi4⟩
    step as ⟨b1, hb1⟩
    step as ⟨i7, hi7, hi7'⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨s, hsv, hsl⟩
    all_goals try (first | omega | scalar_tac)
    obtain ⟨a, ha, hav⟩ := try_from_ok 8#usize core.marker.CopyU8 s (by rw [hsl, hi10, hi8, hi9, hwd]; simp; omega)
    rw [ha]
    simp only [core.result.Result.unwrap, bind_ok, WP.spec_ok]
    -- the two values
    have hseg8 : bytesOf s.val = segment (bytesOf lw.val) (8 * it.start.val) 8 := by
      rw [hsv, bytesOf_slice, hi8, hi10, hi9, hwd]; congr 1; omega
    have hleaf : (core.num.U64.from_le_bytes a).val = readLeaf (segment (bytesOf lw.val) (8 * it.start.val) 8) := by
      rw [U64_from_le_bytes_val, hav, hseg8]
      unfold readLeaf
      rw [List.take_of_length_le (by
        rw [Math.Storage.segment_length _ _ _ (by rw [bytesOf_length]; omega)])]
    have hb0v : b0.val = (bytesOf h.val).getD (2 * it.start.val) 0 := by
      rw [hb0, byte_getD' h _ (by omega), hi1]
    have hb1v : b1.val = (bytesOf h.val).getD (2 * it.start.val + 1) 0 := by
      rw [hb1, byte_getD' h _ (by omega), hi4, hi1]
    have hb0l : b0.val < 256 := by have := b0.hBounds; simpa using this
    have hb1l : b1.val < 256 := by have := b1.hBounds; simpa using this
    have hc0 : (core.convert.num.FromU32U8.from b0).val = b0.val := by simp
    have hc1 : (core.convert.num.FromU32U8.from b1).val = b1.val := by simp
    have hi7v : i7.val = b1.val * 256 := by
      rw [hi7, hc1, Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt; simp [U32.size, U32.numBits]; omega
    have hor : (core.convert.num.FromU32U8.from b0 ||| i7).val = b0.val + 256 * b1.val := by
      rw [UScalar.val_or, hc0, hi7v]
      have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (show b0.val < 2 ^ 8 by omega) b1.val
      rw [Nat.shiftLeft_eq, show (2:ℕ) ^ 8 = 256 by norm_num] at this
      rw [Nat.lor_comm]; omega
    have hpub : leValue (segment (bytesOf h.val) (2 * it.start.val) 2) = b0.val + 256 * b1.val := by
      rw [leValue_segment2 _ _ (by rw [bytesOf_length]; omega), hb0v, hb1v]
    have he1' : it1.end.val = it.end.val := by rw [he1]
    try simp only [and_assoc]
    refine ⟨by rw [he1, he], by omega, ?_, by omega⟩
    rw [hs1, List.range_succ, List.all_append, hv]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_and]
    congr 1
    unfold entryOk hValid
    rw [hpub, ← hleaf]
    have hw1 : (core.num.U32.wrapping_sub (core.convert.num.FromU32U8.from b0 ||| i7) 1#u32).val =
        (b0.val + 256 * b1.val + 4294967295) % 4294967296 := by
      have hs32 : UScalar.size UScalarTy.U32 = 4294967296 := by norm_num [U32.size, U32.numBits]
      have h1v : (1#u32 : Std.U32).val = 1 := by simp
      rw [core.num.U32.wrapping_sub_val_eq, hor, hs32, h1v]
    have hw2 : (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) lo).val =
        ((core.num.U64.from_le_bytes a).val + (18446744073709551616 - lo.val)) % 18446744073709551616 := by
      have hs64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by norm_num [U64.size, U64.numBits]
      rw [core.num.U64.wrapping_sub_val_eq, hs64]
    have hLb : (core.num.U64.from_le_bytes a).val < 18446744073709551616 := by
      have := (core.num.U64.from_le_bytes a).hBounds; simpa using this
    have eA : decide (core.num.U32.wrapping_sub (core.convert.num.FromU32U8.from b0 ||| i7) 1#u32 ≥ Q) =
        decide (¬(b0.val + 256 * b1.val ≠ 0 ∧ b0.val + 256 * b1.val ≤ keyQ)) := by
      apply decide_eq_decide.mpr
      rw [ge_iff_le, UScalar.le_equiv, Q_val, hw1]
      simp only [keyQ]
      exact wsub_pub _ (by omega)
    have eB : decide (core.num.U64.wrapping_sub (core.num.U64.from_le_bytes a) lo > span) =
        decide (¬(lo.val ≤ (core.num.U64.from_le_bytes a).val ∧ (core.num.U64.from_le_bytes a).val ≤ hi)) := by
      apply decide_eq_decide.mpr
      rw [gt_iff_lt, UScalar.lt_equiv, hw2, show span.val = hi - lo.val by omega]
      exact wsub_leaf _ _ _ hLb (by omega) hhi
    rw [eA, eB]
    simp only [decide_not, Bool.decide_and, Bool.not_and, Bool.or_assoc]
    all_goals (rw [Bool.eq_iff_iff]; simp)
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, it1⟩ ⟨ho, _⟩
    subst ho
    refine (WP.spec_ok _).2 ?_
    have : it.start.val = n := by omega
    rw [hv, this]

theorem all_range_and (n : ℕ) (f g : ℕ → Bool) :
    (List.range n).all (fun i => f i && g i) = ((List.range n).all f && (List.range n).all g) := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · intro H; exact ⟨fun i hi => (H i hi).1, fun i hi => (H i hi).2⟩
  · intro H i hi; exact ⟨H.1 i hi, H.2 i hi⟩

end StorageAux

/-- The loop of `valid_entries`: the flag `bad` collects the failures of `entryOk`, so after the
loop it is the negation of the check over all `n` entries. -/
theorem valid_entries_loop_triple (h lw : Slice Std.U8) (lo span : Std.U64) (hi n : ℕ)
    (it : core.ops.range.Range Std.Usize) (hsp : lo.val + span.val = hi)
    (hhi : hi < 18446744073709551616) (hh : h.length = 2 * n) (hl : lw.length = 8 * n) (hn : n ≤ 1024)
    (he : it.end.val = n) (hs0 : it.start.val = 0) :
    signing.valid_entries_loop it h lw lo span WORD_BYTES false ⦃ b =>
      b = !(List.range n).all (StorageAux.entryOk (bytesOf h.val) (bytesOf lw.val) lo.val hi) ⦄ := by
  have hW : (WORD_BYTES : Std.Usize).val = 8 := by simp [WORD_BYTES]
  unfold signing.valid_entries_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧
      x.2 = !(List.range x.1.start.val).all (StorageAux.entryOk (bytesOf h.val) (bytesOf lw.val) lo.val hi))
  · rintro ⟨it', v⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    refine WP.spec_mono (StorageAux.valid_entries_body h lw lo span hi WORD_BYTES n hW hsp hhi hh hl hn
      it' v h1 h2 h3) ?_
    intro r hr
    cases r with
    | done v' => exact hr
    | cont x => exact hr
  · refine ⟨he, by show it.start.val ≤ n; omega, by simp [hs0]⟩
/-- `valid_entries(degree, h, leaf_words)`: every public coefficient lies in `[1, q]` and every
leaf word in `[V₋, V₊]` (as in C: `v - 1 < q` and `w - V₋ ≤ V₊ - V₋`, unsigned, accumulated in a
flag `bad`); one loop over the `n` entries, as the two reader checks of
`Spec.Storage.decode`. -/
theorem valid_entries_spec (degree : scalar.Degree) (h lw : Slice Std.U8) (n : ℕ)
    (hh : h.length = 2 * n) (hl : lw.length = 8 * n) (hn : n ≤ 1024) :
    signing.valid_entries degree h lw =
      ok ((cells 2 (bytesOf h.val)).all hValid &&
        (cells 8 (bytesOf lw.val)).all (leafValid (specDegree degree) true)) := by
  have hb : scalar.Degree.isigma_bounds degree =
      ok (⟨BitVec.ofNat 64 (Spec.isigmaBounds (specDegree degree)).1⟩,
          ⟨BitVec.ofNat 64 (Spec.isigmaBounds (specDegree degree)).2⟩) := by
    cases degree <;> rfl
  have hlo : (⟨BitVec.ofNat 64 (Spec.isigmaBounds (specDegree degree)).1⟩ : Std.U64).val =
      (Spec.isigmaBounds (specDegree degree)).1 := by cases degree <;> rfl
  have hhi : (⟨BitVec.ofNat 64 (Spec.isigmaBounds (specDegree degree)).2⟩ : Std.U64).val =
      (Spec.isigmaBounds (specDegree degree)).2 := by cases degree <;> rfl
  have hlh : (Spec.isigmaBounds (specDegree degree)).1 ≤ (Spec.isigmaBounds (specDegree degree)).2 ∧
      (Spec.isigmaBounds (specDegree degree)).2 < 18446744073709551616 := by
    cases degree <;> decide
  have htr : signing.valid_entries degree h lw ⦃ r => r = (List.range n).all
      (entryOk (bytesOf h.val) (bytesOf lw.val) (Spec.isigmaBounds (specDegree degree)).1
        (Spec.isigmaBounds (specDegree degree)).2) ⦄ := by
    unfold signing.valid_entries
    rw [hb]
    simp only [bind_ok]
    have hle : (⟨BitVec.ofNat 64 (Spec.isigmaBounds (specDegree degree)).1⟩ : Std.U64).val ≤
        (⟨BitVec.ofNat 64 (Spec.isigmaBounds (specDegree degree)).2⟩ : Std.U64).val := by
      rw [hlo, hhi]; exact hlh.1
    step as ⟨sp, hsp⟩
    all_goals try scalar_tac
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = n := by rw [hi1, Slice.len_val, hh]; omega
    step with valid_entries_loop_triple h lw
      (⟨BitVec.ofNat 64 (Spec.isigmaBounds (specDegree degree)).1⟩ : Std.U64) sp
      (Spec.isigmaBounds (specDegree degree)).2 n
      ({ start := 0#usize, «end» := i1 } : core.ops.range.Range Std.Usize)
      (by rw [hsp, hlo, hhi]; exact Nat.add_sub_cancel' hlh.1) hlh.2 hh hl hn (by exact hi1v) (by simp)
      as ⟨b, hb'⟩
    try subst hb'
    simp only [WP.spec_ok, hlo, decide_not, Bool.decide_eq_true, Bool.not_not]
    all_goals first | rfl | simp [hlo]
  obtain ⟨r, hok, hr⟩ := exists_ok_of_spec htr
  rw [hok, hr]
  congr 1
  have hcells : ∀ (k : ℕ) (l : List ℕ) (m : ℕ), l.length = k * m → 0 < k →
      cells k l = (List.range m).map (fun i => segment l (k * i) k) := by
    intro k l m hlen hk
    unfold cells
    rw [hlen, Nat.mul_div_cancel_left _ hk]
    rfl
  rw [hcells 2 (bytesOf h.val) n (by rw [bytesOf_length]; exact hh) (by norm_num),
    hcells 8 (bytesOf lw.val) n (by rw [bytesOf_length]; exact hl) (by norm_num),
    List.all_map, List.all_map, ← all_range_and]
  congr 1
  funext i
  unfold entryOk leafValid
  simp [Function.comp_def, Bool.and_true]

end FalconQ64.Refine

namespace FalconQ64.Refine
open falcon_scalar
open StorageAux

namespace StorageAux
/-- Every coefficient is a residue word in `[0, q]`. -/
def AllQ (q : ℕ) (l : List Std.I16) : Prop := ∀ x ∈ l, 0 ≤ x.val ∧ x.val ≤ q

theorem AllQ_set (q : ℕ) (l : List Std.I16) (i : ℕ) (v : Std.I16) (hl : AllQ q l) (hv : 0 ≤ v.val ∧ v.val ≤ q) :
    AllQ q (l.set i v) := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with h | h
  · exact hl x h
  · rw [h]; exact hv

theorem AllQ_setSlice (q : ℕ) (l s' : List Std.I16) (i : ℕ) (hl : AllQ q l) (hs : AllQ q s') :
    AllQ q (l.setSlice! i s') := by
  intro x hx
  unfold List.setSlice! at hx
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact hl x (List.mem_of_mem_take hx)
  · exact hs x (List.mem_of_mem_take hx)
  · exact hl x (List.mem_of_mem_drop hx)

theorem usize_size_gt : 2048 < Usize.size := by scalar_tac

end StorageAux
end FalconQ64.Refine

namespace FalconQ64.Refine
open falcon_scalar
open StorageAux

namespace StorageAux

theorem i16_range (q : ℕ) (hq : q < 2 ^ 15) (w : Std.U32) (h : w.val ≤ q) :
    0 ≤ (UScalar.hcast .I16 (UScalar.cast .U16 w)).val ∧
      (UScalar.hcast .I16 (UScalar.cast .U16 w)).val ≤ q := by
  rw [UScalar.hcast_val_eq, UScalar.cast_val_eq]
  simp only [UScalarTy.U16_numBits_eq, IScalarTy.I16_numBits_eq]
  have e1 : w.val % 2 ^ 16 = w.val := Nat.mod_eq_of_lt (by omega)
  rw [e1, bmod_eq_signExtend 16 w.val (by norm_num) (by omega)]
  unfold FalconQ64.Spec.Storage.signExtend
  rw [if_pos (by norm_num; omega)]
  constructor <;> push_cast <;> omega

end StorageAux
end FalconQ64.Refine

namespace FalconQ64.Refine
open falcon_scalar
open StorageAux

namespace StorageAux
theorem mq2_Q_val : (mq2.Q : Std.U32).val = 18433 := by simp [mq2.Q]

theorem mq2_add_triple (x y : Std.U32) (hx : x.val ≤ 18433) (hy : y.val ≤ 18433) :
    mq2.add x y ⦃ r => r.val ≤ 18433 ⦄ := by
  unfold mq2.add
  simp only [lift]
  step*
  · have hS : i.val ≤ 36866 := by rw [i_post]; omega
    have hW : (core.num.U32.wrapping_sub mq2.Q i).val = (18433 + (2 ^ 32 - i.val)) % 2 ^ 32 := by
      rw [core.num.U32.wrapping_sub_val_eq, mq2_Q_val]; simp [U32.size, U32.numBits]
    rw [hW, Nat.shiftRight_eq_div_pow] at i1_post
    rw [core.num.U32.wrapping_add_val_eq, hW, UScalar.val_and, mq2_Q_val, i1_post]
    simp only [UScalar.size, UScalarTy.U32_numBits_eq]
    try simp only [U32.size, U32.numBits]
    rcases Nat.lt_or_ge 18433 i.val with h | h
    · have e : (18433 + (2 ^ 32 - i.val)) % 2 ^ 32 / 2 ^ 16 = 65535 := by omega
      rw [e, show (18433 : ℕ) &&& 65535 = 18433 by decide]
      omega
    · have e : (18433 + (2 ^ 32 - i.val)) % 2 ^ 32 / 2 ^ 16 = 0 := by omega
      rw [e, Nat.and_zero]
      omega
  · rw [r_post, mq2_Q_val]; omega

theorem mq2_word_triple (x : Std.I16) (h : 0 ≤ x.val) : mq2.word x ⦃ r => (r.val : ℤ) = x.val ⦄ := by
  unfold mq2.word
  simp only [lift]
  step*
  simp [core.convert.num.FromU32U16.from_val_eq]
  have := x.hBounds
  simp at this
  omega

theorem mq2_mmul_triple (x y : Std.U32) (hx : x.val < 2 ^ 16) (hy : y.val < 2 ^ 16) :
    mq2.mmul x y ⦃ r => r.val ≤ 18433 ⦄ := by
  have hsh : ∀ z : Std.U32, z.val >>> 16 < 2 ^ 16 := by
    intro z; have := z.hBounds; simp only [UScalarTy.U32_numBits_eq] at this
    rw [Nat.shiftRight_eq_div_pow]; omega
  unfold mq2.mmul mq2.mred
  simp only [lift]
  step*
  · have hi : i.val < 2 ^ 16 := by rw [i_post]; exact hsh _
    rw [mq2_Q_val, U32.max_eq]
    omega
  · have hi : i.val < 2 ^ 16 := by rw [i_post]; exact hsh _
    rw [r_post, i1_post, Nat.shiftRight_eq_div_pow, x2_post, mq2_Q_val]
    omega

theorem mq2_sub_triple (x y : Std.U32) (hx : x.val ≤ 18433) (hy : y.val ≤ 18433) :
    mq2.sub x y ⦃ r => r.val ≤ 18433 ⦄ := by
  unfold mq2.sub
  simp only [lift]
  step*
  · have hW : (core.num.U32.wrapping_sub y x).val = (y.val + (2 ^ 32 - x.val)) % 2 ^ 32 := by
      rw [core.num.U32.wrapping_sub_val_eq]; simp [U32.size, U32.numBits]
    rw [hW, Nat.shiftRight_eq_div_pow] at i_post
    rw [core.num.U32.wrapping_add_val_eq, hW, UScalar.val_and, mq2_Q_val, i_post]
    try simp only [UScalar.size, UScalarTy.U32_numBits_eq]
    try simp only [U32.size, U32.numBits]
    rcases Nat.lt_or_ge y.val x.val with h | h
    · have e : (y.val + (2 ^ 32 - x.val)) % 2 ^ 32 / 2 ^ 16 = 65535 := by omega
      rw [e, show (18433 : ℕ) &&& 65535 = 18433 by decide]
      omega
    · have e : (y.val + (2 ^ 32 - x.val)) % 2 ^ 32 / 2 ^ 16 = 0 := by omega
      rw [e, Nat.and_zero]
      omega
  · rw [r_post, mq2_Q_val]; omega

attribute [local step] mq2_word_triple mq2_add_triple mq2_sub_triple mq2_mmul_triple

theorem mq2_ntt_inner_body (sw : Std.U32) (hs : sw.val < 2 ^ 16) (iter : core.ops.range.Range Std.Usize)
    (lo hi : Slice Std.I16) (hlo : iter.end.val ≤ lo.length) (hhi : iter.end.val ≤ hi.length)
    (hAl : AllQ 18433 lo.val) (hAh : AllQ 18433 hi.val) :
    mq2.int_to_ntt_loop0_loop0_loop0.body sw iter lo hi ⦃ r => match r with
      | .done p => p.1.length = lo.length ∧ p.2.length = hi.length ∧ AllQ 18433 p.1.val ∧ AllQ 18433 p.2.val
      | .cont (it', lo', hi') => it'.end = iter.end ∧ it'.start.val = iter.start.val + 1 ∧
          iter.start.val < iter.end.val ∧ lo'.length = lo.length ∧ hi'.length = hi.length ∧
          AllQ 18433 lo'.val ∧ AllQ 18433 hi'.val ⦄ := by
  unfold mq2.int_to_ntt_loop0_loop0_loop0.body
  by_cases hlt : iter.start.val < iter.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec iter hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : iter.start.val < lo.val.length := by simp only [Slice.length] at hlo; omega
    step*
    · rw [i_post]; exact (hAl _ (List.getElem_mem _)).1
    · rw [i1_post]; exact (hAh _ (List.getElem_mem _)).1
    · have h := (hAl _ (List.getElem_mem hil)).2; rw [← i_post] at h; omega
    · have h := (hAl _ (List.getElem_mem hil)).2; rw [← i_post] at h; omega
    · refine ⟨he1, hs1, hlt, by simp [s1_post], by simp [s2_post], ?_, ?_⟩
      · rw [s1_post, Slice.set_val_eq]
        exact AllQ_set _ _ _ _ hAl (i16_range 18433 (by norm_num) i3 i3_post)
      · rw [s2_post, Slice.set_val_eq]
        exact AllQ_set _ _ _ _ hAh (i16_range 18433 (by norm_num) i6 i6_post)
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp [hAl, hAh]

theorem mq2_ntt_inner (sw : Std.U32) (hs : sw.val < 2 ^ 16) (iter : core.ops.range.Range Std.Usize)
    (lo hi : Slice Std.I16) (hlo : iter.end.val ≤ lo.length) (hhi : iter.end.val ≤ hi.length)
    (hAl : AllQ 18433 lo.val) (hAh : AllQ 18433 hi.val) :
    mq2.int_to_ntt_loop0_loop0_loop0 iter sw lo hi ⦃ p =>
      p.1.length = lo.length ∧ p.2.length = hi.length ∧ AllQ 18433 p.1.val ∧ AllQ 18433 p.2.val ⦄ := by
  unfold mq2.int_to_ntt_loop0_loop0_loop0
  apply loop.spec_decr_nat (fun p => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = iter.end ∧ p.2.1.length = lo.length ∧ p.2.2.length = hi.length ∧
      AllQ 18433 p.2.1.val ∧ AllQ 18433 p.2.2.val)
  · rintro ⟨it, l1, h1⟩ ⟨he, hl1, hh1, hA1, hA2⟩
    apply WP.spec_mono (mq2_ntt_inner_body sw hs it l1 h1 (by rw [he, hl1]; exact hlo)
      (by rw [he, hh1]; exact hhi) hA1 hA2)
    rintro (⟨it', l', h'⟩ | ⟨l', h'⟩) h
    · obtain ⟨he', hs', hlt', hl', hh', hA', hB'⟩ := h
      refine ⟨⟨he'.trans he, hl'.trans hl1, hh'.trans hh1, hA', hB'⟩, ?_⟩
      show it'.end.val - it'.start.val < it.end.val - it.start.val
      rw [he']; omega
    · obtain ⟨a1, a2, a3, a4⟩ := h
      exact ⟨a1.trans hl1, a2.trans hh1, a3, a4⟩
  · exact ⟨rfl, rfl, rfl, hAl, hAh⟩

attribute [local step] mq2_ntt_inner

theorem mq2_ntt_mid_body (t m ht : Std.Usize) (gm : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
    (d : Slice Std.I16)
    (j0 : Std.Usize) (hn : d.length = m.val * t.val) (ht2 : t.val = 2 * ht.val) (hm : 2 * m.val ≤ 1024)
    (hend : iter.end = m) (hj0 : j0.val = iter.start.val * t.val) (hA : AllQ 18433 d.val)
    (hgm : gm.length = m.val) :
    mq2.int_to_ntt_loop0_loop0.body t ht gm iter d j0 ⦃ r => match r with
      | .done d' => d'.length = d.length ∧ AllQ 18433 d'.val
      | .cont (it', d', j0') => it'.end = iter.end ∧ it'.start.val = iter.start.val + 1 ∧
          iter.start.val < iter.end.val ∧ d'.length = d.length ∧ AllQ 18433 d'.val ∧
          j0'.val = it'.start.val * t.val ⦄ := by
  unfold mq2.int_to_ntt_loop0_loop0.body
  by_cases hlt : iter.start.val < iter.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec iter hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    rw [hend] at hlt
    have hle : (iter.start.val + 1) * t.val ≤ m.val * t.val := Nat.mul_le_mul_right _ (by omega)
    have hle' : iter.start.val * t.val + t.val ≤ d.length := by rw [hn]; nlinarith
    simp only [lift]
    step*
    · rw [s1_post1, i2_post]; omega
    · show ht.val ≤ hi.length
      rw [lo_post1, s1_post1, i2_post]; omega
    · simp only [core.convert.num.FromU32U16.from_val_eq]; have := i1.hBounds; simpa using this
    · intro x hx
      rw [lo_post2, s1_post] at hx
      simp only [List.slice] at hx
      exact hA x (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take hx)))
    · intro x hx
      rw [hi1_post, lo_post3, s1_post] at hx
      simp only [List.slice] at hx
      exact hA x (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop
        (List.mem_of_mem_drop (List.mem_of_mem_take hx)))))
    · have hAhi : AllQ 18433 hi.val := by
        intro x hx
        rw [lo_post3, s1_post] at hx
        simp only [List.slice] at hx
        exact hA x (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop hx)))
      have hb3l : (index_mut_back1 hi2).length = s1.length - ht.val := by
        rw [← lo_post1]
        simp only [Slice.length, hi1_post2, List.length_setSlice!]
      obtain ⟨hb1, hb2⟩ := lo_post4 lo1 (index_mut_back1 hi2) (by rw [lo1_post, lo_post]) hb3l
      refine ⟨he1, hs1, by rw [hend]; exact hlt, ?_, ?_, ?_⟩
      · rw [s1_post2]; simp
      · rw [s1_post2]
        have e : (d.setSlice! j0.val (split_at_mut_back (lo1, index_mut_back1 hi2)).val).val =
            d.val.setSlice! j0.val (split_at_mut_back (lo1, index_mut_back1 hi2)).val := by
          simp [Slice.setSlice!]
        rw [e]
        apply AllQ_setSlice _ _ _ _ hA
        rw [hb1]
        intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact lo1_post2 x h
        · rw [hi1_post2] at h
          exact AllQ_setSlice _ _ _ _ hAhi lo1_post3 x h
      · rw [j01_post, hj0, hs1]; ring
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp [hA]

theorem mq2_ntt_mid (iter : core.ops.range.Range Std.Usize) (d : Slice Std.I16) (t ht j0 : Std.Usize)
    (gm : Slice Std.U16) (hgm : gm.length = iter.end.val)
    (hn : d.length = iter.end.val * t.val) (ht2 : t.val = 2 * ht.val) (hm : 2 * iter.end.val ≤ 1024)
    (hj0 : j0.val = iter.start.val * t.val) (hA : AllQ 18433 d.val) :
    mq2.int_to_ntt_loop0_loop0 iter d t ht j0 gm ⦃ d' => d'.length = d.length ∧ AllQ 18433 d'.val ⦄ := by
  generalize hend : iter.end = m at hgm hn hm
  unfold mq2.int_to_ntt_loop0_loop0
  apply loop.spec_decr_nat (fun p => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = m ∧ p.2.1.length = d.length ∧ AllQ 18433 p.2.1.val ∧ p.2.2.val = p.1.start.val * t.val)
  · rintro ⟨it, dd, jj⟩ ⟨he, hl, hA', hj'⟩
    apply WP.spec_mono (mq2_ntt_mid_body t m ht gm it dd jj (by rw [hl]; exact hn) ht2 hm he hj' hA' hgm)
    rintro (⟨it', d', j'⟩ | d') h
    · obtain ⟨he', hs', hlt', hl', hA'', hj''⟩ := h
      refine ⟨⟨he'.trans he, hl'.trans hl, hA'', hj''⟩, ?_⟩
      show it'.end.val - it'.start.val < it.end.val - it.start.val
      rw [he']; omega
    · exact ⟨h.1.trans hl, h.2⟩
  · exact ⟨hend, rfl, hA, hj0⟩

attribute [local step] mq2_ntt_mid

theorem mq2_ntt_outer_body (d : Slice Std.I16) (t m : Std.Usize) (n : ℕ) (hn : d.length = n)
    (hmt : m.val * t.val = n) (a b : ℕ) (ha : m.val = 2 ^ a) (hb : t.val = 2 ^ b) (h1024 : n ≤ 1024)
    (hA : AllQ 18433 d.val) :
    mq2.int_to_ntt_loop0.body d t m ⦃ r => match r with
      | .done d' => d'.length = n ∧ AllQ 18433 d'.val
      | .cont (d', t', m') => d'.length = n ∧ m'.val * t'.val = n ∧ m'.val = 2 ^ (a + 1) ∧
          t'.val = 2 ^ (b - 1) ∧ 1 ≤ b ∧ AllQ 18433 d'.val ⦄ := by
  unfold mq2.int_to_ntt_loop0.body
  simp only []
  by_cases hlt : m.val < d.length
  · have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; simp at hb; rw [hb] at hmt; omega
      · exact h0
    have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
      rw [← pow_succ']; congr 1; omega
    have ht2 : 2 ≤ t.val := by rw [hb, hpow]; have := Nat.one_le_two_pow (n := b - 1); omega
    have hnb := System.Platform.numBits_eq
    have h2m : 2 * m.val ≤ n := by rw [← hmt]; nlinarith
    have hGM : (Array.to_slice mq2.GM).length = 1024 := by simp
    rw [if_pos (by scalar_tac)]
    step*
    · rcases hnb with h | h <;> simp [h]
    · show gm.length = m.val
      rw [gm_post1, i1_post]; omega
    · rcases hnb with h | h <;> simp [h]
    · have hht : ht.val = 2 ^ (b - 1) := by rw [ht_post, Nat.shiftRight_eq_div_pow, hb, hpow]; omega
      have hm1 : m1.val = 2 * m.val := by
        have hm1024 : m.val < 1024 := by omega
        have hsz : m.val * 2 < Usize.size := by have := usize_size_gt; omega
        rw [m1_post, Nat.shiftLeft_eq, pow_one, Nat.mod_eq_of_lt hsz]
        ring
      refine ⟨by rw [d1_post, hn], ?_, by rw [hm1, ha, pow_succ]; ring, hht, hb1, d1_post1⟩
      rw [hm1, hht, ← hmt, hb, hpow]; ring
  · rw [if_neg (by scalar_tac)]
    simp [hn, hA]

theorem mq2_ntt_outer (d : Slice Std.I16) (t m : Std.Usize) (n : ℕ) (hn : d.length = n)
    (hmt : m.val * t.val = n) (a b : ℕ) (ha : m.val = 2 ^ a) (hb : t.val = 2 ^ b) (h1024 : n ≤ 1024)
    (hA : AllQ 18433 d.val) :
    mq2.int_to_ntt_loop0 d t m ⦃ d' => d'.length = n ∧ AllQ 18433 d'.val ⦄ := by
  unfold mq2.int_to_ntt_loop0
  apply loop.spec_decr_nat (fun p => n - p.2.2.val)
    (fun p => p.1.length = n ∧ p.2.2.val * p.2.1.val = n ∧
      (∃ a b, p.2.2.val = 2 ^ a ∧ p.2.1.val = 2 ^ b) ∧ AllQ 18433 p.1.val)
  · rintro ⟨dd, tt, mm⟩ ⟨hl, hmt', ⟨a', b', ha', hb'⟩, hA'⟩
    apply WP.spec_mono (mq2_ntt_outer_body dd tt mm n hl hmt' a' b' ha' hb' h1024 hA')
    rintro (⟨d', t', m'⟩ | d') h
    · obtain ⟨hl', hmt'', ha'', hb'', hb1, hA''⟩ := h
      refine ⟨⟨hl', hmt'', ⟨a' + 1, b' - 1, ha'', hb''⟩, hA''⟩, ?_⟩
      show n - m'.val < n - mm.val
      have hm1 : 1 ≤ mm.val := by rw [ha']; exact Nat.one_le_two_pow
      have ht2 : 2 ≤ tt.val := by
        rw [hb']; calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b' := Nat.pow_le_pow_right (by norm_num) hb1
      have h2m : 2 * mm.val ≤ n := by rw [← hmt']; nlinarith
      have hm' : m'.val = 2 * mm.val := by rw [ha'', ha', pow_succ]; ring
      omega
    · exact h
  · exact ⟨hn, hmt, ⟨a, b, ha, hb⟩, hA⟩

theorem mq2_int_to_ntt_triple_k (d : Slice Std.I16) (k : ℕ) (hk : k ≤ 10) (hl : d.length = 2 ^ k)
    (hA : AllQ 18433 d.val) :
    mq2.int_to_ntt d ⦃ d' => d'.length = d.length ∧ AllQ 18433 d'.val ⦄ := by
  unfold mq2.int_to_ntt
  have h1024 : 2 ^ k ≤ 1024 := by
    calc 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hk
      _ = 1024 := by norm_num
  apply WP.spec_mono (mq2_ntt_outer d (Slice.len d) 1#usize (2 ^ k) hl (by simp [hl]) 0 k (by simp)
    (by simp [hl]) h1024 hA)
  intro d' h
  exact ⟨h.1.trans hl.symm, h.2⟩

theorem mq2_int_to_ntt_triple (d : Slice Std.I16) (hl : d.length = 512 ∨ d.length = 1024)
    (hA : AllQ 18433 d.val) :
    mq2.int_to_ntt d ⦃ d' => d'.length = d.length ∧ AllQ 18433 d'.val ⦄ := by
  rcases hl with hl | hl
  · exact mq2_int_to_ntt_triple_k d 9 (by norm_num) (by rw [hl]; norm_num) hA
  · exact mq2_int_to_ntt_triple_k d 10 (by norm_num) (by rw [hl]; norm_num) hA

end StorageAux
end FalconQ64.Refine

namespace FalconQ64.Refine
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf keyQ readLeaf headerLayout hashOffset nodeOffset numNodes)
open StorageAux FalconQ64.Math.Storage

/-- The slices and fields of a parsed signing key, in terms of the decoded record. The code has
the compact format only, so the record has `compact = true`. -/
def KeyView (k : signing.SigningKey) (t : ExpandedKey) : Prop :=
  k.logn.val = t.logn ∧ t.compact = true ∧ specDegree k.degree = degreeOf t.logn ∧
  bytesOf k.h.val = t.h.flatMap hCell ∧
  bytesOf k.root.val = t.roots.flatMap rootCell ∧
  bytesOf k.leaves.val = t.leaves.flatMap (leafCell t.compact) ∧
  bytesOf k.nodes.val = t.nodes.flatMap (nodeCell t.compact) ∧
  bytesOf k.hashed_public.val = t.hashPub ∧ bytesOf k.hashed_fg.val = t.seed

/-- The raw `f` and `F` byte slices of a parsed signing key, read as signed bytes (`signExtend 8`,
as `Spec.Storage.decode` reads these fields), are the record's `f` and `F`. -/
def RawFG (k : signing.SigningKey) (t : ExpandedKey) : Prop :=
  (bytesOf k.f.val).map (signExtend 8) = t.f ∧ (bytesOf k.big_f.val).map (signExtend 8) = t.bigF

namespace StorageAux

/-- What `from_prepared` must return on `bytes`. -/
def FPPost (bytes : Slice Std.U8) (r : Option signing.SigningKey) : Prop :=
  match Spec.Storage.decode (bytesOf bytes.val) with
  | none => r = none
  | some t => ∃ k, r = some k ∧ KeyView k t ∧ RawFG k t

theorem header_bits : ∀ x < 256, (x &&& 15 = 9 ∨ x &&& 15 = 10) → (x &&& 240 = 112 ∨ x &&& 240 = 128) →
    x = (x &&& 240) + (x &&& 15) := by decide +kernel

theorem header_val (b0 : Std.U8) (l t : ℕ) (hl : l = 9 ∨ l = 10) (ht : t = 112 ∨ t = 128)
    (h1 : (b0 &&& 15#u8).val = l) (h2 : (b0 &&& 240#u8).val = t) : b0.val = t + l := by
  rw [UScalar.val_and] at h1 h2
  simp only [show (15#u8 : Std.U8).val = 15 from rfl, show (240#u8 : Std.U8).val = 240 from rfl] at h1 h2
  have := header_bits b0.val (by have := b0.hBounds; simpa using this) (by omega) (by omega)
  omega

theorem bytesOf_cons (b0 : Std.U8) (rest : List Std.U8) : bytesOf (b0 :: rest) = b0.val :: bytesOf rest := rfl

/-- The two reader checks of `decode`. -/
def decodeCond (b : List ℕ) (logn : ℕ) (c : Bool) : Bool :=
  (cells 2 (segment b 1 (2 * 2 ^ logn))).all hValid &&
    (cells (slotBytes c) (segment b (leafOffset (2 ^ logn)) (slotBytes c * 2 ^ logn))).all
      (leafValid (degreeOf logn) c)

theorem decodeBody_none_cond (b : List ℕ) (logn : ℕ) (c : Bool) (hl : b.length = expandedKeyLen logn (slotBytes c))
    (h : decodeCond b logn c = false) : decodeBody b logn c = none := by
  unfold decodeBody decodeCond at *; simp only [] at *; rw [if_neg (by simp [hl]), if_neg (by simp [h])]

theorem decodeBody_some (b : List ℕ) (logn : ℕ) (c : Bool) (hl : b.length = expandedKeyLen logn (slotBytes c))
    (h : decodeCond b logn c = true) : ∃ t, decodeBody b logn c = some t := by
  unfold decodeBody decodeCond at *; simp only [] at *; rw [if_neg (by simp [hl]), if_pos h]; exact ⟨_, rfl⟩

theorem decodeBody_fF (b : List ℕ) (logn : ℕ) (c : Bool) (t : ExpandedKey) (h : decodeBody b logn c = some t) :
    t.f = (segment b (1 + 2 * 2 ^ logn) (2 ^ logn)).map (signExtend 8) ∧
    t.bigF = (segment b (1 + 3 * 2 ^ logn) (2 ^ logn)).map (signExtend 8) := by
  unfold decodeBody at h
  simp only [] at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨rfl, rfl⟩

theorem expanded_key_len_triple (logn : Std.Usize) (hl : logn.val = 9 ∨ logn.val = 10) :
    expanded_key_len logn ⦃ r => r.val = expandedKeyLen logn.val 8 ⦄ := by
  obtain ⟨r, h1, h2⟩ := expanded_key_len_spec logn hl
  rw [h1, WP.spec_ok]; exact h2

theorem valid_entries_triple (degree : scalar.Degree) (h lw : Slice Std.U8)
    (hl : lw.length = 4 * h.length) (he : h.length % 2 = 0) (hn : h.length ≤ 2048) :
    signing.valid_entries degree h lw ⦃ r => r = ((cells 2 (bytesOf h.val)).all hValid &&
        (cells 8 (bytesOf lw.val)).all (leafValid (specDegree degree) true)) ⦄ := by
  rw [valid_entries_spec degree h lw (h.length / 2) (by omega) (by omega) (by omega), WP.spec_ok]

attribute [local step] expanded_key_len_triple valid_entries_triple mq2_int_to_ntt_triple

set_option maxHeartbeats 4000000 in
theorem fp_branch_9 (bytes : Slice Std.U8) (b0 : Std.U8) (rest : List Std.U8) (hb : bytes.val = b0 :: rest)
    (h1 : b0 &&& 15#u8 = 9#u8) :
    signing.SigningKey.from_prepared bytes ⦃ r => FPPost bytes r ⦄ := by
  have hB : bytesOf bytes.val = b0.val :: bytesOf rest := by rw [hb]; rfl
  have hBlt : ∀ x ∈ bytesOf bytes.val, x < 256 := bytesOf_lt _
  have hBlen : (bytesOf bytes.val).length = bytes.length := bytesOf_length _
  unfold signing.SigningKey.from_prepared
  simp only [core.slice.Slice.first, hb, List.head?_cons, bind_ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift, h1]
  split
  · by_cases ht : b0 &&& 240#u8 = KEY_TAG
    · have hKT : (KEY_TAG : Std.U8).val = 112 := by simp [KEY_TAG]
      have hb0 : b0.val = 112 + 9 :=
        header_val b0 9 112 (by norm_num) (by norm_num) (by rw [h1]; rfl) (by rw [ht, hKT])
      have hH : headerLayout b0.val = some (9, true) := by rw [hb0]; decide
      have hdec : Spec.Storage.decode (bytesOf bytes.val) = decodeBody (bytesOf bytes.val) 9 true := by
        rw [hB]; exact decode_cons _ _ _ _ hH
      rw [if_neg (by simp [ht])]
      let* ⟨ n, n_post, n_post1 ⟩ ← Usize.ShiftLeft_spec
      · have := System.Platform.numBits_eq; rcases this with h | h <;> simp [h]
      have hn : n.val = 512 := by
        rw [n_post, Nat.shiftLeft_eq]; have := usize_size_gt; rw [Nat.mod_eq_of_lt (by omega)]
      let* ⟨ i2, i2_post, i2_post1 ⟩ ← Usize.sub_spec
      let* ⟨ i3, i3_post ⟩ ← Usize.mul_spec
      let* ⟨ num_nodes, num_nodes_post ⟩ ← Usize.div_spec
      let* ⟨ i5, i5_post ⟩ ← expanded_key_len_triple
      by_cases hL : (bytes.len != i5) = true
      · rw [if_pos hL, WP.spec_ok]
        have hne : (bytesOf bytes.val).length ≠ expandedKeyLen 9 (slotBytes true) := by
          simp only [bne_iff_ne, ne_eq] at hL
          intro h; apply hL; apply UScalar.eq_of_val_eq
          rw [i5_post, hBlen] at *; simpa [slotBytes] using h
        unfold FPPost
        rw [hdec]
        have : decodeBody (bytesOf bytes.val) 9 true = none := by
          unfold decodeBody; simp only []; rw [if_pos hne]
        rw [this]
      · rw [if_neg hL]
        have hlen : bytes.length = 19561 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hL
          have := congrArg UScalar.val hL
          rw [i5_post] at this
          simpa [expandedKeyLen, leafOffset, rootOffset, rootCellBytes] using this
        have hnn : num_nodes.val = 1024 := by rw [num_nodes_post, i3_post, i2_post, hn]
        simp only [ROOT_CELL_BYTES, WORD_BYTES]
        step as ⟨s, s_post, s_post1⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨i6, i6_post⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨keys, tail, keys_post, keys_post1, keys_post2, keys_post3⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨i7, i7_post⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨roots, tail1, roots_post, roots_post1, roots_post2, roots_post3⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨i8, i8_post⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨leaf_words, tail2, leaf_words_post, leaf_words_post1, leaf_words_post2, leaf_words_post3⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨i9, i9_post⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨inner, hashes, inner_post, inner_post1, inner_post2, inner_post3⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨i10, i10_post⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨h, h_post, h_post1⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨i11, i11_post⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨f, f_post, f_post1⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨big_f, big_f_post, big_f_post1⟩
        all_goals try (first | omega | scalar_tac)
        step with valid_entries_triple as ⟨b, b_post⟩
        all_goals try (first | omega | scalar_tac)
        have hsh : bytesOf h.val = segment (bytesOf bytes.val) 1 (2 * 2 ^ 9) := by
          rw [h_post, keys_post2, s_post]
          simp [List.slice, segment, bytesOf_take, bytesOf_drop, List.take_take, i10_post, i6_post, hn, hb,
            bytesOf_cons]
        have hlenB : (bytesOf bytes.val).length = expandedKeyLen 9 (slotBytes true) := by
          rw [hBlen, hlen]; simp [expandedKeyLen, leafOffset, rootOffset, rootCellBytes, slotBytes]
        have hsl : bytesOf leaf_words.val =
            segment (bytesOf bytes.val) (leafOffset (2 ^ 9)) (slotBytes true * 2 ^ 9) := by
          rw [leaf_words_post2, roots_post3, keys_post3, s_post]
          simp only [bytesOf_take, bytesOf_drop, i8_post, i7_post, i6_post, hn, segment, List.drop_drop]
          simp [leafOffset, rootOffset, rootCellBytes, slotBytes]
        have hcond : decodeCond (bytesOf bytes.val) 9 true =
            ((cells 2 (bytesOf h.val)).all hValid &&
              (cells 8 (bytesOf leaf_words.val)).all (leafValid (specDegree scalar.Degree.N512) true)) := by
          unfold decodeCond; rw [← hsh, ← hsl]; rfl
        by_cases hv : b = true
        · rw [if_pos hv]
          step as ⟨s1, s1_post, s1_post1⟩
          · simp only []; clear b_post hcond hsh hsl hdec; scalar_tac
          obtain ⟨a1, hr1, ha1⟩ := try_from_shared_ok 64#usize s1 (by rw [s1_post1]; try rfl)
          rw [hr1]
          simp only [core.result.Result.ok, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
          step as ⟨s2, s2_post, s2_post1⟩
          · simp only []; clear b_post hcond hsh hsl hdec; scalar_tac
          obtain ⟨a2, hr2, ha2⟩ := try_from_shared_ok 40#usize s2 (by rw [s2_post1]; clear b_post hcond hsh hsl hdec; scalar_tac)
          rw [hr2]
          simp only [core.result.Result.ok, bind_ok, WP.spec_ok]
          obtain ⟨t, ht⟩ := decodeBody_some _ _ _ hlenB (by rw [hcond, ← b_post, hv])
          obtain ⟨hFf, hFF⟩ := decodeBody_fF _ _ _ _ ht
          have hRf : (bytesOf f.val).map (signExtend 8) = t.f := by
            rw [hFf]; congr 1
            rw [f_post, keys_post2, s_post]
            simp [List.slice, segment, bytesOf_take, bytesOf_drop, List.take_take, List.drop_take,
              List.drop_drop, i10_post, i11_post, i6_post, hn, hb, bytesOf_cons]
          have hRF : (bytesOf big_f.val).map (signExtend 8) = t.bigF := by
            rw [hFF]; congr 1
            rw [big_f_post, keys_post2, s_post]
            simp [List.slice, segment, bytesOf_take, bytesOf_drop, List.take_take, List.drop_take,
              List.drop_drop, i11_post, i6_post, hn, hb, bytesOf_cons]
          have hd : Spec.Storage.decode (bytesOf bytes.val) = some t := by rw [hdec, ht]
          unfold FPPost
          rw [hd]
          refine ⟨_, rfl, ?_, hRf, hRF⟩
          obtain ⟨hIR, hEnc⟩ := decode_some _ hBlt t hd
          have hc : t.compact = true := decode_compact _ t hd
          have hIR' := hIR
          obtain ⟨hl9, -⟩ := hIR'
          have hhead := encode_header t
          rw [hEnc, hB] at hhead
          simp only [List.head?_cons, Option.some.injEq] at hhead
          have hlog : t.logn = 9 := by
            rw [hb0, hc] at hhead
            revert hhead
            rcases hl9 with h9 | h9 <;> simp [h9, tagOf, Spec.Storage.tagCompact]
          obtain ⟨Bh, -, -, Br, Bl, Bn, Bhp, Bs⟩ := encode_blocks t hIR
          rw [hEnc] at Bh Br Bl Bn Bhp Bs
          simp only [ExpandedKey.n, hlog, hc] at Bh Br Bl Bn Bhp Bs
          have hseg_r : bytesOf roots.val =
              segment (bytesOf bytes.val) (rootOffset (2 ^ 9)) (rootCellBytes * 2 ^ 9) := by
            rw [roots_post2, keys_post3, s_post]
            simp only [bytesOf_take, bytesOf_drop, i7_post, i6_post, hn, segment, List.drop_drop]
            simp [rootOffset, rootCellBytes]
          have hseg_n : bytesOf inner.val = segment (bytesOf bytes.val)
              (nodeOffset (slotBytes true) (2 ^ 9)) (slotBytes true * numNodes 9) := by
            rw [inner_post2, leaf_words_post3, roots_post3, keys_post3, s_post]
            simp only [bytesOf_take, bytesOf_drop, i9_post, i8_post, i7_post, i6_post, hn, hnn, segment,
              List.drop_drop]
            simp [nodeOffset, leafOffset, rootOffset, rootCellBytes, slotBytes, numNodes]
          have hseg_hp : bytesOf a1.val = segment (bytesOf bytes.val) (hashOffset 9 (slotBytes true)) 64 := by
            rw [ha1, s1_post, inner_post3, leaf_words_post3, roots_post3, keys_post3, s_post]
            simp only [List.slice, bytesOf_take, bytesOf_drop, i9_post, i8_post, i7_post, i6_post, hn, hnn,
              segment, List.drop_drop]
            simp [hashOffset, nodeOffset, leafOffset, rootOffset, rootCellBytes, slotBytes, numNodes]
          have hseg_sd : bytesOf a2.val =
              segment (bytesOf bytes.val) (hashOffset 9 (slotBytes true) + 64) 40 := by
            have e : bytesOf a2.val = (bytesOf bytes.val).drop (hashOffset 9 (slotBytes true) + 64) := by
              rw [ha2, s2_post, inner_post3, leaf_words_post3, roots_post3, keys_post3, s_post]
              simp only [bytesOf_drop, i9_post, i8_post, i7_post, i6_post, hn, hnn, List.drop_drop]
              simp [hashOffset, nodeOffset, leafOffset, rootOffset, rootCellBytes, slotBytes, numNodes]
            rw [e, segment, List.take_of_length_le]
            simp [hBlen, hlen, hashOffset, nodeOffset, leafOffset, rootOffset, rootCellBytes, slotBytes,
              numNodes]
          refine ⟨by simp [hlog], hc, by simp [hlog, specDegree, degreeOf], ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show bytesOf h.val = _; rw [hsh, Bh]
          · show bytesOf roots.val = _; rw [hseg_r, Br]
          · show bytesOf leaf_words.val = _; rw [hsl, hc, Bl]
          · show bytesOf inner.val = _; rw [hseg_n, hc, Bn]
          · show bytesOf a1.val = _; rw [hseg_hp, Bhp]
          · show bytesOf a2.val = _; rw [hseg_sd, Bs]
        · rw [if_neg hv, WP.spec_ok]
          unfold FPPost
          rw [hdec, decodeBody_none_cond _ _ _ hlenB (by rw [hcond, ← b_post]; simpa using hv)]
    · rw [if_pos (by simpa using ht), WP.spec_ok]
      have hKT : (KEY_TAG : Std.U8).val = 112 := by simp [KEY_TAG]
      have hne : b0.val &&& 240 ≠ 112 := by
        intro h; apply ht; apply UScalar.eq_of_val_eq; rw [UScalar.val_and, hKT]; simpa using h
      have hH : headerLayout b0.val = none := by
        unfold headerLayout; simp [Spec.Storage.tagCompact, hne]
      unfold FPPost
      rw [hB]; simp [Spec.Storage.decode, hH]
  · first | (exfalso; rename_i _ heq; have := congrArg UScalar.val heq; revert this; decide) | (exfalso; rename_i ha hb; first | exact ha rfl | exact hb rfl)
  · first | (exfalso; rename_i _ heq; have := congrArg UScalar.val heq; revert this; decide) | (exfalso; rename_i ha hb; first | exact ha rfl | exact hb rfl)

set_option maxHeartbeats 4000000 in
theorem fp_branch_10 (bytes : Slice Std.U8) (b0 : Std.U8) (rest : List Std.U8) (hb : bytes.val = b0 :: rest)
    (h1 : b0 &&& 15#u8 = 10#u8) :
    signing.SigningKey.from_prepared bytes ⦃ r => FPPost bytes r ⦄ := by
  have hB : bytesOf bytes.val = b0.val :: bytesOf rest := by rw [hb]; rfl
  have hBlt : ∀ x ∈ bytesOf bytes.val, x < 256 := bytesOf_lt _
  have hBlen : (bytesOf bytes.val).length = bytes.length := bytesOf_length _
  unfold signing.SigningKey.from_prepared
  simp only [core.slice.Slice.first, hb, List.head?_cons, bind_ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift, h1]
  split
  · first | (exfalso; rename_i _ heq; have := congrArg UScalar.val heq; revert this; decide) | (exfalso; rename_i ha hb; first | exact ha rfl | exact hb rfl)
  · by_cases ht : b0 &&& 240#u8 = KEY_TAG
    · have hKT : (KEY_TAG : Std.U8).val = 112 := by simp [KEY_TAG]
      have hb0 : b0.val = 112 + 10 :=
        header_val b0 10 112 (by norm_num) (by norm_num) (by rw [h1]; rfl) (by rw [ht, hKT])
      have hH : headerLayout b0.val = some (10, true) := by rw [hb0]; decide
      have hdec : Spec.Storage.decode (bytesOf bytes.val) = decodeBody (bytesOf bytes.val) 10 true := by
        rw [hB]; exact decode_cons _ _ _ _ hH
      rw [if_neg (by simp [ht])]
      let* ⟨ n, n_post, n_post1 ⟩ ← Usize.ShiftLeft_spec
      · have := System.Platform.numBits_eq; rcases this with h | h <;> simp [h]
      have hn : n.val = 1024 := by
        rw [n_post, Nat.shiftLeft_eq]; have := usize_size_gt; rw [Nat.mod_eq_of_lt (by omega)]
      let* ⟨ i2, i2_post, i2_post1 ⟩ ← Usize.sub_spec
      let* ⟨ i3, i3_post ⟩ ← Usize.mul_spec
      let* ⟨ num_nodes, num_nodes_post ⟩ ← Usize.div_spec
      let* ⟨ i5, i5_post ⟩ ← expanded_key_len_triple
      by_cases hL : (bytes.len != i5) = true
      · rw [if_pos hL, WP.spec_ok]
        have hne : (bytesOf bytes.val).length ≠ expandedKeyLen 10 (slotBytes true) := by
          simp only [bne_iff_ne, ne_eq] at hL
          intro h; apply hL; apply UScalar.eq_of_val_eq
          rw [i5_post, hBlen] at *; simpa [slotBytes] using h
        unfold FPPost
        rw [hdec]
        have : decodeBody (bytesOf bytes.val) 10 true = none := by
          unfold decodeBody; simp only []; rw [if_pos hne]
        rw [this]
      · rw [if_neg hL]
        have hlen : bytes.length = 41065 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hL
          have := congrArg UScalar.val hL
          rw [i5_post] at this
          simpa [expandedKeyLen, leafOffset, rootOffset, rootCellBytes] using this
        have hnn : num_nodes.val = 2304 := by rw [num_nodes_post, i3_post, i2_post, hn]
        simp only [ROOT_CELL_BYTES, WORD_BYTES]
        step as ⟨s, s_post, s_post1⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨i6, i6_post⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨keys, tail, keys_post, keys_post1, keys_post2, keys_post3⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨i7, i7_post⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨roots, tail1, roots_post, roots_post1, roots_post2, roots_post3⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨i8, i8_post⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨leaf_words, tail2, leaf_words_post, leaf_words_post1, leaf_words_post2, leaf_words_post3⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨i9, i9_post⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨inner, hashes, inner_post, inner_post1, inner_post2, inner_post3⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨i10, i10_post⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨h, h_post, h_post1⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨i11, i11_post⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨f, f_post, f_post1⟩
        all_goals try (first | omega | scalar_tac)
        step as ⟨big_f, big_f_post, big_f_post1⟩
        all_goals try (first | omega | scalar_tac)
        step with valid_entries_triple as ⟨b, b_post⟩
        all_goals try (first | omega | scalar_tac)
        have hsh : bytesOf h.val = segment (bytesOf bytes.val) 1 (2 * 2 ^ 10) := by
          rw [h_post, keys_post2, s_post]
          simp [List.slice, segment, bytesOf_take, bytesOf_drop, List.take_take, i10_post, i6_post, hn, hb,
            bytesOf_cons]
        have hlenB : (bytesOf bytes.val).length = expandedKeyLen 10 (slotBytes true) := by
          rw [hBlen, hlen]; simp [expandedKeyLen, leafOffset, rootOffset, rootCellBytes, slotBytes]
        have hsl : bytesOf leaf_words.val =
            segment (bytesOf bytes.val) (leafOffset (2 ^ 10)) (slotBytes true * 2 ^ 10) := by
          rw [leaf_words_post2, roots_post3, keys_post3, s_post]
          simp only [bytesOf_take, bytesOf_drop, i8_post, i7_post, i6_post, hn, segment, List.drop_drop]
          simp [leafOffset, rootOffset, rootCellBytes, slotBytes]
        have hcond : decodeCond (bytesOf bytes.val) 10 true =
            ((cells 2 (bytesOf h.val)).all hValid &&
              (cells 8 (bytesOf leaf_words.val)).all (leafValid (specDegree scalar.Degree.N1024) true)) := by
          unfold decodeCond; rw [← hsh, ← hsl]; rfl
        by_cases hv : b = true
        · rw [if_pos hv]
          step as ⟨s1, s1_post, s1_post1⟩
          · simp only []; clear b_post hcond hsh hsl hdec; scalar_tac
          obtain ⟨a1, hr1, ha1⟩ := try_from_shared_ok 64#usize s1 (by rw [s1_post1]; try rfl)
          rw [hr1]
          simp only [core.result.Result.ok, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
          step as ⟨s2, s2_post, s2_post1⟩
          · simp only []; clear b_post hcond hsh hsl hdec; scalar_tac
          obtain ⟨a2, hr2, ha2⟩ := try_from_shared_ok 40#usize s2 (by rw [s2_post1]; clear b_post hcond hsh hsl hdec; scalar_tac)
          rw [hr2]
          simp only [core.result.Result.ok, bind_ok, WP.spec_ok]
          obtain ⟨t, ht⟩ := decodeBody_some _ _ _ hlenB (by rw [hcond, ← b_post, hv])
          obtain ⟨hFf, hFF⟩ := decodeBody_fF _ _ _ _ ht
          have hRf : (bytesOf f.val).map (signExtend 8) = t.f := by
            rw [hFf]; congr 1
            rw [f_post, keys_post2, s_post]
            simp [List.slice, segment, bytesOf_take, bytesOf_drop, List.take_take, List.drop_take,
              List.drop_drop, i10_post, i11_post, i6_post, hn, hb, bytesOf_cons]
          have hRF : (bytesOf big_f.val).map (signExtend 8) = t.bigF := by
            rw [hFF]; congr 1
            rw [big_f_post, keys_post2, s_post]
            simp [List.slice, segment, bytesOf_take, bytesOf_drop, List.take_take, List.drop_take,
              List.drop_drop, i11_post, i6_post, hn, hb, bytesOf_cons]
          have hd : Spec.Storage.decode (bytesOf bytes.val) = some t := by rw [hdec, ht]
          unfold FPPost
          rw [hd]
          refine ⟨_, rfl, ?_, hRf, hRF⟩
          obtain ⟨hIR, hEnc⟩ := decode_some _ hBlt t hd
          have hc : t.compact = true := decode_compact _ t hd
          have hIR' := hIR
          obtain ⟨hl9, -⟩ := hIR'
          have hhead := encode_header t
          rw [hEnc, hB] at hhead
          simp only [List.head?_cons, Option.some.injEq] at hhead
          have hlog : t.logn = 10 := by
            rw [hb0, hc] at hhead
            revert hhead
            rcases hl9 with h9 | h9 <;> simp [h9, tagOf, Spec.Storage.tagCompact]
          obtain ⟨Bh, -, -, Br, Bl, Bn, Bhp, Bs⟩ := encode_blocks t hIR
          rw [hEnc] at Bh Br Bl Bn Bhp Bs
          simp only [ExpandedKey.n, hlog, hc] at Bh Br Bl Bn Bhp Bs
          have hseg_r : bytesOf roots.val =
              segment (bytesOf bytes.val) (rootOffset (2 ^ 10)) (rootCellBytes * 2 ^ 10) := by
            rw [roots_post2, keys_post3, s_post]
            simp only [bytesOf_take, bytesOf_drop, i7_post, i6_post, hn, segment, List.drop_drop]
            simp [rootOffset, rootCellBytes]
          have hseg_n : bytesOf inner.val = segment (bytesOf bytes.val)
              (nodeOffset (slotBytes true) (2 ^ 10)) (slotBytes true * numNodes 10) := by
            rw [inner_post2, leaf_words_post3, roots_post3, keys_post3, s_post]
            simp only [bytesOf_take, bytesOf_drop, i9_post, i8_post, i7_post, i6_post, hn, hnn, segment,
              List.drop_drop]
            simp [nodeOffset, leafOffset, rootOffset, rootCellBytes, slotBytes, numNodes]
          have hseg_hp : bytesOf a1.val = segment (bytesOf bytes.val) (hashOffset 10 (slotBytes true)) 64 := by
            rw [ha1, s1_post, inner_post3, leaf_words_post3, roots_post3, keys_post3, s_post]
            simp only [List.slice, bytesOf_take, bytesOf_drop, i9_post, i8_post, i7_post, i6_post, hn, hnn,
              segment, List.drop_drop]
            simp [hashOffset, nodeOffset, leafOffset, rootOffset, rootCellBytes, slotBytes, numNodes]
          have hseg_sd : bytesOf a2.val =
              segment (bytesOf bytes.val) (hashOffset 10 (slotBytes true) + 64) 40 := by
            have e : bytesOf a2.val = (bytesOf bytes.val).drop (hashOffset 10 (slotBytes true) + 64) := by
              rw [ha2, s2_post, inner_post3, leaf_words_post3, roots_post3, keys_post3, s_post]
              simp only [bytesOf_drop, i9_post, i8_post, i7_post, i6_post, hn, hnn, List.drop_drop]
              simp [hashOffset, nodeOffset, leafOffset, rootOffset, rootCellBytes, slotBytes, numNodes]
            rw [e, segment, List.take_of_length_le]
            simp [hBlen, hlen, hashOffset, nodeOffset, leafOffset, rootOffset, rootCellBytes, slotBytes,
              numNodes]
          refine ⟨by simp [hlog], hc, by simp [hlog, specDegree, degreeOf], ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show bytesOf h.val = _; rw [hsh, Bh]
          · show bytesOf roots.val = _; rw [hseg_r, Br]
          · show bytesOf leaf_words.val = _; rw [hsl, hc, Bl]
          · show bytesOf inner.val = _; rw [hseg_n, hc, Bn]
          · show bytesOf a1.val = _; rw [hseg_hp, Bhp]
          · show bytesOf a2.val = _; rw [hseg_sd, Bs]
        · rw [if_neg hv, WP.spec_ok]
          unfold FPPost
          rw [hdec, decodeBody_none_cond _ _ _ hlenB (by rw [hcond, ← b_post]; simpa using hv)]
    · rw [if_pos (by simpa using ht), WP.spec_ok]
      have hKT : (KEY_TAG : Std.U8).val = 112 := by simp [KEY_TAG]
      have hne : b0.val &&& 240 ≠ 112 := by
        intro h; apply ht; apply UScalar.eq_of_val_eq; rw [UScalar.val_and, hKT]; simpa using h
      have hH : headerLayout b0.val = none := by
        unfold headerLayout; simp [Spec.Storage.tagCompact, hne]
      unfold FPPost
      rw [hB]; simp [Spec.Storage.decode, hH]
  · first | (exfalso; rename_i _ heq; have := congrArg UScalar.val heq; revert this; decide) | (exfalso; rename_i ha hb; first | exact ha rfl | exact hb rfl)

theorem fp_bad (bytes : Slice Std.U8) (b0 : Std.U8) (rest : List Std.U8) (hb : bytes.val = b0 :: rest)
    (hbad : ¬ (b0 &&& 15#u8 = 9#u8 ∨ b0 &&& 15#u8 = 10#u8)) :
    signing.SigningKey.from_prepared bytes ⦃ r => FPPost bytes r ⦄ := by
  have hn : ¬ (b0.val &&& 15 = 9 ∨ b0.val &&& 15 = 10) := by
    rintro (h | h) <;> apply hbad
    · left; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simpa using h
    · right; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simpa using h
  have hH : headerLayout b0.val = none := by unfold headerLayout; rw [if_neg hn]
  have hdn : Spec.Storage.decode (bytesOf bytes.val) = none := by
    rw [hb, bytesOf_cons]; simp [Spec.Storage.decode, hH]
  unfold signing.SigningKey.from_prepared
  simp only [core.slice.Slice.first, hb, List.head?_cons, bind_ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift]
  split
  · exfalso; apply hbad; left; assumption
  · exfalso; apply hbad; right; assumption
  · simp only [WP.spec_ok]; unfold FPPost; rw [hdn]

theorem fp_main (bytes : Slice Std.U8) : signing.SigningKey.from_prepared bytes ⦃ r => FPPost bytes r ⦄ := by
  rcases hb : bytes.val with _ | ⟨b0, rest⟩
  · unfold signing.SigningKey.from_prepared
    simp only [core.slice.Slice.first, hb, List.head?_nil, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    unfold FPPost
    rw [hb]
    rfl
  · by_cases c9 : b0 &&& 15#u8 = 9#u8
    · exact fp_branch_9 bytes b0 rest hb c9
    · by_cases c10 : b0 &&& 15#u8 = 10#u8
      · exact fp_branch_10 bytes b0 rest hb c10
      · exact fp_bad bytes b0 rest hb (by rintro (h | h) <;> contradiction)

end StorageAux

/-- `from_prepared` on bytes that `Spec.Storage.decode` accepts returns a key with the views of
`KeyView`. -/
theorem from_prepared_some (bytes : Slice Std.U8) (t : ExpandedKey)
    (h : Spec.Storage.decode (bytesOf bytes.val) = some t) :
    ∃ k, signing.SigningKey.from_prepared bytes = ok (some k) ∧ KeyView k t := by
  obtain ⟨r, hr, hp⟩ := exists_ok_of_spec (fp_main bytes)
  unfold FPPost at hp
  rw [h] at hp
  obtain ⟨k, rfl, hk, -⟩ := hp
  exact ⟨k, hr, hk⟩

/-- `from_prepared` on the encoding of a record `t`: the parsed key has the views of `KeyView`, and
its raw `f`, `F` byte slices, read as signed bytes (`signExtend 8`, as `Spec.Storage.decode` reads
these fields), are `t.f` and `t.bigF` (`RawFG`). -/
theorem from_prepared_rawFG (bytes : Slice Std.U8) (t : ExpandedKey)
    (h : Spec.Storage.decode (bytesOf bytes.val) = some t) :
    ∃ k, signing.SigningKey.from_prepared bytes = ok (some k) ∧ KeyView k t ∧ RawFG k t := by
  obtain ⟨r, hr, hp⟩ := exists_ok_of_spec (fp_main bytes)
  unfold FPPost at hp
  rw [h] at hp
  obtain ⟨k, rfl, hk, hraw⟩ := hp
  exact ⟨k, hr, hk, hraw⟩

end FalconQ64.Refine

namespace FalconQ64.Refine
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf keyQ readLeaf headerLayout hashOffset nodeOffset numNodes)
open StorageAux FalconQ64.Math.Storage

namespace StorageAux

theorem write_root_triple (cell : Slice Std.U8) (x : Std.I128) (hc : rootCellBytes ≤ cell.length) :
    write_root cell x ⦃ c => bytesOf c.val = rootCell x.val ++ (bytesOf cell.val).drop rootCellBytes ⦄ := by
  obtain ⟨c, h1, h2⟩ := write_root_spec cell x hc
  rw [h1, WP.spec_ok]; exact h2

attribute [local step] write_root_triple

/-- A pass of the loop of `write_roots`: the cell of `roots[i]` goes to bytes `[10 i, 10 i + 10)`. -/
theorem wr_body_step (roots : Slice Std.I128) (cells : Slice Std.U8) (i : Std.Usize)
    (hr : roots.length ≤ 1024) (hc : cells.length = rootCellBytes * roots.length) (hi : i.val < roots.length) :
    preparation.write_roots_loop.body roots cells i ⦃ r => ∃ c1 i1, r = .cont (c1, i1) ∧
      i1.val = i.val + 1 ∧ c1.length = cells.length ∧
      bytesOf c1.val = (bytesOf cells.val).take (rootCellBytes * i.val) ++
        rootCell (roots.val[i.val]'(by simp only [Slice.length] at hi; omega)).val ++
        (bytesOf cells.val).drop (rootCellBytes * i.val + rootCellBytes) ⦄ := by
  unfold preparation.write_roots_loop.body
  simp only [ROOT_CELL_BYTES]
  rw [if_pos (by scalar_tac)]
  simp only [rootCellBytes] at hc ⊢
  step as ⟨at', hat'⟩
  step as ⟨i2, hi2⟩
  step as ⟨s, back, hsv, hsl0, hback⟩
  all_goals try scalar_tac
  step as ⟨x, hx⟩
  step with write_root_triple as ⟨s1, hs1⟩
  all_goals try (simp only [rootCellBytes]; scalar_tac)
  step as ⟨i4, hi4⟩
  have hsl : s.val.length = 10 := by
    have := hsl0; simp only [Slice.length] at this; rw [this, hi2]; omega
  have hs1l : s1.val.length = 10 := by
    have := congrArg List.length hs1
    simp only [bytesOf_length, List.length_append, rootCell_length, List.length_drop, hsl, rootCellBytes] at this
    omega
  refine ⟨_, _, rfl, hi4, ?_, ?_⟩
  · rw [hback]; simp
  · rw [hback, Slice.setSlice!_val, setSlice_eq _ _ _ (by rw [hs1l, hat']; simp only [Slice.length] at hc hi; omega),
      bytesOf_append, bytesOf_append, bytesOf_take, bytesOf_drop, hs1l, hs1, hx, hat']
    have : List.drop rootCellBytes (bytesOf s.val) = [] := by
      apply List.drop_eq_nil_of_le; rw [bytesOf_length, hsl]; rfl
    rw [this, List.append_nil]
    try rfl

theorem wr_body_done (roots : Slice Std.I128) (cells : Slice Std.U8) (i : Std.Usize)
    (hi : ¬ i.val < roots.length) :
    preparation.write_roots_loop.body roots cells i = ok (.done cells) := by
  unfold preparation.write_roots_loop.body
  rw [if_neg (by scalar_tac)]

theorem wr_loop_gen (roots : Slice Std.I128) (hr : roots.length ≤ 1024) :
    ∀ (k : ℕ) (i : Std.Usize) (c : Slice Std.U8),
    roots.length - i.val = k → i.val ≤ roots.length → c.length = rootCellBytes * roots.length →
    ∃ r, preparation.write_roots_loop roots c i = ok r ∧ r.length = c.length ∧
      bytesOf r.val = (bytesOf c.val).take (rootCellBytes * i.val) ++
        (roots.val.drop i.val).flatMap (fun x => rootCell x.val) := by
  intro k
  induction k with
  | zero =>
    intro i c hk hi hc
    have hin : i.val = roots.length := by omega
    refine ⟨c, ?_, rfl, ?_⟩
    · unfold preparation.write_roots_loop
      exact loop_done' (fun p => preparation.write_roots_loop.body roots p.1 p.2) _ _
        (wr_body_done roots c i (by omega))
    · have hd : roots.val.drop i.val = [] := List.drop_eq_nil_of_le (by simp only [Slice.length] at hin; omega)
      rw [hd, List.flatMap_nil, List.append_nil, hin, List.take_of_length_le (by rw [bytesOf_length]; exact le_of_eq hc)]
  | succ k ih =>
    intro i c hk hi hc
    have hlt : i.val < roots.length := by omega
    obtain ⟨cc, hcc, hcp⟩ := exists_ok_of_spec (wr_body_step roots c i hr hc hlt)
    obtain ⟨c1, i1, rfl, hi1, hl1, hb1⟩ := hcp
    obtain ⟨r, hr1, hrl, hrb⟩ := ih i1 c1 (by omega) (by omega) (by rw [hl1, hc])
    refine ⟨r, ?_, by rw [hrl, hl1], ?_⟩
    · unfold preparation.write_roots_loop at hr1 ⊢
      rw [loop_cont' (fun p => preparation.write_roots_loop.body roots p.1 p.2) _ _ hcc]
      exact hr1
    · have hrl' : roots.val.length = roots.length := rfl
      have hcl : (bytesOf c.val).length = rootCellBytes * roots.length := by rw [bytesOf_length]; exact hc
      have hA : ((bytesOf c.val).take (rootCellBytes * i.val) ++
          rootCell (roots.val[i.val]'(by omega)).val).length = rootCellBytes * i1.val := by
        simp only [List.length_append, List.length_take, rootCell_length, hi1, hcl]
        simp only [rootCellBytes] at *
        rw [Nat.min_eq_left (by nlinarith)]; ring
      rw [hrb, hb1, List.take_left' hA, List.drop_eq_getElem_cons (by omega : i.val < roots.val.length),
        List.flatMap_cons, hi1]
      simp only [List.append_assoc]

/-- `write_roots(roots, cells)`: the root cells of all words, ten bytes each. -/
theorem write_roots_spec (roots : Slice Std.I128) (cells : Slice Std.U8) (hr : roots.length ≤ 1024)
    (hc : cells.length = rootCellBytes * roots.length) :
    ∃ r, preparation.write_roots roots cells = ok r ∧ r.length = cells.length ∧
      bytesOf r.val = roots.val.flatMap (fun x => rootCell x.val) := by
  obtain ⟨r, h1, h2, h3⟩ := wr_loop_gen roots hr _ 0#usize cells rfl (by simp) hc
  refine ⟨r, h1, h2, ?_⟩
  rw [h3]; simp

end StorageAux

open StorageAux

end FalconQ64.Refine

namespace FalconQ64.Refine
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf keyQ readLeaf headerLayout hashOffset nodeOffset numNodes)
open StorageAux FalconQ64.Math.Storage

namespace StorageAux

theorem set_app_drop {α : Type _} (P L : List α) (k : ℕ) (a : α) (hP : P.length = k) (hk : k < L.length) :
    (P ++ L.drop k).set k a = (P ++ [a]) ++ L.drop (k + 1) := by
  subst hP
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.drop_eq_getElem_cons hk, List.set_cons_zero]
  simp

theorem set2_app_drop {α : Type _} (P L : List α) (k : ℕ) (a b : α) (hP : P.length = k)
    (hk : k + 1 < L.length) :
    ((P ++ L.drop k).set k a).set (k + 1) b = (P ++ [a, b]) ++ L.drop (k + 2) := by
  rw [set_app_drop P L k a hP (by omega),
    set_app_drop (P ++ [a]) L (k + 1) b (by simp [hP]) hk]
  simp

theorem take_succ_map {α β : Type _} (g : α → β) (l : List α) (j : ℕ) (hj : j < l.length) :
    (l.map g).take (j + 1) = (l.map g).take j ++ [g (l[j]'hj)] := by
  rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

theorem hCell_pair' (x : ℕ) : hCell x = [(hCell x)[0]!, (hCell x)[1]!] := by
  simp [hCell, leBytes, List.range_succ]

theorem hCell_get0 (x : ℕ) : (hCell x)[0]! = x % 256 := by
  simp [hCell, leBytes, List.range_succ]

theorem hCell_get1 (x : ℕ) : (hCell x)[1]! = x / 256 % 256 := by
  simp [hCell, leBytes, List.range_succ]

theorem hcastU8_twos (y : Std.I8) : (IScalar.hcast UScalarTy.U8 y).val = twos 8 y.val := by
  simp only [IScalar.hcast_val_eq, IScalarTy.I8_numBits_eq, UScalarTy.U8_numBits_eq]
  first | rfl | simp [twos]

/-- The loop of `write_public`: `h` in `[1, q]` (zero stored as `q`), two bytes per coefficient. -/
theorem wp_loop_triple (h : Slice Std.U16) (hh : h.length ≤ 1024) (pb0 : List ℕ)
    (hpb0 : pb0.length = 2 * h.length) :
    ∀ (pb : Slice Std.U8) (j : Std.Usize), j.val ≤ h.length →
      bytesOf pb.val = ((h.val.map (fun x => hStored x.val)).take j.val).flatMap hCell ++
        pb0.drop (2 * j.val) →
      preparation.write_public_loop h pb j ⦃ r =>
        bytesOf r.val = (h.val.map (fun x => hStored x.val)).flatMap hCell ∧ r.length = pb0.length ⦄ := by
  intro pb j hj hpb
  unfold preparation.write_public_loop
  apply loop.spec_decr_nat (fun st : Slice Std.U8 × Std.Usize => h.length - st.2.val)
    (fun st => st.2.val ≤ h.length ∧
      bytesOf st.1.val = ((h.val.map (fun x => hStored x.val)).take st.2.val).flatMap hCell ++
        pb0.drop (2 * st.2.val))
  · rintro ⟨p, k⟩ ⟨hk, hp⟩
    dsimp only at hk hp ⊢
    have lP : (((h.val.map (fun x => hStored x.val)).take k.val).flatMap hCell).length = 2 * k.val := by
      rw [length_flatMap_const _ hCell 2 (fun _ => leBytes_length _ _)]; simp
      simp only [Slice.length] at hk; omega
    have hpl : p.val.length = 2 * h.length := by
      have := congrArg List.length hp
      rw [bytesOf_length, List.length_append, lP, List.length_drop, hpb0] at this
      rw [this]; omega
    unfold preparation.write_public_loop.body
    by_cases hkn : k.val < h.length
    · rw [if_pos (by scalar_tac)]
      step as ⟨x, hx⟩
      simp only [lift, bind_ok]
      have hQ16 : (UScalar.cast UScalarTy.U16 Q).val = 12289 := by
        rw [UScalar.cast_val_eq]; simp [Q]
      have hb01 : (core.convert.num.FromU16Bool.from (decide (x = 0#u16))).val = if x.val = 0 then 1 else 0 := by
        by_cases h0 : x.val = 0
        · have : x = 0#u16 := UScalar.eq_of_val_eq (by simpa using h0)
          simp only [this, decide_true, h0, if_true]; rfl
        · have : ¬ x = 0#u16 := fun h => h0 (by rw [h]; rfl)
          simp only [this, decide_false, h0, if_false]; rfl
      have hxb : x.val < 2 ^ 16 := by have := x.hBounds; simpa using this
      step as ⟨i4, hi4⟩
      · rw [hQ16, hb01]; split <;> scalar_tac
      have hi4v : i4.val = if x.val = 0 then 12289 else 0 := by
        rw [hi4, hQ16, hb01]; split <;> simp
      step as ⟨res, hres⟩
      · rw [hi4v]; split_ifs with h0 <;> scalar_tac
      have hx1 : res.val = hStored x.val := by
        rw [hres, hi4v]; unfold hStored keyQ; split_ifs <;> omega
      have hrb : res.val < 2 ^ 16 := by have := res.hBounds; simpa using this
      step as ⟨i5, hi5⟩
      step as ⟨b1, hb1⟩
      step as ⟨i7, hi7, hi7'⟩
      step as ⟨i8, hi8⟩
      step as ⟨s, hs⟩
      step as ⟨k1, hk1⟩
      have hc0 : (UScalar.cast UScalarTy.U8 res).val = (hCell (hStored x.val))[0]! := by
        rw [hCell_get0, ← hx1, UScalar.cast_val_eq]; simp
      have hc1 : (UScalar.cast UScalarTy.U8 i7).val = (hCell (hStored x.val))[1]! := by
        rw [hCell_get1, ← hx1, UScalar.cast_val_eq, hi7]
        simp only [UScalarTy.U8_numBits_eq, U16.size, U16.numBits, Nat.shiftRight_eq_div_pow]
        norm_num
      have hxk : x = h.val[k.val]'(by simp only [Slice.length] at hkn; omega) := hx
      refine ⟨by omega, ?_, by omega⟩
      rw [hs, Slice.set_val_eq, hb1, Slice.set_val_eq]
      simp only [bytesOf, List.map_set] at hp ⊢
      rw [hp, hi8, hi5, hk1, set2_app_drop _ _ (2 * k.val) _ _ lP (by omega),
        take_succ_map _ _ _ (by simp only [Slice.length] at hkn; omega)]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← hxk, hCell_pair' (hStored x.val), ← hc0, ← hc1, show 2 * (k.val + 1) = 2 * k.val + 2 by ring]
    · rw [if_neg (by scalar_tac), WP.spec_ok]
      have hkn' : k.val = h.length := by omega
      refine ⟨?_, ?_⟩
      · rw [hp, hkn', List.drop_eq_nil_of_le (by omega), List.append_nil,
          List.take_of_length_le (by simp [Slice.length])]
      · simp only [Slice.length] at hpl ⊢; rw [hpl, hpb0]
  · exact ⟨hj, hpb⟩

end StorageAux

open StorageAux

/-- `write_public(public, bytes)`: the public key in `[1, q]` (zero stored as `q`), two bytes per
coefficient, little-endian. -/
theorem write_public_spec (h : Slice Std.U16) (bytes : Slice Std.U8) (hh : h.length ≤ 1024)
    (hb : bytes.length = 2 * h.length) :
    ∃ r, preparation.write_public h bytes = ok r ∧ r.length = bytes.length ∧
      bytesOf r.val = h.val.flatMap (fun x => hCell (hStored x.val)) := by
  have htr := wp_loop_triple h hh (bytesOf bytes.val) (by rw [bytesOf_length]; exact hb) bytes 0#usize
    (by simp) (by simp)
  obtain ⟨r, h1, h2, h3⟩ := exists_ok_of_spec htr
  refine ⟨r, h1, by rw [h3, bytesOf_length], ?_⟩
  rw [h2, List.flatMap_map]

/-- `clear_words(x, zero)`: every word set to `zero`. -/
@[step]
theorem clear_words_spec {T : Type} (c : core.marker.Copy T) (x : Slice T) (zero : T) :
    preparation.clear_words c x zero ⦃ r => r.val = List.replicate x.length zero ∧ r.length = x.length ⦄ := by
  unfold preparation.clear_words preparation.clear_words_loop
  apply loop.spec_decr_nat (fun st : Slice T × Std.Usize => x.length - st.2.val)
    (fun st => st.2.val ≤ x.length ∧ st.1.length = x.length ∧
      st.1.val = List.replicate st.2.val zero ++ x.val.drop st.2.val)
  · rintro ⟨y, i⟩ ⟨hi, hyl, hy⟩
    dsimp only at hi hyl hy ⊢
    unfold preparation.clear_words_loop.body
    by_cases hix : i.val < x.length
    · rw [if_pos (by scalar_tac)]
      step as ⟨y1, hy1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by rw [hy1, Slice.set_length]; exact hyl, ?_, by omega⟩
      rw [hy1, Slice.set_val_eq, hy, hi1, set_app_drop _ _ i.val _ (by simp) (by simp only [Slice.length] at hix; omega),
        List.replicate_succ']
      try simp
    · rw [if_neg (by scalar_tac), WP.spec_ok]
      have : i.val = x.length := by omega
      dsimp only
      rw [hy, this, List.drop_eq_nil_of_le (by simp [Slice.length]), List.append_nil]
      exact ⟨rfl, hyl⟩
  · exact ⟨by simp, rfl, by simp⟩

end FalconQ64.Refine