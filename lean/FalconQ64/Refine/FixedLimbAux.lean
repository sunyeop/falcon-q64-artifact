/-
Byte-level helper lemmas for `Refine/FixedLimb.lean`: little-endian decoding (`bytesOf`,
`StorageAux.*`), `read_root_spec` (10-byte root cell), `le96_spec` (12-byte slope word) and
`gamma_word_spec` (8-byte node cell, read as a signed 64-bit word and doubled).
The decoding lemmas are those of `Refine/Storage.lean`, stated again in the namespace
`FalconQ64.Refine.FixedLimbAux`, so that the signer-side word lemmas do not depend on the
key-expansion proofs (`FixedLimbAux.bytesOf l` is definitionally `l.map (·.val)`).
Rust: `signing/fixed.rs` (`word`, `le96`, `gamma_word`), `lib.rs` (`read_root`).
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.Storage
import FalconQ64.Math.Storage
import FalconQ64.Refine.Scalar

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FixedLimbAux
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf)

/-- The bytes of a slice, vector or array, as natural numbers. -/
def bytesOf (l : List Std.U8) : List ℕ := l.map (·.val)

namespace StorageAux

open FalconQ64.Math.Storage

theorem bytesOf_append (a b : List Std.U8) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  simp [bytesOf]

theorem bytesOf_take (a : List Std.U8) (k : ℕ) : bytesOf (a.take k) = (bytesOf a).take k := by
  simp [bytesOf, List.map_take]

theorem bytesOf_drop (a : List Std.U8) (k : ℕ) : bytesOf (a.drop k) = (bytesOf a).drop k := by
  simp [bytesOf, List.map_drop]

theorem bytesOf_length (a : List Std.U8) : (bytesOf a).length = a.length := by simp [bytesOf]

theorem bytesOf_slice (a : List Std.U8) (i j : ℕ) : bytesOf (List.slice i j a) = segment (bytesOf a) i (j - i) := by
  simp [List.slice, segment, bytesOf_take, bytesOf_drop]

theorem setSlice_eq {α : Type _} (s s' : List α) (i : ℕ) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  unfold List.setSlice!
  have : min s'.length (s.length - i) = s'.length := by omega
  simp only [this, List.take_of_length_le le_rfl]

theorem leValue_append (a b : List ℕ) : leValue (a ++ b) = leValue a + 256 ^ a.length * leValue b := by
  induction a with
  | nil => simp [leValue]
  | cons x a ih => simp only [List.cons_append, leValue, ih, List.length_cons, pow_succ]; ring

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

end FalconQ64.Refine.FixedLimbAux

namespace FalconQ64.Refine.FixedLimbAux
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf)

namespace StorageAux
open FalconQ64.Math.Storage

theorem u8_bytes (l : List Std.U8) : (l.map U8.bv).map BitVec.toNat = bytesOf l := by
  rw [List.map_map]; rfl

theorem bytesOf_lt (l : List Std.U8) : ∀ b ∈ bytesOf l, b < 256 := by
  intro b hb
  simp only [bytesOf, List.mem_map] at hb
  obtain ⟨x, _, rfl⟩ := hb
  have := x.hBounds
  simpa using this

theorem I128_size : I128.size = 2 ^ 128 := by simp [I128.size, I128.numBits]

theorem I128_val_of_toNat (x : Std.I128) (N : ℕ) (h : x.bv.toNat = N) (hN : N < 2 ^ 127) : x.val = N := by
  show x.bv.toInt = _
  rw [BitVec.toInt_eq_toNat_bmod, h, bmod_eq_signExtend 128 N (by norm_num) (by omega)]
  unfold signExtend
  rw [if_pos (by norm_num at hN ⊢; exact hN)]

theorem shift48 (N : ℕ) (hN : N < 2 ^ 80) :
    ((N : ℤ) * 2 ^ 48).bmod (2 ^ 128) / 2 ^ 48 = signExtend 80 N := by
  have h := bmod_eq_signExtend 128 (N * 2 ^ 48) (by norm_num) (by
    calc N * 2 ^ 48 < 2 ^ 80 * 2 ^ 48 := Nat.mul_lt_mul_of_pos_right hN (by positivity)
      _ = 2 ^ 128 := by norm_num)
  push_cast at h
  norm_num at h ⊢
  rw [h]
  unfold signExtend
  norm_num
  split_ifs <;> omega

theorem shift32 (N : ℕ) (hN : N < 2 ^ 96) :
    ((N : ℤ) * 2 ^ 32).bmod (2 ^ 128) / 2 ^ 32 = signExtend 96 N := by
  have h := bmod_eq_signExtend 128 (N * 2 ^ 32) (by norm_num) (by
    calc N * 2 ^ 32 < 2 ^ 96 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hN (by positivity)
      _ = 2 ^ 128 := by norm_num)
  push_cast at h
  norm_num at h ⊢
  rw [h]
  unfold signExtend
  norm_num
  split_ifs <;> omega

end StorageAux

open StorageAux FalconQ64.Math.Storage

theorem read_root_spec (cell : Slice Std.U8) (hc : rootCellBytes ≤ cell.length) :
    ∃ r, read_root cell = ok r ∧ r.val = readRoot (bytesOf cell.val) := by
  apply exists_ok_of_spec
  unfold read_root
  simp only [ROOT_CELL_BYTES]
  step*
  · simpa [rootCellBytes] using hc
  · have hs1 : s1.val = (cell.val).take 10 := by rw [s1_post]; simp [List.slice]
    have hl1 : s1.val.length = 10 := s1_post1
    have hbytes : (index_mut_back s2).val = s1.val ++ List.replicate 6 0#u8 := by
      rw [s_post2, s2_post, Array.repeat_val, setSlice_eq _ _ _ (by simp [hl1])]
      simp [hl1]
    have hN := leValue_take_lt (bytesOf cell.val) (bytesOf_lt _) 10
    have h2 : i2.bv.toNat = leValue ((bytesOf cell.val).take 10) := by
      rw [i2_post, BitVec.toNat_cast, fromLEBytes_toNat', u8_bytes, hbytes, bytesOf_append, leValue_append,
        hs1, bytesOf_take]
      simp [bytesOf, leValue]
    have hv2 := I128_val_of_toNat i2 _ h2 (lt_of_lt_of_le hN (by norm_num))
    have hu : unused.val = 48 := by
      rw [unused_post, i1_post, i_post]; simp [UScalar.cast_val_eq]
    rw [v_post, i3_post, hv2, hu, I128_size, Int.shiftLeft_eq, Int.shiftRight_eq_div_pow]
    unfold readRoot
    simp only [rootCellBytes]
    push_cast
    have key := shift48 _ (by simpa using hN)
    norm_num at key
    exact key

end FalconQ64.Refine.FixedLimbAux

namespace FalconQ64.Refine.FixedLimbAux
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf)
open StorageAux FalconQ64.Math.Storage

theorem sto_word_triple (a : Std.I128) :
    signing.fixed.word a ⦃ v => v.val = ((a.val * 2 ^ 32).bmod (2 ^ 128)) / 2 ^ 32 ⦄ := by
  unfold signing.fixed.word
  step*

attribute [local step] sto_word_triple

theorem le96_spec (a : Slice Std.U8) (ha : 12 ≤ a.length) :
    ∃ r, signing.fixed.le96 a = ok r ∧ r.val = signExtend 96 (leValue ((bytesOf a.val).take 12)) := by
  apply exists_ok_of_spec
  unfold signing.fixed.le96
  step*
  have hs1 : s1.val = (a.val).take 12 := by rw [s1_post]; simp [List.slice]
  have hl1 : s1.val.length = 12 := s1_post1
  have hbytes : (index_mut_back s2).val = s1.val ++ List.replicate 4 0#u8 := by
    rw [s_post2, s2_post, Array.repeat_val, setSlice_eq _ _ _ (by simp [hl1])]
    simp [hl1]
  have hN := leValue_take_lt (bytesOf a.val) (bytesOf_lt _) 12
  have h2 : i.bv.toNat = leValue ((bytesOf a.val).take 12) := by
    rw [i_post, BitVec.toNat_cast, fromLEBytes_toNat', u8_bytes, hbytes, bytesOf_append, leValue_append,
      hs1, bytesOf_take]
    simp [bytesOf, leValue]
  have hv2 := I128_val_of_toNat i _ h2 (lt_of_lt_of_le hN (by norm_num))
  rw [v_post, hv2]
  exact shift32 _ (by simpa using hN)

theorem sto_bmod128_small (y : ℤ) (h1 : -2 ^ 127 ≤ y) (h2 : y < 2 ^ 127) : y.bmod (2 ^ 128) = y := by
  rw [Int.bmod_def]
  norm_num at h1 h2 ⊢
  split_ifs <;> omega

theorem sto_I64_from_le_bytes_val (a : Std.Array Std.U8 8#usize) :
    (core.num.I64.from_le_bytes a).val = signExtend 64 (leValue (bytesOf a.val)) := by
  have hlen : (bytesOf a.val).length = 8 := by simp [bytesOf_length]
  have hN : leValue (bytesOf a.val) < 2 ^ 64 := by
    have := leValue_lt (bytesOf a.val) (bytesOf_lt _)
    rw [hlen] at this; simpa using this
  have h1 : (core.num.I64.from_le_bytes a).bv.toNat = leValue (bytesOf a.val) := by
    have e : (core.num.I64.from_le_bytes a).bv =
        (BitVec.fromLEBytes (List.map U8.bv a.val)).cast (by simp) := rfl
    rw [e, BitVec.toNat_cast, fromLEBytes_toNat', u8_bytes]
  have h2 : (core.num.I64.from_le_bytes a).val =
      ((core.num.I64.from_le_bytes a).bv.toNat : ℤ).bmod (2 ^ 64) :=
    BitVec.toInt_eq_toNat_bmod _
  rw [h2, h1]
  exact bmod_eq_signExtend 64 _ (by norm_num) hN

/-- Rust `gamma_word(gamma, i)`: the 8-byte cell `i` read as a signed 64-bit word and doubled
(`<< 1`), i.e. `Spec.Storage.nodeOnline true ∘ readNode true`. -/
theorem gamma_word_spec (gamma : Slice Std.U8) (i : Std.Usize)
    (hlen : 8 * (i.val + 1) ≤ gamma.length) :
    ∃ r, signing.fixed.gamma_word gamma i = ok r ∧
      r.val = nodeOnline true (readNode true (segment (bytesOf gamma.val) (8 * i.val) 8)) := by
  have hmaxg : gamma.length ≤ Usize.max := Slice.length_ineq gamma
  have hW : (WORD_BYTES : Std.Usize).val = 8 := by simp [WORD_BYTES]
  apply exists_ok_of_spec
  unfold signing.fixed.gamma_word
  simp only [lift]
  step*
  all_goals try (simp only [hW] at *; scalar_tac)
  · cases r with
    | Ok a => exact ⟨a, rfl⟩
    | Err e =>
      exfalso
      cases e
      have h8 : b.length = 8 := by rw [b_post1, i3_post, i1_post, i2_post, hW]; ring_nf; omega
      exact r_post h8
  · subst r_post
    simp only at *
    have hab : a.val = b.val := (‹a.val = b.val ∧ a.length = 8›).1
    have hseg : bytesOf b.val = segment (bytesOf gamma.val) (8 * i.val) 8 := by
      rw [b_post, bytesOf_slice, i1_post, i3_post, i2_post, hW]; congr 1; ring_nf; omega
    have hl8 : (segment (bytesOf gamma.val) (8 * i.val) 8).length = 8 := by
      rw [← hseg, bytesOf_length]
      change b.val.length = _ at b_post1
      rw [b_post1, i3_post, i1_post, i2_post, hW]; ring_nf; omega
    have hN : leValue (segment (bytesOf gamma.val) (8 * i.val) 8) < 2 ^ 64 := by
      have := leValue_lt (segment (bytesOf gamma.val) (8 * i.val) 8)
        (fun x hx => bytesOf_lt gamma.val x (mem_segment hx))
      rw [hl8] at this; simpa using this
    rw [v_post, core.convert.num.FromI128I64.from_val_eq, sto_I64_from_le_bytes_val, hab, hseg, I128_size,
      Int.shiftLeft_eq]
    have hr := signExtend_range 64 (by norm_num) _ hN
    rw [sto_bmod128_small _ (by norm_num at hr ⊢; omega) (by norm_num at hr ⊢; omega)]
    unfold nodeOnline readNode
    show _ = 2 * signExtend 64 (leValue (List.take 8 (segment (bytesOf gamma.val) (8 * i.val) 8)))
    rw [List.take_of_length_le (le_of_eq hl8)]
    ring

end FalconQ64.Refine.FixedLimbAux

namespace FalconQ64.Refine.FixedLimbAux
open falcon_scalar
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored twos ExpandedKey InRange leafCell nodeCell degreeOf)
open StorageAux FalconQ64.Math.Storage

namespace StorageAux

theorem try_from_ok {T : Type} (N : Std.Usize) (c : core.marker.Copy T) (s : Slice T) (h : s.length = N.val) :
    ∃ a : Std.Array T N, core.array.TryFromArrayCopySlice.try_from N c s = ok (.Ok a) ∧ a.val = s.val := by
  unfold core.array.TryFromArrayCopySlice.try_from
  rw [dif_pos h]
  exact ⟨_, rfl, Array.from_val _ _⟩

theorem U64_from_le_bytes_val (a : Std.Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = leValue (bytesOf a.val) := by
  have h1 : (core.num.U64.from_le_bytes a).val = (core.num.U64.from_le_bytes a).bv.toNat := rfl
  have e : (core.num.U64.from_le_bytes a).bv = (BitVec.fromLEBytes (List.map U8.bv a.val)).cast (by simp) := rfl
  rw [h1, e, BitVec.toNat_cast, fromLEBytes_toNat', u8_bytes]

end StorageAux

end FalconQ64.Refine.FixedLimbAux
