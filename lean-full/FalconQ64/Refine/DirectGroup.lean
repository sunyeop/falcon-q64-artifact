/-
The shared SamplerZAC block contains 128 twenty-bit prefixes and seven
64-bit reserve words. The proofs relate the extracted decoder, individual
draws, and pair draws to `Spec.DirectGroup`.

At slot zero, `LeafGroup::draw` reads 376 bytes and resets the reserve
counter. Later slots reuse the decoded block. The counter bounds identify
wrapping increments with natural-number addition. The last section proves
the behavior of boundary draws after the reserve runs out.
-/
import FalconQ64.Spec.DirectGroupCode
import FalconQ64.Refine.DirectGroupCommon

open Aeneas Aeneas.Std Result


namespace FalconQ64.Refine.DirectGroup
open falcon_scalar FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.DirectSigner (streamDelivers readerDelivers startsArray offsetByte descriptorWord
  CellsDecoded)

/-- The extracted byte count and pair mask fit in `usize`. -/
theorem block_constants :
    direct_group.PREFIX_BITS = 20#u32 ∧
    direct_group.BLOCK_BYTES = 376#usize ∧
    direct_group.BLOCK_DRAWS = 128#usize ∧
    direct_group.PREFIX_BYTES = ok 320#usize ∧
    direct_group.CELL_SHIFT = ok 6#u32 ∧
    direct_group.PREFIX_MASK = ok 1048575#u32 ∧
    direct_group.PAIR_MASK = ok 63#usize := by
  have hpb : direct_group.PREFIX_BYTES ⦃ x => x = 320#usize ⦄ := by
    unfold direct_group.PREFIX_BYTES direct_group.PREFIX_BITS direct_group.BLOCK_DRAWS
    simp only [lift, bind_ok]
    step*
  have hpr : direct_group.PREFIX_MASK ⦃ x => x = 1048575#u32 ⦄ := by
    unfold direct_group.PREFIX_MASK direct_group.PREFIX_BITS
    step*
  have hpm : direct_group.PAIR_MASK ⦃ x => x = 63#usize ⦄ := by
    unfold direct_group.PAIR_MASK direct_group.BLOCK_DRAWS
    step*
  obtain ⟨_, hbytes, rfl⟩ := FalconQ64.Refine.exists_ok_of_spec hpb
  obtain ⟨_, hpref, rfl⟩ := FalconQ64.Refine.exists_ok_of_spec hpr
  obtain ⟨_, hmask, rfl⟩ := FalconQ64.Refine.exists_ok_of_spec hpm
  refine ⟨?_, ?_, ?_, hbytes, ?_, hpref, hmask⟩
  · unfold direct_group.PREFIX_BITS; rfl
  · unfold direct_group.BLOCK_BYTES; rfl
  · unfold direct_group.BLOCK_DRAWS; rfl
  · unfold direct_group.CELL_SHIFT direct_group.PREFIX_BITS; rfl

/-- `direct_group::descriptor`: the cell descriptor of a 20-bit prefix. -/
theorem descriptor_triple (deg : FalconQ64.Spec.Degree) («prefix» : Std.U32) (hp : «prefix».val < 2 ^ 20) :
    direct_group.descriptor «prefix» (startsArray deg) ⦃ w => w.val = descriptorWord deg «prefix».val ⦄ := by
  exact descriptorAt_triple 6#u32 block_constants.2.2.2.2.1 (by simp) deg «prefix»
    (by change «prefix».val / 64 < 16384; omega)

/-! ### Bytes of the shared block -/

theorem ofArray_byte (a : Std.Array Std.U8 376#usize) (k : ℕ) (hk : k < 376) :
    (Block376.ofArray a).byte k = (a.val[k]'(by simp; omega)).val := by
  have hlen : a.val.length = 376 := by simp
  simp only [Block376.byte, hk, _root_.dite_true, Block376.ofArray, Block376.ofList]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem slice_map (a : Std.Array Std.U8 376#usize) (start len : ℕ) (h : start + len ≤ 376) :
    (a.val.slice start (start + len)).map (·.val) =
      (List.range len).map fun j => (Block376.ofArray a).byte (start + j) := by
  have hlen : a.val.length = 376 := by simp
  apply List.ext_getElem
  · simp [List.slice, hlen]; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ofArray_byte _ _ (by omega)]
    simp [List.slice]

theorem leValue_replicate_zero (k : ℕ) : FalconQ64.Spec.Storage.leValue (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, FalconQ64.Spec.Storage.leValue, ih]

theorem leValue_append_zeros (l : List ℕ) (k : ℕ) :
    FalconQ64.Spec.Storage.leValue (l ++ List.replicate k 0) = FalconQ64.Spec.Storage.leValue l := by
  induction l with
  | nil => exact leValue_replicate_zero k
  | cons b l ih => simp only [List.cons_append, FalconQ64.Spec.Storage.leValue, ih]

/-- After `k` pair slots, the first `2k` cells hold the decoded prefixes. -/
theorem decode_block_loop_spec (deg : FalconQ64.Spec.Degree) (bytes : Std.Array Std.U8 376#usize)
    (cells : Std.Array Std.U32 128#usize) (e : Std.Usize) (he : e.val = 64) :
    direct_group.decode_block_loop { start := 0#usize, «end» := e } bytes cells (startsArray deg)
      ⦃ r => CellsDecoded deg bytes r ⦄ := by
  unfold direct_group.decode_block_loop
  apply loop.spec_decr_nat (fun x => 64 - x.1.start.val)
    (fun x => x.1.end = e ∧ x.1.start.val ≤ 64 ∧
      ∀ k < 2 * x.1.start.val, (x.2.val.getD k 0#u32).val =
        descriptorWord deg (prefixOf (Block376.ofArray bytes) k))
  · rintro ⟨iter, cs⟩ ⟨hend, hst, hinv⟩
    simp only at hend hst hinv
    unfold direct_group.decode_block_loop.body
    step as ⟨x, iter', x_post, hend'⟩
    by_cases hlt : iter.start.val < 64
    · have hlt' : iter.start.val < iter.end.val := by rw [hend, he]; exact hlt
      simp only [hlt', ite_true] at x_post
      obtain ⟨rfl, hst'⟩ := x_post
      simp only [lift, bind_ok]
      step as ⟨at0, hat0⟩
      step*
      have hs2 : s2.val = bytes.val.slice at0.val (at0.val + 5) := by
        rw [s2_post, s1_post, Array.val_to_slice, i_post]
      have hs2len : s2.val.length = 5 := by
        rw [hs2]; simp [List.slice]; omega
      have hpair : (index_mut_back s2).val = s2.val ++ List.replicate 3 0#u8 := by
        rw [s_post2]; simp [List.setSlice!, Array.repeat_val, hs2len]
      generalize hpre : core.num.U64.from_le_bytes (index_mut_back s2) = prefixes
      have hP : prefixes.val = (Block376.ofArray bytes).prefixGroup iter.start.val := by
        rw [← hpre, from_le_bytes_val8, hpair, List.map_append, List.map_replicate]
        have h0 : ((0#u8 : Std.U8)).val = 0 := rfl
        rw [h0, leValue_append_zeros, hs2, slice_map _ _ _ (by omega)]
        simp only [Block376.prefixGroup, Block376.le, hat0, Nat.mod_eq_of_lt hlt]
      have hPl : prefixes.val < 2 ^ 40 := hP ▸ prefixGroup_lt _ _
      have hlo : (UScalar.cast .U32 (prefixes &&& 1048575#u64)).val = prefixes.val % 2 ^ 20 := by
        rw [UScalar.cast_val_eq, UScalar.val_and]
        have : (1048575#u64 : Std.U64).val = 2 ^ 20 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
        apply Nat.mod_eq_of_lt
        have := Nat.mod_lt prefixes.val (show 2 ^ 20 > 0 by norm_num)
        simp only [UScalarTy.U32_numBits_eq]; omega
      step with descriptor_triple deg (UScalar.cast .U32 (prefixes &&& 1048575#u64))
        (by rw [hlo]; exact Nat.mod_lt _ (by norm_num)) as ⟨w0, hw0⟩
      step as ⟨i4, hi4⟩
      step as ⟨cs1, hcs1⟩
      step as ⟨i5, hi5, _⟩
      have hi5v : i5.val = prefixes.val / 2 ^ 20 := by rw [hi5, Nat.shiftRight_eq_div_pow]
      have hhi : (UScalar.cast .U32 i5).val = prefixes.val / 2 ^ 20 := by
        rw [UScalar.cast_val_eq, hi5v]; apply Nat.mod_eq_of_lt
        simp only [UScalarTy.U32_numBits_eq]; omega
      step with descriptor_triple deg (UScalar.cast .U32 i5) (by rw [hhi]; omega) as ⟨w1, hw1⟩
      step as ⟨i8, hi8⟩
      step as ⟨cs2, hcs2⟩
      refine ⟨by rw [hend', hend], by omega, ?_, by omega⟩
      intro k hk
      rw [hst'] at hk
      have hcl : cs.length = 128 := by simp
      have hcl1 : cs1.length = 128 := by rw [hcs1]; simp
      rw [hcs2, array_set_getD _ _ _ _ _ (by rw [hcl1, hi8, hi4]; omega)]
      by_cases hk1 : k = i8.val
      · have e1 : prefixOf (Block376.ofArray bytes) (2 * iter.start.val + 1) =
            (Block376.ofArray bytes).prefixGroup iter.start.val / 2 ^ 20 := by
          rw [prefixOf, ite_eq_right (show ¬ ((2 * iter.start.val + 1) % 2 = 0) by omega),
            show (2 * iter.start.val + 1) / 2 = iter.start.val by omega]
        rw [ite_eq_left hk1, hw1, hhi, hP, hk1, hi8, hi4, e1]
      · rw [ite_eq_right hk1, hcs1, array_set_getD _ _ _ _ _ (by rw [hcl, hi4]; omega)]
        by_cases hk0 : k = i4.val
        · have e0 : prefixOf (Block376.ofArray bytes) (2 * iter.start.val) =
              (Block376.ofArray bytes).prefixGroup iter.start.val % 2 ^ 20 := by
            rw [prefixOf, ite_eq_left (show (2 * iter.start.val) % 2 = 0 by omega),
              show 2 * iter.start.val / 2 = iter.start.val by omega]
          rw [ite_eq_left hk0, hw0, hlo, hP, hk0, hi4, e0]
        · rw [ite_eq_right hk0]
          rw [hi8, hi4] at hk1
          rw [hi4] at hk0
          exact hinv k (by omega)
    · have hlt' : ¬ iter.start.val < iter.end.val := by rw [hend, he]; exact hlt
      simp only [hlt', ite_false] at x_post
      obtain ⟨rfl, hst'⟩ := x_post
      try simp only [WP.spec_ok]
      intro j hj
      have : iter.start.val = 64 := by omega
      exact hinv j (by rw [this]; exact hj)
  · refine ⟨rfl, by simp, ?_⟩
    intro k hk
    simp at hk

/-- Decode the block using the layout selected by `logn`. -/
theorem decode_block_triple (bytes : Std.Array Std.U8 376#usize) (logn : Std.Usize)
    (cells : Std.Array Std.U32 128#usize) (hlogn : logn.val = 9 ∨ logn.val = 10) :
    direct_group.decode_block bytes logn cells ⦃ r =>
      CellsDecoded (FalconQ64.Spec.Storage.degreeOf logn.val) bytes r ⦄ := by
  unfold direct_group.decode_block
  have hst : (if logn = 10#usize then ok direct_group.STARTS_1024 else ok direct_group.STARTS_512 :
      Result (Std.Array Std.U32 36#usize)) =
      ok (startsArray (FalconQ64.Spec.Storage.degreeOf logn.val)) := by
    rcases hlogn with h | h
    · have : logn ≠ 10#usize := by intro e; rw [e] at h; simp at h
      rw [ite_eq_right this]; simp [startsArray, FalconQ64.Spec.Storage.degreeOf, h]
    · have : logn = 10#usize := by scalar_tac
      rw [ite_eq_left this]; simp [startsArray, FalconQ64.Spec.Storage.degreeOf, h]
  rw [hst, bind_ok]
  rw [block_constants.2.2.1]
  step as ⟨i, hi⟩
  exact decode_block_loop_spec _ bytes cells i (by rw [hi])

/-- The shared endpoint is the specialization at 20 prefix bits. -/
theorem endpoint_spec (distance ss scale : Std.U64) :
    direct_group.endpoint distance ss scale ⦃ r =>
      r.1.val = (endpoint distance.val ss.val scale.val).1 ∧
      r.2.val = (endpoint distance.val ss.val scale.val).2 ⦄ := by
  exact endpointAt_spec 20#u32 block_constants.1 (by simp) distance ss scale

/-! ### `reserve` -/

/-- The loop of `direct_group::reserve`. -/
theorem reserve_loop_spec (bytes : Std.Array Std.U8 376#usize) (used : Std.U32) :
    direct_group.reserve_loop { start := 0#usize, «end» := 7#usize } bytes used core.num.U64.MAX
      ⦃ v => v.val = if used.val < 7 then (Block376.ofArray bytes).suffixWord used.val
        else 2 ^ 64 - 1 ⦄ := by
  unfold direct_group.reserve_loop
  apply loop.spec_decr_nat (fun x => 7 - x.1.start.val)
    (fun x => x.1.end = 7#usize ∧ x.1.start.val ≤ 7 ∧ x.2.val =
      if used.val < x.1.start.val then (Block376.ofArray bytes).suffixWord used.val else 2 ^ 64 - 1)
  · rintro ⟨iter, value⟩ ⟨hend, hst, hv⟩
    simp only at hend hst hv
    unfold direct_group.reserve_loop.body
    step as ⟨x, iter', x_post, hend'⟩
    by_cases hlt : iter.start.val < 7
    · have hlt' : iter.start.val < iter.end.val := by rw [hend]; simpa using hlt
      simp only [hlt', ite_true] at x_post
      obtain ⟨rfl, hst'⟩ := x_post
      have hpb := block_constants.2.2.2.1
      simp only [direct_group.select, core.hint.select_unpredictable, lift, bind_ok, hpb,
        Array.to_slice_mut]
      step*
      refine ⟨by rw [hend', hend], by omega, ?_, by omega⟩
      have hc : (UScalar.cast UScalarTy.U32 iter.start).val = iter.start.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by norm_num; omega)
      have ed : decide (used = UScalar.cast UScalarTy.U32 iter.start) =
          decide (used.val = iter.start.val) := by
        simp only [decide_eq_decide, ← hc]
        exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
      rw [ed, hst']
      by_cases heq : used.val = iter.start.val
      · have hlt2 : used.val < iter.start.val + 1 := by omega
        simp only [heq, decide_true, ite_true, Nat.lt_add_one]
        rw [from_le_bytes_val8, Array.from_slice_val _ _ (by rw [s2_post, s1_post, Array.val_to_slice, i3_post]; simp [List.slice]; omega),
          s2_post, s1_post, Array.val_to_slice, i3_post, slice_map _ _ _ (by omega)]
        simp only [Block376.suffixWord, Block376.le, prefixBytes, start_post, i1_post]
      · have hlt2 : (used.val < iter.start.val + 1) ↔ used.val < iter.start.val := by omega
        simp only [heq, decide_false, Bool.false_eq_true, ite_false, hlt2]
        exact hv
    · have hlt' : ¬ iter.start.val < iter.end.val := by rw [hend]; simpa using hlt
      simp only [hlt', ite_false] at x_post
      obtain ⟨rfl, hst'⟩ := x_post
      try simp only [WP.spec_ok]
      rw [hv]
      have : iter.start.val = 7 := by omega
      rw [this]
  · refine ⟨rfl, by simp, ?_⟩
    have : ¬ used.val < (0#usize : Std.Usize).val := by simp
    rw [ite_eq_right_iff.2 (fun h => absurd h this)]; rfl

/-- `direct_group::reserve` = `Spec.DirectGroup.reserve`. -/
theorem reserve_spec (bytes : Std.Array Std.U8 376#usize) (used : Std.U32) :
    direct_group.reserve bytes used ⦃ r => r.val = reserve (Block376.ofArray bytes) used.val ⦄ := by
  unfold direct_group.reserve
  obtain ⟨v, hv, hvv⟩ := FalconQ64.Refine.exists_ok_of_spec (reserve_loop_spec bytes used)
  rw [hv]; try simp only [WP.spec_ok]; rw [hvv]; rfl

/-! ### `draw_one` -/

/-- `oneCore` evaluated through its intermediate values. -/
theorem oneCore_of (deg : FalconQ64.Spec.Degree) (center «prefix» ss sc suffix flip d index radius near
    delta distance hi lo rel : ℕ) (hF : flip = center / 2 ^ 63)
    (hD : d = if flip ≠ 0 then (2 ^ 64 - center) % 2 ^ 64 else center)
    (hI : index = cellIndex deg «prefix») (hR : radius = 18 - index / 2) (hN : near = index % 2)
    (hDe : delta = d / 2 ^ 6)
    (hDi : distance = (radius * 2 ^ 58 + (if near ≠ 0 then (2 ^ 64 - delta) % 2 ^ 64 else delta)) % 2 ^ 64)
    (hH : hi = (endpoint distance ss sc).1) (hL : lo = (endpoint distance ss sc).2)
    (hRel : rel = cellRow deg «prefix») :
    oneCore deg center «prefix» ss sc suffix =
      ((flip : ℤ) + (1 - 2 * ((flip ^^^ (1 - near) : ℕ) : ℤ)) *
        ((if (decide (rel < hi) || (decide (rel = hi) && decide (suffix < lo))) then radius else 0 : ℕ) : ℤ),
       decide (rel = hi)) := by
  subst hF hD hI hR hN hDe hDi hH hL hRel
  rfl

/-- `draw_one` implements `Spec.DirectGroup.one` for a decoded prefix. -/
theorem draw_one_triple (deg : FalconQ64.Spec.Degree) (center : Std.U64) (cell : Std.U32)
    (ss scale : Std.U64) (bytes : Std.Array Std.U8 376#usize) (used : Std.U32) («prefix» : ℕ)
    (hp : «prefix» < 2 ^ 20) (hcell : cell.val = descriptorWord deg «prefix»)
    (hu : used.val + 1 < 2 ^ 32) :
    direct_group.draw_one center cell ss scale bytes used ⦃ r =>
      r.1.val = (one deg center.val «prefix» ss.val scale.val (Block376.ofArray bytes) used.val).1 ∧
      r.2.val = (one deg center.val «prefix» ss.val scale.val (Block376.ofArray bytes) used.val).2 ⦄ := by
  obtain ⟨hj36, hlo36, hhi36⟩ := Cert.DirectDecoder.cellIndex_spec deg _ hp
  have hrow : cellRow deg «prefix» < 2 ^ 20 := by unfold cellRow; omega
  have hob := FalconQ64.Spec.DirectSigner.offsetByte_lt _ hj36
  have hcellhi : cell.val / 2 ^ 24 = offsetByte (cellIndex deg «prefix») := by
    rw [hcell, descriptorWord]; omega
  have hcelllo : cell.val % 2 ^ 20 = cellRow deg «prefix» := by
    rw [hcell, descriptorWord]; omega
  have hsz : U64.size = 2 ^ 64 := by norm_num [U64.size, U64.numBits]
  unfold direct_group.draw_one
  rw [block_constants.2.2.2.2.2.1]
  simp only [bind_ok]
  step as ⟨flip, hflip, _⟩
  have hF : flip.val = center.val / 2 ^ 63 := by rw [hflip, Nat.shiftRight_eq_div_pow]
  have hcl : center.val < 2 ^ 64 := by scalar_tac
  have hF1 : flip.val ≤ 1 := by rw [hF]; omega
  step with lift_spec as ⟨i, hi⟩
  step with lift_spec as ⟨ix, hix⟩
  step with lift_spec as ⟨d, hd⟩
  have hD : d.val = if flip.val ≠ 0 then (2 ^ 64 - center.val) % 2 ^ 64 else center.val := by
    rw [hd, hix, hi]; exact mask_abs_val center flip hF1
  have hdl : d.val ≤ 2 ^ 63 := by rw [hD, hF]; split_ifs <;> omega
  step as ⟨i1, hi1, _⟩
  have hi1v : i1.val = offsetByte (cellIndex deg «prefix») := by
    rw [hi1, Nat.shiftRight_eq_div_pow, hcellhi]
  step with lift_spec as ⟨i2, hi2⟩
  have hi2v : i2.val = offsetByte (cellIndex deg «prefix») := by rw [hi2, fromU64U32_val, hi1v]
  step as ⟨i3, hi3, _⟩
  have hi3v : i3.val = offsetByte (cellIndex deg «prefix») * 2 ^ 58 % 2 ^ 64 := by
    rw [hi3, Nat.shiftLeft_eq, hsz, hi2v]
  step as ⟨i4, hi4, _⟩
  have hi4v : i4.val = d.val / 2 ^ 6 := by rw [hi4, Nat.shiftRight_eq_div_pow]
  step with lift_spec as ⟨signed, hsg⟩
  have hsgv : signed.val = (offsetByte (cellIndex deg «prefix») * 2 ^ 58 % 2 ^ 64 +
      (2 ^ 64 - d.val / 2 ^ 6)) % 2 ^ 64 := by
    rw [hsg, core.num.U64.wrapping_sub_val_eq, hi3v, hi4v]
    have : UScalar.size UScalarTy.U64 = 2 ^ 64 := by norm_num [U64.size, U64.numBits]
    rw [this]
  step as ⟨i5, hi5, _⟩
  have hi5v : i5.val = signed.val / 2 ^ 63 := by rw [hi5, Nat.shiftRight_eq_div_pow]
  have hi5l : i5.val ≤ 1 := by
    have : signed.val < 2 ^ 64 := by scalar_tac
    rw [hi5v]; omega
  step with lift_spec as ⟨neg, hneg⟩
  step with lift_spec as ⟨i6, hi6⟩
  step with lift_spec as ⟨distance, hdist⟩
  have hdistv : distance.val = ((18 - cellIndex deg «prefix» / 2) * 2 ^ 58 +
      (if cellIndex deg «prefix» % 2 ≠ 0 then (2 ^ 64 - d.val / 2 ^ 6) % 2 ^ 64 else d.val / 2 ^ 6)) %
        2 ^ 64 := by
    rw [← distance_eq _ _ hj36 (by omega), ← hsgv, hdist, hi6, hneg,
      mask_abs_sub_val signed i5 hi5l, hi5v]
  step with endpoint_spec as ⟨hiw, low, hhiw, hlow⟩
  step with lift_spec as ⟨i7, hi7⟩
  step with lift_spec as ⟨rel, hrel⟩
  have hrelv : rel.val = cellRow deg «prefix» := by
    rw [hrel, fromU64U32_val, hi7, UScalar.val_and]
    have : (1048575#u32 : Std.U32).val = 2 ^ 20 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod, hcelllo]
  step with reserve_spec as ⟨suffix, hsuf⟩
  step with lift_spec as ⟨i8, hi8⟩
  step with lift_spec as ⟨used1, hused1⟩
  step with uses_neighbor_spec as ⟨take, htake⟩
  step with lift_spec as ⟨i9, hi9⟩
  have hi9v : i9.val = offsetByte (cellIndex deg «prefix») ^^^ 128 := by
    rw [hi9, UScalar.val_xor, hi1v]; rfl
  have hx := offsetByte_xor _ hj36
  step with lift_spec as ⟨i10, hi10⟩
  have hi10v : i10.val = ((offsetByte (cellIndex deg «prefix») ^^^ 128 : ℕ) : ℤ) := by
    rw [hi10, u32_hcast_small _ (by rw [hi9v, hx]; split_ifs <;> omega), hi9v]
  have hi10b : 110 ≤ i10.val ∧ i10.val ≤ 146 := by
    rw [hi10v, hx]; split_ifs <;> omega
  step as ⟨offset, hoff⟩
  have hoffv : offset.val = if cellIndex deg «prefix» % 2 = 1 then ((18 - cellIndex deg «prefix» / 2 : ℕ) : ℤ)
      else -((18 - cellIndex deg «prefix» / 2 : ℕ) : ℤ) := by
    rw [hoff, hi10v, hx]; split_ifs <;> omega
  have hoffb : -18 ≤ offset.val ∧ offset.val ≤ 18 := by rw [hoffv]; split_ifs <;> omega
  step with lift_spec as ⟨i11, hi11⟩
  have hi11v : i11.val = if take then 1 else 0 := by rw [hi11, fromI32Bool_val]
  have hi11b : 0 ≤ i11.val ∧ i11.val ≤ 1 := by rw [hi11v]; split_ifs <;> omega
  step as ⟨i12, hi12⟩
  have hi12m : i12.val = 0 ∨ i12.val = -1 := by rw [hi12, hi11v]; split_ifs <;> simp
  step with lift_spec as ⟨chosen, hch⟩
  have hchv : chosen.val = if take then offset.val else 0 := by
    rw [hch, i32_and_val _ _ hi12m, hi12, hi11v]; cases take <;> simp
  have hchb : -18 ≤ chosen.val ∧ chosen.val ≤ 18 := by rw [hchv]; split_ifs <;> omega
  step with lift_spec as ⟨f, hf⟩
  have hfv : f.val = (flip.val : ℤ) := by rw [hf, u64_hcast_small _ (by omega)]
  have hfb : 0 ≤ f.val ∧ f.val ≤ 1 := by rw [hfv]; omega
  step as ⟨i13, hi13⟩
  have hi13m : i13.val = 0 ∨ i13.val = -1 := by rw [hi13, hfv]; omega
  step with lift_spec as ⟨i14, hi14⟩
  have hi14v : i14.val = if flip.val = 0 then chosen.val else -chosen.val - 1 := by
    rw [hi14, i32_xor_val _ _ hi13m, hi13, hfv]
    by_cases h0 : flip.val = 0
    · simp [h0]
    · simp [h0]
  have hi14b : -19 ≤ i14.val ∧ i14.val ≤ 18 := by rw [hi14v]; split_ifs <;> omega
  step as ⟨i15, hi15⟩
  step as ⟨i16, hi16⟩
  -- the specification side
  have key := oneCore_of deg center.val «prefix» ss.val scale.val (reserve (Block376.ofArray bytes) used.val)
    flip.val d.val (cellIndex deg «prefix») (18 - cellIndex deg «prefix» / 2) (cellIndex deg «prefix» % 2)
    (d.val / 2 ^ 6) distance.val hiw.val low.val rel.val hF (by rw [hD, hF]) rfl rfl rfl rfl
    hdistv hhiw hlow hrelv
  have elt : decide (rel < hiw) = decide (rel.val < hiw.val) := decide_eq_decide.2 (UScalar.lt_equiv _ _)
  have eeq : decide (rel = hiw) = decide (rel.val = hiw.val) :=
    decide_eq_decide.2 ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  have elt2 : decide (suffix < low) = decide (suffix.val < low.val) :=
    decide_eq_decide.2 (UScalar.lt_equiv _ _)
  have htk : take = (decide (rel.val < hiw.val) || (decide (rel.val = hiw.val) &&
      decide (reserve (Block376.ofArray bytes) used.val < low.val))) := by
    rw [htake, elt, eeq, elt2, hsuf]
  simp only [one]
  rw [key, ← htk]
  constructor
  · rw [hi16, hi15, hi14v, hchv, hoffv, hfv]
    have hxor : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → ((a ^^^ b : ℕ) : ℤ) = if a = b then 0 else 1 := by
      intro a b ha hb
      interval_cases a <;> interval_cases b <;> rfl
    rw [hxor _ _ hF1 (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (cellIndex deg «prefix») with hn | hn <;>
      rcases (show flip.val = 0 ∨ flip.val = 1 by omega) with h0 | h0 <;>
      cases take <;> simp [hn, h0]
  · rw [hused1, core.num.U32.wrapping_add_val_eq, hi8, fromU32Bool_val, eeq]
    have hs32 : UScalar.size UScalarTy.U32 = 2 ^ 32 := by norm_num [U32.size, U32.numBits]
    rw [hs32]
    split_ifs <;> omega

/-! ### `draw_pair` -/

/-- `draw_pair` implements `Spec.DirectGroup.pair` on decoded cells. -/
theorem draw_pair_triple (deg : FalconQ64.Spec.Degree) (width : Std.U64)
    (centers : Std.Array Std.U64 2#usize) (slot : Std.Usize) (bytes : Std.Array Std.U8 376#usize)
    (cells : Std.Array Std.U32 128#usize) (used : Std.U32) (hcells : CellsDecoded deg bytes cells)
    (hu : used.val + 2 < 2 ^ 32) :
    direct_group.draw_pair width centers slot bytes cells used ⦃ r =>
      (r.1.val.getD 0 0#i32).val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block376.ofArray bytes) used.val).1.1 ∧
      (r.1.val.getD 1 0#i32).val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block376.ofArray bytes) used.val).1.2 ∧
      r.2.val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block376.ofArray bytes) used.val).2 ⦄ := by
  unfold direct_group.draw_pair
  rw [block_constants.2.2.2.2.2.2, bind_ok]
  step with lift_spec as ⟨i, hi⟩
  have hiv : i.val = slot.val % 64 := by
    rw [hi, UScalar.val_and]
    have : (63#usize : Std.Usize).val = 2 ^ 6 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  step as ⟨at0, hat0⟩
  step with high_product_spec as ⟨i1, hi1⟩
  step with high_product_spec as ⟨ss, hss⟩
  step with high_product_spec as ⟨sc, hsc⟩
  have hcl : cells.val.length = 128 := by simp
  step as ⟨c0, hc0⟩
  step as ⟨cl0, hcl0⟩
  have hidx0 : at0.val = 2 * (slot.val % 64) := by rw [hat0, hiv]; ring
  have hcl0v : cl0.val = descriptorWord deg (prefixOf (Block376.ofArray bytes) (2 * (slot.val % 64))) := by
    rw [hcl0, ← List.getD_eq_getElem cells.val 0#u32 (by omega), hidx0]
    exact hcells _ (by unfold positions; omega)
  step with draw_one_triple deg c0 cl0 ss sc bytes used _ (prefixOf_lt _ _) hcl0v (by omega)
    as ⟨first, used1, hf1, hu1⟩
  have hu1' : used1.val ≤ used.val + 1 := by rw [hu1]; exact (one_used _ _ _ _ _ _ _).2
  step as ⟨c1, hc1⟩
  step as ⟨i5, hi5⟩
  step as ⟨cl1, hcl1⟩
  have hcl1v : cl1.val = descriptorWord deg (prefixOf (Block376.ofArray bytes) (2 * (slot.val % 64) + 1)) := by
    have hidx1 : i5.val = 2 * (slot.val % 64) + 1 := by rw [hi5, hidx0]
    rw [hcl1, ← List.getD_eq_getElem cells.val 0#u32 (by omega), hidx1]
    exact hcells _ (by unfold positions; omega)
  step with draw_one_triple deg c1 cl1 ss sc bytes used1 _ (prefixOf_lt _ _) hcl1v (by omega)
    as ⟨second, used2, hs1, hu2⟩
  have hc0' : centers.val.getD 0 0#u64 = c0 := by rw [hc0, List.getD_eq_getElem _ _ (by simp)]
  have hc1' : centers.val.getD 1 0#u64 = c1 := by rw [hc1, List.getD_eq_getElem _ _ (by simp)]
  rw [hc0', hc1']
  dsimp only [pair, scaledSquareOf, scaleOf, squareConst, scaleConst]
  rw [← hi1, ← hss, ← hsc, ← hu1, ← hf1, ← hs1, ← hu2]
  simp [Array.make]

/-! ### `LeafGroup::draw` -/

/-- `LeafGroup::draw` implements `groupDraw` and preserves the degree.
It reads and decodes 376 fresh bytes at slot zero. -/
theorem leafgroup_draw_triple (g : signing.LeafGroup) (width : Std.U64)
    (centers : Std.Array Std.U64 2#usize) (slot : Std.Usize) (rng : shake.Shake256Reader)
    (tape : List ℕ) (hlogn : g.logn.val = 9 ∨ g.logn.val = 10)
    (hS : streamDelivers rng tape) (h0 : slot.val = 0 → blockBytes ≤ tape.length)
    (hn : slot.val ≠ 0 → g.used.val + 2 < 2 ^ 32 ∧
      CellsDecoded (FalconQ64.Spec.Storage.degreeOf g.logn.val) g.bytes g.cells) :
    signing.LeafGroup.draw g width centers slot rng ⦃ r =>
      (r.1.val.getD 0 0#i32).val = (groupDraw (FalconQ64.Spec.Storage.degreeOf g.logn.val)
        (Block376.ofArray g.bytes) g.used.val (Block376.ofList (tape.take blockBytes)) width.val
        (centers.val.getD 0 0#u64).val (centers.val.getD 1 0#u64).val slot.val).1.1 ∧
      (r.1.val.getD 1 0#i32).val = (groupDraw (FalconQ64.Spec.Storage.degreeOf g.logn.val)
        (Block376.ofArray g.bytes) g.used.val (Block376.ofList (tape.take blockBytes)) width.val
        (centers.val.getD 0 0#u64).val (centers.val.getD 1 0#u64).val slot.val).1.2 ∧
      Block376.ofArray r.2.1.bytes = (groupDraw (FalconQ64.Spec.Storage.degreeOf g.logn.val)
        (Block376.ofArray g.bytes) g.used.val (Block376.ofList (tape.take blockBytes)) width.val
        (centers.val.getD 0 0#u64).val (centers.val.getD 1 0#u64).val slot.val).2.1 ∧
      r.2.1.used.val = (groupDraw (FalconQ64.Spec.Storage.degreeOf g.logn.val)
        (Block376.ofArray g.bytes) g.used.val (Block376.ofList (tape.take blockBytes)) width.val
        (centers.val.getD 0 0#u64).val (centers.val.getD 1 0#u64).val slot.val).2.2 ∧
      r.2.1.logn = g.logn ∧
      CellsDecoded (FalconQ64.Spec.Storage.degreeOf g.logn.val) r.2.1.bytes r.2.1.cells ∧
      streamDelivers r.2.2 (if slot.val = 0 then tape.drop blockBytes else tape) ⦄ := by
  unfold signing.LeafGroup.draw
  by_cases hs : slot.val = 0
  · have hs' : slot = 0#usize := by scalar_tac
    have h376 : (Array.to_slice g.bytes).length = blockBytes := by
      simp [Array.to_slice, blockBytes]
    have hlen : (Array.to_slice g.bytes).length ≤ tape.length := by
      rw [h376]; exact h0 hs
    obtain ⟨rng2, s1, hread, hl, hv, hd⟩ :=
      FalconQ64.Spec.DirectSigner.streamDelivers_read hS _ hlen
    rw [h376] at hl hv hd
    simp only [hs', ite_true, lift, bind_ok, Array.to_slice_mut]
    have hr : shake.Shake256Reader.read rng (Array.to_slice g.bytes) ⦃ r => r = (rng2, s1) ⦄ := by
      rw [hread]; simp
    step with hr as ⟨r2, hr2⟩
    subst hr2
    have hav : (Array.from_slice g.bytes s1).val = s1.val :=
      Array.from_slice_val _ _ (by rw [← Slice.length, hl]; rfl)
    have hb : Block376.ofArray (Array.from_slice g.bytes s1) = Block376.ofList (tape.take blockBytes) := by
      simp only [Block376.ofArray, hav]
      simpa [FalconQ64.Spec.DirectSigner.bytesOf] using congrArg Block376.ofList hv
    step with decode_block_triple (Array.from_slice g.bytes s1) g.logn g.cells hlogn as ⟨cs, hcs⟩
    step with draw_pair_triple _ width centers 0#usize (Array.from_slice g.bytes s1) cs 0#u32 hcs (by simp)
      as ⟨out, u, h1, h2, h3⟩
    rw [hb] at h1 h2 h3
    have hz : (0#usize : Std.Usize).val = 0 := rfl
    refine ⟨?_, ?_, ?_, ?_, hcs, hd⟩ <;> simp only [groupDraw, hz, ite_true] <;>
      first | exact h1 | exact h2 | exact hb | exact h3
  · have hs' : ¬ slot = 0#usize := by intro e; apply hs; rw [e]; rfl
    simp only [hs', ite_false, bind_ok]
    obtain ⟨hu, hc⟩ := hn hs
    step with draw_pair_triple _ width centers slot g.bytes g.cells g.used hc hu as ⟨out, u, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_, hc, by rw [ite_eq_right_iff.mpr (fun h => absurd h hs)]; exact hS⟩ <;> simp only [groupDraw, hs, ite_false] <;>
      first | exact h1 | exact h2 | exact h3

/-! ### The statements of `Spec/DirectGroupCode.lean` -/

/-- Decode a 20-bit prefix for either degree. -/
theorem descriptor_spec_holds : FalconQ64.Spec.DirectSigner.descriptor_spec := by
  intro deg «prefix» hp
  exact FalconQ64.Refine.exists_ok_of_spec (descriptor_triple deg «prefix» hp)

/-- Write a descriptor for each of the 128 prefixes. -/
theorem decode_block_spec_holds : FalconQ64.Spec.DirectSigner.decode_block_spec := by
  intro bytes logn cells hlogn
  exact FalconQ64.Refine.exists_ok_of_spec (decode_block_triple bytes logn cells hlogn)

/-- The sampled offset and updated counter agree with `Spec.DirectGroup.one`. -/
theorem draw_one_spec_holds : FalconQ64.Spec.DirectSigner.draw_one_spec := by
  intro deg center cell ss scale bytes used «prefix» hp hc hu
  obtain ⟨⟨z, u⟩, h, h1, h2⟩ :=
    FalconQ64.Refine.exists_ok_of_spec (draw_one_triple deg center cell ss scale bytes used «prefix» hp hc hu)
  exact ⟨z, u, h, h1, h2⟩

/-- Both offsets and the updated counter agree with `Spec.DirectGroup.pair`. -/
theorem draw_pair_spec_holds : FalconQ64.Spec.DirectSigner.draw_pair_spec := by
  intro deg width centers slot bytes cells used hc hu
  obtain ⟨⟨out, u⟩, h, h1, h2, h3⟩ :=
    FalconQ64.Refine.exists_ok_of_spec (draw_pair_triple deg width centers slot bytes cells used hc hu)
  exact ⟨out, u, h, h1, h2, h3⟩

/-- At slot zero the reader supplies a fresh block and the reserve counter
resets. Later slots reuse the block and its descriptors. -/
theorem leafgroup_draw_spec_holds : FalconQ64.Spec.DirectSigner.leafgroup_draw_spec := by
  intro g width centers slot rng tape hlogn hS h0 hn
  obtain ⟨⟨out, g', rng'⟩, h, h1, h2, h3, h4, h5, h6, h7⟩ :=
    FalconQ64.Refine.exists_ok_of_spec (leafgroup_draw_triple g width centers slot rng tape hlogn hS h0 hn)
  exact ⟨out, g', rng', h, h1, h2, h3, h4, h5, h6, h7⟩

/-! ### Exhaustion, including an all-ones low cutoff -/

/-- Once seven words have been used, `reserve` returns the all-ones sentinel. -/
theorem reserve_exhausted (bytes : Std.Array Std.U8 376#usize) (used : Std.U32)
    (he : 7 ≤ used.val) : direct_group.reserve bytes used = ok core.num.U64.MAX := by
  obtain ⟨v, hv, hval⟩ := FalconQ64.Refine.exists_ok_of_spec (reserve_spec bytes used)
  have hmax : v = core.num.U64.MAX := by
    apply UScalar.eq_of_val_eq
    rw [hval, reserve, ite_eq_right (show ¬ used.val < suffixCount from Nat.not_lt.mpr he)]
    rfl
  rw [hv, hmax]

/-- For fixed draw parameters and prefix, the request flag is independent of the reserve word. -/
theorem request_independent (deg : FalconQ64.Spec.Degree) (c p ss sc u v : ℕ) :
    (oneCore deg c p ss sc u).2 = (oneCore deg c p ss sc v).2 := rfl

/-- Strict comparison at the cutoff guarantees that the sentinel never moves a
boundary prefix away from the nearest integer. -/
theorem exhausted_boundary_value (deg : FalconQ64.Spec.Degree) (c p ss sc : ℕ)
    (h : (oneCore deg c p ss sc reserveSentinel).2 = true) :
    (oneCore deg c p ss sc reserveSentinel).1 = ((c / 2 ^ 63 : ℕ) : ℤ) := by
  have noMove (d : ℕ) (hrow : cellRow deg p = (endpoint d ss sc).1) :
      (decide (cellRow deg p < (endpoint d ss sc).1) ||
        (decide (cellRow deg p = (endpoint d ss sc).1) &&
         decide (reserveSentinel < (endpoint d ss sc).2))) = false := by
    have hlo := endpointAt_lo_lt 20 d ss sc
    rw [endpointAt_shared] at hlo
    have le : ¬ reserveSentinel < (endpoint d ss sc).2 := by unfold reserveSentinel; omega
    simp [hrow, le]
  simp only [oneCore, decide_eq_true_eq] at h
  simp only [oneCore]
  rw [noMove _ h]
  simp

/-- The extracted `draw_one` continues counting boundary prefixes after the
last word. Every such draw returns the nearest integer. -/
theorem draw_one_exhausted (deg : FalconQ64.Spec.Degree) (c : Std.U64) (cell : Std.U32)
    (ss sc : Std.U64) (bytes : Std.Array Std.U8 376#usize) (used : Std.U32) (p : ℕ)
    (hp : p < 2 ^ 20) (hcell : cell.val = descriptorWord deg p)
    (he : 7 ≤ used.val) (hu : used.val + 1 < 2 ^ 32)
    (h : (oneCore deg c.val p ss.val sc.val reserveSentinel).2 = true) :
    ∃ z u, direct_group.draw_one c cell ss sc bytes used = ok (z, u) ∧
      z.val = ((c.val / 2 ^ 63 : ℕ) : ℤ) ∧ u.val = used.val + 1 := by
  obtain ⟨z, u, hz, hv, hu'⟩ := draw_one_spec_holds deg c cell ss sc bytes used p hp hcell hu
  have hr : reserve (Block376.ofArray bytes) used.val = reserveSentinel := by
    unfold reserve
    rw [ite_eq_right (show ¬ used.val < suffixCount from Nat.not_lt.mpr he)]
  simp only [one, hr, exhausted_boundary_value _ _ _ _ _ h, h, ite_true] at hv hu'
  exact ⟨z, u, hz, hv, hu'⟩

end FalconQ64.Refine.DirectGroup
