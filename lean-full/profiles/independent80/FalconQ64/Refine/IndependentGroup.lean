/-
Deterministic refinement of direct_group.rs and LeafGroup::draw compiled with
the independent80 feature. The descriptor and endpoint proofs specialize the
common arithmetic to 16-bit prefixes. The decoder, low-word indexing, pair
outputs and reader update are proved here against the 640-byte extraction.
-/
import FalconQ64.Spec.IndependentCode
import FalconQ64.Refine.DirectGroupCommon

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentGroup

open falcon_scalar FalconQ64.Spec.IndependentGroup
open FalconQ64.Refine.DirectGroup
open FalconQ64.Spec.DirectGroup (starts scaledSquareOf scaleOf squareConst scaleConst)
open FalconQ64.Spec.DirectSigner (streamDelivers startsArray offsetByte)
open FalconQ64.Spec.IndependentSigner (descriptorWord CellsDecoded)

theorem block_constants :
    direct_group.PREFIX_BITS = 16#u32 ∧
    direct_group.BLOCK_BYTES = 640#usize ∧
    direct_group.BLOCK_DRAWS = 64#usize ∧
    direct_group.PREFIX_BYTES = ok 128#usize ∧
    direct_group.CELL_SHIFT = ok 2#u32 ∧
    direct_group.PREFIX_MASK = ok 65535#u32 ∧
    direct_group.PAIR_MASK = ok 31#usize := by
  have hpb : direct_group.PREFIX_BYTES ⦃ x => x = 128#usize ⦄ := by
    unfold direct_group.PREFIX_BYTES direct_group.BLOCK_DRAWS direct_group.PREFIX_BITS
    simp only [lift, bind_ok]
    step*
  have hpm : direct_group.PAIR_MASK ⦃ x => x = 31#usize ⦄ := by
    unfold direct_group.PAIR_MASK direct_group.BLOCK_DRAWS
    step*
  obtain ⟨_, hpb', rfl⟩ := FalconQ64.Refine.exists_ok_of_spec hpb
  obtain ⟨_, hpm', rfl⟩ := FalconQ64.Refine.exists_ok_of_spec hpm
  refine ⟨?_, ?_, ?_, hpb', ?_, ?_, hpm'⟩
  · unfold direct_group.PREFIX_BITS; rfl
  · unfold direct_group.BLOCK_BYTES; rfl
  · unfold direct_group.BLOCK_DRAWS; rfl
  · unfold direct_group.CELL_SHIFT direct_group.PREFIX_BITS; rfl
  · have hmask : direct_group.PREFIX_MASK ⦃ x => x = 65535#u32 ⦄ := by
      unfold direct_group.PREFIX_MASK direct_group.PREFIX_BITS
      step*
    obtain ⟨_, hmask', rfl⟩ := FalconQ64.Refine.exists_ok_of_spec hmask
    exact hmask'

theorem descriptor_triple (deg : FalconQ64.Spec.Degree) (p : Std.U32) (hp : p.val < 2 ^ 16) :
    direct_group.descriptor p (startsArray deg) ⦃ w => w.val = descriptorWord deg p.val ⦄ := by
  unfold descriptorWord cellRow cellIndex
  rw [Cert.DirectDecoder.cellIndex_eq, show p.val * 16 / 64 = p.val / 4 by omega]
  exact descriptorAt_triple 2#u32 block_constants.2.2.2.2.1 (by simp) deg p
    (by change p.val / 4 < 16384; omega)

theorem endpoint_spec (distance ss scale : Std.U64) :
    direct_group.endpoint distance ss scale ⦃ r =>
      r.1.val = (endpoint distance.val ss.val scale.val).1 ∧
      r.2.val = (endpoint distance.val ss.val scale.val).2 ⦄ :=
  endpointAt_spec 16#u32 block_constants.1 (by simp) distance ss scale

/-! ### Decoding -/

theorem ofArray_byte (a : Std.Array Std.U8 640#usize) (k : ℕ) (hk : k < 640) :
    (Block640.ofArray a).byte k = (a.val[k]'(by simp; omega)).val := by
  have hlen : a.val.length = 640 := by simp
  simp only [Block640.byte, hk, _root_.dite_true, Block640.ofArray, Block640.ofList]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem slice_map (a : Std.Array Std.U8 640#usize) (start len : ℕ) (h : start + len ≤ 640) :
    (a.val.slice start (start + len)).map (·.val) =
      (List.range len).map fun j => (Block640.ofArray a).byte (start + j) := by
  have hlen : a.val.length = 640 := by simp
  apply List.ext_getElem
  · simp [List.slice, hlen]; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ofArray_byte _ _ (by omega)]
    simp [List.slice]

theorem from_le_bytes_val2 (w : Std.Array Std.U8 2#usize) :
    (core.num.U16.from_le_bytes w).val = FalconQ64.Spec.Storage.leValue (w.val.map (·.val)) := by
  simp only [core.num.U16.from_le_bytes, UScalar.val, BitVec.toNat_cast, fromLEBytes_toNat, leVal_map]

theorem fromU32U16_val (x : Std.U16) : (core.convert.num.FromU32U16.from x).val = x.val :=
  core.convert.num.FromU32U16.from_val_eq x

theorem prefix_of_array (bytes : Std.Array Std.U8 640#usize) (i : ℕ) (hi : i < 64) :
    prefixOf (Block640.ofArray bytes) i =
    (core.num.U16.from_le_bytes (Std.Array.make 2#usize
     [bytes.val[2 * i]'(by simp; omega), bytes.val[2 * i + 1]'(by simp; omega)])).val := by
  rw [from_le_bytes_val2]
  have e : List.range 2 = [0, 1] := rfl
  simp only [prefixOf, Block640.le, e, List.map_cons, List.map_nil, Nat.add_zero]
  rw [ofArray_byte _ _ (by omega), ofArray_byte _ _ (by omega)]
  rfl

/-- The loop overwrites all 64 descriptors even for arbitrary initial cells.
The invariant covers exactly the positions already visited. -/
theorem decode_block_loop_spec (deg : FalconQ64.Spec.Degree) (bytes : Std.Array Std.U8 640#usize)
    (cells : Std.Array Std.U32 64#usize) (e : Std.Usize) (he : e.val = 64) :
    direct_group.decode_block_loop { start := 0#usize, «end» := e } bytes cells (startsArray deg)
      ⦃ r => CellsDecoded deg bytes r ⦄ := by
  unfold direct_group.decode_block_loop
  apply loop.spec_decr_nat (fun x => 64 - x.1.start.val)
    (fun x => x.1.end = e ∧ x.1.start.val ≤ 64 ∧
      ∀ k < x.1.start.val, (x.2.val.getD k 0#u32).val =
        descriptorWord deg (prefixOf (Block640.ofArray bytes) k))
  · rintro ⟨iter, cs⟩ ⟨hend, hst, hinv⟩
    simp only at hend hst hinv
    unfold direct_group.decode_block_loop.body
    step as ⟨x, iter', x_post, hend'⟩
    by_cases hlt : iter.start.val < 64
    · have hlt' : iter.start.val < iter.end.val := by rw [hend, he]; exact hlt
      simp only [hlt', ite_true] at x_post
      obtain ⟨rfl, hst'⟩ := x_post
      simp only [lift, bind_ok]
      step as ⟨i1, hi1⟩
      step as ⟨b0, hb0⟩
      step as ⟨i3, hi3⟩
      step as ⟨b1, hb1⟩
      let p := core.convert.num.FromU32U16.from
        (core.num.U16.from_le_bytes (Std.Array.make 2#usize [b0, b1]))
      have hp : p.val = prefixOf (Block640.ofArray bytes) iter.start.val := by
        unfold p
        rw [fromU32U16_val, prefix_of_array bytes _ hlt]
        simp only [hb0, hb1, hi3, hi1]
      step with descriptor_triple deg p (by rw [hp]; exact prefixOf_lt _ _) as ⟨w, hw⟩
      step as ⟨cs', hcs'⟩
      refine ⟨by rw [hend', hend], by omega, ?_, by omega⟩
      intro k hk
      rw [hst'] at hk
      have hcl : cs.length = 64 := by simp
      rw [hcs', array_set_getD _ _ _ _ _ (by rw [hcl]; omega)]
      by_cases heq : k = iter.start.val
      · rw [ite_eq_left heq, heq, hw, hp]
      · rw [ite_eq_right heq]
        exact hinv k (by omega)
    · have hlt' : ¬ iter.start.val < iter.end.val := by rw [hend, he]; exact hlt
      simp only [hlt', ite_false] at x_post
      obtain ⟨rfl, _⟩ := x_post
      try simp only [WP.spec_ok]
      intro j hj
      exact hinv j (by unfold positions at hj; omega)
  · refine ⟨rfl, by simp, ?_⟩
    intro k hk
    simp at hk

theorem decode_block_triple (bytes : Std.Array Std.U8 640#usize) (logn : Std.Usize)
    (cells : Std.Array Std.U32 64#usize) (hlogn : logn.val = 9 ∨ logn.val = 10) :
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
  exact decode_block_loop_spec _ bytes cells _ (by rw [block_constants.2.2.1]; rfl)

/-! ### Reading the low word -/

/-- All 64 public indices read the eight bytes allocated to that index, in
little-endian order. This theorem includes the slice bounds and length check. -/
theorem low_word_triple (bytes : Std.Array Std.U8 640#usize) (index : Std.Usize)
    (hi : index.val < positions) :
    direct_group.low_word bytes index ⦃ w => w.val = lowWord (Block640.ofArray bytes) index.val ⦄ := by
  unfold positions at hi
  unfold direct_group.low_word
  simp only [block_constants.2.2.2.1, lift, bind_ok, Array.to_slice_mut]
  step as ⟨i, hi'⟩
  step as ⟨start, hstart⟩
  step as ⟨last, hlast⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  rw [from_le_bytes_val8, Array.from_slice_val _ _
    (by rw [hs2, hs1, Array.val_to_slice, hlast]; simp [List.slice]; omega),
    hs2, hs1, Array.val_to_slice, hlast, slice_map _ _ _ (by omega)]
  simp only [lowWord, Block640.le, prefixBytes, hstart, hi']

/-! ### A single independent draw -/

theorem oneCore_of (deg : FalconQ64.Spec.Degree) (center «prefix» ss sc suffix flip d index radius near
    delta distance hi lo rel : ℕ) (hF : flip = center / 2 ^ 63)
    (hD : d = if flip ≠ 0 then (2 ^ 64 - center) % 2 ^ 64 else center)
    (hI : index = cellIndex deg «prefix») (hR : radius = 18 - index / 2) (hN : near = index % 2)
    (hDe : delta = d / 2 ^ 6)
    (hDi : distance = (radius * 2 ^ 58 + (if near ≠ 0 then (2 ^ 64 - delta) % 2 ^ 64 else delta)) % 2 ^ 64)
    (hH : hi = (endpoint distance ss sc).1) (hL : lo = (endpoint distance ss sc).2)
    (hRel : rel = cellRow deg «prefix») :
    oneCore deg center «prefix» ss sc suffix =
      (flip : ℤ) + (1 - 2 * ((flip ^^^ (1 - near) : ℕ) : ℤ)) *
        ((if (decide (rel < hi) || (decide (rel = hi) && decide (suffix < lo))) then radius else 0 : ℕ) : ℤ) := by
  subst hF hD hI hR hN hDe hDi hH hL hRel
  rfl

/-- The draw compares its own low word to the full low cutoff. -/
theorem draw_one_triple (deg : FalconQ64.Spec.Degree) (center : Std.U64) (cell : Std.U32)
    (ss scale : Std.U64) (bytes : Std.Array Std.U8 640#usize) (index : Std.Usize) («prefix» : ℕ)
    (hp : «prefix» < 2 ^ 16) (hcell : cell.val = descriptorWord deg «prefix»)
    (hiIdx : index.val < positions) :
    direct_group.draw_one center cell ss scale bytes index ⦃ r =>
      r.val = one deg center.val «prefix» ss.val scale.val (Block640.ofArray bytes) index.val ⦄ := by
  have hj36 : cellIndex deg «prefix» < 36 :=
    (Cert.DirectDecoder.cellIndex_spec deg («prefix» * 16) (by omega)).1
  have hrow : cellRow deg «prefix» < 2 ^ 16 := by unfold cellRow; omega
  have hob := FalconQ64.Spec.DirectSigner.offsetByte_lt _ hj36
  have hcellhi : cell.val / 2 ^ 24 = offsetByte (cellIndex deg «prefix») := by
    rw [hcell, descriptorWord]; omega
  have hcelllo : cell.val % 2 ^ 16 = cellRow deg «prefix» := by
    rw [hcell, descriptorWord]; omega
  have hsz : U64.size = 2 ^ 64 := by norm_num [U64.size, U64.numBits]
  unfold direct_group.draw_one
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
  rw [block_constants.2.2.2.2.2.1, bind_ok]
  step with lift_spec as ⟨i7, hi7⟩
  step with lift_spec as ⟨rel, hrel⟩
  have hrelv : rel.val = cellRow deg «prefix» := by
    rw [hrel, fromU64U32_val, hi7, UScalar.val_and]
    have : (65535#u32 : Std.U32).val = 2 ^ 16 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod, hcelllo]
  step with low_word_triple bytes index hiIdx as ⟨suffix, hsuf⟩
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
  have key := oneCore_of deg center.val «prefix» ss.val scale.val (lowWord (Block640.ofArray bytes) index.val)
    flip.val d.val (cellIndex deg «prefix») (18 - cellIndex deg «prefix» / 2) (cellIndex deg «prefix» % 2)
    (d.val / 2 ^ 6) distance.val hiw.val low.val rel.val hF (by rw [hD, hF]) rfl rfl rfl rfl
    hdistv hhiw hlow hrelv
  have elt : decide (rel < hiw) = decide (rel.val < hiw.val) := decide_eq_decide.2 (UScalar.lt_equiv _ _)
  have eeq : decide (rel = hiw) = decide (rel.val = hiw.val) :=
    decide_eq_decide.2 ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  have elt2 : decide (suffix < low) = decide (suffix.val < low.val) :=
    decide_eq_decide.2 (UScalar.lt_equiv _ _)
  have htk : take = (decide (rel.val < hiw.val) || (decide (rel.val = hiw.val) &&
      decide (lowWord (Block640.ofArray bytes) index.val < low.val))) := by
    rw [htake, elt, eeq, elt2, hsuf]
  simp only [one]
  rw [key, ← htk]
  rw [hi16, hi15, hi14v, hchv, hoffv, hfv]
  have hxor : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → ((a ^^^ b : ℕ) : ℤ) = if a = b then 0 else 1 := by
    intro a b ha hb
    interval_cases a <;> interval_cases b <;> rfl
  rw [hxor _ _ hF1 (by omega)]
  rcases Nat.mod_two_eq_zero_or_one (cellIndex deg «prefix») with hn | hn <;>
    rcases (show flip.val = 0 ∨ flip.val = 1 by omega) with h0 | h0 <;>
    cases take <;> simp [hn, h0]

/-! ### Drawing a pair -/

theorem draw_pair_triple (deg : FalconQ64.Spec.Degree) (width : Std.U64)
    (centers : Std.Array Std.U64 2#usize) (slot : Std.Usize) (bytes : Std.Array Std.U8 640#usize)
    (cells : Std.Array Std.U32 64#usize) (hcells : CellsDecoded deg bytes cells) :
    direct_group.draw_pair width centers slot bytes cells ⦃ r =>
      (r.val.getD 0 0#i32).val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block640.ofArray bytes)).1 ∧
      (r.val.getD 1 0#i32).val = (pair deg width.val (centers.val.getD 0 0#u64).val
        (centers.val.getD 1 0#u64).val slot.val (Block640.ofArray bytes)).2 ⦄ := by
  unfold direct_group.draw_pair
  rw [block_constants.2.2.2.2.2.2, bind_ok]
  step with lift_spec as ⟨i, hi⟩
  have hiv : i.val = slot.val % 32 := by
    rw [hi, UScalar.val_and]
    have : (31#usize : Std.Usize).val = 2 ^ 5 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  step as ⟨at0, hat0⟩
  step with high_product_spec as ⟨i1, hi1⟩
  step with high_product_spec as ⟨ss, hss⟩
  step with high_product_spec as ⟨sc, hsc⟩
  have hcl : cells.val.length = 64 := by simp
  step as ⟨c0, hc0⟩
  step as ⟨cl0, hcl0⟩
  have hidx0 : at0.val = 2 * (slot.val % 32) := by rw [hat0, hiv]; ring
  have hcl0v : cl0.val = descriptorWord deg (prefixOf (Block640.ofArray bytes) (2 * (slot.val % 32))) := by
    rw [hcl0, ← List.getD_eq_getElem cells.val 0#u32 (by omega), hidx0]
    exact hcells _ (by unfold positions; omega)
  step with draw_one_triple deg c0 cl0 ss sc bytes at0 _ (prefixOf_lt _ _) hcl0v
    (by unfold positions; omega) as ⟨first, hf1⟩
  step as ⟨c1, hc1⟩
  step as ⟨i5, hi5⟩
  step as ⟨cl1, hcl1⟩
  have hidx1 : i5.val = 2 * (slot.val % 32) + 1 := by rw [hi5, hidx0]
  have hcl1v : cl1.val = descriptorWord deg (prefixOf (Block640.ofArray bytes) (2 * (slot.val % 32) + 1)) := by
    rw [hcl1, ← List.getD_eq_getElem cells.val 0#u32 (by omega), hidx1]
    exact hcells _ (by unfold positions; omega)
  step with draw_one_triple deg c1 cl1 ss sc bytes i5 _ (prefixOf_lt _ _) hcl1v
    (by unfold positions; omega) as ⟨second, hs1⟩
  have hc0' : centers.val.getD 0 0#u64 = c0 := by rw [hc0, List.getD_eq_getElem _ _ (by simp)]
  have hc1' : centers.val.getD 1 0#u64 = c1 := by rw [hc1, List.getD_eq_getElem _ _ (by simp)]
  rw [hc0', hc1']
  dsimp only [pair, scaledSquareOf, scaleOf, squareConst, scaleConst]
  rw [hidx0] at hf1
  rw [hidx1] at hs1
  rw [← hi1, ← hss, ← hsc, ← hf1, ← hs1]
  simp [Array.make]

/-! ### Reading a block and preserving the reader invariant -/

theorem leafgroup_draw_triple (g : signing.LeafGroup) (width : Std.U64)
    (centers : Std.Array Std.U64 2#usize) (slot : Std.Usize) (rng : shake.Shake256Reader)
    (tape : List ℕ) (hlogn : g.logn.val = 9 ∨ g.logn.val = 10)
    (hS : streamDelivers rng tape) (h0 : slot.val = 0 → blockBytes ≤ tape.length)
    (hn : slot.val ≠ 0 → CellsDecoded (FalconQ64.Spec.Storage.degreeOf g.logn.val) g.bytes g.cells) :
    signing.LeafGroup.draw g width centers slot rng ⦃ r =>
      (r.1.val.getD 0 0#i32).val = (groupDraw (FalconQ64.Spec.Storage.degreeOf g.logn.val)
        (Block640.ofArray g.bytes) (Block640.ofList (tape.take blockBytes)) width.val
        (centers.val.getD 0 0#u64).val (centers.val.getD 1 0#u64).val slot.val).1.1 ∧
      (r.1.val.getD 1 0#i32).val = (groupDraw (FalconQ64.Spec.Storage.degreeOf g.logn.val)
        (Block640.ofArray g.bytes) (Block640.ofList (tape.take blockBytes)) width.val
        (centers.val.getD 0 0#u64).val (centers.val.getD 1 0#u64).val slot.val).1.2 ∧
      Block640.ofArray r.2.1.bytes = (groupDraw (FalconQ64.Spec.Storage.degreeOf g.logn.val)
        (Block640.ofArray g.bytes) (Block640.ofList (tape.take blockBytes)) width.val
        (centers.val.getD 0 0#u64).val (centers.val.getD 1 0#u64).val slot.val).2 ∧
      r.2.1.logn = g.logn ∧
      CellsDecoded (FalconQ64.Spec.Storage.degreeOf g.logn.val) r.2.1.bytes r.2.1.cells ∧
      streamDelivers r.2.2 (if slot.val = 0 then tape.drop blockBytes else tape) ⦄ := by
  unfold signing.LeafGroup.draw
  by_cases hs : slot.val = 0
  · have hs' : slot = 0#usize := by scalar_tac
    have h640 : (Array.to_slice g.bytes).length = blockBytes := by
      simp [Array.to_slice, blockBytes]
    have hlen : (Array.to_slice g.bytes).length ≤ tape.length := by
      rw [h640]; exact h0 hs
    obtain ⟨rng2, s1, hread, hl, hv, hd⟩ :=
      FalconQ64.Spec.DirectSigner.streamDelivers_read hS _ hlen
    rw [h640] at hl hv hd
    simp only [hs', ite_true, lift, bind_ok, Array.to_slice_mut]
    have hr : shake.Shake256Reader.read rng (Array.to_slice g.bytes) ⦃ r => r = (rng2, s1) ⦄ := by
      rw [hread]; simp
    step with hr as ⟨r2, hr2⟩
    subst hr2
    have hav : (Array.from_slice g.bytes s1).val = s1.val :=
      Array.from_slice_val _ _ (by rw [← Slice.length, hl]; rfl)
    have hb : Block640.ofArray (Array.from_slice g.bytes s1) = Block640.ofList (tape.take blockBytes) := by
      simp only [Block640.ofArray, hav]
      simpa [FalconQ64.Spec.DirectSigner.bytesOf] using congrArg Block640.ofList hv
    step with decode_block_triple (Array.from_slice g.bytes s1) g.logn g.cells hlogn as ⟨cs, hcs⟩
    step with draw_pair_triple _ width centers 0#usize (Array.from_slice g.bytes s1) cs hcs
      as ⟨out, h1, h2⟩
    rw [hb] at h1 h2
    have hz : (0#usize : Std.Usize).val = 0 := rfl
    refine ⟨?_, ?_, ?_, hcs, hd⟩ <;> simp only [groupDraw, hz, ite_true] <;>
      first | exact h1 | exact h2 | exact hb
  · have hs' : ¬ slot = 0#usize := by intro e; apply hs; rw [e]; rfl
    simp only [hs', ite_false, bind_ok]
    have hc := hn hs
    step with draw_pair_triple _ width centers slot g.bytes g.cells hc as ⟨out, h1, h2⟩
    refine ⟨?_, ?_, ?_, hc, by rw [ite_eq_right_iff.mpr (fun h => absurd h hs)]; exact hS⟩ <;> simp only [groupDraw, hs, ite_false] <;>
      first | exact h1 | exact h2

/-! ### Refinement statements -/

theorem descriptor_spec_holds : FalconQ64.Spec.IndependentSigner.descriptor_spec := by
  intro deg p hp
  exact FalconQ64.Refine.exists_ok_of_spec (descriptor_triple deg p hp)

theorem decode_block_spec_holds : FalconQ64.Spec.IndependentSigner.decode_block_spec := by
  intro bytes logn cells hlogn
  exact FalconQ64.Refine.exists_ok_of_spec (decode_block_triple bytes logn cells hlogn)

theorem low_word_spec_holds : FalconQ64.Spec.IndependentSigner.low_word_spec := by
  intro bytes index hi
  exact FalconQ64.Refine.exists_ok_of_spec (low_word_triple bytes index hi)

theorem draw_one_spec_holds : FalconQ64.Spec.IndependentSigner.draw_one_spec := by
  intro deg center cell ss scale bytes index p hp hc hi
  exact FalconQ64.Refine.exists_ok_of_spec
    (draw_one_triple deg center cell ss scale bytes index p hp hc hi)

theorem draw_pair_spec_holds : FalconQ64.Spec.IndependentSigner.draw_pair_spec := by
  intro deg width centers slot bytes cells hc
  exact FalconQ64.Refine.exists_ok_of_spec (draw_pair_triple deg width centers slot bytes cells hc)

theorem leafgroup_draw_spec_holds : FalconQ64.Spec.IndependentSigner.leafgroup_draw_spec := by
  intro g width centers slot rng tape hlogn hS h0 hn
  obtain ⟨⟨out, g', rng'⟩, h, h1, h2, h3, h4, h5, h6⟩ :=
    FalconQ64.Refine.exists_ok_of_spec (leafgroup_draw_triple g width centers slot rng tape hlogn hS h0 hn)
  exact ⟨out, g', rng', h, h1, h2, h3, h4, h5, h6⟩

end FalconQ64.Refine.IndependentGroup
