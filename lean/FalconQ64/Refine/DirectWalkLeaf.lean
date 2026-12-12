/-
One leaf of the signer (`signing/mod.rs::leaf`) against two steps of the grouped direct leaf oracle
`Spec.DirectSigner.directDraw` of the key's degree.

* `leaf_center_spec`: `leaf_mu(value, residue, zero)` is `Spec.Fixed.leafMu` (the center
  word), its low 64 bits and `checked_integer` of its integer part (integer times the range bit, the
  `invalid` flag), for a centred residue `|residue| ≤ 6144`.
* `directDraw_two`: two consecutive oracle draws at a leaf are ONE `LeafGroup::draw` at the pair
  slot `ps` (`count mod 128 = 2 ps`): the block is read from the pseudorandom stream at `ps = 0` and only there, the first
  draw uses the low 20 bits of prefix group `ps`, the second the high 20 bits, the counter runs on.
* `leaf_tail`: the part of `leaf` after the slot computation (draw, integer writes, the returned
  words `from_parts(c, −o)`): a bad center gives the integer part 0 in the written coordinate, but
  the draw, the feedback and the reader progress happen as for a good one; the group keeps
  its degree and the decoded cells of its block.
* `leaf_spec`: the whole leaf against `driveTree (Spec.Fixed.fixedArith S et) … 0` with the oracle
  `directDraw (Storage.degreeOf et.logn) et.leaves`.

The walk state `WalkState` (`z`, reader, leaf group, cursor, tree side, range flag) is passed by
mutable reference; the extracted functions return the new state together with a backward function
for its borrowed fields. `BackOK` says that this function hands back the `z`, reader and group it
is given; every backward function of the traversal has this property, so the final contents of
`z` are the fields of the returned state.

The draw `LeafGroup::draw` enters through the statement `Spec.DirectSigner.leafgroup_draw_spec`
(an explicit hypothesis `hD`, proved in `Refine/DirectGroup.lean` and supplied in
`Refine/DirectWalkInst.lean`).
-/
import FalconQ64.Refine.DirectWalkAux

open Aeneas Aeneas.Std Result

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace FalconQ64.Refine.DirectWalkLeaf
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner
open FalconQ64.Refine.FixedLimb (twVal twAt)
open FalconQ64.Spec.Storage (ExpandedKey InRange)

/-! ### Interfaces of the walk refinement -/

/-- Some visit of `vs` failed the integer-part check of the code (`checked_integer` of the
machine center word). -/
def mbad (vs : List (Visit ℤ)) : Bool := vs.any fun v => (Spec.Fixed.leafInteger v.center).2

/-- `z'` is `z` with the visited coordinates overwritten by the machine integers `leafZ`
(the checked integer part plus the offset, cast to `i16`). -/
def ZAfter (z z' : Slice Std.I16) (vs : List (Visit ℤ)) (zs : List ℤ) : Prop :=
  z'.length = z.length ∧
  (∀ i < vs.length, (z'.val.getD (vs.getD i ⟨0, 0, 0⟩).coord 0#i16).val =
    Spec.Fixed.leafZ (vs.getD i ⟨0, 0, 0⟩).center (zs.getD i 0 - (vs.getD i ⟨0, 0, 0⟩).center / 2 ^ 64)) ∧
  ∀ j < z.length, (∀ v ∈ vs, v.coord ≠ j) → z'.val.getD j 0#i16 = z.val.getD j 0#i16

/-- The code's leaf group and reader against the oracle state: the reader delivers the unread
stream; the group holds the degree `logn`; inside a block (draw counter not a multiple of 128) the
group holds the oracle's block, its decoded cells and the counter, and the counter is at most the
number of draws of the block so far. -/
def GroupRel (logn : ℕ) (g : signing.LeafGroup) (rng : shake.Shake256Reader) (s : DirectState) : Prop :=
  streamDelivers rng s.stream ∧ g.logn.val = logn ∧
  (s.count % positions ≠ 0 → Block376.ofArray g.bytes = s.block ∧ g.used.val = s.used ∧
    s.used ≤ s.count % positions ∧ CellsDecoded (Storage.degreeOf logn) g.bytes g.cells)

/-- A backward function of the walk state hands back the `z`, reader and group it is given. -/
def BackOK (back : signing.WalkState → signing.WalkState) : Prop :=
  ∀ x, (back x).z = x.z ∧ (back x).stream = x.stream ∧ (back x).group = x.group

theorem BackOK.z {back : signing.WalkState → signing.WalkState} (h : BackOK back) (x : signing.WalkState) :
    (back x).z = x.z := (h x).1

theorem BackOK.stream {back : signing.WalkState → signing.WalkState} (h : BackOK back) (x : signing.WalkState) :
    (back x).stream = x.stream := (h x).2.1

theorem BackOK.group {back : signing.WalkState → signing.WalkState} (h : BackOK back) (x : signing.WalkState) :
    (back x).group = x.group := (h x).2.2

/-! ### `leaf_mu` -/

/-- Rust `leaf_mu(value, residue, zero)` for a centred residue `|residue| ≤ 6144`:
`c = mu_word(value, residue, zero)` (the stored residue word, plus `value` unless `zero`), the
checked integer part and the flag of `checked_integer` of its integer part, and its fraction. -/
theorem leaf_center_spec (value : signing.fixed.TreeWord) (residue : Std.I16) (ZI : Bool)
    (hres : |residue.val| ≤ 6144) :
    ∃ i c b, signing.leaf_mu value residue ZI = ok (i, c, b) ∧
      i.val = (Spec.Fixed.leafInteger (Spec.Fixed.leafMu ZI (twVal value) residue.val)).1 ∧
      c.val = ((Spec.Fixed.leafMu ZI (twVal value) residue.val) % 2 ^ 64).toNat ∧
      b = (Spec.Fixed.leafInteger (Spec.Fixed.leafMu ZI (twVal value) residue.val)).2 := by
  obtain ⟨w, hw, hwv⟩ := FixedLimb.center_word_spec value residue ZI hres
  obtain ⟨r, hr, hr1, hr2⟩ := FixedLimb.checked_integer_spec w.int
  have hint : Int.bmod (twVal w / 2 ^ 64) (2 ^ 32) = w.int.val := by
    rw [FixedLimb.twVal_int]
    have := FixedLimb.i32_bounds w.int
    apply Int.bmod_eq_of_le <;> norm_num <;> omega
  refine ⟨r.1, w.frac, r.2, ?_, ?_, ?_, ?_⟩
  · unfold signing.leaf_mu
    rw [hw, Std.bind_ok, show signing.fixed.parts w = ok (w.frac, w.int) from rfl, Std.bind_ok]
    show Std.bind (signing.center.checked_integer w.int)
      (fun x => match x with | (integer, invalid) => ok (integer, w.frac, invalid)) = _
    rw [hr, Std.bind_ok]
  · rw [hr1, ← hwv]; unfold Spec.Fixed.leafInteger; rw [hint]
  · rw [← hwv, FixedLimb.twVal_frac]; simp
  · rw [hr2, ← hwv]; unfold Spec.Fixed.leafInteger; rw [hint]

/-! ### Two oracle draws are one group draw -/

theorem groupDraw_out (deg : Degree) (b : Block376) (u : ℕ) (f : Block376) (w c0 c1 slot : ℕ)
    (h0 : c0 < 2 ^ 64) (h1 : c1 < 2 ^ 64) :
    (-18 ≤ (groupDraw deg b u f w c0 c1 slot).1.1 ∧ (groupDraw deg b u f w c0 c1 slot).1.1 ≤ 19) ∧
    (-18 ≤ (groupDraw deg b u f w c0 c1 slot).1.2 ∧ (groupDraw deg b u f w c0 c1 slot).1.2 ≤ 19) := by
  simp only [groupDraw, pair, one]
  exact ⟨oneCore_out_mem _ _ _ _ _ _ h0, oneCore_out_mem _ _ _ _ _ _ h1⟩

theorem one_one_used (deg : Degree) (c0 p0 a0 b0 c1 p1 a1 b1 : ℕ) (blk : Block376) (u : ℕ) :
    (one deg c1 p1 a1 b1 blk (one deg c0 p0 a0 b0 blk u).2).2 ≤ u + 2 := by
  have h1 := (one_used deg c0 p0 a0 b0 blk u).2
  have h2 := (one_used deg c1 p1 a1 b1 blk (one deg c0 p0 a0 b0 blk u).2).2
  omega

/-- Two draws of the oracle at one leaf are one `LeafGroup::draw` at the pair slot `ps`
(`count mod 128 = 2 ps`). -/
theorem directDraw_two (deg : Degree) (leaves : List ℕ) (s s1 s2 : DirectState) (slot ps : ℕ)
    (c0 c1 z0 z1 : ℤ)
    (h0 : directDraw deg leaves s slot c0 = .ok z0 s1) (h1 : directDraw deg leaves s1 slot c1 = .ok z1 s2)
    (hps : s.count % positions = 2 * ps) (b : Block376) (u : ℕ)
    (hbu : s.count % positions ≠ 0 → b = s.block ∧ u = s.used) :
    z0 = c0 / 2 ^ 64 + (groupDraw deg b u (Block376.ofList (s.stream.take blockBytes)) (leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).1.1 ∧
    z1 = c1 / 2 ^ 64 + (groupDraw deg b u (Block376.ofList (s.stream.take blockBytes)) (leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).1.2 ∧
    s2.block = (groupDraw deg b u (Block376.ofList (s.stream.take blockBytes)) (leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).2.1 ∧
    s2.used = (groupDraw deg b u (Block376.ofList (s.stream.take blockBytes)) (leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).2.2 ∧
    s2.stream = (if ps = 0 then s.stream.drop blockBytes else s.stream) ∧ s2.count = s.count + 2 ∧
    (ps = 0 → blockBytes ≤ s.stream.length) ∧
    s2.used ≤ (if ps = 0 then 0 else u) + 2 := by
  have hpos : positions = 128 := rfl
  rw [hpos] at hps hbu
  unfold directDraw at h0 h1
  simp only [hpos] at h0 h1
  try dsimp only at h0 h1
  have hps' : ps < 64 := by have := Nat.mod_lt s.count (show 128 > 0 by decide); omega
  by_cases hp0 : ps = 0
  · subst hp0
    have hf : s.count % 128 = 0 := by omega
    have hshort : ¬ s.stream.length < blockBytes := by
      intro hs; rw [if_pos ⟨hf, hs⟩] at h0; cases h0
    rw [if_neg (fun h => hshort h.2), if_pos hf, if_pos hf, if_pos hf, hf] at h0
    simp only [Draw.ok.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    have hf1 : ¬ (s.count + 1) % 128 = 0 := by omega
    try dsimp only at h1
    rw [if_neg (fun h => hf1 h.1), if_neg hf1, if_neg hf1, if_neg hf1,
      show (s.count + 1) % 128 = 1 by omega] at h1
    simp only [Draw.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have p0 : ∀ B : Block376, prefixOf B 0 = B.prefixGroup 0 % 2 ^ 20 := fun B => by simp [prefixOf]
    have p1 : ∀ B : Block376, prefixOf B 1 = B.prefixGroup 0 / 2 ^ 20 := fun B => by simp [prefixOf]
    simp only [groupDraw, pair, p0, p1, if_pos (rfl : (0 : ℕ) = 0), if_true, ite_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | exact True.intro | (intro _; omega) | exact one_one_used _ _ _ _ _ _ _ _ _ _ _ | rfl
  · have hf : ¬ s.count % 128 = 0 := by omega
    obtain ⟨hb, hu⟩ := hbu hf
    rw [if_neg (fun h => hf h.1), if_neg hf, if_neg hf, if_neg hf, hps] at h0
    simp only [Draw.ok.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    have hf1 : ¬ (s.count + 1) % 128 = 0 := by omega
    try dsimp only at h1
    rw [if_neg (fun h => hf1 h.1), if_neg hf1, if_neg hf1, if_neg hf1,
      show (s.count + 1) % 128 = 2 * ps + 1 by omega] at h1
    simp only [Draw.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    subst hb hu
    simp only [groupDraw, pair, if_neg hp0, Nat.mod_eq_of_lt hps']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | exact True.intro | (intro h; exact absurd h hp0) | exact one_one_used _ _ _ _ _ _ _ _ _ _ _ | rfl

/-! ### Slices and casts -/

theorem slice_set_getD {α : Type} (s : Slice α) (i : Std.Usize) (x : α) (k : ℕ) (d : α)
    (hi : i.val < s.length) :
    (s.set i x).val.getD k d = if k = i.val then x else s.val.getD k d := by
  have hi' : i.val < s.val.length := hi
  rw [Slice.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases h : k = i.val
  · rw [if_pos h.symm, if_pos hi', if_pos h]; rfl
  · rw [if_neg (Ne.symm h), if_neg h]

/-! ### The tail of `leaf` (draw, integer writes, returned words) -/

/-- `wrapping_neg` on an `i32` that is not `−2^31` is the negation. -/
theorem i32_wrapping_neg (x : Std.I32) (h : -2 ^ 31 < x.val) :
    core.num.I32.wrapping_neg x = ok ⟨-x.bv⟩ ∧ (⟨-x.bv⟩ : Std.I32).val = -x.val := by
  refine ⟨rfl, ?_⟩
  have hx1 : x.val < 2 ^ 31 := by scalar_tac
  change (-x.bv).toInt = -x.bv.toInt
  rw [BitVec.toInt_neg]
  have e : x.bv.toInt = x.val := rfl
  rw [e]
  apply Int.bmod_eq_of_le <;> norm_num <;> omega

/-- The value of `from_parts(frac, int)`: `int·2^64 + frac`. -/
theorem from_parts_val (f : Std.U64) (i : Std.I32) :
    signing.fixed.from_parts f i = ok ⟨f, i⟩ ∧ twVal ⟨f, i⟩ = i.val * 2 ^ 64 + f.val := by
  refine ⟨rfl, ?_⟩
  unfold twVal Spec.Fixed.unpack; rfl

/-- The part of `leaf` after the computation of the pair slot `i7` (verbatim from the extracted
`signing.SigningKey.leaf`, common to its two branches): `i` is the decremented cursor. -/
noncomputable def leafTail (st : signing.WalkState) (inv c0 c1 : Std.U64) (i i7 : Std.Usize)
    (i0 i11 : Std.I32) (j second : Std.Usize) (t : Slice signing.fixed.TreeWord) (bad0 bad1 : Bool) :
    Result (signing.WalkState × (signing.WalkState → signing.WalkState) × Slice signing.fixed.TreeWord) := do
  let (offsets, lg, sr) ←
    signing.LeafGroup.draw st.group inv (Array.make 2#usize [ c0, c1 ]) i7 st.stream
  let i8 ← Array.index_usize offsets 0#usize
  let i9 ← i0 + i8
  let i10 ← lift (IScalar.cast .I16 i9)
  let s1 ← Slice.update st.z j i10
  let i12 ← Array.index_usize offsets 1#usize
  let i13 ← i11 + i12
  let i14 ← lift (IScalar.cast .I16 i13)
  let s2 ← Slice.update s1 second i14
  let i15 ← core.num.I32.wrapping_neg i8
  let tw2 ← signing.fixed.from_parts c0 i15
  let t1 ← Slice.update t 0#usize tw2
  let i16 ← core.num.I32.wrapping_neg i12
  let tw3 ← signing.fixed.from_parts c1 i16
  let t2 ← Slice.update t1 1#usize tw3
  let back :=
    fun st1 =>
      { st with z := st1.z, stream := st1.stream, group := st1.group }
  ok
    ({
       st
         with
         z := s2,
         stream := sr,
         group := lg,
         cursor := i,
         bad_center := (st.bad_center || (bad0 || bad1))
     }, back, t2)

set_option maxHeartbeats 4000000 in
theorem leaf_tail (hD : leafgroup_draw_spec) (st : signing.WalkState) (inv c0 c1 : Std.U64)
    (i i7 : Std.Usize) (tape : List ℕ) (i0 i11 : Std.I32) (j second : Std.Usize)
    (t : Slice signing.fixed.TreeWord) (bad0 bad1 : Bool)
    (hlogn : st.group.logn.val = 9 ∨ st.group.logn.val = 10)
    (hS : streamDelivers st.stream tape) (h0 : i7.val = 0 → blockBytes ≤ tape.length)
    (hn : i7.val ≠ 0 → st.group.used.val + 2 < 2 ^ 32 ∧
      CellsDecoded (Storage.degreeOf st.group.logn.val) st.group.bytes st.group.cells)
    (hi0 : -32748 ≤ i0.val ∧ i0.val ≤ 32746) (hi11 : -32748 ≤ i11.val ∧ i11.val ≤ 32746)
    (hj : j.val < st.z.length) (hsec : second.val < st.z.length) (hjs : j.val ≠ second.val)
    (ht : t.length = 2) :
    ∃ z2 rng1 group1 t2 back,
      leafTail st inv c0 c1 i i7 i0 i11 j second t bad0 bad1 =
        ok ({ st with z := z2, stream := rng1, group := group1, cursor := i,
                      bad_center := (st.bad_center || (bad0 || bad1)) }, back, t2) ∧
      BackOK back ∧
      streamDelivers rng1 (if i7.val = 0 then tape.drop blockBytes else tape) ∧
      Block376.ofArray group1.bytes = (groupDraw (Storage.degreeOf st.group.logn.val) (Block376.ofArray st.group.bytes)
        st.group.used.val (Block376.ofList (tape.take blockBytes)) inv.val c0.val c1.val i7.val).2.1 ∧
      group1.used.val = (groupDraw (Storage.degreeOf st.group.logn.val) (Block376.ofArray st.group.bytes)
        st.group.used.val (Block376.ofList (tape.take blockBytes)) inv.val c0.val c1.val i7.val).2.2 ∧
      z2.length = st.z.length ∧
      (z2.val.getD j.val 0#i16).val = Int.bmod (i0.val + (groupDraw (Storage.degreeOf st.group.logn.val)
        (Block376.ofArray st.group.bytes) st.group.used.val (Block376.ofList (tape.take blockBytes)) inv.val
        c0.val c1.val i7.val).1.1) (2 ^ 16) ∧
      (z2.val.getD second.val 0#i16).val = Int.bmod (i11.val + (groupDraw (Storage.degreeOf st.group.logn.val)
        (Block376.ofArray st.group.bytes) st.group.used.val (Block376.ofList (tape.take blockBytes)) inv.val
        c0.val c1.val i7.val).1.2) (2 ^ 16) ∧
      (∀ q, q ≠ j.val → q ≠ second.val → z2.val.getD q 0#i16 = st.z.val.getD q 0#i16) ∧
      t2.length = 2 ∧
      twAt t2 0 = Spec.Fixed.pk (c0.val - (groupDraw (Storage.degreeOf st.group.logn.val)
        (Block376.ofArray st.group.bytes) st.group.used.val (Block376.ofList (tape.take blockBytes)) inv.val
        c0.val c1.val i7.val).1.1 * 2 ^ 64) ∧
      twAt t2 1 = Spec.Fixed.pk (c1.val - (groupDraw (Storage.degreeOf st.group.logn.val)
        (Block376.ofArray st.group.bytes) st.group.used.val (Block376.ofList (tape.take blockBytes)) inv.val
        c0.val c1.val i7.val).1.2 * 2 ^ 64) ∧
      group1.logn = st.group.logn ∧ CellsDecoded (Storage.degreeOf st.group.logn.val) group1.bytes group1.cells := by
  set r := groupDraw (Storage.degreeOf st.group.logn.val) (Block376.ofArray st.group.bytes) st.group.used.val
    (Block376.ofList (tape.take blockBytes)) inv.val c0.val c1.val i7.val with hr
  obtain ⟨out, g', rng', hd, ho0, ho1, hb, hu, hgl, hcd, hs⟩ :=
    hD st.group inv (Array.make 2#usize [c0, c1]) i7 st.stream tape hlogn hS h0 hn
  have hc0 : ((Array.make 2#usize [c0, c1]).val.getD 0 0#u64) = c0 := rfl
  have hc1 : ((Array.make 2#usize [c0, c1]).val.getD 1 0#u64) = c1 := rfl
  rw [hc0, hc1, ← hr] at ho0 ho1
  rw [hc0, hc1, ← hr] at hb hu
  have hc0b : c0.val < 2 ^ 64 := by scalar_tac
  have hc1b : c1.val < 2 ^ 64 := by scalar_tac
  obtain ⟨⟨r0a, r0b⟩, ⟨r1a, r1b⟩⟩ := groupDraw_out (Storage.degreeOf st.group.logn.val)
    (Block376.ofArray st.group.bytes) st.group.used.val
    (Block376.ofList (tape.take blockBytes)) inv.val c0.val c1.val i7.val hc0b hc1b
  rw [← hr] at r0a r0b r1a r1b
  have hol : out.val.length = 2 := by rw [out.property]; rfl
  have e0 : out.val[0]'(by omega) = out.val.getD 0 0#i32 := by rw [List.getD_eq_getElem _ _ (by omega)]
  have e1 : out.val[1]'(by omega) = out.val.getD 1 0#i32 := by rw [List.getD_eq_getElem _ _ (by omega)]
  have hpk : ∀ (c : Std.U64) (o : ℤ), -18 ≤ o → o ≤ 19 → (-o) * 2 ^ 64 + (c.val : ℤ) = Spec.Fixed.pk (c.val - o * 2 ^ 64) := by
    intro c o h1 h2
    have hcb : c.val < 2 ^ 64 := by scalar_tac
    rw [FixedLimb.pk_eq_word]
    unfold Spec.Fixed.word
    rw [Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)]
    ring
  have key : leafTail st inv c0 c1 i i7 i0 i11 j second t bad0 bad1 ⦃ x =>
      x.1 = { st with z := x.1.z, stream := x.1.stream, group := x.1.group, cursor := i,
                      bad_center := (st.bad_center || (bad0 || bad1)) } ∧
      BackOK x.2.1 ∧
      streamDelivers x.1.stream (if i7.val = 0 then tape.drop blockBytes else tape) ∧
      Block376.ofArray x.1.group.bytes = r.2.1 ∧ x.1.group.used.val = r.2.2 ∧
      x.1.z.length = st.z.length ∧
      (x.1.z.val.getD j.val 0#i16).val = Int.bmod (i0.val + r.1.1) (2 ^ 16) ∧
      (x.1.z.val.getD second.val 0#i16).val = Int.bmod (i11.val + r.1.2) (2 ^ 16) ∧
      (∀ q, q ≠ j.val → q ≠ second.val → x.1.z.val.getD q 0#i16 = st.z.val.getD q 0#i16) ∧
      x.2.2.length = 2 ∧
      twAt x.2.2 0 = Spec.Fixed.pk (c0.val - r.1.1 * 2 ^ 64) ∧
      twAt x.2.2 1 = Spec.Fixed.pk (c1.val - r.1.2 * 2 ^ 64) ∧
      x.1.group.logn = st.group.logn ∧
      CellsDecoded (Storage.degreeOf st.group.logn.val) x.1.group.bytes x.1.group.cells ⦄ := by
    unfold leafTail
    rw [hd]
    simp only [Std.bind_ok, lift]
    step as ⟨i8, hi8⟩
    have hi8v : i8.val = r.1.1 := by rw [hi8, e0, ho0]
    step as ⟨i9, hi9⟩
    step as ⟨z1, hz1⟩
    step as ⟨i12, hi12⟩
    have hi12v : i12.val = r.1.2 := by rw [hi12, e1, ho1]
    step as ⟨i13, hi13⟩
    have hz1l : second.val < z1.length := by rw [hz1, Slice.set_length]; exact hsec
    step as ⟨z2, hz2⟩
    obtain ⟨hn8, hn8v⟩ := i32_wrapping_neg i8 (by rw [hi8v]; omega)
    rw [hn8]
    simp only [Std.bind_ok]
    obtain ⟨hf2, hf2v⟩ := from_parts_val c0 ⟨-i8.bv⟩
    rw [hf2]
    simp only [Std.bind_ok]
    step as ⟨t1, ht1⟩
    obtain ⟨hn12, hn12v⟩ := i32_wrapping_neg i12 (by rw [hi12v]; omega)
    rw [hn12]
    simp only [Std.bind_ok]
    obtain ⟨hf3, hf3v⟩ := from_parts_val c1 ⟨-i12.bv⟩
    rw [hf3]
    simp only [Std.bind_ok]
    have ht1l : 1 < t1.length := by rw [ht1, Slice.set_length, ht]; norm_num
    step as ⟨t2, ht2⟩
    try simp only [WP.spec_ok]
    have hzl : j.val < st.z.length := hj
    refine ⟨fun x => ⟨rfl, rfl, rfl⟩, hs, hb, hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgl, hcd⟩
    · rw [hz2, hz1, Slice.set_length, Slice.set_length]
    · rw [hz2, slice_set_getD _ _ _ _ _ hz1l, if_neg hjs, hz1, slice_set_getD _ _ _ _ _ hj, if_pos rfl,
        IScalar.cast_val_eq, hi9, hi8v]
      rfl
    · rw [hz2, slice_set_getD _ _ _ _ _ hz1l, if_pos rfl, IScalar.cast_val_eq, hi13, hi12v]
      rfl
    · intro q h1 h2
      rw [hz2, slice_set_getD _ _ _ _ _ hz1l, if_neg h2, hz1, slice_set_getD _ _ _ _ _ hj, if_neg h1]
    · rw [ht2, ht1, Slice.set_length, Slice.set_length, ht]
    · rw [ht2, FixedLimb.twAt_sset t1 1#usize _ (by simpa using ht1l), ht1,
        FixedLimb.twAt_sset t 0#usize _ (by simp [ht])]
      rw [if_neg (show (0 : ℕ) ≠ (1#usize : Std.Usize).val by simp),
        if_pos (show (0 : ℕ) = (0#usize : Std.Usize).val by simp)]
      rw [hf2v, hn8v, hi8v]
      exact hpk c0 _ r0a r0b
    · rw [ht2, FixedLimb.twAt_sset t1 1#usize _ (by simpa using ht1l)]
      rw [if_pos (show (1 : ℕ) = (1#usize : Std.Usize).val by simp)]
      rw [hf3v, hn12v, hi12v]
      exact hpk c1 _ r1a r1b
  obtain ⟨⟨st', back, t2⟩, he, hst, hP⟩ := FalconQ64.Refine.exists_ok_of_spec key
  refine ⟨st'.z, st'.stream, st'.group, t2, back, ?_, hP⟩
  rw [he]
  simp only at hst
  rw [← hst]

/-! ### The whole leaf -/

theorem checkedInteger_bound (I : ℤ) :
    -32748 ≤ (Spec.Fixed.checkedInteger I).1 ∧ (Spec.Fixed.checkedInteger I).1 ≤ 32746 := by
  unfold Spec.Fixed.checkedInteger; split_ifs with h <;> simp <;> omega

/-- The pair slot `(!cursor) & 63` (Rust `leaf`). -/
theorem slot_code (x : Std.Usize) : ((~~~x) &&& 63#usize).val = 63 - x.val % 64 := by
  have hw6 : 6 ≤ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have key : ∀ (w X : ℕ), 6 ≤ w → X < 2 ^ w → (2 ^ w - 1 - X) % 2 ^ 6 = 63 - X % 64 := by
    intro w X hw hX
    have e : 2 ^ w = 64 * 2 ^ (w - 6) := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
    rw [e] at hX ⊢; norm_num; omega
  show ((~~~x) &&& 63#usize).bv.toNat = 63 - x.bv.toNat % 64
  rw [UScalar.bv_and, UScalar.bv_not, BitVec.toNat_and, BitVec.toNat_not]
  have h63 : (63#usize : Std.Usize).bv.toNat = 2 ^ 6 - 1 := by
    rw [show (63#usize : Std.Usize).bv.toNat = (63#usize : Std.Usize).val from rfl]; simp
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]
  exact key _ _ hw6 x.bv.isLt

/-- The conclusion of `leaf_spec` from the facts about the code's values (common to the four
branches of `leaf`). -/
theorem leaf_finish (et : ExpandedKey) (tree : Bool) (p : ℕ) (hp : p < et.n / 2)
    (hn64 : et.n / 2 % 64 = 0) (z : Slice Std.I16) (hz : z.length = et.n)
    (g : signing.LeafGroup) (rng : shake.Shake256Reader) (s : DirectState) (hG : GroupRel et.logn g rng s)
    (ps : ℕ) (hps : s.count % positions = 2 * ps) (hps64 : ps < 64)
    (c0 c1 z0 z1 : ℤ) (s2 : DirectState) (slot : ℕ)
    (hdd : z0 = c0 / 2 ^ 64 + (groupDraw (Storage.degreeOf et.logn) (Block376.ofArray g.bytes) g.used.val
      (Block376.ofList (s.stream.take blockBytes)) (et.leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).1.1 ∧
    z1 = c1 / 2 ^ 64 + (groupDraw (Storage.degreeOf et.logn) (Block376.ofArray g.bytes) g.used.val
      (Block376.ofList (s.stream.take blockBytes)) (et.leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).1.2 ∧
    s2.block = (groupDraw (Storage.degreeOf et.logn) (Block376.ofArray g.bytes) g.used.val
      (Block376.ofList (s.stream.take blockBytes)) (et.leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).2.1 ∧
    s2.used = (groupDraw (Storage.degreeOf et.logn) (Block376.ofArray g.bytes) g.used.val
      (Block376.ofList (s.stream.take blockBytes)) (et.leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).2.2 ∧
    s2.stream = (if ps = 0 then s.stream.drop blockBytes else s.stream) ∧ s2.count = s.count + 2 ∧
    (ps = 0 → blockBytes ≤ s.stream.length) ∧
    s2.used ≤ (if ps = 0 then 0 else g.used.val) + 2)
    (z2 : Slice Std.I16) (rng1 : shake.Shake256Reader) (group1 : signing.LeafGroup)
    (t2 : Slice signing.fixed.TreeWord) (j second : ℕ) (hjv : j = leafCoord et.n p)
    (hsv : second = leafCoord et.n p + et.n / 2)
    (hT : streamDelivers rng1 (if ps = 0 then s.stream.drop blockBytes else s.stream) ∧
      Block376.ofArray group1.bytes = (groupDraw (Storage.degreeOf et.logn) (Block376.ofArray g.bytes) g.used.val
        (Block376.ofList (s.stream.take blockBytes)) (et.leaves.getD slot 0)
        (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).2.1 ∧
      group1.used.val = (groupDraw (Storage.degreeOf et.logn) (Block376.ofArray g.bytes) g.used.val
        (Block376.ofList (s.stream.take blockBytes)) (et.leaves.getD slot 0)
        (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).2.2 ∧
      z2.length = z.length ∧
      (z2.val.getD j 0#i16).val = Int.bmod ((Spec.Fixed.leafInteger c0).1 +
        (groupDraw (Storage.degreeOf et.logn) (Block376.ofArray g.bytes) g.used.val
        (Block376.ofList (s.stream.take blockBytes)) (et.leaves.getD slot 0)
        (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).1.1) (2 ^ 16) ∧
      (z2.val.getD second 0#i16).val = Int.bmod ((Spec.Fixed.leafInteger c1).1 +
        (groupDraw (Storage.degreeOf et.logn) (Block376.ofArray g.bytes) g.used.val
        (Block376.ofList (s.stream.take blockBytes)) (et.leaves.getD slot 0)
        (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).1.2) (2 ^ 16) ∧
      (∀ q, q ≠ j → q ≠ second → z2.val.getD q 0#i16 = z.val.getD q 0#i16) ∧
      t2.length = 2 ∧
      twAt t2 0 = Spec.Fixed.pk (((c0 % 2 ^ 64).toNat : ℕ) - (groupDraw (Storage.degreeOf et.logn) (Block376.ofArray g.bytes) g.used.val
        (Block376.ofList (s.stream.take blockBytes)) (et.leaves.getD slot 0)
        (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).1.1 * 2 ^ 64) ∧
      twAt t2 1 = Spec.Fixed.pk (((c1 % 2 ^ 64).toNat : ℕ) - (groupDraw (Storage.degreeOf et.logn) (Block376.ofArray g.bytes) g.used.val
        (Block376.ofList (s.stream.take blockBytes)) (et.leaves.getD slot 0)
        (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).1.2 * 2 ^ 64))
    (hgl : group1.logn.val = et.logn)
    (hcd : CellsDecoded (Storage.degreeOf et.logn) group1.bytes group1.cells) :
    GroupRel et.logn group1 rng1 s2 ∧
      ZAfter z z2 [⟨leafCoord et.n p, slot, c0⟩, ⟨leafCoord et.n p + et.n / 2, slot, c1⟩] [z0, z1] ∧
      t2.length = 2 ∧
      ∀ i < 2, twAt t2 i = (fun i => if i = 0 then Spec.Fixed.leafValue c0 (z0 - c0 / 2 ^ 64)
        else Spec.Fixed.leafValue c1 (z1 - c1 / 2 ^ 64)) i := by
  obtain ⟨hz0, hz1, hblk, husd, htp, hcnt2, -, hus2⟩ := hdd
  obtain ⟨hS1, hb1, hu1, hzl, hzj, hzs, hzo, htl, ht0, ht1⟩ := hT
  have hpos : positions = 128 := rfl
  set r := groupDraw (Storage.degreeOf et.logn) (Block376.ofArray g.bytes) g.used.val
    (Block376.ofList (s.stream.take blockBytes)) (et.leaves.getD slot 0)
    (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps with hr
  have hjs : j ≠ second := by rw [hjv, hsv]; omega
  refine ⟨⟨by rw [htp]; exact hS1, hgl, fun hne => ⟨by rw [hb1, hblk], by rw [hu1, husd], ?_, hcd⟩⟩,
    ⟨hzl, ?_, ?_⟩, htl, ?_⟩
  · -- the counter of the block
    rw [hcnt2, hpos] at hne ⊢
    rw [hpos] at hps
    have hG2 := hG.2.2
    rw [hpos] at hG2
    by_cases hp0 : ps = 0
    · rw [if_pos hp0] at hus2; omega
    · rw [if_neg hp0] at hus2
      have := (hG2 (by omega)).2.2.1
      omega
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp only [List.getD_cons_zero]
      rw [← hjv, hzj, hz0]; unfold Spec.Fixed.leafZ; congr 2; ring
    · simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← hsv, hzs, hz1]; unfold Spec.Fixed.leafZ; congr 2; ring
  · intro q _ hq
    exact hzo q (fun h => hq _ (List.mem_cons_self) (by rw [h, hjv]))
      (fun h => hq _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) (by rw [h, hsv]))
  · intro i hi
    have e0 : (((c0 % 2 ^ 64).toNat : ℕ) : ℤ) = c0 % 2 ^ 64 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    have e1 : (((c1 % 2 ^ 64).toNat : ℕ) : ℤ) = c1 % 2 ^ 64 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    interval_cases i
    · simp only [if_pos rfl]; rw [ht0, e0, hz0]; unfold Spec.Fixed.leafValue; congr 2; ring
    · simp only [show (1 : ℕ) ≠ 0 by norm_num, if_false]; rw [ht1, e1, hz1]; unfold Spec.Fixed.leafValue; congr 2; ring

set_option maxHeartbeats 8000000 in
/-- **The leaf** (`signing/mod.rs::leaf`) against the machine traversal driven by the grouped
direct oracle: the cursor is decremented to the leaf position `p` (the isigma slot), the pair slot
`(!cursor) & 63` is the oracle's draw number in the block, the centers are the machine centers
(`zero`: base `0`), a failed integer-part check is recorded in the flag and gives the integer part
0 in the written coordinate (`leafZ`), while the draw, the reader progress and the returned words
`from_parts(c, −o)` are those of the oracle. -/
theorem leaf_spec (hD : leafgroup_draw_spec) (S : Tables) (key : signing.SigningKey) (et : ExpandedKey)
    (hkey : KeyView key et) (hin : InRange et) (res : ℕ → ℤ) (hresb : ∀ q, |res q| ≤ 6144)
    (ZI : Bool) (d p : ℕ) (hp : p < et.n / 2)
    (st : signing.WalkState) (hz : st.z.length = et.n)
    (hres : resOf st.z (leafCoord et.n p) = res (leafCoord et.n p) ∧
      resOf st.z (leafCoord et.n p + et.n / 2) = res (leafCoord et.n p + et.n / 2))
    (s : DirectState) (hG : GroupRel et.logn st.group st.stream s)
    (hcnt : s.count % positions = 2 * ((et.n / 2 - 1 - p) % 64))
    (hcur : st.cursor.val = p + 1) (j : Std.Usize) (hj : j.val = leafCoord et.n p)
    (t : Slice signing.fixed.TreeWord) (ht : t.length = 2) (u : WalkPoly ℤ)
    (hu : ∀ i < 2, u i = if ZI then 0 else twAt t i)
    (R : SubOut ℤ) (zR : List ℤ) (s' : DirectState)
    (hdrive : driveTree (Spec.Fixed.fixedArith S et) et.n st.right_tree res
      (directDraw (Storage.degreeOf et.logn) et.leaves) 0 d p u s = .ok R zR s') :
    s'.count = s.count + 2 ∧
    ∃ st' back t', signing.SigningKey.leaf key st ZI j t = ok (st', back, t') ∧
      st'.bad_center = (st.bad_center || mbad R.visits) ∧ st'.right_tree = st.right_tree ∧
      st'.cursor.val = p ∧ GroupRel et.logn st'.group st'.stream s' ∧ ZAfter st.z st'.z R.visits zR ∧
      BackOK back ∧ t'.length = 2 ∧ ∀ i < 2, twAt t' i = R.ret i := by
  have hlog : et.logn = 9 ∨ et.logn = 10 := hin.1
  have hn : et.n = 2 ^ et.logn := rfl
  have hnv : et.n = 512 ∨ et.n = 1024 := by rw [hn]; rcases hlog with h | h <;> rw [h] <;> norm_num
  obtain ⟨hLL, hn2⟩ := FalconQ64.Math.Walk.mw_leafLevel (et.logn - 1) et.n (by rw [hn]; congr 1; omega)
  have hn64 : et.n / 2 % 64 = 0 := by rcases hnv with h | h <;> rw [h]
  have hlc : leafCoord et.n p < et.n / 2 := by
    unfold leafCoord; rw [hLL, hn2]; exact FalconQ64.Math.Gram.bitRev_lt _ _
  have hc : et.compact = true := hkey.2.1
  have hsb : Spec.Storage.slotBytes et.compact = 8 := by rw [hc]; rfl
  have hW : (WORD_BYTES : Std.Usize).val = 8 := by simp [WORD_BYTES]
  have hzl : st.z.len.val = et.n := by rw [Slice.len_val, hz]
  have hjz : j.val < st.z.length := by rw [hj, hz]; omega
  have hsz : leafCoord et.n p + et.n / 2 < st.z.length := by rw [hz]; omega
  have hjz' : j.val < st.z.val.length := hjz
  have hsz' : leafCoord et.n p + et.n / 2 < st.z.val.length := hsz
  have ht' : t.val.length = 2 := ht
  set ps := (et.n / 2 - 1 - p) % 64 with hpsd
  have hps64 : ps < 64 := Nat.mod_lt _ (by norm_num)
  -- the specification side: two oracle draws
  simp only [driveTree, Spec.Fixed.fixedArith] at hdrive
  split at hdrive <;> try (simp at hdrive; done)
  rename_i z0 s1 hd0
  split at hdrive <;> try (simp at hdrive; done)
  rename_i z1 s2 hd1
  simp only [Driven.ok.injEq] at hdrive
  obtain ⟨rfl, rfl, rfl⟩ := hdrive
  have hdd := directDraw_two (Storage.degreeOf et.logn) et.leaves s s1 s2 _ ps _ _ z0 z1 hd0 hd1 hcnt
    (Block376.ofArray st.group.bytes) st.group.used.val (fun hne => ⟨(hG.2.2 hne).1, (hG.2.2 hne).2.1⟩)
  have hgl : st.group.logn.val = et.logn := hG.2.1
  have hglog : st.group.logn.val = 9 ∨ st.group.logn.val = 10 := by rw [hgl]; exact hlog
  refine ⟨hdd.2.2.2.2.2.1, ?_⟩
  generalize hslot : (if st.right_tree = true then et.n / 2 + p else p) = slot at hdd ⊢
  -- the centers
  set c0 := Spec.Fixed.muWord (u 0) (res (leafCoord et.n p)) with hc0d
  set c1 := Spec.Fixed.muWord (u 1) (res (leafCoord et.n p + et.n / 2)) with hc1d
  have key2 : signing.SigningKey.leaf key st ZI j t ⦃ x =>
      x.1.bad_center = (st.bad_center || mbad [⟨leafCoord et.n p, slot, c0⟩, ⟨leafCoord et.n p + et.n / 2, slot, c1⟩]) ∧
      x.1.right_tree = st.right_tree ∧ x.1.cursor.val = p ∧
      (GroupRel et.logn x.1.group x.1.stream s2 ∧
        ZAfter st.z x.1.z [⟨leafCoord et.n p, slot, c0⟩, ⟨leafCoord et.n p + et.n / 2, slot, c1⟩] [z0, z1] ∧
        x.2.2.length = 2 ∧
        ∀ i < 2, twAt x.2.2 i = (fun i => if i = 0 then Spec.Fixed.leafValue c0 (z0 - c0 / 2 ^ 64)
          else Spec.Fixed.leafValue c1 (z1 - c1 / 2 ^ 64)) i) ∧ BackOK x.2.1 ⦄ := by
    have hp512 : p < 512 := by omega
    have hn1024 : et.n ≤ 1024 := by omega
    have hmax := DirectWalkAux.usize_max_ge
    unfold signing.SigningKey.leaf
    step as ⟨off1, hoff1⟩
    have hoff1v : off1.val = p := by rw [hoff1, hcur]; omega
    -- the isigma slot and the second coordinate, per tree side
    obtain ⟨inv, second, hinv, hsecv, hpre⟩ : ∃ (inv : Std.U64) (second : Std.Usize),
        inv.val = et.leaves.getD slot 0 ∧ second.val = leafCoord et.n p + et.n / 2 ∧
        ∀ Q : Std.U64 → Std.Usize → Result (signing.WalkState × (signing.WalkState → signing.WalkState) ×
            Slice signing.fixed.TreeWord),
          ∀ P : signing.WalkState × (signing.WalkState → signing.WalkState) × Slice signing.fixed.TreeWord → Prop,
          (Q inv second ⦃ P ⦄) →
          (if st.right_tree = true then do
              let i1 ← Slice.len st.z / 2#usize
              let i2 ← off1 + i1
              let «at» ← WORD_BYTES * i2
              let i3 ← «at» + 8#usize
              let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) key.leaves
                { start := «at», «end» := i3 }
              let r ← core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s
              let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
              let width ← lift (core.num.U64.from_le_bytes a)
              let second ← j + i1
              Q width second
            else do
              let i1 ← off1 + 0#usize
              let «at» ← WORD_BYTES * i1
              let i2 ← «at» + 8#usize
              let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) key.leaves
                { start := «at», «end» := i2 }
              let r ← core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s
              let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
              let width ← lift (core.num.U64.from_le_bytes a)
              let i3 ← Slice.len st.z / 2#usize
              let second ← j + i3
              Q width second) ⦃ P ⦄ := by
      cases htree : st.right_tree
      · have hsl : slot = p := by rw [← hslot, htree]; simp
        have e1 : ∃ i1 : Std.Usize, off1 + 0#usize = ok i1 ∧ i1.val = p := by
          apply FalconQ64.Refine.exists_ok_of_spec; step*; try (rw [i1_post, hoff1v]; simp)
        obtain ⟨i1, hi1e, hi1v⟩ := e1
        have hat : ∃ at0 : Std.Usize, WORD_BYTES * i1 = ok at0 ∧ at0.val = Spec.Storage.slotBytes et.compact * p := by
          apply FalconQ64.Refine.exists_ok_of_spec; step*; try (rw [at0_post, hW, hi1v, hsb])
        obtain ⟨at0, hate, hatv⟩ := hat
        have hi2 : ∃ i2 : Std.Usize, at0 + 8#usize = ok i2 ∧ i2.val = at0.val + 8 := by
          apply FalconQ64.Refine.exists_ok_of_spec; step*
        obtain ⟨i2, hi2e, hi2v⟩ := hi2
        obtain ⟨sl, a, hs, ha, hinv⟩ := DirectWalkAux.leaf_inv key et hkey hin p (by omega) at0 i2 hatv hi2v
        have hi3 : ∃ i3 : Std.Usize, Slice.len st.z / 2#usize = ok i3 ∧ i3.val = et.n / 2 := by
          apply FalconQ64.Refine.exists_ok_of_spec; step*; try (rw [i3_post, hzl])
        obtain ⟨i3, hi3e, hi3v⟩ := hi3
        have hsec : ∃ second : Std.Usize, j + i3 = ok second ∧ second.val = leafCoord et.n p + et.n / 2 := by
          apply FalconQ64.Refine.exists_ok_of_spec; step*; try (rw [second_post, hj, hi3v])
        obtain ⟨second, hse, hsv⟩ := hsec
        refine ⟨core.num.U64.from_le_bytes a, second, by rw [hinv, hsl], hsv, fun Q P hQ => ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hi1e, Std.bind_ok, hate, Std.bind_ok, hi2e, Std.bind_ok]
        first
          | rw [hs]
          | rw [show core.slice.index.SliceIndexRangeUsizeSlice.index { start := at0, «end» := i2 } key.leaves = ok sl
              from hs]
        simp only [Std.bind_ok, ha, core.result.Result.unwrap, lift]
        rw [hi3e, Std.bind_ok, hse, Std.bind_ok]
        exact hQ
      · have hsl : slot = et.n / 2 + p := by rw [← hslot, htree]; simp
        have hi1 : ∃ i1 : Std.Usize, Slice.len st.z / 2#usize = ok i1 ∧ i1.val = et.n / 2 := by
          apply FalconQ64.Refine.exists_ok_of_spec; step*; try (rw [i1_post, hzl])
        obtain ⟨i1, hi1e, hi1v⟩ := hi1
        have hi2 : ∃ i2 : Std.Usize, off1 + i1 = ok i2 ∧ i2.val = et.n / 2 + p := by
          apply FalconQ64.Refine.exists_ok_of_spec; step*; try (rw [i2_post, hoff1v, hi1v]; omega)
        obtain ⟨i2, hi2e, hi2v⟩ := hi2
        have hat : ∃ at0 : Std.Usize, WORD_BYTES * i2 = ok at0 ∧
            at0.val = Spec.Storage.slotBytes et.compact * (et.n / 2 + p) := by
          apply FalconQ64.Refine.exists_ok_of_spec; step*; try (rw [at0_post, hW, hi2v, hsb])
        obtain ⟨at0, hate, hatv⟩ := hat
        have hi3 : ∃ i3 : Std.Usize, at0 + 8#usize = ok i3 ∧ i3.val = at0.val + 8 := by
          apply FalconQ64.Refine.exists_ok_of_spec; step*
        obtain ⟨i3, hi3e, hi3v⟩ := hi3
        obtain ⟨sl, a, hs, ha, hinv⟩ := DirectWalkAux.leaf_inv key et hkey hin (et.n / 2 + p) (by omega)
          at0 i3 hatv hi3v
        have hsec : ∃ second : Std.Usize, j + i1 = ok second ∧ second.val = leafCoord et.n p + et.n / 2 := by
          apply FalconQ64.Refine.exists_ok_of_spec; step*; try (rw [second_post, hj, hi1v])
        obtain ⟨second, hse, hsv⟩ := hsec
        refine ⟨core.num.U64.from_le_bytes a, second, by rw [hinv, hsl], hsv, fun Q P hQ => ?_⟩
        simp only [↓reduceIte]
        rw [hi1e, Std.bind_ok, hi2e, Std.bind_ok, hate, Std.bind_ok, hi3e, Std.bind_ok]
        first
          | rw [hs]
          | rw [show core.slice.index.SliceIndexRangeUsizeSlice.index { start := at0, «end» := i3 } key.leaves = ok sl
              from hs]
        simp only [Std.bind_ok, ha, core.result.Result.unwrap, lift]
        rw [hse, Std.bind_ok]
        exact hQ
    apply hpre (fun width second => do
      let tw ← Slice.index_usize t 0#usize
      let i4 ← Slice.index_usize st.z j
      let (i0, c0, bad0) ← signing.leaf_mu tw i4 ZI
      let tw1 ← Slice.index_usize t 1#usize
      let i5 ← Slice.index_usize st.z second
      let (i11, c1, bad1) ← signing.leaf_mu tw1 i5 ZI
      let i6 ← lift (~~~ off1)
      let i7 ← lift (i6 &&& 63#usize)
      leafTail st width c0 c1 off1 i7 i0 i11 j second t bad0 bad1)
    step as ⟨tw, htw⟩
    step as ⟨i3, hi3⟩
    have e2 : i3.val = res (leafCoord et.n p) := by
      rw [← hres.1, hi3]; unfold resOf; rw [← hj, List.getD_eq_getElem _ _ hjz']
    obtain ⟨i0, c0r, bad0, hlc0, hi0v, hc0v, hb0v⟩ := leaf_center_spec tw i3 ZI (by rw [e2]; exact hresb _)
    rw [hlc0]
    simp only [Std.bind_ok]
    step as ⟨tw1, htw1⟩
    step as ⟨i4, hi4⟩
    have e2' : i4.val = res (leafCoord et.n p + et.n / 2) := by
      rw [← hres.2, hi4]; unfold resOf; rw [← hsecv, List.getD_eq_getElem _ _ (by rw [hsecv]; exact hsz')]
    obtain ⟨i11, c1r, bad1, hlc1, hi11v, hc1v, hb1v⟩ := leaf_center_spec tw1 i4 ZI (by rw [e2']; exact hresb _)
    rw [hlc1]
    simp only [Std.bind_ok]
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6, hi6'⟩
    have hi6v : i6.val = ps := by
      rw [hi6, hi5, slot_code, hoff1v, hpsd]; omega
    have hC0 : Spec.Fixed.leafMu ZI (twVal tw) i3.val = c0 := by
      have e1 : twVal tw = twAt t 0 := by rw [htw, FixedLimb.twAt_lt _ _ (by omega)]
      rw [e1, e2, hc0d, hu 0 (by norm_num)]; unfold Spec.Fixed.leafMu; cases ZI <;> rfl
    have hC1 : Spec.Fixed.leafMu ZI (twVal tw1) i4.val = c1 := by
      have e1 : twVal tw1 = twAt t 1 := by rw [htw1, FixedLimb.twAt_lt _ _ (by omega)]
      rw [e1, e2', hc1d, hu 1 (by norm_num)]; unfold Spec.Fixed.leafMu; cases ZI <;> rfl
    rw [hC0] at hi0v hc0v hb0v
    rw [hC1] at hi11v hc1v hb1v
    have hi6s : i6.val = 0 → blockBytes ≤ s.stream.length := fun h => hdd.2.2.2.2.2.2.1 (by rw [← hi6v]; exact h)
    have hi6n : i6.val ≠ 0 → st.group.used.val + 2 < 2 ^ 32 ∧
        CellsDecoded (Storage.degreeOf st.group.logn.val) st.group.bytes st.group.cells := by
      intro h
      have hpos : positions = 128 := rfl
      have hne : s.count % positions ≠ 0 := by rw [hcnt]; omega
      have h1 := (hG.2.2 hne).2.1
      have h2 := (hG.2.2 hne).2.2.1
      rw [hcnt] at h2
      refine ⟨by omega, ?_⟩
      rw [hgl]; exact (hG.2.2 hne).2.2.2
    obtain ⟨z2, rng1, group1, t2, back, he, hbk, hT⟩ := leaf_tail hD st inv c0r c1r off1 i6 s.stream i0 i11 j second t
      bad0 bad1 hglog hG.1 hi6s hi6n (by rw [hi0v]; exact checkedInteger_bound _)
      (by rw [hi11v]; exact checkedInteger_bound _) hjz (by rw [hsecv]; exact hsz)
      (by rw [hsecv, hj]; omega) ht
    rw [he]
    simp only [WP.spec_ok]
    rw [hgl] at hT
    rw [hinv, hc0v, hc1v, hi6v] at hT
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hT
    have lf := leaf_finish et st.right_tree p hp hn64 st.z hz st.group st.stream s hG ps hcnt hps64
      c0 c1 z0 z1 s2 slot hdd z2 rng1 group1 t2 j.val second.val hj hsecv
      ⟨a1, a2, a3, a4, by rw [a5, hi0v], by rw [a6, hi11v], a7, a8, a9, a10⟩ (by rw [a11]; exact hgl) a12
    refine ⟨?_, trivial, hoff1v, lf.1, lf.2.1, lf.2.2.1, lf.2.2.2, hbk⟩
    show (st.bad_center || (bad0 || bad1)) = _
    rw [hb0v, hb1v]; simp [mbad]
  obtain ⟨⟨st', back, t'⟩, he, hb', hrt, hoff', hP, hbk⟩ := FalconQ64.Refine.exists_ok_of_spec key2
  exact ⟨st', back, t', he, hb', hrt, hoff', hP.1, hP.2.1, hbk, hP.2.2.1, hP.2.2.2⟩

end FalconQ64.Refine.DirectWalkLeaf
