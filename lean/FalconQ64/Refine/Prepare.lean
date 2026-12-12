/-
Key decoding, `prepare_key_q64`, and the SHAKE hypothesis of key preparation.

Rust: `preparation/mod.rs`: `BitReader`, `unpack`, `unpack_signed`,
  `shake`, `ExpandWorkspace::new`, `ExpandWorkspace::clear`,
  `prepare_key_q64_into`, `prepare_key_q64`, `expand_into`,
  `decode_secret`.
Extracted (`Generated/Funs`): `unpack_loop`, `unpack`, `unpack_signed`, `decode_secret_loop`,
  `decode_secret`, `shake`, `ExpandWorkspace.new`, `ExpandWorkspace.clear`, `expand_into`,
  `prepare_key_q64_into`, `prepare_key_q64`.
Paper: implementation.tex, the decoding step of Algorithm `alg:expand` and
  Theorem `thm:admission`; `KeyDomain.Encoded` is the paper's "correctly encoded".

Decoding: `decode_secret` reads `f` and `g` with two `BitReader`s (`unpack`, then the sign
extension `x − 2 (x & msb)` of `unpack_signed`), writes the bytes of `f` into the expanded key and
accumulates the squared norm of `(f, g)`; `ReaderAt` is the reader invariant (`8 next = P + count`,
the pending bits are bits `[P, P + count)` of the field). The norm is checked in `expand_into` after
`bind_lifted` (Spec: `Gram.strictCross`, the norm test `normSum > 16822`).

Expansion: `expand_into_spec` (the writes into the key kept as eight regions, `keyLens`),
`prepare_key_q64_into_spec` (`IntoPost`: argument rejection leaves `out` untouched, otherwise the
expanded-key bytes are `encode t` or zero) for workspaces made by `ExpandWorkspace::new`
(`WorkOK`, `workspace_new_spec`), and `pk_spec` for the wrapper `prepare_key_q64`.

SHAKE: `preparation.shake` calls the axiomatized `shake.Shake256` (`FunsExternal.lean`).
As the signer's `readerDelivers`, its behaviour is a stated hypothesis, `ShakeRefines xof`:
for every output length `N` and data, `shake::<N>(data)` returns `xof data N`. Its only use is the
40-byte hash of the encoded `f` and `g` (`raw[1..1 + 2 field]`). No new axiom.
-/
import FalconQ64.Refine.Tree
import FalconQ64.Refine.Gram
import FalconQ64.Refine.Spectrum
import FalconQ64.Refine.Storage
import FalconQ64.Math.Theorem1

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.Prepare
open falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.Expand
open FalconQ64.Spec.Storage (ExpandedKey encode)
open FalconQ64.Spec.KeyDomain (Poly Encoded Matching KeyCond fieldLen)
open FalconQ64.Refine (bytesOf KeyView)

/-! ### The SHAKE hypothesis -/

/-- `preparation.shake N data` returns the `N` bytes `xof data N`. -/
def ShakeRefines (xof : Xof) : Prop :=
  ∀ (N : Std.Usize) (data : Slice Std.U8),
    ∃ out : Std.Array Std.U8 N, preparation.shake N data = ok out ∧
      bytesOf out.val = xof (bytesOf data.val) N.val

/-- Under `ShakeRefines`, the modelled seed has 40 bytes (hypothesis of `Math.Theorem1`). -/
theorem shakeRefines_seedBytes (xof : Xof) (hX : ShakeRefines xof) : Math.Theorem1.SeedBytes xof := by
  intro m hm hlen
  have hml : ((m.map (BitVec.ofNat 8)).map (@UScalar.mk UScalarTy.U8)).length ≤ Usize.max := by
    simp only [List.length_map]
    have : (2 : ℕ) ^ 16 ≤ Usize.max := by scalar_tac
    omega
  obtain ⟨out, -, hout⟩ := hX 40#usize
    (Slice.from ((m.map (BitVec.ofNat 8)).map (@UScalar.mk UScalarTy.U8)) hml)
  have hd : bytesOf ((m.map (BitVec.ofNat 8)).map (@UScalar.mk UScalarTy.U8)) = m := by
    rw [FalconQ64.Refine.StorageAux.bytesOf_mk, List.map_map]
    conv_rhs => rw [← List.map_id m]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp, BitVec.toNat_ofNat, id]
    exact Nat.mod_eq_of_lt (hm x hx)
  have h40 : (40#usize : Std.Usize).val = 40 := by simp
  have e2 : (Slice.from ((m.map (BitVec.ofNat 8)).map (@UScalar.mk UScalarTy.U8)) hml).val =
      (m.map (BitVec.ofNat 8)).map (@UScalar.mk UScalarTy.U8) := by simp
  rw [e2, hd, h40] at hout
  rw [← hout]
  refine ⟨?_, FalconQ64.Refine.StorageAux.bytesOf_lt _⟩
  rw [FalconQ64.Refine.StorageAux.bytesOf_length]
  have := out.property
  simp only [h40] at this
  exact this

/-- The public tables of the extracted code: `Refine.Spectrum.twiddleTable` (the `TWIDDLE126`
words), `Refine.Spectrum.selfadjConsts` (the words of `selfadj_tables.rs`) and the phase words
`phaseOf PROJECTION` (`Refine.Tree.phaseTable`). -/
noncomputable def codeTables : Tables := ⟨Refine.Spectrum.twiddleTable, Refine.Spectrum.selfadjConsts, Tree.phaseTable⟩

/-! ### Decoding -/

theorem toSigned8_bmod (w : ℕ) (hw : w < 256) : KeyDomain.toSigned 8 w = Int.bmod w (2 ^ 8) := by
  unfold KeyDomain.toSigned; rw [Int.bmod_def]; split_ifs <;> push_cast at * <;> omega

theorem hcastI8_val (x : Std.U8) : (UScalar.hcast IScalarTy.I8 x).val = KeyDomain.toSigned 8 x.val := by
  rw [UScalar.hcast_val_eq, IScalarTy.I8_numBits_eq, toSigned8_bmod _ (by scalar_tac)]

theorem sum_bits (x n : ℕ) : ∑ b ∈ Finset.range n, x / 2 ^ b % 2 * 2 ^ b = x % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]
    ring

theorem leValue_digit (l : List ℕ) (hl : ∀ x ∈ l, x < 256) (q : ℕ) :
    Storage.leValue l / 256 ^ q % 256 = l.getD q 0 := by
  induction l generalizing q with
  | nil => simp [Storage.leValue]
  | cons b bs ih =>
    have hb : b < 256 := hl b (by simp)
    have ih' := ih (fun x hx => hl x (by simp [hx]))
    cases q with
    | zero => simp [Storage.leValue]; omega
    | succ q =>
      simp only [Storage.leValue, List.getD_cons_succ, pow_succ]
      rw [← ih' q, Nat.mul_comm (256 ^ q) 256, ← Nat.div_div_eq_div_mul]
      congr 2
      omega

theorem bitAt_leValue (l : List ℕ) (hl : ∀ x ∈ l, x < 256) (j : ℕ) :
    KeyDomain.bitAt l j = Storage.leValue l / 2 ^ j % 2 := by
  unfold KeyDomain.bitAt
  rw [← leValue_digit l hl]
  have hj : 2 ^ j = 256 ^ (j / 8) * 2 ^ (j % 8) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
  rw [hj, ← Nat.div_div_eq_div_mul]
  generalize Storage.leValue l / 256 ^ (j / 8) = x
  have hr : j % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize j % 8 = r at hr ⊢
  have h256 : (256 : ℕ) = 2 ^ r * 2 ^ (8 - r) := by rw [← pow_add, show r + (8 - r) = 8 by omega]; norm_num
  rw [h256, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

theorem field_leValue (l : List ℕ) (hl : ∀ x ∈ l, x < 256) (bits k : ℕ) :
    KeyDomain.field l bits k = Storage.leValue l / 2 ^ (k * bits) % 2 ^ bits := by
  unfold KeyDomain.field
  rw [← sum_bits]
  apply Finset.sum_congr rfl
  intro b _
  rw [bitAt_leValue l hl, Nat.div_div_eq_div_mul, ← pow_add]

/-- OR-ing byte `j` at bit position `c` of the reader extends its window by 8 bits. -/
theorem res_or (data : List Std.U8) (B c j : ℕ) (rs : Std.U32) (d : Std.U8) (s : Std.U32)
    (h1 : rs.val = Storage.leValue (bytesOf data) / 2 ^ B % 2 ^ c) (hj8 : B + c = 8 * j)
    (hdv : d.val = (bytesOf data).getD j 0) (hsv : s.val = d.val * 2 ^ c) :
    (rs ||| s).val = Storage.leValue (bytesOf data) / 2 ^ B % 2 ^ (c + 8) := by
  have hrs : rs.val < 2 ^ c := by rw [h1]; exact Nat.mod_lt _ (by positivity)
  have hor : rs.val ||| d.val * 2 ^ c = d.val * 2 ^ c + rs.val := by
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hrs]
  have hX : Storage.leValue (bytesOf data) / 2 ^ B / 2 ^ c % 2 ^ 8 = d.val := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, hj8, pow_mul,
      show (2 : ℕ) ^ 8 = 256 by norm_num, leValue_digit _ (FalconQ64.Refine.StorageAux.bytesOf_lt _), ← hdv]
  rw [UScalar.val_or, hsv, hor, h1, pow_add, Nat.mod_mul, hX]
  ring

theorem shl_byte32 (d : Std.U8) (c : Std.U32) (s : Std.U32) (hc : c.val < 24)
    (hs1 : s.val = (core.convert.num.FromU32U8.from d).val <<< c.val % U32.size) :
    s.val = d.val * 2 ^ c.val := by
  have hd256 : d.val < 256 := by scalar_tac
  have hcast : (core.convert.num.FromU32U8.from d).val = d.val := by simp
  rw [hs1, hcast, Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  have : 2 ^ c.val ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : d.val * 2 ^ c.val < 256 * 2 ^ 23 := by nlinarith
  simp only [U32.size, U32.numBits]; norm_num at this ⊢; omega

theorem byte_getD (data : Slice Std.U8) (j : ℕ) (hj : j < data.val.length) :
    (data.val[j]'hj).val = (bytesOf data.val).getD j 0 := by
  rw [List.getD_eq_getElem?_getD, show bytesOf data.val = data.val.map (·.val) from rfl,
    List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

theorem mask_field (data : List Std.U8) (B c bits : ℕ) (r low : Std.U32) (hbits : bits ≤ c)
    (hr : r.val = Storage.leValue (bytesOf data) / 2 ^ B % 2 ^ c) (hlow : low.val = 2 ^ bits - 1) :
    (r &&& low).val = Storage.leValue (bytesOf data) / 2 ^ B % 2 ^ bits := by
  rw [UScalar.val_and, hlow, Nat.and_two_pow_sub_one_eq_mod, hr,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hbits)]

theorem shr_res (data : List Std.U8) (B c bits : ℕ) (r r2 : Std.U32) (hbits : bits ≤ c)
    (hr : r.val = Storage.leValue (bytesOf data) / 2 ^ B % 2 ^ c) (hr2 : r2.val = r.val >>> bits) :
    r2.val = Storage.leValue (bytesOf data) / 2 ^ (B + bits) % 2 ^ (c - bits) := by
  rw [hr2, Nat.shiftRight_eq_div_pow, hr]
  rw [show 2 ^ c = 2 ^ bits * 2 ^ (c - bits) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]

/-- The reader `r` of `unpack` stands at bit `P` of `data`: `8 next = P + count`, and its
`count < 8` pending bits are bits `[P, P + count)` of `data`. -/
def ReaderAt (data : Slice Std.U8) (P : ℕ) (r : preparation.BitReader) : Prop :=
  8 * r.next.val = P + r.count.val ∧ r.count.val < 8 ∧
  r.bits.val = Storage.leValue (bytesOf data.val) / 2 ^ P % 2 ^ r.count.val

/-- The refill loop of `unpack`: bytes are appended above the pending bits until `width` bits
are available. -/
theorem unpack_loop_spec (data : Slice Std.U8) (width : Std.U32) (P : ℕ) (hw8 : width.val ≤ 8)
    (hP : P + width.val ≤ 8 * data.length) (r : preparation.BitReader)
    (h1 : 8 * r.next.val = P + r.count.val) (h2 : r.count.val < width.val + 8)
    (h3 : r.bits.val = Storage.leValue (bytesOf data.val) / 2 ^ P % 2 ^ r.count.val) :
    preparation.unpack_loop data r width ⦃ y =>
      8 * y.1.val = P + y.2.2.val ∧ width.val ≤ y.2.2.val ∧ y.2.2.val < width.val + 8 ∧
      y.2.1.val = Storage.leValue (bytesOf data.val) / 2 ^ P % 2 ^ y.2.2.val ⦄ := by
  simp only [Slice.length] at hP
  unfold preparation.unpack_loop
  apply loop.spec_decr_nat (fun x : preparation.BitReader => width.val + 8 - x.count.val)
    (fun x => 8 * x.next.val = P + x.count.val ∧ x.count.val < width.val + 8 ∧
      x.bits.val = Storage.leValue (bytesOf data.val) / 2 ^ P % 2 ^ x.count.val)
  · rintro ⟨nx, bt, ct⟩ ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3 ⊢
    unfold preparation.unpack_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : ct.val < width.val := by scalar_tac
      have hj : nx.val < data.val.length := by omega
      simp only [lift]
      step as ⟨d, hd⟩
      step as ⟨s, hs1, hs2⟩
      step as ⟨j1, hj1⟩
      step as ⟨c1, hc1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hc1]
      exact res_or data.val P ct.val nx.val bt d s g3 (by omega) (by rw [hd]; exact byte_getD data nx.val hj)
        (shl_byte32 d ct s (by omega) hs1)
    · rename_i hge
      simp only [WP.spec_ok]
      have : width.val ≤ ct.val := by scalar_tac
      exact ⟨g1, this, g2, g3⟩
  · exact ⟨h1, h2, h3⟩

/-- `unpack(data, r, bits)`: the next `bits` bits of `data`, least significant first. -/
theorem unpack_spec (data : Slice Std.U8) (width : Std.U32) (P : ℕ) (hw1 : 1 ≤ width.val)
    (hw8 : width.val ≤ 8) (hP : P + width.val ≤ 8 * data.length) (r : preparation.BitReader)
    (hr : ReaderAt data P r) :
    preparation.unpack data r width ⦃ y =>
      y.1.val = Storage.leValue (bytesOf data.val) / 2 ^ P % 2 ^ width.val ∧
      ReaderAt data (P + width.val) y.2 ⦄ := by
  obtain ⟨h1, h2, h3⟩ := hr
  unfold preparation.unpack
  simp only [lift]
  step with unpack_loop_spec data width P hw8 hP r h1 (by omega) h3 as ⟨nx, bt, ct, g1, g2, g3, g4⟩
  step as ⟨i3, hi3, hi3'⟩
  have hi3v : i3.val = 2 ^ width.val := by
    rw [hi3, Nat.shiftLeft_eq, Nat.one_mul]; apply Nat.mod_eq_of_lt
    have : 2 ^ width.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hw8
    simp only [U32.size, U32.numBits]; norm_num at this ⊢; omega
  step as ⟨i4, hi4⟩
  all_goals try (show (1#u32 : Std.U32).val ≤ i3.val; rw [hi3v]; simpa using Nat.one_le_two_pow)
  step as ⟨i6, hi6, hi6'⟩
  step as ⟨i7, hi7⟩
  have hlow : i4.val = 2 ^ width.val - 1 := by rw [hi4, hi3v]
  have hm := mask_field data.val P ct.val width.val bt i4 g2 g4 hlow
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [UScalar.cast_val_eq, hm, UScalarTy.U16_numBits_eq]
    apply Nat.mod_eq_of_lt
    have : Storage.leValue (bytesOf data.val) / 2 ^ P % 2 ^ width.val < 2 ^ width.val := Nat.mod_lt _ (by positivity)
    have : 2 ^ width.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hw8
    omega
  · show 8 * nx.val = P + width.val + i7.val
    rw [hi7]; omega
  · show i7.val < 8
    rw [hi7]; omega
  · show i6.val = _
    rw [shr_res data.val P ct.val width.val bt i6 g2 g4 hi6, hi7]

theorem land_small5 : ∀ v < 32, v &&& 16 = if v < 16 then 0 else 16 := by decide
theorem land_small6 : ∀ v < 64, v &&& 32 = if v < 32 then 0 else 32 := by decide

theorem toSigned_land (w v : ℕ) (hw : w = 5 ∨ w = 6) (hv : v < 2 ^ w) :
    (v : ℤ) - 2 * ((v &&& 2 ^ (w - 1) : ℕ) : ℤ) = KeyDomain.toSigned w v := by
  unfold KeyDomain.toSigned
  rcases hw with rfl | rfl
  · rw [show 5 - 1 = 4 by rfl, show (2 : ℕ) ^ 4 = 16 by norm_num, land_small5 v (by simpa using hv)]
    split_ifs <;> push_cast <;> omega
  · rw [show 6 - 1 = 5 by rfl, show (2 : ℕ) ^ 5 = 32 by norm_num, land_small6 v (by simpa using hv)]
    split_ifs <;> push_cast <;> omega

/-- `unpack_signed(data, r, bits)` for `bits ∈ {5, 6}`: `x - 2 (x & (1 << (bits - 1)))`, the
two's-complement reading of the field. -/
theorem unpack_signed_spec (data : Slice Std.U8) (width : Std.U32) (P : ℕ)
    (hw : width.val = 5 ∨ width.val = 6) (hP : P + width.val ≤ 8 * data.length)
    (r : preparation.BitReader) (hr : ReaderAt data P r) :
    preparation.unpack_signed data r width ⦃ y =>
      y.1.val = KeyDomain.toSigned width.val (Storage.leValue (bytesOf data.val) / 2 ^ P % 2 ^ width.val) ∧
      ReaderAt data (P + width.val) y.2 ⦄ := by
  have hw1 : 1 ≤ width.val := by omega
  have hw8 : width.val ≤ 8 := by omega
  unfold preparation.unpack_signed
  simp only [lift]
  step with unpack_spec data width P hw1 hw8 hP r hr as ⟨u, r1, hu, hr1⟩
  simp only [I32.Insts.CoreConvertFromU16.from, bind_ok]
  set v := Storage.leValue (bytesOf data.val) / 2 ^ P % 2 ^ width.val with hvdef
  have hvl : v < 2 ^ width.val := Nat.mod_lt _ (by positivity)
  have hv64 : v < 64 := by
    have : 2 ^ width.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp at this; omega
  have hxv : (UScalar.hcast IScalarTy.I32 u).val = (v : ℤ) := by
    rw [UScalar.hcast_val_eq, hu, IScalarTy.I32_numBits_eq,
      FalconQ64.Refine.StorageAux.bmod_eq_signExtend 32 v (by norm_num) (by omega)]
    unfold Storage.signExtend
    rw [if_pos (by norm_num; omega)]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, hi2'⟩
  have hi2v : i2.val = 2 ^ (width.val - 1) := by
    rw [hi2, hi1]
    rcases hw with h | h <;> rw [h] <;> norm_num [Int.shiftLeft_eq, I32.size, I32.numBits, Int.bmod_def]
  -- the value of the signed `&&&`
  have hand : (UScalar.hcast IScalarTy.I32 u &&& i2).val = ((v &&& 2 ^ (width.val - 1) : ℕ) : ℤ) := by
    have hbx : (UScalar.hcast IScalarTy.I32 u).bv.toNat = v := by
      have := (UScalar.hcast IScalarTy.I32 u).bv.isLt
      have e := BitVec.toInt_eq_toNat_cond (UScalar.hcast IScalarTy.I32 u).bv
      have e' : (UScalar.hcast IScalarTy.I32 u).bv.toInt = (v : ℤ) := hxv
      try simp only [IScalarTy.I32_numBits_eq] at this e
      rw [e'] at e
      split_ifs at e <;> omega
    have hb2 : i2.bv.toNat = 2 ^ (width.val - 1) := by
      have := i2.bv.isLt
      have e := BitVec.toInt_eq_toNat_cond i2.bv
      have e' : i2.bv.toInt = 2 ^ (width.val - 1) := hi2v
      have hp : (2 : ℤ) ^ (width.val - 1) ≤ 32 := by
        rcases hw with h | h <;> rw [h] <;> norm_num
      have hp0 : (0 : ℤ) < 2 ^ (width.val - 1) := by positivity
      try simp only [IScalarTy.I32_numBits_eq] at this e
      rw [e'] at e
      have hc : ((2 ^ (width.val - 1) : ℕ) : ℤ) = 2 ^ (width.val - 1) := by push_cast; rfl
      split_ifs at e <;> omega
    have hand' : (UScalar.hcast IScalarTy.I32 u &&& i2).bv.toNat = v &&& 2 ^ (width.val - 1) := by
      rw [IScalar.bv_and, BitVec.toNat_and, hbx, hb2]
    have hlt : v &&& 2 ^ (width.val - 1) < 64 := lt_of_le_of_lt Nat.and_le_left hv64
    have e := BitVec.toInt_eq_toNat_cond (UScalar.hcast IScalarTy.I32 u &&& i2).bv
    show (UScalar.hcast IScalarTy.I32 u &&& i2).bv.toInt = _
    try simp only [IScalarTy.I32_numBits_eq] at e
    rw [e, hand']
    rw [if_pos (by omega)]
  have hsig := toSigned_land width.val v hw hvl
  have hTs := Math.KeyCondition.toSigned_range width.val v (by omega) hvl
  have hand64 : v &&& 2 ^ (width.val - 1) < 64 := lt_of_le_of_lt Nat.and_le_left hv64
  step as ⟨i4, hi4⟩
  all_goals try (rw [hand]; scalar_tac)
  step as ⟨i5, hi5⟩
  all_goals try (rw [hi4, hand, hxv]; scalar_tac)
  refine ⟨?_, hr1⟩
  rw [IScalar.cast_val_eq, hi5, hi4, hand, hxv, hsig]
  rw [show min IScalarTy.I8.numBits IScalarTy.I32.numBits = 8 by simp, Int.bmod_def]
  have h8 : (2 : ℤ) ^ (width.val - 1) ≤ 32 := by rcases hw with h | h <;> rw [h] <;> norm_num
  obtain ⟨r1', r2'⟩ := hTs
  split_ifs <;> omega

theorem normSum_succ (i : ℕ) (f g : List ℤ) :
    Gram.normSum (i + 1) f g = Gram.normSum i f g + (f.getD i 0 * f.getD i 0 + g.getD i 0 * g.getD i 0) := by
  unfold Gram.normSum
  rw [List.range_succ, List.foldl_append]
  rfl

theorem signedSpec_getD (data : List ℕ) (hd : ∀ x ∈ data, x < 256) (n bits k : ℕ) (hk : k < n) :
    (signedSpec data n bits).getD k 0 =
      KeyDomain.toSigned bits (Storage.leValue data / 2 ^ (k * bits) % 2 ^ bits) := by
  unfold signedSpec unpackSpec
  rw [List.getD_eq_getElem _ _ (by simp; exact hk)]
  simp [field_leValue data hd]

theorem signedSpec_length (data : List ℕ) (n bits : ℕ) : (signedSpec data n bits).length = n := by
  simp [signedSpec, unpackSpec]

theorem signedBytesSpec_getD (data : List ℕ) (k : ℕ) (hk : k < data.length) :
    (signedBytesSpec data).getD k 0 = KeyDomain.toSigned 8 (data.getD k 0) := by
  unfold signedBytesSpec
  rw [List.getD_eq_getElem _ _ (by simp; exact hk), List.getD_eq_getElem _ _ hk]
  simp

theorem i8_getD_set (l : List Std.I8) (j k : ℕ) (v : Std.I8) (hj : j < l.length) :
    ((l.set j v).getD k 0#i8).val = if k = j then v.val else (l.getD k 0#i8).val := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : k = j
  · subst h; simp [hj]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem map_val_ext (l : List Std.I8) (L : List ℤ) (hl : l.length = L.length)
    (h : ∀ k < L.length, (l.getD k 0#i8).val = L.getD k 0) : l.map (·.val) = L := by
  apply List.ext_getElem (by simp [hl])
  intro k h1 h2
  have := h k h2
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h2] at this
  simp [this]

set_option maxHeartbeats 4000000 in
/-- Bytes of `f` (`fi as u8`, two's complement) from their values. -/
theorem map_u8_ext (l : List Std.U8) (L : List ℤ) (hl : l.length = L.length)
    (h : ∀ k < L.length, (l.getD k 0#u8).val = Storage.twos 8 (L.getD k 0)) :
    bytesOf l = L.map (Storage.twos 8) := by
  apply List.ext_getElem (by simp [bytesOf, hl])
  intro k h1 h2
  have hk : k < L.length := by simpa using h2
  have := h k hk
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk] at this
  simp only [bytesOf, List.getElem_map]
  exact this

theorem u8_getD_set (l : List Std.U8) (j k : ℕ) (v : Std.U8) (hj : j < l.length) :
    (l.set j v).getD k 0#u8 = if k = j then v else l.getD k 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h2
  · subst h1; simp [hj]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [List.getD_eq_getElem?_getD]

set_option maxHeartbeats 16000000 in
/-- The loop of `decode_secret`: after `i` iterations the first `i` coefficients of `f`, `g`, `F`
and the first `i` bytes of `f` (`fi as u8`) are written, both readers stand at bit `i · bits` of
their field, and `norm` is the squared norm of the first `i` coefficients of `f` and `g`. -/
theorem ds_loop_spec (fd gd bd : Slice Std.U8) (bits : Std.U32) (n : ℕ) (hb : bits.val = 5 ∨ bits.val = 6)
    (hn : n ≤ 1024) (hfd : n * bits.val ≤ 8 * fd.length) (hgd : n * bits.val ≤ 8 * gd.length)
    (hbd : n ≤ bd.length) :
    ∀ (f g F : Slice Std.I8) (fb : Slice Std.U8) (fin gin : preparation.BitReader) (norm : Std.U32)
      (i : Std.Usize),
      f.length = n → g.length = n → F.length = n → fb.length = n → i.val ≤ n →
      ReaderAt fd (i.val * bits.val) fin → ReaderAt gd (i.val * bits.val) gin →
      (norm.val : ℤ) = Gram.normSum i.val (signedSpec (bytesOf fd.val) n bits.val)
        (signedSpec (bytesOf gd.val) n bits.val) → norm.val ≤ 2048 * i.val →
      (∀ k < i.val, (f.val.getD k 0#i8).val = (signedSpec (bytesOf fd.val) n bits.val).getD k 0) →
      (∀ k < i.val, (g.val.getD k 0#i8).val = (signedSpec (bytesOf gd.val) n bits.val).getD k 0) →
      (∀ k < i.val, (F.val.getD k 0#i8).val = (signedBytesSpec ((bytesOf bd.val).take n)).getD k 0) →
      (∀ k < i.val, (fb.val.getD k 0#u8).val =
        Storage.twos 8 ((signedSpec (bytesOf fd.val) n bits.val).getD k 0)) →
      preparation.decode_secret_loop fd gd bd bits f g F fb fin gin norm i ⦃ r =>
        (r.1.val : ℤ) = Gram.normSum n (signedSpec (bytesOf fd.val) n bits.val)
          (signedSpec (bytesOf gd.val) n bits.val) ∧
        r.2.1.val.map (·.val) = signedSpec (bytesOf fd.val) n bits.val ∧
        r.2.2.1.val.map (·.val) = signedSpec (bytesOf gd.val) n bits.val ∧
        r.2.2.2.1.val.map (·.val) = signedBytesSpec ((bytesOf bd.val).take n) ∧
        r.2.2.2.2.length = n ∧
        bytesOf r.2.2.2.2.val = (signedSpec (bytesOf fd.val) n bits.val).map (Storage.twos 8) ⦄ := by
  intro f g F fb fin gin norm i hfl hgl hFl hfbl hi hfr hgr hnorm hnb hf hg hF hfb
  set FS := signedSpec (bytesOf fd.val) n bits.val with hFS
  set GS := signedSpec (bytesOf gd.val) n bits.val with hGS
  set BS := signedBytesSpec ((bytesOf bd.val).take n) with hBS
  have hBSl : BS.length = n := by
    simp [hBS, signedBytesSpec, FalconQ64.Refine.StorageAux.bytesOf_length]; simp only [Slice.length] at hbd; omega
  have hFSl : FS.length = n := signedSpec_length _ _ _
  unfold preparation.decode_secret_loop
  apply loop.spec_decr_nat
    (fun st : Slice Std.I8 × Slice Std.I8 × Slice Std.I8 × Slice Std.U8 × preparation.BitReader ×
      preparation.BitReader × Std.U32 × Std.Usize => n - st.2.2.2.2.2.2.2.val)
    (fun st => st.1.length = n ∧ st.2.1.length = n ∧ st.2.2.1.length = n ∧ st.2.2.2.1.length = n ∧
      st.2.2.2.2.2.2.2.val ≤ n ∧
      ReaderAt fd (st.2.2.2.2.2.2.2.val * bits.val) st.2.2.2.2.1 ∧
      ReaderAt gd (st.2.2.2.2.2.2.2.val * bits.val) st.2.2.2.2.2.1 ∧
      (st.2.2.2.2.2.2.1.val : ℤ) = Gram.normSum st.2.2.2.2.2.2.2.val FS GS ∧
      st.2.2.2.2.2.2.1.val ≤ 2048 * st.2.2.2.2.2.2.2.val ∧
      (∀ k < st.2.2.2.2.2.2.2.val, (st.1.val.getD k 0#i8).val = FS.getD k 0) ∧
      (∀ k < st.2.2.2.2.2.2.2.val, (st.2.1.val.getD k 0#i8).val = GS.getD k 0) ∧
      (∀ k < st.2.2.2.2.2.2.2.val, (st.2.2.1.val.getD k 0#i8).val = BS.getD k 0) ∧
      (∀ k < st.2.2.2.2.2.2.2.val, (st.2.2.2.1.val.getD k 0#u8).val = Storage.twos 8 (FS.getD k 0)))
  · rintro ⟨a, b, c, e, fr, gr, nm, k⟩ ⟨hal, hbl, hcl, hel, hk, hfr', hgr', hnm, hnmb, ha, hb', hc', he'⟩
    dsimp only at hal hbl hcl hel hk hfr' hgr' hnm hnmb ha hb' hc' he' ⊢
    unfold preparation.decode_secret_loop.body
    simp only [lift]
    by_cases hkn : k.val < n
    · rw [if_pos (by rw [UScalar.lt_equiv, Slice.len_val, hal]; exact hkn)]
      have hP1 : k.val * bits.val + bits.val ≤ 8 * fd.length := by
        have : (k.val + 1) * bits.val ≤ n * bits.val := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      have hP2 : k.val * bits.val + bits.val ≤ 8 * gd.length := by
        have : (k.val + 1) * bits.val ≤ n * bits.val := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      step with unpack_signed_spec fd bits (k.val * bits.val) hb hP1 fr hfr' as ⟨fi, fr1, hfi, hfr1⟩
      step with unpack_signed_spec gd bits (k.val * bits.val) hb hP2 gr hgr' as ⟨gi, gr1, hgi, hgr1⟩
      have hfiv : fi.val = FS.getD k.val 0 := by
        rw [hfi, hFS, signedSpec_getD _ (FalconQ64.Refine.StorageAux.bytesOf_lt _) _ _ _ hkn]
      have hgiv : gi.val = GS.getD k.val 0 := by
        rw [hgi, hGS, signedSpec_getD _ (FalconQ64.Refine.StorageAux.bytesOf_lt _) _ _ _ hkn]
      have hb8 : ∀ (v : ℕ), v < 2 ^ bits.val →
          -32 ≤ KeyDomain.toSigned bits.val v ∧ KeyDomain.toSigned bits.val v ≤ 32 := by
        intro v hv
        obtain ⟨r1, r2⟩ := Math.KeyCondition.toSigned_range bits.val v (by omega) hv
        have : (2 : ℤ) ^ (bits.val - 1) ≤ 32 := by rcases hb with h | h <;> rw [h] <;> norm_num
        constructor <;> omega
      have hfib := hb8 (Storage.leValue (bytesOf fd.val) / 2 ^ (k.val * bits.val) % 2 ^ bits.val)
        (Nat.mod_lt _ (by positivity))
      have hgib := hb8 (Storage.leValue (bytesOf gd.val) / 2 ^ (k.val * bits.val) % 2 ^ bits.val)
        (Nat.mod_lt _ (by positivity))
      rw [← hfi] at hfib
      rw [← hgi] at hgib
      have hcf : (core.convert.num.FromI32I8.from fi).val = fi.val := by simp
      have hcg : (core.convert.num.FromI32I8.from gi).val = gi.val := by simp
      step as ⟨s, hs⟩
      step as ⟨s1, hs1⟩
      step as ⟨sb, hsb⟩
      have hff : 0 ≤ fi.val * fi.val ∧ fi.val * fi.val ≤ 1024 := ⟨mul_self_nonneg _, by nlinarith [hfib.1, hfib.2]⟩
      have hgg : 0 ≤ gi.val * gi.val ∧ gi.val * gi.val ≤ 1024 := ⟨mul_self_nonneg _, by nlinarith [hgib.1, hgib.2]⟩
      step as ⟨i4, hi4⟩
      all_goals try (rw [hcf]; scalar_tac)
      step as ⟨i7, hi7⟩
      all_goals try (rw [hcg]; scalar_tac)
      step as ⟨i8, hi8⟩
      all_goals try (rw [hi4, hi7, hcf, hcg]; scalar_tac)
      have hi8v : i8.val = fi.val * fi.val + gi.val * gi.val := by rw [hi8, hi4, hi7, hcf, hcg]
      have hi8n : 0 ≤ i8.val ∧ i8.val ≤ 2048 := by rw [hi8v]; constructor <;> nlinarith
      have hi9 : (IScalar.hcast UScalarTy.U32 i8).val = i8.val.toNat := by
        rw [IScalar.hcast_val_eq, UScalarTy.U32_numBits_eq, Int.emod_eq_of_lt hi8n.1 (by omega)]
      step as ⟨norm1, hnorm1⟩
      all_goals try (rw [hi9]; scalar_tac)
      have hkb : k.val < bd.val.length := by simp only [Slice.length] at hbd; omega
      step as ⟨z, hz⟩
      step as ⟨s2, hs2⟩
      step as ⟨k1, hk1⟩
      try simp only [and_assoc]
      refine ⟨by rw [hs, Slice.set_length]; exact hal, by rw [hs1, Slice.set_length]; exact hbl,
        by rw [hs2, Slice.set_length]; exact hcl, by rw [hsb, Slice.set_length]; exact hel, by omega,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hk1, Nat.succ_mul]; exact hfr1
      · rw [hk1, Nat.succ_mul]; exact hgr1
      · rw [hnorm1, hk1, normSum_succ, ← hnm, hi9]
        push_cast
        rw [Int.toNat_of_nonneg hi8n.1, hi8v, hfiv, hgiv]
      · rw [hnorm1, hi9, hk1]; omega
      · intro m hm
        rw [hs, Slice.set_val_eq, i8_getD_set _ _ _ _ (by simp only [Slice.length] at hal; omega)]
        split_ifs with hmk
        · rw [hmk, hfiv]
        · exact ha m (by omega)
      · intro m hm
        rw [hs1, Slice.set_val_eq, i8_getD_set _ _ _ _ (by simp only [Slice.length] at hbl; omega)]
        split_ifs with hmk
        · rw [hmk, hgiv]
        · exact hb' m (by omega)
      · intro m hm
        rw [hs2, Slice.set_val_eq, i8_getD_set _ _ _ _ (by simp only [Slice.length] at hcl; omega)]
        split_ifs with hmk
        · rw [hmk, hz, hcastI8_val, byte_getD bd k.val hkb, hBS,
            signedBytesSpec_getD _ _ (by simp [FalconQ64.Refine.StorageAux.bytesOf_length]; omega)]
          congr 1
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkn]
        · exact hc' m (by omega)
      · intro m hm
        rw [hsb, Slice.set_val_eq, u8_getD_set _ _ _ _ (by simp only [Slice.length] at hel; omega)]
        split_ifs with hmk
        · rw [hmk, FalconQ64.Refine.StorageAux.hcastU8_twos, hfiv]
        · exact he' m (by omega)
    · rw [if_neg (by rw [UScalar.lt_equiv, Slice.len_val, hal]; exact hkn), WP.spec_ok]
      have hkn' : k.val = n := by omega
      rw [hkn'] at hnm ha hb' hc' he'
      refine ⟨hnm, ?_, ?_, ?_, hel, ?_⟩
      · exact map_val_ext _ _ (by rw [signedSpec_length]; exact hal) (by rw [signedSpec_length]; exact ha)
      · exact map_val_ext _ _ (by rw [signedSpec_length]; exact hbl) (by rw [signedSpec_length]; exact hb')
      · exact map_val_ext _ _ (by rw [hBSl]; exact hcl) (by rw [hBSl]; exact hc')
      · exact map_u8_ext _ _ (by rw [hFSl]; exact hel) (by rw [hFSl]; exact he')
  · exact ⟨hfl, hgl, hFl, hfbl, hi, hfr, hgr, hnorm, hnb, hf, hg, hF, hfb⟩

/-- `decode_secret(f_data, g_data, big_data, bits, f, g, big_f, f_bytes)` for `bits ∈ {5, 6}`: `f`
and `g` are the sign-extended `bits`-bit fields of `f_data` and `g_data` (`unpack_signed` on two
`BitReader`s), `F` is `big_data[i] as i8`, `f_bytes` receives the bytes `fi as u8` (stored in the
expanded key), and the returned `norm` is the squared norm of `(f, g)` (Spec `Gram.normSum`). -/
theorem decode_secret_spec (fd gd bd : Slice Std.U8) (bits : Std.U32) (f g F : Slice Std.I8)
    (fb : Slice Std.U8)
    (hb : bits.val = 5 ∨ bits.val = 6) (hn : f.length ≤ 1024) (hg : g.length = f.length)
    (hF : F.length = f.length) (hfb : fb.length = f.length) (hfd : f.length * bits.val ≤ 8 * fd.length)
    (hgd : f.length * bits.val ≤ 8 * gd.length) (hbd : f.length ≤ bd.length) :
    preparation.decode_secret fd gd bd bits f g F fb ⦃ r =>
      (r.1.val : ℤ) = Gram.normSum f.length (signedSpec (bytesOf fd.val) f.length bits.val)
          (signedSpec (bytesOf gd.val) f.length bits.val) ∧
        r.2.1.val.map (·.val) = signedSpec (bytesOf fd.val) f.length bits.val ∧
        r.2.2.1.val.map (·.val) = signedSpec (bytesOf gd.val) f.length bits.val ∧
        r.2.2.2.1.val.map (·.val) = signedBytesSpec ((bytesOf bd.val).take f.length) ∧
        r.2.2.2.2.length = f.length ∧
        bytesOf r.2.2.2.2.val = (signedSpec (bytesOf fd.val) f.length bits.val).map (Storage.twos 8) ⦄ := by
  unfold preparation.decode_secret
  have h0 : ∀ data : Slice Std.U8, ReaderAt data 0 { next := 0#usize, bits := 0#u32, count := 0#u32 } := by
    intro data; refine ⟨by simp, by simp, by simp [Nat.mod_one]⟩
  exact ds_loop_spec fd gd bd bits f.length hb hn hfd hgd hbd f g F fb _ _ 0#u32 0#usize rfl hg hF hfb
    (by simp) (by simpa using h0 fd) (by simpa using h0 gd) (by simp [Gram.normSum]) (by simp)
    (by intro k hk; simp at hk) (by intro k hk; simp at hk) (by intro k hk; simp at hk)
    (by intro k hk; simp at hk)
/-! ### `prepare_key_q64` -/

theorem twos_asSigned128 (w : ℕ) : Storage.twos 128 (asSigned 128 w) = w % 2 ^ 128 := by
  unfold Storage.twos asSigned
  have h1 : ((w % 2 ^ 128 : ℕ) : ℤ) < 2 ^ 128 := by exact_mod_cast Nat.mod_lt _ (by positivity)
  have h0 : (0 : ℤ) ≤ ((w % 2 ^ 128 : ℕ) : ℤ) := by positivity
  split_ifs
  · rw [Int.emod_eq_of_lt h0 h1]; simp; omega
  · rw [show ((w % 2 ^ 128 : ℕ) : ℤ) - 2 ^ 128 = ((w % 2 ^ 128 : ℕ) : ℤ) + (-1) * 2 ^ 128 by ring,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]; simp; omega

theorem nodeCell_asSigned (c : Bool) (w : ℕ) :
    Storage.nodeCell c (asSigned 128 w) = Storage.leBytes (Storage.slotBytes c) w := by
  rw [← FalconQ64.Math.Storage.nodeCell_wide, twos_asSigned128, ← FalconQ64.Math.Storage.leBytes_mod,
    Nat.mod_mod_of_dvd, FalconQ64.Math.Storage.leBytes_mod]
  rw [FalconQ64.Math.Storage.pow256]
  apply Nat.pow_dvd_pow
  cases c <;> simp [Storage.slotBytes]

theorem flatMap_len_const (W : ℕ) (l : List ℕ) (f : ℕ → List ℕ) (hf : ∀ x, (f x).length = W) :
    (l.flatMap f).length = W * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, hf]; ring

theorem flatMap_map_g {α β γ : Type} (l : List α) (f : α → β) (g : β → List γ) :
    (l.map f).flatMap g = l.flatMap (fun x => g (f x)) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem decodeInputs_shape (raw : List ℕ) (D : Decoded)
    (h : decodeInputs raw = some D) :
    (D.n = 512 ∧ D.logn = 9 ∨ D.n = 1024 ∧ D.logn = 10) ∧ D.f.length = D.n ∧ D.g.length = D.n ∧
      D.bigF.length = D.n ∧ D.field = fieldLen D.n ∧ raw.length = 1 + 2 * D.field + D.n + 64 := by
  unfold decodeInputs at h
  split at h
  all_goals first
    | (simp at h; done)
    | (unfold decodeAt at h
       dsimp only at h
       split_ifs at h with h1
       simp only [Option.some.injEq] at h
       subst h
       simp only [not_not] at h1
       refine ⟨by simp, ?_, ?_, ?_, by simp [fieldLen, KeyDomain.secretBits], by simp [h1]⟩ <;>
         simp [signedSpec, unpackSpec, signedBytesSpec, Storage.segment] <;> omega)

theorem getD_map_i8 (l : List Std.I8) (i : ℕ) : (l.map (·.val)).getD i 0 = (l.getD i 0#i8).val := by
  rcases lt_or_ge i l.length with h | h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none h]; rfl

theorem getD_map_i32 (l : List Std.I32) (i : ℕ) : (l.map (·.val)).getD i 0 = (l.getD i 0#i32).val := by
  rcases lt_or_ge i l.length with h | h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none h]; rfl

theorem twos_toSigned8 (b : ℕ) (hb : b < 256) : Storage.twos 8 (KeyDomain.toSigned 8 b) = b := by
  unfold Storage.twos KeyDomain.toSigned
  split_ifs with h
  · have : ((b : ℤ) % 2 ^ 8) = b := Int.emod_eq_of_lt (by positivity) (by push_cast; omega)
    rw [this]; simp
  · have : (((b : ℤ) - 2 ^ 8) % 2 ^ 8) = b := by
      rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl _),
        Int.emod_eq_of_lt (by positivity) (by push_cast; omega)]
    rw [this]; simp

theorem fromU32Bool_val (b : Bool) : (core.convert.num.FromU32Bool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

/-- `lift x` returns `x`. -/
theorem lift_triple {α : Type} (x : α) : lift x ⦃ r => r = x ⦄ := by
  simp [lift, WP.spec_ok]

/-! ### The fields of a decoded key -/

theorem decodeInputs_fields (raw : List ℕ) (D : Decoded) (h : decodeInputs raw = some D) (b : ℕ)
    (hb : b = 6 ∧ D.n = 512 ∨ b = 5 ∧ D.n = 1024) :
    D.field = D.n * b / 8 ∧ D.f = signedSpec (Storage.segment raw 1 D.field) D.n b ∧
      D.g = signedSpec (Storage.segment raw (1 + D.field) D.field) D.n b ∧
      D.bigF = signedBytesSpec (Storage.segment raw (1 + 2 * D.field) D.n) ∧
      D.hashed = raw.drop (1 + 2 * D.field + D.n) := by
  unfold decodeInputs at h
  split at h
  all_goals first
    | (simp at h; done)
    | (unfold decodeAt at h
       dsimp only at h
       split_ifs at h with h1
       simp only [Option.some.injEq] at h
       subst h
       rcases hb with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;> simp at hn ⊢)

/-! ### Writes into the expanded key

`expand_into` writes the expanded key in eight regions: the header byte, the public key, the bytes of
`f`, the bytes of `F`, the root cells, the tree words (leaves, then internal words), the stored hash
and the 40-byte seed. The bytes of the key are kept as the concatenation of the eight regions; a
write of a region replaces one entry (`write_seg`, `set0_seg`). -/

set_option hygiene false in
/-- `omega` with only the degree bounds of `expand_into_spec` left in the context: the side goals
there are closed arithmetic in `D.n`, `D.field`, `NN`, and the full context (many offset equations)
makes `omega` slow. -/
macro "omega_b" : tactic =>
  `(tactic| (clear * - hnle hnge hlogle hlogge hble hfldle hNNb hlogn hnbits; omega))

set_option hygiene false in
/-- `scalar_tac` with only the degree bounds of `expand_into_spec` left in the context. -/
macro "scalar_b" : tactic =>
  `(tactic| (clear * - hnle hnge hlogle hlogge hble hfldle hNNb hlogn hnbits; scalar_tac))

/-- A disjunction that `omega` and `scalar_tac` do not split (`rcases` still does): the proof of
`expand_into_spec` keeps several case distinctions on the degree in its context, and splitting on
all of them in every arithmetic side goal is exponential. -/
def OneOf (P Q : Prop) : Prop := P ∨ Q

/-- Lengths of the eight regions of the compact expanded key of degree `n = 2^logn`. -/
def keyLens (n logn : ℕ) : List ℕ := [1, 2 * n, n, n, 10 * n, 8 * n + 8 * Storage.numNodes logn, 64, 40]

/-- The regions `[a, a + l)` of `K` for consecutive lengths `l`. -/
def segs (K : List ℕ) : ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | a, l :: ls => Storage.segment K a l :: segs K (a + l) ls

theorem segs_spec (K : List ℕ) : ∀ (lens : List ℕ) (a : ℕ), a + lens.sum = K.length →
    (segs K a lens).flatten = K.drop a ∧ (segs K a lens).map List.length = lens
  | [], a, h => by
    refine ⟨?_, by simp [segs]⟩
    simp only [segs, List.flatten_nil]
    rw [List.drop_eq_nil_of_le (by simp at h; omega)]
  | l :: ls, a, h => by
    obtain ⟨h1, h2⟩ := segs_spec K ls (a + l) (by simp at h; omega)
    simp only [segs, List.flatten_cons, List.map_cons, h1, h2]
    refine ⟨?_, ?_⟩
    · unfold Storage.segment
      rw [show K.drop (a + l) = (K.drop a).drop l by simp [List.drop_drop, Nat.add_comm],
        List.take_append_drop]
    · congr 1; unfold Storage.segment; simp at h ⊢; omega

theorem write_seg (cs : List (List ℕ)) (lens : List ℕ) (hL : cs.map List.length = lens)
    (j : ℕ) (hj : j < lens.length) (o : ℕ) (ho : o = (lens.take j).sum) (Y : List ℕ)
    (hY : Y.length = lens[j]) :
    cs.flatten.setSlice! o Y = (cs.set j Y).flatten ∧ (cs.set j Y).map List.length = lens := by
  subst hL
  have hjc : j < cs.length := by simpa using hj
  have hY' : Y.length = cs[j].length := by simpa using hY
  set A := cs.take j with hA
  set c := cs[j] with hc
  set B := cs.drop (j + 1) with hB
  have hcs : cs = A ++ c :: B := by rw [hA, hc, hB, ← List.drop_eq_getElem_cons hjc, List.take_append_drop]
  have hAl : A.length = j := by simp [hA]; omega
  have hset : cs.set j Y = A ++ Y :: B := by
    conv_lhs => rw [hcs]
    rw [← hAl, List.set_append_right _ _ (le_refl _), Nat.sub_self, List.set_cons_zero]
  have ho' : o = A.flatten.length := by rw [ho, List.length_flatten, List.map_take]
  have e1 : cs.flatten = A.flatten ++ (c ++ B.flatten) := by
    conv_lhs => rw [hcs]
    simp
  have e2 : (cs.set j Y).flatten = A.flatten ++ (Y ++ B.flatten) := by rw [hset]; simp
  refine ⟨?_, ?_⟩
  · rw [e1, e2, ho', FalconQ64.Refine.StorageAux.setSlice_eq _ _ _ (by simp [hY'])]
    rw [List.take_left, List.drop_append, hY', List.drop_eq_nil_of_le (by omega),
      Nat.add_sub_cancel_left, List.drop_left]
    try simp
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_set]
    split_ifs with hij
    · subst hij; exact hY'
    · rfl

theorem set0_seg (cs : List (List ℕ)) (lens : List ℕ) (hL : cs.map List.length = lens)
    (h0 : 0 < lens.length) (h1 : lens[0] = 1) (v : ℕ) :
    cs.flatten.set 0 v = (cs.set 0 [v]).flatten ∧ (cs.set 0 [v]).map List.length = lens := by
  subst hL
  match cs, h0, h1 with
  | c :: rest, _, h1 =>
    have hc : c.length = 1 := by simpa using h1
    match c, hc with
    | [x], _ => simp

/-- Bytes of a write through an `index_mut` back function. -/
theorem bytesOf_setSlice (l s : List Std.U8) (o : ℕ) :
    bytesOf (l.setSlice! o s) = (bytesOf l).setSlice! o (bytesOf s) := by
  unfold bytesOf; rw [List.map_setSlice!]

theorem keyLens_take (n logn : ℕ) :
    ((keyLens n logn).take 1).sum = 1 ∧ ((keyLens n logn).take 2).sum = 1 + 2 * n ∧
    ((keyLens n logn).take 3).sum = 1 + 3 * n ∧ ((keyLens n logn).take 4).sum = 1 + 4 * n ∧
    ((keyLens n logn).take 5).sum = 1 + 14 * n ∧
    ((keyLens n logn).take 6).sum = 1 + 22 * n + 8 * Storage.numNodes logn ∧
    ((keyLens n logn).take 7).sum = 1 + 22 * n + 8 * Storage.numNodes logn + 64 ∧
    (keyLens n logn).sum = 1 + 22 * n + 8 * Storage.numNodes logn + 104 := by
  simp only [keyLens, List.take, List.sum_cons, List.sum_nil]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### `expand_into` -/

theorem tagOf_true : Storage.tagOf true = 112 := rfl

theorem bytesOf_set (l : List Std.U8) (i : ℕ) (v : Std.U8) :
    bytesOf (l.set i v) = (bytesOf l).set i v.val := by
  unfold bytesOf; rw [List.map_set]

theorem bytesOf_segment_raw (raw : Slice Std.U8) (a b : ℕ) :
    bytesOf (List.slice a b raw.val) = Storage.segment (bytesOf raw.val) a (b - a) :=
  FalconQ64.Refine.StorageAux.bytesOf_slice _ _ _

set_option maxHeartbeats 64000000 in
/-- **`expand_into`** after the argument checks: on a decoded key `D` (header and length accepted),
with a key buffer of the expanded length and workspace slices of the right lengths, it writes the
serialization of the Spec record `expand …` into the key buffer and returns `true` exactly when the
Spec expansion succeeds. -/
theorem expand_into_spec (xof : Xof) (hX : ShakeRefines xof) (raw key : Slice Std.U8)
    (logn : Std.Usize) (bits : Std.U32) (D : Decoded)
    (hD : decodeInputs (bytesOf raw.val) = some D) (hlogn : logn.val = D.logn)
    (hbits : bits.val = 6 ∧ D.n = 512 ∨ bits.val = 5 ∧ D.n = 1024)
    (hk : key.length = Storage.expandedKeyLen D.logn 8)
    (transforms scratch : Slice Std.U32) (pub : Slice Std.U16) (secret : Slice Std.I8)
    (coefficients : Slice Std.I32) (words : Slice Std.I128)
    (real : Slice (Std.Array Std.U32 3#usize)) (slots : Slice (Std.Array Std.I128 2#usize))
    (htr : transforms.length = 4 * D.n) (hscr : scratch.length = D.n) (hpb : pub.length = D.n)
    (hsec : secret.length = 3 * D.n) (hco : coefficients.length = D.n / 2 + D.n)
    (hwo : words.length = D.n / 2 + 2 * D.n) (hre : real.length = D.n / 2) (hsl : slots.length = D.n) :
    preparation.expand_into raw key logn bits transforms scratch pub secret coefficients words real slots ⦃ r =>
      r.2.1.length = key.length ∧
      (r.1 = true ↔ (expand codeTables true D.f D.g D.bigF D.hashed
        (expansionSeed xof (bytesOf raw.val) D.field)).isSome) ∧
      ∀ t, expand codeTables true D.f D.g D.bigF D.hashed (expansionSeed xof (bytesOf raw.val) D.field) =
        some t → bytesOf r.2.1.val = encode t ⦄ := by
  obtain ⟨hnl, hfl, hgl, hFl, hfld, hrl⟩ := decodeInputs_shape _ _ hD
  obtain ⟨hF8, hDf, hDg, hDF, hDh⟩ := decodeInputs_fields _ _ hD bits.val hbits
  have hb56 : bits.val = 5 ∨ bits.val = 6 := by rcases hbits with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  obtain ⟨dd, hdd, hdd9, hpow⟩ : ∃ dd, dd ≤ 10 ∧ 9 ≤ dd ∧ D.n = 2 ^ dd := by
    rcases hnl with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨9, by norm_num, le_rfl, by rw [h]; norm_num⟩
    · exact ⟨10, le_rfl, by norm_num, by rw [h]; norm_num⟩
  have hn2 : D.n = 512 ∨ D.n = 1024 := by rcases hnl with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hnle : D.n ≤ 1024 := by rcases hn2 with h | h <;> rw [h] <;> norm_num
  have hpl : 2 ^ D.logn = D.n := by rcases hnl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  have hlogn9 : D.logn = 9 ∨ D.logn = 10 := by rcases hnl with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hrawl : raw.length = 1 + 2 * D.field + D.n + 64 := by
    show raw.val.length = _
    rw [← FalconQ64.Refine.StorageAux.bytesOf_length]; exact hrl
  have hfld2 : D.field = 384 ∧ D.n = 512 ∨ D.field = 640 ∧ D.n = 1024 := by
    rcases hbits with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hF8, h1, h2] <;> simp
  have hNN : Storage.numNodes D.logn = (D.logn - 1) * (D.n / 4) := by unfold Storage.numNodes; rw [hpl]
  have hNNb : Storage.numNodes D.logn ≤ 2304 := by
    rw [hNN]; rcases hnl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  set NN := Storage.numNodes D.logn with hNNd
  obtain ⟨kt1, kt2, kt3, kt4, kt5, kt6, kt7, ktS⟩ := keyLens_take D.n D.logn
  rw [← hNNd] at kt6 kt7 ktS
  have hsize : key.length = 1 + 22 * D.n + 8 * NN + 104 := by
    rw [hk]; simp only [Storage.expandedKeyLen, Storage.leafOffset, Storage.rootOffset,
      Storage.rootCellBytes, hpl]; rw [hNN]; ring
  have hKlen : key.val.length = 1 + 22 * D.n + 8 * NN + 104 := hsize
  -- the key as eight regions
  obtain ⟨cs0, hK0, hL0⟩ : ∃ cs : List (List ℕ), bytesOf key.val = cs.flatten ∧
      cs.map List.length = keyLens D.n D.logn := by
    obtain ⟨h1, h2⟩ := segs_spec (bytesOf key.val) (keyLens D.n D.logn) 0
      (by rw [FalconQ64.Refine.StorageAux.bytesOf_length, ktS]; simp only [Nat.zero_add]; exact hKlen.symm)
    exact ⟨_, by rw [h1, List.drop_zero], h2⟩
  have hkl8 : (keyLens D.n D.logn).length = 8 := rfl
  -- linear bounds; the disjunctions are then hidden from `omega` (`OneOf`)
  have hlogle : D.logn ≤ 10 := by rcases hlogn9 with h | h <;> rw [h] <;> norm_num
  have hlogge : 9 ≤ D.logn := by rcases hlogn9 with h | h <;> rw [h] <;> norm_num
  have hnge : 512 ≤ D.n := by rcases hn2 with h | h <;> rw [h] <;> norm_num
  have hble : bits.val ≤ 6 := by rcases hb56 with h | h <;> rw [h] <;> norm_num
  have hfldle : D.field ≤ 640 := by rcases hfld2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> norm_num
  have hnbits : D.n * bits.val ≤ 5120 := by
    rcases hbits with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  replace hbits : OneOf _ _ := hbits
  replace hb56 : OneOf _ _ := hb56
  replace hnl : OneOf _ _ := hnl
  replace hn2 : OneOf _ _ := hn2
  replace hlogn9 : OneOf _ _ := hlogn9
  replace hfld2 : OneOf _ _ := hfld2
  -- the code
  unfold preparation.expand_into
  simp only [lift, bind_ok]
  step with FalconQ64.Refine.sto_shl_one_usize logn (by omega) as ⟨n, hn⟩
  have hnv : n.val = D.n := by rw [hn, hlogn, hpl]
  have hcb : (UScalar.cast UScalarTy.Usize bits).val = bits.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac
  step as ⟨i1, hi1⟩
  all_goals try (rw [hnv, hcb]; scalar_b)
  step as ⟨field, hfield⟩
  have hfv : field.val = D.field := by rw [hfield, hi1, hnv, hcb, hF8]
  have hcl : (UScalar.cast UScalarTy.U8 logn).val = D.logn := by
    rw [UScalar.cast_val_eq, hlogn]; apply Nat.mod_eq_of_lt; simp only [UScalarTy.U8_numBits_eq]; omega_b
  have hKT : (KEY_TAG : Std.U8).val = 112 := by simp [KEY_TAG]
  step as ⟨i3, hi3⟩
  all_goals try (rw [hKT, hcl]; scalar_b)
  have hi3v : i3.val = Storage.tagOf true + D.logn := by rw [hi3, hKT, hcl, tagOf_true]
  step as ⟨key1, hkey1⟩
  all_goals try (rw [hsize]; scalar_b)
  have hlenK : (Slice.len key).val = 1 + 22 * D.n + 8 * NN + 104 := by rw [Slice.len_val, hsize]
  step as ⟨i4, hi4⟩
  all_goals try (rw [hlenK]; scalar_b)
  step as ⟨i5, hi5⟩
  all_goals try (rw [hlenK]; scalar_b)
  have hi4v : i4.val = 1 + 22 * D.n + 8 * NN := by rw [hi4, hlenK]; omega_b
  have hi5v : i5.val = 1 + 22 * D.n + 8 * NN + 64 := by rw [hi5, hlenK]; omega_b
  have hk1l : key1.length = key.length := by rw [hkey1, Slice.set_length]
  step as ⟨s, back, hsv, hsl0, hback⟩
  all_goals try (rw [hi4v, hi5v]; omega_b)
  all_goals try (rw [hi5v, hk1l, hsize]; omega_b)
  step as ⟨i6, hi6⟩
  all_goals try (rw [hfv]; scalar_b)
  step as ⟨i7, hi7⟩
  all_goals try (rw [hi6, hfv]; scalar_b)
  step as ⟨i8, hi8⟩
  all_goals try (rw [hi7, hi6, hfv, hnv]; scalar_b)
  have hi8v : i8.val = 1 + 2 * D.field + D.n := by rw [hi8, hi7, hi6, hfv, hnv]
  step as ⟨s1, hs1v, hs1l⟩
  all_goals try (rw [hi8v, hrawl]; omega_b)
  have hsl64 : s.length = 64 := by rw [hsl0, hi5v, hi4v]; omega_b
  have hs1l64 : s1.length = 64 := by rw [hs1l, hi8v, hrawl]; omega_b
  step with core.slice.Slice.copy_from_slice.step_spec _ s s1 (by rw [hsl64, hs1l64]) as ⟨s2, hs2⟩
  step as ⟨i9, hi9⟩
  all_goals try (rw [hi6, hfv]; scalar_b)
  have hi9v : i9.val = 1 + 2 * D.field := by rw [hi9, hi6, hfv]
  step as ⟨s3, hs3v, hs3l⟩
  all_goals try (rw [hi9v]; omega_b)
  all_goals try (rw [hi9v, hrawl]; omega_b)
  obtain ⟨tail, htail, htailv⟩ := hX 40#usize s3
  step with FalconQ64.Refine.Tree.spec_of_eq htail as ⟨tail', htail'⟩
  subst tail'
  have hk2l : (back s2).length = key.length := by rw [hback]; simp [hk1l]
  step as ⟨s4, back1, h4v, h4l, h4b⟩
  all_goals try (rw [hi5v, hk2l, hsize]; omega_b)
  have hs4l40 : s4.length = 40 := by rw [h4l, hk2l, hsize, hi5v]; omega_b
  step with core.slice.Slice.copy_from_slice.step_spec _ s4 (Array.to_slice tail)
    (by rw [hs4l40]; simp [Slice.length]) as ⟨s6, hs6⟩
  -- the secret buffers
  step with core.slice.Slice.split_at_mut.spec secret n (by rw [hnv, hsec]; omega_b)
    as ⟨f, rest, sb, hf1, hf2, hf3, hf4, hf5⟩
  step with core.slice.Slice.split_at_mut.spec rest n (by rw [hf2, hsec, hnv]; omega_b)
    as ⟨g, bigf, sb1, hg1, hg2, hg3, hg4, hg5⟩
  step as ⟨i10, hi10⟩
  all_goals try (rw [hi6, hfv]; scalar_b)
  step as ⟨i11, hi11⟩
  all_goals try (rw [hi6, hfv]; scalar_b)
  step as ⟨i12, hi12⟩
  all_goals try (rw [hi11, hi6, hfv, hnv]; scalar_b)
  have hi10v : i10.val = 1 + 2 * D.field := by rw [hi10, hi6, hfv]
  have hi12v : i12.val = 1 + 2 * D.field + D.n := by rw [hi12, hi11, hi6, hfv, hnv]
  step as ⟨bd, hbdv, hbdl⟩
  all_goals try (rw [hi10v, hi12v]; omega_b)
  all_goals try (rw [hi12v, hrawl]; omega_b)
  step as ⟨i13, hi13⟩
  all_goals try (rw [hfv]; scalar_b)
  have hi13v : i13.val = 1 + D.field := by rw [hi13, hfv]
  step as ⟨s7, hs7v, hs7l⟩
  all_goals try (rw [hi13v]; omega_b)
  all_goals try (rw [hi13v, hrawl]; omega_b)
  step as ⟨i14, hi14⟩
  all_goals try (rw [hi6, hfv]; scalar_b)
  have hi14v : i14.val = 1 + 2 * D.field := by rw [hi14, hi6, hfv]
  step as ⟨s8, hs8v, hs8l⟩
  all_goals try (rw [hi13v, hi14v]; omega_b)
  all_goals try (rw [hi14v, hrawl]; omega_b)
  -- the bytes of f in the key
  have hk3l : (back1 s6).length = key.length := by
    show (back1 s6).val.length = key.val.length
    rw [h4b]; simp only [List.length_setSlice!]; exact hk2l
  step as ⟨i15, hi15⟩
  all_goals try (rw [hnv]; scalar_b)
  step as ⟨i16, hi16⟩
  all_goals try (rw [hi15, hnv]; scalar_b)
  step as ⟨i17, hi17⟩
  all_goals try (rw [hnv]; scalar_b)
  step as ⟨i18, hi18⟩
  all_goals try (rw [hi17, hnv]; scalar_b)
  have hi16v : i16.val = 1 + 2 * D.n := by rw [hi16, hi15, hnv]
  have hi18v : i18.val = 1 + 3 * D.n := by rw [hi18, hi17, hnv]
  step as ⟨s9, back2, h9v, h9l, h9b⟩
  all_goals try (rw [hi16v, hi18v]; omega_b)
  all_goals try (rw [hi18v, hk3l, hsize]; omega_b)
  have hfl' : f.length = D.n := by rw [hf1, hnv]
  have hgl' : g.length = D.n := by rw [hg1, hnv]
  have hbfl : bigf.length = D.n := by rw [hg2, hf2, hsec, hnv]; omega_b
  have hs9l : s9.length = D.n := by rw [h9l, hi18v, hi16v]; omega_b
  have hs7l' : s7.length = D.field := by rw [hs7l, hi13v]; omega_b
  have hs8l' : s8.length = D.field := by rw [hs8l, hi14v, hi13v]; omega_b
  have hbdl' : bd.length = D.n := by rw [hbdl, hi12v, hi10v]; omega_b
  have hfd8 : D.n * bits.val ≤ 8 * D.field := by
    rcases hbits with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hF8, h1, h2]
  step with decode_secret_spec s7 s8 bd bits f g bigf s9 hb56 (by rw [hfl']; exact hnle)
    (by rw [hgl', hfl']) (by rw [hbfl, hfl']) (by rw [hs9l, hfl'])
    (by rw [hfl', hs7l']; exact hfd8) (by rw [hfl', hs8l']; exact hfd8) (by rw [hfl', hbdl'])
    as ⟨norm, f1, g1, bigf1, s10, hN, hF1, hG1, hBF1, hs10l, hs10v⟩
  rw [hfl'] at hN hF1 hG1 hBF1 hs10l hs10v
  have hs7d : bytesOf s7.val = Storage.segment (bytesOf raw.val) 1 D.field := by
    rw [hs7v, bytesOf_segment_raw, hi13v]; congr 1; omega_b
  have hs8d : bytesOf s8.val = Storage.segment (bytesOf raw.val) (1 + D.field) D.field := by
    rw [hs8v, bytesOf_segment_raw, hi13v, hi14v]; congr 1; omega_b
  have hbdd : bytesOf bd.val = Storage.segment (bytesOf raw.val) (1 + 2 * D.field) D.n := by
    rw [hbdv, bytesOf_segment_raw, hi10v, hi12v]; congr 1; omega_b
  have hbdt : (bytesOf bd.val).take D.n = Storage.segment (bytesOf raw.val) (1 + 2 * D.field) D.n := by
    rw [List.take_of_length_le (by rw [FalconQ64.Refine.StorageAux.bytesOf_length]; exact le_of_eq hbdl'), hbdd]
  rw [hs7d, hs8d, ← hDf, ← hDg] at hN
  rw [hs7d, ← hDf] at hF1 hs10v
  rw [hs8d, ← hDg] at hG1
  rw [hbdt, ← hDF] at hBF1
  have hk4l : (back2 s10).length = key.length := by
    rw [h9b]; simp [hk3l]
  step as ⟨i19, hi19⟩
  all_goals try (rw [hi17, hnv]; scalar_b)
  step as ⟨i20, hi20⟩
  all_goals try (rw [hnv]; scalar_b)
  step as ⟨i21, hi21⟩
  all_goals try (rw [hi20, hnv]; scalar_b)
  have hi19v : i19.val = 1 + 3 * D.n := by rw [hi19, hi17, hnv]
  have hi21v : i21.val = 1 + 4 * D.n := by rw [hi21, hi20, hnv]
  step as ⟨s11, back3, h11v, h11l, h11b⟩
  all_goals try (rw [hi19v, hi21v]; omega_b)
  all_goals try (rw [hi21v, hk4l, hsize]; omega_b)
  have hs11l : s11.length = D.n := by rw [h11l, hi21v, hi19v]; omega_b
  step with core.slice.Slice.copy_from_slice.step_spec _ s11 bd (by rw [hs11l, hbdl']) as ⟨s12, hs12⟩
  -- the key after the five writes before the checks
  have hk5l : (back3 s12).length = key.length := by rw [h11b]; simp [hk4l]
  obtain ⟨hK1, hL1⟩ := set0_seg cs0 _ hL0 (by rw [hkl8]; omega_b) rfl i3.val
  have hK1' : bytesOf key1.val = (cs0.set 0 [i3.val]).flatten := by
    rw [hkey1, Slice.set_val_eq, bytesOf_set, hK0]; exact hK1
  obtain ⟨hK2, hL2⟩ := write_seg _ _ hL1 6 (by rw [hkl8]; omega_b) i4.val (by rw [hi4v, kt6])
    (bytesOf s1.val) (by rw [FalconQ64.Refine.StorageAux.bytesOf_length]; simp [keyLens]; exact hs1l64)
  have hK2' : bytesOf (back s2).val = ((cs0.set 0 [i3.val]).set 6 (bytesOf s1.val)).flatten := by
    have hb2 : (back s2).val = key1.val.setSlice! i4.val s2.val := by rw [hback, Slice.setSlice!_val]
    rw [hb2, bytesOf_setSlice, hK1', hs2]; exact hK2
  obtain ⟨hK3, hL3⟩ := write_seg _ _ hL2 7 (by rw [hkl8]; omega_b) i5.val (by rw [hi5v, kt7])
    (bytesOf tail.val) (by simp [keyLens, FalconQ64.Refine.StorageAux.bytesOf_length])
  have hK3' : bytesOf (back1 s6).val =
      (((cs0.set 0 [i3.val]).set 6 (bytesOf s1.val)).set 7 (bytesOf tail.val)).flatten := by
    have hb3 : (back1 s6).val = (back s2).val.setSlice! i5.val s6.val := by rw [h4b] <;> rfl
    rw [hb3, bytesOf_setSlice, hK2', hs6, Array.val_to_slice]; exact hK3
  obtain ⟨hK4, hL4⟩ := write_seg _ _ hL3 2 (by rw [hkl8]; omega_b) i16.val (by rw [hi16v, kt2])
    (bytesOf s10.val) (by rw [FalconQ64.Refine.StorageAux.bytesOf_length]; simp [keyLens]; exact hs10l)
  have hK4' : bytesOf (back2 s10).val =
      ((((cs0.set 0 [i3.val]).set 6 (bytesOf s1.val)).set 7 (bytesOf tail.val)).set 2
        (bytesOf s10.val)).flatten := by
    have hb4 : (back2 s10).val = (back1 s6).val.setSlice! i16.val s10.val := by rw [h9b, Slice.setSlice!_val]
    rw [hb4, bytesOf_setSlice, hK3']; exact hK4
  obtain ⟨hK5, hL5⟩ := write_seg _ _ hL4 3 (by rw [hkl8]; omega_b) i19.val (by rw [hi19v, kt3])
    (bytesOf bd.val) (by rw [FalconQ64.Refine.StorageAux.bytesOf_length]; simp [keyLens]; exact hbdl')
  have hK5' : bytesOf (back3 s12).val =
      (((((cs0.set 0 [i3.val]).set 6 (bytesOf s1.val)).set 7 (bytesOf tail.val)).set 2
        (bytesOf s10.val)).set 3 (bytesOf bd.val)).flatten := by
    have hb5 : (back3 s12).val = (back2 s10).val.setSlice! i19.val s12.val := by rw [h11b, Slice.setSlice!_val]
    rw [hb5, bytesOf_setSlice, hK4', hs12]; exact hK5
  -- bind_lifted and the checks
  have hdv8 : ∀ (l : List Std.I8), ∀ x ∈ l.map (·.val), -128 ≤ x ∧ x ≤ 127 := by
    intro l x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    constructor <;> scalar_tac
  have hf1l : f1.length = 2 ^ dd := by
    have := congrArg List.length hF1; simp only [List.length_map] at this
    show f1.val.length = _; rw [this, hfl, hpow]
  have hg1l : g1.length = 2 ^ dd := by
    have := congrArg List.length hG1; simp only [List.length_map] at this
    show g1.val.length = _; rw [this, hgl, hpow]
  have hbf1l : bigf1.length = 2 ^ dd := by
    have := congrArg List.length hBF1; simp only [List.length_map] at this
    show bigf1.val.length = _; rw [this, hFl, hpow]
  obtain ⟨⟨bl, wk, pvs⟩, hbl, hblv, hwkv, hpvsv, hwkl, hpvsl⟩ := FalconQ64.Refine.Gram.bind_lifted_spec
    f1 g1 bigf1 dd hdd hdd9 hf1l hg1l hbf1l transforms pub (by rw [htr, hpow]) (by rw [hpb, hpow])
  rw [hF1, hG1, hBF1] at hblv hwkv hpvsv
  simp only [hbl, bind_ok, uncurry_apply_pair]
  have hnorm' : (norm.val : ℤ) = Gram.normSum D.n D.f D.g := hN
  have hfb : (core.convert.num.FromU32Bool.from (norm ≥ 16823#u32)).val =
      if 16823 ≤ norm.val then 1 else 0 := by
    rw [fromU32Bool_val]
    by_cases hc : 16823 ≤ norm.val
    · rw [if_pos hc, if_pos (show decide (norm ≥ 16823#u32) = true by
        simp only [decide_eq_true_eq, ge_iff_le, UScalar.le_equiv]; simpa using hc)]
    · rw [if_neg hc, if_neg (show ¬ (decide (norm ≥ 16823#u32) = true) by
        simp only [decide_eq_true_eq, ge_iff_le, UScalar.le_equiv]; simpa using hc)]
  have hbad : ((bl ||| core.convert.num.FromU32Bool.from (norm ≥ 16823#u32)) != 0#u32) =
      decide ((Gram.bindLifted D.f D.g D.bigF).1 ≠ 0 ∨ Gram.normSum D.n D.f D.g > 16822) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
    have e1 : ((bl ||| core.convert.num.FromU32Bool.from (norm ≥ 16823#u32)) = 0#u32) ↔
        (bl.val = 0 ∧ norm.val < 16823) := by
      constructor
      · intro h
        have hv : (bl ||| core.convert.num.FromU32Bool.from (norm ≥ 16823#u32)).val = 0 := by
          rw [h]; rfl
        rw [UScalar.val_or, hfb] at hv
        have h0 := Nat.or_eq_zero_iff.mp hv
        refine ⟨h0.1, ?_⟩
        by_contra hc
        rw [if_pos (by omega)] at h0
        exact absurd h0.2 (by norm_num)
      · rintro ⟨h1, h2⟩
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_or, hfb, h1, if_neg (by omega)]
        first | rfl | simp
    rw [e1, hblv]
    have := hnorm'
    constructor <;> intro h <;> omega
  have hcross0 : Gram.strictCross D.f D.g D.bigF =
      if (Gram.bindLifted D.f D.g D.bigF).1 ≠ 0 ∨ Gram.normSum D.n D.f D.g > 16822 then none
      else some ((Gram.bindLifted D.f D.g D.bigF).2.2,
        Gram.crossCoefficients D.n (Gram.bindLifted D.f D.g D.bigF).2.1) := by
    rw [FalconQ64.Refine.Gram.strictCross_eq, hfl]
  by_cases hb : (Gram.bindLifted D.f D.g D.bigF).1 ≠ 0 ∨ Gram.normSum D.n D.f D.g > 16822
  · have hE : expand codeTables true D.f D.g D.bigF D.hashed (expansionSeed xof (bytesOf raw.val) D.field) =
        none := by
      unfold expand; rw [hcross0, if_pos hb]
    rw [if_pos (by rw [hbad]; simpa using hb), WP.spec_ok]
    refine ⟨hk5l, by simp [hE], by simp [hE]⟩
  rw [if_neg (by rw [hbad]; simpa using hb)]
  have hnormle : Gram.normSum D.n D.f D.g ≤ 16822 := by
    have h := hb; push_neg at h; exact h.2
  -- the public key
  step as ⟨i24, hi24⟩
  all_goals try (rw [hi15, hnv]; scalar_b)
  have hi24v : i24.val = 1 + 2 * D.n := by rw [hi24, hi15, hnv]
  step as ⟨s13, back4, h13v, h13l, h13b⟩
  all_goals try (rw [hi24v]; omega_b)
  all_goals try (rw [hi24v, hk5l, hsize]; omega_b)
  have hs13l : s13.length = 2 * D.n := by rw [h13l, hi24v]; omega_b
  have hpvsl' : pvs.length = D.n := by rw [hpvsl, hpow]
  obtain ⟨s14, hs14, hs14l, hs14v⟩ := FalconQ64.Refine.write_public_spec pvs s13 (by rw [hpvsl']; exact hnle)
    (by rw [hs13l, hpvsl'])
  rw [hs14]
  simp only [bind_ok]
  -- the Gram and cross coefficients
  step as ⟨i25, hi25⟩
  have hi25v : i25.val = D.n / 2 := by rw [hi25, hnv]
  step with core.slice.Slice.split_at_mut.spec coefficients i25 (by rw [hi25v, hco]; omega_b)
    as ⟨gram, cross, sb2, hgr1, hgr2, hgr3, hgr4, hgr5⟩
  obtain ⟨⟨scr1, gvs⟩, hgc, hgcv, hgcl⟩ := FalconQ64.Refine.Gram.gram_coefficients_spec
    f1 g1 bigf1 dd hdd hdd9 hf1l hg1l hbf1l wk scratch gram
    (by rw [hF1, hG1, hBF1]; exact hwkv) (by rw [hscr, hpow]) (by rw [hgr1, hi25v, hpow])
  rw [hF1, hG1, hBF1] at hgcv
  simp only [hgc, bind_ok, uncurry_apply_pair]
  obtain ⟨⟨wk2, cvs⟩, hcc, hccv, hccl⟩ := FalconQ64.Refine.Gram.cross_coefficients_spec
    f1 g1 bigf1 dd hdd hdd9 hf1l hg1l hbf1l wk cross
    (by rw [hF1, hG1, hBF1]; exact hwkv) (by rw [hgr2, hco, hi25v, ← hpow]; omega_b)
  rw [hF1, hG1, hBF1] at hccv
  simp only [hcc, bind_ok, uncurry_apply_pair]
  -- the spectrum
  step with core.slice.Slice.split_at_mut.spec words i25 (by rw [hi25v, hwo]; omega_b)
    as ⟨diagonal, rest1, sb3, hdg1, hdg2, hdg3, hdg4, hdg5⟩
  step with core.slice.Slice.split_at_mut.spec rest1 n (by rw [hnv, hdg2, hwo, hi25v]; omega_b)
    as ⟨roots, tree, sb4, hrt1, hrt2, hrt3, hrt4, hrt5⟩
  have hgvsl : gvs.length = D.n / 2 := by rw [hgcl, hpow]
  have hcvsl : cvs.length = D.n := by rw [hccl, hpow]
  have hgb : ∀ x ∈ gvs.val, |x.val| ≤ 16822 := by
    intro x hx
    have hx' : x.val ∈ gvs.val.map (·.val) := List.mem_map_of_mem hx
    rw [hgcv] at hx'
    obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx'
    have hA := Math.Gram.gramA_abs_le dd hdd hdd9 D.f D.g D.bigF
      (by rw [hfl, hpow]) (by rw [hgl, hpow]) (by rw [hFl, hpow])
      (by rw [← hF1]; exact hdv8 _) (by rw [← hG1]; exact hdv8 _) (by rw [← hBF1]; exact hdv8 _) j
    rw [List.getD_eq_getElem _ _ hj, hxj, ← hpow] at hA
    exact le_trans hA hnormle
  obtain ⟨bad, gg, dg, rt, re1, sl1, hev, hbad', hdg, hrt, -, -⟩ :=
    FalconQ64.Refine.Spectrum.evaluate_spec gvs cvs diagonal roots real slots D.n hn2 hgvsl hcvsl
      (by rw [hdg1, hi25v]) (by rw [hrt1, hnv]) hre hsl hgb
  unfold FalconQ64.Refine.Spectrum.readI32 at hbad' hdg hrt
  simp only [hev, bind_ok, uncurry_apply_pair]
  generalize hEv : Spectrum.evaluate Spectrum.twiddleTable Spectrum.selfadjConsts D.n
    (Nat.log2 D.n) (fun i => (gvs.val.getD i 0#i32).val) (fun i => (cvs.val.getD i 0#i32).val) = Ev
    at hbad' hdg hrt
  have hlogn2' : Nat.log2 D.n = D.logn := by rw [← hpl, Nat.log2_two_pow]
  have hEvE : Spectrum.evaluate codeTables.twiddle codeTables.selfadj D.n (Nat.log2 D.n)
      (fun i => (Gram.gramA D.n (Gram.bindLifted D.f D.g D.bigF).2.1).getD i 0)
      (fun i => (Gram.crossCoefficients D.n (Gram.bindLifted D.f D.g D.bigF).2.1).getD i 0) = Ev := by
    rw [← hEv]
    have hg' : Gram.gramA D.n (Gram.bindLifted D.f D.g D.bigF).2.1 = gvs.val.map (·.val) := by
      rw [hgcv, hpow]
    have hc' : Gram.crossCoefficients D.n (Gram.bindLifted D.f D.g D.bigF).2.1 = cvs.val.map (·.val) := by
      rw [hccv, hpow]
    simp only [hg', hc', getD_map_i32, codeTables]
  have hE1 : expand codeTables true D.f D.g D.bigF D.hashed (expansionSeed xof (bytesOf raw.val) D.field) =
      if Ev.bad then none else
        let tree := Tree.buildLayout codeTables.phase true Ev.diagonal
        if tree.bad then none else
          some { logn := Nat.log2 D.n, compact := true,
                 h := (Gram.bindLifted D.f D.g D.bigF).2.2.map Storage.hStored, f := D.f,
                 bigF := D.bigF, roots := Ev.roots, leaves := tree.leaves,
                 nodes := tree.nodes.map (asSigned 128), hashPub := D.hashed,
                 seed := expansionSeed xof (bytesOf raw.val) D.field } := by
    unfold expand
    rw [hcross0, if_neg hb]
    simp only [hfl, hEvE]
  by_cases hbz : (bad != 0#u32) = true
  · have hEvb : Ev.bad = true := by apply hbad'.mp; simpa using hbz
    have hE : expand codeTables true D.f D.g D.bigF D.hashed (expansionSeed xof (bytesOf raw.val) D.field) =
        none := by rw [hE1, if_pos hEvb]
    rw [if_pos hbz, WP.spec_ok]
    refine ⟨?_, by simp [hE], by simp [hE]⟩
    rw [h13b]; simp [hk5l]
  rw [if_neg hbz]
  have hEvb : Ev.bad = false := by
    cases hh : Ev.bad
    · rfl
    · exfalso; apply hbz; simpa using hbad'.mpr hh
  rw [hEvb, if_neg (by simp)] at hE1
  obtain ⟨hEd, hEr⟩ : Ev.diagonal.length = D.n / 2 ∧ Ev.roots.length = 2 * (D.n / 2) := by
    rw [← hEv]; unfold FalconQ64.Spec.Spectrum.evaluate FalconQ64.Spec.Spectrum.evaluateD
    exact ⟨by simp, by simp [two_mul]⟩
  have hn2' : 2 * (D.n / 2) = D.n := by rcases hn2 with h | h <;> rw [h]
  have hdgl : dg.length = D.n / 2 := by
    have := congrArg List.length hdg; simp only [List.length_map] at this
    show dg.val.length = _; rw [this, hEd]
  have hrtl : rt.length = D.n := by
    have := congrArg List.length hrt; simp only [List.length_map] at this
    show rt.val.length = _; rw [this, hEr, hn2']
  -- the root cells
  have hW : (WORD_BYTES : Std.Usize).val = 8 := by simp [WORD_BYTES]
  step with FalconQ64.Refine.sto_leaf_offset_triple n (by rw [hnv]; exact hnle) as ⟨leaf_start, hls⟩
  have hlsv : leaf_start.val = 1 + 14 * D.n := by
    rw [hls, hnv]; simp [Storage.leafOffset, Storage.rootOffset, Storage.rootCellBytes]; ring
  step with FalconQ64.Refine.sto_root_offset_triple n (by rw [hnv]; exact hnle) as ⟨i27, hi27⟩
  have hi27v : i27.val = 1 + 4 * D.n := by rw [hi27, hnv]; rfl
  have hk6l : (back4 s14).length = key.length := by rw [h13b]; simp [hk5l]
  step as ⟨s15, back5, h15v, h15l, h15b⟩
  all_goals try (rw [hi27v, hlsv]; omega_b)
  all_goals try (rw [hlsv, hk6l, hsize]; omega_b)
  have hs15l : s15.length = 10 * D.n := by rw [h15l, hlsv, hi27v]; omega_b
  have hrtl' : rt.length = D.n := hrtl
  obtain ⟨s16, hs16, hs16l, hs16v⟩ := FalconQ64.Refine.StorageAux.write_roots_spec rt s15
    (by rw [hrtl']; exact hnle) (by rw [hs15l, hrtl']; rfl)
  rw [hs16]
  simp only [bind_ok]
  step as ⟨i28, hi28⟩
  all_goals try (rw [hW, hnv]; scalar_b)
  step as ⟨node_start, hns⟩
  all_goals try (rw [hlsv, hi28, hW, hnv]; scalar_b)
  have hk7l : (back5 s16).length = key.length := by rw [h15b]; simp [hk6l]
  step as ⟨s17, back6, h17v, h17l, h17b⟩
  all_goals try (rw [hlsv, hi4v]; omega_b)
  all_goals try (rw [hi4v, hk7l, hsize]; omega_b)
  step as ⟨i29, hi29⟩
  all_goals try (rw [hns, hi28, hW, hnv]; scalar_b)
  have hi29v : i29.val = 8 * D.n := by rw [hi29, hns, hi28, hW, hnv]; omega_b
  have hs17l : s17.length = 8 * D.n + 8 * NN := by rw [h17l, hi4v, hlsv]; omega_b
  step with core.slice.Slice.split_at_mut.spec s17 i29 (by rw [hi29v, hs17l]; omega_b)
    as ⟨leaves, nodes, sb5, hl1, hl2, hl3, hl4, hl5⟩
  have hdgl' : dg.length = D.n / 2 := hdgl
  have hlog2 : Nat.log2 (2 * dg.length) = D.logn := by rw [hdgl', hn2', hlogn2']
  obtain ⟨b6, l6, n6, w6, hb6, hl6l, hn6l, hw6l, hb6v, hb6i⟩ := FalconQ64.Refine.Tree.build_spec dg leaves nodes
    tree (by rw [hdgl']; rcases hn2 with h | h <;> rw [h] <;> simp)
    (by rw [hl1, hi29v, hdgl', hn2'])
    (by rw [hl2, hs17l, hi29v, hlog2, ← hNNd]; omega_b)
    (by rw [hrt2, hdg2, hwo, hi25v, hdgl', hnv, hn2']; omega_b)
  rw [hdg] at hb6v hb6i
  simp only [hb6, bind_ok, uncurry_apply_pair, WP.spec_ok]
  have hTB : Tree.buildLayout codeTables.phase true Ev.diagonal = Tree.buildLayout Tree.phaseTable true Ev.diagonal := rfl
  by_cases hb60 : b6.val = 0
  · have htb : (Tree.buildLayout Tree.phaseTable true Ev.diagonal).bad = false := by
      cases hh : (Tree.buildLayout Tree.phaseTable true Ev.diagonal).bad
      · rfl
      · rw [hh] at hb6v; rw [hb60] at hb6v; simp at hb6v
    obtain ⟨hl6v, hn6v⟩ := hb6i hb60
    simp only [hTB, htb, Bool.false_eq_true, ↓reduceIte] at hE1
    have hb6z : b6 = 0#u32 := UScalar.eq_of_val_eq (by rw [hb60]; rfl)
    obtain ⟨hTL, hTN⟩ := Math.Theorem1.tree_shape Tree.phaseTable true Ev.diagonal
      (by rw [hEd]; rcases hn2 with h | h <;> rw [h] <;> simp)
    simp only [hEd, hn2', hlogn2'] at hTL hTN
    have hl6l' : l6.val.length = 8 * D.n := by
      have := congrArg List.length hl6v
      rw [FalconQ64.Refine.StorageAux.bytesOf_length, flatMap_len_const 8 _ _
        (fun x => FalconQ64.Math.Storage.leBytes_length _ _), hTL] at this
      exact this
    have hn6l' : n6.val.length = 8 * NN := by
      have := congrArg List.length hn6v
      rw [FalconQ64.Refine.StorageAux.bytesOf_length, flatMap_len_const 8 _ _
        (fun x => FalconQ64.Math.Storage.leBytes_length _ _), hTN] at this
      exact this
    obtain ⟨hsm1, hsm2⟩ := hl5 l6 n6 (by show l6.val.length = _; rw [hl6l', hi29v])
      (by show n6.val.length = _; rw [hn6l', hs17l, hi29v]; omega_b)
    refine ⟨?_, ?_, ?_⟩
    · show (back6 (sb5 (l6, n6))).length = key.length
      rw [h17b, Slice.setSlice!_length]; exact hk7l
    · simp [hE1, hb6z]
    intro t ht
    rw [hE1] at ht
    simp only [Option.some.injEq] at ht
    subst ht
    -- the three writes after the checks
    obtain ⟨hK6, hL6⟩ := write_seg _ _ hL5 1 (by rw [hkl8]; omega_b) 1 (by rw [kt1])
      (bytesOf s14.val) (by rw [FalconQ64.Refine.StorageAux.bytesOf_length]; simp [keyLens]; exact hs14l.trans hs13l)
    obtain ⟨hK7, hL7⟩ := write_seg _ _ hL6 4 (by rw [hkl8]; omega_b) i27.val (by rw [hi27v, kt4])
      (bytesOf s16.val) (by rw [FalconQ64.Refine.StorageAux.bytesOf_length]; simp [keyLens]; exact hs16l.trans hs15l)
    obtain ⟨hK8, hL8⟩ := write_seg _ _ hL7 5 (by rw [hkl8]; omega_b) leaf_start.val (by rw [hlsv, kt5])
      (bytesOf l6.val ++ bytesOf n6.val) (by simp [keyLens, FalconQ64.Refine.StorageAux.bytesOf_length, hl6l', hn6l']; try exact hNNd)
    have hfinal : bytesOf (back6 (sb5 (l6, n6))).val =
        (((((((((cs0.set 0 [i3.val]).set 6 (bytesOf s1.val)).set 7 (bytesOf tail.val)).set 2
          (bytesOf s10.val)).set 3 (bytesOf bd.val)).set 1 (bytesOf s14.val)).set 4 (bytesOf s16.val)).set 5
          (bytesOf l6.val ++ bytesOf n6.val))).flatten := by
      have hw6 : (back4 s14).val = (back3 s12).val.setSlice! 1 s14.val := by rw [h13b, Slice.setSlice!_val]
      have hw7 : (back5 s16).val = (back4 s14).val.setSlice! i27.val s16.val := by rw [h15b, Slice.setSlice!_val]
      have hw8 : (back6 (sb5 (l6, n6))).val = (back5 s16).val.setSlice! leaf_start.val (sb5 (l6, n6)).val := by
        rw [h17b, Slice.setSlice!_val]
      rw [hw8, bytesOf_setSlice, hw7, bytesOf_setSlice, hw6, bytesOf_setSlice, hK5', hK6, hK7, hsm1,
        FalconQ64.Refine.StorageAux.bytesOf_append]
      exact hK8
    rw [hfinal]
    have hcs8 : (((((((((cs0.set 0 [i3.val]).set 6 (bytesOf s1.val)).set 7 (bytesOf tail.val)).set 2
          (bytesOf s10.val)).set 3 (bytesOf bd.val)).set 1 (bytesOf s14.val)).set 4 (bytesOf s16.val)).set 5
          (bytesOf l6.val ++ bytesOf n6.val))) =
        [[i3.val], bytesOf s14.val, bytesOf s10.val, bytesOf bd.val, bytesOf s16.val,
          bytesOf l6.val ++ bytesOf n6.val, bytesOf s1.val, bytesOf tail.val] := by
      have h8 : cs0.length = 8 := by
        have := congrArg List.length hL0; rw [List.length_map] at this; rw [this]; rfl
      apply List.ext_getElem (by simp [h8])
      intro i h1 h2
      have hi8 : i < 8 := by simpa using h2
      simp only [List.getElem_set]
      interval_cases i <;> simp
    rw [hcs8]
    -- the pieces of the record
    have hs1d : bytesOf s1.val = D.hashed := by
      rw [hs1v, FalconQ64.Refine.StorageAux.bytesOf_drop, hi8v, hDh]
    have htd : bytesOf tail.val = expansionSeed xof (bytesOf raw.val) D.field := by
      rw [htailv, hs3v, bytesOf_segment_raw, hi9v]; unfold expansionSeed; congr 2; omega_b
    have hFraw : bytesOf bd.val = D.bigF.map (Storage.twos 8) := by
      rw [hbdd, hDF]
      unfold signedBytesSpec
      rw [List.map_map]
      conv_lhs => rw [← List.map_id (Storage.segment (bytesOf raw.val) (1 + 2 * D.field) D.n)]
      apply List.map_congr_left
      intro x hx
      have hx256 : x < 256 := FalconQ64.Refine.StorageAux.bytesOf_lt raw.val x
        (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      simp only [Function.comp, id]
      exact (twos_toSigned8 x hx256).symm
    have hpub : bytesOf s14.val = ((Gram.bindLifted D.f D.g D.bigF).2.2.map Storage.hStored).flatMap Storage.hCell := by
      rw [hs14v, ← hpvsv, List.map_map, flatMap_map_g]; rfl
    have hroots : bytesOf s16.val = Ev.roots.flatMap Storage.rootCell := by
      rw [hs16v, ← hrt, flatMap_map_g]
    rw [hs1d, htd, hFraw, hpub, hroots, hs10v, hl6v, hn6v, hi3v]
    unfold Storage.encode
    simp only [hlogn2', List.map_map, flatMap_map_g, Function.comp_def, nodeCell_asSigned]
    have hlc : Storage.leafCell true = Storage.leBytes 8 := by funext x; rfl
    have hsl8 : Storage.slotBytes true = 8 := rfl
    rw [hlc, hsl8]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, List.singleton_append]
    try rfl
  · have hbne : ¬ (b6 = 0#u32) := fun h => hb60 (by rw [h]; rfl)
    refine ⟨?_, ?_, ?_⟩
    · show (back6 (sb5 (l6, n6))).length = key.length
      rw [h17b, Slice.setSlice!_length]; exact hk7l
    · have htb : (Tree.buildLayout Tree.phaseTable true Ev.diagonal).bad = true := by
        cases hh : (Tree.buildLayout Tree.phaseTable true Ev.diagonal).bad
        · rw [hh] at hb6v; simp at hb6v; exact absurd hb6v hb60
        · rfl
      simp [hTB, htb] at hE1
      simp [hE1, hbne]
    · intro t ht
      have htb : (Tree.buildLayout Tree.phaseTable true Ev.diagonal).bad = true := by
        cases hh : (Tree.buildLayout Tree.phaseTable true Ev.diagonal).bad
        · rw [hh] at hb6v; simp at hb6v; exact absurd hb6v hb60
        · rfl
      simp [hTB, htb] at hE1
      simp [hE1] at ht

/-! ### The workspace -/

/-- The buffers of an `ExpandWorkspace` have the lengths of its degree `2^logn`, as
`ExpandWorkspace::new` makes them (the fields are private in Rust, so every workspace a caller
holds comes from `new`). -/
def WorkOK (w : preparation.ExpandWorkspace) : Prop :=
  w.transforms.length = 4 * 2 ^ w.logn.val ∧ w.scratch.length = 2 ^ w.logn.val ∧
  w.«public».length = 2 ^ w.logn.val ∧ w.secret.length = 3 * 2 ^ w.logn.val ∧
  w.coefficients.length = 2 ^ w.logn.val / 2 + 2 ^ w.logn.val ∧
  w.words.length = 2 ^ w.logn.val / 2 + 2 * 2 ^ w.logn.val ∧
  w.real.length = 2 ^ w.logn.val / 2 ∧ w.slots.length = 2 ^ w.logn.val

theorem deref_mut_eq {α : Type} (v : alloc.vec.Vec α) :
    lift (alloc.vec.Vec.deref_mut v) = ok (v.slice, fun s => ({ slice := s } : alloc.vec.Vec α)) := rfl

/-- Cloning an array whose entries clone to themselves. -/
theorem cloneArray_ok {T : Type} {N : Std.Usize} (ci : core.clone.Clone T) (a : Std.Array T N)
    (h : ∀ x ∈ a.val, ci.clone x = ok x) : (core.clone.CloneArray N ci).clone a = ok a := by
  obtain ⟨r, hr, he⟩ := FalconQ64.Refine.exists_ok_of_spec (core.array.CloneArray.clone_spec ci a h)
  rw [← he] at hr
  exact hr

set_option maxHeartbeats 4000000 in
/-- `ExpandWorkspace::new(logn)` for `logn ∈ {9, 10}`: a workspace of that degree. -/
theorem workspace_new_spec (logn : Std.Usize) (hl : logn.val = 9 ∨ logn.val = 10) :
    ∃ w, preparation.ExpandWorkspace.new logn = ok (some w) ∧ w.logn = logn ∧ WorkOK w := by
  have htr : preparation.ExpandWorkspace.new logn ⦃ r => ∃ w, r = some w ∧ w.logn = logn ∧ WorkOK w ⦄ := by
    unfold preparation.ExpandWorkspace.new
    have hpow : 2 ^ logn.val ≤ 1024 := by rcases hl with h | h <;> rw [h] <;> norm_num
    have h2 : 2 ≤ 2 ^ logn.val := by rcases hl with h | h <;> rw [h] <;> norm_num
    split
    · rename_i h9
      have : logn.val = 10 := by
        rcases hl with h | h
        · exfalso; simp only [bne_iff_ne, ne_eq] at h9; exact h9 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        · exact h
      rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [this]; rfl))]
      step with FalconQ64.Refine.sto_shl_one_usize logn (by omega) as ⟨n, hn⟩
      have hnb : n.val ≤ 1024 := by rw [hn]; exact hpow
      step as ⟨i, hi⟩
      step as ⟨v, hv1, hv2⟩
      step as ⟨v1, hv11, hv12⟩
      step as ⟨v2, hv21, hv22⟩
      step as ⟨i1, hi1⟩
      step as ⟨v3, hv31, hv32⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨v4, hv41, hv42⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨v5, hv51, hv52⟩
      step with alloc.vec.from_elem_spec _ _ _ (cloneArray_ok core.clone.CloneU32 (Array.repeat 3#usize 0#u32)
        (fun x _ => by first | rfl | simp [core.clone.CloneU32])) as ⟨v6, hv61, hv62⟩
      step with alloc.vec.from_elem_spec _ _ _ (cloneArray_ok core.clone.CloneI128 (Array.repeat 2#usize 0#i128)
        (fun x _ => by first | rfl | simp [core.clone.CloneI128])) as ⟨v7, hv71, hv72⟩
      try simp only [WP.spec_ok]
      refine ⟨_, rfl, rfl, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show v.length = 4 * 2 ^ logn.val; rw [hv2, hi, hn]
      · show v1.length = 2 ^ logn.val; rw [hv12, hn]
      · show v2.length = 2 ^ logn.val; rw [hv22, hn]
      · show v3.length = 3 * 2 ^ logn.val; rw [hv32, hi1, hn]
      · show v4.length = 2 ^ logn.val / 2 + 2 ^ logn.val; rw [hv42, hi3, hi2, hn]
      · show v5.length = 2 ^ logn.val / 2 + 2 * 2 ^ logn.val; rw [hv52, hi5, hi2, hi4, hn]
      · show v6.length = 2 ^ logn.val / 2; rw [hv62, hi2, hn]
      · show v7.length = 2 ^ logn.val; rw [hv72, hn]
    · rename_i h9
      step with FalconQ64.Refine.sto_shl_one_usize logn (by omega) as ⟨n, hn⟩
      have hnb : n.val ≤ 1024 := by rw [hn]; exact hpow
      step as ⟨i, hi⟩
      step as ⟨v, hv1, hv2⟩
      step as ⟨v1, hv11, hv12⟩
      step as ⟨v2, hv21, hv22⟩
      step as ⟨i1, hi1⟩
      step as ⟨v3, hv31, hv32⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨v4, hv41, hv42⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨v5, hv51, hv52⟩
      step with alloc.vec.from_elem_spec _ _ _ (cloneArray_ok core.clone.CloneU32 (Array.repeat 3#usize 0#u32)
        (fun x _ => by first | rfl | simp [core.clone.CloneU32])) as ⟨v6, hv61, hv62⟩
      step with alloc.vec.from_elem_spec _ _ _ (cloneArray_ok core.clone.CloneI128 (Array.repeat 2#usize 0#i128)
        (fun x _ => by first | rfl | simp [core.clone.CloneI128])) as ⟨v7, hv71, hv72⟩
      try simp only [WP.spec_ok]
      refine ⟨_, rfl, rfl, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show v.length = 4 * 2 ^ logn.val; rw [hv2, hi, hn]
      · show v1.length = 2 ^ logn.val; rw [hv12, hn]
      · show v2.length = 2 ^ logn.val; rw [hv22, hn]
      · show v3.length = 3 * 2 ^ logn.val; rw [hv32, hi1, hn]
      · show v4.length = 2 ^ logn.val / 2 + 2 ^ logn.val; rw [hv42, hi3, hi2, hn]
      · show v5.length = 2 ^ logn.val / 2 + 2 * 2 ^ logn.val; rw [hv52, hi5, hi2, hi4, hn]
      · show v6.length = 2 ^ logn.val / 2; rw [hv62, hi2, hn]
      · show v7.length = 2 ^ logn.val; rw [hv72, hn]
  obtain ⟨r, h1, w, rfl, h2, h3⟩ := FalconQ64.Refine.exists_ok_of_spec htr
  exact ⟨w, h1, h2, h3⟩

set_option maxHeartbeats 4000000 in
/-- `ExpandWorkspace::clear` returns. -/
theorem workspace_clear_ok (w : preparation.ExpandWorkspace) :
    ∃ w', preparation.ExpandWorkspace.clear w = ok w' := by
  have htr : preparation.ExpandWorkspace.clear w ⦃ _ => True ⦄ := by
    unfold preparation.ExpandWorkspace.clear
    simp only [deref_mut_eq, bind_ok, uncurry_apply_pair]
    step*
  obtain ⟨r, h1, -⟩ := FalconQ64.Refine.exists_ok_of_spec htr
  exact ⟨r, h1⟩

theorem slice_setSlice_zero {α : Type} (out : Slice α) (k : List α) (hk : k.length ≤ out.length) :
    (out.val.setSlice! 0 k).take k.length = k ∧
      (out.val.setSlice! 0 k).drop k.length = out.val.drop k.length := by
  rw [FalconQ64.Refine.StorageAux.setSlice_eq _ _ _ (by simpa using hk)]
  simp

/-! ### `prepare_key_q64_into` -/

theorem decodeInputs_cons (b0 : Std.U8) (rest : List Std.U8) :
    bytesOf (b0 :: rest) = b0.val :: bytesOf rest := rfl

/-- What `prepare_key_q64_into(raw, out, work)` guarantees: `out` keeps its length; if the
arguments are rejected (encoding, `out` shorter than the expanded key, a workspace of another
degree) the result is `false` and `out` is untouched; otherwise the bytes after the expanded key are
untouched, the result is `true` exactly when the Spec expansion succeeds, the expanded-key bytes are
the serialization of the Spec record, and they are zero when the expansion fails. -/
def IntoPost (xof : Xof) (raw out : Slice Std.U8) (work : preparation.ExpandWorkspace)
    (r : Bool × Slice Std.U8 × preparation.ExpandWorkspace) : Prop :=
  r.2.1.length = out.length ∧
  match decodeInputs (bytesOf raw.val) with
  | none => r.1 = false ∧ r.2.1 = out
  | some D =>
    if out.length < Storage.expandedKeyLen D.logn 8 ∨ work.logn.val ≠ D.logn then r.1 = false ∧ r.2.1 = out
    else
      r.2.1.val.drop (Storage.expandedKeyLen D.logn 8) = out.val.drop (Storage.expandedKeyLen D.logn 8) ∧
      (r.1 = true ↔ (prepare xof codeTables true (bytesOf raw.val)).isSome) ∧
      (∀ t, prepare xof codeTables true (bytesOf raw.val) = some t →
        bytesOf (r.2.1.val.take (Storage.expandedKeyLen D.logn 8)) = encode t) ∧
      (prepare xof codeTables true (bytesOf raw.val) = none →
        r.2.1.val.take (Storage.expandedKeyLen D.logn 8) =
          List.replicate (Storage.expandedKeyLen D.logn 8) 0#u8)

set_option maxHeartbeats 16000000 in
/-- **Refinement of `prepare_key_q64_into`** (the C `falcon_prepare_q64_tmp`): for every input, output
buffer and workspace made by `ExpandWorkspace::new`, the extracted function returns `ok` and
satisfies `IntoPost`. -/
theorem prepare_key_q64_into_spec (xof : Xof) (hX : ShakeRefines xof) (raw out : Slice Std.U8)
    (work : preparation.ExpandWorkspace) (hW : WorkOK work) :
    preparation.prepare_key_q64_into raw out work ⦃ r => IntoPost xof raw out work r ⦄ := by
  unfold preparation.prepare_key_q64_into
  rcases hraw : raw.val with _ | ⟨b0, rest⟩
  · simp only [core.slice.Slice.first, hraw, List.head?_nil, bind_ok, WP.spec_ok]
    unfold IntoPost
    rw [hraw]
    exact ⟨rfl, rfl, rfl⟩
  · simp only [core.slice.Slice.first, hraw, List.head?_cons, bind_ok]
    by_cases h89 : b0 = 89#u8
    · subst h89
      split
      case h_1 =>
        have hD' : decodeInputs (bytesOf (89#u8 :: rest)) = decodeAt 512 9 6 (bytesOf (89#u8 :: rest)) := by
          unfold decodeInputs; rfl
        have hRl : (bytesOf (89#u8 :: rest)).length = raw.length := by rw [← hraw]; simp [bytesOf]
        step with lift_triple as ⟨c6, hc6⟩
        have hc6v : c6.val = 6 := by rw [hc6]; simp
        step as ⟨i1, hi1⟩
        step as ⟨field, hfield⟩
        have vfield : field.val = 384 := by rw [hfield, hi1, hc6v]
        step with FalconQ64.Refine.StorageAux.expanded_key_len_triple 9#usize (by simp) as ⟨size, hsize⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        have vi6 : i6.val = 1345 := by rw [hi6, hi5, hi4, hi3, vfield]
        have hszv : size.val = Storage.expandedKeyLen 9 8 := hsize
        by_cases hL : (raw.len != i6) = true
        · rw [if_pos hL, WP.spec_ok]
          have hne : (bytesOf (89#u8 :: rest)).length ≠ 1 + 2 * (512 * 6 / 8) + 512 + 64 := by
            rw [hRl]; intro h; simp only [bne_iff_ne, ne_eq] at hL; apply hL
            apply UScalar.eq_of_val_eq; rw [vi6, Slice.len_val, h]
          unfold IntoPost
          rw [hraw, hD']
          unfold decodeAt
          rw [if_pos hne]
          exact ⟨rfl, rfl, rfl⟩
        rw [if_neg hL]
        have hrl : raw.length = 1345 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hL
          have := congrArg UScalar.val hL; rw [vi6, Slice.len_val] at this; exact this
        obtain ⟨D, hD, hDn, hDl⟩ : ∃ D : Decoded, decodeInputs (bytesOf raw.val) = some D ∧ D.n = 512 ∧
            D.logn = 9 := by
          rw [hraw, hD']; unfold decodeAt
          rw [if_neg (by rw [hRl, hrl]; norm_num)]
          exact ⟨_, rfl, rfl, rfl⟩
        have hP : prepare xof codeTables true (bytesOf raw.val) =
            expand codeTables true D.f D.g D.bigF D.hashed (expansionSeed xof (bytesOf raw.val) D.field) := by
          unfold prepare; rw [hD]
        have hpost : ∀ r, IntoPost xof raw out work r ↔ (r.2.1.length = out.length ∧
            if out.length < Storage.expandedKeyLen 9 8 ∨ work.logn.val ≠ 9 then r.1 = false ∧ r.2.1 = out
            else
              r.2.1.val.drop (Storage.expandedKeyLen 9 8) = out.val.drop (Storage.expandedKeyLen 9 8) ∧
              (r.1 = true ↔ (prepare xof codeTables true (bytesOf raw.val)).isSome) ∧
              (∀ t, prepare xof codeTables true (bytesOf raw.val) = some t →
                bytesOf (r.2.1.val.take (Storage.expandedKeyLen 9 8)) = encode t) ∧
              (prepare xof codeTables true (bytesOf raw.val) = none →
                r.2.1.val.take (Storage.expandedKeyLen 9 8) = List.replicate (Storage.expandedKeyLen 9 8) 0#u8)) := by
          intro r; unfold IntoPost; rw [hD]; simp only [hDl]
        by_cases ho : out.len < size
        · rw [if_pos ho, WP.spec_ok, hpost]
          have : out.length < Storage.expandedKeyLen 9 8 := by
            have h := ho; rw [UScalar.lt_equiv, Slice.len_val, hszv] at h; exact h
          refine ⟨rfl, ?_⟩
          rw [if_pos (Or.inl this)]
          exact ⟨rfl, rfl⟩
        rw [if_neg ho]
        have hol : Storage.expandedKeyLen 9 8 ≤ out.length := by
          have h := ho; rw [UScalar.lt_equiv, Slice.len_val, hszv] at h; omega
        by_cases hw9 : (work.logn != 9#usize) = true
        · rw [if_pos hw9, WP.spec_ok, hpost]
          have : work.logn.val ≠ 9 := by
            intro h; simp only [bne_iff_ne, ne_eq] at hw9; exact hw9 (UScalar.eq_of_val_eq (by rw [h]; rfl))
          refine ⟨rfl, ?_⟩
          rw [if_pos (Or.inr this)]
          exact ⟨rfl, rfl⟩
        rw [if_neg hw9]
        have hwl : work.logn.val = 9 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hw9; rw [hw9]; rfl
        obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := hW
        rw [hwl] at w1 w2 w3 w4 w5 w6 w7 w8
        step as ⟨key, back, hkv, hkl, hkb⟩
        all_goals try (rw [hszv]; exact hol)
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.transforms) as ⟨s0, b0', h0⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.scratch) as ⟨s1, b1', h1⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.«public») as ⟨s2, b2', h2⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.secret) as ⟨s3, b3', h3⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.coefficients) as ⟨s4, b4', h4⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.words) as ⟨s5, b5', h5⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.real) as ⟨s6, b6', h6⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.slots) as ⟨s7, b7', h7⟩
        rename_i e0 e1 e2 e3 e4 e5 e6 e7
        subst h0 h1 h2 h3 h4 h5 h6 h7 e0 e1 e2 e3 e4 e5 e6 e7
        step with expand_into_spec xof hX raw key 9#usize 6#u32 D hD (by rw [hDl]; rfl) (Or.inl ⟨rfl, hDn⟩)
          (by rw [hkl, hszv, hDl]) work.transforms.slice work.scratch.slice work.«public».slice
          work.secret.slice work.coefficients.slice work.words.slice work.real.slice work.slots.slice
          (by rw [hDn]; exact w1) (by rw [hDn]; exact w2) (by rw [hDn]; exact w3) (by rw [hDn]; exact w4)
          (by rw [hDn]; exact w5) (by rw [hDn]; exact w6) (by rw [hDn]; exact w7) (by rw [hDn]; exact w8)
          as ⟨written, key1, t0, t1, t2, t3, t4, t5, t6, t7, hx1, hx2, hx3⟩
        rw [← hP] at hx2 hx3
        have hk1l : key1.length = Storage.expandedKeyLen 9 8 := by rw [hx1, hkl, hszv]
        have hnot : ¬ (out.length < Storage.expandedKeyLen 9 8 ∨ work.logn.val ≠ 9) := by
          push_neg; exact ⟨hol, hwl⟩
        split
        · rename_i hwr
          rw [WP.spec_ok, hpost, if_neg hnot]
          have hbv : (back key1).val = out.val.setSlice! 0 key1.val := hkb key1
          obtain ⟨ht, hd⟩ := slice_setSlice_zero out key1.val (by rw [show key1.val.length = key1.length from rfl, hk1l]; exact hol)
          rw [show key1.val.length = key1.length from rfl, hk1l] at ht hd
          refine ⟨by show (back key1).val.length = out.val.length; rw [hbv]; simp, ?_, ?_, ?_, ?_⟩
          · rw [hbv, hd]
          · exact hx2
          · intro t ht'; rw [hbv, ht]; exact hx3 t ht'
          · intro hn; exfalso; have := hx2.mp hwr; rw [hn] at this; simp at this
        · rename_i hwr
          step with FalconQ64.Refine.clear_words_spec as ⟨key2, hk2v, hk2l⟩
          rw [hpost, if_neg hnot]
          have hbv : (back key2).val = out.val.setSlice! 0 key2.val := hkb key2
          have hk2l' : key2.length = Storage.expandedKeyLen 9 8 := by rw [hk2l, hk1l]
          obtain ⟨ht, hd⟩ := slice_setSlice_zero out key2.val (by rw [show key2.val.length = key2.length from rfl, hk2l']; exact hol)
          rw [show key2.val.length = key2.length from rfl, hk2l'] at ht hd
          have hnone : prepare xof codeTables true (bytesOf raw.val) = none := by
            cases h : prepare xof codeTables true (bytesOf raw.val)
            · rfl
            · exfalso; apply hwr; apply hx2.mpr; rw [h]; rfl
          refine ⟨by show (back key2).val.length = out.val.length; rw [hbv]; simp, ?_, ?_, ?_, ?_⟩
          · rw [hbv, hd]
          · rw [hnone]; simp [hwr]
          · intro t ht'; rw [hnone] at ht'; simp at ht'
          · intro _; rw [hbv, ht, hk2v, hk1l]
      all_goals (exfalso; simp_all (config := {decide := true}))
    by_cases h90 : b0 = 90#u8
    · subst h90
      split
      case h_2 =>
        have hD' : decodeInputs (bytesOf (90#u8 :: rest)) = decodeAt 1024 10 5 (bytesOf (90#u8 :: rest)) := by
          unfold decodeInputs; rfl
        have hRl : (bytesOf (90#u8 :: rest)).length = raw.length := by rw [← hraw]; simp [bytesOf]
        step with lift_triple as ⟨c6, hc6⟩
        have hc6v : c6.val = 5 := by rw [hc6]; simp
        step as ⟨i1, hi1⟩
        step as ⟨field, hfield⟩
        have vfield : field.val = 640 := by rw [hfield, hi1, hc6v]
        step with FalconQ64.Refine.StorageAux.expanded_key_len_triple 10#usize (by simp) as ⟨size, hsize⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        have vi6 : i6.val = 2369 := by rw [hi6, hi5, hi4, hi3, vfield]
        have hszv : size.val = Storage.expandedKeyLen 10 8 := hsize
        by_cases hL : (raw.len != i6) = true
        · rw [if_pos hL, WP.spec_ok]
          have hne : (bytesOf (90#u8 :: rest)).length ≠ 1 + 2 * (1024 * 5 / 8) + 1024 + 64 := by
            rw [hRl]; intro h; simp only [bne_iff_ne, ne_eq] at hL; apply hL
            apply UScalar.eq_of_val_eq; rw [vi6, Slice.len_val, h]
          unfold IntoPost
          rw [hraw, hD']
          unfold decodeAt
          rw [if_pos hne]
          exact ⟨rfl, rfl, rfl⟩
        rw [if_neg hL]
        have hrl : raw.length = 2369 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hL
          have := congrArg UScalar.val hL; rw [vi6, Slice.len_val] at this; exact this
        obtain ⟨D, hD, hDn, hDl⟩ : ∃ D : Decoded, decodeInputs (bytesOf raw.val) = some D ∧ D.n = 1024 ∧
            D.logn = 10 := by
          rw [hraw, hD']; unfold decodeAt
          rw [if_neg (by rw [hRl, hrl]; norm_num)]
          exact ⟨_, rfl, rfl, rfl⟩
        have hP : prepare xof codeTables true (bytesOf raw.val) =
            expand codeTables true D.f D.g D.bigF D.hashed (expansionSeed xof (bytesOf raw.val) D.field) := by
          unfold prepare; rw [hD]
        have hpost : ∀ r, IntoPost xof raw out work r ↔ (r.2.1.length = out.length ∧
            if out.length < Storage.expandedKeyLen 10 8 ∨ work.logn.val ≠ 10 then r.1 = false ∧ r.2.1 = out
            else
              r.2.1.val.drop (Storage.expandedKeyLen 10 8) = out.val.drop (Storage.expandedKeyLen 10 8) ∧
              (r.1 = true ↔ (prepare xof codeTables true (bytesOf raw.val)).isSome) ∧
              (∀ t, prepare xof codeTables true (bytesOf raw.val) = some t →
                bytesOf (r.2.1.val.take (Storage.expandedKeyLen 10 8)) = encode t) ∧
              (prepare xof codeTables true (bytesOf raw.val) = none →
                r.2.1.val.take (Storage.expandedKeyLen 10 8) = List.replicate (Storage.expandedKeyLen 10 8) 0#u8)) := by
          intro r; unfold IntoPost; rw [hD]; simp only [hDl]
        by_cases ho : out.len < size
        · rw [if_pos ho, WP.spec_ok, hpost]
          have : out.length < Storage.expandedKeyLen 10 8 := by
            have h := ho; rw [UScalar.lt_equiv, Slice.len_val, hszv] at h; exact h
          refine ⟨rfl, ?_⟩
          rw [if_pos (Or.inl this)]
          exact ⟨rfl, rfl⟩
        rw [if_neg ho]
        have hol : Storage.expandedKeyLen 10 8 ≤ out.length := by
          have h := ho; rw [UScalar.lt_equiv, Slice.len_val, hszv] at h; omega
        by_cases hw9 : (work.logn != 10#usize) = true
        · rw [if_pos hw9, WP.spec_ok, hpost]
          have : work.logn.val ≠ 10 := by
            intro h; simp only [bne_iff_ne, ne_eq] at hw9; exact hw9 (UScalar.eq_of_val_eq (by rw [h]; rfl))
          refine ⟨rfl, ?_⟩
          rw [if_pos (Or.inr this)]
          exact ⟨rfl, rfl⟩
        rw [if_neg hw9]
        have hwl : work.logn.val = 10 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hw9; rw [hw9]; rfl
        obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := hW
        rw [hwl] at w1 w2 w3 w4 w5 w6 w7 w8
        step as ⟨key, back, hkv, hkl, hkb⟩
        all_goals try (rw [hszv]; exact hol)
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.transforms) as ⟨s0, b0', h0⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.scratch) as ⟨s1, b1', h1⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.«public») as ⟨s2, b2', h2⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.secret) as ⟨s3, b3', h3⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.coefficients) as ⟨s4, b4', h4⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.words) as ⟨s5, b5', h5⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.real) as ⟨s6, b6', h6⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq work.slots) as ⟨s7, b7', h7⟩
        rename_i e0 e1 e2 e3 e4 e5 e6 e7
        subst h0 h1 h2 h3 h4 h5 h6 h7 e0 e1 e2 e3 e4 e5 e6 e7
        step with expand_into_spec xof hX raw key 10#usize 5#u32 D hD (by rw [hDl]; rfl) (Or.inr ⟨rfl, hDn⟩)
          (by rw [hkl, hszv, hDl]) work.transforms.slice work.scratch.slice work.«public».slice
          work.secret.slice work.coefficients.slice work.words.slice work.real.slice work.slots.slice
          (by rw [hDn]; exact w1) (by rw [hDn]; exact w2) (by rw [hDn]; exact w3) (by rw [hDn]; exact w4)
          (by rw [hDn]; exact w5) (by rw [hDn]; exact w6) (by rw [hDn]; exact w7) (by rw [hDn]; exact w8)
          as ⟨written, key1, t0, t1, t2, t3, t4, t5, t6, t7, hx1, hx2, hx3⟩
        rw [← hP] at hx2 hx3
        have hk1l : key1.length = Storage.expandedKeyLen 10 8 := by rw [hx1, hkl, hszv]
        have hnot : ¬ (out.length < Storage.expandedKeyLen 10 8 ∨ work.logn.val ≠ 10) := by
          push_neg; exact ⟨hol, hwl⟩
        split
        · rename_i hwr
          rw [WP.spec_ok, hpost, if_neg hnot]
          have hbv : (back key1).val = out.val.setSlice! 0 key1.val := hkb key1
          obtain ⟨ht, hd⟩ := slice_setSlice_zero out key1.val (by rw [show key1.val.length = key1.length from rfl, hk1l]; exact hol)
          rw [show key1.val.length = key1.length from rfl, hk1l] at ht hd
          refine ⟨by show (back key1).val.length = out.val.length; rw [hbv]; simp, ?_, ?_, ?_, ?_⟩
          · rw [hbv, hd]
          · exact hx2
          · intro t ht'; rw [hbv, ht]; exact hx3 t ht'
          · intro hn; exfalso; have := hx2.mp hwr; rw [hn] at this; simp at this
        · rename_i hwr
          step with FalconQ64.Refine.clear_words_spec as ⟨key2, hk2v, hk2l⟩
          rw [hpost, if_neg hnot]
          have hbv : (back key2).val = out.val.setSlice! 0 key2.val := hkb key2
          have hk2l' : key2.length = Storage.expandedKeyLen 10 8 := by rw [hk2l, hk1l]
          obtain ⟨ht, hd⟩ := slice_setSlice_zero out key2.val (by rw [show key2.val.length = key2.length from rfl, hk2l']; exact hol)
          rw [show key2.val.length = key2.length from rfl, hk2l'] at ht hd
          have hnone : prepare xof codeTables true (bytesOf raw.val) = none := by
            cases h : prepare xof codeTables true (bytesOf raw.val)
            · rfl
            · exfalso; apply hwr; apply hx2.mpr; rw [h]; rfl
          refine ⟨by show (back key2).val.length = out.val.length; rw [hbv]; simp, ?_, ?_, ?_, ?_⟩
          · rw [hbv, hd]
          · rw [hnone]; simp [hwr]
          · intro t ht'; rw [hnone] at ht'; simp at ht'
          · intro _; rw [hbv, ht, hk2v, hk1l]
      all_goals (exfalso; simp_all (config := {decide := true}))
    · split
      all_goals first
        | (exfalso; simp_all (config := {decide := true}); done)
        | (rw [WP.spec_ok]
           unfold IntoPost
           rw [hraw]
           have hne : decodeInputs (bytesOf (b0 :: rest)) = none := by
             unfold decodeInputs
             rw [decodeInputs_cons]
             simp only [List.head?_cons]
             have h1 : b0.val ≠ 89 := fun h => h89 (UScalar.eq_of_val_eq (by rw [h]; rfl))
             have h2 : b0.val ≠ 90 := fun h => h90 (UScalar.eq_of_val_eq (by rw [h]; rfl))
             split <;> simp_all
           rw [hne]
           exact ⟨rfl, rfl, rfl⟩)

/-! ### `prepare_key_q64` (the wrapper) -/

set_option maxHeartbeats 8000000 in
/-- The extracted `prepare_key_q64` returns `ok`, `None` exactly when the Spec expansion fails,
and otherwise the serialization of the Spec record (compact format). -/
theorem pk_spec (xof : Xof) (hX : ShakeRefines xof) (raw : Slice Std.U8) :
    preparation.prepare_key_q64 raw ⦃ r =>
      r.map (fun v => bytesOf v.val) =
        (prepare xof codeTables true (bytesOf raw.val)).map encode ⦄ := by
  unfold preparation.prepare_key_q64
  rcases hraw : raw.val with _ | ⟨b0, rest⟩
  · simp only [core.slice.Slice.first, hraw, List.head?_nil, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, prepare,
      decodeInputs, bytesOf]
  · simp only [core.slice.Slice.first, hraw, List.head?_cons, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    have hB : bytesOf raw.val = b0.val :: bytesOf rest := by rw [hraw]; rfl
    by_cases h89 : b0 = 89#u8
    · subst h89
      split
      case h_1 =>
        rw [← hraw]
        have hRl : raw.length = (bytesOf raw.val).length := by simp [bytesOf]
        step with FalconQ64.Refine.sto_shl_one_usize 9#usize (by simp) as ⟨n, hn⟩
        have hnv : n.val = 512 := by rw [hn]; rfl
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        have vi6 : i6.val = 1345 := by rw [hi6, hi5, hi4, hi3, hi2, hi1, hnv]
        have hD' : decodeInputs (bytesOf raw.val) = decodeAt 512 9 6 (bytesOf raw.val) := by
          rw [hB]; unfold decodeInputs; rfl
        by_cases hL : (raw.len != i6) = true
        · rw [if_pos hL, WP.spec_ok]
          have hne : decodeInputs (bytesOf raw.val) = none := by
            rw [hD']; unfold decodeAt
            rw [if_pos]
            rw [← hRl]; intro h; simp only [bne_iff_ne, ne_eq] at hL; apply hL
            apply UScalar.eq_of_val_eq; rw [vi6, Slice.len_val, h]
          unfold prepare; rw [hne]; rfl
        rw [if_neg hL]
        have hrl : raw.length = 1345 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hL
          have := congrArg UScalar.val hL; rw [vi6, Slice.len_val] at this; exact this
        obtain ⟨w, hw, hwl, hW⟩ := workspace_new_spec 9#usize (by simp)
        rw [hw]
        simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
        step with FalconQ64.Refine.StorageAux.expanded_key_len_triple 9#usize (by simp) as ⟨size, hsize⟩
        step with alloc.vec.from_elem_spec as ⟨outv, hov, hol⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq outv) as ⟨so, bo, hso⟩
        rename_i hbo
        subst hso hbo
        step with prepare_key_q64_into_spec xof hX raw outv.slice w hW as ⟨written, s1, val2, hip⟩
        obtain ⟨wc, hwc⟩ := workspace_clear_ok val2
        rw [hwc]
        simp only [bind_ok]
        obtain ⟨D, hD, hDn, hDl⟩ : ∃ D : Decoded, decodeInputs (bytesOf raw.val) = some D ∧ D.n = 512 ∧
            D.logn = 9 := by
          rw [hD']; unfold decodeAt; rw [if_neg (by rw [← hRl, hrl]; norm_num)]; exact ⟨_, rfl, rfl, rfl⟩
        unfold IntoPost at hip
        rw [hD] at hip; simp only [hDl] at hip
        have hszv : size.val = Storage.expandedKeyLen 9 8 := hsize
        have hol' : outv.slice.length = Storage.expandedKeyLen 9 8 := by
          show outv.length = _; rw [hol, hszv]
        rw [if_neg (by push_neg; exact ⟨by rw [hol'], by rw [hwl]; rfl⟩)] at hip
        obtain ⟨hl1, hdrop, hiff, hsome, hnone⟩ := hip
        have hs1l : s1.val.length = Storage.expandedKeyLen 9 8 := by
          rw [show s1.val.length = s1.length from rfl, hl1, hol']
        have htake : s1.val.take (Storage.expandedKeyLen 9 8) = s1.val := List.take_of_length_le (by rw [hs1l])
        split
        · rename_i hwr
          rw [WP.spec_ok]
          obtain ⟨t, ht⟩ : ∃ t, prepare xof codeTables true (bytesOf raw.val) = some t := by
            cases h : prepare xof codeTables true (bytesOf raw.val) with
            | none => rw [h] at hiff; exact absurd (hiff.mp hwr) (by simp)
            | some t => exact ⟨t, rfl⟩
          rw [ht]
          have := hsome t ht
          rw [htake] at this
          simp only [Option.map_some, Option.some.injEq]
          exact this
        · rename_i hwr
          rw [WP.spec_ok]
          have hn : prepare xof codeTables true (bytesOf raw.val) = none := by
            cases h : prepare xof codeTables true (bytesOf raw.val) with
            | none => rfl
            | some t => exfalso; apply hwr; apply hiff.mpr; rw [h]; rfl
          rw [hn]; rfl
      all_goals (exfalso; simp_all (config := {decide := true}))
    by_cases h90 : b0 = 90#u8
    · subst h90
      split
      case h_2 =>
        rw [← hraw]
        have hRl : raw.length = (bytesOf raw.val).length := by simp [bytesOf]
        step with FalconQ64.Refine.sto_shl_one_usize 10#usize (by simp) as ⟨n, hn⟩
        have hnv : n.val = 1024 := by rw [hn]; rfl
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        have vi6 : i6.val = 2369 := by rw [hi6, hi5, hi4, hi3, hi2, hi1, hnv]
        have hD' : decodeInputs (bytesOf raw.val) = decodeAt 1024 10 5 (bytesOf raw.val) := by
          rw [hB]; unfold decodeInputs; rfl
        by_cases hL : (raw.len != i6) = true
        · rw [if_pos hL, WP.spec_ok]
          have hne : decodeInputs (bytesOf raw.val) = none := by
            rw [hD']; unfold decodeAt
            rw [if_pos]
            rw [← hRl]; intro h; simp only [bne_iff_ne, ne_eq] at hL; apply hL
            apply UScalar.eq_of_val_eq; rw [vi6, Slice.len_val, h]
          unfold prepare; rw [hne]; rfl
        rw [if_neg hL]
        have hrl : raw.length = 2369 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hL
          have := congrArg UScalar.val hL; rw [vi6, Slice.len_val] at this; exact this
        obtain ⟨w, hw, hwl, hW⟩ := workspace_new_spec 10#usize (by simp)
        rw [hw]
        simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
        step with FalconQ64.Refine.StorageAux.expanded_key_len_triple 10#usize (by simp) as ⟨size, hsize⟩
        step with alloc.vec.from_elem_spec as ⟨outv, hov, hol⟩
        step with FalconQ64.Refine.Tree.spec_of_eq (deref_mut_eq outv) as ⟨so, bo, hso⟩
        rename_i hbo
        subst hso hbo
        step with prepare_key_q64_into_spec xof hX raw outv.slice w hW as ⟨written, s1, val2, hip⟩
        obtain ⟨wc, hwc⟩ := workspace_clear_ok val2
        rw [hwc]
        simp only [bind_ok]
        obtain ⟨D, hD, hDn, hDl⟩ : ∃ D : Decoded, decodeInputs (bytesOf raw.val) = some D ∧ D.n = 1024 ∧
            D.logn = 10 := by
          rw [hD']; unfold decodeAt; rw [if_neg (by rw [← hRl, hrl]; norm_num)]; exact ⟨_, rfl, rfl, rfl⟩
        unfold IntoPost at hip
        rw [hD] at hip; simp only [hDl] at hip
        have hszv : size.val = Storage.expandedKeyLen 10 8 := hsize
        have hol' : outv.slice.length = Storage.expandedKeyLen 10 8 := by
          show outv.length = _; rw [hol, hszv]
        rw [if_neg (by push_neg; exact ⟨by rw [hol'], by rw [hwl]; rfl⟩)] at hip
        obtain ⟨hl1, hdrop, hiff, hsome, hnone⟩ := hip
        have hs1l : s1.val.length = Storage.expandedKeyLen 10 8 := by
          rw [show s1.val.length = s1.length from rfl, hl1, hol']
        have htake : s1.val.take (Storage.expandedKeyLen 10 8) = s1.val := List.take_of_length_le (by rw [hs1l])
        split
        · rename_i hwr
          rw [WP.spec_ok]
          obtain ⟨t, ht⟩ : ∃ t, prepare xof codeTables true (bytesOf raw.val) = some t := by
            cases h : prepare xof codeTables true (bytesOf raw.val) with
            | none => rw [h] at hiff; exact absurd (hiff.mp hwr) (by simp)
            | some t => exact ⟨t, rfl⟩
          rw [ht]
          have := hsome t ht
          rw [htake] at this
          simp only [Option.map_some, Option.some.injEq]
          exact this
        · rename_i hwr
          rw [WP.spec_ok]
          have hn : prepare xof codeTables true (bytesOf raw.val) = none := by
            cases h : prepare xof codeTables true (bytesOf raw.val) with
            | none => rfl
            | some t => exfalso; apply hwr; apply hiff.mpr; rw [h]; rfl
          rw [hn]; rfl
      all_goals (exfalso; simp_all (config := {decide := true}))
    · split
      all_goals first
        | (exfalso; simp_all (config := {decide := true}); done)
        | (rw [WP.spec_ok]
           have hne : decodeInputs (bytesOf raw.val) = none := by
             rw [hB]
             unfold decodeInputs
             simp only [List.head?_cons]
             have h1 : b0.val ≠ 89 := fun h => h89 (UScalar.eq_of_val_eq (by rw [h]; rfl))
             have h2 : b0.val ≠ 90 := fun h => h90 (UScalar.eq_of_val_eq (by rw [h]; rfl))
             split <;> simp_all
           unfold prepare
           rw [← hraw, hne]
           rfl)

/-- **Refinement of `prepare_key_q64`**: for every input byte string the extracted function
returns `ok`, and its output is `None` exactly when the Spec expansion fails, and otherwise the
serialization of the Spec record in the compact format.
Composition: `pk_spec`: the header and length checks, `workspace_new_spec`,
`prepare_key_q64_into_spec` (with `expand_into_spec`: `decode_secret_spec`,
`Gram.bind_lifted_spec`, the norm check, `write_public_spec`, `Gram.gram_coefficients_spec`,
`Gram.cross_coefficients_spec`, `Spectrum.evaluate_spec`, `write_roots_spec`, `Tree.build_spec`,
`nodeCell_wide` / `leafCell` for the slot bytes), `workspace_clear_ok`. -/
theorem prepare_key_q64_spec (xof : Xof) (hX : ShakeRefines xof) (raw : Slice Std.U8) :
    ∃ r, preparation.prepare_key_q64 raw = ok r ∧
      r.map (fun v => bytesOf v.val) = (prepare xof codeTables true (bytesOf raw.val)).map encode := by
  exact FalconQ64.Refine.exists_ok_of_spec (pk_spec xof hX raw)

/-- **Theorem `thm:admission` for the code**: on the key domain (a correct encoding of `(f, g, F)` whose public
key is `h = g/f`, `Matching`, satisfying `KeyCond`), `prepare_key_q64` returns `Some bytes`, the
bytes are `encode t` for a record with every guarantee of Theorem `thm:admission` (internal multipliers
against the true projection factors `kappaTrue` of the extracted slope table, `Tree.kappaCode`),
and the signer's reader `SigningKey::from_prepared` accepts them with the fields of `t`. The
stored public-key hash is copied into `t` (`Guarantee.hashPub_eq`); no hypothesis on it is
needed here. -/
theorem prepare_key_q64_theorem1 (xof : Xof) (hX : ShakeRefines xof) (raw : Slice Std.U8)
    {n : ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
    (hE : Encoded n (bytesOf raw.val) f g F) (hM : Matching n f g h) (hK : KeyCond n f g F G) :
    ∃ v t, preparation.prepare_key_q64 raw = ok (some v) ∧ bytesOf v.val = encode t ∧
      Math.Theorem1.Guarantee Tree.kappaCode true f g F G h
        (KeyDomain.storedHash n (bytesOf raw.val)) (expansionSeed xof (bytesOf raw.val) (fieldLen n)) t ∧
      ∀ s : Slice Std.U8, s.val = v.val →
        ∃ k, signing.SigningKey.from_prepared s = ok (some k) ∧ KeyView k t := by
  obtain ⟨t, ht, hG⟩ := Math.Theorem1.theorem1 xof (shakeRefines_seedBytes xof hX) codeTables
    Refine.Spectrum.twiddleTable_close Refine.Spectrum.selfadjConsts_eq Tree.phaseTable_bounded Tree.kappaCode
    Tree.phaseTable_close true hE hM hK
  obtain ⟨r, hr, hv⟩ := prepare_key_q64_spec xof hX raw
  rw [ht] at hv
  cases r with
  | none => simp at hv
  | some v =>
    simp only [Option.map_some, Option.some.injEq] at hv
    refine ⟨v, t, hr, hv, hG, ?_⟩
    intro s hs
    apply FalconQ64.Refine.from_prepared_some
    rw [hs, hv]
    exact Math.Storage.decode_encode t hG.in_range hG.compact_eq

/-- **Theorem `thm:admission` for `prepare_key_q64_into`** (the caller-buffer entry point): on the key domain,
with an output buffer at least as long as the expanded key and a workspace of the key's degree
made by `ExpandWorkspace::new`, the call returns `true`, the first `expandedKeyLen` bytes of the
buffer are `encode t` for a record with every guarantee of Theorem `thm:admission`, the bytes after them are
untouched, and the buffer keeps its length. -/
theorem prepare_key_q64_into_theorem1 (xof : Xof) (hX : ShakeRefines xof) (raw out : Slice Std.U8)
    (work : preparation.ExpandWorkspace) (hW : WorkOK work)
    {n : ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
    (hE : Encoded n (bytesOf raw.val) f g F) (hM : Matching n f g h) (hK : KeyCond n f g F G)
    (hout : Storage.expandedKeyLen (KeyDomain.logn n) 8 ≤ out.length)
    (hwl : work.logn.val = KeyDomain.logn n) :
    ∃ out' work' t, preparation.prepare_key_q64_into raw out work = ok (true, out', work') ∧
      out'.length = out.length ∧
      out'.val.drop (Storage.expandedKeyLen (KeyDomain.logn n) 8) =
        out.val.drop (Storage.expandedKeyLen (KeyDomain.logn n) 8) ∧
      bytesOf (out'.val.take (Storage.expandedKeyLen (KeyDomain.logn n) 8)) = encode t ∧
      Math.Theorem1.Guarantee Tree.kappaCode true f g F G h
        (KeyDomain.storedHash n (bytesOf raw.val)) (expansionSeed xof (bytesOf raw.val) (fieldLen n)) t := by
  obtain ⟨t, ht, hG⟩ := Math.Theorem1.theorem1 xof (shakeRefines_seedBytes xof hX) codeTables
    Refine.Spectrum.twiddleTable_close Refine.Spectrum.selfadjConsts_eq Tree.phaseTable_bounded Tree.kappaCode
    Tree.phaseTable_close true hE hM hK
  obtain ⟨⟨b, o', w'⟩, hr, hp⟩ :=
    FalconQ64.Refine.exists_ok_of_spec (prepare_key_q64_into_spec xof hX raw out work hW)
  have hD := Math.Theorem1.decodeInputs_of_encoded hE
  unfold IntoPost at hp
  rw [hD] at hp
  simp only [] at hp
  rw [if_neg (by push_neg; exact ⟨hout, hwl⟩)] at hp
  obtain ⟨hl, hdrop, hiff, hsome, -⟩ := hp
  have hb : b = true := hiff.mpr (by rw [ht]; rfl)
  subst hb
  exact ⟨o', w', t, hr, hl, hdrop, hsome t ht, hG⟩

end FalconQ64.Refine.Prepare

