/-
The signed Q32.64 word operations of
`signing/fixed.rs` implement `Spec/Fixed.lean`, word by word.

Rust: `signing/fixed.rs` (`word`, `le96`, `mul`, `TreeWord`, `pack`, `unpack`,
`slope_word`, `gamma_word`, `sine`, `add`, `sub`, `neg`, `half`, `mul_ufrac`, `restore`).
Extracted (`Generated/Funs`): `signing.fixed.word`, `le96`, `mul`, `pack`, `unpack`, `TreeWord`
default, `slope_word`, `gamma_word`, `sine`, `add`, `sub`, `neg`, `half`, `mul_ufrac`, `restore`,
`mul_root`, `signing.adjust_branch` (Rust `signing/mod.rs`), `signing.center.residue_word`,
`mu_word`, `checked_integer` (Rust `signing/center.rs`). The byte lemmas come from
`Refine/FixedLimbAux.lean`, so that this module does not depend on the key-expansion proofs.

Method: every theorem has the form `∃ r, f args = ok r ∧ <value of r in terms of Spec.Fixed>`.
The tree-word operations (`add`, `sub`, `neg`, `half`, `mul_ufrac`, `restore`) take and return
stored words, whose value `twVal` is always a 96-bit word, so they need no hypothesis: the
statement is the identity modulo 2^96 of `Spec.Fixed` (`Spec.Fixed.add a b = word (a + b)`, ...).
Whether a wrap changes the meaning is decided on the spec side (`Math.Walk.fixed_walk_eq_virtual`
and `Math.WordRange.supported_walk_no_overflow`, which bound every value of `WalkOut.temps` by
`InWord`). `mul` (the product of c-fn-dsa's `rx_mul`: unsigned low halves, signed 32-bit high
words) is proved for all `i128` inputs as `mulRust` (the high halves truncated to `i32`) and
equals `Spec.Fixed.mul` on normalised inputs (`InWord`), the only inputs it receives.
`residue_word` computes the stored word of `round(2^64 d / q)` by a multiply–shift correction; its
value is `Spec.Fixed.residueQ64 d` for every centred residue `|d| ≤ 6144` (`correction_eq`), the
range of its inputs. `mu_word` adds the tree word with `add`, and `mul_root` follows the C
`RXC_MUL` order with one operation on stored words at a time (`add`, `pack ∘ mul`, `sub`); both give
the values of `Spec.Fixed.muWord` / `Spec.Fixed.rootSlot` because `word` only depends on its
argument modulo `2^96` (`word_mod`, `sub_pk_pk`, `sub_sub_pk`).
The rotation sign stays outside the rounded product: `mul_ufrac` multiplies by an unsigned
fraction and the callers apply `sub`/`neg` afterwards (`Spec.Fixed.splitSlot`, `mergeSlot`).
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.Fixed
import FalconQ64.Spec.Storage
import FalconQ64.Math.Storage
import FalconQ64.Refine.Scalar
import FalconQ64.Refine.FixedLimbAux

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FixedLimb
open falcon_scalar
open FalconQ64.Spec

/-! ### Values of tree words -/

/-- Value of a stored tree word, `int·2^64 + frac` (`Spec.Fixed.unpack`; Rust `unpack`). -/
def twVal (w : signing.fixed.TreeWord) : ℤ := Spec.Fixed.unpack ⟨w.frac.val, w.int.val⟩

/-- Word `i` of a slice of tree words (zero word past the end). -/
def twAt (s : Slice signing.fixed.TreeWord) (i : ℕ) : ℤ := twVal (s.val.getD i ⟨0#u64, 0#i32⟩)

/-- `sine(i)`: the 8-byte little-endian words of `signing::fixed::SIN`. -/
def sineTable (i : ℕ) : ℕ :=
  Spec.Storage.leValue (((signing.fixed.SIN.val.map (·.val)).drop (8 * i)).take 8)

/-- `slope_word(j) = le96(&SLOPE[12 j..])` (the same definition as `Refine.Tree.slopeTable`). -/
def slopeTable (j : ℕ) : ℤ :=
  Spec.Storage.signExtend 96
    (Spec.Storage.leValue (((signing.fixed.SLOPE.val.map (·.val)).drop (12 * j)).take 12))

/-- What Rust `mul(a, b)` computes for arbitrary `i128` inputs: the high halves `(a >> 64) as i32`
are truncated to 32 bits, the rest is `Spec.Fixed.mul`. -/
def mulRust (a b : ℤ) : ℤ :=
  let x := a % 2 ^ 64
  let y := b % 2 ^ 64
  let rounded := (x * y + 2 ^ 63) / 2 ^ 64
  let hi := Int.bmod (a / 2 ^ 64) (2 ^ 32)
  let hj := Int.bmod (b / 2 ^ 64) (2 ^ 32)
  Spec.Fixed.word (hi * hj * 2 ^ 64 + hi * y + hj * x + rounded)

/-! ### Integer lemmas -/

/-- A 32-bit integer part over a 64-bit fraction is the 96-bit word. -/
theorem combine (k f : ℤ) (h0 : 0 ≤ f) (h1 : f < 2 ^ 64) :
    Int.bmod k (2 ^ 32) * 2 ^ 64 + f = Int.bmod (k * 2 ^ 64 + f) (2 ^ 96) := by
  simp only [Int.bmod_def]
  norm_num at h1 ⊢
  split_ifs <;> omega

theorem word_bounds (x : ℤ) : Spec.Fixed.InWord (Spec.Fixed.word x) := by
  unfold Spec.Fixed.word Spec.Fixed.InWord
  have h1 := @Int.le_bmod x (2 ^ 96) (by positivity)
  have h2 := @Int.bmod_lt x (2 ^ 96) (by positivity)
  norm_num at h1 h2 ⊢; omega

/-- `word` only depends on the residue modulo `2^96`. -/
theorem word_congr (x y : ℤ) (h : x % 2 ^ 96 = y % 2 ^ 96) : Spec.Fixed.word x = Spec.Fixed.word y := by
  unfold Spec.Fixed.word; simp only [Int.bmod_def]; norm_num at h ⊢; rw [h]

/-- `unpack(pack(x)) = word(x)` (`Math.Walk.unpack_pack`, reproved here). -/
theorem pk_eq_word (x : ℤ) : Spec.Fixed.pk x = Spec.Fixed.word x := by
  unfold Spec.Fixed.pk Spec.Fixed.pack Spec.Fixed.unpack Spec.Fixed.word
  dsimp only
  have h0 := Int.emod_nonneg x (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2 ^ 64)
  rw [Int.toNat_of_nonneg h0, combine _ _ h0 h1]
  congr 1; omega

theorem twVal_inWord (w : signing.fixed.TreeWord) : Spec.Fixed.InWord (twVal w) := by
  unfold twVal Spec.Fixed.unpack Spec.Fixed.InWord
  have h1 : -2 ^ 31 ≤ w.int.val := by scalar_tac
  have h2 : w.int.val < 2 ^ 31 := by scalar_tac
  have h3 : w.frac.val < 2 ^ 64 := by scalar_tac
  dsimp only
  omega

theorem twVal_frac (w : signing.fixed.TreeWord) : twVal w % 2 ^ 64 = w.frac.val := by
  have h3 : w.frac.val < 2 ^ 64 := by scalar_tac
  unfold twVal Spec.Fixed.unpack; dsimp only; omega

theorem twVal_int (w : signing.fixed.TreeWord) : twVal w / 2 ^ 64 = w.int.val := by
  have h3 : w.frac.val < 2 ^ 64 := by scalar_tac
  unfold twVal Spec.Fixed.unpack; dsimp only; omega

/-! ### `word`, `pack`, `unpack` -/

theorem word_arith (v : ℤ) (h1 : -2 ^ 127 ≤ v) (h2 : v < 2 ^ 127) :
    ((v * 2 ^ 32).bmod (2 ^ 128)) / 2 ^ 32 = v.bmod (2 ^ 96) := by
  simp only [Int.bmod_def]
  norm_num at h1 h2 ⊢
  split_ifs <;> omega

/-- Rust `word(a) = (a << 32) >> 32`, for every `i128`. -/
theorem fixed_word_spec (a : Std.I128) :
    ∃ r, signing.fixed.word a = ok r ∧ r.val = Spec.Fixed.word a.val := by
  obtain ⟨r, hr, hv⟩ := FalconQ64.Refine.exists_ok_of_spec (FixedLimbAux.sto_word_triple a)
  refine ⟨r, hr, ?_⟩
  rw [hv, word_arith _ (by scalar_tac) (by scalar_tac)]
  rfl

/-- Rust `pack(x) = TreeWord { frac: x as u64, int: (x >> 64) as i32 }`, for every `i128`; the
stored value is `word x`. -/
theorem fixed_pack_spec (x : Std.I128) :
    ∃ w, signing.fixed.pack x = ok w ∧ w.frac.val = (Spec.Fixed.pack x.val).frac ∧
      w.int.val = (Spec.Fixed.pack x.val).int ∧ twVal w = Spec.Fixed.pk x.val ∧
      twVal w = Spec.Fixed.word x.val := by
  have key : ∃ w, signing.fixed.pack x = ok w ∧ w.frac.val = (Spec.Fixed.pack x.val).frac ∧
      w.int.val = (Spec.Fixed.pack x.val).int := by
    apply FalconQ64.Refine.exists_ok_of_spec
    unfold signing.fixed.pack
    simp only [lift]
    step*
    simp only [Spec.Fixed.pack, IScalar.hcast_val_eq, IScalar.cast_val_eq, i1_post1]
    refine ⟨by norm_num, ?_⟩
    rw [i1_post, Int.shiftRight_eq_div_pow]
    simp [IScalarTy.numBits]
  obtain ⟨w, hw, h1, h2⟩ := key
  have hpk : twVal w = Spec.Fixed.pk x.val := by
    unfold twVal Spec.Fixed.pk; rw [h1, h2]
  exact ⟨w, hw, h1, h2, hpk, hpk.trans (pk_eq_word _)⟩

theorem or_val (x y : Std.I128) (q : ℤ) (hx : x.val = q * 2 ^ 64) (hq1 : -2 ^ 63 ≤ q) (hq2 : q < 2 ^ 63)
    (hy0 : 0 ≤ y.val) (hy1 : y.val < 2 ^ 64) : (x ||| y).val = x.val + y.val := by
  have hN := FixedLimbAux.StorageAux.I128_toNat x
  have hF := FixedLimbAux.StorageAux.I128_toNat y
  unfold Spec.Storage.twos at hN hF
  have hFv : y.bv.toNat = y.val.toNat := by
    rw [hF, Int.emod_eq_of_lt hy0 (by omega)]
  have hdiv : 2 ^ 64 ∣ x.bv.toNat := by
    rw [hN, hx]
    have h0 : 0 ≤ q * 2 ^ 64 % 2 ^ 128 := Int.emod_nonneg _ (by norm_num)
    have : (2 : ℤ) ^ 64 ∣ q * 2 ^ 64 % 2 ^ 128 := by
      rw [Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ (by norm_num)]; simp
    obtain ⟨c, hc⟩ := this
    refine ⟨c.toNat, ?_⟩
    have hc0 : 0 ≤ c := by
      by_contra h; push_neg at h; have : (2 : ℤ) ^ 64 * c < 0 := by nlinarith
      omega
    omega
  have hor : (x ||| y).bv.toNat = x.bv.toNat + y.bv.toNat := by
    show (x.bv ||| y.bv).toNat = _
    rw [BitVec.toNat_or]
    obtain ⟨c, hc⟩ := hdiv
    rw [hc, show 2 ^ 64 * c = c <<< 64 by rw [Nat.shiftLeft_eq]; ring]
    exact (Nat.shiftLeft_add_eq_or_of_lt (by rw [hFv]; omega) c).symm
  have hv : (x ||| y).val = ((x ||| y).bv.toNat : ℤ).bmod (2 ^ 128) := by
    show (x ||| y).bv.toInt = _
    rw [BitVec.toInt_eq_toNat_bmod]; rfl
  rw [hv, hor]
  push_cast
  rw [hN, hFv, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num)), Int.toNat_of_nonneg hy0]
  rw [hx]
  simp only [Int.bmod_def]
  norm_num
  split_ifs <;> omega

/-- Rust `unpack(w) = ((w.int as i128) << 64) | (w.frac as i128)`. -/
theorem fixed_unpack_spec (w : signing.fixed.TreeWord) :
    ∃ r, signing.fixed.unpack w = ok r ∧ r.val = twVal w := by
  apply FalconQ64.Refine.exists_ok_of_spec
  unfold signing.fixed.unpack
  simp only [lift]
  step as ⟨i1, h1, _⟩
  have hc : (IScalar.cast IScalarTy.I128 w.int).val = w.int.val := by
    rw [IScalar.cast_val_eq]; apply Int.bmod_eq_of_le <;> norm_num [IScalarTy.numBits] <;> scalar_tac
  have hi1 : i1.val = w.int.val * 2 ^ 64 := by
    rw [h1, hc, Int.shiftLeft_eq]
    apply Int.bmod_eq_of_le <;> norm_num [I128.size, I128.numBits] <;>
      (have := w.int.hmin; have := w.int.hmax; norm_num [I32.min, I32.max] at *; omega)
  have hy : (UScalar.hcast IScalarTy.I128 w.frac).val = w.frac.val := by
    rw [UScalar.hcast_val_eq]; apply Int.bmod_eq_of_le <;> norm_num [IScalarTy.numBits] <;> scalar_tac
  have hint1 : -2 ^ 63 ≤ w.int.val := by scalar_tac
  have hint2 : w.int.val < 2 ^ 63 := by scalar_tac
  rw [or_val i1 _ w.int.val hi1 hint1 hint2 (by rw [hy]; positivity) (by rw [hy]; scalar_tac), hi1, hy]
  rfl

/-- The default tree word is zero. -/
theorem fixed_default_spec :
    ∃ w, signing.fixed.TreeWord.Insts.CoreDefaultDefault.default = ok w ∧ twVal w = 0 := by
  refine ⟨_, rfl, ?_⟩
  simp [twVal, Spec.Fixed.unpack, core.default.DefaultU64.default, core.default.DefaultI32.default] <;> rfl

/-! ### Carry/borrow arithmetic on the two limbs -/

theorem i32_bounds (v : Std.I32) : -2 ^ 31 ≤ v.val ∧ v.val < 2 ^ 31 := by
  constructor <;> scalar_tac

/-- Rust `add`: the fractions with carry, the integer parts wrapping:
`pack(word(unpack(a) + unpack(b)))`. -/
theorem fixed_add_spec (a b : signing.fixed.TreeWord) :
    ∃ r, signing.fixed.add a b = ok r ∧ twVal r = Spec.Fixed.add (twVal a) (twVal b) := by
  unfold signing.fixed.add
  have ho := core.num.U64.overflowing_add_eq a.frac b.frac
  rcases hz : core.num.U64.overflowing_add a.frac b.frac with ⟨f, c⟩
  rw [hz] at ho
  simp only [lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [twVal, Spec.Fixed.unpack, Spec.Fixed.add, Spec.Fixed.word,
    core.num.I32.wrapping_add_val_eq]
  have hf : f.val < 2 ^ 64 := by scalar_tac
  have ha : a.frac.val < 2 ^ 64 := by scalar_tac
  have hb : b.frac.val < 2 ^ 64 := by scalar_tac
  have := i32_bounds a.int; have := i32_bounds b.int
  simp only [UScalar.max, UScalar.size, UScalarTy.U64_numBits_eq] at ho
  split_ifs at ho with hc
  · obtain ⟨h1, rfl⟩ := ho
    have e : (core.convert.num.FromI32Bool.from true).val = 1 := by decide
    rw [e]
    simp only [Int.bmod_def]
    norm_num at *
    split_ifs <;> omega
  · obtain ⟨h1, rfl⟩ := ho
    have e : (core.convert.num.FromI32Bool.from false).val = 0 := by decide
    rw [e]
    simp only [Int.bmod_def]
    norm_num at *
    split_ifs <;> omega

/-- Rust `sub`: the fractions with borrow, the integer parts wrapping:
`pack(word(unpack(a) - unpack(b)))`. -/
theorem fixed_sub_spec (a b : signing.fixed.TreeWord) :
    ∃ r, signing.fixed.sub a b = ok r ∧ twVal r = Spec.Fixed.sub (twVal a) (twVal b) := by
  unfold signing.fixed.sub
  have ho := core.num.U64.overflowing_sub_eq a.frac b.frac
  rcases hz : core.num.U64.overflowing_sub a.frac b.frac with ⟨f, c⟩
  rw [hz] at ho
  simp only [lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [twVal, Spec.Fixed.unpack, Spec.Fixed.sub, Spec.Fixed.word,
    core.num.I32.wrapping_sub_val_eq]
  have hf : f.val < 2 ^ 64 := by scalar_tac
  have ha : a.frac.val < 2 ^ 64 := by scalar_tac
  have hb : b.frac.val < 2 ^ 64 := by scalar_tac
  have := i32_bounds a.int; have := i32_bounds b.int
  simp only [UScalar.max, UScalar.size, UScalarTy.U64_numBits_eq] at ho
  split_ifs at ho with hc
  · obtain ⟨h1, rfl⟩ := ho
    have e : (core.convert.num.FromI32Bool.from true).val = 1 := by decide
    rw [e]
    simp only [Int.bmod_def]
    norm_num at *
    split_ifs <;> omega
  · obtain ⟨h1, rfl⟩ := ho
    have e : (core.convert.num.FromI32Bool.from false).val = 0 := by decide
    rw [e]
    simp only [Int.bmod_def]
    norm_num at *
    split_ifs <;> omega

/-- Rust `neg(a) = sub(TreeWord::default(), a)`: `pack(word(-unpack(a)))`. -/
theorem fixed_neg_spec (a : signing.fixed.TreeWord) :
    ∃ r, signing.fixed.neg a = ok r ∧ twVal r = Spec.Fixed.neg (twVal a) := by
  obtain ⟨z, hz, hz0⟩ := fixed_default_spec
  obtain ⟨r, hr, hv⟩ := fixed_sub_spec z a
  refine ⟨r, ?_, ?_⟩
  · unfold signing.fixed.neg; simp only [hz, bind_ok, hr]
  · rw [hv, hz0]; unfold Spec.Fixed.sub Spec.Fixed.neg; congr 1; ring

/-- Rust `half(a)`: `pack(unpack(a) >> 1)`, halving rounds down (floor, also for negative words). -/
theorem fixed_half_spec (a : signing.fixed.TreeWord) :
    ∃ r, signing.fixed.half a = ok r ∧ twVal r = Spec.Fixed.half (twVal a) := by
  apply FalconQ64.Refine.exists_ok_of_spec
  unfold signing.fixed.half
  simp only [lift]
  step*
  have hf : a.frac.val < 2 ^ 64 := by scalar_tac
  have hI := i32_bounds a.int
  have hc : (core.convert.num.FromU64U32.from (IScalar.hcast UScalarTy.U32 a.int)).val =
      (a.int.val % 2 ^ 32).toNat := by
    rw [core.convert.num.FromU64U32.from_val_eq, IScalar.hcast_val_eq]; rfl
  have hcI : (((a.int.val % 2 ^ 32).toNat : ℕ) : ℤ) = a.int.val % 2 ^ 32 :=
    Int.toNat_of_nonneg (by omega)
  have hi : i.val = a.frac.val / 2 := by rw [i_post, Nat.shiftRight_eq_div_pow]
  have hi3 : i3.val = (a.int.val % 2 ^ 32).toNat % 2 * 2 ^ 63 := by
    rw [i3_post, hc, Nat.shiftLeft_eq]
    simp only [U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
    omega
  have hor : (i ||| i3).val = i3.val + i.val := by
    rw [UScalar.val_or, hi3, Nat.lor_comm, ← Nat.shiftLeft_eq]
    exact (Nat.shiftLeft_add_eq_or_of_lt (by rw [hi]; omega) _).symm
  have hi5 : i5.val = a.int.val / 2 := by rw [i5_post, Int.shiftRight_eq_div_pow]; norm_num
  simp only [twVal, Spec.Fixed.unpack, Spec.Fixed.half]
  rw [hi5, hor]
  push_cast
  rw [hi3, hi]
  push_cast
  omega

/-- Rust `mul_ufrac(a, b)`: product with an unsigned 64-bit fraction, the low product rounded to
nearest with ties up, `pack(word(round(unpack(a) b / 2^64)))` (`Spec.Fixed.mulUfrac`). -/
theorem fixed_mul_ufrac_spec (a : signing.fixed.TreeWord) (b : Std.U64) :
    ∃ r, signing.fixed.mul_ufrac a b = ok r ∧ twVal r = Spec.Fixed.mulUfrac (twVal a) b.val := by
  apply FalconQ64.Refine.exists_ok_of_spec
  unfold signing.fixed.mul_ufrac
  simp only [lift, I128.Insts.CoreConvertFromU64.from, bind_ok]
  have hf : a.frac.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have hI := i32_bounds a.int
  have hB : (UScalar.hcast IScalarTy.I128 b).val = (b.val : ℤ) := by
    rw [UScalar.hcast_val_eq]; apply Int.bmod_eq_of_le <;> push_cast <;> norm_num <;> omega
  have hA : (core.convert.num.FromI128I32.from a.int).val = a.int.val :=
    core.convert.num.FromI128I32.from_val_eq _
  have hp1 : -2 ^ 95 ≤ a.int.val * (b.val : ℤ) := by nlinarith
  have hp2 : a.int.val * (b.val : ℤ) < 2 ^ 95 := by nlinarith
  step*
  have hX : (core.convert.num.FromU128U64.from a.frac).val = a.frac.val :=
    core.convert.num.FromU128U64.from_val_eq _
  have hY : (core.convert.num.FromU128U64.from b).val = b.val :=
    core.convert.num.FromU128U64.from_val_eq _
  have hi3 : i3.val = 2 ^ 63 := by
    rw [i3_post]; simp only [Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.U128_numBits_eq]; norm_num
  have hprod : a.frac.val * b.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hlow : low.val = (a.frac.val * b.val + 2 ^ 63) / 2 ^ 64 := by
    rw [low_post, i4_post, i2_post, hX, hY, hi3, Nat.shiftRight_eq_div_pow]
  have hlowI : (UScalar.hcast IScalarTy.I128 low).val = ((a.frac.val * b.val + 2 ^ 63) / 2 ^ 64 : ℕ) := by
    rw [UScalar.hcast_val_eq, hlow]
    apply Int.bmod_eq_of_le <;> push_cast <;> norm_num <;> omega
  have hz : (core.num.I128.wrapping_add i7 (UScalar.hcast IScalarTy.I128 low)).val =
      a.int.val * b.val + ((a.frac.val * b.val + 2 ^ 63) / 2 ^ 64 : ℕ) := by
    rw [core.num.I128.wrapping_add_val_eq, i7_post, hA, hB, hlowI]
    apply Int.bmod_eq_of_le <;> push_cast <;> norm_num <;> omega
  unfold Spec.Fixed.mulUfrac
  dsimp only
  rw [twVal_frac, twVal_int]
  unfold twVal Spec.Fixed.unpack
  dsimp only
  rw [IScalar.hcast_val_eq, IScalar.cast_val_eq, i10_post, Int.shiftRight_eq_div_pow, hz]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  simp only [Spec.Fixed.word]
  have hmin : min (IScalarTy.I32.numBits) (IScalarTy.I128.numBits) = 32 := by decide
  simp only [UScalarTy.U64_numBits_eq, Nat.cast_pow, Nat.cast_ofNat]
  rw [hmin, combine _ _ (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))]
  congr 1
  push_cast
  omega

theorem bmod_congr96 (x y : ℤ) (h : x % 2 ^ 96 = y % 2 ^ 96) : Int.bmod x (2 ^ 96) = Int.bmod y (2 ^ 96) := by
  simp only [Int.bmod_def, Nat.cast_pow, Nat.cast_ofNat]; rw [h]

theorem mul_core (X Y H J R C : ℤ) (hC : C % 2 ^ 32 = (H * J) % 2 ^ 32) :
    let Z := ((R + (X * J) % 2 ^ 128) % 2 ^ 128 + (H * Y) % 2 ^ 128) % 2 ^ 128
    Int.bmod (((Z / 2 ^ 64) % 2 ^ 32 + C) % 2 ^ 32) (2 ^ 32) * 2 ^ 64 + Z % 2 ^ 64
      = Int.bmod (H * J * 2 ^ 64 + H * Y + J * X + R) (2 ^ 96) := by
  intro Z
  rw [combine _ _ (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))]
  apply bmod_congr96
  simp only [Z]
  rw [mul_comm J X]
  generalize H * J = P at hC ⊢
  generalize X * J = XJ
  generalize H * Y = HY
  omega

set_option maxHeartbeats 4000000 in
/-- Rust `mul(a, b)` (the C `rx_mul` of c-fn-dsa: unsigned low halves, signed 32-bit high words,
wrapping `u128` sums, the product of the high words added to the top word) for every pair of
`i128` inputs: it never panics and returns `mulRust`, i.e. `Spec.Fixed.mul` with the high halves
truncated to `i32` (identity modulo 2^96). -/
theorem fixed_mul_mod (a b : Std.I128) :
    ∃ r, signing.fixed.mul a b = ok r ∧ r.val = mulRust a.val b.val := by
  apply FalconQ64.Refine.exists_ok_of_spec
  unfold signing.fixed.mul
  simp only [lift, I128.Insts.CoreConvertFromU64.from, bind_ok]
  -- the halves
  have hx0 := Int.emod_nonneg a.val (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
  have hx1 := Int.emod_lt_of_pos a.val (by norm_num : (0 : ℤ) < 2 ^ 64)
  have hy0 := Int.emod_nonneg b.val (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
  have hy1 := Int.emod_lt_of_pos b.val (by norm_num : (0 : ℤ) < 2 ^ 64)
  have hX : (IScalar.hcast UScalarTy.U64 a).val = (a.val % 2 ^ 64).toNat := by
    rw [IScalar.hcast_val_eq]; rfl
  have hY : (IScalar.hcast UScalarTy.U64 b).val = (b.val % 2 ^ 64).toNat := by
    rw [IScalar.hcast_val_eq]; rfl
  have hXi : (((a.val % 2 ^ 64).toNat : ℕ) : ℤ) = a.val % 2 ^ 64 := Int.toNat_of_nonneg hx0
  have hYi : (((b.val % 2 ^ 64).toNat : ℕ) : ℤ) = b.val % 2 ^ 64 := Int.toNat_of_nonneg hy0
  have hXlt : (a.val % 2 ^ 64).toNat < 2 ^ 64 := by omega
  have hYlt : (b.val % 2 ^ 64).toNat < 2 ^ 64 := by omega
  have hXY : (a.val % 2 ^ 64).toNat * (b.val % 2 ^ 64).toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hU (u : Std.U64) : (core.convert.num.FromU128U64.from u).val = u.val :=
    core.convert.num.FromU128U64.from_val_eq _
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  have hi' : i.val = a.val / 2 ^ 64 := by rw [hi, Int.shiftRight_eq_div_pow]; norm_num
  have hi1' : i1.val = b.val / 2 ^ 64 := by rw [hi1, Int.shiftRight_eq_div_pow]; norm_num
  have hH : (IScalar.cast IScalarTy.I32 i).val = Int.bmod (a.val / 2 ^ 64) (2 ^ 32) := by
    rw [IScalar.cast_val_eq, hi']; rfl
  have hJ : (IScalar.cast IScalarTy.I32 i1).val = Int.bmod (b.val / 2 ^ 64) (2 ^ 32) := by
    rw [IScalar.cast_val_eq, hi1']; rfl
  step as ⟨i4, hi4⟩
  rw [hU, hU, hX, hY] at hi4
  step as ⟨i5, hi5, _⟩
  have hi5' : i5.val = 2 ^ 63 := by
    rw [hi5]; simp only [Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.U128_numBits_eq]; norm_num
  step as ⟨i6, hi6⟩
  try (case hmax => rw [hi4, hi5']; simp only [U128.max, U128.numBits, UScalarTy.U128_numBits_eq]; omega)
  step as ⟨t0, hr, _⟩
  have hr' : t0.val = ((a.val % 2 ^ 64).toNat * (b.val % 2 ^ 64).toNat + 2 ^ 63) / 2 ^ 64 := by
    rw [hr, hi6, hi4, hi5', Nat.shiftRight_eq_div_pow]
  -- the signed cross products
  have hal : (UScalar.hcast IScalarTy.I128 (IScalar.hcast UScalarTy.U64 a)).val = a.val % 2 ^ 64 := by
    rw [UScalar.hcast_val_eq, hX, hXi]
    apply Int.bmod_eq_of_le <;> norm_num [IScalarTy.I128_numBits_eq] <;> omega
  have hbl : (UScalar.hcast IScalarTy.I128 (IScalar.hcast UScalarTy.U64 b)).val = b.val % 2 ^ 64 := by
    rw [UScalar.hcast_val_eq, hY, hYi]
    apply Int.bmod_eq_of_le <;> norm_num [IScalarTy.I128_numBits_eq] <;> omega
  have hah : (core.convert.num.FromI128I32.from (IScalar.cast IScalarTy.I32 i)).val
      = Int.bmod (a.val / 2 ^ 64) (2 ^ 32) := by
    rw [core.convert.num.FromI128I32.from_val_eq, hH]
  have hbh : (core.convert.num.FromI128I32.from (IScalar.cast IScalarTy.I32 i1)).val
      = Int.bmod (b.val / 2 ^ 64) (2 ^ 32) := by
    rw [core.convert.num.FromI128I32.from_val_eq, hJ]
  have b32 (v : ℤ) : -2 ^ 31 ≤ Int.bmod v (2 ^ 32) ∧ Int.bmod v (2 ^ 32) < 2 ^ 31 := by
    have h1 := @Int.le_bmod v (2 ^ 32) (by positivity)
    have h2 := @Int.bmod_lt v (2 ^ 32) (by positivity)
    norm_num at h1 h2 ⊢; omega
  have pb (p q : ℤ) (hp : 0 ≤ p ∧ p < 2 ^ 64) (hq : -2 ^ 31 ≤ q ∧ q < 2 ^ 31) :
      -2 ^ 127 ≤ p * q ∧ p * q ≤ 2 ^ 127 - 1 := by
    constructor <;> nlinarith
  have hpx := pb _ _ ⟨hx0, hx1⟩ (b32 (b.val / 2 ^ 64))
  have hpy := pb _ _ ⟨hy0, hy1⟩ (b32 (a.val / 2 ^ 64))
  rw [mul_comm (b.val % 2 ^ 64)] at hpy
  step as ⟨i9, hi9⟩
  try (case hmin => rw [hal, hbh]; norm_num [I128.min]; linarith [hpx.1])
  try (case hmax => rw [hal, hbh]; norm_num [I128.max]; linarith [hpx.2])
  step as ⟨i12, hi12⟩
  try (case hmin => rw [hah, hbl]; norm_num [I128.min]; linarith [hpy.1])
  try (case hmax => rw [hah, hbl]; norm_num [I128.max]; linarith [hpy.2])
  rw [hal, hbh] at hi9
  rw [hah, hbl] at hi12
  step as ⟨i14, hi14, _⟩
  step as ⟨i21, hi21, _⟩
  -- names for the values
  generalize hZ : core.num.U128.wrapping_add
      (core.num.U128.wrapping_add t0 (IScalar.hcast UScalarTy.U128 i9))
      (IScalar.hcast UScalarTy.U128 i12) = z at hi14 hi21 ⊢
  generalize hH32 : IScalar.hcast UScalarTy.U32 (IScalar.cast IScalarTy.I32 i) = h32 at hi21 ⊢
  generalize hJ32 : IScalar.hcast UScalarTy.U32 (IScalar.cast IScalarTy.I32 i1) = j32 at hi21 ⊢
  generalize hC : core.num.U32.wrapping_mul h32 j32 = c at hi21 ⊢
  have hcv : c.val = h32.val * j32.val % 2 ^ 32 := by
    rw [← hC, core.num.U32.wrapping_mul_val_eq]
    simp only [U32.size, UScalar.size, UScalarTy.U32_numBits_eq]
  have hh32 : (h32.val : ℤ) = Int.bmod (a.val / 2 ^ 64) (2 ^ 32) % 2 ^ 32 := by
    rw [← hH32, IScalar.hcast_val_eq, hH]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hj32 : (j32.val : ℤ) = Int.bmod (b.val / 2 ^ 64) (2 ^ 32) % 2 ^ 32 := by
    rw [← hJ32, IScalar.hcast_val_eq, hJ]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  -- the top-word term is `hi hj` modulo 2^32
  have hCmod : (c.val : ℤ) % 2 ^ 32 =
      (Int.bmod (a.val / 2 ^ 64) (2 ^ 32) * Int.bmod (b.val / 2 ^ 64) (2 ^ 32)) % 2 ^ 32 := by
    have hcvZ : (c.val : ℤ) = ((h32.val : ℤ) * j32.val) % 2 ^ 32 := by
      rw [hcv]; simp only [Int.natCast_emod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcvZ, hh32, hj32, Int.emod_emod, ← Int.mul_emod]
  -- the low word `z`
  have hzv : (z.val : ℤ) = ((((a.val % 2 ^ 64) * (b.val % 2 ^ 64) + 2 ^ 63) / 2 ^ 64
      + ((a.val % 2 ^ 64) * Int.bmod (b.val / 2 ^ 64) (2 ^ 32)) % 2 ^ 128) % 2 ^ 128
      + (Int.bmod (a.val / 2 ^ 64) (2 ^ 32) * (b.val % 2 ^ 64)) % 2 ^ 128) % 2 ^ 128 := by
    rw [← hZ, core.num.U128.wrapping_add_val_eq, core.num.U128.wrapping_add_val_eq,
      IScalar.hcast_val_eq, IScalar.hcast_val_eq, hr', hi9, hi12]
    simp only [U128.size, UScalar.size, UScalarTy.U128_numBits_eq]
    push_cast
    simp (disch := omega) only [Int.toNat_of_nonneg]
  have hz0 : (0 : ℤ) ≤ z.val := by positivity
  have hzlt : (z.val : ℤ) < 2 ^ 128 := by rw [hzv]; exact Int.emod_lt_of_pos _ (by norm_num)
  -- the top word
  have htop : (core.convert.num.FromI128I32.from (UScalar.hcast IScalarTy.I32
      (core.num.U32.wrapping_add (UScalar.cast UScalarTy.U32 i14) c))).val =
      Int.bmod (((z.val : ℤ) / 2 ^ 64 % 2 ^ 32 + c.val) % 2 ^ 32) (2 ^ 32) := by
    rw [core.convert.num.FromI128I32.from_val_eq, UScalar.hcast_val_eq, core.num.U32.wrapping_add_val_eq,
      UScalar.cast_val_eq, hi14, Nat.shiftRight_eq_div_pow]
    simp only [U32.size, UScalar.size, UScalarTy.U32_numBits_eq, IScalarTy.I32_numBits_eq]
    push_cast; rfl
  have htb := @Int.le_bmod (((z.val : ℤ) / 2 ^ 64 % 2 ^ 32 + c.val) % 2 ^ 32) (2 ^ 32) (by positivity)
  have htb2 := @Int.bmod_lt (((z.val : ℤ) / 2 ^ 64 % 2 ^ 32 + c.val) % 2 ^ 32) (2 ^ 32) (by positivity)
  generalize hT : Int.bmod (((z.val : ℤ) / 2 ^ 64 % 2 ^ 32 + c.val) % 2 ^ 32) (2 ^ 32) = T at htop htb htb2
  have hi21' : i21.val = T * 2 ^ 64 := by
    rw [hi21, htop, Int.shiftLeft_eq]
    simp only [I128.size, I128.numBits, IScalarTy.I128_numBits_eq]
    apply Int.bmod_eq_of_le <;> norm_num at htb htb2 ⊢ <;> omega
  have hlow : (UScalar.hcast IScalarTy.I128 (UScalar.cast UScalarTy.U64 z)).val = (z.val : ℤ) % 2 ^ 64 := by
    rw [UScalar.hcast_val_eq, UScalar.cast_val_eq]
    simp only [UScalarTy.U64_numBits_eq, IScalarTy.I128_numBits_eq]
    apply Int.bmod_eq_of_le <;> push_cast <;> omega
  rw [or_val _ _ T hi21' (by norm_num at htb htb2 ⊢; omega) (by norm_num at htb htb2 ⊢; omega)
    (by rw [hlow]; omega) (by rw [hlow]; omega), hi21', hlow, ← hT]
  have key := mul_core (a.val % 2 ^ 64) (b.val % 2 ^ 64) (Int.bmod (a.val / 2 ^ 64) (2 ^ 32))
    (Int.bmod (b.val / 2 ^ 64) (2 ^ 32)) (((a.val % 2 ^ 64) * (b.val % 2 ^ 64) + 2 ^ 63) / 2 ^ 64)
    c.val hCmod
  simp only at key
  rw [hzv, key]
  rfl

/-- On normalised inputs the truncation of the high halves is invisible: `mulRust = Spec.Fixed.mul`. -/
theorem mulRust_eq (a b : ℤ) (ha : Spec.Fixed.InWord a) (hb : Spec.Fixed.InWord b) :
    mulRust a b = Spec.Fixed.mul a b := by
  unfold Spec.Fixed.InWord at ha hb
  unfold mulRust Spec.Fixed.mul
  dsimp only
  have e1 : Int.bmod (a / 2 ^ 64) (2 ^ 32) = a / 2 ^ 64 := by
    apply Int.bmod_eq_of_le <;> norm_num at ha ⊢ <;> omega
  have e2 : Int.bmod (b / 2 ^ 64) (2 ^ 32) = b / 2 ^ 64 := by
    apply Int.bmod_eq_of_le <;> norm_num at hb ⊢ <;> omega
  rw [e1, e2]
  apply word_congr
  generalize a / 2 ^ 64 * (b / 2 ^ 64) = P
  generalize a / 2 ^ 64 * (b % 2 ^ 64) = Q
  generalize b / 2 ^ 64 * (a % 2 ^ 64) = S
  simp only [Int.bmod_def]
  norm_num
  split_ifs <;> omega

/-- Rust `mul(a, b)` on normalised (sign-extended 96-bit) inputs: the product rounded to nearest with
ties up, `Spec.Fixed.mul` (`word(((hi hj) << 64) + hi y + hj x + round(x y / 2^64))`). -/
theorem fixed_mul_spec (a b : Std.I128) (ha : Spec.Fixed.InWord a.val) (hb : Spec.Fixed.InWord b.val) :
    ∃ r, signing.fixed.mul a b = ok r ∧ r.val = Spec.Fixed.mul a.val b.val := by
  obtain ⟨r, hr, hv⟩ := fixed_mul_mod a b
  exact ⟨r, hr, hv.trans (mulRust_eq _ _ ha hb)⟩

/-! ### Byte tables and stored words -/

open FalconQ64.Refine.FixedLimbAux FalconQ64.Refine.FixedLimbAux.StorageAux in
/-- Rust `sine(i)` (adapted from an earlier formalisation: `sine_spec`). -/
theorem fixed_sine_spec (i : Std.Usize) (hi : i.val < 512) :
    ∃ r, signing.fixed.sine i = ok r ∧ r.val = sineTable i.val := by
  have hlen : signing.fixed.SIN.val.length = 4096 := by simp
  apply FalconQ64.Refine.exists_ok_of_spec
  unfold signing.fixed.sine
  step*
  · cases r with
    | Ok a => exact ⟨a, rfl⟩
    | Err e =>
      exfalso
      cases e
      exact r_post (by rw [s_post1, i2_post]; omega)
  · subst r_post
    simp only at *
    have hab : bytes.val = s.val := (‹bytes.val = s.val ∧ bytes.length = 8›).1
    rw [U64_from_le_bytes_val, hab, s_post, i2_post, i1_post]
    unfold sineTable
    simp [bytesOf, List.map_drop, List.map_take, List.slice]

open FalconQ64.Refine.FixedLimbAux FalconQ64.Refine.FixedLimbAux.StorageAux in
/-- Rust `slope_word(j) = le96(&SLOPE[12 j..])` (adapted from an earlier formalisation: `slope_word_spec`). -/
theorem fixed_slope_word_spec (j : Std.Usize) (hj : j.val < 512) :
    ∃ r, signing.fixed.slope_word j = ok r ∧ r.val = slopeTable j.val := by
  have hlen : signing.fixed.SLOPE.val.length = 6144 := by simp
  apply FalconQ64.Refine.exists_ok_of_spec
  unfold signing.fixed.slope_word
  step*
  obtain ⟨r, h1, h2⟩ := FixedLimbAux.le96_spec s (by rw [s_post1, i_post]; simp; omega)
  rw [h1, WP.spec_ok, h2]
  unfold slopeTable
  rw [s_post, i_post]
  simp [bytesOf, List.map_drop]

/-- Rust `gamma_word(gamma, i)`: the 8-byte cell `i` as a signed 64-bit word, doubled (`<< 1`)
(`Spec.Storage.nodeOnline true ∘ readNode true`). -/
theorem fixed_gamma_word_spec (gamma : Slice Std.U8) (i : Std.Usize)
    (hlen : 8 * (i.val + 1) ≤ gamma.length) :
    ∃ r, signing.fixed.gamma_word gamma i = ok r ∧
      r.val = Spec.Storage.nodeOnline true
        (Spec.Storage.readNode true (Spec.Storage.segment (gamma.val.map (·.val)) (8 * i.val) 8)) :=
  FixedLimbAux.gamma_word_spec gamma i hlen

/-- The table words are words: `sine < 2^64`, `slope ∈ InWord`. -/
theorem tables_words : (∀ i, sineTable i < 2 ^ 64) ∧ ∀ j, Spec.Fixed.InWord (slopeTable j) := by
  constructor
  · intro i
    unfold sineTable
    have := FalconQ64.Math.Storage.leValue_take_lt ((signing.fixed.SIN.val.map (·.val)).drop (8 * i))
      (fun b hb => by
        have := List.mem_of_mem_drop hb
        simp only [List.mem_map] at this
        obtain ⟨x, -, rfl⟩ := this; exact x.hBounds) 8
    simpa using this
  · intro j
    unfold slopeTable Spec.Fixed.InWord
    have h := FalconQ64.Math.Storage.leValue_take_lt ((signing.fixed.SLOPE.val.map (·.val)).drop (12 * j))
      (fun b hb => by
        have := List.mem_of_mem_drop hb
        simp only [List.mem_map] at this
        obtain ⟨x, -, rfl⟩ := this; exact x.hBounds) 12
    have := FalconQ64.Math.Storage.signExtend_range 96 (by norm_num) _ h
    norm_num at this ⊢; exact this

/-- The public tables of the code (the slope component `slopeTable` has the same body as
`Refine.Tree.slopeTable`). -/
def codeTables : Spec.Walk.Tables := ⟨sineTable, slopeTable⟩

theorem codeTables_words :
    (∀ i, codeTables.sine i < 2 ^ 64) ∧ ∀ j, Spec.Fixed.InWord (codeTables.slope j) :=
  tables_words

/-- The code's slope word of slot 1 (degree four) is `−1`, so slot 1 is on the direct
axis. -/
theorem codeTables_slope_one : codeTables.slope 1 = -2 ^ 64 := by
  show slopeTable 1 = -2 ^ 64
  decide +kernel

/-! ### Slices of tree words (helpers) -/

/-- The zero tree word (default of `twAt` past the end). -/
def dTW : signing.fixed.TreeWord := ⟨0#u64, 0#i32⟩

theorem twAt_eq (s : Slice signing.fixed.TreeWord) (k : ℕ) : twAt s k = twVal ((s.val[k]?).getD dTW) := by
  unfold twAt dTW; rw [List.getD_eq_getElem?_getD]

theorem twAt_lt (s : Slice signing.fixed.TreeWord) (k : ℕ) (hk : k < s.val.length) :
    twAt s k = twVal (s.val[k]) := by
  rw [twAt_eq, List.getElem?_eq_getElem hk]; rfl

theorem twAt_set' (s : Slice signing.fixed.TreeWord) (i : ℕ) (x : signing.fixed.TreeWord) (k : ℕ)
    (hi : i < s.val.length) :
    twVal (((s.val.set i x)[k]?).getD dTW) = if k = i then twVal x else twAt s k := by
  rw [twAt_eq]
  by_cases hk : k = i
  · subst hk; rw [if_pos rfl, List.getElem?_set_self hi]; rfl
  · rw [if_neg hk, List.getElem?_set_ne (Ne.symm hk)]

theorem twAt_sset (s : Slice signing.fixed.TreeWord) (i : Std.Usize) (x : signing.fixed.TreeWord)
    (hi : i.val < s.length) (k : ℕ) :
    twAt (s.set i x) k = if k = i.val then twVal x else twAt s k := by
  rw [twAt_eq, Slice.set_val_eq, twAt_set' _ _ _ _ (by simpa [Slice.length] using hi)]

theorem twAt_setSlice (s : Slice signing.fixed.TreeWord) (j : ℕ) (l : List signing.fixed.TreeWord) (k : ℕ)
    (hl : j + l.length ≤ s.length) :
    twAt (s.setSlice! j l) k = if j ≤ k ∧ k < j + l.length then twVal ((l[k - j]?).getD dTW) else twAt s k := by
  rw [twAt_eq, twAt_eq, Slice.setSlice!_val]
  split_ifs with h
  · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨h.1, by omega, by simp only [Slice.length] at hl; omega⟩]
  · push_neg at h
    by_cases hk : k < j
    · rw [List.setSlice!_getElem?_prefix _ _ _ _ hk]
    · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega)]

/-! ### Step triples of the word operations (for `step`) -/

theorem t_add (a b : signing.fixed.TreeWord) :
    signing.fixed.add a b ⦃ r => twVal r = Spec.Fixed.add (twVal a) (twVal b) ⦄ := by
  obtain ⟨r, h, hv⟩ := fixed_add_spec a b; rw [h, WP.spec_ok]; exact hv

theorem t_sub (a b : signing.fixed.TreeWord) :
    signing.fixed.sub a b ⦃ r => twVal r = Spec.Fixed.sub (twVal a) (twVal b) ⦄ := by
  obtain ⟨r, h, hv⟩ := fixed_sub_spec a b; rw [h, WP.spec_ok]; exact hv

theorem t_unpack (w : signing.fixed.TreeWord) :
    signing.fixed.unpack w ⦃ r => r.val = twVal w ∧ -2 ^ 95 ≤ r.val ∧ r.val < 2 ^ 95 ⦄ := by
  obtain ⟨r, h, hv⟩ := fixed_unpack_spec w
  rw [h, WP.spec_ok, hv]; exact ⟨rfl, twVal_inWord w⟩

theorem t_pack (x : Std.I128) :
    signing.fixed.pack x ⦃ w => twVal w = Spec.Fixed.pk x.val ⦄ := by
  obtain ⟨w, h, -, -, hv, -⟩ := fixed_pack_spec x; rw [h, WP.spec_ok]; exact hv

theorem t_mul (a b : Std.I128) (ha1 : -2 ^ 95 ≤ a.val) (ha2 : a.val < 2 ^ 95)
    (hb1 : -2 ^ 95 ≤ b.val) (hb2 : b.val < 2 ^ 95) :
    signing.fixed.mul a b ⦃ r => r.val = Spec.Fixed.mul a.val b.val ∧ -2 ^ 95 ≤ r.val ∧ r.val < 2 ^ 95 ⦄ := by
  obtain ⟨r, h, hv⟩ := fixed_mul_spec a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
  rw [h, WP.spec_ok, hv]
  refine ⟨rfl, ?_⟩
  unfold Spec.Fixed.mul; exact word_bounds _

/-- `Spec.Fixed.adjust` is the wrapped sum or difference. -/
theorem adjust_eq (subtract : Bool) (a b : ℤ) :
    Spec.Fixed.adjust subtract a b = if subtract then Spec.Fixed.sub a b else Spec.Fixed.add a b := by
  unfold Spec.Fixed.adjust Spec.Fixed.sub Spec.Fixed.add
  cases subtract <;> simp [pk_eq_word]

/-! ### `adjust_branch` (`signing/mod.rs`) -/

namespace AdjLoop

attribute [local step] t_add t_sub

def Inv (left0 corr : Slice signing.fixed.TreeWord) (subtract : Bool) (m : ℕ)
    (it : core.ops.range.Range Std.Usize) (left : Slice signing.fixed.TreeWord) : Prop :=
  it.end.val = m ∧ it.start.val ≤ m ∧ left.length = left0.length ∧
  (∀ k < it.start.val, twAt left k = Spec.Fixed.adjust subtract (twAt left0 k) (twAt corr k)) ∧
  (∀ k, it.start.val ≤ k → twAt left k = twAt left0 k)

theorem body (left0 corr : Slice signing.fixed.TreeWord) (subtract : Bool) (m : ℕ)
    (hm1 : m ≤ left0.length) (hm2 : m ≤ corr.length) (it : core.ops.range.Range Std.Usize)
    (left : Slice signing.fixed.TreeWord) (hI : Inv left0 corr subtract m it left) :
    signing.adjust_branch_loop.body corr subtract it left ⦃ r => match r with
      | .done l' => Inv left0 corr subtract m it l' ∧ it.start.val = m
      | .cont (it', l') => Inv left0 corr subtract m it' l' ∧ it'.end.val - it'.start.val < it.end.val - it.start.val ⦄ := by
  obtain ⟨he, hs, hl, hdone, hrest⟩ := hI
  unfold signing.adjust_branch_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, it1⟩ ⟨ho, hs1, he1⟩
    subst ho
    have hlen1 : it.start.val < left.val.length := by
      show it.start.val < left.length; rw [hl]; omega
    have hlen2 : it.start.val < corr.val.length := by
      show it.start.val < corr.length; omega
    have hL := hrest it.start.val le_rfl
    cases subtract
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step*
      subst_vars
      have hv : twVal tw = Spec.Fixed.adjust false (twAt left0 it.start.val) (twAt corr it.start.val) := by
        rw [tw_post, ← twAt_lt _ _ hlen1, ← twAt_lt _ _ hlen2, hL, adjust_eq]; rfl
      have key : ∀ q, twAt (left.set it.start tw) q = if q = it.start.val then twVal tw else twAt left q := fun q => by
        rw [twAt_sset _ _ _ (by simp only [Slice.length]; omega)]
      refine ⟨⟨by rw [he1], by omega, by simp [hl], ?_, ?_⟩, by rw [hs1, he1]; omega⟩
      · intro k hk; rw [hs1] at hk; rw [key]
        by_cases hk' : k = it.start.val
        · rw [if_pos hk', hv, hk']
        · rw [if_neg hk']; exact hdone k (by omega)
      · intro k hk; rw [hs1] at hk; rw [key, if_neg (by omega)]; exact hrest k (by omega)
    · simp only [↓reduceIte]
      step*
      subst_vars
      have hv : twVal tw = Spec.Fixed.adjust true (twAt left0 it.start.val) (twAt corr it.start.val) := by
        rw [tw_post, ← twAt_lt _ _ hlen1, ← twAt_lt _ _ hlen2, hL, adjust_eq]; rfl
      have key : ∀ q, twAt (left.set it.start tw) q = if q = it.start.val then twVal tw else twAt left q := fun q => by
        rw [twAt_sset _ _ _ (by simp only [Slice.length]; omega)]
      refine ⟨⟨by rw [he1], by omega, by simp [hl], ?_, ?_⟩, by rw [hs1, he1]; omega⟩
      · intro k hk; rw [hs1] at hk; rw [key]
        by_cases hk' : k = it.start.val
        · rw [if_pos hk', hv, hk']
        · rw [if_neg hk']; exact hdone k (by omega)
      · intro k hk; rw [hs1] at hk; rw [key, if_neg (by omega)]; exact hrest k (by omega)
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, it1⟩ ⟨ho, _⟩
    subst ho
    simp
    exact ⟨⟨he, hs, hl, hdone, hrest⟩, by omega⟩

end AdjLoop

/-- Rust `adjust_branch(left, correction, subtract)` (`signing/mod.rs`): the first
`min(left.len(), correction.len())` words become `pack(a ∓ b)` (`Spec.Fixed.adjust`), the others are
unchanged. -/
theorem adjust_branch_spec (left correction : Slice signing.fixed.TreeWord) (subtract : Bool) :
    ∃ left', signing.adjust_branch left correction subtract = ok left' ∧ left'.length = left.length ∧
      ∀ i < left.length, twAt left' i =
        if i < correction.length then Spec.Fixed.adjust subtract (twAt left i) (twAt correction i)
        else twAt left i := by
  apply FalconQ64.Refine.exists_ok_of_spec
  unfold signing.adjust_branch
  simp only [lift]
  have hc : (core.cmp.impls.OrdUsize.min (Slice.len left) (Slice.len correction)).val =
      min left.length correction.length := by
    rw [core.cmp.impls.OrdUsize.min_val, Slice.len_val, Slice.len_val]
  rw [bind_ok]
  unfold signing.adjust_branch_loop
  apply loop.spec_decr_nat (fun p => p.1.end.val - p.1.start.val)
    (fun p => AdjLoop.Inv left correction subtract (min left.length correction.length) p.1 p.2)
  · rintro ⟨it, l⟩ hI'
    apply WP.spec_mono (AdjLoop.body left correction subtract _
      (Nat.min_le_left _ _) (Nat.min_le_right _ _) it l hI')
    rintro (⟨it', l'⟩ | l') hr
    · exact hr
    · obtain ⟨⟨-, -, hl, hdone, hrest⟩, hst⟩ := hr
      refine ⟨hl, fun i hi => ?_⟩
      split_ifs with hic
      · exact hdone i (by omega)
      · exact hrest i (by omega)
  · exact ⟨hc, by simp, rfl, fun k hk => by simp at hk, fun k _ => rfl⟩

/-! ### `mul_root` (`signing/fixed.rs`) -/

/-- Root word `k` read by `read_root(&root[10 k..])` (`Spec.Storage.readRoot`). -/
def rootAt (root : Slice Std.U8) (k : ℕ) : ℤ :=
  Spec.Storage.readRoot ((root.val.map (·.val)).drop (10 * k))

/-- One slot `i < h` of `mul_root` with the roots read from the bytes (`Spec.Fixed.rootSlot` with
`rootWord t` replaced by `rootAt root`). -/
def rootSlotAt (root : Slice Std.U8) (x : ℕ → ℤ) (h i : ℕ) : ℤ × ℤ :=
  let a := x i
  let b := x (h + i)
  let c := rootAt root i
  let d := rootAt root (h + i)
  let ac := Spec.Fixed.mul a c
  let bd := Spec.Fixed.mul b d
  let total := Spec.Fixed.mul (Spec.Fixed.word (a + b)) (Spec.Fixed.word (c + d))
  (Spec.Fixed.pk (ac - bd), Spec.Fixed.pk (total - ac - bd))

theorem rootAt_bounds (root : Slice Std.U8) (k : ℕ) : -2 ^ 79 ≤ rootAt root k ∧ rootAt root k < 2 ^ 79 := by
  unfold rootAt Spec.Storage.readRoot
  have hw := FalconQ64.Math.Storage.leValue_take_lt ((root.val.map (·.val)).drop (10 * k))
    (fun b hb => by
      have := List.mem_of_mem_drop hb
      simp only [List.mem_map] at this
      obtain ⟨x, -, rfl⟩ := this; exact x.hBounds) Spec.Storage.rootCellBytes
  have := FalconQ64.Math.Storage.signExtend_range (8 * Spec.Storage.rootCellBytes)
    (by simp [Spec.Storage.rootCellBytes]) _ hw
  simp only [Spec.Storage.rootCellBytes] at this ⊢
  norm_num at this ⊢; exact this

theorem word_mod (x : ℤ) : Spec.Fixed.word x % 2 ^ 96 = x % 2 ^ 96 := by
  unfold Spec.Fixed.word; simp only [Int.bmod_def]; norm_num; split_ifs <;> omega

/-- The difference of two stored products, in the C order of `RXC_MUL` (stored words, then
`rx_sub`), is the stored exact difference. -/
theorem sub_pk_pk (u v : ℤ) :
    Spec.Fixed.sub (Spec.Fixed.pk u) (Spec.Fixed.pk v) = Spec.Fixed.pk (u - v) := by
  unfold Spec.Fixed.sub; simp only [pk_eq_word]; apply word_congr
  have := word_mod u; have := word_mod v; omega

theorem sub_sub_pk (T u v : ℤ) :
    Spec.Fixed.sub (Spec.Fixed.sub (Spec.Fixed.pk T) (Spec.Fixed.pk u)) (Spec.Fixed.pk v) =
      Spec.Fixed.pk (T - u - v) := by
  unfold Spec.Fixed.sub; simp only [pk_eq_word]; apply word_congr
  have := word_mod T; have := word_mod u; have := word_mod v
  have := word_mod (Spec.Fixed.word T - Spec.Fixed.word u); omega

namespace RootLoop
open FalconQ64.Refine.FixedLimbAux FalconQ64.Refine.FixedLimbAux.StorageAux

theorem t_read_root (cell : Slice Std.U8) (hc : 10 ≤ cell.length) :
    read_root cell ⦃ r => r.val = Spec.Storage.readRoot (bytesOf cell.val) ⦄ := by
  obtain ⟨r, h, hv⟩ := FixedLimbAux.read_root_spec cell hc
  rw [h, WP.spec_ok]; exact hv

attribute [local step] t_read_root t_unpack t_pack t_mul t_add t_sub

def Inv (root : Slice Std.U8) (h : ℕ) (x0 : ℕ → ℤ) (it : core.ops.range.Range Std.Usize)
    (tw : Slice signing.fixed.TreeWord) : Prop :=
  it.end.val = h ∧ it.start.val ≤ h ∧ tw.length = 2 * h ∧
  (∀ j < it.start.val, twAt tw j = (rootSlotAt root x0 h j).1 ∧ twAt tw (h + j) = (rootSlotAt root x0 h j).2) ∧
  (∀ j, it.start.val ≤ j → j < h → twAt tw j = x0 j ∧ twAt tw (h + j) = x0 (h + j))

theorem body (root : Slice Std.U8) (h : Std.Usize) (hroot : 10 * (2 * h.val) ≤ root.length)
    (x0 : ℕ → ℤ) (it : core.ops.range.Range Std.Usize)
    (tws : Slice signing.fixed.TreeWord) (hI : Inv root h.val x0 it tws) :
    signing.fixed.mul_root_loop.body root h it tws ⦃ r => match r with
      | .done tw' => Inv root h.val x0 it tw' ∧ it.start.val = h.val
      | .cont (it', tw') => Inv root h.val x0 it' tw' ∧ it'.end.val - it'.start.val < it.end.val - it.start.val ⦄ := by
  obtain ⟨he, hs, hl, hdone, hrest⟩ := hI
  unfold signing.fixed.mul_root_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, it1⟩ ⟨ho, hs1, he1⟩
    subst ho
    have hcv : ∀ j, j < 2 * h.val → Spec.Storage.readRoot (bytesOf (root.val.drop (10 * j))) = rootAt root j := by
      intro j _; rw [bytesOf_drop]; rfl
    have hrw (j : ℕ) := rootAt_bounds root j
    obtain ⟨hA, hB⟩ := hrest it.start.val le_rfl (by omega)
    have hR : (ROOT_CELL_BYTES : Std.Usize).val = 10 := by unfold ROOT_CELL_BYTES; rfl
    step*
    all_goals try (simp only [hR] at *)
    all_goals try (simp only [Slice.length, Usize.max] at *; omega)
    have hlen : tws.val.length = 2 * h.val := hl
    have pkR : ∀ x : ℤ, -2 ^ 79 ≤ x → x < 2 ^ 79 → Spec.Fixed.pk x = x := by
      intro x h1 h2; rw [pk_eq_word]; unfold Spec.Fixed.word; apply Int.bmod_eq_of_le <;> norm_num <;> omega
    have ea : twVal a = x0 it.start.val := by
      rw [a_post, ← twAt_lt _ _ (by omega), hA]
    have eb : twVal b = x0 (h.val + it.start.val) := by
      rw [b_post, ← twAt_lt _ _ (by rw [i1_post]; omega), i1_post, hB]
    have ec : twVal c = rootAt root it.start.val := by
      rw [c_post, i3_post, s_post, i2_post, hcv _ (by omega)]; exact pkR _ (hrw _).1 (hrw _).2
    have ed : twVal d = rootAt root (h.val + it.start.val) := by
      rw [d_post, i5_post, s1_post, i4_post, i1_post, hcv _ (by omega)]; exact pkR _ (hrw _).1 (hrw _).2
    have v1 : twVal tw = (rootSlotAt root x0 h.val it.start.val).1 := by
      rw [tw_post, m2_post, m3_post, i11_post, i14_post, i9_post, i10_post, i12_post, i13_post,
        ea, eb, ec, ed, sub_pk_pk]; rfl
    have v2 : twVal tw1 = (rootSlotAt root x0 h.val it.start.val).2 := by
      rw [tw1_post, m02_post, m01_post, m2_post, m3_post, i8_post, i6_post, i7_post, m0_post, m1_post,
        i11_post, i14_post, i9_post, i10_post, i12_post, i13_post, ea, eb, ec, ed, sub_sub_pk]; rfl
    have key : ∀ q, twAt s2 q = if q = it.start.val then twVal tw
        else if q = h.val + it.start.val then twVal tw1 else twAt tws q := by
      intro q
      rw [s2_post, twAt_sset _ _ _ (by simp [t1_post, Slice.length]; rw [i1_post]; omega), t1_post,
        twAt_sset _ _ _ (by simp only [Slice.length]; omega), i1_post]
      by_cases hq : q = h.val + it.start.val
      · rw [if_pos hq, if_neg (by omega), if_pos hq]
      · simp only [if_neg hq]
    refine ⟨⟨by rw [he1]; exact he, by omega, by simp [s2_post, t1_post, hl], ?_, ?_⟩, by rw [hs1, he1]; omega⟩
    · intro j hj
      rw [hs1] at hj
      rw [key, key]
      by_cases hj' : j = it.start.val
      · subst hj'
        rw [if_pos rfl, if_neg (by omega), if_pos rfl]
        exact ⟨v1, v2⟩
      · rw [if_neg hj', if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hdone j (by omega)
    · intro j hj1 hj2
      rw [hs1] at hj1
      rw [key, key, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hrest j (by omega) hj2
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, it1⟩ ⟨ho, _⟩
    subst ho
    simp
    exact ⟨⟨he, hs, hl, hdone, hrest⟩, by omega⟩

end RootLoop

/-- Rust `mul_root(t, root)` for an even number of words: slot `i < h = t.len()/2` holds
`(pack(ac − bd), pack(total − ac − bd))` with the roots read from the bytes (`rootSlotAt`). -/
theorem mul_root_spec_bytes (tw : Slice signing.fixed.TreeWord) (root : Slice Std.U8)
    (heven : tw.length % 2 = 0) (hroot : 10 * tw.length ≤ root.length) :
    ∃ tw', signing.fixed.mul_root tw root = ok tw' ∧ tw'.length = tw.length ∧
      ∀ i < tw.length / 2,
        twAt tw' i = (rootSlotAt root (twAt tw) (tw.length / 2) i).1 ∧
        twAt tw' (tw.length / 2 + i) = (rootSlotAt root (twAt tw) (tw.length / 2) i).2 := by
  apply FalconQ64.Refine.exists_ok_of_spec
  unfold signing.fixed.mul_root
  step as ⟨h, hh⟩
  have hh' : h.val = tw.length / 2 := by rw [hh, Slice.len_val]
  unfold signing.fixed.mul_root_loop
  apply loop.spec_decr_nat (fun p => p.1.end.val - p.1.start.val)
    (fun p => RootLoop.Inv root h.val (twAt tw) p.1 p.2)
  · rintro ⟨it, tw0⟩ hI
    apply WP.spec_mono (RootLoop.body root h (by rw [hh']; omega) (twAt tw) it tw0 hI)
    rintro (⟨it', tw'⟩ | tw') hr
    · exact hr
    · obtain ⟨⟨he, hs, hl, hdone, -⟩, hst⟩ := hr
      refine ⟨by rw [hl, hh']; omega, fun i hi => ?_⟩
      rw [← hh']
      exact hdone i (by omega)
  · refine ⟨rfl, by simp, by show tw.length = 2 * h.val; rw [hh']; omega, fun j hj => absurd hj (by simp), fun j _ _ => ⟨rfl, rfl⟩⟩

/-- The same in terms of the expanded key (`Spec.Fixed.mulRoot`). -/
theorem root_cell_val (t : Spec.Storage.ExpandedKey) (hin : Spec.Storage.InRange t) (root : Slice Std.U8)
    (hroot : root.val.map (·.val) = t.roots.flatMap Spec.Storage.rootCell) (j : ℕ) (hj : j < t.n) :
    rootAt root j = Spec.Walk.rootWord t j := by
  obtain ⟨-, -, -, -, hrl, -, -, -, -, -, -, -, hroots, -, -, -, -⟩ := hin
  unfold rootAt Spec.Storage.readRoot
  have hseg := FalconQ64.Math.Storage.segment_flatMap t.roots Spec.Storage.rootCell 10
    (fun a => by simp [Spec.Storage.rootCell, Spec.Storage.leBytes, Spec.Storage.rootCellBytes]) j
    (by rw [hrl]; exact hj)
  unfold Spec.Storage.segment at hseg
  rw [hroot, show Spec.Storage.rootCellBytes = 10 from rfl, hseg]
  rw [show Spec.Walk.rootWord t j = t.roots.getD j 0 from rfl, List.getD_eq_getElem _ _ (by rw [hrl]; exact hj)]
  have := FalconQ64.Math.Storage.readRoot_rootCell t.roots[j] (hroots _ (List.getElem_mem _))
  unfold Spec.Storage.readRoot at this
  rw [List.take_of_length_le (by simp [Spec.Storage.rootCell, Spec.Storage.leBytes,
    Spec.Storage.rootCellBytes])] at this
  simpa [Spec.Storage.rootCellBytes] using this

theorem mul_root_spec (tw : Slice signing.fixed.TreeWord) (root : Slice Std.U8) (t : Spec.Storage.ExpandedKey)
    (hin : Spec.Storage.InRange t) (hroot : root.val.map (·.val) = t.roots.flatMap Spec.Storage.rootCell)
    (hlen : tw.length = t.n) :
    ∃ tw', signing.fixed.mul_root tw root = ok tw' ∧ tw'.length = tw.length ∧
      ∀ i < t.n, twAt tw' i = Spec.Fixed.mulRoot t (twAt tw) i := by
  have hn : t.n = 2 * (t.n / 2) := by
    obtain ⟨hl, -⟩ := hin
    unfold Spec.Storage.ExpandedKey.n; rcases hl with h | h <;> rw [h] <;> norm_num
  have hrl : root.length = 10 * t.n := by
    have := congrArg List.length hroot
    rw [List.length_map, FalconQ64.Math.Storage.length_flatMap_const _ _ 10
      (fun a => by simp [Spec.Storage.rootCell, Spec.Storage.leBytes, Spec.Storage.rootCellBytes])] at this
    obtain ⟨-, -, -, -, hr, -⟩ := hin
    rw [hr] at this; exact this
  obtain ⟨tw', h1, h2, h3⟩ := mul_root_spec_bytes tw root (by omega) (by rw [hrl, hlen])
  refine ⟨tw', h1, h2, fun i hi => ?_⟩
  have hc := root_cell_val t hin root hroot
  unfold Spec.Fixed.mulRoot Spec.Fixed.rootSlot
  rw [hlen] at h3
  by_cases hih : i < t.n / 2
  · rw [if_pos hih, (h3 i hih).1]
    unfold rootSlotAt
    rw [hc _ (by omega), hc _ (by omega)]
  · rw [if_neg hih]
    have := (h3 (i - t.n / 2) (by omega)).2
    rw [show t.n / 2 + (i - t.n / 2) = i by omega] at this
    rw [this]
    unfold rootSlotAt
    rw [hc _ (by omega), hc _ (by omega)]

/-! ### `center.rs` -/

/-- The multiply–shift correction `(61860950 d + 2^26) >> 27` of `residue_word` equals the
correction `⌊(5664 d + 6144)/q⌋` of `Spec.Fixed.residueQ64` for every centered residue
`|d| ≤ 6144`: `12289 (61860950 d + 2^26) = 2^27 (5664 d + 6144) + 3158 d + 2^26` and
`0 < 3158 d + 2^26 < 2^27` on that range, so both floors agree. -/
theorem correction_eq (d : ℤ) (h1 : -6144 ≤ d) (h2 : d ≤ 6144) :
    (d * 61860950 + 2 ^ 26) / 2 ^ 27 = Int.tdiv (d * 5664 + (16384 * 12289 + 6144)) 12289 - 16384 := by
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega

/-- Rust `residue_word(d)` for a centered residue `|d| ≤ 6144`: the fraction
`d·1501077717772768 + correction` (wrapping `u64`) and the sign of `d` as the integer part give the
stored word of value `Spec.Fixed.residueQ64 d` (below `2^64` in magnitude). -/
theorem residue_word_spec (d : Std.I16) (hd : |d.val| ≤ 6144) :
    ∃ r, signing.center.residue_word d = ok r ∧ twVal r = Spec.Fixed.residueQ64 d.val := by
  have hd1 : -6144 ≤ d.val := (abs_le.1 hd).1
  have hd2 : d.val ≤ 6144 := (abs_le.1 hd).2
  have hc := correction_eq d.val hd1 hd2
  apply FalconQ64.Refine.exists_ok_of_spec
  unfold signing.center.residue_word
  simp only [lift, bind_ok]
  have hdi : (core.convert.num.FromI64I16.from d).val = d.val := core.convert.num.FromI64I16.from_val_eq d
  step*
  all_goals try (simp only [hdi] at *; scalar_tac)
  have h2 : i2.val = 2 ^ 26 := by
    rw [i2_post, Int.shiftLeft_eq]; simp only [I64.size, I64.numBits, IScalarTy.I64_numBits_eq]; norm_num
  have hK : i4.val = (d.val * 61860950 + 2 ^ 26) / 2 ^ 27 := by
    rw [i4_post, i3_post, i1_post, hdi, h2, Int.shiftRight_eq_div_pow]; norm_num
  have hKb : -2832 ≤ i4.val ∧ i4.val ≤ 2832 := by rw [hK]; omega
  have hcK : (core.convert.num.FromI64I32.from (IScalar.cast IScalarTy.I32 i4)).val = i4.val := by
    rw [core.convert.num.FromI64I32.from_val_eq, IScalar.cast_val_eq]
    apply Int.bmod_eq_of_le <;> norm_num <;> omega
  have hraw : ((core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul (IScalar.hcast UScalarTy.U64 (core.convert.num.FromI64I16.from d))
        1501077717772768#u64)
      (IScalar.hcast UScalarTy.U64 (core.convert.num.FromI64I32.from (IScalar.cast IScalarTy.I32 i4)))).val : ℤ)
      = (d.val * 1501077717772768 + i4.val) % 2 ^ 64 := by
    have hCv : (1501077717772768#u64 : Std.U64).val = 1501077717772768 := by first | rfl | simp | decide
    rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, IScalar.hcast_val_eq,
      IScalar.hcast_val_eq, hdi, hcK, hCv]
    simp only [UScalar.size, UScalarTy.U64_numBits_eq]
    push_cast
    simp (disch := omega) only [Int.toNat_of_nonneg]
    omega
  have htop : (UScalar.hcast IScalarTy.I32
      (core.num.U32.wrapping_sub 0#u32 (core.convert.num.FromU32Bool.from (decide (d < 0#i16))))).val
      = if d.val < 0 then -1 else 0 := by
    by_cases hneg : d.val < 0
    · have hb : decide (d < 0#i16) = true := by simp only [decide_eq_true_eq]; scalar_tac
      rw [hb, if_pos hneg]
      simp [core.convert.num.FromU32Bool.from, core.num.U32.wrapping_sub_val_eq, UScalar.hcast_val_eq]
      all_goals (try simp only [U32.size, UScalarTy.U32_numBits_eq])
      all_goals norm_num [Int.bmod_def, U32.numBits, UScalarTy.U32_numBits_eq]
    · have hb : decide (d < 0#i16) = false := by simp only [decide_eq_false_iff_not]; scalar_tac
      rw [hb, if_neg hneg]
      simp [core.convert.num.FromU32Bool.from, core.num.U32.wrapping_sub_val_eq, UScalar.hcast_val_eq]
  simp only [signing.fixed.from_parts, WP.spec_ok]
  rw [show ∀ (f : Std.U64) (i : Std.I32), twVal ⟨f, i⟩ = i.val * 2 ^ 64 + (f.val : ℤ) from fun f i => rfl,
    htop, hraw]
  unfold Spec.Fixed.residueQ64
  rw [← hc, ← hK]
  split_ifs with hneg <;> omega

/-- Rust `mu_word(value, residue, zero)`: the stored residue word, plus the tree word `value`
(`fixed::add`) unless `zero`; its value is `Spec.Fixed.leafMu zero (twVal value) residue` for
every centered residue `|residue| ≤ 6144`. -/
theorem center_word_spec (value : signing.fixed.TreeWord) (d : Std.I16) (zero : Bool)
    (hd : |d.val| ≤ 6144) :
    ∃ r, signing.center.mu_word value d zero = ok r ∧
      twVal r = Spec.Fixed.leafMu zero (twVal value) d.val := by
  have hd1 : -6144 ≤ d.val := (abs_le.1 hd).1
  have hd2 : d.val ≤ 6144 := (abs_le.1 hd).2
  have hc := correction_eq d.val hd1 hd2
  obtain ⟨r0, hr0, hv0⟩ := residue_word_spec d hd
  have hR : -2 ^ 64 ≤ Spec.Fixed.residueQ64 d.val ∧ Spec.Fixed.residueQ64 d.val < 2 ^ 64 := by
    unfold Spec.Fixed.residueQ64; rw [← hc]; omega
  have hV := twVal_inWord value
  unfold Spec.Fixed.InWord at hV
  unfold signing.center.mu_word
  rw [hr0, bind_ok]
  cases zero
  · obtain ⟨s, hs, hsv⟩ := fixed_add_spec r0 value
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨s, hs, ?_⟩
    rw [hsv, hv0]
    unfold Spec.Fixed.leafMu Spec.Fixed.muWord Spec.Fixed.add
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hb : Int.bmod (twVal value + Spec.Fixed.residueQ64 d.val) (2 ^ 128) =
        twVal value + Spec.Fixed.residueQ64 d.val := by
      apply Int.bmod_eq_of_le <;> norm_num <;> omega
    rw [hb, add_comm]
  · simp only [↓reduceIte]
    refine ⟨r0, rfl, ?_⟩
    rw [hv0]
    unfold Spec.Fixed.leafMu Spec.Fixed.muWord Spec.Fixed.word
    simp only [↓reduceIte, zero_add]
    have hb1 : Int.bmod (Spec.Fixed.residueQ64 d.val) (2 ^ 128) = Spec.Fixed.residueQ64 d.val := by
      apply Int.bmod_eq_of_le <;> norm_num <;> omega
    have hb2 : Int.bmod (Spec.Fixed.residueQ64 d.val) (2 ^ 96) = Spec.Fixed.residueQ64 d.val := by
      apply Int.bmod_eq_of_le <;> norm_num <;> omega
    rw [hb1, hb2]

/-- Rust `checked_integer(integer)`: `(integer * valid, !valid)`. -/
theorem checked_integer_spec (I : Std.I32) :
    ∃ r, signing.center.checked_integer I = ok r ∧
      r.1.val = (Spec.Fixed.checkedInteger I.val).1 ∧ r.2 = (Spec.Fixed.checkedInteger I.val).2 := by
  apply FalconQ64.Refine.exists_ok_of_spec
  unfold signing.center.checked_integer
  by_cases hc : (-32748 : ℤ) ≤ I.val ∧ I.val ≤ 32746
  · have hb : (decide ((-32748)#i32 ≤ I) && decide (I ≤ 32746#i32)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> scalar_tac
    rw [hb]
    simp only [lift, core.convert.num.FromI32Bool.from, ↓reduceIte, bind_ok]
    step as ⟨i1, h1⟩
    simp only [Spec.Fixed.checkedInteger, if_pos hc, h1]
    simp
  · have hb : (decide ((-32748)#i32 ≤ I) && decide (I ≤ 32746#i32)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_contra h; push_neg at h; apply hc; constructor <;> scalar_tac
    rw [hb]
    simp only [lift, core.convert.num.FromI32Bool.from, Bool.false_eq_true, ↓reduceIte, bind_ok]
    step as ⟨i1, h1⟩
    simp only [Spec.Fixed.checkedInteger, if_neg hc, h1]
    simp

end FalconQ64.Refine.FixedLimb
