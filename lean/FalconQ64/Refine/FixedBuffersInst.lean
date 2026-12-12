/-
Instantiation: the per-word hypotheses of `Refine.FixedBuffers` are discharged with the theorems
of `Refine.FixedLimb`, giving hypothesis-free statements for the buffer functions of
`signing/fixed.rs`, with the code's tables
`FixedLimb.codeTables` (= `⟨sineTable, slopeTable⟩`, the same definitions as
`Spec.DirectSigner.directCodeTables` of `Spec/DirectCode.lean`).
-/
import FalconQ64.Refine.FixedBuffers
import FalconQ64.Refine.FixedLimb

open Aeneas Aeneas.Std Result

set_option linter.style.longLine false

namespace FalconQ64.Refine.FixedBuffers
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Refine.FixedLimb (codeTables)

theorem wordOps : WordOps :=
  ⟨FixedLimb.fixed_add_spec, FixedLimb.fixed_sub_spec, FixedLimb.fixed_neg_spec,
    FixedLimb.fixed_half_spec, FixedLimb.fixed_mul_ufrac_spec⟩

theorem sineTable_ok : SineTable codeTables := ⟨FixedLimb.fixed_sine_spec⟩

theorem wideOps : WideOps :=
  ⟨FixedLimb.fixed_word_spec, FixedLimb.fixed_mul_spec,
    fun x => by
      obtain ⟨w, h, -, -, h3, -⟩ := FixedLimb.fixed_pack_spec x
      exact ⟨w, h, h3⟩,
    FixedLimb.fixed_unpack_spec⟩

theorem slopeTable_ok : SlopeTable codeTables :=
  ⟨FixedLimb.fixed_slope_word_spec, fun j _ => FixedLimb.tables_words.2 j,
    by unfold swapped; rw [FixedLimb.codeTables_slope_one]; norm_num⟩

theorem byteReads : ByteReads :=
  ⟨FixedLimb.fixed_gamma_word_spec, fun cell hc => FixedLimbAux.read_root_spec cell hc⟩

/-! ## Hypothesis-free statements -/

/-- **`split_body`**. -/
theorem split_body_ok (f f0 f1 : Slice signing.fixed.TreeWord) (hn : ℕ)
    (hhn : hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512))
    (hf : f.length = 2 * hn) (hf0 : f0.length = hn) (hf1 : f1.length = hn) :
    ∃ g0 g1, signing.fixed.split_body f f0 f1 = ok (g0, g1) ∧ g0.length = hn ∧ g1.length = hn ∧
      ∀ i < hn, twAt g0 i = (Spec.Fixed.split codeTables (2 * hn) (twAt f)).1 i ∧
        twAt g1 i = (Spec.Fixed.split codeTables (2 * hn) (twAt f)).2 i :=
  split_body_spec wordOps sineTable_ok f f0 f1 hn hhn hf hf0 hf1

/-- **`split_into`**. -/
theorem split_into_ok (f f0 f1 : Slice signing.fixed.TreeWord) (hn : ℕ)
    (hhn : hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512))
    (hf : f.length = 2 * hn) (hf0 : f0.length = hn) (hf1 : f1.length = hn) :
    ∃ g0 g1, signing.fixed.split_into f f0 f1 = ok (g0, g1) ∧ g0.length = hn ∧ g1.length = hn ∧
      ∀ i < hn, twAt g0 i = (Spec.Fixed.split codeTables (2 * hn) (twAt f)).1 i ∧
        twAt g1 i = (Spec.Fixed.split codeTables (2 * hn) (twAt f)).2 i :=
  split_into_spec wordOps sineTable_ok f f0 f1 hn hhn hf hf0 hf1

/-- **`merge_body`**. -/
theorem merge_body_ok (f f0 f1 : Slice signing.fixed.TreeWord) (add_back : Bool) (hn : ℕ)
    (hhn : hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512))
    (hf : f.length = 2 * hn) (hf0 : f0.length = hn) (hf1 : f1.length = hn) :
    ∃ f', signing.fixed.merge_body f f0 f1 add_back = ok f' ∧ f'.length = 2 * hn ∧
      ∀ i < 2 * hn, twAt f' i =
        Spec.Fixed.merge codeTables (2 * hn) (restored add_back (twAt f0) (twAt f)) (twAt f1) i :=
  merge_body_spec wordOps sineTable_ok f f0 f1 add_back hn hhn hf hf0 hf1

/-- **`merge_corrected`**. -/
theorem merge_corrected_ok (f f0 f1 : Slice signing.fixed.TreeWord) (add_back : Bool) (hn : ℕ)
    (hhn : hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512))
    (hf : f.length = 2 * hn) (hf0 : f0.length = hn) (hf1 : f1.length = hn) :
    ∃ f', signing.fixed.merge_corrected f f0 f1 add_back = ok f' ∧ f'.length = 2 * hn ∧
      ∀ i < 2 * hn, twAt f' i =
        Spec.Fixed.merge codeTables (2 * hn) (restored add_back (twAt f0) (twAt f)) (twAt f1) i :=
  merge_corrected_spec wordOps sineTable_ok f f0 f1 add_back hn hhn hf hf0 hf1

/-- **`correct_body`**. -/
theorem correct_body_ok (dst a : Slice signing.fixed.TreeWord) (gamma : Slice Std.U8)
    (t : Storage.ExpandedKey) (d p h : ℕ) (hh : h ≤ 256) (hpar : h = 1 ∨ h % 2 = 0)
    (ha : a.length = 2 * h) (hdst : dst.length = 2 * h) (hgl : 8 * h ≤ gamma.length)
    (hgamma : ∀ i < h, Spec.Storage.nodeOnline true
        (Spec.Storage.readNode true (Spec.Storage.segment (bytesOf gamma.val) (8 * i) 8)) =
          nodeWord t d p i) :
    ∃ dst', signing.fixed.correct_body dst a gamma = ok dst' ∧ dst'.length = 2 * h ∧
      ∀ i < 2 * h, twAt dst' i = Spec.Fixed.correct codeTables t (4 * h) d p (twAt a) i :=
  correct_body_spec wordOps wideOps slopeTable_ok byteReads dst a gamma t d p h hh hpar ha hdst hgl hgamma

/-- **`correct`**. -/
theorem correct_ok (dst a : Slice signing.fixed.TreeWord) (gamma : Slice Std.U8)
    (t : Storage.ExpandedKey) (d p h : ℕ) (hh : h ≤ 256) (hpar : h = 1 ∨ h % 2 = 0)
    (ha : a.length = 2 * h) (hdst : dst.length = 2 * h) (hgl : 8 * h ≤ gamma.length)
    (hgamma : ∀ i < h, Spec.Storage.nodeOnline true
        (Spec.Storage.readNode true (Spec.Storage.segment (bytesOf gamma.val) (8 * i) 8)) =
          nodeWord t d p i) :
    ∃ dst', signing.fixed.correct dst a gamma = ok dst' ∧ dst'.length = 2 * h ∧
      ∀ i < 2 * h, twAt dst' i = Spec.Fixed.correct codeTables t (4 * h) d p (twAt a) i :=
  correct_spec wordOps wideOps slopeTable_ok byteReads dst a gamma t d p h hh hpar ha hdst hgl hgamma

end FalconQ64.Refine.FixedBuffers
