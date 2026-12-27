import FalconQ64.Math.FullGram
import FalconQ64.Refine.Gram

/-!
# The extracted determinant flag, before the separate norm test

The extracted `bind_lifted` operation consumes signed byte slices. Its
successful flag alone, independently of SHAKE and the later numerical
checks, proves the integer equation from Appendix A.2.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.Gram

open FalconQ64.Spec FalconQ64.Spec.Gram FalconQ64.Math.Gram

private theorem coeff_abs (v : List Std.I8) (k : ℕ) :
    |intCoeff (v.map (·.val)) k| ≤ 128 := by
  unfold intCoeff
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : v[k]? with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.getD_some, abs_le]
    have := x.hBounds
    simp at this
    omega

private theorem recovered_slot (d : ℕ) (hd : d ≤ 10) (f g F : List ℤ) (i : ℕ) (hi : i < 2 ^ d) :
    let r := gResidues (2 ^ d) f g F
    ((liftedForward (gLift (2 ^ d) r)).getD i 0 : ZMod QQ) =
      slotEval QQ liftedRoot d (gRecovered (2 ^ d) f g F) i := by
  intro r
  rw [(liftedForward_spec d hd _ (by simp [gLift]) (gLift_lt (2 ^ d) r)).2.2 i hi]
  unfold slotEval
  refine Finset.sum_congr rfl (fun k hk => ?_)
  unfold natCoeff
  rw [gLift, getD_map_range, ite_eq_left (Finset.mem_range.mp hk), (gWord_spec _).2.2.1]
  push_cast
  rw [ZMod.natCast_self, zero_add]
  rfl

private theorem bind_exact (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d) (f g F : List ℤ)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : F.length = 2 ^ d)
    (hf8 : ∀ x ∈ f, -128 ≤ x ∧ x ≤ 127) (hg8 : ∀ x ∈ g, -128 ≤ x ∧ x ≤ 127)
    (hF8 : ∀ x ∈ F, -128 ≤ x ∧ x ≤ 127)
    (hf' : ∀ k, |intCoeff f k| ≤ 128) (hg' : ∀ k, |intCoeff g k| ≤ 128)
    (hF' : ∀ k, |intCoeff F k| ≤ 128) (hs : (bindLifted f g F).1 = 0) :
    let G := gRecovered (2 ^ d) f g F
    (∀ i < 2 ^ d, slotEval Q qRoot d (intCoeff f) i ≠ 0) ∧
    PublicCond d (intCoeff f) (intCoeff g) (bindLifted f g F).2.2 ∧
    (∀ k < 2 ^ d, |G k| ≤ 127) ∧
    ∀ k < 2 ^ d, negaMul (2 ^ d) (intCoeff f) G k -
      negaMul (2 ^ d) (intCoeff g) (intCoeff F) k = constPoly 12289 k := by
  let r := gResidues (2 ^ d) f g F
  let bG := liftedForward (gLift (2 ^ d) r)
  simp only [bindLifted, hf] at hs
  change determinantBad (2 ^ d) (liftedEval f) (liftedEval g) (liftedEval F) bG
    (gBad (2 ^ d) r (zeroBad (2 ^ d) (liftedEval f) 0)) = 0 at hs
  unfold determinantBad gBad zeroBad at hs
  rw [foldl_or_eq_zero, foldl_or_eq_zero, foldl_or_eq_zero] at hs
  obtain ⟨⟨⟨-, hzero⟩, hsmall⟩, hdet⟩ := hs
  obtain ⟨-, -, hfe⟩ := liftedEval_spec d hd f hf hf8
  obtain ⟨-, hgb, hge⟩ := liftedEval_spec d hd g hg hg8
  obtain ⟨-, hFb, hFe⟩ := liftedEval_spec d hd F hF hF8
  have hunit : ∀ i < 2 ^ d, slotEval Q qRoot d (intCoeff f) i ≠ 0 := by
    intro i hi hz
    have hu := hzero i hi
    rw [bool_toNat_eq_zero, decide_eq_false_iff_not] at hu
    have hc := (slotEval_mod_q d _ i _ (hfe i hi)).trans hz
    apply hu
    simpa only [ZMod.val_natCast, Nat.mod_mod, ZMod.val_zero] using congrArg ZMod.val hc
  have hG : ∀ k < 2 ^ d, |gRecovered (2 ^ d) f g F k| ≤ 127 := by
    intro k hk
    have h := gWord_spec (r.getD k 0)
    have h₁ := h.2.2.2.1.mp (hsmall k hk)
    exact abs_le.mpr (by rw [show gRecovered (2 ^ d) f g F k = _ from h.2.2.2.2 h₁]; exact h₁)
  refine ⟨hunit, ?_, hG, determinant_exact d hd _ _ _ _ (fun k _ => hf' k)
    (fun k _ => hg' k) (fun k _ => hF' k) (fun k hk => (hG k hk).trans (by decide)) ?_⟩
  · simp only [bindLifted, hf]
    exact ((strictCross_core d hd h9 f g F hf hg hF hf8 hg8 hF8).2.2.2.1 hunit).1
  · intro i hi
    have eq := hdet i hi
    have hp : 0 < QQ := by norm_num [QQ]
    have hQ : ((Q : ℕ) : ZMod QQ) = 12289 := by norm_num [Q]
    rw [determinantFlag_eq_zero _ _ _ _ (getD_lt_of_mem _ _ hp hgb i)
      (getD_lt_of_mem _ _ hp hFb i), ← ZMod.natCast_eq_natCast_iff'] at eq
    push_cast at eq
    have hslot : ((bG.getD i 0 : ℕ) : ZMod QQ) =
        slotEval QQ liftedRoot d (gRecovered (2 ^ d) f g F) i := recovered_slot d hd f g F i hi
    rw [hfe i hi, hslot, hge i hi, hFe i hi, hQ] at eq
    exact eq

/-- A zero flag from the actual extracted operation certifies every
coefficient, without a norm hypothesis and without any SHAKE contract. -/
theorem bind_lifted_ntru (f g bigF : Slice Std.I8) (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : bigF.length = 2 ^ d)
    (work : Slice Std.U32) (pub : Slice Std.U16)
    (hW : work.length = 4 * 2 ^ d) (hP : pub.length = 2 ^ d) :
    ∃ r, falcon_scalar.preparation.gram_ntt.bind_lifted f g bigF work pub = ok r ∧
      (r.1.val = 0 →
        let a := f.val.map (·.val)
        let b := g.val.map (·.val)
        let c := bigF.val.map (·.val)
        let G := gRecovered (2 ^ d) a b c
        (∀ i < 2 ^ d, slotEval Q qRoot d (intCoeff a) i ≠ 0) ∧
        PublicCond d (intCoeff a) (intCoeff b) (r.2.2.val.map (·.val)) ∧
        (∀ k < 2 ^ d, |G k| ≤ 127) ∧
        ∀ k < 2 ^ d, negaMul (2 ^ d) (intCoeff a) G k -
          negaMul (2 ^ d) (intCoeff b) (intCoeff c) k = constPoly 12289 k) := by
  obtain ⟨r, hr, he, -, hp, -⟩ := bind_lifted_spec f g bigF d hd h9 hf hg hF work pub hW hP
  refine ⟨r, hr, fun hz => ?_⟩
  rw [hp]
  exact bind_exact d hd h9 _ _ _ (by rw [List.length_map]; exact hf)
    (by rw [List.length_map]; exact hg) (by rw [List.length_map]; exact hF)
    (i8_mem_bound f.val) (i8_mem_bound g.val) (i8_mem_bound bigF.val)
    (coeff_abs f.val) (coeff_abs g.val) (coeff_abs bigF.val) (he.symm.trans hz)

end FalconQ64.Refine.Gram
