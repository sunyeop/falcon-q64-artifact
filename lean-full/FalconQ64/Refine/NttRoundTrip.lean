/-
End-to-end checks of the signing transforms on canonical residue words.
The conclusions are equations of the extracted functions on Rust slices.
-/
import FalconQ64.Math.NttRoundTrip
import FalconQ64.Refine.DirectOutputAux

namespace FalconQ64.Refine.NttRoundTrip

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec.Output FalconQ64.Math.Output.Aux
open FalconQ64.Refine.DirectOutput FalconQ64.Refine.DirectOutput.Aux

private theorem slice_eq {x y : Slice Std.I16} (h : ivals x = ivals y) : x = y := by
  apply Slice.ext
  unfold ivals ivalsL at h
  have hl : x.val.length = y.val.length := by simpa using congrArg List.length h
  apply List.ext_getElem hl
  intro i hi hj
  apply IScalar.eq_of_val_eq
  have h' := congrArg (fun l : List ℤ => l[i]?) h
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using h'

private theorem word_range {q : ℕ} {a : List ℤ} (h : Canon q a) : Words q a := by
  intro x hx
  exact ⟨le_trans (by norm_num) (h x hx).1, (h x hx).2⟩

private theorem compose (M : Modulus) (hM : M = modQ ∨ M = modP)
    (forward inverse : Slice Std.I16 → Result (Slice Std.I16))
    (hf : ∀ x : Slice Std.I16, x.length = 512 ∨ x.length = 1024 → Words M.Q (ivals x) →
      ∃ y, forward x = ok y ∧ ivals y = intToNtt M (ivals x))
    (hi : ∀ y : Slice Std.I16, y.length = 512 ∨ y.length = 1024 → Words M.Q (ivals y) →
      inverse y ⦃ z => ivals z = nttToInt M (ivals y) ∧ z.length = y.length ⦄)
    (x : Slice Std.I16) (hl : x.length = 512 ∨ x.length = 1024) (hc : Canon M.Q (ivals x)) :
    (forward x >>= inverse) = ok x ∧ (inverse x >>= forward) = ok x := by
  obtain ⟨d, hd1, hd, hdl⟩ := pow_of_n _ hl
  have hx : (ivals x).length = 2 ^ d := by
    change (iv x.val).length = _
    rw [← len_iv]
    exact hdl
  constructor
  · obtain ⟨y, hy, hxy⟩ := hf x hl (word_range hc)
    obtain ⟨hyl, hyc, _⟩ := intToNtt_spec M hM d _ hx hc
    rw [← hxy] at hyl hyc
    have hlen : y.length = x.length := by rw [len_iv, hdl]; exact hyl
    obtain ⟨z, hz, hv, _⟩ := exists_ok_of_spec (hi y (by rw [hlen]; exact hl) (word_range hyc))
    have hzx : z = x := by
      apply slice_eq
      rw [hv, hxy, Math.NttRoundTrip.nttToInt_intToNtt M hM d hd1 hd _ hx hc]
    rw [hy]
    exact (bind_ok y inverse).trans (hz.trans (congrArg Result.ok hzx))
  · obtain ⟨y, hy, hxy, hlen⟩ := exists_ok_of_spec (hi x hl (word_range hc))
    obtain ⟨_, hyc, _⟩ := nttToInt_spec M hM d hd1 hd _ hx hc
    rw [← hxy] at hyc
    obtain ⟨z, hz, hv⟩ := hf y (by rw [hlen]; exact hl) (word_range hyc)
    have hzx : z = x := by
      apply slice_eq
      rw [hv, hxy, Math.NttRoundTrip.intToNtt_nttToInt M hM d hd1 hd _ hx hc]
    rw [hy]
    exact (bind_ok y forward).trans (hz.trans (congrArg Result.ok hzx))

/-- Exact round trip for the transform modulo 12289. -/
theorem mq_roundtrip (x : Slice Std.I16) (hl : x.length = 512 ∨ x.length = 1024)
    (hc : Canon 12289 (ivals x)) :
    (mq.int_to_ntt x >>= mq.ntt_to_int) = ok x :=
  (compose modQ (.inl rfl) mq.int_to_ntt mq.ntt_to_int mq_int_to_ntt_spec mq_ntt_to_int_t x hl hc).1

/-- Exact round trip for the transform modulo 18433. -/
theorem mq2_roundtrip (x : Slice Std.I16) (hl : x.length = 512 ∨ x.length = 1024)
    (hc : Canon 18433 (ivals x)) :
    (mq2.int_to_ntt x >>= mq2.ntt_to_int) = ok x :=
  (compose modP (.inr rfl) mq2.int_to_ntt mq2.ntt_to_int mq2_int_to_ntt_spec' mq2_ntt_to_int_t x hl hc).1

/-- Inverse followed by forward, modulo 12289. -/
theorem mq_inverse_roundtrip (x : Slice Std.I16) (hl : x.length = 512 ∨ x.length = 1024)
    (hc : Canon 12289 (ivals x)) :
    (mq.ntt_to_int x >>= mq.int_to_ntt) = ok x :=
  (compose modQ (.inl rfl) mq.int_to_ntt mq.ntt_to_int mq_int_to_ntt_spec mq_ntt_to_int_t x hl hc).2

/-- Inverse followed by forward, modulo 18433. -/
theorem mq2_inverse_roundtrip (x : Slice Std.I16) (hl : x.length = 512 ∨ x.length = 1024)
    (hc : Canon 18433 (ivals x)) :
    (mq2.ntt_to_int x >>= mq2.int_to_ntt) = ok x :=
  (compose modP (.inr rfl) mq2.int_to_ntt mq2.ntt_to_int mq2_int_to_ntt_spec' mq2_ntt_to_int_t x hl hc).2

end FalconQ64.Refine.NttRoundTrip
