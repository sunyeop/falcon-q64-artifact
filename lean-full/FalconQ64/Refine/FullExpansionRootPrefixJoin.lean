/-
The stage layout agrees with the even/odd recursion of fft_to.
The strict A.3 bound implies a signed Q64 component bound of 2^93,
which supplies the range condition for the extracted join_layer.
-/
import FalconQ64.Refine.FullExpansionRootPrefixStage

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion.CrossFFT

open falcon_scalar
open FalconQ64.Spec.Spectrum (joinLayer Lane)
open FalconQ64.Refine.Spectrum
open FalconQ64.Math.Spectrum
open FalconQ64.Math.FullExpansion.Root.Prefix

variable {n e i : ℕ} {cross : Slice Std.I32} {output scratch v output' scratch' v' : Buffers}

theorem stride_step (he : e + 1 ≤ stages n) :
    stride n e = 2 * stride n (e + 1) := by
  unfold stride
  rw [show stages n - e = stages n - (e + 1) + 1 by omega, pow_succ']

/-- Both child offsets occur, and every transform at the lower height
is a child of a transform at the next height. -/
theorem child_offsets (he : e + 1 ≤ stages n) :
    i < stride n e ↔ ∃ k < stride n (e + 1), i = k ∨ i = k + stride n (e + 1) := by
  rw [stride_step he]
  constructor
  · intro hi
    by_cases h : i < stride n (e + 1)
    · exact ⟨i, h, Or.inl rfl⟩
    exact ⟨i - stride n (e + 1), by omega, Or.inr (by omega)⟩
  · rintro ⟨k, hk, hk'⟩
    omega

theorem Stage.join (h : Stage n e cross output scratch v)
    (h' : Stage n (e + 1) cross output' scratch' v')
    (he1 : 1 ≤ e) (he : e + 1 ≤ stages n) (hi : i < stride n (e + 1)) :
    laneOf (v' i) =
      joinLayer twiddleTable (laneOf (v i) ++ laneOf (v (i + stride n (e + 1)))) := by
  have hs := stride_step he
  rw [h'.lanes i hi, h.lanes i (by omega), h.lanes _ (by omega), hs]
  cases e with
  | zero => omega
  | succ r => rw [compLevel]

private theorem word_bound {x : ℤ} (h : |(x : ℝ) / 2 ^ 64| < 2 ^ 29) :
    |x| < 2 ^ 93 := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_lt_iff₀ (by positivity),
    ← pow_add] at h
  exact_mod_cast h

/-- The bound is for all components of all returned slots, including
the scratch slices that are combined into the next layer. -/
theorem Stage.words (h : Stage n e cross output scratch v)
    (hm : size n e (values v) < 2 ^ 29) (hi : i < stride n e) :
    ∀ a ∈ (v i).val, ∀ x ∈ a.val, |x.val| < 2 ^ 93 := by
  apply slots_bound
  intro z hz
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
  have hj' : j < 2 ^ e := by rwa [laneOf_length, h.length i hi] at hj
  have hb := (entry_le (values v) hi hj').trans_lt hm
  unfold values at hb
  rw [List.getD_eq_getElem _ _ hj] at hb
  exact ⟨word_bound ((Complex.abs_re_le_norm _).trans_lt hb),
    word_bound ((Complex.abs_im_le_norm _).trans_lt hb)⟩

theorem laneOf_injective : Function.Injective laneOf := by
  have hslot : Function.Injective (fun a : Slot => (ent a 0, ent a 1)) := by
    intro a b h
    apply Std.Array.ext
    apply List.ext_getElem (by simp)
    intro j ha hb
    have hj : j < 2 := by simpa using ha
    apply IScalar.eq_of_val_eq
    rw [getElem_eq_getD' _ _ 0#i128 ha, getElem_eq_getD' _ _ 0#i128 hb]
    change ent a j = ent b j
    interval_cases j
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  intro s t h
  exact Slice.ext _ _ (List.map_injective_iff.mpr hslot h)

/-- Recombine the actual child slices with the extracted join. The
result equals the whole returned slice at the next stage. -/
theorem Stage.join_result (h : Stage n e cross output scratch v)
    (h' : Stage n (e + 1) cross output' scratch' v')
    (hn : n = 512 ∨ n = 1024) (he1 : 1 ≤ e) (he : e + 1 ≤ stages n)
    (hm : size n e (values v) < 2 ^ 29) (hi : i < stride n (e + 1))
    (dst : Slice Slot) (hdst : dst.length = 2 ^ (e + 1)) :
    ∃ src : Slice Slot, src.val = (v i).val ++ (v (i + stride n (e + 1))).val ∧
      preparation.strict_spectrum.join_layer dst src = ok (v' i) := by
  obtain ⟨hk, _, hd⟩ := stages_eq n hn
  have he8 : e ≤ 8 := by omega
  have hs := stride_step he
  have hl : i < stride n e := by omega
  have hr : i + stride n (e + 1) < stride n e := by omega
  let cells := (v i).val ++ (v (i + stride n (e + 1))).val
  have hc : cells.length = 2 * 2 ^ e := by
    unfold cells
    rw [List.length_append, ← Slice.length, ← Slice.length,
      h.length i hl, h.length _ hr, two_mul]
  have hlen : cells.length ≤ Usize.max := by
    rw [hc]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2) he8)).trans
      (by scalar_tac : 2 * 2 ^ 8 ≤ Usize.max)
  let src := Slice.from cells hlen
  have hsrc : src.val = cells := Slice.from_val _ _
  have hsl : src.length = 2 * 2 ^ e := by rw [Slice.length, hsrc, hc]
  have hb : ∀ a ∈ src.val, ∀ x ∈ a.val, |x.val| < 2 ^ 124 := by
    intro a ha x hx
    rw [hsrc] at ha
    unfold cells at ha
    rw [List.mem_append] at ha
    refine lt_trans (b := 2 ^ 93) ?_ (by norm_num)
    exact ha.elim (fun l => h.words hm hl a l x hx) (fun r => h.words hm hr a r x hx)
  obtain ⟨out, ho, _, hv⟩ := exists_ok_of_spec
    (join_layer_triple dst src e he1 he8 hsl (by rw [hdst, pow_succ', hsl]) hb)
  have heq : out = v' i := by
    apply laneOf_injective
    rw [hv, laneOf_append (v i) (v (i + stride n (e + 1))) src hsrc, h.join h' he1 he hi]
  exact ⟨src, hsrc, heq ▸ ho⟩

end FalconQ64.Refine.FullExpansion.CrossFFT
