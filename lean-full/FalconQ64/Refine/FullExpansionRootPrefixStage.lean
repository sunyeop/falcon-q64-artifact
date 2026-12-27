/-
The three extracted functions that compute the cross-transform stages.
Each complete stage is a family of returned slices.  Its Euclidean
norm includes every lane of every slice at that height.
-/
import FalconQ64.Math.FullExpansionRootPrefix
import FalconQ64.Refine.FullExpansionRoot

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion.CrossFFT

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Refine.Spectrum
open FalconQ64.Math.Spectrum
open FalconQ64.Math.FullExpansion.Root (M E)
open FalconQ64.Math.FullExpansion.Root.Prefix

variable {n e i : ℕ} {f g F G : Poly n} {cross : Slice Std.I32}

/-- The small transforms are separate functions in the implementation.
For larger transforms retain the success of the call and both output sizes. -/
def Call (e : ℕ) (output scratch : Slice Slot) (cross : Slice Std.I32)
    (start step : Std.Usize) (out : Slice Slot) : Prop :=
  match e with
  | 0 => False
  | 1 => preparation.strict_spectrum.four_coefficients output cross start step = ok out
  | 2 => preparation.strict_spectrum.eight_coefficients output cross start step = ok out
  | d + 3 => ∃ scr, preparation.strict_spectrum.fft_to output scratch cross start step =
      ok (out, scr) ∧ scr.length = 2 ^ (d + 3)

theorem call_spec (hn : n = 512 ∨ n = 1024) (hc : cross.length = n)
    (he1 : 1 ≤ e) (he : e ≤ stages n) (start step : Std.Usize)
    (hi : start.val < step.val) (hs : step.val = stride n e)
    (output scratch : Slice Slot) (ho : output.length = 2 ^ e) (hw : scratch.length = 2 ^ e) :
    ∃ out, Call e output scratch cross start step out ∧ out.length = 2 ^ e ∧
      laneOf out = compLevel twiddleTable (readI32 cross) e start.val step.val := by
  have hcount : step.val * 2 ^ (e + 1) = n := by rw [hs, coeff_count hn he]
  obtain ⟨hk, _, _⟩ := stages_eq n hn
  match e with
  | 0 => omega
  | 1 =>
    norm_num at hcount
    obtain ⟨out, h, hl, hv⟩ := exists_ok_of_spec
      (four_coefficients_triple output ho cross start step n hc (by omega))
    exact ⟨out, h, hl, hv⟩
  | 2 =>
    norm_num at hcount
    obtain ⟨out, h, hl, hv⟩ := exists_ok_of_spec
      (eight_coefficients_triple output ho cross start step n hc (by omega))
    exact ⟨out, h, hl, hv⟩
  | d + 3 =>
    obtain ⟨⟨out, scr⟩, h, hl, hsl, hv⟩ := exists_ok_of_spec
      (fft_to_triple cross n hn hc d (by omega) output scratch start step hcount hi ho hw)
    rw [fftTo_eq_compLevel] at hv
    exact ⟨out, ⟨scr, h, hsl⟩, hl, hv⟩

abbrev Buffers := ℕ → Slice Slot

noncomputable def values (v : Buffers) : Lanes :=
  fun i j => toC ((laneOf (v i)).getD j (0, 0))

/-- Every offset is evaluated on the same input slice. The sizes and
the exact integer outputs follow from the extracted operations. -/
structure Stage (n e : ℕ) (cross : Slice Std.I32) (output scratch v : Buffers) : Prop where
  calls : ∀ i < stride n e, ∃ start step : Std.Usize,
    start.val = i ∧ step.val = stride n e ∧ Call e (output i) (scratch i) cross start step (v i)
  length : ∀ i < stride n e, (v i).length = 2 ^ e
  lanes : ∀ i < stride n e,
    laneOf (v i) = compLevel twiddleTable (readI32 cross) e i (stride n e)

private theorem index_word (x : ℕ) (hx : x ≤ 1024) : ∃ a : Std.Usize, a.val = x :=
  ⟨UScalar.ofNatCore (ty := .Usize) x (by scalar_tac), by simp only [UScalar.ofNatCore_val_eq]⟩

theorem stage_spec (hn : n = 512 ∨ n = 1024) (hc : cross.length = n)
    (he1 : 1 ≤ e) (he : e ≤ stages n) (output scratch : Buffers)
    (ho : ∀ i < stride n e, (output i).length = 2 ^ e)
    (hw : ∀ i < stride n e, (scratch i).length = 2 ^ e) :
    ∃ v, Stage n e cross output scratch v := by
  have hs : stride n e ≤ n := by
    exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ (e + 1))).trans
      (coeff_count hn he).le
  obtain ⟨step, hs'⟩ := index_word (stride n e) (by omega)
  have h (i : ℕ) (hi : i < stride n e) : ∃ out : Slice Slot,
      (∃ start : Std.Usize, start.val = i ∧ Call e (output i) (scratch i) cross start step out) ∧
      out.length = 2 ^ e ∧ laneOf out = compLevel twiddleTable (readI32 cross) e i (stride n e) := by
    obtain ⟨start, hi'⟩ := index_word i (by omega)
    obtain ⟨out, hcall, hl, hv⟩ := call_spec hn hc he1 he start step (by omega) hs'
      (output i) (scratch i) (ho i hi) (hw i hi)
    rw [hi', hs'] at hv
    exact ⟨out, ⟨start, hi', hcall⟩, hl, hv⟩
  classical
  let v : Buffers := fun i => if hi : i < stride n e then (h i hi).choose else output i
  have hv (i : ℕ) (hi : i < stride n e) : (∃ start : Std.Usize,
      start.val = i ∧ Call e (output i) (scratch i) cross start step (v i)) ∧
      (v i).length = 2 ^ e ∧ laneOf (v i) = compLevel twiddleTable (readI32 cross) e i (stride n e) := by
    dsimp only [v]
    rw [dite_eq_left hi]
    exact (h i hi).choose_spec
  refine ⟨v, ?_, fun i hi => (hv i hi).2.1, fun i hi => (hv i hi).2.2⟩
  intro i hi
  obtain ⟨start, hstart, hcall⟩ := (hv i hi).1
  exact ⟨start, step, hstart, hs', hcall⟩

variable {output scratch v : Buffers}

theorem Stage.size_eq (h : Stage n e cross output scratch v) :
    size n e (values v) = size n e (computed twiddleTable n e (readI32 cross)) := by
  unfold size values computed
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro i hi
  rw [h.lanes i (Finset.mem_range.mp hi)]

theorem Stage.error_eq (h : Stage n e cross output scratch v) :
    size n e (values v - exactStage n e (readI32 cross)) =
      size n e (computed twiddleTable n e (readI32 cross) - exactStage n e (readI32 cross)) := by
  unfold size
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.sub_apply, values, computed, h.lanes i (Finset.mem_range.mp hi)]

theorem read_eq {p : Poly n} (h : cross.val.map (·.val) = List.ofFn p) :
    readI32 cross = extend p := by
  funext i
  have hm := List.getD_map cross.val 0#i32 (n := i) (fun x => x.val)
  rw [h, Math.Theorem1.t1_getD_ofFn] at hm
  exact hm.symm

theorem Stage.norm (h : Stage n e cross output scratch v) (he1 : 1 ≤ e) (he : e ≤ stages n)
    (hk : KeyCond n f g F G) (hp : cross.val.map (·.val) = List.ofFn (crossPoly f g F G)) :
    size n e (values v) ≤ M n + E n ∧ M n + E n < 2 ^ 29 := by
  have hs := all_stages twiddleTable code_certified.twiddle hk he1 he
  rw [h.size_eq, read_eq hp]
  exact ⟨hs.norm_le, hs.strict⟩

end FalconQ64.Refine.FullExpansion.CrossFFT
