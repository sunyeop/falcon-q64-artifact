/-
Appendix A.3 for both extracted profiles.  Starting with the encoded
secret, use the recovered integer coefficients as the input of all
the small transforms and all the recursive fft_to calls. Their actual
outputs obey the single stage bound M + E, with no extra screening.
-/
import FalconQ64.Refine.FullExpansionDiagonal
import FalconQ64.Refine.FullExpansionRootPrefixJoin

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion.CrossFFT

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Refine.Spectrum
open FalconQ64.Math.Spectrum
open FalconQ64.Math.FullExpansion (UnitModQ)
open FalconQ64.Math.FullExpansion.Root (M E)
open FalconQ64.Math.FullExpansion.Root.Prefix

variable {n e i : ℕ} {f g F G : Poly n} {raw : Slice Std.U8} {w : Workspace n}
  {cross : Slice Std.I32}

abbrev Family := ℕ → Buffers

def Sized (n : ℕ) (b : Family) : Prop :=
  ∀ e, 1 ≤ e → e ≤ stages n → ∀ i < stride n e, (b e i).length = 2 ^ e

theorem buffers (hn : n = 512 ∨ n = 1024) : ∃ b, Sized n b := by
  obtain ⟨hk, _, hd⟩ := stages_eq n hn
  have h (e : ℕ) (he : e ≤ stages n) : ∃ s : Slice Slot, s.length = 2 ^ e :=
    buffer (Std.Array.repeat 2#usize 0#i128) (2 ^ e)
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 9 by omega)).trans (by decide))
  classical
  refine ⟨fun e _ => if he : e ≤ stages n then (h e he).choose else
    (h 0 (Nat.zero_le _)).choose, ?_⟩
  intro e _ he i _
  dsimp only
  rw [dite_eq_left he]
  exact (h e he).choose_spec

/-- The output index e ranges from 1 through log₂(n/2).  Every valid
offset at every such level is an actual successful extracted call. -/
structure Transform (n : ℕ) (cross : Slice Std.I32) (output scratch v : Family) : Prop where
  stages_ok : ∀ e, 1 ≤ e → e ≤ stages n → Stage n e cross (output e) (scratch e) (v e)
  error : ∀ e, 1 ≤ e → e ≤ stages n →
    size n e (values (v e) - exactStage n e (readI32 cross)) ≤ budget n e (readI32 cross) ∧
    budget n e (readI32 cross) ≤ E n
  norm_le : ∀ e, 1 ≤ e → e ≤ stages n → size n e (values (v e)) ≤ M n + E n
  strict : M n + E n < 2 ^ 29

variable {output scratch v : Family}

theorem Input.transform (h : Input raw w f g F G cross) (hk : KeyCond n f g F G)
    (ho : Sized n output) (hs : Sized n scratch) :
    ∃ v, Transform n cross output scratch v := by
  have step (e : ℕ) (he : 1 ≤ e ∧ e ≤ stages n) :=
    stage_spec hk.deg h.length he.1 he.2 (output e) (scratch e)
      (ho e he.1 he.2) (hs e he.1 he.2)
  classical
  let v : Family := fun e =>
    if he : 1 ≤ e ∧ e ≤ stages n then (step e he).choose else output e
  have hv (e : ℕ) (h1 : 1 ≤ e) (h2 : e ≤ stages n) :
      Stage n e cross (output e) (scratch e) (v e) := by
    dsimp only [v]
    rw [dite_eq_left (And.intro h1 h2)]
    exact (step e ⟨h1, h2⟩).choose_spec
  refine ⟨v, hv, ?_, ?_, Math.FullExpansion.Root.cross_range hk.deg⟩
  · intro e h1 h2
    have hh := all_stages twiddleTable code_certified.twiddle hk h1 h2
    rw [(hv e h1 h2).error_eq, read_eq h.coeff]
    exact ⟨hh.error, hh.budget_le⟩
  · intro e h1 h2
    exact ((hv e h1 h2).norm h1 h2 hk h.coeff).1

theorem Transform.bound (h : Transform n cross output scratch v)
    (h1 : 1 ≤ e) (h2 : e ≤ stages n) :
    size n e (values (v e)) < 2 ^ 29 := (h.norm_le e h1 h2).trans_lt h.strict

theorem Transform.words (h : Transform n cross output scratch v)
    (h1 : 1 ≤ e) (h2 : e ≤ stages n) (hi : i < stride n e) :
    ∀ a ∈ (v e i).val, ∀ x ∈ a.val, |x.val| < 2 ^ 93 :=
  (h.stages_ok e h1 h2).words (h.bound h1 h2) hi

theorem Transform.join (h : Transform n cross output scratch v)
    (hn : n = 512 ∨ n = 1024) (h1 : 1 ≤ e) (h2 : e + 1 ≤ stages n)
    (hi : i < stride n (e + 1)) (dst : Slice Slot) (hdst : dst.length = 2 ^ (e + 1)) :
    ∃ src : Slice Slot, src.val = (v e i).val ++ (v e (i + stride n (e + 1))).val ∧
      preparation.strict_spectrum.join_layer dst src = ok (v (e + 1) i) :=
  (h.stages_ok e h1 (by omega)).join_result (h.stages_ok (e + 1) (by omega) h2)
    hn h1 h2 (h.bound h1 (by omega)) hi dst hdst

/-- For arbitrary initial buffers at the top, the returned slice is
the last member of the family, including the original integer words. -/
theorem Transform.top (h : Transform n cross output scratch v)
    (hn : n = 512 ∨ n = 1024) (hc : cross.length = n)
    (dst tmp : Slice Slot) (hd : dst.length = n / 2) (ht : tmp.length = n / 2) :
    ∃ scr, preparation.strict_spectrum.fft_to dst tmp cross 0#usize 1#usize =
      ok (v (stages n) 0, scr) ∧ scr.length = n / 2 := by
  obtain ⟨hk, hN, _⟩ := stages_eq n hn
  have hs : stride n (stages n) = 1 := by simp [stride]
  have htop := (h.stages_ok (stages n) (by omega) le_rfl).lanes 0 (by omega)
  have hp : (1#usize).val * 2 ^ (Spec.Spectrum.fftDepth n + 4) = n := by
    change 1 * 2 ^ (Spec.Spectrum.fftDepth n + 3 + 1) = n
    rw [one_mul, pow_succ, hN]
    omega
  obtain ⟨⟨out, scr⟩, hout, _, hsl, hv⟩ := exists_ok_of_spec
    (fft_to_triple cross n hn hc (Spec.Spectrum.fftDepth n) le_rfl dst tmp 0#usize 1#usize
      hp (by decide) (hd.trans hN.symm) (ht.trans hN.symm))
  have heq : out = v (stages n) 0 := by
    apply laneOf_injective
    rw [htop, hs, hk, hv, fftTo_eq_compLevel]
    rfl
  exact ⟨scr, heq ▸ hout, hsl.trans hN⟩

theorem Transform.root_values (h : Transform n cross output scratch v)
    (hin : Input raw w f g F G cross) (hn : n = 512 ∨ n = 1024) (j : ℕ) (hj : j < n / 2) :
    values (v (stages n)) 0 j = cHat twiddleTable f g F G j ∧
    exactStage n (stages n) (readI32 cross) 0 j = slotB f g F G j := by
  have hk := (stages_eq n hn).1
  have hs := (h.stages_ok (stages n) (by omega) le_rfl).lanes 0 (by simp [stride])
  rw [read_eq hin.coeff, ← last_computed twiddleTable hn]
  refine ⟨?_, last_exact hn j hj⟩
  unfold values computed
  rw [hs, read_eq hin.coeff]

/-- Joint result for any suitable initial workspace and intermediate
buffers. All the calls refer to the very same recovered cross input. -/
theorem execute (he : Encoded n (bytesOf raw.val) f g F) (hu : UnitModQ f)
    (hk : KeyCond n f g F G) (w : Workspace n) (ho : Sized n output) (hs : Sized n scratch) :
    ∃ cross v, Input raw w f g F G cross ∧ Transform n cross output scratch v := by
  obtain ⟨cross, hin⟩ := input he hu hk w
  obtain ⟨v, hv⟩ := hin.transform hk ho hs
  exact ⟨cross, v, hin, hv⟩

/-- A.3 for every valid encoded key, with the workspace sizes discharged.
The norm is taken over all offset blocks together. -/
def Certificate (raw : Slice Std.U8) (f g F G : Poly n) : Prop :=
    ∃ (w : Workspace n) (cross : Slice Std.I32) (output scratch v : Family),
      Input raw w f g F G cross ∧ Sized n output ∧ Sized n scratch ∧
      DiagonalFFT.Certificate raw w f g F G cross ∧ DiagonalFFT.Executed raw w f g F G cross ∧
      Transform n cross output scratch v ∧
      (∀ e, 1 ≤ e → e ≤ stages n → size n e (values (v e)) ≤ M n + E n) ∧
      M n + E n < 2 ^ 29 ∧
      (∀ e, 1 ≤ e → e ≤ stages n → ∀ i < stride n e,
        ∀ a ∈ (v e i).val, ∀ x ∈ a.val, |x.val| < 2 ^ 93) ∧
      (∀ e, 1 ≤ e → e + 1 ≤ stages n → ∀ i < stride n (e + 1),
        ∀ dst : Slice Slot, dst.length = 2 ^ (e + 1) →
          ∃ src : Slice Slot, src.val = (v e i).val ++ (v e (i + stride n (e + 1))).val ∧
            preparation.strict_spectrum.join_layer dst src = ok (v (e + 1) i)) ∧
      (∀ dst tmp : Slice Slot, dst.length = n / 2 → tmp.length = n / 2 → ∃ scr,
        preparation.strict_spectrum.fft_to dst tmp cross 0#usize 1#usize =
          ok (v (stages n) 0, scr) ∧ scr.length = n / 2) ∧
      ∀ j < n / 2, values (v (stages n)) 0 j = cHat twiddleTable f g F G j ∧
        exactStage n (stages n) (readI32 cross) 0 j = slotB f g F G j

theorem valid_key (he : Encoded n (bytesOf raw.val) f g F) (hu : UnitModQ f)
    (hk : KeyCond n f g F G) :
    Certificate raw f g F G := by
  obtain ⟨w⟩ := workspace hk.deg
  obtain ⟨b, hb⟩ := buffers hk.deg
  obtain ⟨cross, v, hin, hv⟩ := execute he hu hk w hb hb
  have hdiag := DiagonalFFT.certified hin he hk
  exact ⟨w, cross, b, b, v, hin, hb, hb, hdiag, hdiag.execute hk, hv, hv.norm_le, hv.strict,
    fun _ h1 h2 _ hi => hv.words h1 h2 hi, fun _ h1 h2 _ hi => hv.join hk.deg h1 h2 hi,
    hv.top hk.deg hin.length,
    hv.root_values hin hk.deg⟩

end FalconQ64.Refine.FullExpansion.CrossFFT
