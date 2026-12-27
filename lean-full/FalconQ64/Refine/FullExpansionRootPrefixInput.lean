/-
Appendix A.3.  Produce the actual signed cross buffer from encoded
key bytes, before the calls to strict_spectrum.  This path uses no
assumption about SHAKE or the stored public-key hash.
-/
import FalconQ64.Math.FullExpansionRootPrefix
import FalconQ64.Refine.FullExpansionRoot

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion.CrossFFT

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Math.FullExpansion (UnitModQ)
open FalconQ64.Math.FullExpansion.Root.Prefix (valid_coefficients)

variable {n : ℕ} {f g F G : Poly n} {raw : Slice Std.U8}

/-- The subcalls may start with arbitrary contents in the workspace. -/
structure Workspace (n : ℕ) where
  f : Slice Std.I8
  g : Slice Std.I8
  bigF : Slice Std.I8
  fb : Slice Std.U8
  work : Slice Std.U32
  pub : Slice Std.U16
  dst : Slice Std.I32
  fl : f.length = n
  gl : g.length = n
  Fl : bigF.length = n
  fbl : fb.length = n
  wl : work.length = 4 * n
  pl : pub.length = n
  dl : dst.length = n

theorem buffer {α : Type} (a : α) (k : ℕ) (hk : k ≤ 4096) :
    ∃ s : Slice α, s.length = k := by
  have h : (List.replicate k a).length ≤ Usize.max := by
    rw [List.length_replicate]
    exact hk.trans (by scalar_tac : 4096 ≤ Usize.max)
  exact ⟨Slice.from _ h, by rw [Slice.length, Slice.from_val, List.length_replicate]⟩

theorem workspace (hn : n = 512 ∨ n = 1024) : Nonempty (Workspace n) := by
  obtain ⟨s, hs⟩ := buffer 0#i8 n (by omega)
  obtain ⟨b, hb⟩ := buffer 0#u8 n (by omega)
  obtain ⟨w, hw⟩ := buffer 0#u32 (4 * n) (by omega)
  obtain ⟨p, hp⟩ := buffer 0#u16 n (by omega)
  obtain ⟨c, hc⟩ := buffer 0#i32 n (by omega)
  exact ⟨⟨s, s, s, b, w, p, c, hs, hs, hs, hb, hw, hp, hc⟩⟩

private theorem field_slice (raw : Slice Std.U8) (off len : ℕ)
    (hr : off + len ≤ (bytesOf raw.val).length) (hl : len ≤ 1024) :
    ∃ s : Slice Std.U8, bytesOf s.val = Storage.segment (bytesOf raw.val) off len ∧
      s.length = len := by
  have h : ((raw.val.drop off).take len).length ≤ Usize.max := by
    rw [List.length_take]
    exact (min_le_left _ _).trans (hl.trans (by scalar_tac : 1024 ≤ Usize.max))
  refine ⟨Slice.from _ h, ?_, ?_⟩
  · simp only [Slice.from_val, Storage.segment, bytesOf, List.map_take, List.map_drop]
  · rw [Slice.length, Slice.from_val, List.length_take, List.length_drop]
    simp only [bytesOf, List.length_map] at hr
    omega

abbrev Decoding := Std.U32 × Slice Std.I8 × Slice Std.I8 × Slice Std.I8 × Slice Std.U8

structure Decoded (raw : Slice Std.U8) (w : Workspace n) (f g F : Poly n) (r : Decoding) : Prop where
  call : ∃ (fd gd bd : Slice Std.U8) (bits : Std.U32),
    bytesOf fd.val = Storage.segment (bytesOf raw.val) 1 (fieldLen n) ∧
    bytesOf gd.val = Storage.segment (bytesOf raw.val) (1 + fieldLen n) (fieldLen n) ∧
    bytesOf bd.val = Storage.segment (bytesOf raw.val) (1 + 2 * fieldLen n) n ∧
    bits.val = secretBits n ∧
    preparation.decode_secret fd gd bd bits w.f w.g w.bigF w.fb = ok r
  norm : (r.1.val : ℤ) = Spec.Gram.normSum n (List.ofFn f) (List.ofFn g)
  fv : r.2.1.val.map (·.val) = List.ofFn f
  gv : r.2.2.1.val.map (·.val) = List.ofFn g
  Fv : r.2.2.2.1.val.map (·.val) = List.ofFn F

theorem decode (he : Encoded n (bytesOf raw.val) f g F) (w : Workspace n) :
    ∃ r, Decoded raw w f g F r := by
  have hn := he.deg
  have hl := he.raw_len
  have hfl : fieldLen n ≤ 1024 := by
    rcases hn with h | h <;> rw [h] <;> norm_num [fieldLen, secretBits]
  have hnb : n * secretBits n ≤ 8 * fieldLen n := by
    rcases hn with h | h <;> rw [h] <;> norm_num [fieldLen, secretBits]
  obtain ⟨fd, hfd, hfl'⟩ := field_slice raw 1 (fieldLen n) (by omega) hfl
  obtain ⟨gd, hgd, hgl'⟩ := field_slice raw (1 + fieldLen n) (fieldLen n) (by omega) hfl
  obtain ⟨bd, hbd, hbl'⟩ := field_slice raw (1 + 2 * fieldLen n) n (by omega) (by omega)
  have hb : secretBits n = 6 ∧ n = 512 ∨ secretBits n = 5 ∧ n = 1024 := by
    rcases hn with h | h <;> rw [h] <;> norm_num [secretBits]
  obtain ⟨bits, hbits⟩ : ∃ b : Std.U32, b.val = secretBits n := by
    rcases hb with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨6#u32, h.symm⟩
    · exact ⟨5#u32, h.symm⟩
  obtain ⟨_, hf, hg, hF, _⟩ := Prepare.decodeInputs_fields _ _
    (Math.Theorem1.decodeInputs_of_encoded he) (secretBits n) hb
  dsimp only at hf hg hF
  obtain ⟨r, hr, hnorm, hfv, hgv, hFv, _⟩ := exists_ok_of_spec
    (Prepare.decode_secret_spec fd gd bd bits w.f w.g w.bigF w.fb
      (by omega) (by rw [w.fl]; omega) (w.gl.trans w.fl.symm) (w.Fl.trans w.fl.symm)
      (w.fbl.trans w.fl.symm) (by rw [w.fl, hbits, hfl']; exact hnb)
      (by rw [w.fl, hbits, hgl']; exact hnb) (by rw [w.fl, hbl']))
  have hbdlen : (bytesOf bd.val).length = n := by
    simp only [bytesOf, List.length_map]
    exact hbl'
  rw [w.fl, List.take_of_length_le hbdlen.le, hbd, ← hF] at hFv
  simp only [w.fl, hbits, hfd, hgd, ← hf, ← hg] at hnorm hfv hgv
  exact ⟨r, ⟨fd, gd, bd, bits, hfd, hgd, hbd, hbits, hr⟩, hnorm, hfv, hgv, hFv⟩

structure Input (raw : Slice Std.U8) (w : Workspace n) (f g F G : Poly n)
    (cross : Slice Std.I32) : Prop where
  calls : ∃ (r : Decoding) (b : Std.U32 × Slice Std.U32 × Slice Std.U16) (work' : Slice Std.U32),
    Decoded raw w f g F r ∧
    preparation.gram_ntt.bind_lifted r.2.1 r.2.2.1 r.2.2.2.1 w.work w.pub = ok b ∧
    b.1.val = 0 ∧ r.1.val ≤ 16822 ∧ b.2.2.val.map (·.val) = List.ofFn (publicKey n f g) ∧
    b.2.1.val.map (·.val) = (Spec.Gram.bindLifted
      (r.2.1.val.map (·.val)) (r.2.2.1.val.map (·.val)) (r.2.2.2.1.val.map (·.val))).2.1 ∧
    preparation.gram_ntt.cross_coefficients b.2.1 w.dst = ok (work', cross)
  length : cross.length = n
  coeff : cross.val.map (·.val) = List.ofFn (crossPoly f g F G)

private theorem mapped_length {α β : Type} (s : Slice α) (a : α → β) (p : Fin n → β)
    (h : s.val.map a = List.ofFn p) : s.length = n := by
  have h' := congrArg List.length h
  rw [List.length_map, List.length_ofFn] at h'
  exact h'

/-- No further acceptance hypotheses on the flag, norm or coefficients. -/
theorem input (he : Encoded n (bytesOf raw.val) f g F) (hu : UnitModQ f)
    (hk : KeyCond n f g F G) (w : Workspace n) :
    ∃ cross, Input raw w f g F G cross := by
  obtain ⟨r, hr⟩ := decode he w
  obtain ⟨d, hd, h9, hn⟩ : ∃ d : ℕ, d ≤ 10 ∧ 9 ≤ d ∧ 2 ^ d = n := by
    rcases hk.deg with h | h
    · exact ⟨9, by decide, by decide, h.symm⟩
    · exact ⟨10, by decide, by decide, h.symm⟩
  have hl := (mapped_length r.2.1 _ _ hr.fv).trans hn.symm
  have hgl := (mapped_length r.2.2.1 _ _ hr.gv).trans hn.symm
  have hFl := (mapped_length r.2.2.2.1 _ _ hr.Fv).trans hn.symm
  obtain ⟨b, hb, hflag, hw, hp, _⟩ := Refine.Gram.bind_lifted_spec r.2.1 r.2.2.1 r.2.2.2.1
    d hd h9 hl hgl hFl w.work w.pub (by rw [w.wl, hn]) (by rw [w.pl, hn])
  obtain ⟨⟨work', cross⟩, hc, hcv, hcl⟩ := Refine.Gram.cross_coefficients_spec
    r.2.1 r.2.2.1 r.2.2.2.1 d hd h9 hl hgl hFl b.2.1 w.dst hw (by rw [w.dl, hn])
  obtain ⟨hb0, hn0, hp0, hc0⟩ := valid_coefficients he hu hk
  simp only [hr.fv, hr.gv, hr.Fv, hn] at hflag hp hcv
  have hnorm := hr.norm.le.trans hn0
  exact ⟨cross, ⟨r, b, work', hr, hb, hflag.trans hb0, by omega, hp.trans hp0, hw, hc⟩,
    hcl.trans hn, hcv.trans hc0⟩

end FalconQ64.Refine.FullExpansion.CrossFFT
