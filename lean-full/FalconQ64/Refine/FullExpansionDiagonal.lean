/-
Appendices A.2 and A.3. The Gram and cross transforms start from the
same decoded key and the same output of bind_lifted. The Gram pass
reads the transform buffer before the cross pass modifies it.
-/
import FalconQ64.Refine.FullExpansionRootPrefixInput
import FalconQ64.Refine.FullExpansionRootPrefixStage

set_option autoImplicit false
open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion.DiagonalFFT

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Refine.Spectrum
open FalconQ64.Math.Spectrum
open FalconQ64.Math.SelfAdjoint (ProductRange refConsts refConsts_close)
open FalconQ64.Refine.FullExpansion.CrossFFT (Workspace Input Decoding Decoded)

variable {n : ℕ} {f g F G : Poly n} {raw : Slice Std.U8} {w : Workspace n}
  {cross gram : Slice Std.I32}

/-- Bounds on the integer pass and each compensated multiplication. -/
structure Ranges (d : ℕ) (f g : Poly n) : Prop where
  input : ∀ i, |gramInput f g i| ≤ 16822
  split : ∀ L p, L ≤ d - 2 → p < 2 ^ (d - 1) →
    |Spec.SelfAdjoint.splitUpTo (2 ^ (d - 1)) (gramInput f g) L p| ≤
      (2 : ℤ) ^ (d - 1) * 16822 ∧ (2 : ℤ) ^ (d - 1) * 16822 < 2 ^ 24
  base : ∀ r, r < 2 ^ (d - 2) → ProductRange d
    (Spec.SelfAdjoint.splitUpTo (2 ^ (d - 1)) (gramInput f g) (d - 2)
      (r + 2 ^ (d - 2)) * 2 ^ 64) refConsts.sqrt2 refConsts.sqrt2Tail (Real.sqrt 2)
  merge : ∀ l r t, 1 ≤ l → l ≤ d - 2 → r < 2 ^ (d - 2 - l) → t < 2 ^ l →
    let k := 2 ^ (d - 2 - l)
    let i := 2 ^ l + t
    ProductRange d (Math.SelfAdjoint.stage refConsts d (gramInput f g) (l - 1)
      (2 * k * t + r + k)) (refConsts.rnj i) (refConsts.tail i) (Math.SelfAdjoint.sConst i)

theorem ranges (hk : KeyCond n f g F G) : Ranges (saDepth n) f g := by
  obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, (d = 9 ∨ d = 10) ∧ n = 2 ^ d := by
    rcases hk.deg with h | h
    · exact ⟨9, .inl rfl, h⟩
    · exact ⟨10, .inr rfl, h⟩
  rw [show saDepth (2 ^ d) = d by rcases hd with rfl | rfl <;> norm_num [saDepth]]
  exact ⟨gramInput_le_Sstar hk, gramInput_split_range hd hk,
    gramInput_sqrt2_range refConsts refConsts_close hd hk,
    gramInput_merge_range refConsts refConsts_close hd hk⟩

structure Recovered (raw : Slice Std.U8) (w : Workspace n) (f g F : Poly n)
    (cross target : Slice Std.I32) (scratch : Slice Std.U32) (gram : Slice Std.I32) : Prop where
  calls : ∃ (r : Decoding) (b : Std.U32 × Slice Std.U32 × Slice Std.U16)
      (tmp work' : Slice Std.U32),
    Decoded raw w f g F r ∧
    preparation.gram_ntt.bind_lifted r.2.1 r.2.2.1 r.2.2.2.1 w.work w.pub = ok b ∧
    b.1.val = 0 ∧
    preparation.gram_ntt.gram_coefficients b.2.1 scratch target = ok (tmp, gram) ∧
    preparation.gram_ntt.cross_coefficients b.2.1 w.dst = ok (work', cross)
  length : gram.length = n / 2
  values : readI32 gram = gramInput f g

theorem recover (hin : Input raw w f g F G cross)
    (he : Encoded n (bytesOf raw.val) f g F) (hk : KeyCond n f g F G)
    (target : Slice Std.I32) (scratch : Slice Std.U32)
    (ht : target.length = n / 2) (hs : scratch.length = n) :
    ∃ gram, Recovered raw w f g F cross target scratch gram := by
  obtain ⟨r, b, work', hr, hb, hb0, _, _, hw, hc⟩ := hin.calls
  obtain ⟨d, hd, h9, hn⟩ : ∃ d : ℕ, d ≤ 10 ∧ 9 ≤ d ∧ 2 ^ d = n := by
    rcases hk.deg with h | h
    · exact ⟨9, by decide, by decide, h.symm⟩
    · exact ⟨10, by decide, by decide, h.symm⟩
  have hf : r.2.1.length = 2 ^ d := by
    have := congrArg List.length hr.fv
    simp only [List.length_map, List.length_ofFn] at this
    exact this.trans hn.symm
  have hg : r.2.2.1.length = 2 ^ d := by
    have := congrArg List.length hr.gv
    simp only [List.length_map, List.length_ofFn] at this
    exact this.trans hn.symm
  have hF : r.2.2.2.1.length = 2 ^ d := by
    have := congrArg List.length hr.Fv
    simp only [List.length_map, List.length_ofFn] at this
    exact this.trans hn.symm
  obtain ⟨⟨tmp, gram⟩, hcall, hval, hlen⟩ := Refine.Gram.gram_coefficients_spec
    r.2.1 r.2.2.1 r.2.2.2.1 d hd h9 hf hg hF b.2.1 scratch target hw
    (hs.trans hn.symm) (by rw [ht, hn])
  simp only [hr.fv, hr.gv, hr.Fv, hn] at hval hlen
  refine ⟨gram, ⟨r, b, tmp, work', hr, hb, hb0, hcall, hc⟩, hlen, ?_⟩
  have hfg (i : Fin n) : (-128 ≤ f i ∧ f i ≤ 127) ∧ (-128 ≤ g i ∧ g i ≤ 127) := by
    have h := Math.KeyCondition.encoded_fg_range he i
    unfold secretBits at h
    split_ifs at h <;> omega
  rw [← Math.Theorem1.gramA_keyDomain f g F G hk (fun i => (hfg i).1) (fun i => (hfg i).2)]
  funext i
  have h := List.getD_map gram.val 0#i32 (n := i) (fun x => x.val)
  rw [hval] at h
  exact h.symm

variable {target : Slice Std.I32} {scratch : Slice Std.U32}

abbrev RealSlot := Std.Array Std.U32 3#usize

def Close (f g : Poly n) (j : ℕ) (z : ℤ) : Prop :=
  z = gramWords refConsts f g j ∧
    |(z : ℝ) / 2 ^ 64 - slotDiag f g j| < (if n = 512 then 5392 else 16400) * Math.Spectrum.u

theorem close_of_word (hk : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2)
    {z : ℤ} (hz : z = gramWords refConsts f g j) : Close f g j z :=
  ⟨hz, hz.symm ▸ gramWords_error refConsts refConsts_close hk j hj⟩

theorem read_bound (h : Recovered raw w f g F cross target scratch gram)
    (hr : Ranges (saDepth n) f g) (i : ℕ) : |readI32 gram i| ≤ 16822 := by
  rw [h.values]
  exact hr.input i

theorem slice_bound (h : Recovered raw w f g F cross target scratch gram)
    (hr : Ranges (saDepth n) f g) : ∀ a ∈ gram.val, |a.val| ≤ 16822 := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have he := read_bound h hr i
  simpa only [readI32, List.getD_eq_getElem _ _ hi] using he

theorem sa_depth (hn : n = 512 ∨ n = 1024) : Nat.log2 n = saDepth n := by
  rcases hn with rfl | rfl <;> decide +kernel

def Transformed (f g : Poly n) (gram : Slice Std.I32) (real : Slice RealSlot) : Prop :=
  ∃ out gram', preparation.strict_spectrum.selfadj_fft real gram = ok (out, gram') ∧
    out.length = n / 2 ∧ ∀ j < n / 2,
      Close f g j (Refine.SelfAdjoint.rxV (out.val.getD j (Std.Array.repeat 3#usize 0#u32)))

theorem transform (h : Recovered raw w f g F cross target scratch gram)
    (hr : Ranges (saDepth n) f g) (hk : KeyCond n f g F G)
    (real : Slice RealSlot) (hreal : real.length = n / 2) : Transformed f g gram real := by
  obtain ⟨L, hL, hLn, hlog⟩ := log2_facts n hk.deg
  obtain ⟨⟨out, gram'⟩, he, hval⟩ := exists_ok_of_spec
    (Refine.SelfAdjoint.selfadj_fft_triple L hL selfadjConsts
      (selfadj_reads.mono (by omega) (by rcases hL with rfl | rfl <;> norm_num))
      (by simp only [selfadjConsts]) (by simp only [selfadjConsts])
      real gram (hreal.trans hLn.symm) (h.length.trans hLn.symm) (read_bound h hr))
  change out.val.map Refine.SelfAdjoint.rxV = (List.range (2 ^ (L+1))).map
    (Spec.SelfAdjoint.fftSelfAdj selfadjConsts (L+2) (readI32 gram)) at hval
  rw [hLn, ← hlog, sa_depth hk.deg, h.values, selfadjConsts_eq] at hval
  have hl := congrArg List.length hval
  simp only [List.length_map, List.length_range] at hl
  refine ⟨out, gram', he, hl, fun j hj => close_of_word hk j hj ?_⟩
  exact rx_getD out.val (gramWords refConsts f g) _ hval j hj

def Evaluated (f g F G : Poly n) (gram cross : Slice Std.I32) (real : Slice RealSlot) : Prop :=
  ∀ (diagonal roots : Slice Std.I128) (ws : Slice Slot),
    diagonal.length = n / 2 → roots.length = n → ws.length = n →
    ∃ bad gram' d r real' ws',
      preparation.strict_spectrum.evaluate gram cross diagonal roots real ws =
        ok (bad, gram', d, r, real', ws') ∧
      bad.val = 0 ∧ real'.length = n / 2 ∧ ws'.length = n ∧
      d.val.map (·.val) = (keySpectrum twiddleTable f g F G).diagonal ∧
      r.val.map (·.val) = (keySpectrum twiddleTable f g F G).roots ∧
      ∀ j < n / 2, Close f g j (d.val.getD j 0#i128).val

theorem evaluate (hin : Input raw w f g F G cross)
    (h : Recovered raw w f g F cross target scratch gram)
    (hr : Ranges (saDepth n) f g) (hk : KeyCond n f g F G)
    (real : Slice RealSlot) (hreal : real.length = n / 2) :
    Evaluated f g F G gram cross real := by
  intro diagonal roots ws hd hrt hw
  obtain ⟨bad, gram', d, r, real', ws', hcall, hflag, hdv, hrv, hrl, hwl⟩ :=
    evaluate_spec gram cross diagonal roots real ws n hk.deg h.length hin.length hd hrt hreal hw
      (slice_bound h hr)
  rw [selfadjConsts_eq, sa_depth hk.deg, h.values, CrossFFT.read_eq hin.coeff,
    ← keySpectrum_eq_evaluate] at hflag hdv hrv
  obtain ⟨_, _, _, _, hbad⟩ := root_range twiddleTable code_certified.twiddle hk
  have hb : bad.val = 0 := by
    by_contra hne
    have hh := hflag.mp hne
    rw [hbad] at hh
    contradiction
  refine ⟨bad, gram', d, r, real', ws', hcall, hb, hrl, hwl, hdv, hrv, ?_⟩
  intro j hj
  apply close_of_word hk j hj
  have hmap := List.getD_map d.val 0#i128 (n := j) (fun x => x.val)
  rw [hdv] at hmap
  exact hmap.symm.trans (keySpectrumD_parts twiddleTable (gramWords refConsts f g) f g F G j hj).1

/-- One set of recovered coefficients for both transforms and the
extracted evaluation of all diagonal and multiplier words. -/
structure Certificate (raw : Slice Std.U8) (w : Workspace n) (f g F G : Poly n)
    (cross : Slice Std.I32) : Prop where
  bounds : Ranges (saDepth n) f g
  calls : ∀ (target : Slice Std.I32) (scratch : Slice Std.U32),
    target.length = n / 2 → scratch.length = n →
      ∃ gram, Recovered raw w f g F cross target scratch gram ∧
        ∀ real : Slice RealSlot, real.length = n / 2 →
          Transformed f g gram real ∧ Evaluated f g F G gram cross real

theorem certified (hin : Input raw w f g F G cross)
    (he : Encoded n (bytesOf raw.val) f g F) (hk : KeyCond n f g F G) :
    Certificate raw w f g F G cross := by
  have hr := ranges hk
  refine ⟨hr, fun target scratch ht hs => ?_⟩
  obtain ⟨gram, h⟩ := recover hin he hk target scratch ht hs
  exact ⟨gram, h, fun real hreal =>
    ⟨transform h hr hk real hreal, evaluate hin h hr hk real hreal⟩⟩

/-- Concrete buffers exist, and the actual evaluation returns the same
diagonal and multiplier values with its numerical failure flag clear. -/
def Executed (raw : Slice Std.U8) (w : Workspace n) (f g F G : Poly n)
    (cross : Slice Std.I32) : Prop :=
  ∃ (target : Slice Std.I32) (scratch : Slice Std.U32) (gram : Slice Std.I32)
    (real : Slice RealSlot) (diagonal roots : Slice Std.I128) (ws : Slice Slot),
    Recovered raw w f g F cross target scratch gram ∧ Transformed f g gram real ∧
    ∃ bad gram' d r real' ws',
      preparation.strict_spectrum.evaluate gram cross diagonal roots real ws =
        ok (bad, gram', d, r, real', ws') ∧
      bad.val = 0 ∧ d.length = n / 2 ∧ r.length = n ∧
      d.val.map (·.val) = (keySpectrum twiddleTable f g F G).diagonal ∧
      r.val.map (·.val) = (keySpectrum twiddleTable f g F G).roots ∧
      ∀ j < n / 2, Close f g j (d.val.getD j 0#i128).val

theorem Certificate.execute (h : Certificate raw w f g F G cross) (hk : KeyCond n f g F G) :
    Executed raw w f g F G cross := by
  have hn := hk.deg
  obtain ⟨target, ht⟩ := CrossFFT.buffer 0#i32 (n/2) (by omega)
  obtain ⟨scratch, hs⟩ := CrossFFT.buffer 0#u32 n (by omega)
  obtain ⟨real, hr⟩ := CrossFFT.buffer (Std.Array.repeat 3#usize 0#u32) (n/2) (by omega)
  obtain ⟨diagonal, hd⟩ := CrossFFT.buffer 0#i128 (n/2) (by omega)
  obtain ⟨roots, hrt⟩ := CrossFFT.buffer 0#i128 n (by omega)
  obtain ⟨ws, hw⟩ := CrossFFT.buffer (Std.Array.repeat 2#usize 0#i128) n (by omega)
  obtain ⟨gram, hgram, hc⟩ := h.calls target scratch ht hs
  obtain ⟨htf, hev⟩ := hc real hr
  obtain ⟨bad, gram', d, r, real', ws', he, hb, _, _, hdv, hrv, hj⟩ :=
    hev diagonal roots ws hd hrt hw
  obtain ⟨hrl, hdl, _⟩ := root_range twiddleTable code_certified.twiddle hk
  have h1 := congrArg List.length hdv
  have h2 := congrArg List.length hrv
  rw [List.length_map] at h1 h2
  exact ⟨target, scratch, gram, real, diagonal, roots, ws, hgram, htf, bad, gram',
    d, r, real', ws', he, hb, h1.trans hdl, h2.trans hrl, hdv, hrv, hj⟩

end FalconQ64.Refine.FullExpansion.DiagonalFFT
