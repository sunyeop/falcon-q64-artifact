/-
Full paper, `sec:reconstruction-main`. These equations use the extracted
functions for both feature selections. The traversal result is their
interface to the separate proofs of `sample_pair`.
-/
import FalconQ64.Math.FullReconstruction
import FalconQ64.Refine.DirectOutputAux

set_option autoImplicit false

namespace FalconQ64.Refine.FullReconstruction

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Spec.KeyDomain (Poly negMul qConst Matching)
open FalconQ64.Refine.DirectOutput
open FalconQ64.Math.FullReconstruction

variable {n : ℕ}

private theorem length_poly {s : Slice Std.I16} {u : Poly n}
    (h : ivals s = List.ofFn u) : s.length = n :=
  (DirectOutput.Aux.len_of_iv (a := s) h).trans List.length_ofFn

private theorem target_range (hn : n = 512 ∨ n = 1024) (c : Poly n)
    (hc : ∀ k, 0 ≤ c k ∧ c k < 12289) (s : Slice Std.I16)
    (ht : ivals s = targetWords (List.ofFn c)) :
    s.length = n ∧ Words 12289 (ivals s) := by
  obtain ⟨hl, hr⟩ := targetWords_spec hn c hc
  refine ⟨(DirectOutput.Aux.len_of_iv (a := s) ht).trans hl, ?_⟩
  rw [ht]
  exact fun x hx => ⟨le_trans (by norm_num) (hr x hx).1, (hr x hx).2⟩

private theorem raw_prefix (s : Slice Std.U8) (u : Poly n)
    (h : (bytesOf s.val).map (Storage.signExtend 8) = List.ofFn u) :
    n ≤ s.length ∧ ((bytesOf s.val).take n).map (Storage.signExtend 8) = List.ofFn u ∧
      ∀ k, -128 ≤ u k ∧ u k < 128 := by
  have hl : (bytesOf s.val).length = n := by simpa using congrArg List.length h
  have hv : ((bytesOf s.val).take n).map (Storage.signExtend 8) = List.ofFn u := by
    rw [List.take_of_length_le hl.le, h]
  exact ⟨by simpa [bytesOf, Slice.length] using hl.ge, hv,
    fun k => DirectOutput.Aux.small_key_range s n _ hv (u k) ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)⟩

/-- Both target vectors come directly from the key's two signed byte slices
and the Rust NTTs. The returned order here is (a₁,a₀), or (cf,ncf). -/
theorem signing_centers_pair (hn : n = 512 ∨ n = 1024)
    (f F c : Poly n)
    (hc : ∀ k, 0 ≤ c k ∧ c k < 12289)
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hraw : RawFG key t)
    (htf : t.f = List.ofFn f) (htF : t.bigF = List.ofFn F)
    (target cf0 ncf0 : Slice Std.I16) (ht : ivals target = targetWords (List.ofFn c))
    (hcl : cf0.length = n) (hncl : ncf0.length = n) :
    ∃ cf ncf, signing.signing_centers target key.f false cf0 = ok cf ∧
      signing.signing_centers target key.big_f true ncf0 = ok ncf ∧
      ivals cf = List.ofFn (fun k => cent 12289 (negMul c f k)) ∧
      ivals ncf = List.ofFn (fun k => cent 12289 (-negMul c F k)) ∧
      cf.length = n ∧ ncf.length = n := by
  obtain ⟨hfl, hfv, hf⟩ := raw_prefix key.f f (hraw.1.trans htf)
  obtain ⟨hFl, hFv, hF⟩ := raw_prefix key.big_f F (hraw.2.trans htF)
  obtain ⟨htl, hw⟩ := target_range hn c hc target ht
  have hdeg : target.length = 512 ∨ target.length = 1024 := by rw [htl]; exact hn
  obtain ⟨cf, hcf, vcf, lcf⟩ := signing_centers_refines target key.f false (List.ofFn f)
    hdeg (by rw [htl]; exact hfl) (by rw [htl]; exact hfv) hw cf0 (hcl.trans htl.symm)
  obtain ⟨ncf, hncf, vncf, lncf⟩ := signing_centers_refines target key.big_f true (List.ofFn F)
    hdeg (by rw [htl]; exact hFl) (by rw [htl]; exact hFv) hw ncf0 (hncl.trans htl.symm)
  obtain ⟨h1, h0⟩ := Math.Output.signing_centers_spec n hn c f F hc
    (fun k => abs_lt.mpr (by have := hf k; omega))
    (fun k => abs_lt.mpr (by have := hF k; omega))
  rw [ht] at vcf vncf
  exact ⟨cf, ncf, hcf, hncf, vcf.trans h1, vncf.trans h0, lcf.trans htl, lncf.trans htl⟩

/-- A traversal failure is propagated as the checked failure result, with
the exact buffers and reader returned by the traversal. -/
theorem sample_candidate_of_pair_failure (key : signing.SigningKey) (b : signing.AttemptBuffers)
    (sampler sampler' : shake.Shake256Reader) (w0 w1 : Slice Std.I16)
    (buffers' : Slice signing.fixed.TreeWord)
    (h0 : b.z0.length = b.ncf.length) (h1 : b.z1.length = b.cf.length)
    (hpair : signing.sample_pair key b.ncf b.cf b.words sampler =
      ok (none, w0, w1, buffers', sampler')) :
    signing.sample_candidate key b sampler =
      ok (none, {b with z0 := w0, z1 := w1, words := buffers'}, fun b' => b', sampler') := by
  unfold signing.sample_candidate
  rw [DirectOutput.Aux.copy_eq _ _ h0, DirectOutput.Aux.copy_eq _ _ h1]
  simp only [bind_ok, hpair]
  rfl

private theorem encode_of_spec (s : Slice Std.I16) (hs : s.length ≤ 1024)
    (cap : ℕ) (bytes : List ℕ) (he : encodeOpt (ivals s) (List.replicate cap 0) = some bytes)
    (out : Slice Std.U8) (hout : out.length = cap) :
    ∃ body, signing.encode s out = ok (some (), body) ∧ body.length = cap ∧ bytesOf body.val = bytes := by
  have ho : encodeOpt (ivals s) (bytesOf out.val) = some bytes := by
    have hv : Math.Output.I16 (ivals s) := DirectOutput.Aux.I16_iv s.val
    have hl : (bytesOf out.val).length = cap := by
      rw [StorageAux.bytesOf_length]
      exact hout
    rw [← he, Math.Output.Aux.encodeOpt_eq' _ _ hv, Math.Output.Aux.encodeOpt_eq' _ _ hv,
      List.length_replicate, hl]
  obtain ⟨o, body, hr, hb, hv⟩ := encode_refines s out hs
  rw [ho] at hv
  exact ⟨body, by rw [hr, hv.1], hb.trans hout, hv.2⟩

/-- Recover the Boolean gate result from the outcome. For an acceptance,
the extracted encoder succeeds on any initial contents of the right length. -/
theorem decision_and_encoding (logn : ℕ) (salt : List ℕ)
    (f g F G a0 a1 z0 z1 : Poly n) (r : Bool) (s : Slice Std.I16)
    (hs : s.length ≤ 1024)
    (h : codeOutcome logn salt (some r) (ivals s) =
      outcome (Storage.degreeOf logn) logn salt f g F G a0 a1 z0 z1) :
    r = paperGates (Storage.degreeOf logn) (List.ofFn (point f g F G a0 a1 z0 z1).1)
      (List.ofFn (point f g F G a0 a1 z0 z1).2) ∧
    (r = true → ∀ out : Slice Std.U8, out.length = encCapacity (Storage.degreeOf logn) →
      ∃ body, signing.encode s out = ok (some (), body) ∧
        bytesOf body.val = encodePaper (List.ofFn (point f g F G a0 a1 z0 z1).2)
          (encCapacity (Storage.degreeOf logn))) := by
  cases r with
  | false =>
    cases hg : paperGates (Storage.degreeOf logn) (List.ofFn (point f g F G a0 a1 z0 z1).1)
        (List.ofFn (point f g F G a0 a1 z0 z1).2) with
    | false => simp
    | true => simp [codeOutcome, outcome, hg] at h
  | true =>
    cases he : encodeOpt (ivals s) (List.replicate (encCapacity (Storage.degreeOf logn)) 0) with
    | none =>
      apply False.elim
      apply outcome_ne_failure (Storage.degreeOf logn) logn salt f g F G a0 a1 z0 z1
      rw [← h]
      simp [codeOutcome, he]
    | some bytes =>
      cases hg : paperGates (Storage.degreeOf logn) (List.ofFn (point f g F G a0 a1 z0 z1).1)
          (List.ofFn (point f g F G a0 a1 z0 z1).2) with
      | false => simp [codeOutcome, outcome, he, hg] at h
      | true =>
        refine ⟨rfl, fun _ out hout => ?_⟩
        have hb : bytes = encodePaper (List.ofFn (point f g F G a0 a1 z0 z1).2)
            (encCapacity (Storage.degreeOf logn)) := by
          simpa [codeOutcome, outcome, he, hg] using h
        obtain ⟨body, hr, _, hv⟩ := encode_of_spec s hs _ _ he out hout
        exact ⟨body, hr, hv.trans hb⟩

/-- The extracted reconstruction implements the two modular formulas,
including the gate decision. It neither assumes a small integer candidate
nor requires the input key polynomials to satisfy the NTRU equation. -/
theorem reconstruct_candidate_modular (logn : ℕ)
    (hdeg : (logn = 9 ∧ n = 512) ∨ (logn = 10 ∧ n = 1024))
    (f F : Poly n) (hpub : Fin n → ℕ) (hcan : ∀ i, hpub i < 12289)
    (h : Fin n → ZMod 12289) (hh : ∀ i, (hpub i : ZMod 12289) = KeyDomain.nttSlot n h i)
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : KeyView key t) (hraw : RawFG key t)
    (htl : t.logn = logn) (hth : t.h = (List.ofFn hpub).map Storage.hStored)
    (htf : t.f = List.ofFn f) (htF : t.bigF = List.ofFn F)
    (c : Poly n) (hc : ∀ k, 0 ≤ c k ∧ c k < 12289)
    (a0 a1 : Poly n) (ha : ∀ k, |a0 k| < 18433 ∧ |a1 k| < 18433)
    (b : signing.AttemptBuffers) (hscr : b.scratch.length = n)
    (ht : ivals b.target = targetWords (List.ofFn c)) (hcf : ivals b.cf = List.ofFn a1)
    (hncf : ivals b.ncf = List.ofFn a0)
    (w0 w1 : Slice Std.I16)
    (z0 z1 : Poly n) (hw0 : ivals w0 = List.ofFn z0) (hw1 : ivals w1 = List.ofFn z1)
    (hz : ∀ k, |z0 k| < 18433 ∧ |z1 k| < 18433) :
    ∃ (r : Bool) (cf' ncf' s0 s1 scr' : Slice Std.I16),
      signing.reconstruct_candidate key.degree key.h key.f key.big_f b.target b.cf b.ncf
          w0 w1 b.scratch = ok (r, cf', ncf', s0, s1, scr') ∧
      ivals s0 = List.ofFn (-(modular f F h c a0 a1 z0 z1).1) ∧
      ivals s1 = List.ofFn (modular f F h c a0 a1 z0 z1).2 ∧
      r = paperGates (Storage.degreeOf logn) (List.ofFn (modular f F h c a0 a1 z0 z1).1)
        (List.ofFn (modular f F h c a0 a1 z0 z1).2) ∧
      (∀ salt, codeOutcome logn salt (some r) (ivals s1) =
        candidateOutcome t salt (targetWords (List.ofFn c)) (List.ofFn a1) (List.ofFn a0)
          (some (List.ofFn z0, List.ofFn z1))) ∧
      cf'.length = n ∧ ncf'.length = n ∧ scr'.length = n := by
  have hn : n = 512 ∨ n = 1024 := by omega
  have hdn : n = degreeN (specDegree key.degree) := by
    rw [hv.2.2.1, htl]
    rcases hdeg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hpubr : t.h.length = n ∧ ∀ w ∈ t.h, 1 ≤ w ∧ w ≤ 12289 := by
    rw [hth]
    refine ⟨by simp, ?_⟩
    intro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hu
    have : hpub k < 12289 := hcan k
    unfold Storage.hStored Storage.keyQ
    split <;> omega
  obtain ⟨hfl, hfv, hf⟩ := raw_prefix key.f f (hraw.1.trans htf)
  obtain ⟨hFl, hFv, hF⟩ := raw_prefix key.big_f F (hraw.2.trans htF)
  obtain ⟨htlen, htwords⟩ := target_range hn c hc b.target ht
  have hwr : (∀ x ∈ ivals w0, |x| < 18433) ∧ (∀ x ∈ ivals w1, |x| < 18433) := by
    rw [hw0, hw1]
    constructor <;> intro x hx <;> obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    · exact (hz k).1
    · exact (hz k).2
  obtain ⟨⟨r, cf', ncf', s0, s1, scr'⟩, hr, hb, hw, hcl, hncl, hsl⟩ := exists_ok_of_spec
    (DirectOutput.Aux.recon_triple key.degree key.h key.f key.big_f b.target b.cf b.ncf
      w0 w1 b.scratch t.h n (List.ofFn f) (List.ofFn F) hdn hv.2.2.2.1 hpubr
      ⟨hfl, hFl, htlen, length_poly hcf, length_poly hncf, length_poly hw0, length_poly hw1, hscr⟩
      ⟨hfv, hFv⟩ htwords hwr.1 hwr.2)
  change (ivals s0, ivals s1) = reconstructWords t.h (keyWordsP (List.ofFn f))
    (keyWordsP (List.ofFn F)) (ivals b.target) (ivals b.cf) (ivals b.ncf) (ivals w0) (ivals w1) at hw
  rw [hth, ht, hcf, hncf, hw0, hw1] at hw
  change r = candidateAccepted (specDegree key.degree) (ivals s0) (ivals s1) at hb
  rw [hv.2.2.1, htl] at hb
  have hvalues := hw.trans (words_modular hn f F hpub hcan h hh hf hF c hc a0 a1 z0 z1 ha hz)
  obtain ⟨hs0, hs1⟩ := Prod.mk.inj hvalues
  have hneg (u : Poly n) : List.ofFn (-u) = (List.ofFn u).map (fun x => -x) := by
    rw [List.map_ofFn]
    rfl
  refine ⟨r, cf', ncf', s0, s1, scr', hr, hs0, hs1, ?_, ?_, hcl, hncl, hsl⟩
  · rw [hb, Math.Output.Aux.gates_spec' _ (ivals s0) (ivals s1)
      (DirectOutput.Aux.I16_iv s0.val) (DirectOutput.Aux.I16_iv s1.val),
      hs0, hs1, hneg, gates_neg_first]
  · intro salt
    simp only [candidateOutcome, htl, hth, htf, htF, ← hw, ← hb]
    cases r <;> rfl

private theorem center_lt (x : ℤ) : |cent 12289 x| < 18433 := by
  have h1 := Int.emod_nonneg x (show (12289 : ℤ) ≠ 0 by norm_num)
  have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < 12289 by norm_num)
  rw [abs_lt]
  simp only [cent, Nat.cast_ofNat]
  split <;> omega

/-- The extracted reconstruction returns both integer coefficient vectors
and the exact gate decision. This uses no assumption on the random reader. -/
theorem reconstruct_candidate_on_good_path (logn : ℕ)
    (hdeg : (logn = 9 ∧ n = 512) ∨ (logn = 10 ∧ n = 1024))
    (f g F G : Poly n) (hpub : Fin n → ℕ)
    (hntru : negMul f G - negMul g F = qConst n) (hmatch : Matching n f g hpub)
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : KeyView key t) (hraw : RawFG key t)
    (htl : t.logn = logn) (hth : t.h = (List.ofFn hpub).map Storage.hStored)
    (htf : t.f = List.ofFn f) (htF : t.bigF = List.ofFn F)
    (c : Poly n) (hc : ∀ k, 0 ≤ c k ∧ c k < 12289)
    (a0 a1 : Poly n) (ha0 : ∀ k, a0 k = cent 12289 (-negMul c F k))
    (ha1 : ∀ k, a1 k = cent 12289 (negMul c f k))
    (b : signing.AttemptBuffers) (hscr : b.scratch.length = n)
    (ht : ivals b.target = targetWords (List.ofFn c)) (hcf : ivals b.cf = List.ofFn a1)
    (hncf : ivals b.ncf = List.ofFn a0)
    (w0 w1 : Slice Std.I16)
    (z0 z1 : Poly n) (hw0 : ivals w0 = List.ofFn z0) (hw1 : ivals w1 = List.ofFn z1)
    (hz : ∀ k, |z0 k| < 18433 ∧ |z1 k| < 18433)
    (hX : ∀ k, |(point f g F G a0 a1 z0 z1).1 k| < 6145 ∧
      |(point f g F G a0 a1 z0 z1).2 k| < 6145) :
    ∃ (r : Bool) (cf' ncf' s0 s1 scr' : Slice Std.I16),
      signing.reconstruct_candidate key.degree key.h key.f key.big_f b.target b.cf b.ncf
          w0 w1 b.scratch = ok (r, cf', ncf', s0, s1, scr') ∧
      ivals s0 = List.ofFn (-(point f g F G a0 a1 z0 z1).1) ∧
      ivals s1 = List.ofFn (point f g F G a0 a1 z0 z1).2 ∧
      r = paperGates (Storage.degreeOf logn) (List.ofFn (point f g F G a0 a1 z0 z1).1)
        (List.ofFn (point f g F G a0 a1 z0 z1).2) ∧
      (∀ salt, codeOutcome logn salt (some r) (ivals s1) =
        outcome (Storage.degreeOf logn) logn salt f g F G a0 a1 z0 z1) ∧
      cf'.length = n ∧ ncf'.length = n ∧ scr'.length = n := by
  have hn : n = 512 ∨ n = 1024 := by omega
  obtain ⟨h, hh⟩ := public_polynomial hn hpub
  have ha (k : Fin n) : |a0 k| < 18433 ∧ |a1 k| < 18433 := by
    rw [ha0, ha1]
    exact ⟨center_lt _, center_lt _⟩
  obtain ⟨r, cf', ncf', s0, s1, scr', hr, hs0, hs1, hgate, hout, hcl, hncl, hsl⟩ :=
    reconstruct_candidate_modular logn hdeg f F hpub hmatch.canonical h hh key t hv hraw
      htl hth htf htF c hc a0 a1 ha b hscr ht hcf hncf w0 w1 z0 z1 hw0 hw1 hz
  rw [modular_eq hn f g F G hpub hntru hmatch h hh c a0 a1 z0 z1 ha0 ha1 hX] at hs0 hs1 hgate
  refine ⟨r, cf', ncf', s0, s1, scr', hr, hs0, hs1, hgate, fun salt => (hout salt).trans ?_,
    hcl, hncl, hsl⟩
  exact candidate_eq logn hdeg f g F G hpub hntru hmatch
    (raw_prefix key.f f (hraw.1.trans htf)).2.2 (raw_prefix key.big_f F (hraw.2.trans htF)).2.2
    t htl hth htf htF c hc a0 a1 ha0 ha1 z0 z1 hz hX salt

/-- On a successful traversal outside both exceptional sets, the extracted
candidate returns a Boolean and both signed vectors. Its observable outcome
is exactly that of the integer candidate (s₁,s₂), including the encoded bytes. -/
theorem sample_candidate_on_good_path (logn : ℕ)
    (hdeg : (logn = 9 ∧ n = 512) ∨ (logn = 10 ∧ n = 1024))
    (f g F G : Poly n) (hpub : Fin n → ℕ)
    (hntru : negMul f G - negMul g F = qConst n) (hmatch : Matching n f g hpub)
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : KeyView key t) (hraw : RawFG key t)
    (htl : t.logn = logn) (hth : t.h = (List.ofFn hpub).map Storage.hStored)
    (htf : t.f = List.ofFn f) (htF : t.bigF = List.ofFn F)
    (c : Poly n) (hc : ∀ k, 0 ≤ c k ∧ c k < 12289)
    (a0 a1 : Poly n) (ha0 : ∀ k, a0 k = cent 12289 (-negMul c F k))
    (ha1 : ∀ k, a1 k = cent 12289 (negMul c f k))
    (b : signing.AttemptBuffers) (hscr : b.scratch.length = n)
    (ht : ivals b.target = targetWords (List.ofFn c)) (hcf : ivals b.cf = List.ofFn a1)
    (hncf : ivals b.ncf = List.ofFn a0)
    (hl0 : b.z0.length = n) (hl1 : b.z1.length = n)
    (sampler sampler' : shake.Shake256Reader) (w0 w1 : Slice Std.I16)
    (buffers' : Slice signing.fixed.TreeWord)
    (hpair : signing.sample_pair key b.ncf b.cf b.words sampler =
      ok (some (), w0, w1, buffers', sampler'))
    (z0 z1 : Poly n) (hw0 : ivals w0 = List.ofFn z0) (hw1 : ivals w1 = List.ofFn z1)
    (hz : ∀ k, |z0 k| < 18433 ∧ |z1 k| < 18433)
    (hX : ∀ k, |(point f g F G a0 a1 z0 z1).1 k| < 6145 ∧
      |(point f g F G a0 a1 z0 z1).2 k| < 6145)
    (salt : List ℕ) :
    ∃ (r : Bool) (b' : signing.AttemptBuffers),
      signing.sample_candidate key b sampler = ok (some r, b', fun x => x, sampler') ∧
      ivals b'.z0 = List.ofFn (-(point f g F G a0 a1 z0 z1).1) ∧
      ivals b'.z1 = List.ofFn (point f g F G a0 a1 z0 z1).2 ∧
      codeOutcome logn salt (some r) (ivals b'.z1) =
        outcome (Storage.degreeOf logn) logn salt f g F G a0 a1 z0 z1 ∧
      r = paperGates (Storage.degreeOf logn) (List.ofFn (point f g F G a0 a1 z0 z1).1)
        (List.ofFn (point f g F G a0 a1 z0 z1).2) ∧
      (r = true → ∀ out : Slice Std.U8, out.length = encCapacity (Storage.degreeOf logn) →
        ∃ body, signing.encode b'.z1 out = ok (some (), body) ∧
          bytesOf body.val = encodePaper (List.ofFn (point f g F G a0 a1 z0 z1).2)
            (encCapacity (Storage.degreeOf logn))) ∧
      b'.words = buffers' ∧ b'.salt = b.salt ∧ b'.target = b.target ∧
      b'.cf.length = n ∧ b'.ncf.length = n ∧ b'.scratch.length = n := by
  obtain ⟨r, cf', ncf', s0, s1, scr', hr, hs0, hs1, hgate, hout, hcl, hncl, hsl⟩ :=
    reconstruct_candidate_on_good_path logn hdeg f g F G hpub hntru hmatch key t hv hraw
      htl hth htf htF c hc a0 a1 ha0 ha1 b hscr ht hcf hncf w0 w1 z0 z1 hw0 hw1 hz hX
  have henc := (decision_and_encoding logn salt f g F G a0 a1 z0 z1 r s1
    (by rw [length_poly hs1]; omega) (hout salt)).2
  refine ⟨r, {b with z0 := s0, z1 := s1, cf := cf', ncf := ncf', scratch := scr', words := buffers'},
    ?_, hs0, hs1, hout salt, hgate, henc, rfl, rfl, rfl, hcl, hncl, hsl⟩
  unfold signing.sample_candidate
  rw [DirectOutput.Aux.copy_eq _ _ (hl0.trans (length_poly hncf).symm), bind_ok,
      DirectOutput.Aux.copy_eq _ _ (hl1.trans (length_poly hcf).symm), bind_ok, hpair, bind_ok]
  change Aeneas.Std.bind (signing.reconstruct_candidate key.degree key.h key.f key.big_f
    b.target b.cf b.ncf w0 w1 b.scratch) _ = _
  rw [hr, bind_ok]
  rfl

private theorem of_bind_ok {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : Aeneas.Std.bind x f = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, (bind_ok a f).symm.trans h⟩
  | vis i k => rw [bind_vis] at h; exact (vis_not_ok h).elim
  | div => rw [bind_div] at h; exact (div_not_ok h).elim

/-- The explicit failure return of the translated candidate is exactly
the explicit failure return of the translated walk. This equivalence leaves
separate the possibility of a Rust execution error. -/
theorem sample_candidate_failure_iff (key : signing.SigningKey) (b : signing.AttemptBuffers)
    (sampler sampler' : shake.Shake256Reader) (b' : signing.AttemptBuffers)
    (back : signing.AttemptBuffers → signing.AttemptBuffers)
    (h0 : b.z0.length = b.ncf.length) (h1 : b.z1.length = b.cf.length) :
    signing.sample_candidate key b sampler = ok (none, b', back, sampler') ↔
      ∃ w0 w1 words, signing.sample_pair key b.ncf b.cf b.words sampler =
        ok (none, w0, w1, words, sampler') ∧
        b' = {b with z0 := w0, z1 := w1, words := words} ∧ back = fun x => x := by
  constructor
  · intro h
    unfold signing.sample_candidate at h
    rw [DirectOutput.Aux.copy_eq _ _ h0, bind_ok, DirectOutput.Aux.copy_eq _ _ h1, bind_ok] at h
    obtain ⟨⟨o, w0, w1, words, sr⟩, hp, h⟩ := of_bind_ok h
    cases o with
    | none =>
      have he : (none, {b with z0 := w0, z1 := w1, words := words}, fun x => x, sr) =
          (none, b', back, sampler') := Result.ok_injective h
      cases he
      exact ⟨w0, w1, words, hp, rfl, rfl⟩
    | some _ =>
      obtain ⟨⟨acc, cf, ncf, u0, u1, scr⟩, _, h⟩ := of_bind_ok h
      have he : (some acc,
          {b with z0 := u0, z1 := u1, cf := cf, ncf := ncf, scratch := scr, words := words},
          fun x => x, sr) = (none, b', back, sampler') := Result.ok_injective h
      cases he
  · rintro ⟨w0, w1, words, hp, rfl, rfl⟩
    exact sample_candidate_of_pair_failure key b sampler sampler' w0 w1 words h0 h1 hp

/-- Whenever reconstruction returns, its Boolean is exactly the result of
the extracted gate on the returned buffers. No regularity is assumed. -/
theorem gate_of_reconstruct (degree : scalar.Degree) (pub f F : Slice Std.U8)
    (target cf ncf z0 z1 t : Slice Std.I16) (r : Bool) (cf' ncf' s0 s1 t' : Slice Std.I16)
    (h : signing.reconstruct_candidate degree pub f F target cf ncf z0 z1 t =
      ok (r, cf', ncf', s0, s1, t')) :
    gates.candidate_accepted degree s0 s1 = ok r := by
  unfold signing.reconstruct_candidate at h
  obtain ⟨⟨z01, ncf1, t1⟩, _, h⟩ := of_bind_ok h
  obtain ⟨⟨z11, cf1, t2⟩, _, h⟩ := of_bind_ok h
  obtain ⟨z12, _, h⟩ := of_bind_ok h
  obtain ⟨z13, _, h⟩ := of_bind_ok h
  obtain ⟨z14, _, h⟩ := of_bind_ok h
  obtain ⟨z02, _, h⟩ := of_bind_ok h
  obtain ⟨z03, _, h⟩ := of_bind_ok h
  obtain ⟨z04, _, h⟩ := of_bind_ok h
  obtain ⟨ce, _, h⟩ := of_bind_ok h
  obtain ⟨iter, _, h⟩ := of_bind_ok h
  obtain ⟨t3, _, h⟩ := of_bind_ok h
  obtain ⟨z05, _, h⟩ := of_bind_ok h
  obtain ⟨z06, _, h⟩ := of_bind_ok h
  obtain ⟨z07, _, h⟩ := of_bind_ok h
  obtain ⟨z08, _, h⟩ := of_bind_ok h
  obtain ⟨accepted, hg, h⟩ := of_bind_ok h
  have he : (accepted, cf1, ncf1, z08, z14, t3) = (r, cf', ncf', s0, s1, t') :=
    Result.ok_injective h
  cases he
  exact hg

/-- This implication applies even on exceptional paths. It makes no claim
that such a path returns a Boolean. -/
theorem gate_of_sample_candidate (key : signing.SigningKey) (b : signing.AttemptBuffers)
    (sampler : shake.Shake256Reader) (r : Bool) (b' : signing.AttemptBuffers)
    (back : signing.AttemptBuffers → signing.AttemptBuffers) (sampler' : shake.Shake256Reader)
    (h : signing.sample_candidate key b sampler = ok (some r, b', back, sampler')) :
    gates.candidate_accepted key.degree b'.z0 b'.z1 = ok r := by
  unfold signing.sample_candidate at h
  obtain ⟨s, _, h⟩ := of_bind_ok h
  obtain ⟨s1, _, h⟩ := of_bind_ok h
  obtain ⟨⟨o, s2, s3, s4, sr⟩, _, h⟩ := of_bind_ok h
  cases o with
  | none =>
    have he : (none, {b with z0 := s2, z1 := s3, words := s4}, fun x => x, sr) =
        (some r, b', back, sampler') := Result.ok_injective h
    cases he
  | some v =>
    obtain ⟨⟨acc, cf, ncf, u0, u1, scr⟩, hr, h⟩ := of_bind_ok h
    have he : (some acc,
        {b with z0 := u0, z1 := u1, cf := cf, ncf := ncf, scratch := scr, words := s4},
        fun x => x, sr) = (some r, b', back, sampler') := Result.ok_injective h
    cases he
    exact gate_of_reconstruct key.degree key.h key.f key.big_f b.target b.cf b.ncf
      s2 s3 b.scratch r cf ncf u0 u1 scr hr

/-- The two Rust functions are compatible on every input for which the
gate accepts. The length bound required by the encoding proof comes from
the gate test. -/
theorem encode_after_gate (degree : scalar.Degree) (s0 s1 : Slice Std.I16)
    (h : gates.candidate_accepted degree s0 s1 = ok true)
    (out : Slice Std.U8) (hout : out.length = encCapacity (specDegree degree)) :
    ∃ body, signing.encode s1 out = ok (some (), body) ∧
      body.length = encCapacity (specDegree degree) ∧
      bytesOf body.val = encodePaper (ivals s1) (encCapacity (specDegree degree)) := by
  obtain ⟨r, hr, hac⟩ := exists_ok_of_spec (DirectOutput.Aux.candidate_accepted_triple degree s0 s1)
  have ha : candidateAccepted (specDegree degree) (ivals s0) (ivals s1) = true :=
    hac.symm.trans (Result.ok_injective (hr.symm.trans h))
  have hv0 : Math.Output.I16 (ivals s0) := DirectOutput.Aux.I16_iv s0.val
  have hv1 : Math.Output.I16 (ivals s1) := DirectOutput.Aux.I16_iv s1.val
  have he := Math.Output.accepted_encodes _ _ _ hv0 hv1 ha
  rw [Math.Output.Aux.gates_spec' _ _ _ hv0 hv1] at ha
  simp only [paperGates, Bool.and_eq_true, decide_eq_true_eq] at ha
  have hl : s1.length = degreeN (specDegree degree) :=
    (DirectOutput.Aux.len_iv s1).trans ha.1.1.1.2
  have hs : s1.length ≤ 1024 := by rw [hl]; cases specDegree degree <;> decide
  exact encode_of_spec s1 hs _ _ he out hout

/-- Once the extracted sampler has accepted, the signature body encoder
cannot fail, with no restrictions on the sampled coordinates or key. -/
theorem encode_after_sample_candidate (key : signing.SigningKey) (b : signing.AttemptBuffers)
    (sampler : shake.Shake256Reader) (b' : signing.AttemptBuffers)
    (back : signing.AttemptBuffers → signing.AttemptBuffers) (sampler' : shake.Shake256Reader)
    (h : signing.sample_candidate key b sampler = ok (some true, b', back, sampler'))
    (out : Slice Std.U8) (hout : out.length = encCapacity (specDegree key.degree)) :
    ∃ body, signing.encode b'.z1 out = ok (some (), body) ∧
      body.length = encCapacity (specDegree key.degree) ∧
      bytesOf body.val = encodePaper (ivals b'.z1) (encCapacity (specDegree key.degree)) :=
  encode_after_gate key.degree b'.z0 b'.z1
    (gate_of_sample_candidate key b sampler true b' back sampler' h) out hout

end FalconQ64.Refine.FullReconstruction
