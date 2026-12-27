import FalconQ64.Math.FullGramInput

/-!
# Successful expansion on arbitrary input bytes

A successful Gram check fixes the integer basis, the public slots and both
transform inputs. The spectrum's own flag implies the ranges required for
storage. This argument does not use the numerical theorem for valid keys.
-/

set_option autoImplicit false

namespace FalconQ64.Math.Gram

open FalconQ64.Spec FalconQ64.Spec.KeyDomain FalconQ64.Spec.Expand
open FalconQ64.Spec.Storage FalconQ64.Spec.Tree
open FalconQ64.Spec.Spectrum (evaluateSlotD diagonalMin diagonalMax Lane Table126)
open FalconQ64.Math.Theorem1
open FalconQ64.Math.Spectrum (keySpectrum keySlotD gramWords)

variable {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {xof : Xof}
variable {tabs : Tables} {compact : Bool} {t : ExpandedKey}

/-- No arithmetic-table or hash assumption is required to recover the
integer determinant from a successful expansion of a byte string. -/
theorem recovery_of_prepare (hbytes : ∀ x ∈ raw, x < 256)
    (h : prepare xof tabs compact raw = some t) :
    ∃ (n : ℕ) (f g F G : Poly n), Recovery raw f g F G := by
  cases hd : decodeInputs raw with
  | none => simp [prepare, hd] at h
  | some d =>
    obtain ⟨n, f, g, F, he⟩ := encoded_of_decodeInputs raw hbytes d hd
    cases hc : Spec.Gram.strictCross (List.ofFn f) (List.ofFn g) (List.ofFn F) with
    | none => simp [prepare, decodeInputs_of_encoded he, expand, hc] at h
    | some p =>
      obtain ⟨P, B⟩ := p
      obtain ⟨G, hr, -⟩ := recovery_of_strictCross he P B hc
      exact ⟨n, f, g, F, G, hr⟩

private theorem accepted_slot (D : ℤ) (cl : Lane) (h : (evaluateSlotD D cl).bad = false) :
    let s := evaluateSlotD D cl
    (16 * 2 ^ 64 < s.gram ∧ s.gram < 2 ^ 88) ∧
      (-rootLimit ≤ s.re ∧ s.re < rootLimit) ∧
      (-rootLimit ≤ s.im ∧ s.im < rootLimit) := by
  let s := evaluateSlotD D cl
  change (((((decide (D ≤ (diagonalMin : ℤ)) || decide (D ≥ (diagonalMax : ℤ))) ||
      decide (s.re < -rootLimit)) || decide (s.re ≥ rootLimit)) ||
      decide (s.im < -rootLimit)) || decide (s.im ≥ rootLimit)) = false at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, ge_iff_le, not_le, not_lt] at h
  obtain ⟨⟨⟨⟨⟨lo, hi⟩, rl⟩, rh⟩, il⟩, ih⟩ := h
  unfold diagonalMin at lo
  unfold diagonalMax at hi
  push_cast at lo hi
  exact ⟨⟨lo, hi⟩, ⟨rl, rh⟩, il, ih⟩

/-- Reading the spectrum success flag gives the full diagonal interval
and the two signed 80-bit ranges, including the lower endpoint. -/
theorem accepted_spectrum (T : Table126) (hn : n = 512 ∨ n = 1024)
    (h : (keySpectrum T f g F G).bad = false) :
    let sp := keySpectrum T f g F G
    sp.diagonal.length = n / 2 ∧ sp.roots.length = n ∧
    (∀ x ∈ sp.diagonal, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88) ∧
    (∀ x ∈ sp.roots, -rootLimit ≤ x ∧ x < rootLimit) := by
  let D := gramWords Math.SelfAdjoint.refConsts f g
  let slots := (List.range (n / 2)).map (keySlotD T D f g F G)
  change slots.any (·.bad) = false at h
  rw [List.any_eq_false] at h
  have good : ∀ s ∈ slots, (16 * 2 ^ 64 < s.gram ∧ s.gram < 2 ^ 88) ∧
      (-rootLimit ≤ s.re ∧ s.re < rootLimit) ∧ (-rootLimit ≤ s.im ∧ s.im < rootLimit) := by
    intro s hs
    have hh : s.bad = false := Bool.eq_false_iff.mpr (h s hs)
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
    exact accepted_slot _ _ hh
  obtain ⟨hd, hr⟩ := Math.Spectrum.keySpectrumD_lengths T D f g F G
  have hn2 : 2 * (n / 2) = n := by omega
  refine ⟨hd, hr.trans hn2, ?_, ?_⟩
  · intro x hx
    change x ∈ slots.map (·.gram) at hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact (good s hs).1
  · intro x hx
    change x ∈ slots.map (·.re) ++ slots.map (·.im) at hx
    rcases List.mem_append.mp hx with hr | hi
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact (good s hs).2.1
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
      exact (good s hs).2.2

/-- The same full record as in the forward numerical proof. Acceptance
alone supplies no bound on the numerical approximation error. -/
structure Accepted (xof : Xof) (tabs : Tables) (compact : Bool) (raw : List ℕ)
    {n : ℕ} (f g F G : Poly n) (t : ExpandedKey) : Prop where
  recovery : Recovery raw f g F G
  spectrum_ok : (keySpectrum tabs.twiddle f g F G).bad = false
  record : t = t1Rec tabs compact f g F G (publicKey n f g) (storedHash n raw)
    (expansionSeed xof raw (fieldLen n))

theorem Recovery.prepare_eq (hr : Recovery raw f g F G)
    (hC : tabs.selfadj = Math.SelfAdjoint.refConsts) (hP : PhaseBounded tabs.phase)
    (xof : Xof) (compact : Bool) :
    prepare xof tabs compact raw =
      if (keySpectrum tabs.twiddle f g F G).bad then none else
      some (t1Rec tabs compact f g F G (publicKey n f g) (storedHash n raw)
        (expansionSeed xof raw (fieldLen n))) := by
  have e : ∀ a : Poly n, (fun i => (List.ofFn a).getD i 0) = Math.Spectrum.extend a := by
    intro a
    funext i
    rw [t1_getD_ofFn]
    rfl
  have hlog : Nat.log2 n = Math.Spectrum.saDepth n := by
    rcases hr.encoded.deg with h | h <;> rw [h] <;>
      simp [Math.Spectrum.saDepth, t1_log2_512, t1_log2_1024]
  simp only [prepare, decodeInputs_of_encoded hr.encoded, expand, hr.cross,
    List.length_ofFn, hr.gram, e (crossPoly f g F G), hlog, hC,
    ← Math.Spectrum.keySpectrum_eq_evaluate]
  cases hb : (keySpectrum tabs.twiddle f g F G).bad with
  | true => rfl
  | false =>
    obtain ⟨hdl, -, hadm, -⟩ := accepted_spectrum tabs.twiddle hr.encoded.deg hb
    have hlen : (keySpectrum tabs.twiddle f g F G).diagonal.length = 256 ∨
        (keySpectrum tabs.twiddle f g F G).diagonal.length = 512 := by
      have := hr.encoded.deg
      omega
    have ht := (tree_admitted tabs.phase hP compact _ hlen hadm).1
    simp only [ht, Bool.false_eq_true, ite_false]
    rw [← hlog]
    rfl

/-- Equivalence on arbitrary byte inputs, without a secret-key validity premise. -/
theorem prepare_iff_accepted (hbytes : ∀ x ∈ raw, x < 256)
    (hC : tabs.selfadj = Math.SelfAdjoint.refConsts) (hP : PhaseBounded tabs.phase) :
    prepare xof tabs compact raw = some t ↔
    ∃ (n : ℕ) (f g F G : Poly n), Accepted xof tabs compact raw f g F G t := by
  constructor
  · intro h
    obtain ⟨n, f, g, F, G, hr⟩ := recovery_of_prepare hbytes h
    rw [hr.prepare_eq hC hP] at h
    cases hb : (keySpectrum tabs.twiddle f g F G).bad <;> simp [hb] at h
    exact ⟨n, f, g, F, G, hr, hb, h.symm⟩
  · rintro ⟨n, f, g, F, G, ha⟩
    rw [ha.recovery.prepare_eq hC hP, ha.spectrum_ok, ha.record]
    rfl

/-- A successful expansion fits the record format even outside the
numerical domain. This needs only the size and byte range of the seed. -/
theorem Accepted.in_range (ha : Accepted xof tabs compact raw f g F G t)
    (hs : SeedBytes xof) (hP : PhaseBounded tabs.phase) : InRange t := by
  have he := ha.recovery.encoded
  have hn := he.deg
  obtain ⟨hhp, hseed, -, -⟩ := t1_encoded_facts xof hs he
  obtain ⟨hf, -, hF⟩ := encoded_signed_bytes he
  obtain ⟨hdl, hrl, hdiag, hroots⟩ := accepted_spectrum tabs.twiddle hn ha.spectrum_ok
  have hdlen : (keySpectrum tabs.twiddle f g F G).diagonal.length = 256 ∨
      (keySpectrum tabs.twiddle f g F G).diagonal.length = 512 := by omega
  obtain ⟨hlv, hnd⟩ := tree_shape tabs.phase compact _ hdlen
  have hadm := (tree_admitted tabs.phase hP compact _ hdlen hdiag).2
  have h2 : 2 * (n / 2) = n := by omega
  rw [hdl, h2] at hlv hnd
  rw [ha.record]
  unfold InRange ExpandedKey.n t1Rec
  simp only []
  rw [t1_two_pow_log2 hn]
  refine ⟨?_, by simp, by simp, by simp, hrl, hlv, by simp [hnd], hhp.1, hseed.1, ?_, ?_, ?_,
    hroots, ?_, ?_, hhp.2, hseed.2⟩
  · rcases hn with rfl | rfl
    · exact Or.inl t1_log2_512
    · exact Or.inr t1_log2_1024
  · intro x hx
    simp only [List.mem_map, List.mem_ofFn] at hx
    obtain ⟨y, ⟨i, rfl⟩, rfl⟩ := hx
    have hi := ha.recovery.matching.canonical i
    unfold hStored keyQ
    unfold q at hi
    split_ifs <;> omega
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have := hf i
    omega
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have := hF i
    omega
  · intro v hv
    have e := tree_leaves_mem tabs.phase compact _ v hv
    rw [hdl, h2] at e
    have hd : treeDegree n = degreeOf (Nat.log2 n) := by
      rcases hn with rfl | rfl
      · rw [t1_log2_512]; rfl
      · rw [t1_log2_1024]; rfl
    rw [← hd]
    exact e
  · intro m hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    have hz := (hadm w hw).2
    have habs : |asSigned 128 w| < 2 ^ (nodeBits compact - 1) := by
      have : |((asSigned 128 w : ℤ) : ℝ)| < 2 ^ (nodeBits compact - 1) := by
        refine lt_of_lt_of_le hz ?_
        unfold nodeScale nodeBits slotBytes
        cases compact <;> norm_num
      exact_mod_cast this
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩

theorem Accepted.logn_eq (ha : Accepted xof tabs compact raw f g F G t) : t.logn = logn n := by
  rw [ha.record]
  rfl

theorem Accepted.compact_eq (ha : Accepted xof tabs compact raw f g F G t) : t.compact = compact := by
  rw [ha.record]
  rfl

/-- In compact mode, the parser round-trips the precise record on success. -/
theorem Accepted.decode (ha : Accepted xof tabs true raw f g F G t)
    (hs : SeedBytes xof) (hP : PhaseBounded tabs.phase) :
    Storage.decode (Storage.encode t) = some t :=
  Math.Storage.decode_encode t (ha.in_range hs hP) ha.compact_eq

end FalconQ64.Math.Gram
