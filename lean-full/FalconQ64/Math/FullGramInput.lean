import FalconQ64.Math.FullGram
import FalconQ64.Math.FullExpansionKeys
import FalconQ64.Math.Theorem1

/-!
# Accepted secret encodings and exact integer Gram recovery (Appendix A.2)

The reader checks the tag and length, then decodes signed fields. The extra
`KeyCond` hypotheses for the forward numerical theorem are not inferred here.
In particular the decoder accepts the signed byte `-128` for `F`.
-/

set_option autoImplicit false

namespace FalconQ64.Math.Gram

open FalconQ64.Spec FalconQ64.Spec.KeyDomain FalconQ64.Spec.Expand
open FalconQ64.Math.Theorem1 FalconQ64.Math.FullExpansion

/-- The raw bytes of every successful decoding give an `Encoded` witness.
This does not test whether the copied suffix really hashes a public key. -/
theorem encoded_of_decodeInputs (raw : List ℕ) (hb : ∀ x ∈ raw, x < 256) (D : Decoded)
    (h : decodeInputs raw = some D) :
    ∃ (n : ℕ) (f g F : Poly n), Encoded n raw f g F := by
  have shape : ∃ n, (n = 512 ∨ n = 1024) ∧ raw.head? = some (80 + logn n) ∧
      raw.length = 1 + 2 * fieldLen n + n + 64 := by
    unfold decodeInputs at h
    split at h
    next he =>
      refine ⟨512, Or.inl rfl, ?_, ?_⟩
      · rw [he, logn, t1_log2_512]
      · unfold decodeAt at h
        dsimp only at h
        split_ifs at h with hl
        exact not_not.mp hl
    next he =>
      refine ⟨1024, Or.inr rfl, ?_, ?_⟩
      · rw [he, logn, t1_log2_1024]
      · unfold decodeAt at h
        dsimp only at h
        split_ifs at h with hl
        exact not_not.mp hl
    · contradiction
  obtain ⟨n, hn, ht, hl⟩ := shape
  exact ⟨n, fun i => toSigned (secretBits n) (field (raw.drop 1) (secretBits n) i),
    fun i => toSigned (secretBits n) (field (raw.drop (1 + fieldLen n)) (secretBits n) i),
    fun i => toSigned 8 (raw.getD (1 + 2 * fieldLen n + i) 0),
    hn, hb, ht, hl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable {n : ℕ} {raw : List ℕ} {f g F G : Poly n}

theorem encoded_signed_bytes (h : Encoded n raw f g F) :
    (∀ i, -128 ≤ f i ∧ f i ≤ 127) ∧ (∀ i, -128 ≤ g i ∧ g i ≤ 127) ∧
    (∀ i, -128 ≤ F i ∧ F i ≤ 127) := by
  have hs : (2 : ℤ) ^ (secretBits n - 1) ≤ 32 := by
    unfold secretBits
    split <;> norm_num
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨a, b, -⟩ := KeyCondition.encoded_fg_range h i
    omega
  · obtain ⟨-, -, a, b⟩ := KeyCondition.encoded_fg_range h i
    omega
  · have hi : 1 + 2 * fieldLen n + i.val < raw.length := by rw [h.raw_len]; omega
    rw [h.F_dec i, t1_getD_lt _ _ _ hi]
    have hx := KeyCondition.toSigned_range 8 _ (by decide) (h.raw_bytes _ (List.getElem_mem hi))
    norm_num at hx
    omega

/-- Exact outputs and integer consequences of the checks up to the Gram stage.
`G` is the recovered polynomial itself. -/
structure Recovery (raw : List ℕ) {n : ℕ} (f g F G : Poly n) : Prop where
  encoded : Encoded n raw f g F
  unit : UnitModQ f
  recovered : ∀ i : Fin n,
    G i = gRecovered n (List.ofFn f) (List.ofFn g) (List.ofFn F) i
  G_small : ∀ i, |G i| ≤ 127
  ntru : negMul f G - negMul g F = qConst n
  norm_le : sqNorm f + sqNorm g ≤ (Sstar : ℤ)
  cross : Spec.Gram.strictCross (List.ofFn f) (List.ofFn g) (List.ofFn F) =
    some (List.ofFn (publicKey n f g), List.ofFn (crossPoly f g F G))
  gram : (fun i => (Spec.Gram.gramA n
    (Spec.Gram.bindLifted (List.ofFn f) (List.ofFn g) (List.ofFn F)).2.1).getD i 0) =
    Math.Spectrum.gramInput f g

theorem Recovery.matching (h : Recovery raw f g F G) : Matching n f g (publicKey n f g) :=
  matching_publicKey f g ((unit_iff_slots h.encoded.deg f).mp h.unit)

/-- Consequence of Appendix A.2 for each coefficient of `A`, including the
half omitted from the compact self-adjoint input. -/
theorem Recovery.gram_bound (h : Recovery raw f g F G) (i : Fin n) :
    |crossPoly f g f g i| ≤ sqNorm f + sqNorm g ∧ sqNorm f + sqNorm g ≤ 16822 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 ^ d := by
    rcases h.encoded.deg with h | h
    · exact ⟨9, h⟩
    · exact ⟨10, h⟩
  refine ⟨?_, h.norm_le⟩
  have e := gramA_coeff_le _ (by positivity) (ofFin f) (ofFin g) i i.isLt
  rw [crossPoly_ofFin, Finset.sum_range] at e
  simpa only [ofFin_val, Finset.sum_add_distrib, sqNorm] using e

/-- Bring the successful executable test into the same `Fin n` negacyclic
ring as the paper's key condition. -/
theorem recovery_of_strictCross (h : Encoded n raw f g F) (P : List ℕ) (B : List ℤ)
    (hok : Spec.Gram.strictCross (List.ofFn f) (List.ofFn g) (List.ofFn F) = some (P, B)) :
    ∃ G : Poly n, Recovery raw f g F G ∧ P = List.ofFn (publicKey n f g) ∧
      B = List.ofFn (crossPoly f g F G) := by
  obtain ⟨d, hd, h9, rfl⟩ : ∃ d, d ≤ 10 ∧ 9 ≤ d ∧ n = 2 ^ d := by
    rcases h.deg with e | e
    · exact ⟨9, by decide, le_rfl, e⟩
    · exact ⟨10, le_rfl, by decide, e⟩
  obtain ⟨hf, hg, hF⟩ := encoded_signed_bytes h
  obtain ⟨hc, hp, hb⟩ := strictCross_sound d hd h9 _ _ _
    (List.length_ofFn (f := f)) (List.length_ofFn (f := g)) (List.length_ofFn (f := F))
    (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hf i)
    (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hg i)
    (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hF i) P B hok
  simp only [Math.Spectrum.intCoeff_ofFn] at hc hp hb
  let R := gRecovered (2 ^ d) (List.ofFn f) (List.ofFn g) (List.ofFn F)
  let G : Poly (2 ^ d) := fun i => R i
  have hG : ∀ k < 2 ^ d, R k = ofFin G k := fun k hk => (ofFin_val G ⟨k, hk⟩).symm
  have hu : FUnit (2 ^ d) f := by
    intro i
    rw [← slotEval_eq_nttSlot d hd f i]
    exact hc.f_unit i i.isLt
  have hp' := publicCond_eq_publicKey d hd f g hu P hp
  have hb' : B = List.ofFn (crossPoly f g F G) := by
    rw [hb]
    refine t1_map_range_ofFn _ _ (fun k => ?_)
    exact (crossCoeff_congrG _ _ _ _ _ _ hG k).trans (crossPoly_ofFin d f g F G k)
  refine ⟨G, ⟨h, (unit_iff_slots h.deg f).mpr hu, fun _ => rfl,
    fun i => hc.g_small i i.isLt, ?_, ?_, ?_, Math.Spectrum.gramA_eq_gramInput d h9 hd f g F hf hg hF⟩,
    hp', hb'⟩
  · funext i
    have he := hc.ntru i i.isLt
    rw [negaMul_congr _ (ofFin f) (ofFin f) R (ofFin G) (fun _ _ => rfl) hG,
      negaMul_ofFin, negaMul_ofFin] at he
    simpa [Pi.sub_apply, qConst, q, constPoly] using he
  · have he := hc.norm
    rw [Finset.sum_range] at he
    simpa only [ofFin_val, Finset.sum_add_distrib, sqNorm, Sstar, Nat.cast_ofNat] using he
  · rw [hok, hp', hb']

end FalconQ64.Math.Gram
