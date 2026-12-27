import FalconQ64.Math.Gram

/-!
# Soundness of the lifted determinant check (Appendix A.2)

The determinant test is made at roots modulo `q²`. The coefficient bound uses
the entire signed byte interval, including `Fᵢ = -128`. No spectral bound or
assumption on the existence of a valid completion is needed in this direction.
-/

set_option autoImplicit false

namespace FalconQ64.Math.Gram

open FalconQ64.Spec FalconQ64.Spec.Gram Finset

/-- The slot test makes every residual a multiple of `q²`. Even before subtracting
`q`, the absolute value of the determinant is at most `2²⁵`. -/
theorem determinant_residual (d : ℕ) (hd : d ≤ 10) (f g F G : ℕ → ℤ)
    (hf : ∀ k < 2 ^ d, |f k| ≤ 128) (hg : ∀ k < 2 ^ d, |g k| ≤ 128)
    (hF : ∀ k < 2 ^ d, |F k| ≤ 128) (hG : ∀ k < 2 ^ d, |G k| ≤ 128)
    (hslot : ∀ i < 2 ^ d, slotEval QQ liftedRoot d f i * slotEval QQ liftedRoot d G i =
      slotEval QQ liftedRoot d g i * slotEval QQ liftedRoot d F i + 12289) :
    ∀ k < 2 ^ d,
      let v := negaMul (2 ^ d) f G k - negaMul (2 ^ d) g F k
      (QQ : ℤ) ∣ v - constPoly 12289 k ∧ |v| ≤ (2 : ℤ) ^ 25 ∧
      |v - constPoly 12289 k| ≤ (2 : ℤ) ^ 25 + 12289 ∧
      2 * |v - constPoly 12289 k| < (QQ : ℤ) := by
  let a := fun k => negaMul (2 ^ d) f G k - negaMul (2 ^ d) g F k
  have h : ∀ i < 2 ^ d, slotEval QQ liftedRoot d a i =
      slotEval QQ liftedRoot d (constPoly 12289) i := by
    intro i hi
    unfold a
    rw [slotEval_sub, slotEval_negaMul _ _ d hd liftedRoot_pow _ _ i hi,
      slotEval_negaMul _ _ d hd liftedRoot_pow _ _ i hi, slotEval_const, hslot i hi]
    norm_num
  have hcoeff := slotEval_injective_qq d hd a (constPoly 12289) h
  intro k hk
  have hdvd : (QQ : ℤ) ∣ a k - constPoly 12289 k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    rw [Int.cast_sub, hcoeff k hk, sub_self]
  have hn : (2 : ℤ) ^ d ≤ 1024 := by
    exact le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hd) (by norm_num)
  have h₁ := abs_le.1 (negaMul_bound (2 ^ d) f G 128 128 hf hG k hk)
  have h₂ := abs_le.1 (negaMul_bound (2 ^ d) g F 128 128 hg hF k hk)
  push_cast at h₁ h₂
  have hv : |a k| ≤ (2 : ℤ) ^ 25 := by
    unfold a
    rw [abs_le]
    norm_num at h₁ h₂ ⊢
    omega
  have hc : 0 ≤ constPoly 12289 k ∧ constPoly 12289 k ≤ 12289 := by
    unfold constPoly
    split <;> norm_num
  have hb : |a k - constPoly 12289 k| ≤ (2 : ℤ) ^ 25 + 12289 := by
    rw [abs_le] at hv ⊢
    omega
  refine ⟨hdvd, hv, hb, ?_⟩
  change 2 * |a k - constPoly 12289 k| < (QQ : ℤ)
  norm_num [QQ] at hb ⊢
  omega

/-- The determinant equation holds over the integers in the negacyclic ring. -/
theorem determinant_exact (d : ℕ) (hd : d ≤ 10) (f g F G : ℕ → ℤ)
    (hf : ∀ k < 2 ^ d, |f k| ≤ 128) (hg : ∀ k < 2 ^ d, |g k| ≤ 128)
    (hF : ∀ k < 2 ^ d, |F k| ≤ 128) (hG : ∀ k < 2 ^ d, |G k| ≤ 128)
    (hslot : ∀ i < 2 ^ d, slotEval QQ liftedRoot d f i * slotEval QQ liftedRoot d G i =
      slotEval QQ liftedRoot d g i * slotEval QQ liftedRoot d F i + 12289) :
    ∀ k < 2 ^ d, negaMul (2 ^ d) f G k - negaMul (2 ^ d) g F k = constPoly 12289 k := by
  intro k hk
  obtain ⟨⟨m, hm⟩, _, _, hb⟩ := determinant_residual d hd f g F G hf hg hF hG hslot k hk
  norm_num [QQ] at hm hb
  have hu := le_abs_self (negaMul (2 ^ d) f G k - negaMul (2 ^ d) g F k - constPoly 12289 k)
  have hl := neg_abs_le (negaMul (2 ^ d) f G k - negaMul (2 ^ d) g F k - constPoly 12289 k)
  omega

private theorem signed_abs (d : ℕ) (l : List ℤ) (hl : l.length = 2 ^ d)
    (h8 : ∀ x ∈ l, -128 ≤ x ∧ x ≤ 127) : ∀ k < 2 ^ d, |intCoeff l k| ≤ 128 := by
  intro k hk
  have hkl : k < l.length := hl.symm ▸ hk
  unfold intCoeff
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some, abs_le]
  have := h8 _ (List.getElem_mem hkl)
  omega

/-- Every success supplies the actual recovered `G`, exact determinant, norm,
canonical public slots and exact cross coefficients. -/
theorem strictCross_sound (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d) (f g F : List ℤ)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : F.length = 2 ^ d)
    (hf8 : ∀ x ∈ f, -128 ≤ x ∧ x ≤ 127) (hg8 : ∀ x ∈ g, -128 ≤ x ∧ x ≤ 127)
    (hF8 : ∀ x ∈ F, -128 ≤ x ∧ x ≤ 127) (P : List ℕ) (B : List ℤ)
    (hok : strictCross f g F = some (P, B)) :
    let G := gRecovered (2 ^ d) f g F
    CrossCond d (intCoeff f) (intCoeff g) (intCoeff F) G ∧
    PublicCond d (intCoeff f) (intCoeff g) P ∧
    B = (List.range (2 ^ d)).map (crossCoeff (2 ^ d) (intCoeff f) (intCoeff g) (intCoeff F) G) := by
  obtain ⟨-, hGeq, -, hpub, hiff⟩ := strictCross_core d hd h9 f g F hf hg hF hf8 hg8 hF8
  obtain ⟨⟨hu, hgc, hs, hn⟩, rfl, hB⟩ := (hiff P B).1 hok
  have hG : ∀ k < 2 ^ d, |gRecovered (2 ^ d) f g F k| ≤ 127 := by
    intro k hk
    rw [hGeq k (hgc k hk)]
    exact abs_le.2 (hgc k hk)
  have hdet := determinant_exact d hd _ _ _ _ (signed_abs d f hf hf8) (signed_abs d g hg hg8)
    (signed_abs d F hF hF8) (fun k hk => le_trans (hG k hk) (by norm_num)) hs
  refine ⟨⟨hu, ?_, hG, hdet, hn⟩, (hpub hu).1, hB⟩
  intro i hi
  have e := slotEval_congr Q qRoot d _ _ hdet i
  have hQ : ((12289 : ℤ) : ZMod Q) = 0 := by
    have : ((12289 : ℤ) : ZMod Q) = ((Q : ℕ) : ZMod Q) := by norm_num [Q]
    rw [this, ZMod.natCast_self]
  rw [slotEval_sub, slotEval_negaMul _ _ d hd qRoot_pow _ _ i hi,
    slotEval_negaMul _ _ d hd qRoot_pow _ _ i hi, slotEval_const, hQ] at e
  exact sub_eq_zero.mp e

/-- Exact characterization of the Gram stage, prior to the later spectrum and tree checks. -/
theorem strictCross_accepts_iff (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d) (f g F : List ℤ)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : F.length = 2 ^ d)
    (hf8 : ∀ x ∈ f, -128 ≤ x ∧ x ≤ 127) (hg8 : ∀ x ∈ g, -128 ≤ x ∧ x ≤ 127)
    (hF8 : ∀ x ∈ F, -128 ≤ x ∧ x ≤ 127) :
    (∃ P B, strictCross f g F = some (P, B)) ↔
      ∃ G, CrossCond d (intCoeff f) (intCoeff g) (intCoeff F) G := by
  constructor
  · rintro ⟨P, B, hok⟩
    exact ⟨_, (strictCross_sound d hd h9 f g F hf hg hF hf8 hg8 hF8 P B hok).1⟩
  · rintro ⟨G, hG⟩
    obtain ⟨P, -, h⟩ := strictCross_complete d hd h9 f g F hf hg hF hf8 hg8 hF8 G hG
    exact ⟨P, _, h⟩

end FalconQ64.Math.Gram
