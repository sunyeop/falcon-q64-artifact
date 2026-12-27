/-
Appendix A.1 of the full paper (b4413e1). The representatives may be indexed
in any order, independently choosing either root of each conjugate pair.
We recover the reindexing from coverage and cardinality, and hence transport
the fixed-order Parseval theorem and both spectral means to that choice.
-/
import FalconQ64.Math.FullExpansionAdmission
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Representatives

open FalconQ64.Spec.KeyDomain
open FalconQ64.Math.KeyCondition (theta)

variable {n : ℕ} {ι : Type*}

/-- A list indexed by any finite type with exactly half as many entries as
roots, meeting the conjugate pair of every root of `X^n + 1`. -/
structure IsSystem (n : ℕ) {ι : Type*} [Fintype ι] (z : ι → ℂ) : Prop where
  size : Fintype.card ι = n / 2
  covers : ∀ w : ℂ, w ^ n = -1 → ∃ i, z i = w ∨ z i = (starRingEnd ℂ) w

/-! ### The roots in the upper half plane label precisely the conjugate pairs. -/

private theorem angle_range (k : Fin (n / 2)) : theta n k ∈ Set.Ioo 0 Real.pi := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := k.isLt; omega)
  have hk : 2 * (k.val : ℝ) + 1 < n := by
    exact_mod_cast (show 2 * k.val + 1 < n by omega)
  unfold theta
  exact ⟨by positivity, (div_lt_iff₀ hn).2 (mul_lt_mul_of_pos_left hk Real.pi_pos)⟩

private theorem upper_im (k : Fin (n / 2)) : 0 < (zeta n k).im := by
  rw [KeyCondition.zeta_eq, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (angle_range k).1 (angle_range k).2

private theorem upper_re_injective {i j : Fin (n / 2)} (h : (zeta n i).re = (zeta n j).re) :
    i = j := by
  have hangle : ∀ k : Fin (n / 2), theta n k ∈ Set.Icc 0 Real.pi :=
    fun k => ⟨(angle_range k).1.le, (angle_range k).2.le⟩
  rw [KeyCondition.zeta_eq, KeyCondition.zeta_eq, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re] at h
  have hθ := Real.strictAntiOn_cos.injOn (hangle i) (hangle j) h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := i.isLt; omega)
  have hm := congrArg (· * (n : ℝ)) hθ
  simp only [theta, div_mul_cancel₀ _ hn] at hm
  have h' := mul_left_cancel₀ Real.pi_pos.ne' hm
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

private noncomputable def pairRoot (n : ℕ) (p : Fin (n / 2) × Bool) : ℂ :=
  if p.2 then (starRingEnd ℂ) (zeta n p.1) else zeta n p.1

private theorem pairRoot_injective (n : ℕ) : Function.Injective (pairRoot n) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hre := congrArg Complex.re h
  have hi : i = j := upper_re_injective (by
    cases b <;> cases c <;> simpa [pairRoot] using hre)
  subst j
  have him := congrArg Complex.im h
  have hp := upper_im i
  cases b <;> cases c <;> first | rfl | (simp [pairRoot] at him; linarith)

/-- All `n` roots are accounted for. The upper-half roots and their conjugates
are distinct, and a polynomial of degree `n` cannot supply another root. -/
theorem root_cases (hn : 0 < n) (h2 : 2 ∣ n) (w : ℂ) (hw : w ^ n = -1) :
    ∃ k : Fin (n / 2), w = zeta n k ∨ w = (starRingEnd ℂ) (zeta n k) := by
  classical
  have hall : Finset.univ.image (pairRoot n) = Polynomial.nthRootsFinset n (-1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨⟨k,b⟩, -, rfl⟩ := Finset.mem_image.1 hx
      rw [Polynomial.mem_nthRootsFinset hn]
      cases b
      · exact KeyCondition.zeta_pow_n n k hn
      · change ((starRingEnd ℂ) (zeta n k)) ^ n = -1
        rw [← map_pow, KeyCondition.zeta_pow_n n k hn, map_neg, map_one]
    · rw [Finset.card_image_of_injective _ (pairRoot_injective n), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.div_mul_cancel h2]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n (-1 : ℂ))
  have hmem := (Polynomial.mem_nthRootsFinset hn (-1 : ℂ)).2 hw
  rw [← hall] at hmem
  obtain ⟨⟨k,b⟩, -, h⟩ := Finset.mem_image.1 hmem
  exact ⟨k, by cases b <;> simp [← h, pairRoot]⟩

variable [Fintype ι] {z : ι → ℂ}

/-- An arbitrary system is a permutation of the pair labels followed by
independent choices of conjugation. No order is assumed in `IsSystem`. -/
theorem IsSystem.reindex (hz : IsSystem n z) (hn : 0 < n) :
    ∃ e : ι ≃ Fin (n / 2), ∀ i, z i = zeta n (e i) ∨ z i = (starRingEnd ℂ) (zeta n (e i)) := by
  choose index h using fun k : Fin (n / 2) =>
    hz.covers (zeta n k) (KeyCondition.zeta_pow_n n k hn)
  have hre (k : Fin (n / 2)) : (z (index k)).re = (zeta n k).re := by
    rcases h k with h | h
    · rw [h]
    · rw [h, Complex.conj_re]
  have hinj : Function.Injective index := by
    intro i j hij
    apply upper_re_injective
    rw [← hre i, ← hre j, hij]
  let e := Equiv.ofBijective index ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, by rw [Fintype.card_fin, hz.size]⟩)
  refine ⟨e.symm, fun i => ?_⟩
  have he : index (e.symm i) = i := e.apply_symm_apply i
  simpa only [he] using h (e.symm i)

/-- Conversely, either sign of the imaginary part can be chosen at every index. -/
theorem of_reindex (hn : 0 < n) (h2 : 2 ∣ n) (e : ι ≃ Fin (n / 2))
    (h : ∀ i, z i = zeta n (e i) ∨ z i = (starRingEnd ℂ) (zeta n (e i))) :
    IsSystem n z := by
  refine ⟨(Fintype.card_congr e).trans (Fintype.card_fin _), ?_⟩
  intro w hw
  obtain ⟨k, hk⟩ := root_cases hn h2 w hw
  have hi := h (e.symm k)
  rw [e.apply_symm_apply] at hi
  refine ⟨e.symm k, ?_⟩
  rcases hk with rfl | rfl
  · exact hi
  · rw [Complex.conj_conj]
    exact hi.symm

/-- Coverage cannot be satisfied by padding the list with unrelated points. -/
theorem IsSystem.is_root (hz : IsSystem n z) (hn : 0 < n) (i : ι) : z i ^ n = -1 := by
  obtain ⟨e, he⟩ := hz.reindex hn
  rcases he i with h | h
  · rw [h, KeyCondition.zeta_pow_n n _ hn]
  · rw [h, ← map_pow, KeyCondition.zeta_pow_n n _ hn, map_neg, map_one]

theorem IsSystem.unique (hz : IsSystem n z) (hn : 0 < n) (w : ℂ) (hw : w ^ n = -1) :
    ∃! i, z i = w ∨ z i = (starRingEnd ℂ) w := by
  obtain ⟨e, he⟩ := hz.reindex hn
  have pair : ∀ i, z i = w ∨ z i = (starRingEnd ℂ) w → (zeta n (e i)).re = w.re := by
    intro i hi
    have h : (z i).re = (zeta n (e i)).re := by
      rcases he i with h | h
      · rw [h]
      · rw [h, Complex.conj_re]
    rw [← h]
    rcases hi with h | h
    · rw [h]
    · rw [h, Complex.conj_re]
  obtain ⟨i, hi⟩ := hz.covers w hw
  exact ⟨i, hi, fun j hj => e.injective (upper_re_injective ((pair j hj).trans (pair i hi).symm))⟩

/-! ### Parseval, diagonal, and reciprocal diagonal -/

/-- Reindexing works for any conjugation-invariant summand. -/
theorem IsSystem.sum_eq (hz : IsSystem n z) (hn : 0 < n) {M : Type*} [AddCommMonoid M]
    (φ : ℂ → M) (hφ : ∀ w, φ ((starRingEnd ℂ) w) = φ w) :
    ∑ i, φ (z i) = ∑ k : Fin (n / 2), φ (zeta n k) := by
  obtain ⟨e, he⟩ := hz.reindex hn
  apply Fintype.sum_equiv e
  intro i
  rcases he i with h | h
  · rw [h]
  · rw [h, hφ]

/-- Parseval for any system of representatives, at every positive even degree.
The fixed-order theorem uses `KeyCondition.cos_sum_fin`. -/
theorem IsSystem.parseval (hz : IsSystem n z) (hn : 0 < n) (h2 : 2 ∣ n) (a : Poly n) :
    ∑ i, Complex.normSq (eval a (z i)) = ((n / 2 : ℕ) : ℝ) * (sqNorm a : ℝ) := by
  refine (hz.sum_eq hn (fun w => Complex.normSq (eval a w)) ?_).trans
    (KeyCondition.parseval hn h2 a)
  intro w
  rw [Spectrum.eval_conj, Complex.normSq_conj]

/-- The diagonal at the chosen complex root. -/
noncomputable def atRoot (f g : Poly n) (w : ℂ) : ℝ :=
  Complex.normSq (eval f w) + Complex.normSq (eval g w)

theorem atRoot_conj (f g : Poly n) (w : ℂ) :
    atRoot f g ((starRingEnd ℂ) w) = atRoot f g w := by
  unfold atRoot
  rw [Spectrum.eval_conj, Spectrum.eval_conj, Complex.normSq_conj, Complex.normSq_conj]

theorem IsSystem.diagonal_sum (hz : IsSystem n z) (hn : 0 < n) (f g : Poly n) (φ : ℝ → ℝ) :
    ∑ i, φ (atRoot f g (z i)) = ∑ k : Fin (n / 2), φ (diag n f g k) :=
  hz.sum_eq hn (fun w => φ (atRoot f g w)) (fun w => congrArg φ (atRoot_conj f g w))

/-- The NTRU identity alone makes the denominator strictly positive at
every root, before testing either of the means. -/
theorem atRoot_pos_of_ntru (hn : 0 < n) {f g F G : Poly n}
    (hd : negMul f G - negMul g F = qConst n) {w : ℂ} (hw : w ^ n = -1) :
    0 < atRoot f g w := by
  have hdet : eval (negMul f G - negMul g F) w = eval (qConst n) w := by rw [hd]
  rw [KeyCondition.eval_sub, KeyCondition.eval_negMul _ _ _ hw,
    KeyCondition.eval_negMul _ _ _ hw, KeyCondition.eval_qConst hn] at hdet
  have hf := Complex.normSq_nonneg (eval f w)
  have hg := Complex.normSq_nonneg (eval g w)
  unfold atRoot
  by_contra! h
  have hf0 : eval f w = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have hg0 : eval g w = 0 := Complex.normSq_eq_zero.mp (by linarith)
  norm_num [hf0, hg0, q] at hdet

theorem IsSystem.diagonal_pos (hz : IsSystem n z) (hn : 0 < n) {f g F G : Poly n}
    (hd : negMul f G - negMul g F = qConst n) (i : ι) : 0 < atRoot f g (z i) :=
  atRoot_pos_of_ntru hn hd (hz.is_root hn i)

noncomputable def S (z : ι → ℂ) (f g : Poly n) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i, atRoot f g (z i)

noncomputable def T (z : ι → ℂ) (f g : Poly n) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i, (q : ℝ) ^ 2 / atRoot f g (z i)

theorem IsSystem.S_eq (hz : IsSystem n z) (hn : 0 < n) (f g : Poly n) :
    S z f g = Smean n f g := by
  unfold S Smean
  rw [hz.size, hz.diagonal_sum hn f g (fun x => x)]

theorem IsSystem.T_eq (hz : IsSystem n z) (hn : 0 < n) (f g : Poly n) :
    T z f g = Tmean n f g := by
  unfold T Tmean
  rw [hz.size, hz.diagonal_sum hn f g (fun x => (q : ℝ) ^ 2 / x)]

/-- Appendix A.1. The integral squared norm is the average diagonal, regardless
of which member of each pair is retained or how the pairs are ordered. -/
theorem IsSystem.S_sqNorm (hz : IsSystem n z) (hn : 0 < n) (h2 : 2 ∣ n) (f g : Poly n) :
    S z f g = ((sqNorm f + sqNorm g : ℤ) : ℝ) := by
  have hN : ((n / 2 : ℕ) : ℝ) ≠ 0 := by
    have := Nat.le_of_dvd hn h2
    exact_mod_cast (show n / 2 ≠ 0 by omega)
  unfold S atRoot
  rw [hz.size, Finset.sum_add_distrib, hz.parseval hn h2, hz.parseval hn h2]
  push_cast
  field_simp

theorem IsSystem.means (hz : IsSystem n z) (hn : 0 < n) (h2 : 2 ∣ n) (f g : Poly n) :
    S z f g = Smean n f g ∧ S z f g = ((sqNorm f + sqNorm g : ℤ) : ℝ) ∧
    T z f g = Tmean n f g :=
  ⟨hz.S_eq hn f g, hz.S_sqNorm hn h2 f g, hz.T_eq hn f g⟩

/-- Any per-pair Boolean choice and any enumeration of the pairs suffice. -/
theorem of_choices (hn : 0 < n) (h2 : 2 ∣ n) (e : ι ≃ Fin (n / 2)) (flip : ι → Bool) :
    IsSystem n (fun i => if flip i then (starRingEnd ℂ) (zeta n (e i)) else zeta n (e i)) := by
  apply of_reindex hn h2 e
  intro i
  cases h : flip i <;> simp

/-- The key condition itself can be tested with the two means over any
representative system. Modular invertibility is a separate input. -/
theorem IsSystem.keyCond_iff (hz : IsSystem n z) (f g F G : Poly n) :
    KeyCond n f g F G ↔
      (n = 512 ∨ n = 1024) ∧ negMul f G - negMul g F = qConst n ∧
      (∀ i, |F i| ≤ 127) ∧ (∀ i, |G i| ≤ 127) ∧
      S z f g ≤ (Sstar : ℝ) ∧ T z f g ≤ (Tstar : ℝ) := by
  constructor
  · intro hK
    have hn := KeyCondition.keyCond_n_pos hK
    rw [hz.S_eq hn, hz.T_eq hn]
    exact ⟨hK.deg, hK.ntru, hK.F_small, hK.G_small, KeyCondition.Smean_le hK, hK.T_le⟩
  · rintro ⟨hd, hdet, hF, hG, hs, ht⟩
    have hn : 0 < n := by omega
    rw [hz.S_sqNorm hn (KeyCondition.deg_two_dvd hd)] at hs
    rw [hz.T_eq hn] at ht
    exact ⟨hd, hdet, hF, hG, by exact_mod_cast hs, ht⟩

/-! ### The frequency order of the actual expansion FFT -/

/-- The forward and inverse index maps are the ones already certified by
the two exhaustive tests of `Spectrum.zetaOk`. -/
def fftOrder (hn : n = 512 ∨ n = 1024) : Fin (n / 2) ≃ Fin (n / 2) where
  toFun j := ⟨Spectrum.kOf n j, (Spectrum.zeta_facts n hn j j.isLt).2.1⟩
  invFun k := ⟨Spectrum.jOfK n k, (Spectrum.zeta_facts n hn k k.isLt).2.2.2.2.2.1⟩
  left_inv j := Fin.ext (Spectrum.zeta_facts n hn j j.isLt).2.2.1
  right_inv k := Fin.ext (Spectrum.zeta_facts n hn k k.isLt).2.2.2.2.2.2

theorem slot_system (hn : n = 512 ∨ n = 1024) :
    IsSystem n (fun j : Fin (n / 2) => Spectrum.slotRoot n j) :=
  of_reindex (by omega) (KeyCondition.deg_two_dvd hn) (fftOrder hn)
    (fun j => Spectrum.slotRoot_eq hn j j.isLt)

theorem slot_parseval (hn : n = 512 ∨ n = 1024) (a : Poly n) :
    ∑ j ∈ Finset.range (n / 2), Complex.normSq (eval a (Spectrum.slotRoot n j)) =
      ((n / 2 : ℕ) : ℝ) * (sqNorm a : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => Complex.normSq (eval a (Spectrum.slotRoot n j)))]
  exact (slot_system hn).parseval (by omega) (KeyCondition.deg_two_dvd hn) a

/-- The exact diagonal can be summed either in the chosen order or in the
implementation's slot order, for any real-valued function of each entry. -/
theorem IsSystem.sum_eq_slots (hz : IsSystem n z) (hn : n = 512 ∨ n = 1024)
    (f g : Poly n) (φ : ℝ → ℝ) :
    ∑ i, φ (atRoot f g (z i)) = ∑ j ∈ Finset.range (n / 2), φ (Spectrum.slotDiag f g j) :=
  (hz.diagonal_sum (by omega) f g φ).trans (Spectrum.slotDiag_sum hn f g φ).symm

theorem IsSystem.means_eq_slots (hz : IsSystem n z) (hn : n = 512 ∨ n = 1024) (f g : Poly n) :
    S z f g = (1 / ((n / 2 : ℕ) : ℝ)) *
      ∑ j ∈ Finset.range (n / 2), Spectrum.slotDiag f g j ∧
    T z f g = (1 / ((n / 2 : ℕ) : ℝ)) *
      ∑ j ∈ Finset.range (n / 2), (q : ℝ) ^ 2 / Spectrum.slotDiag f g j := by
  unfold S T
  rw [hz.size, hz.sum_eq_slots hn f g (fun x => x),
    hz.sum_eq_slots hn f g (fun x => (q : ℝ) ^ 2 / x)]
  exact ⟨rfl, rfl⟩

theorem slot_means (hn : n = 512 ∨ n = 1024) (f g : Poly n) :
    (1 / ((n / 2 : ℕ) : ℝ)) * (∑ j ∈ Finset.range (n / 2), Spectrum.slotDiag f g j) =
      ((sqNorm f + sqNorm g : ℤ) : ℝ) ∧
    (1 / ((n / 2 : ℕ) : ℝ)) * (∑ j ∈ Finset.range (n / 2),
      (q : ℝ) ^ 2 / Spectrum.slotDiag f g j) = Tmean n f g := by
  have hz := slot_system hn
  obtain ⟨hs, ht⟩ := hz.means_eq_slots hn f g
  exact ⟨hs.symm.trans (hz.S_sqNorm (by omega) (KeyCondition.deg_two_dvd hn) f g),
    ht.symm.trans (hz.T_eq (by omega) f g)⟩

end FalconQ64.Math.FullExpansion.Representatives

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain FalconQ64.Spec.Expand
open FalconQ64.Math.Theorem1 (SeedBytes PhaseClose PhaseBounded)

/-- The compact-key admission theorem with the input means evaluated on
an arbitrary system of representatives. The stored expansion keeps its
original FFT order. -/
theorem admission_of_representatives {ι : Type*} [Fintype ι] {n : ℕ} {z : ι → ℂ}
    {xof : Xof} {tabs : Tables} {κ : ℕ → ℝ} {raw : List ℕ} {f g F G : Poly n}
    (hz : Representatives.IsSystem n z)
    (hX : SeedBytes xof) (hT : Cert.Twiddle.TwiddleClose tabs.twiddle)
    (hC : tabs.selfadj = Math.SelfAdjoint.refConsts) (hP : PhaseBounded tabs.phase)
    (hκ : PhaseClose tabs.phase κ)
    (hE : Encoded n raw f g F) (hu : UnitModQ f)
    (hd : negMul f G - negMul g F = qConst n)
    (hF : ∀ i, |F i| ≤ 127) (hG : ∀ i, |G i| ≤ 127)
    (hS : Representatives.S z f g ≤ 16822) (hR : Representatives.T z f g ≤ 16823) :
    ∃ t, Admission xof tabs κ raw f g F G t := by
  have hn : 0 < n := by rcases hE.deg with h | h <;> omega
  rw [hz.S_eq hn] at hS
  rw [hz.T_eq hn] at hR
  exact admission_of_means hX hT hC hP hκ hE hu hd hF hG hS hR

end FalconQ64.Math.FullExpansion
