/-
Parseval in traversal order. This turns the sharp multiplier
and diagonal estimates into gains on Euclidean coefficient rows.
-/
import FalconQ64.Math.FullExpansionFactorGain

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Spec.Walk (exSplit storedMult)
open FalconQ64.Math.StoredTreeGain

noncomputable section

variable {n L k d p : ℕ} {f g F G : Poly n} {S : Spec.Walk.Tables} {t : Spec.Storage.ExpandedKey}

def unit (k : ℕ) : Row k := fun _ => 1

theorem parseval (k : ℕ) (x : Signal) :
    length (unit k) (coefficients k x) = wnormR (2 ^ (k + 1)) x := by
  induction k generalizing x with
  | zero =>
    change Real.sqrt (∑ i : Fin 2, (x i / 1) ^ 2) = wnormR 2 x
    simp [wnormR, Finset.sum_range_succ]
  | succ k ih =>
    have h := (WalkError.exSplit_isometry (2 ^ (k + 2))
      (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) (by omega : 2 ≤ k + 2)) ⟨_, rfl⟩ x).1
    rw [sg_pow_half] at h
    let a := (exSplit (2 ^ (k + 2)) x).1
    let b := (exSplit (2 ^ (k + 2)) x).2
    have hu : unit (k + 1) = Sum.elim (unit k) (unit k) := by
      funext i
      change Slots k ⊕ Slots k at i
      cases i <;> rfl
    rw [hu]
    change length (Sum.elim (unit k) (unit k)) (Sum.elim (coefficients k b) (coefficients k a)) = _
    apply (sq_eq_sq₀ (length_nonneg ..) (sg_wnorm_nonneg ..)).mp
    rw [length_blocks, ih, ih, add_comm]
    exact h

theorem correction_gain (k : ℕ) (w : Weights) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j < 2 ^ k, (w j).1 ^ 2 + (w j).2 ^ 2 ≤ c ^ 2) :
    Gain (unit k) (unit k) (correction k w) c := by
  intro x
  obtain ⟨X, rfl⟩ : ∃ X, coefficients k X = x := ⟨_, coefficients_spectrum k x⟩
  rw [correction_mul, parseval, parseval]
  exact sg_slotMul_le k w X c hc h

theorem Estimate.local_product (h : Estimate S t f g F G L) (b : Bool)
    (hkd : k + 1 + d = L) (hp : p < 2 ^ d) :
    Gain (unit k) (unit k) (correction k (effW (storedMult S t) b k d p)) (Node.maximum (n / 2 ^ d)) ∧
    Node.maximum (n / 2 ^ d) < 1 := by
  have hm : n / 2 ^ d = 2 ^ (k + 2) := by
    rw [h.size, Nat.pow_div (by omega) (by norm_num)]
    congr 1; omega
  have hpair (i : ℕ) (hi : i < 2 ^ k) := h.nodes.each d (if b then 2 ^ d - 1 - p else p) i
    (by unfold Spec.Walk.leafLevel; rw [h.size, Nat.log2_two_pow]; omega)
    (by split <;> omega) (by rwa [hm, sg_pow_quarter])
  have h₀ : 0 ≤ Node.maximum (n / 2 ^ d) := by unfold Node.maximum; positivity
  refine ⟨correction_gain _ _ h₀ ?_, (hpair 0 (by positivity)).contraction⟩
  intro j hj
  have hj' := (hpair j hj).magnitude
  unfold Node.size at hj'
  have hw := pow_le_pow_left₀ (Real.sqrt_nonneg _) hj'.le 2
  rw [Real.sq_sqrt (by positivity)] at hw
  cases b <;> simpa only [effW, ← hm, Bool.false_eq_true, ite_false, ite_true, neg_sq] using hw

theorem Estimate.local_contraction (h : Estimate S t f g F G L) (b : Bool)
    (hkd : k + 1 + d = L) (hp : p < 2 ^ d) :
    opNorm (correction k (effW (storedMult S t) b k d p)) ≤ Node.maximum (n / 2 ^ d) ∧
    Node.maximum (n / 2 ^ d) < 1 := by
  obtain ⟨hg, hc⟩ := h.local_product b hkd hp
  exact ⟨hg.le (by unfold Node.maximum; positivity), hc⟩

theorem rounded_energy (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) (b : Bool)
    (hkd : k + d = L) (hp : p < 2 ^ d) (x : Signal) :
    length (rounded f g b k p) (coefficients k x ᵥ* (exactTree f g F G b k d p).U) ^ 2 =
      qm (subSpec f g b d p) (2 ^ (k + 1)) x / signingScale n ^ 2 := by
  rw [eq_div_iff (pow_ne_zero _ (signingScale_pos n).ne'), mul_comm]
  exact (quadratic_gram _ _ _ _).symm.trans (gram_fourier hk hn b hkd hp x)

def standardGain (n k : ℕ) := Real.sqrt (12289 * uTop (2 ^ k)) / signingScale n

def shiftBound (n m : ℕ) := gainCap * Real.sqrt (12289 * uTop (m / 2)) / signingScale n

/-- Appendix D.5. The Gram matrix of this exact subtree in sampling
order has operator norm at most q times the normalized spectral cap.
Here the subtree degree is 2^(k+1), so the cap uses 2^k frequencies. -/
theorem gram_op_le (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) (b : Bool)
    (hkd : k + d = L) (hp : p < 2 ^ d) :
    opNorm (gram (exactTree f g F G b k d p) (rounded f g b k p) (signingScale n)) ≤
      12289 * uTop (2 ^ k) := by
  have hq := uTop_pos (2 ^ k)
  refine weightedGram_op_le (exactTree f g F G b k d p).U (rounded f g b k p)
    (signingScale n) (by positivity) ?_
  intro x
  obtain ⟨X, rfl⟩ : ∃ X, coefficients k X = x := ⟨_, coefficients_spectrum k x⟩
  change quadratic (gram (exactTree f g F G b k d p) (rounded f g b k p) (signingScale n))
    (coefficients k X) ≤ 12289 * uTop (2 ^ k) * length (unit k) (coefficients k X) ^ 2
  rw [parseval]
  refine (gram_fourier hk hn b hkd hp X).trans_le (sg_qm_upper k _ _ ?_ X)
  intro i hi
  have h := (sg_subSpec_bounds f g L hn (root_means hk hn) b d p i
    (by omega) hp (by rwa [show L - d = k by omega])).2.2
  rwa [show L - d = k by omega] at h

/-- Exact squared norm of UᵥΣᵥ⁻¹ at the rounded signing scale. -/
theorem ideal_op_sq (f g F G : Poly n) (b : Bool) (k d p : ℕ) :
    opNorm (rescale (unit k) (rounded f g b k p) (exactTree f g F G b k d p).U) ^ 2 =
      opNorm (gram (exactTree f g F G b k d p) (rounded f g b k p) (signingScale n)) /
        signingScale n ^ 2 :=
  weightedGram_norm_sq (exactTree f g F G b k d p).U (rounded f g b k p) (signingScale_pos n)

theorem ideal_op_le (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) (b : Bool)
    (hkd : k + d = L) (hp : p < 2 ^ d) :
    opNorm (rescale (unit k) (rounded f g b k p) (exactTree f g F G b k d p).U) ≤
      standardGain n k := by
  have hc := signingScale_pos n
  have hq := uTop_pos (2 ^ k)
  apply le_of_sq_le_sq _ (by unfold standardGain; positivity)
  rw [ideal_op_sq, standardGain, div_pow, Real.sq_sqrt (by positivity)]
  exact div_le_div_of_nonneg_right (gram_op_le hk hn b hkd hp) (sq_nonneg _)

theorem ideal_shift (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) (b : Bool)
    (hkd : k + d = L) (hp : p < 2 ^ d) :
    Gain (unit k) (rounded f g b k p) (exactTree f g F G b k d p).U (standardGain n k) := by
  have h := ideal_op_le hk hn b hkd hp
  rw [rescale_norm (unit k) _ _ (fun _ => zero_lt_one)] at h
  exact (unit_gain_norm (rounded f g b k p) (exactTree f g F G b k d p).U).2.mono h

theorem Estimate.shift_gain (h : Estimate S t f g F G L) (hk : KeyCond n f g F G)
    (b : Bool) (hkd : k + d = L) (hp : p < 2 ^ d) :
    Gain (unit k) (represented t n b k p) (storedTree S t b k d p).U (shiftBound n (2 ^ (k + 1))) := by
  intro x
  have h₁ := forward (h.inner_gain b hkd hp) (h.near b hkd hp) x
  have h₂ := ideal_shift hk h.size b hkd hp x
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₂ gainCap_pos.le)).trans_eq ?_
  rw [shiftBound, standardGain, show 2 ^ (k + 1) / 2 = 2 ^ k by rw [pow_succ]; omega]
  ring

theorem Estimate.shift_op (h : Estimate S t f g F G L) (hk : KeyCond n f g F G)
    (b : Bool) (hkd : k + d = L) (hp : p < 2 ^ d) :
    opNorm (rescale (unit k) (represented t n b k p) (storedTree S t b k d p).U) ≤
      shiftBound n (2 ^ (k + 1)) := by
  rw [rescale_norm _ _ _ (by intro i; exact zero_lt_one)]
  refine (h.shift_gain hk b hkd hp).le ?_
  have hs := signingScale_pos n
  have hg := gainCap_pos
  unfold shiftBound
  positivity

end
end FalconQ64.Math.FullExpansion.Factor
