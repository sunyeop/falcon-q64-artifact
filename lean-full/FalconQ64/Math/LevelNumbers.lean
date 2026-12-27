import FalconQ64.Math.LevelInput
import FalconQ64.Math.LevelWeights

/-! Rational upper bounds for the three tree perturbations. -/

namespace FalconQ64.Math.Sensitivity

/-- Maximum Euclidean log error added when rounding one level of N slots: each pair adds at
most `7u` (the halved arithmetic child `u/31`, the harmonic child `13u/2 + u/32`). -/
noncomputable def levelLogRound (N : ℕ) : ℝ :=
  7 * (1 / 2^64) * Real.sqrt ((N/2 : ℕ) : ℝ)

set_option exponentiation.threshold 1000 in
/-- Four copies of the single-tree perturbation meet the certificate's `J_inner` bounds
`2^-99` / `2^-96`. -/
theorem level_inner_le (n : ℕ) (hn : n = 512 ∨ n = 1024) (compact : Bool) (eta bLog beta : ℝ)
    (h0 : 0 ≤ eta) (hb0 : 0 ≤ bLog) (hbeta0 : 0 ≤ beta)
    (heta : eta ≤ if n = 512 then (2 : ℝ) ^ (-(5204 : ℝ) / 100) else (2 : ℝ) ^ (-(5088 : ℝ) / 100))
    (hb : bLog ≤ if n = 512 then (2 : ℝ) ^ (-(5248 : ℝ) / 100) else (2 : ℝ) ^ (-(5129 : ℝ) / 100))
    (hbeta : beta ≤ levelLogRound (n / 2)) :
    let L := Nat.log2 (n/2)
    4 * (Real.sqrt ((L:ℝ) * (Real.exp (2*eta/(1-eta)) * (bLog + L*beta)^2 / 2)) +
      Real.sqrt ((169 * (2:ℝ)^(-(128:ℤ))) * nodeWeightBound (n/2)) +
      Real.sqrt ((eParallel compact^2 + (2:ℝ)^(-(128:ℤ))/4) * nodeWeightBound (n/2)))^2 ≤
        if n = 512 then (2:ℝ)^(-(99:ℤ)) else (2:ℝ)^(-(96:ℤ)) := by
  dsimp only
  have he : eta ≤ 1 / 2^50 := by
    rcases hn with rfl | rfl
    · rw [ite_eq_left rfl] at heta
      exact heta.trans (rpow_le_inv_pow 5204 50 (by norm_num))
    · rw [ite_eq_right (by decide : (1024:ℕ) ≠ 512)] at heta
      exact heta.trans (rpow_le_inv_pow 5088 50 (by norm_num))
  have he1 : 0 < 1 - eta := by linarith
  have hx0 : 0 ≤ 2*eta/(1-eta) := by positivity
  have hx : 2*eta/(1-eta) ≤ 1/2000 := by rw [div_le_iff₀ he1]; linarith
  have hexp : Real.exp (2*eta/(1-eta)) ≤ 1001/1000 := by
    linarith [exp_le_one_add_two hx0 (by linarith : 2*eta/(1-eta) ≤ 1)]
  have hpar : eParallel compact^2 ≤ 9/2 / 2^128 := by
    unfold eParallel
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    cases compact <;> norm_num
  have close : ∀ (N k : ℕ) (b h A B C tgt : ℝ),
      bLog ≤ b → beta ≤ h → 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ nodeWeightBound N →
      (k:ℝ)*(1001/1000 * (b + k*h)^2/2) ≤ A^2 →
      (169*(2:ℝ)^(-(128:ℤ))) * nodeWeightBound N ≤ B^2 →
      (9/2/2^128 + (2:ℝ)^(-(128:ℤ))/4) * nodeWeightBound N ≤ C^2 →
      4*(A+B+C)^2 ≤ tgt →
      4 * (Real.sqrt ((k:ℝ) * (Real.exp (2*eta/(1-eta)) * (bLog+k*beta)^2/2)) +
        Real.sqrt ((169 * (2:ℝ)^(-(128:ℤ))) * nodeWeightBound N) +
        Real.sqrt ((eParallel compact^2 + (2:ℝ)^(-(128:ℤ))/4) * nodeWeightBound N))^2 ≤ tgt := by
    intro N k b h A B C tgt hbb hβ hA hB hC hW h1 h2 h3 ht
    apply le_trans ?_ ht
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    apply add_le_add (add_le_add _ ((Real.sqrt_le_left hB).2 h2))
    · exact (Real.sqrt_le_left hC).2 ((mul_le_mul_of_nonneg_right (add_le_add hpar (le_refl _)) hW).trans h3)
    · apply (Real.sqrt_le_left hA).2
      apply le_trans ?_ h1
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul hexp _ (sq_nonneg _) (by norm_num)
      exact pow_le_pow_left₀ (by positivity) (add_le_add hbb (mul_le_mul_of_nonneg_left hβ (by positivity))) 2
  rcases hn with rfl | rfl
  · simp only [ite_true] at hb ⊢
    have hbb : bLog ≤ 3120/2^64 := by
      apply hb.trans
      apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : -(5248:ℝ)/100 ≤ -262/5)).trans
      rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0:ℝ) ≤ 3120/2^64)
        (by norm_num : (5:ℕ) ≠ 0), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        show -(262:ℝ)/5 * ((5:ℕ):ℝ) = -262 by norm_num, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have hs : Real.sqrt (((512/2/2:ℕ):ℝ)) ≤ 12 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have hβ : beta ≤ 84/2^64 := hbeta.trans (by unfold levelLogRound; linarith)
    rw [show Nat.log2 (512/2) = 8 by decide]
    exact close _ 8 _ _ (7600/2^64) (3220/2^64) (550/2^64) _ hbb hβ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [nodeWeightBound])
      (by norm_num) (by norm_num [nodeWeightBound]) (by norm_num [nodeWeightBound]) (by norm_num)
  · simp only [show (1024:ℕ) ≠ 512 by decide, ite_false] at hb ⊢
    have hbb := hb.trans (rpow_le_inv_pow 5129 51 (by norm_num))
    have hs : Real.sqrt (((1024/2/2:ℕ):ℝ)) ≤ 16 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have hβ : beta ≤ 112/2^64 := hbeta.trans (by unfold levelLogRound; linarith)
    rw [show Nat.log2 (1024/2) = 9 by decide]
    exact close _ 9 _ _ (19530/2^64) (6440/2^64) (1100/2^64) _ hbb hβ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [nodeWeightBound])
      (by norm_num) (by norm_num [nodeWeightBound]) (by norm_num [nodeWeightBound]) (by norm_num)

end FalconQ64.Math.Sensitivity
