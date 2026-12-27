import FalconQ64.Math.AdaptiveComparison

namespace FalconQ64.Math.Adaptive

/-- Conditional second moment of the residual measured from the implemented center.
Domination controls its centered part, and the displacement of the tilted Gaussian
controls the shift. All quantities are evaluated at the same sampling prefix. -/
theorem bounded_residual_second (k : Consts) (X : PrefixData) (h : List ℤ) {U : ℝ}
    (hγ : 1 < k.γ) (hτ1 : k.τ < 1)
    (hK : Real.exp (k.γ * k.ℓ) / (1 - k.τ) ≤ k.K) (hD : 0 < k.D)
    (hSne : (X.S h).Nonempty)
    (hw : ∀ z ∈ X.S h, Real.exp (-k.ℓ) ≤ X.w h z ∧ X.w h z ≤ 1)
    (hs : 0 < X.s h) (hR : |X.R h - 1| ≤ k.ε) (ht : 0 < X.t h)
    (hsigma : 5 / 4 ≤ X.t h / Real.sqrt (mixD (X.t h) (X.s h) k.γ))
    (htilt : 1 - k.τ ≤ ∑ z ∈ X.S h, X.mixGauss h k.γ z)
    (hΔ : |X.Δ h| ≤ Real.sqrt U) :
    ∑ z ∈ X.S h, ((X.vKernel h z ^ k.γ * X.pKernel h z ^ (1 - k.γ)) /
      (∑ y ∈ X.S h, X.vKernel h y ^ k.γ * X.pKernel h y ^ (1 - k.γ))) * X.x h z ^ 2 ≤
      (Real.sqrt (k.K * gaussC2 / k.D) +
        (k.γ - 1) * (1 + k.ε) * Real.sqrt U / k.D) ^ 2 := by
  classical
  let d := mixD (X.t h) (X.s h) k.γ
  let c := mixCenter (X.c h) (X.c0 h) (X.t h) (X.s h) k.γ
  let σ := X.t h / Real.sqrt d
  let mass := fun z => X.vKernel h z ^ k.γ * X.pKernel h z ^ (1 - k.γ)
  let T := fun z => mass z / ∑ y ∈ X.S h, mass y
  have hmass (z) (hz : z ∈ X.S h) : 0 < mass z :=
    mul_pos (Real.rpow_pos_of_pos (vKernel_pos X h ht hSne
      (fun y hy => (Real.exp_pos _).trans_le (hw y hy).1) z hz) _)
      (Real.rpow_pos_of_pos (discreteGaussian_pos (one_div_ne_zero hs.ne') z) _)
  have hmassSum := Finset.sum_pos hmass hSne
  have hT (z) (hz : z ∈ X.S h) : 0 ≤ T z := (div_pos (hmass z hz) hmassSum).le
  have hT1 : ∑ z ∈ X.S h, T z = 1 := by
    simp only [T, ← Finset.sum_div, div_self hmassSum.ne']
  have hdD : k.D ≤ d := D_le_mixD k _ _ _ hR (by linarith) le_rfl
  have hd := hD.trans_le hdD
  have hK0 : 0 ≤ k.K := (div_nonneg (Real.exp_pos _).le (by linarith)).trans hK
  let H := fun z => if z ∈ X.S h then T z else 0
  have hH0 (z) : 0 ≤ H z := by simp only [H]; split <;> simp_all
  have hdom (z) : H z ≤ k.K * discreteGaussian c (1 / σ) z := by
    have hiw : 1 / σ = mixIsigma (X.t h) (X.s h) k.γ := by
      simp [σ, d, mixIsigma, div_div_eq_mul_div]
    rw [hiw]; by_cases hz : z ∈ X.S h
    · simpa [H, hz, T, mass, c, PrefixData.mixGauss] using
        tilt_dom k X h k.γ (by linarith) le_rfl hτ1 hK hD hSne hw hs hR ht htilt z hz
    · simpa [H, hz] using mul_nonneg hK0 (discreteGaussian_nonneg' c _ z)
  have hm := (dominated_moment_bounds c σ k.K H hsigma hH0 hdom).2.2.1
  rw [tsum_eq_sum (s := X.S h) (fun z hz => by simp [H, hz])] at hm
  have hm' : ∑ z ∈ X.S h, T z * ((z : ℝ) - c) ^ 2 ≤ k.K * gaussC2 * σ ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z hz => ?_)) hm
    simp [H, hz, mul_comm]
  let shift := (c - X.c h) / X.t h
  have hshift : shift = (k.γ - 1) * X.R h * X.Δ h / d := by
    dsimp [shift, c, mixCenter, d, PrefixData.Δ, PrefixData.R]
    ring
  have hR0 : 0 ≤ X.R h := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hRle : X.R h ≤ 1 + k.ε := by linarith [(abs_le.mp hR).2]
  have hshiftle : |shift| ≤ (k.γ - 1) * (1 + k.ε) * Real.sqrt U / k.D := by
    rw [hshift, abs_div, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ k.γ - 1),
      abs_of_nonneg hR0, abs_of_pos hd]
    exact div_le_div₀ (mul_nonneg (mul_nonneg (by linarith) (hR0.trans hRle)) (Real.sqrt_nonneg _))
      (mul_le_mul (mul_le_mul_of_nonneg_left hRle (by linarith)) hΔ (abs_nonneg _)
        (mul_nonneg (by linarith) (hR0.trans hRle))) hD hdD
  let y := fun z : ℤ => ((z : ℝ) - c) / X.t h
  have hy : ∑ z ∈ X.S h, T z * y z ^ 2 ≤ (Real.sqrt (k.K * gaussC2 / k.D)) ^ 2 := by
    have hC0 : 0 ≤ k.K * gaussC2 := mul_nonneg hK0 (by norm_num [gaussC2])
    rw [Real.sq_sqrt (div_nonneg hC0 hD.le)]
    calc
      _ = (∑ z ∈ X.S h, T z * ((z : ℝ) - c) ^ 2) / (X.t h) ^ 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun z _ => by dsimp [y]; ring
      _ ≤ k.K * gaussC2 * σ ^ 2 / (X.t h) ^ 2 :=
        div_le_div_of_nonneg_right hm' (sq_nonneg _)
      _ = k.K * gaussC2 / d := by
        dsimp [σ]; rw [div_pow, Real.sq_sqrt hd.le]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hC0 hD hdD
  have hz : ∑ z ∈ X.S h, T z * shift ^ 2 ≤
      ((k.γ - 1) * (1 + k.ε) * Real.sqrt U / k.D) ^ 2 := by
    rw [← Finset.sum_mul, hT1, one_mul, ← sq_abs shift]
    exact pow_le_pow_left₀ (abs_nonneg _) hshiftle 2
  have hadd (z : ℤ) : X.x h z = y z + shift := by
    dsimp [PrefixData.x, y, shift]; ring
  change ∑ z ∈ X.S h, T z * X.x h z ^ 2 ≤ _
  simp_rw [hadd]
  exact weighted_add_sq_le (X.S h) T y (fun _ => shift) hT
    (Real.sqrt_nonneg _) ((abs_nonneg _).trans hshiftle) hy hz

end FalconQ64.Math.Adaptive
