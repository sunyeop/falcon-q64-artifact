import FalconQ64.Math.BoundedAdaptiveConsts

namespace FalconQ64.Math.Adaptive

open FalconQ64.Spec.PathDist

/-- Conditional likelihood moment using the local standard deviations before any quadratic relaxation. -/
theorem prefix_moment_bounded (k : Consts) (X : PrefixData) (h : List ℤ)
    (hγ : 1 < k.γ) (_hτ0 : 0 ≤ k.τ) (hτ1 : k.τ < 1)
    (hK : Real.exp (k.γ * k.ℓ) / (1 - k.τ) ≤ k.K) (hD : 0 < k.D)
    (htail : Real.exp (-k.tStar) ≤ ∑ z ∈ X.S h, X.pKernel h z)
    (hw : ∀ z ∈ X.S h, Real.exp (-k.ℓ) ≤ X.w h z ∧ X.w h z ≤ 1)
    (hs : 0 < X.s h) (hR : |X.R h - 1| ≤ k.ε)
    (hsigma : ∀ v : ℝ, 0 ≤ v → v ≤ k.γ → 5 / 4 ≤ X.t h / Real.sqrt (mixD (X.t h) (X.s h) v))
    (htilt : ∀ v : ℝ, 0 ≤ v → v ≤ k.γ → 1 - k.τ ≤ ∑ z ∈ X.S h, X.mixGauss h v z) :
    ∑ z ∈ X.S h, X.vKernel h z ^ k.γ * X.pKernel h z ^ (1 - k.γ) ≤
      Real.exp (k.γ * (k.γ - 1) / 2 * ((k.boundedP * |X.Δ h| + k.boundedQ)^2) + (k.γ - 1) * k.tStar) := by
  apply prefix_moment_of_curvature k X h hγ _ htail hw hs hsigma
  intro v hv0 hvγ
  apply prefix_var_sharp k X h v hv0.le hvγ.le hτ1 hK hD _ hw hs hR
    (hsigma v hv0.le hvγ.le) _ (htilt v hv0.le hvγ.le)
  · by_contra! he
    rw [he, Finset.sum_empty] at htail
    linarith [Real.exp_pos (-k.tStar)]
  · exact lt_of_lt_of_le (by norm_num) (t_ge_of_sigma X h hγ hsigma)

end FalconQ64.Math.Adaptive
