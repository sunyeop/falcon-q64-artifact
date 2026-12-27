/-
One-step comparison for Theorem 4. The center shift is unrestricted. The
variance estimate is uniform for tilts between zero and γ+1, while the two
outer tilts are used solely to justify differentiation under the sum.
-/
import FalconQ64.Math.FullGaussianMoments
import FalconQ64.Math.FullGaussianTilt

set_option autoImplicit false

namespace FalconQ64.Math.FullGaussian

open FalconQ64.Math.Adaptive
noncomputable section

def k (γ : ℝ) : ℝ := γ * (γ + 1) / 2

/-- Allowance for the width-ratio error multiplied by the order. -/
private def u : ℝ := 1 / 2 ^ 20

private theorem curvature_bound (R Δ d ε : ℝ)
    (hr : |R-1| ≤ ε) (he : ε ≤ u) (hd : 1-u ≤ d) :
    1003 / 1000 * ((R*Δ / (d*Real.sqrt d))^2 + 2*((R-1) / (2*d))^2) ≤
      C * (Δ^2 + ε^2/2) := by
  have hu : 0 < 1-u := by norm_num [u]
  have hd0 := hu.trans_le hd
  have hr' := abs_le.mp (hr.trans he)
  have hr2 : R^2 ≤ (1+u)^2 := by nlinarith [show 0 < u by norm_num [u]]
  have hd3 := pow_le_pow_left₀ hu.le hd 3
  have hd2 := pow_le_pow_left₀ hu.le hd 2
  have h1 : 1003 / 1000 * R^2 / d^3 ≤ C := by
    rw [div_le_iff₀ (by positivity : 0 < d^3)]
    norm_num [u,C] at hd3 hr2 ⊢
    linarith
  have h2 : 1003 / 1000 / d^2 ≤ C := by
    rw [div_le_iff₀ (by positivity : 0 < d^2)]
    norm_num [u,C] at hd2 ⊢
    linarith
  have hr2' : (R-1)^2 ≤ ε^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr _
  calc
    _ = 1003 / 1000 * R^2 / d^3 * Δ^2 + 1003 / 1000 / d^2 * ((R-1)^2/2) := by
      rw [div_pow, mul_pow d, Real.sq_sqrt hd0.le]
      ring
    _ ≤ C * Δ^2 + C * (ε^2/2) := add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
      (mul_le_mul h2 (div_le_div_of_nonneg_right hr2' (by norm_num)) (by positivity) C_pos.le)
    _ = _ := by ring

private theorem standardized_log (c c₀ t s v : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hd : 0 < mixD t s v) :
    let R := t^2 / s^2
    let Δ := (c-c₀) / t
    let d := mixD t s v
    let a := R * Δ / (d * Real.sqrt d)
    let b := (R-1) / (2*d)
    ∃ r : ℝ, ∀ z : ℤ,
      logRatio (discreteGaussian c (1/t)) (discreteGaussian c₀ (1/s)) z - r =
        quadratic a b (nu (mixCenter c c₀ t s v) (t / Real.sqrt d) z) - b := by
  intro R Δ d a b
  let y := mixCenter c c₀ t s v
  refine ⟨(-((1 / t)^2 * (y-c)^2) / 2 + (1 / s)^2 * (y-c₀)^2 / 2) -
    Real.log (gaussNorm c (1/t)) + Real.log (gaussNorm c₀ (1/s)) + b, ?_⟩
  intro z
  have hq := log_ratio_quadratic c c₀ t s v ht.ne' hs.ne' hd.ne' z
  have hd0 : 0 < d := hd
  have lin : a * nu y (t / Real.sqrt d) z = R*Δ / (d*t) * ((z:ℝ)-y) := by
    dsimp only [a, nu]
    field_simp
  have sq : b * nu y (t / Real.sqrt d) z ^ 2 = (R-1)/(2*t^2) * ((z:ℝ)-y)^2 := by
    dsimp only [b, nu]
    rw [div_pow, div_pow, Real.sq_sqrt hd0.le]
    field_simp
  unfold logRatio quadratic
  rw [log_discreteGaussian _ _ (by positivity), log_discreteGaussian _ _ (by positivity),
    lin, sq]
  dsimp only [R, Δ, d, y]
  linarith only [hq]

private theorem variance_at_tilt (c c₀ t s v ε : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hr : |t^2/s^2-1| ≤ ε) (he : ε ≤ u)
    (hd : 1-u ≤ mixD t s v) (hwide : 63/50 ≤ t / Real.sqrt (mixD t s v)) :
    let q := discreteGaussian c (1/t)
    let p := discreteGaussian c₀ (1/s)
    (∑' i, logRatio q p i ^ 2 * tiltedDensity q p v i) -
      (∑' i, logRatio q p i * tiltedDensity q p v i) ^ 2 ≤
        C * (((c-c₀)/t)^2 + ε^2/2) := by
  intro q p
  let d := mixD t s v
  let y := mixCenter c c₀ t s v
  let w := t / Real.sqrt d
  let R := t^2/s^2
  let Δ := (c-c₀)/t
  let a := R*Δ/(d*Real.sqrt d)
  let b := (R-1)/(2*d)
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num [u]) hd
  have hw0 : 0 < w := by dsimp [w]; positivity
  have hwv : (1:ℝ)/w ≠ 0 := by positivity
  have T (z : ℤ) : tiltedDensity q p v z = discreteGaussian y (1/w) z := by
    dsimp only [w]
    rw [one_div_div]
    exact (discreteGaussian_mix c c₀ t s v ht hs hd0).2 z
  obtain ⟨r,hshift⟩ := standardized_log c c₀ t s v ht hs hd0
  have hshift' (z : ℤ) : logRatio q p z - r = quadratic a b (nu y w z) - b := hshift z
  obtain ⟨hsm,hupper⟩ := centered_square y w a b hwide
  have hsm' : Summable (fun i => (logRatio q p i - r)^2 * discreteGaussian y (1/w) i) := by
    simp_rw [hshift']
    exact hsm
  have hvar := (variance_le_of_centered (discreteGaussian y (1/w)) (logRatio q p)
    (fun z => (discreteGaussian_pos hwv z).le) (discreteGaussian_summable hwv)
    (discreteGaussian_tsum hwv) r hsm').2.2
  simp_rw [T]
  refine hvar.trans ?_
  simp_rw [hshift']
  exact hupper.trans (curvature_bound R Δ d ε hr he hd)

/-- The one-draw likelihood estimate on ℤ at order γ+1. It is uniform
in both centers and has no support or omitted-tail premise. -/
theorem single_draw (γ ε c c₀ t s : ℝ) (hγ : 1 < γ)
    (ht : 127/100 ≤ t) (hs : 0 < s) (hr : |t^2/s^2 - 1| ≤ ε)
    (he : γ * ε ≤ 1 / 2 ^ 20) :
    let q := discreteGaussian c (1/t)
    let p := discreteGaussian c₀ (1/s)
    Summable (tiltedMass q p (γ+1)) ∧
    ∑' i, tiltedMass q p (γ+1) i ≤ Real.exp (k γ * (C * (((c-c₀)/t)^2 + ε^2/2))) := by
  intro q p
  have ht0 : 0 < t := by linarith
  have ht' : (1:ℝ)/t ≠ 0 := by positivity
  have hs' : (1:ℝ)/s ≠ 0 := by positivity
  have he0 := (abs_nonneg _).trans hr
  have he1 : ε ≤ u := le_trans (le_mul_of_one_le_left he0 hγ.le) he
  have outer (v : ℝ) (hv : |v-1| ≤ 3 * γ) : Summable (tiltedMass q p v) := by
    have hprod : |(v-1) * (t^2/s^2-1)| ≤ 3 * γ * ε := by
      rw [abs_mul]
      exact mul_le_mul hv hr (abs_nonneg _) (by linarith)
    have hd : 0 < mixD t s v := by
      unfold mixD
      linarith [(abs_le.mp hprod).2]
    exact (discreteGaussian_mix c c₀ t s v ht0 hs hd).1
  have hk : k γ = (γ+1) * (γ+1-1) / 2 := by unfold k; ring
  rw [hk]
  apply tilt_three_point q p (fun i => discreteGaussian_pos ht' i)
    (fun i => discreteGaussian_pos hs' i) (discreteGaussian_tsum ht') (discreteGaussian_tsum hs')
    (by linarith) (outer _ (by rw [abs_le]; constructor <;> linarith))
    (outer _ (by rw [abs_le]; constructor <;> linarith))
  intro v hv hv'
  obtain ⟨hl,hu⟩ := mixD_bounds t s v (γ+1) ε hr hv.le hv'.le
  rw [add_sub_cancel_right, max_eq_right hγ.le] at hl hu
  have hd : 1-u ≤ mixD t s v := by unfold u; linarith
  have hd0 : 0 < mixD t s v := lt_of_lt_of_le (by norm_num [u]) hd
  have hw : 63/50 ≤ t / Real.sqrt (mixD t s v) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hd0)]
    have hu' : Real.sqrt (mixD t s v) ≤ 127 / 126 := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by norm_num, by linarith⟩
    linarith
  exact variance_at_tilt c c₀ t s v ε ht0 hs hr he1 hd hw

end

end FalconQ64.Math.FullGaussian
