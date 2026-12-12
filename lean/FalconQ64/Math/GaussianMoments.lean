import FalconQ64.Math.GaussianNormalizer
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Centered Gaussian moments from symmetric differences of the undifferentiated normalizer. -/

namespace FalconQ64.Math.GaussianTheta
open Set Filter Asymptotics Real
open scoped Topology FourierTransform
noncomputable section

-- the energy `(z − c)²` and the summability of its Gaussian-weighted powers

def energy (c : ℝ) (z : ℤ) := ((z:ℝ)-c)^2

theorem shifted_summable (c u : ℝ) (hu : 0<u) : Summable fun z => Real.exp (-u*energy c z) := by
  have H := (summable_decay (u/2) (by linarith)).mul_left (Real.exp (u*c^2))
  apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _ H
  intro z; rw [←Real.exp_add, Real.exp_le_exp]; unfold energy
  nlinarith [mul_nonneg hu.le (sq_nonneg ((z:ℝ)-2*c))]

theorem poly_summable (c u : ℝ) (hu : 0<u) (k : ℕ) :
    Summable fun z => energy c z^k * Real.exp (-u*energy c z) := by
  let a:=u/2
  have ha : 0<a := by dsimp [a]; linarith
  have H := (shifted_summable c a ha).mul_left ((k.factorial:ℝ)/a^k)
  apply Summable.of_nonneg_of_le (fun z => mul_nonneg (pow_nonneg (sq_nonneg _) _) (Real.exp_pos _).le) _ H
  intro z
  have q0 : 0≤energy c z := sq_nonneg _
  have v := Real.pow_div_factorial_le_exp _ (mul_nonneg ha.le q0) k
  have kpos : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ kpos,mul_pow] at v
  have major : energy c z^k ≤ (k.factorial:ℝ)/a^k * Real.exp (a*energy c z) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos ha k)]; linarith
  apply (mul_le_mul_of_nonneg_right major (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,←Real.exp_add]; congr 2; dsimp [a]; ring

end
end FalconQ64.Math.GaussianTheta

namespace FalconQ64.Math

noncomputable def gaussC2 : ℝ := 1 + 1 / 2 ^ 20
noncomputable def gaussC4 : ℝ := 3 + 1 / 2 ^ 17

/-! Bridges from `gaussWeight`/`gaussNorm` to the `energy` form. -/

theorem gaussWeight_energy (c v : ℝ) (z : ℤ) :
    gaussWeight c v z = Real.exp (-(v ^ 2 / 2) * GaussianTheta.energy c z) := by
  unfold gaussWeight GaussianTheta.energy; congr 1; ring

private theorem abs_pow_le (x : ℝ) (k : ℕ) : |x ^ k| ≤ 1 + (x ^ 2) ^ k := by
  rw [abs_pow]
  rcases le_total |x| 1 with h | h
  · have := pow_le_one₀ (abs_nonneg x) h (n := k)
    have : 0 ≤ (x ^ 2) ^ k := by positivity
    linarith
  · have e : (x ^ 2) ^ k = |x| ^ (2 * k) := by rw [pow_mul, sq_abs]
    rw [e]
    have := pow_le_pow_right₀ h (show k ≤ 2 * k by omega)
    linarith

/-- Every polynomial moment about the center is summable (any center, any `v ≠ 0`). Needed so
that the `tsum`s below are not the junk value `0`. -/
theorem gaussian_moment_summable (c v : ℝ) (hv : v ≠ 0) (k : ℕ) :
    Summable (fun z : ℤ => ((z : ℝ) - c) ^ k * discreteGaussian c v z) := by
  have hu : 0 < v ^ 2 / 2 := by positivity
  have hS := ((GaussianTheta.poly_summable c (v ^ 2 / 2) hu 0).add
    (GaussianTheta.poly_summable c (v ^ 2 / 2) hu k)).div_const (gaussNorm c v)
  refine hS.of_norm_bounded (fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (discreteGaussian_pos hv z)]
  unfold discreteGaussian
  rw [gaussWeight_energy]
  have hb := abs_pow_le ((z : ℝ) - c) k
  have hp : 0 < Real.exp (-(v ^ 2 / 2) * GaussianTheta.energy c z) / gaussNorm c v :=
    div_pos (Real.exp_pos _) (gaussNorm_pos hv)
  have e : (GaussianTheta.energy c z ^ 0 * Real.exp (-(v ^ 2 / 2) * GaussianTheta.energy c z) +
      GaussianTheta.energy c z ^ k * Real.exp (-(v ^ 2 / 2) * GaussianTheta.energy c z)) /
      gaussNorm c v = (1 + (((z : ℝ) - c) ^ 2) ^ k) *
      (Real.exp (-(v ^ 2 / 2) * GaussianTheta.energy c z) / gaussNorm c v) := by
    unfold GaussianTheta.energy; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb hp.le

private noncomputable def tiltMass (c s b : ℝ) (z : ℤ) : ℝ :=
  gaussWeight c (1 / (s*b)) z / gaussNorm c (1/s)

private theorem tilt_sum (c s b : ℝ) :
    ∑' z, tiltMass c s b z = gaussNorm c (1/(s*b)) / gaussNorm c (1/s) := by
  simp only [tiltMass, tsum_div_const, gaussNorm]

private theorem tilt_summable {c s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    Summable (tiltMass c s b) :=
  (gaussWeight_summable (by positivity : (1:ℝ) / (s*b) ≠ 0)).div_const _

private theorem tilt_ratio {c s b : ℝ} (hs : 5/4 ≤ s) (hb : 124/125 ≤ b) :
    (1-deltaTheta)/(1+deltaTheta)*b ≤ ∑' z, tiltMass c s b z ∧
    ∑' z, tiltMass c s b z ≤ (1+deltaTheta)/(1-deltaTheta)*b := by
  have hs0 : 0 < s := by linarith
  have hb0 : 0 < b := by linarith
  have hw : 31/25 ≤ s*b := by
    calc _ = (5/4:ℝ)*(124/125) := by norm_num
         _ ≤ _ := mul_le_mul hs hb (by norm_num) hs0.le
  obtain ⟨l,u⟩ := gaussNorm_bounds_tilt_range c (s*b) hw
  obtain ⟨l0,u0⟩ := gaussNorm_bounds c s hs
  have hp := gaussNorm_pos (c:=c) (by positivity : (1:ℝ)/s ≠ 0)
  have dh : 0 < 1 - deltaTheta := by norm_num [deltaTheta, poissonQ0]
  have dp : 0 < 1 + deltaTheta := by norm_num [deltaTheta, poissonQ0]
  rw [tilt_sum, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · refine (mul_le_mul_of_nonneg_left u0 (by positivity)).trans ((le_of_eq ?_).trans l)
    field_simp
  · refine u.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left l0 (by positivity)))
    field_simp

private theorem tilt_eq_exp {c s b t : ℝ} (hs : 0 < s) (hb : 0 < b) (ht : b^2 * (1-t) = 1)
    (z : ℤ) : tiltMass c s b z = Real.exp (t*((z:ℝ)-c)^2/(2*s^2)) * discreteGaussian c (1/s) z := by
  unfold tiltMass discreteGaussian
  rw [gaussWeight_sigma c (s*b) (mul_pos hs hb), gaussWeight_sigma c s hs,
    ←mul_div_assoc, ←Real.exp_add]
  congr 2
  field_simp
  linear_combination (↑z-c)^2 * ht

private theorem sinh_lower (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have deriv (y : ℝ) : HasDerivAt (fun t => Real.sinh t - t) (Real.cosh y - 1) y := by
    apply HasDerivAt.sub _ (hasDerivAt_id y)
    rw [show Real.sinh = (fun t => (Real.exp t - Real.exp (-t))/2) from funext Real.sinh_eq,
      Real.cosh_eq]
    exact (((Real.hasDerivAt_exp y).sub (hasDerivAt_neg y).exp).div_const 2).congr_deriv (by ring)
  have mono : Monotone (fun t => Real.sinh t - t) :=
    monotone_of_deriv_nonneg (fun y => (deriv y).differentiableAt) (fun y => by
      rw [(deriv y).deriv]
      nlinarith [Real.cosh_pos y, Real.cosh_sq y, sq_nonneg (Real.sinh y)])
  simpa using mono hx

private theorem exp_differences {x : ℝ} (hx : 0 ≤ x) :
    2*x ≤ Real.exp x - Real.exp (-x) ∧
    x^2 ≤ Real.exp x + Real.exp (-x) - 2 := by
  have h := sinh_lower x hx
  have hhalf := pow_le_pow_left₀ (show 0 ≤ x/2 by linarith)
    (sinh_lower (x/2) (by linarith)) 2
  rw [Real.sinh_eq] at h
  have hdouble := Real.cosh_two_mul (x/2)
  rw [show 2*(x/2)=x by ring, Real.cosh_sq, Real.cosh_eq] at hdouble
  exact ⟨by linarith, by linarith⟩

/-- The second and fourth centered moments follow from the two symmetric tilted
normalizers. The dyadic enclosures of their square-root scale factors are checked
by squaring rational endpoints. -/
theorem discrete_gaussian_moment_bounds (c s : ℝ) (hs : 5/4 ≤ s) :
    Summable (fun z : ℤ => ((z : ℝ) - c) ^ 2 * discreteGaussian c (1 / s) z) ∧
    Summable (fun z : ℤ => ((z : ℝ) - c) ^ 4 * discreteGaussian c (1 / s) z) ∧
    ∑' z : ℤ, ((z : ℝ) - c) ^ 2 * discreteGaussian c (1 / s) z ≤ gaussC2 * s ^ 2 ∧
    ∑' z : ℤ, ((z : ℝ) - c) ^ 4 * discreteGaussian c (1 / s) z ≤ gaussC4 * s ^ 4 := by
  let h : ℝ := 1/1024
  let p := Real.sqrt (1024/1023 : ℝ)
  let m := Real.sqrt (1024/1025 : ℝ)
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hm0 : 0 < m := by dsimp [m]; positivity
  have psq : p^2 = 1024/1023 := Real.sq_sqrt (by norm_num)
  have msq : m^2 = 1024/1025 := Real.sq_sqrt (by norm_num)
  have pp : 124/125 ≤ p := by nlinarith
  have mm : 124/125 ≤ m := by nlinarith
  have pu : p ≤ 36911515750814719880 / 2^65 := by nlinarith
  have ml : 36875486932320903303 / 2^65 ≤ m := by nlinarith
  have mu : m ≤ 36875486932320903304 / 2^65 := by nlinarith
  have hs0 : 0 < s := by linarith
  have hv : (1:ℝ)/s ≠ 0 := by positivity
  let G := discreteGaussian c (1/s)
  let P := tiltMass c s p
  let M := tiltMass c s m
  have es (z : ℤ) := tilt_eq_exp (c:=c) hs0 hp0 (t:=h) (by rw [psq]; norm_num [h]) z
  have em (z : ℤ) := tilt_eq_exp (c:=c) hs0 hm0 (t:= -h) (by rw [msq]; norm_num [h]) z
  have term (z : ℤ) :
      h/s^2 * (((z:ℝ)-c)^2 * G z) ≤ P z - M z ∧
      h^2/(4*s^4) * (((z:ℝ)-c)^4 * G z) ≤ P z + M z - 2*G z := by
    let x := h*((z:ℝ)-c)^2/(2*s^2)
    have hx : 0 ≤ x := by dsimp [x, h]; positivity
    have hh := exp_differences hx
    have hG := (discreteGaussian_pos hv (c:=c) z).le
    have ep : P z = Real.exp x * G z := es z
    have en : M z = Real.exp (-x) * G z := by
      simpa [M, G, x, neg_mul, neg_div] using em z
    rw [ep, en]
    constructor
    · calc _ = (2*x)*G z := by dsimp [x]; ring
           _ ≤ _ := (mul_le_mul_of_nonneg_right hh.1 hG).trans_eq (by ring)
    · calc _ = x^2*G z := by dsimp [x]; ring
           _ ≤ _ := (mul_le_mul_of_nonneg_right hh.2 hG).trans_eq (by ring)
  have sg : Summable G := discreteGaussian_summable hv
  have sp : Summable P := tilt_summable hs0 hp0
  have sm : Summable M := tilt_summable hs0 hm0
  have s2 := gaussian_moment_summable c (1/s) hv 2
  have s4 := gaussian_moment_summable c (1/s) hv 4
  refine ⟨s2, s4, ?_⟩
  have h2 := (s2.mul_left (h/s^2)).tsum_le_tsum (fun z => (term z).1) (sp.sub sm)
  have h4 := (s4.mul_left (h^2/(4*s^4))).tsum_le_tsum (fun z => (term z).2)
    ((sp.add sm).sub (sg.mul_left 2))
  rw [tsum_mul_left, sp.tsum_sub sm] at h2
  rw [tsum_mul_left, (sp.add sm).tsum_sub (sg.mul_left 2), sp.tsum_add sm, tsum_mul_left] at h4
  have gmass : ∑' z, G z = 1 := discreteGaussian_tsum hv
  rw [gmass, mul_one] at h4
  obtain ⟨_,fpu⟩ := tilt_ratio (c:=c) hs pp
  obtain ⟨fml,fmu⟩ := tilt_ratio (c:=c) hs mm
  change ∑' z, P z ≤ _ at fpu
  change _ ≤ ∑' z, M z at fml
  change ∑' z, M z ≤ _ at fmu
  norm_num [deltaTheta, poissonQ0] at fpu fml fmu
  have f2 : (∑' z, P z) - (∑' z, M z) ≤ h*gaussC2 := by
    norm_num [h, gaussC2]; linarith
  have f4 : (∑' z, P z) + (∑' z, M z) - 2 ≤ h^2/4*gaussC4 := by
    norm_num [h, gaussC4]; linarith
  constructor
  · apply le_of_mul_le_mul_left (a:=h/s^2) _ (by dsimp [h]; positivity)
    exact h2.trans (f2.trans_eq (by field_simp))
  · apply le_of_mul_le_mul_left (a:=h^2/(4*s^4)) _ (by dsimp [h]; positivity)
    exact h4.trans (f4.trans_eq (by field_simp))

/-- Lemma `lem:gaussian-moments` under domination (used for the tilted distributions of Theorem `thm:adaptive-moment`,
`gaussian.tex` §`sec:adaptive-proof`): if `0 ≤ H ≤ K·G_{σ,c}` pointwise then the two moments of `H` about `c` are at
most `K C₂ σ²` and `K C₄ σ⁴`. (`H` need not be normalised; `K ≥ 0` follows.) -/
theorem dominated_moment_bounds (c σ K : ℝ) (H : ℤ → ℝ) (hσ : 5 / 4 ≤ σ)
    (hH0 : ∀ z, 0 ≤ H z) (hdom : ∀ z, H z ≤ K * discreteGaussian c (1 / σ) z) :
    Summable (fun z : ℤ => ((z : ℝ) - c) ^ 2 * H z) ∧
    Summable (fun z : ℤ => ((z : ℝ) - c) ^ 4 * H z) ∧
    ∑' z : ℤ, ((z : ℝ) - c) ^ 2 * H z ≤ K * gaussC2 * σ ^ 2 ∧
    ∑' z : ℤ, ((z : ℝ) - c) ^ 4 * H z ≤ K * gaussC4 * σ ^ 4 := by
  have hσ0 : 0 < σ := by linarith
  have hv : (1 / σ) ≠ 0 := by positivity
  have hK : 0 ≤ K := by
    have h := (hH0 0).trans (hdom 0)
    exact (mul_nonneg_iff_of_pos_right (discreteGaussian_pos hv 0)).mp h
  obtain ⟨s2, s4, h2, h4⟩ := discrete_gaussian_moment_bounds c σ hσ
  have b2 : ∀ z : ℤ, ((z : ℝ) - c) ^ 2 * H z ≤ K * (((z : ℝ) - c) ^ 2 * discreteGaussian c (1 / σ) z) :=
    fun z => (mul_le_mul_of_nonneg_left (hdom z) (by positivity)).trans_eq (by ring)
  have b4 : ∀ z : ℤ, ((z : ℝ) - c) ^ 4 * H z ≤ K * (((z : ℝ) - c) ^ 4 * discreteGaussian c (1 / σ) z) :=
    fun z => (mul_le_mul_of_nonneg_left (hdom z) (by positivity)).trans_eq (by ring)
  have t2 : Summable (fun z : ℤ => ((z : ℝ) - c) ^ 2 * H z) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (by positivity) (hH0 z)) b2 (s2.mul_left K)
  have t4 : Summable (fun z : ℤ => ((z : ℝ) - c) ^ 4 * H z) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (by positivity) (hH0 z)) b4 (s4.mul_left K)
  refine ⟨t2, t4, ?_, ?_⟩
  · calc ∑' z : ℤ, ((z : ℝ) - c) ^ 2 * H z
        ≤ ∑' z : ℤ, K * (((z : ℝ) - c) ^ 2 * discreteGaussian c (1 / σ) z) :=
          t2.tsum_le_tsum b2 (s2.mul_left K)
      _ = K * ∑' z : ℤ, ((z : ℝ) - c) ^ 2 * discreteGaussian c (1 / σ) z := tsum_mul_left
      _ ≤ K * (gaussC2 * σ ^ 2) := mul_le_mul_of_nonneg_left h2 hK
      _ = K * gaussC2 * σ ^ 2 := by ring
  · calc ∑' z : ℤ, ((z : ℝ) - c) ^ 4 * H z
        ≤ ∑' z : ℤ, K * (((z : ℝ) - c) ^ 4 * discreteGaussian c (1 / σ) z) :=
          t4.tsum_le_tsum b4 (s4.mul_left K)
      _ = K * ∑' z : ℤ, ((z : ℝ) - c) ^ 4 * discreteGaussian c (1 / σ) z := tsum_mul_left
      _ ≤ K * (gaussC4 * σ ^ 4) := mul_le_mul_of_nonneg_left h4 hK
      _ = K * gaussC4 * σ ^ 4 := by ring

end FalconQ64.Math
