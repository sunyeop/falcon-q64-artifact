/-
Poisson-summation bounds of the discrete Gaussian
normaliser.

Paper:
* `gaussian.tex` (proof of Lemma `lem:gaussian-moments`): `Z_σ(c) = √(2π)σ Θ(c,σ)`,
  `Θ = 1 + 2Σ_{k≥1} e^{-Ak²}cos(2πkc)`, `A = 2π²σ² > 30`, `|Θ - 1| ≤ 2t/(1-t)`, `t = 2^-43`.
  Hence `(1 - δ_θ)√(2π)σ ≤ Z_σ(c) ≤ (1 + δ_θ)√(2π)σ`, `δ_θ = 2·2^-43/(1 - 2^-43)`.
* `composition.tex`: `Z_* = √(2π)(1 - δ_θ)` and `v Z(v) ≥ Z_*`, where `Z(v)` normalizes the
  Gaussian with reciprocal standard deviation `v`.
The normaliser is `gaussNorm c v = Σ_z exp(-v²(z-c)²/2)` (`Math/DiscreteGaussian.lean`),
so `Z_σ(c) = gaussNorm c (1/σ)` and `Z(v) = gaussNorm c v`.

No Rust function (pure math). Python counterpart:
`checks/kernels/transfer.py::bounded_comparison` (`z0 = √(2π)(1 - 2/(2^43 - 1))`). The leak form
`gaussNorm_bounds_of_leak` below uses `leak = e^{-2π²σ²}`, `theta = 2 leak/(1-leak)`.

The Poisson-summation bounds are proved for `GateDensity.normalizer` (pure Mathlib); the bounds
for `gaussNorm` follow through `normalizer_eq_gaussNorm`.
-/
import FalconQ64.Math.DiscreteGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace FalconQ64.Math.GaussianTheta
open Set Filter Asymptotics Real
open scoped Topology FourierTransform
noncomputable section

/-- Unnormalized mass in the isigma parametrization. -/
def lattice (a c : ℝ) := ∑' z : ℤ, Real.exp (-Real.pi*a*((z:ℝ)-c)^2)
def theta (A c : ℝ) := ∑' z : ℤ, Real.exp (-A*(z:ℝ)^2) * Real.cos (2*Real.pi*z*c)

private theorem rapid (u : ℝ) (h : 0<u) :
    (fun x : ℝ => Complex.exp (-(u:ℂ)*(x:ℂ)^2)) =O[cocompact ℝ] (fun x : ℝ => |x|^(-(2:ℝ))) :=
  (isLittleO_exp_neg_mul_sq_cocompact (by simpa using h) _).isBigO

theorem summable_decay (u : ℝ) (h : 0<u) : Summable fun z : ℤ => Real.exp (-u*(z:ℝ)^2) := by
  have a := summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
              ((rapid u h).comp_tendsto Int.tendsto_coe_cofinite)
  apply a.norm.congr
  intro z; simp [Complex.norm_exp,pow_two,Complex.mul_re]

/-- Shifted Poisson formula for arbitrary real center, retaining the phase of
each Fourier mode. -/
theorem shifted (a c : ℝ) (ha : 0<a) :
    lattice a c=1/Real.sqrt a * theta (Real.pi/a) c := by
  let f : ℝ → ℂ := fun x => Complex.exp (-(Real.pi:ℂ)*a*(x:ℂ)^2)
  have hF : 𝓕 f = fun x : ℝ => (1 /(Real.sqrt a:ℂ))*Complex.exp (-(Real.pi:ℂ)/a*(x:ℂ)^2) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le]; push_cast; exact fourier_gaussian_pi (b:=(a:ℂ)) ha
  have freq := div_pos Real.pi_pos ha
  have fbd : f =O[cocompact ℝ] (fun x : ℝ => |x|^(-(2:ℝ))) := by
    simpa [f,neg_mul] using rapid (Real.pi*a) (mul_pos Real.pi_pos ha)
  have gbd : 𝓕 f =O[cocompact ℝ] (fun x : ℝ => |x|^(-(2:ℝ))) := by
    rw [hF]; simpa [neg_div] using (rapid (Real.pi/a) freq).const_mul_left (1/(Real.sqrt a:ℂ))
  have eqn := Real.tsum_eq_tsum_fourier_of_rpow_decay (show Continuous f by fun_prop) one_lt_two fbd gbd (-c)
  rw [hF] at eqn
  let g := fun n : ℤ => ((Real.exp (-(Real.pi/a)*(n:ℝ)^2):ℝ):ℂ) *
      Complex.exp (((-(2*Real.pi*n*c):ℝ):ℂ)*Complex.I)
  have gs : Summable g := (summable_decay _ freq).of_norm_bounded (by
    intro n; simp [g,Complex.norm_exp,pow_two,Complex.mul_re])
  have left (n : ℤ) : f (-c+n)=(Real.exp (-Real.pi*a*((n:ℝ)-c)^2):ℝ) := by
    simp [f,Complex.ofReal_exp]; congr 1; ring
  have right (n : ℤ) : 1/(Real.sqrt a:ℂ)*Complex.exp (-(Real.pi:ℂ)/a*(n:ℂ)^2)*
      fourier n ((-c:ℝ):UnitAddCircle) = 1/(Real.sqrt a:ℂ)*g n := by
    rw [fourier_coe_apply]; simp [g,Complex.ofReal_exp]; ring_nf
  change (∑' n : ℤ, f (-c+n))=(∑' n : ℤ, (1/(Real.sqrt a:ℂ)*Complex.exp (-(Real.pi:ℂ)/a*(n:ℂ)^2))*fourier n ((-c:ℝ):UnitAddCircle)) at eqn
  simp_rw [left,right] at eqn
  rw [←Complex.ofReal_tsum,tsum_mul_left] at eqn
  have rr := congrArg Complex.re eqn
  change lattice a c = _ at rr
  rw [show (1/(Real.sqrt a:ℂ))= ((1/Real.sqrt a:ℝ):ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul,Complex.re_tsum gs] at rr
  simpa only [g,theta,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,Real.cos_neg] using rr

end
end FalconQ64.Math.GaussianTheta

/-! ### Poisson-summation bounds of the normaliser (pure Mathlib) -/

namespace FalconQ64.Math.GateDensity
open Finset
noncomputable section
set_option linter.unusedSimpArgs false

-- `q = 2^-43` and `dq = δ_θ` (named so as not to clash with `Spec.H`)

def q : ℝ := 1/2^43
def dq : ℝ := 2*q/(1-q)
def unitScale : ℝ := Real.sqrt (2*Real.pi)
def weight (s c : ℝ) (z : ℤ) := Real.exp (-((z:ℝ)-c)^2/(2*s^2))
def normalizer (s c : ℝ) := ∑' z : ℤ, weight s c z

private theorem mode {A h : ℝ} (A0 : 0<A) (scale : Real.exp (-A)≤h) (i : ℕ) :
    Real.exp (-A*((i:ℝ)+1)^2)≤h^(i+1) := by
  have p := Nat.cast_nonneg (α:=ℝ) i
  calc
    _ ≤ Real.exp (-A*((i:ℝ)+1)) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg A0.le (mul_nonneg p (by linarith : 0≤(i:ℝ)+1))])
    _ = (Real.exp (-A))^(i+1) := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le scale _

theorem fourier_tail (A c h : ℝ) (A0 : 0<A) (scale : Real.exp (-A)≤h) (h1 : h<1) :
    |GaussianTheta.theta A c-1|≤2*h/(1-h) := by
  let f (n : ℤ) := Real.exp (-A*(n:ℝ)^2)*Real.cos (2*Real.pi*n*c)
  have h0 := (Real.exp_pos _).le.trans scale
  have envelope (n : ℤ) : ‖f n‖≤Real.exp (-A*(n:ℝ)^2) := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq (mul_one _)
  have hf : Summable f := (GaussianTheta.summable_decay A A0).of_norm_bounded envelope
  have sp : Summable (fun n : ℕ => f n) := hf.comp_injective (by intro a b he; exact_mod_cast he)
  have sn : Summable (fun n : ℕ => f (-(n+1))) := hf.comp_injective (by intro a b he; simpa using he)
  have sp2 : Summable (fun n : ℕ => f ((n:ℤ)+1)) := hf.comp_injective (by intro a b he; simpa using he)
  have split := (tsum_nat_add_neg_add_one hf).symm
  rw [sp.tsum_add sn,sp.tsum_eq_zero_add] at split
  have same : GaussianTheta.theta A c-1=∑' n : ℕ, (f (n+1)+f (-(n+1))) := by
    change (∑' z, f z)-1=_
    rw [split,sp2.tsum_add sn]
    have zero : f 0=1 := by simp [f]
    push_cast; rw [zero]; ring
  rw [same,←Real.norm_eq_abs]
  have geo := (summable_geometric_of_lt_one h0 h1).mul_left (2*h)
  have term (n : ℕ) : ‖f (n+1)+f (-(n+1))‖≤(2*h)*h^n := by
    have pos := envelope ((n:ℤ)+1)
    have neg := envelope (-((n:ℤ)+1))
    push_cast at pos neg; rw [neg_sq] at neg
    have m := mode A0 scale n
    rw [pow_succ h n] at m
    exact (norm_add_le ..).trans (by linarith only [m,pos,neg])
  have summ := geo.of_norm_bounded term
  apply (norm_tsum_le_tsum_norm summ.norm).trans ((summ.norm.tsum_le_tsum term geo).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one h0 h1,div_eq_mul_inv]

theorem normalizer_fourier (s c : ℝ) (sp : 0<s) :
    normalizer s c=unitScale*s*GaussianTheta.theta (2*Real.pi^2*s^2) c := by
  have pp := Real.pi_pos
  let a := (2*Real.pi*s^2)⁻¹
  have ap : 0<a := by dsimp [a]; positivity
  have p := GaussianTheta.shifted a c ap
  have scale : 1/Real.sqrt a=unitScale*s := by
    change 1/Real.sqrt ((2*Real.pi*s^2)⁻¹)=unitScale*s
    rw [Real.sqrt_inv,one_div,inv_inv,Real.sqrt_mul (by positivity : (0:ℝ)≤2*Real.pi),Real.sqrt_sq sp.le]; rfl
  have power : Real.pi/a=2*Real.pi^2*s^2 := by change Real.pi/((2*Real.pi*s^2)⁻¹)=_; rw [div_inv_eq_mul]; ring
  rw [←scale,←power,←p]
  unfold normalizer GaussianTheta.lattice weight
  apply tsum_congr; intro z; congr 1; dsimp [a]; field_simp

private theorem precision_large (s : ℝ) (wide : 31/25≤s) : Real.exp (-(2*Real.pi^2*s^2))≤q := by
  have s2 : (31/25:ℝ)^2≤s^2 := pow_le_pow_left₀ (by norm_num) wide 2
  have p2 : (3.14:ℝ)^2≤Real.pi^2 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 2
  have A : 30≤2*Real.pi^2*s^2 := by nlinarith [mul_le_mul p2 s2 (by norm_num) (sq_nonneg Real.pi)]
  have L : (43:ℝ)*Real.log 2≤30 := by linarith [Real.log_two_lt_d9]
  calc
    _ ≤ Real.exp (-((43:ℕ):ℝ)*Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
    _ = q := by rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num [q]

theorem normalizer_bounds (s c : ℝ) (wide : 31/25≤s) :
    (1-dq)*(unitScale*s)≤normalizer s c ∧ normalizer s c≤(1+dq)*(unitScale*s) := by
  have sp : 0<s := by linarith
  have f := fourier_tail _ c q (by positivity : 0<2*Real.pi^2*s^2) (precision_large s wide) (by norm_num [q])
  change |_-1|≤dq at f
  rw [normalizer_fourier s c sp]
  have sc : 0≤unitScale*s := by unfold unitScale; positivity
  obtain ⟨l,u⟩ := abs_le.mp f
  rw [mul_comm (unitScale*s)]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) sc,mul_le_mul_of_nonneg_right (by linarith) sc⟩

end
end FalconQ64.Math.GateDensity

/-! ### Normaliser bounds for `gaussNorm` -/

namespace FalconQ64.Math

/-- `q₀ = 2^-43` (`gaussian.tex`, proof of `lem:gaussian-moments`). -/
noncomputable def poissonQ0 : ℝ := 1 / 2 ^ 43

/-- `δ_θ = 2q₀/(1 - q₀) = 2·2^-43/(1 - 2^-43)`. -/
noncomputable def deltaTheta : ℝ := 2 * poissonQ0 / (1 - poissonQ0)

/-- `Z_* = √(2π)(1 - 2q₀/(1 - q₀)) = √(2π)(1 - δ_θ)` (`composition.tex`). -/
noncomputable def zStar : ℝ := Real.sqrt (2 * Real.pi) * (1 - 2 * poissonQ0 / (1 - poissonQ0))

/-- `GateDensity.weight`/`normalizer` are `gaussWeight`/`gaussNorm` at `v = 1/s`. -/
theorem normalizer_eq_gaussNorm (s c : ℝ) (hs : 0 < s) :
    GateDensity.normalizer s c = gaussNorm c (1 / s) := by
  unfold GateDensity.normalizer gaussNorm GateDensity.weight
  exact tsum_congr fun z => (gaussWeight_sigma c s hs z).symm

theorem zStar_eq : zStar = (1 - deltaTheta) * Real.sqrt (2 * Real.pi) := by
  unfold zStar deltaTheta; ring

theorem zStar_pos : 0 < zStar := by
  unfold zStar poissonQ0
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num)

/-- Poisson summation with an explicit leak bound `e^{-2π²σ²} ≤ h < 1` (the form used by
`samplerzac.py::moment_bound` and `Math.DirectLeafMoment`, where `h` is the leak at the narrowest
standard deviation):
`|Z_σ(c)/(√(2π)σ) - 1| ≤ 2h/(1-h)`, every real center `c`. -/
theorem gaussNorm_bounds_of_leak (c σ h : ℝ) (hσ : 0 < σ)
    (hleak : Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2)) ≤ h) (h1 : h < 1) :
    (1 - 2 * h / (1 - h)) * (Real.sqrt (2 * Real.pi) * σ) ≤ gaussNorm c (1 / σ) ∧
    gaussNorm c (1 / σ) ≤ (1 + 2 * h / (1 - h)) * (Real.sqrt (2 * Real.pi) * σ) := by
  have hA : 0 < 2 * Real.pi ^ 2 * σ ^ 2 := by positivity
  have f := GateDensity.fourier_tail _ c h hA hleak h1
  rw [← normalizer_eq_gaussNorm σ c hσ, GateDensity.normalizer_fourier σ c hσ]
  unfold GateDensity.unitScale
  have sc : 0 ≤ Real.sqrt (2 * Real.pi) * σ := by positivity
  obtain ⟨l, u⟩ := abs_le.mp f
  rw [mul_comm (Real.sqrt (2 * Real.pi) * σ)]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) sc, mul_le_mul_of_nonneg_right (by linarith) sc⟩

/-- The Poisson envelope holds down to standard deviation 31/25, including the negative tilt
used in the symmetric-difference proof of the moment bounds. -/
theorem gaussNorm_bounds_tilt_range (c σ : ℝ) (hσ : 31 / 25 ≤ σ) :
    (1 - deltaTheta) * (Real.sqrt (2 * Real.pi) * σ) ≤ gaussNorm c (1 / σ) ∧
    gaussNorm c (1 / σ) ≤ (1 + deltaTheta) * (Real.sqrt (2 * Real.pi) * σ) := by
  have hσ0 : 0 < σ := by linarith
  have h := GateDensity.normalizer_bounds σ c hσ
  rw [normalizer_eq_gaussNorm σ c hσ0] at h
  exact h

/-- **Normaliser bounds** (`gaussian.tex`, proof of `lem:gaussian-moments`): for `σ ≥ 5/4` and every real `c`,
`(1 - δ_θ)√(2π)σ ≤ Z_σ(c) ≤ (1 + δ_θ)√(2π)σ`. -/
theorem gaussNorm_bounds (c σ : ℝ) (hσ : 5 / 4 ≤ σ) :
    (1 - deltaTheta) * (Real.sqrt (2 * Real.pi) * σ) ≤ gaussNorm c (1 / σ) ∧
    gaussNorm c (1 / σ) ≤ (1 + deltaTheta) * (Real.sqrt (2 * Real.pi) * σ) :=
  gaussNorm_bounds_tilt_range c σ (by linarith)

/-- The same in the isigma parameter, `0 < v ≤ 4/5`. -/
theorem gaussNorm_bounds_inv (c v : ℝ) (hv0 : 0 < v) (hv : v ≤ 4 / 5) :
    (1 - deltaTheta) * Real.sqrt (2 * Real.pi) / v ≤ gaussNorm c v ∧
    gaussNorm c v ≤ (1 + deltaTheta) * Real.sqrt (2 * Real.pi) / v := by
  have hσ : 5 / 4 ≤ 1 / v := by rw [le_div_iff₀ hv0]; linarith
  have h := gaussNorm_bounds c (1 / v) hσ
  rw [one_div_one_div] at h
  obtain ⟨l, u⟩ := h
  refine ⟨le_of_eq_of_le ?_ l, u.trans_eq ?_⟩ <;> ring

/-- `v Z(v) ≥ Z_*` (`composition.tex`) for every real center and `0 < v ≤ 4/5`. -/
theorem zStar_le_mul_gaussNorm (c v : ℝ) (hv0 : 0 < v) (hv : v ≤ 4 / 5) :
    zStar ≤ v * gaussNorm c v := by
  rw [zStar_eq]
  have h := (gaussNorm_bounds_inv c v hv0 hv).1
  rw [div_le_iff₀ hv0] at h
  linarith

end FalconQ64.Math
