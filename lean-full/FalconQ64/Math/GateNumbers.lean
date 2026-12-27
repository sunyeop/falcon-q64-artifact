/-
Numerical bounds for the integer-reconstruction exception (`gates.tex`, paragraph "Exceptional
paths"): the rational enclosure of Falcon's signature standard deviation `σ_sig` (`sigmaSig_bounds`,
`sigmaSig_range`), the normaliser ratio `c₊ = ((1 + δ_θ)/(1 − δ_θ))^{2n}` of the sequential
sub-Gaussian MGF (`cPlus`, `cPlus_le`), and the tail numbers whose union bound is at most
`ε_n = 2^-871 / 2^-870` (`bridge_tail_z`, `bridge_tail_x`, `eps_crude_lt`, `eps_union`), used by
`Math.IntegerReference.distP_bad_le`.
-/
import FalconQ64.Spec.Output
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import FalconQ64.Math.GateEvents
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import FalconQ64.Math.TreeError
import FalconQ64.Math.GaussianNormalizer
import FalconQ64.Math.CandidateNumbers
import FalconQ64.Cert.Budget
import FalconQ64.Spec.Degree
import FalconQ64.Spec.Stream
import FalconQ64.Cert.ExpPoly
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import FalconQ64.Math.Ln2
import FalconQ64.Math.LogBound
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Group.Nat.Even
import FalconQ64.Math.DiscreteGaussian
import FalconQ64.Math.StreamDist
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import FalconQ64.Math.EventTransfer
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option exponentiation.threshold 2000

namespace FalconQ64.Math.GateNumbers

open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Output (degreeN normLimit Kn)
open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Math.GateEvents (epsTable)

/-! ### `sigmaSig`: direct rational enclosure (no calibration word) -/

/-- Lower end of the enclosure of `σ_sig`. -/
def sLo : Degree → ℚ | .n512 => 165.73661718297759014 | .n1024 => 168.38857144654393941
/-- Upper end of the enclosure of `σ_sig`. -/
def sHi : Degree → ℚ | .n512 => 165.73661718297759017 | .n1024 => 168.38857144654393944

-- `log 2` from 25 terms of the series of `log((1+x)/(1-x))` at `x = 1/3`
private theorem log_two_b : 0.693147180559945309417≤Real.log 2 ∧ Real.log 2≤0.693147180559945309418 := by
  let S := ∑ i ∈ Finset.range 25, (1/3:ℚ)^(2*i+1)/(2*i+1)
  have lo : (693147180559945309417/10^21:ℚ)≤2*S-2*(1/3:ℚ)^51/(1-(1/3:ℚ)^2) := by decide +kernel
  have hi : 2*S+2*(1/3:ℚ)^51/(1-(1/3:ℚ)^2)≤(693147180559945309418/10^21:ℚ) := by decide +kernel
  have e:=Real.sum_range_sub_log_div_le (x:=1/3) (by norm_num) 25
  rw [show (1+1/3)/(1-1/3)=(2:ℝ) by norm_num,abs_of_pos (by norm_num : (0:ℝ)<1/3)] at e
  have matched : (S:ℝ)=∑ i ∈ Finset.range 25,(1/3:ℝ)^(2*i+1)/(2*i+1) := by unfold S; push_cast; rfl
  rw [←matched] at e
  have L : (693147180559945309417/10^21:ℝ)≤2*(S:ℝ)-2*(1/3:ℝ)^51/(1-(1/3:ℝ)^2) := by
    have b:=(Rat.cast_le (K:=ℝ)).2 lo
    push_cast at b; exact b
  have H : 2*(S:ℝ)+2*(1/3:ℝ)^51/(1-(1/3:ℝ)^2)≤693147180559945309418/10^21 := by
    have b:=(Rat.cast_le (K:=ℝ)).2 hi
    push_cast at b; exact b
  exact ⟨by linarith only [L,(abs_le.mp e).1],by linarith only [H,(abs_le.mp e).2]⟩

/-- `n` as a real number. -/
private noncomputable def dimR (d : Degree) : ℝ := (degreeN d : ℝ)
/-- The argument of the logarithm in `sigmaSig`. -/
private noncomputable def logArg (d : Degree) : ℝ := 4 * dimR d * (1 + Real.sqrt (dimR d / 4 * 2 ^ 64))

private theorem sigmaSig_eq (d : Degree) :
    sigmaSig (degreeN d) = 117 / 100 * Real.sqrt 12289 *
      Real.sqrt (Real.log (logArg d) / (2 * Real.pi ^ 2)) := rfl

-- `2 log A` from `A² = 2^j (1 + x)` and `x - x² ≤ log(1 + x) ≤ x`
private theorem log_split {A x : ℝ} (j : Nat) (x0 : 0≤x)
    (factor : A^2=(2:ℝ)^j*(1+x)) :
    j*Real.log 2+(x-x^2)≤2*Real.log A ∧ 2*Real.log A≤j*Real.log 2+x := by
  have xp : 0<1+x := by linarith
  have z:=congrArg Real.log factor
  rw [Real.log_mul (by positivity) xp.ne',Real.log_pow,Real.log_pow] at z
  have H:=Real.log_le_sub_one_of_pos xp
  have L:=Real.log_le_sub_one_of_pos (inv_pos.mpr xp)
  rw [Real.log_inv] at L
  have baseline : 1-(1+x)⁻¹=x/(1+x) := by field_simp; ring
  have bound : x-x^2≤x/(1+x) := (le_div_iff₀ xp).2 (by nlinarith only [mul_nonneg (sq_nonneg x) x0])
  norm_num1 at z
  constructor <;> linarith only [H,L,baseline,bound,z]

private def exponentD : Degree→Nat | .n512=>93 | .n1024=>96
private noncomputable def displacement (d : Degree) : ℝ :=
  let w:=dimR d/4*2^64
  (1+2*Real.sqrt w)/w
private noncomputable def logLo : Degree→ℝ | .n512=>32.231343896058036402 | .n1024=>33.271064666891926766
private noncomputable def logHi : Degree→ℝ | .n512=>32.231343896058036405 | .n1024=>33.271064666891926769

-- the enclosure of `log(logArg d)`
private theorem log_range (d : Degree) : logLo d≤Real.log (logArg d) ∧ Real.log (logArg d)≤logHi d := by
  let w:=dimR d/4*2^64
  let x:=displacement d
  have w0 : 0<w := by cases d <;> norm_num [w,dimR,degreeN]
  have xp : 0≤x := by dsimp [x,displacement]; positivity
  have form : (4*dimR d)^2*w=(2:ℝ)^(exponentD d) := by cases d <;> norm_num [dimR,degreeN,w,exponentD]
  have sq : (Real.sqrt w)^2=w := Real.sq_sqrt w0.le
  have fac : (logArg d)^2=(2:ℝ)^(exponentD d)*(1+x) := by
    rw [←form]
    change ((4*dimR d)*(1+Real.sqrt w))^2=(4*dimR d)^2*w*(1+(1+2*Real.sqrt w)/w)
    field_simp
    ring_nf
    rw [sq]
  have cuts:=log_split (exponentD d) xp fac
  have rad0 : (if d matches .n512 then 48592007999 else 68719476736)≤Real.sqrt w := by
    cases d <;> apply (Real.le_sqrt (by norm_num) w0.le).2 <;> norm_num [w,dimR,degreeN]
  have rad1 : Real.sqrt w≤(if d matches .n512 then 48592008000 else 68719476736) := by
    cases d <;> apply Real.sqrt_le_iff.mpr <;> norm_num [w,dimR,degreeN]
  have tiny : x≤1/10^10 := by
    dsimp only [x,displacement]; apply (div_le_iff₀ w0).2
    cases d <;> dsimp [w,dimR,degreeN] at rad1 ⊢ <;> norm_num at rad1 ⊢ <;> linarith only [rad1]
  have xx : x^2≤(1/10^10)^2 := pow_le_pow_left₀ xp tiny 2
  change 0≤x at xp
  obtain ⟨low,high⟩:=cuts
  obtain ⟨bl,bh⟩:=log_two_b
  cases d <;> dsimp [x,displacement,w,dimR,degreeN,exponentD,logLo,logHi] at rad0 rad1 low high xx ⊢
  all_goals constructor <;> norm_num at rad0 rad1 low high xx ⊢ <;> linarith only [rad0,rad1,low,high,bl,bh,xx]

/-- **sigmaSig enclosure.** From `Real.pi_gt_d20`, `Real.pi_lt_d20` and the atanh series of
`log 2` (25 terms), `log(4n(1+√(n 2^64/4)))` = `(j log 2 + log(1+x))/2` with `x ≤ 10^-10`;
the ends `sLo`/`sHi` are rationals. -/
theorem sigmaSig_bounds (d : Degree) :
    (sLo d : ℝ) ≤ sigmaSig (degreeN d) ∧ sigmaSig (degreeN d) ≤ (sHi d : ℝ) := by
  obtain ⟨ll,lh⟩:=log_range d
  have lp : 0<Real.log (logArg d) := lt_of_lt_of_le (by cases d <;> norm_num [logLo]) ll
  let z:=Real.log (logArg d)/(2*Real.pi^2)
  have z0 : 0<z := by dsimp [z]; positivity
  have sp : 0<sigmaSig (degreeN d) := by rw [sigmaSig_eq]; positivity
  have identity : (sigmaSig (degreeN d))^2=(117/100)^2*12289*z := by
    rw [sigmaSig_eq]
    change ((117/100)*Real.sqrt 12289*Real.sqrt z)^2=(117/100)^2*12289*z
    rw [mul_pow,mul_pow,Real.sq_sqrt z0.le,Real.sq_sqrt (by norm_num : (0:ℝ)≤12289)]
  have pL := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2
  have pH := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  have pl : 0<(2:ℝ)*3.14159265358979323846^2 := by norm_num
  have lower : logLo d/(2*3.14159265358979323847^2)≤z := by
    exact div_le_div₀ lp.le ll (by positivity) (by linarith only [pH])
  have upper : z≤logHi d/(2*3.14159265358979323846^2) := by
    exact div_le_div₀ (by cases d <;> norm_num [logHi]) lh pl (by linarith only [pL])
  have lo : (sLo d : ℝ)≤sigmaSig (degreeN d) := le_of_sq_le_sq (by
    rw [identity]; cases d <;> dsimp [sLo,logLo] at lower ⊢ <;> norm_num at lower ⊢ <;> linarith only [lower]) sp.le
  have hi : sigmaSig (degreeN d)≤(sHi d : ℝ) := le_of_sq_le_sq (by
    rw [identity]; cases d <;> dsimp [sHi,logHi] at upper ⊢ <;> norm_num at upper ⊢ <;> linarith only [upper])
    (by cases d <;> norm_num [sHi])
  exact ⟨lo,hi⟩

/-- Consequences used everywhere: `5/4 ≤ σ_sig < 169` (normaliser bounds). -/
theorem sigmaSig_range (d : Degree) :
    5 / 4 ≤ sigmaSig (degreeN d) ∧ sigmaSig (degreeN d) < 169 := by
  obtain ⟨lo, hi⟩ := sigmaSig_bounds d
  constructor
  · refine le_trans ?_ lo; cases d <;> norm_num [sLo]
  · refine lt_of_le_of_lt hi ?_; cases d <;> norm_num [sHi]

/-! ### `δ_θ` -/

/-- `δ_θ` as an explicit rational. -/
private theorem deltaTheta_eq : deltaTheta = 2 * (1 / 2 ^ 43) / (1 - 1 / 2 ^ 43) := by
  unfold deltaTheta poissonQ0; rfl

/-! ### The MGF factor `c₊` -/

/-- `c₊ = ((1 + δ_θ)/(1 − δ_θ))^{2n}`, the normaliser ratio of the sequential sub-Gaussian MGF
(`IdealDensity.mgfFactor` is the same term). -/
noncomputable def cPlus (n : ℕ) : ℝ := ((1 + deltaTheta) / (1 - deltaTheta)) ^ (2 * n)

private theorem delta_nonneg : 0 ≤ deltaTheta := by rw [deltaTheta_eq]; norm_num
private theorem delta_lt_one : deltaTheta < 1 := by rw [deltaTheta_eq]; norm_num

/-- `(1+δ_θ)/(1−δ_θ) = (2^43+1)/(2^43−3)`. -/
private theorem base_eq : (1 + deltaTheta) / (1 - deltaTheta) =
    ((8796093022209 : ℕ) : ℝ) / ((8796093022205 : ℕ) : ℝ) := by
  rw [deltaTheta_eq]; norm_num

private theorem one_le_base : 1 ≤ (1 + deltaTheta) / (1 - deltaTheta) := by
  rw [one_le_div (by linarith [delta_lt_one])]; linarith [delta_nonneg]

/-- `c₊ ≤ 1 + 10^-9` (exact: `1 + 4.66e-10` / `1 + 9.31e-10`). -/
def cPlusHi : ℚ := 1 + 1 / 10 ^ 9

private theorem ratio_pow_le (a b m p q : ℕ) (hb : 0 < b) (hq : 0 < q) (h : a ^ m * q ≤ p * b ^ m) :
    ((a : ℝ) / b) ^ m ≤ (p : ℝ) / q := by
  rw [div_pow, div_le_div_iff₀ (by positivity) (by exact_mod_cast hq)]
  exact_mod_cast h

theorem cPlus_le (d : Degree) : cPlus (degreeN d) ≤ (cPlusHi : ℝ) := by
  unfold cPlus
  rw [base_eq]
  have h := ratio_pow_le 8796093022209 8796093022205 (2 * degreeN d) (10 ^ 9 + 1) (10 ^ 9)
    (by norm_num) (by norm_num) (by cases d <;> decide +kernel)
  refine h.trans (le_of_eq ?_)
  simp only [cPlusHi]; push_cast; ring

theorem one_le_cPlus (n : ℕ) : 1 ≤ cPlus n := by
  exact one_le_pow₀ one_le_base

/-! ### Rational form of `epsTable` -/

private theorem two_rpow_neg_nat (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = 1 / 2 ^ k := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]

/-- Rational form of `epsTable`. -/
private noncomputable def epsQ : Degree → ℝ | .n512 => 1 / 2 ^ 871 | .n1024 => 1 / 2 ^ 870

private theorem eps_eq (d : Degree) : epsTable (degreeN d) = epsQ d := by
  cases d
  · have h := two_rpow_neg_nat 871; push_cast at h; simp [epsTable, degreeN, epsQ, h]
  · have h := two_rpow_neg_nat 870; push_cast at h; simp [epsTable, degreeN, epsQ, h]

private theorem cPlusHi_real : ((cPlusHi : ℚ) : ℝ) = 1 + 1 / 10 ^ 9 := by
  simp only [cPlusHi]; push_cast; ring

/-! ### `ε_n` numerics -/

/-! The normaliser ratio of the sequential sub-Gaussian MGF `((1+δ_θ)/(1−δ_θ))^{2n}` is `cPlus n`
(`IdealDensity.mgfFactor` is the same term). -/

private theorem exp_neg_nat_le (k m : ℕ) (h : 2 ^ m * (10 ^ 10) ^ k ≤ 27182818283 ^ k) :
    Real.exp (-(k : ℝ)) ≤ 1 / 2 ^ m := by
  have he : (27182818283 / 10 ^ 10 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  have hp : ((27182818283 : ℝ) / 10 ^ 10) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) he k
  have h2 : (2 : ℝ) ^ m ≤ ((27182818283 : ℝ) / 10 ^ 10) ^ k := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast h
  have hk : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  rw [Real.exp_neg, hk, one_div]
  exact inv_anti₀ (by positivity) (h2.trans hp)

private theorem cPlus_le_two (d : Degree) : cPlus (degreeN d) ≤ 1 + 1 / 10 ^ 9 := by
  have := cPlus_le d; rwa [cPlusHi_real] at this

/-- `c₊ · e^{−1900} < 2^-1800`. -/
theorem bridge_tail_z (d : Degree) :
    cPlus (degreeN d) * Real.exp (-1900) < (2 : ℝ) ^ (-(1800 : ℝ)) := by
  have he : Real.exp (-1900) ≤ 1 / 2 ^ 1801 := by
    have := exp_neg_nat_le 1900 1801 (by decide +kernel); simpa using this
  have h := two_rpow_neg_nat 1800; push_cast at h
  rw [h]
  have hc := cPlus_le_two d
  have hc0 : 0 ≤ cPlus (degreeN d) := le_trans zero_le_one (one_le_cPlus _)
  calc cPlus (degreeN d) * Real.exp (-1900) ≤ (1 + 1 / 10 ^ 9) * (1 / 2 ^ 1801) :=
        mul_le_mul hc he (Real.exp_pos _).le (by norm_num)
    _ < 1 / 2 ^ 1800 := by norm_num

/-- `c₊ · e^{−650} < 2^-900`. -/
theorem bridge_tail_x (d : Degree) :
    cPlus (degreeN d) * Real.exp (-650) < (2 : ℝ) ^ (-(900 : ℝ)) := by
  have he : Real.exp (-650) ≤ 1 / 2 ^ 901 := by
    have := exp_neg_nat_le 650 901 (by decide +kernel); simpa using this
  have h := two_rpow_neg_nat 900; push_cast at h
  rw [h]
  have hc := cPlus_le_two d
  calc cPlus (degreeN d) * Real.exp (-650) ≤ (1 + 1 / 10 ^ 9) * (1 / 2 ^ 901) :=
        mul_le_mul hc he (Real.exp_pos _).le (by norm_num)
    _ < 1 / 2 ^ 900 := by norm_num

/-- `4n(2^-1800 + 2^-900) < ε_n`. -/
theorem eps_crude_lt (d : Degree) :
    4 * (degreeN d : ℝ) * ((2 : ℝ) ^ (-(1800 : ℝ)) + (2 : ℝ) ^ (-(900 : ℝ))) < epsTable (degreeN d) := by
  have h1 := two_rpow_neg_nat 1800; push_cast at h1
  have h2 := two_rpow_neg_nat 900; push_cast at h2
  rw [h1, h2, eps_eq d]
  cases d <;> norm_num [degreeN, epsQ]

/-- Union-bound form for the bad-event bound `IntegerReference.distP_bad_le` (2n coordinates of `z`
and of `X`, two signs each, the sequential MGF prefactor `cPlus`): `4n · c₊ · (e^{−1900} + e^{−650}) ≤ ε_n`. -/
theorem eps_union (d : Degree) :
    4 * (degreeN d : ℝ) * (cPlus (degreeN d) * Real.exp (-1900) +
      cPlus (degreeN d) * Real.exp (-650)) ≤ epsTable (degreeN d) := by
  have hz := bridge_tail_z d
  have hx := bridge_tail_x d
  have hc := eps_crude_lt d
  have hn : (0 : ℝ) ≤ 4 * (degreeN d : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add hz.le hx.le) hn
  linarith

end FalconQ64.Math.GateNumbers
