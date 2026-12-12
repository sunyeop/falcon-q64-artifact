/-
Theorem `thm:adaptive-moment` (comparison of weighted Gaussian draws with prefix-dependent
parameters): the prefix data, the constants and the single-prefix ingredients. The theorem itself
(eq. `adaptive-moment-bound`, bounded residuals `|x_i| ≤ M`) is
`Math.Adaptive.bounded_adaptive_moment` and `bounded_adaptive_moment_common_tail` in
`Math/BoundedAdaptive.lean`. FINITE supports `S_i` (see the note on infinite support below).

Paper: `main_gaussian_transfer.tex` (statement); proof `gaussian.tex` §`sec:adaptive-proof`.

Lean form (explicit hypotheses, nats):
* `G_{σ,c}` is `discreteGaussian c (1/σ)`; `C₂, C₄` are `gaussC2`, `gaussC4`
  (`Math/GaussianMoments.lean`, Lemma `lem:gaussian-moments`).
* Prefix data `PrefixData` (all fields are arbitrary functions of the prefix in draw order);
  `V_i = vKernel`, `P_i = pKernel`; the path densities are `Spec.PathDist.seqDens`.
* "on every supported prefix": prefixes `h` with `h.length < m` whose draws lie in the sets `S`
  of their own prefixes (`Spec.PathDist.Supported`). The pathwise bound on `W` is assumed on
  supported paths of length `m`.
* `G_{i,v}` is the completed square of `Math/GaussianTail.lean`:
  `discreteGaussian (mixCenter c c⁰ t s v) (mixIsigma t s v)` (standard deviation `t/√d_v`, center
  `c + (v-1)R tΔ/d_v`, `d_v = mixD t s v = 1-(v-1)(R-1)`); `discreteGaussian_mix` identifies it
  with the normalised product `G_{t,c}^v G_{s,c⁰}^{1-v}` of the paper. The hypothesis
  `G_{i,v}(S_i) ≥ 1-τ` is stated in that form, so the tail lemmas of `Math/GaussianTail.lean`
  discharge it directly.
* Prefix hypotheses use `Supported X.supp []` (Spec.PathDist), closed under extension on the
  support of `vKernel` (`k_supp_append` of `Math/CandidateDist.lean`).
* Constants are fields of `Consts` with the derived `D`; the bounded-residual constants are in
  `Math/BoundedAdaptiveConsts.lean`.
* Infinite support (not stated): with `S_i = ℤ` the supports are no longer `Finset`s, `vKernel`
  needs a `tsum` normaliser and summability of `w G`, the path moment is an infinite `tsum` over
  `ℤ^m`, and `ψ_i'' = Var(h)` needs differentiation under `tsum` (Gaussian decay with `log w_i`
  bounded). The application uses forty cells, so the finite form suffices for every printed number.

No Rust function. Python counterpart: small exact instances (mpmath, 60 digits). Generator:
`checks/kernels/transfer.py::bounded_comparison`.
-/
import FalconQ64.Math.RenyiPath
import FalconQ64.Math.DiscreteGaussian
import FalconQ64.Math.GaussianMoments
import FalconQ64.Math.GaussianTail
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace FalconQ64.Math.Adaptive

open FalconQ64.Spec.PathDist

/-- Prefix data of Theorem `thm:adaptive-moment`; every field is a function of the prefix (earlier draws, in draw
order). `t, c`: standard deviation and center of `V`'s Gaussian; `s, c0`: of `P`'s Gaussian. -/
structure PrefixData where
  S : List ℤ → Finset ℤ
  w : List ℤ → ℤ → ℝ
  t : List ℤ → ℝ
  c : List ℤ → ℝ
  s : List ℤ → ℝ
  c0 : List ℤ → ℝ

namespace PrefixData

variable (X : PrefixData)

/-- `1_{S_i}(z) w_i(z) G_{t_i,c_i}(z)`. -/
noncomputable def vWeight (h : List ℤ) (z : ℤ) : ℝ :=
  if z ∈ X.S h then X.w h z * discreteGaussian (X.c h) (1 / X.t h) z else 0

/-- `V_i`: the normalised `vWeight`. -/
noncomputable def vKernel (h : List ℤ) (z : ℤ) : ℝ :=
  X.vWeight h z / ∑ y ∈ X.S h, X.vWeight h y

/-- `P_i = G_{s_i,c_i^0}`. -/
noncomputable def pKernel (h : List ℤ) (z : ℤ) : ℝ :=
  discreteGaussian (X.c0 h) (1 / X.s h) z

/-- `R_i = t_i²/s_i²`. -/
noncomputable def R (h : List ℤ) : ℝ := X.t h ^ 2 / X.s h ^ 2

/-- `x_i = (z_i - c_i)/t_i`. -/
noncomputable def x (h : List ℤ) (z : ℤ) : ℝ := ((z : ℝ) - X.c h) / X.t h

/-- `Δ_i = (c_i - c_i^0)/t_i`. -/
noncomputable def Δ (h : List ℤ) : ℝ := (X.c h - X.c0 h) / X.t h

/-- `G_{i,v}` (the completed square of `Math/GaussianTail.lean`). -/
noncomputable def mixGauss (h : List ℤ) (v : ℝ) (z : ℤ) : ℝ :=
  discreteGaussian (mixCenter (X.c h) (X.c0 h) (X.t h) (X.s h) v) (mixIsigma (X.t h) (X.s h) v) z

/-- `W = Σ_i Δ_i²` along a path. -/
noncomputable def W (p : List ℤ) : ℝ :=
  ∑ i ∈ Finset.range p.length, X.Δ (p.take i) ^ 2

/-- `Σ_i a_i x_i²` along a path. -/
noncomputable def quad (a : ℕ → ℝ) (p : List ℤ) : ℝ :=
  ∑ i ∈ Finset.range p.length, a i * X.x (p.take i) (p.getD i 0) ^ 2

/-- The prefix sets as sets (for `Supported`). -/
def supp (h : List ℤ) : Set ℤ := ↑(X.S h)

end PrefixData

/-- Scalar constants of Theorem `thm:adaptive-moment` (`C₂, C₄` enter through `gaussC2`, `gaussC4`).
`K` is a field: any `K ≥ e^{γℓ}/(1-τ)` (a hypothesis of the theorem; the paper's `K` is the
equality case, and `composition.tex` evaluates with `K̂ = [(1-γe)(1-τ)]^{-1} ≥ K`). -/
structure Consts where
  γ : ℝ
  ε : ℝ
  ℓ : ℝ
  τ : ℝ
  ξ : ℝ
  tStar : ℝ
  b : ℝ
  A : ℝ
  aStar : ℝ
  K : ℝ

namespace Consts

variable (k : Consts)

/-- `D = 1 - max(1, γ-1) ε`. -/
noncomputable def D : ℝ := 1 - max 1 (k.γ - 1) * k.ε

end Consts

/-! ## Single-prefix ingredients -/

/-- Generic tilt (variance bound on `(0, γ)`, concavity on `[0, γ]`): for positive `a b` on a finite type, if the variance of
`log a - log b` under the normalised tilt `a^v b^{1-v}` is at most `M` for `0 < v < γ`, then
`log Σ a^γ b^{1-γ} ≤ γ(γ-1)/2 · M + γ log Σ a - (γ-1) log Σ b`. -/
theorem tilt_three_point {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) {γ M : ℝ} (hγ : 1 < γ)
    (hvar : ∀ v, 0 < v → v < γ →
      (∑ i, a i ^ v * b i ^ (1 - v) * (Real.log (a i) - Real.log (b i)) ^ 2) /
          (∑ i, a i ^ v * b i ^ (1 - v)) -
        ((∑ i, a i ^ v * b i ^ (1 - v) * (Real.log (a i) - Real.log (b i))) /
          (∑ i, a i ^ v * b i ^ (1 - v))) ^ 2 ≤ M) :
    Real.log (∑ i, a i ^ γ * b i ^ (1 - γ)) ≤
      γ * (γ - 1) / 2 * M + γ * Real.log (∑ i, a i) - (γ - 1) * Real.log (∑ i, b i) := by
  let X : ι → ℝ := fun i => Real.log (a i) - Real.log (b i)
  let β : ι → ℝ := fun i => Real.log (b i)
  let E : ℝ → ι → ℝ := fun v i => Real.exp (β i + v * X i)
  have hE_eq : ∀ v i, E v i = a i ^ v * b i ^ (1 - v) := by
    intro v i
    simp only [E, β, X]
    rw [Real.rpow_def_of_pos (ha i), Real.rpow_def_of_pos (hb i), ← Real.exp_add]
    congr 1; ring
  let S : ℝ → ℝ := fun v => ∑ i, E v i
  let S1 : ℝ → ℝ := fun v => ∑ i, X i * E v i
  let S2 : ℝ → ℝ := fun v => ∑ i, X i ^ 2 * E v i
  have hSpos : ∀ v, 0 < S v := fun v =>
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hE : ∀ v i, HasDerivAt (fun s => E s i) (X i * E v i) v := by
    intro v i
    have := (((hasDerivAt_id v).mul_const (X i)).const_add (β i)).exp
    convert this using 1
    · rfl
    · show X i * Real.exp (β i + v * X i) = Real.exp (β i + id v * X i) * (1 * X i)
      simp only [id]; ring
  have hS : ∀ v, HasDerivAt S (S1 v) v := fun v =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hE v i)
  have hS1 : ∀ v, HasDerivAt S1 (S2 v) v := by
    intro v
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hE v i).const_mul (X i))
    convert this using 1
    exact Finset.sum_congr rfl fun i _ => by ring
  let f : ℝ → ℝ := fun v => Real.log (S v) - M * v ^ 2 / 2
  have hq : ∀ v : ℝ, HasDerivAt (fun s : ℝ => M * s ^ 2 / 2) (M * v) v := by
    intro v
    have := ((hasDerivAt_pow 2 v).const_mul M).div_const 2
    convert this using 1; push_cast; ring
  have hf : ∀ v, HasDerivAt f (S1 v / S v - M * v) v := fun v =>
    ((hS v).log (hSpos v).ne').sub (hq v)
  have hderiv : deriv f = fun v => S1 v / S v - M * v := funext fun v => (hf v).deriv
  have hf' : ∀ v, HasDerivAt (fun v => S1 v / S v - M * v)
      ((S2 v * S v - S1 v * S1 v) / S v ^ 2 - M) v := by
    intro v
    have := ((hS1 v).div (hS v) (hSpos v).ne').sub ((hasDerivAt_id v).const_mul M)
    convert this using 1
    · funext s; simp only [Pi.sub_apply, Pi.div_apply, id]
    · ring
  have hconc : ConcaveOn ℝ (Set.Icc 0 γ) f := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc 0 γ)
    · exact fun v _ => (hf v).continuousAt.continuousWithinAt
    · exact fun v _ => (hf v).differentiableAt.differentiableWithinAt
    · rw [hderiv]; exact fun v _ => (hf' v).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      show deriv (deriv f) v ≤ 0
      rw [hderiv, (hf' v).deriv]
      have hv' := hvar v hv.1 hv.2
      have e1 : ∑ i, a i ^ v * b i ^ (1 - v) = S v := by
        simp only [S]; exact Finset.sum_congr rfl fun i _ => (hE_eq v i).symm
      have e2 : ∑ i, a i ^ v * b i ^ (1 - v) * (Real.log (a i) - Real.log (b i)) ^ 2 = S2 v := by
        simp only [S2]; exact Finset.sum_congr rfl fun i _ => by rw [← hE_eq]; simp only [X]; ring
      have e3 : ∑ i, a i ^ v * b i ^ (1 - v) * (Real.log (a i) - Real.log (b i)) = S1 v := by
        simp only [S1]; exact Finset.sum_congr rfl fun i _ => by rw [← hE_eq]; simp only [X]; ring
      rw [e1, e2, e3] at hv'
      have e4 : (S2 v * S v - S1 v * S1 v) / S v ^ 2 = S2 v / S v - (S1 v / S v) ^ 2 := by
        have := (hSpos v).ne'; field_simp
      rw [e4]; linarith
  have h0 : (0 : ℝ) ∈ Set.Icc 0 γ := ⟨le_rfl, by linarith⟩
  have hγm : γ ∈ Set.Icc 0 γ := ⟨by linarith, le_rfl⟩
  have hγ0 : 0 < γ := by linarith
  have hA : 0 ≤ 1 - 1 / γ := by
    have : 1 / γ ≤ 1 := by rw [div_le_one hγ0]; linarith
    linarith
  have h3 : (1 - 1 / γ) * f 0 + (1 / γ) * f γ ≤ f 1 := by
    have := hconc.2 h0 hγm hA (show (0 : ℝ) ≤ 1 / γ by positivity) (show 1 - 1 / γ + 1 / γ = 1 by ring)
    simp only [smul_eq_mul] at this
    rwa [show (1 - 1 / γ) * 0 + 1 / γ * γ = 1 by rw [mul_zero, zero_add, one_div, inv_mul_cancel₀ hγ0.ne']] at this
  have fS : ∀ v, S v = ∑ i, a i ^ v * b i ^ (1 - v) := fun v =>
    Finset.sum_congr rfl fun i _ => hE_eq v i
  have hf0 : f 0 = Real.log (∑ i, b i) := by simp only [f, fS]; simp
  have hf1 : f 1 = Real.log (∑ i, a i) - M / 2 := by simp only [f, fS]; simp
  have hfγ : f γ = Real.log (∑ i, a i ^ γ * b i ^ (1 - γ)) - M * γ ^ 2 / 2 := by simp only [f, fS]
  rw [hf0, hf1, hfγ] at h3
  have e : γ * ((1 - 1 / γ) * Real.log (∑ i, b i) +
      1 / γ * (Real.log (∑ i, a i ^ γ * b i ^ (1 - γ)) - M * γ ^ 2 / 2)) =
      (γ - 1) * Real.log (∑ i, b i) + (Real.log (∑ i, a i ^ γ * b i ^ (1 - γ)) - M * γ ^ 2 / 2) := by
    first | (field_simp; ring) | field_simp | ring
  have h4 := mul_le_mul_of_nonneg_left h3 hγ0.le
  rw [e] at h4
  nlinarith [h4]

/-- Weighted Minkowski on a finite set: `Σ T (y+z)² ≤ (B₁+B₂)²` from `Σ T y² ≤ B₁²`, `Σ T z² ≤ B₂²`. -/
theorem weighted_add_sq_le {ι : Type*} (S : Finset ι) (T y z : ι → ℝ) (hT : ∀ i ∈ S, 0 ≤ T i)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hy : ∑ i ∈ S, T i * y i ^ 2 ≤ B₁ ^ 2)
    (hz : ∑ i ∈ S, T i * z i ^ 2 ≤ B₂ ^ 2) :
    ∑ i ∈ S, T i * (y i + z i) ^ 2 ≤ (B₁ + B₂) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (T i) * y i)
    (fun i => Real.sqrt (T i) * z i)
  have hsq : ∀ i ∈ S, Real.sqrt (T i) ^ 2 = T i := fun i hi => Real.sq_sqrt (hT i hi)
  have e1 : ∑ i ∈ S, (Real.sqrt (T i) * y i) * (Real.sqrt (T i) * z i) = ∑ i ∈ S, T i * (y i * z i) :=
    Finset.sum_congr rfl fun i hi => by
      rw [show Real.sqrt (T i) * y i * (Real.sqrt (T i) * z i) = Real.sqrt (T i) ^ 2 * (y i * z i) by ring,
        hsq i hi]
  have e2 : ∑ i ∈ S, (Real.sqrt (T i) * y i) ^ 2 = ∑ i ∈ S, T i * y i ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow, hsq i hi]
  have e3 : ∑ i ∈ S, (Real.sqrt (T i) * z i) ^ 2 = ∑ i ∈ S, T i * z i ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow, hsq i hi]
  rw [e1, e2, e3] at hcs
  have hy0 : 0 ≤ ∑ i ∈ S, T i * y i ^ 2 := Finset.sum_nonneg fun i hi => mul_nonneg (hT i hi) (sq_nonneg _)
  have hz0 : 0 ≤ ∑ i ∈ S, T i * z i ^ 2 := Finset.sum_nonneg fun i hi => mul_nonneg (hT i hi) (sq_nonneg _)
  have hprod : (∑ i ∈ S, T i * (y i * z i)) ^ 2 ≤ (B₁ * B₂) ^ 2 := by
    calc _ ≤ (∑ i ∈ S, T i * y i ^ 2) * ∑ i ∈ S, T i * z i ^ 2 := hcs
      _ ≤ B₁ ^ 2 * B₂ ^ 2 := mul_le_mul hy hz hz0 (sq_nonneg _)
      _ = (B₁ * B₂) ^ 2 := by ring
  have hxy : ∑ i ∈ S, T i * (y i * z i) ≤ B₁ * B₂ := by
    exact (abs_le_of_sq_le_sq' hprod (mul_nonneg hB₁ hB₂)).2
  have e4 : ∑ i ∈ S, T i * (y i + z i) ^ 2 =
      ∑ i ∈ S, T i * y i ^ 2 + 2 * ∑ i ∈ S, T i * (y i * z i) + ∑ i ∈ S, T i * z i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e4]; nlinarith

/-- Completing the square (algebraic): with `R = t²/s²`, `d = mixD t s v`, `c_v = mixCenter`,
`-(1/t)²(z-c)²/2 + (1/s)²(z-c⁰)²/2 = a₁ u + a₂ u² + κ`, `u = z - c_v`,
`a₁ = R Δ/(d t)`, `a₂ = (R-1)/(2t²)`, `Δ = (c-c⁰)/t`. -/
theorem log_ratio_quadratic (c c₀ t s v : ℝ) (ht : t ≠ 0) (hs : s ≠ 0) (hd : mixD t s v ≠ 0)
    (x : ℝ) :
    -((1 / t) ^ 2 * (x - c) ^ 2) / 2 + (1 / s) ^ 2 * (x - c₀) ^ 2 / 2 =
      (t ^ 2 / s ^ 2) * ((c - c₀) / t) / (mixD t s v * t) * (x - mixCenter c c₀ t s v) +
      (t ^ 2 / s ^ 2 - 1) / (2 * t ^ 2) * (x - mixCenter c c₀ t s v) ^ 2 +
      (-((1 / t) ^ 2 * (mixCenter c c₀ t s v - c) ^ 2) / 2 +
        (1 / s) ^ 2 * (mixCenter c c₀ t s v - c₀) ^ 2 / 2) := by
  have e : mixD t s v = (s ^ 2 * v + t ^ 2 - t ^ 2 * v) / s ^ 2 := by
    unfold mixD; field_simp; ring
  have hd' : s ^ 2 * v + t ^ 2 - t ^ 2 * v ≠ 0 := by
    rw [e] at hd; exact (div_ne_zero_iff.1 hd).1
  unfold mixCenter
  rw [e]
  field_simp
  ring

theorem log_discreteGaussian (c v : ℝ) (hv : v ≠ 0) (z : ℤ) :
    Real.log (discreteGaussian c v z) = -(v ^ 2 * ((z : ℝ) - c) ^ 2) / 2 - Real.log (gaussNorm c v) := by
  unfold discreteGaussian gaussWeight
  rw [Real.log_div (Real.exp_pos _).ne' (gaussNorm_pos hv).ne', Real.log_exp]

/-- `D ≤ d_v` for `0 ≤ v ≤ γ` (`gaussian.tex` §`sec:adaptive-proof`). -/
theorem D_le_mixD (k : Consts) (t s v : ℝ) (hR : |t ^ 2 / s ^ 2 - 1| ≤ k.ε) (hv0 : 0 ≤ v)
    (hvγ : v ≤ k.γ) : k.D ≤ mixD t s v := by
  unfold Consts.D mixD
  have hε : 0 ≤ k.ε := (abs_nonneg _).trans hR
  have h1 : |v - 1| ≤ max 1 (k.γ - 1) := by
    rw [abs_le]; constructor
    · have := le_max_left 1 (k.γ - 1); linarith
    · have := le_max_right 1 (k.γ - 1); linarith
  have h2 : (v - 1) * (t ^ 2 / s ^ 2 - 1) ≤ max 1 (k.γ - 1) * k.ε := by
    calc (v - 1) * (t ^ 2 / s ^ 2 - 1) ≤ |(v - 1) * (t ^ 2 / s ^ 2 - 1)| := le_abs_self _
      _ = |v - 1| * |t ^ 2 / s ^ 2 - 1| := abs_mul _ _
      _ ≤ max 1 (k.γ - 1) * k.ε := mul_le_mul h1 hR (abs_nonneg _) (by positivity)
  linarith

set_option maxHeartbeats 1000000 in
/-- Local likelihood variance by the triangle inequality in the tilted distribution. -/
theorem prefix_var_sharp (k : Consts) (X : PrefixData) (h : List ℤ) (v : ℝ) (hv0 : 0 ≤ v)
    (hvγ : v ≤ k.γ) (hτ1 : k.τ < 1)
    (hK : Real.exp (k.γ * k.ℓ) / (1 - k.τ) ≤ k.K) (hD : 0 < k.D) (hSne : (X.S h).Nonempty)
    (hw : ∀ z ∈ X.S h, Real.exp (-k.ℓ) ≤ X.w h z ∧ X.w h z ≤ 1)
    (hs : 0 < X.s h) (hR : |X.R h - 1| ≤ k.ε)
    (hsigma : 5 / 4 ≤ X.t h / Real.sqrt (mixD (X.t h) (X.s h) v))
    (ht : 0 < X.t h)
    (htilt : 1 - k.τ ≤ ∑ z ∈ X.S h, X.mixGauss h v z) :
    (∑ z ∈ X.S h, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v) *
        (Real.log (X.vKernel h z) - Real.log (X.pKernel h z)) ^ 2) /
        (∑ z ∈ X.S h, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v)) -
      ((∑ z ∈ X.S h, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v) *
        (Real.log (X.vKernel h z) - Real.log (X.pKernel h z))) /
        (∑ z ∈ X.S h, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v))) ^ 2 ≤
      (Real.sqrt (k.K * gaussC2 * (1 + k.ε) ^ 2 / k.D ^ 3) * |X.Δ h| +
        (k.ε * Real.sqrt (k.K * gaussC4) / (2 * k.D) + k.ℓ / 2)) ^ 2 := by
  classical
  -- names
  set S := X.S h with hSdef
  set t := X.t h with htdef
  set s := X.s h with hsdef
  set c := X.c h with hcdef
  set c0 := X.c0 h with hc0def
  set w := X.w h with hwdef
  have hR' : |t ^ 2 / s ^ 2 - 1| ≤ k.ε := hR
  have hε : 0 ≤ k.ε := (abs_nonneg _).trans hR
  obtain ⟨z0, hz0⟩ := hSne
  have hℓ : 0 ≤ k.ℓ := by
    have := (hw z0 hz0).1.trans (hw z0 hz0).2
    have h2 : -k.ℓ ≤ 0 := by
      by_contra hc; push_neg at hc
      have := Real.one_lt_exp_iff.2 hc; linarith
    linarith
  set d := mixD t s v with hddef
  have hdD : k.D ≤ d := D_le_mixD k t s v hR' hv0 hvγ
  have hd : 0 < d := lt_of_lt_of_le hD hdD
  set σ := t / Real.sqrt d with hσdef
  have hσ : 5 / 4 ≤ σ := hsigma
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hσ2 : σ ^ 2 = t ^ 2 / d := by rw [hσdef, div_pow, Real.sq_sqrt hd.le]
  set cv := mixCenter c c0 t s v with hcvdef
  set iw := mixIsigma t s v with hiwdef
  have hiw : 1 / σ = iw := by rw [hσdef, hiwdef, mixIsigma, one_div_div]
  have hiw0 : iw ≠ 0 := by rw [← hiw]; exact one_div_ne_zero (by positivity)
  set G : ℤ → ℝ := fun z => discreteGaussian cv iw z with hGdef
  have hG : ∀ z, X.mixGauss h v z = G z := fun z => rfl
  have hGpos : ∀ z, 0 < G z := fun z => discreteGaussian_pos hiw0 z
  have ht0 : (1 / t) ≠ 0 := one_div_ne_zero ht.ne'
  have hs0 : (1 / s) ≠ 0 := one_div_ne_zero hs.ne'
  -- the tilt: q = cst * w^v * G on S
  obtain ⟨hsumm, hmix⟩ := discreteGaussian_mix c c0 t s v ht hs hd
  set Zt := ∑' y : ℤ, discreteGaussian c (1 / t) y ^ v * discreteGaussian c0 (1 / s) y ^ (1 - v)
    with hZt
  have hZtpos : 0 < Zt := hsumm.tsum_pos (fun y => mul_nonneg
    (Real.rpow_nonneg (discreteGaussian_pos ht0 y).le _)
    (Real.rpow_nonneg (discreteGaussian_pos hs0 y).le _)) 0
    (mul_pos (Real.rpow_pos_of_pos (discreteGaussian_pos ht0 0) _)
      (Real.rpow_pos_of_pos (discreteGaussian_pos hs0 0) _))
  have hwpos : ∀ z ∈ S, 0 < w z := fun z hz => lt_of_lt_of_le (Real.exp_pos _) (hw z hz).1
  set Zv := ∑ y ∈ S, X.vWeight h y with hZv
  have hvW : ∀ z ∈ S, X.vWeight h z = w z * discreteGaussian c (1 / t) z := fun z hz => by
    simp [PrefixData.vWeight, show z ∈ X.S h from hz, hwdef, hcdef, htdef]
  have hZvpos : 0 < Zv := Finset.sum_pos (fun y hy => by
    rw [hvW y hy]; exact mul_pos (hwpos y hy) (discreteGaussian_pos ht0 y)) ⟨z0, hz0⟩
  have hV : ∀ z ∈ S, X.vKernel h z = w z * discreteGaussian c (1 / t) z / Zv := fun z hz => by
    show X.vWeight h z / ∑ y ∈ X.S h, X.vWeight h y = _
    rw [hvW z hz]
  have hVpos : ∀ z ∈ S, 0 < X.vKernel h z := fun z hz => by
    rw [hV z hz]; exact div_pos (mul_pos (hwpos z hz) (discreteGaussian_pos ht0 z)) hZvpos
  have hPdef : ∀ z, X.pKernel h z = discreteGaussian c0 (1 / s) z := fun z => rfl
  have hPpos : ∀ z, 0 < X.pKernel h z := fun z => discreteGaussian_pos hs0 z
  set cst := Zt / Zv ^ v with hcst
  have hcstpos : 0 < cst := div_pos hZtpos (Real.rpow_pos_of_pos hZvpos _)
  have hq : ∀ z ∈ S, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v) = cst * (w z ^ v * G z) := by
    intro z hz
    have hm := hmix z
    rw [div_eq_iff hZtpos.ne'] at hm
    rw [hV z hz, hPdef, Real.div_rpow (mul_nonneg (hwpos z hz).le (discreteGaussian_pos ht0 z).le)
      hZvpos.le, Real.mul_rpow (hwpos z hz).le (discreteGaussian_pos ht0 z).le]
    have e : w z ^ v * discreteGaussian c (1 / t) z ^ v / Zv ^ v * discreteGaussian c0 (1 / s) z ^ (1 - v)
        = w z ^ v * (discreteGaussian c (1 / t) z ^ v * discreteGaussian c0 (1 / s) z ^ (1 - v)) / Zv ^ v := by
      ring
    rw [e, hm, hcst]
    simp only [hGdef, hcvdef, hiwdef]
    ring
  -- normalised weights
  set A := ∑ z ∈ S, w z ^ v * G z with hA
  have hwv_lo : ∀ z ∈ S, Real.exp (-(v * k.ℓ)) ≤ w z ^ v := by
    intro z hz
    have := Real.rpow_le_rpow (Real.exp_pos _).le (hw z hz).1 hv0
    rwa [← Real.exp_mul, show -k.ℓ * v = -(v * k.ℓ) by ring] at this
  have hwv_hi : ∀ z ∈ S, w z ^ v ≤ 1 := fun z hz => Real.rpow_le_one (hwpos z hz).le (hw z hz).2 hv0
  have hA_lo : Real.exp (-(v * k.ℓ)) * (1 - k.τ) ≤ A := by
    calc Real.exp (-(v * k.ℓ)) * (1 - k.τ) ≤ Real.exp (-(v * k.ℓ)) * ∑ z ∈ S, G z :=
          mul_le_mul_of_nonneg_left (by simpa [hG] using htilt) (Real.exp_pos _).le
      _ = ∑ z ∈ S, Real.exp (-(v * k.ℓ)) * G z := Finset.mul_sum _ _ _
      _ ≤ A := Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hwv_lo z hz) (hGpos z).le
  have hApos : 0 < A := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (by linarith)) hA_lo
  set Tn : ℤ → ℝ := fun z => w z ^ v * G z / A with hTn
  have hTn0 : ∀ z ∈ S, 0 ≤ Tn z := fun z hz =>
    div_nonneg (mul_nonneg (Real.rpow_nonneg (hwpos z hz).le _) (hGpos z).le) hApos.le
  have hTn1 : ∑ z ∈ S, Tn z = 1 := by
    rw [hTn]; simp only; rw [← Finset.sum_div, ← hA, div_self hApos.ne']
  have hKpos : 0 ≤ k.K := le_trans (div_nonneg (Real.exp_pos _).le (by linarith)) hK
  have hdom : ∀ z ∈ S, Tn z ≤ k.K * G z := by
    intro z hz
    have h1 : Tn z ≤ G z / (Real.exp (-(v * k.ℓ)) * (1 - k.τ)) := by
      rw [hTn]
      calc w z ^ v * G z / A ≤ 1 * G z / A :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hwv_hi z hz) (hGpos z).le) hApos.le
        _ ≤ G z / (Real.exp (-(v * k.ℓ)) * (1 - k.τ)) := by
            rw [one_mul]
            exact div_le_div_of_nonneg_left (hGpos z).le (mul_pos (Real.exp_pos _) (by linarith)) hA_lo
    have h2 : G z / (Real.exp (-(v * k.ℓ)) * (1 - k.τ)) = Real.exp (v * k.ℓ) / (1 - k.τ) * G z := by
      rw [Real.exp_neg]; field_simp
    have h3 : Real.exp (v * k.ℓ) / (1 - k.τ) ≤ k.K := by
      refine le_trans ?_ hK
      apply div_le_div_of_nonneg_right _ (by linarith)
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hvγ hℓ)
    calc Tn z ≤ _ := h1
      _ = _ := h2
      _ ≤ k.K * G z := mul_le_mul_of_nonneg_right h3 (hGpos z).le
  -- moments from Lemma `lem:gaussian-moments` under domination
  set H : ℤ → ℝ := fun z => if z ∈ S then Tn z else 0 with hH
  have hH0 : ∀ z, 0 ≤ H z := fun z => by simp only [hH]; split_ifs with hz; exact hTn0 z hz; exact le_rfl
  have hHdom : ∀ z, H z ≤ k.K * discreteGaussian cv (1 / σ) z := by
    intro z; rw [hiw]; simp only [hH]; split_ifs with hz
    · exact hdom z hz
    · exact mul_nonneg hKpos (hGpos z).le
  obtain ⟨-, -, hm2, hm4⟩ := dominated_moment_bounds cv σ k.K H hσ hH0 hHdom
  have hfin : ∀ (n : ℕ), ∑' z : ℤ, ((z : ℝ) - cv) ^ n * H z = ∑ z ∈ S, Tn z * ((z : ℝ) - cv) ^ n := by
    intro n
    rw [tsum_eq_sum (s := S)]
    · exact Finset.sum_congr rfl fun z hz => by simp [hH, hz, mul_comm]
    · intro z hz; simp [hH, hz]
  rw [hfin 2] at hm2
  rw [hfin 4] at hm4
  -- the log ratio
  set a1 := (t ^ 2 / s ^ 2) * ((c - c0) / t) / (d * t) with ha1
  set a2 := (t ^ 2 / s ^ 2 - 1) / (2 * t ^ 2) with ha2
  set Y : ℤ → ℝ := fun z => a1 * ((z : ℝ) - cv) + (a2 * ((z : ℝ) - cv) ^ 2 + (Real.log (w z) + k.ℓ / 2))
    with hY
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, ∀ z ∈ S,
      Real.log (X.vKernel h z) - Real.log (X.pKernel h z) = Y z + κ := by
    refine ⟨-((1 / t) ^ 2 * (cv - c) ^ 2) / 2 + (1 / s) ^ 2 * (cv - c0) ^ 2 / 2 -
      Real.log (gaussNorm c (1 / t)) - Real.log Zv + Real.log (gaussNorm c0 (1 / s)) - k.ℓ / 2, ?_⟩
    intro z hz
    rw [hV z hz, hPdef, Real.log_div (mul_pos (hwpos z hz) (discreteGaussian_pos ht0 z)).ne'
      hZvpos.ne', Real.log_mul (hwpos z hz).ne' (discreteGaussian_pos ht0 z).ne',
      log_discreteGaussian c (1 / t) ht0 z, log_discreteGaussian c0 (1 / s) hs0 z]
    have hq2 := log_ratio_quadratic c c0 t s v ht.ne' hs.ne' hd.ne' (z : ℝ)
    simp only [hY, ha1, ha2, hcvdef, hddef]
    linarith [hq2]
  -- rewrite the goal through the normalised weights
  have hQ : ∑ z ∈ S, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v) = cst * A := by
    rw [hA, Finset.mul_sum]; exact Finset.sum_congr rfl fun z hz => hq z hz
  have hQpos : 0 < cst * A := mul_pos hcstpos hApos
  have hnorm : ∀ (F : ℤ → ℝ), (∑ z ∈ S, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v) * F z) /
      (∑ z ∈ S, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v)) = ∑ z ∈ S, Tn z * F z := by
    intro F
    rw [hQ, Finset.sum_div]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hq z hz, hTn]; field_simp
  rw [hnorm (fun z => (Real.log (X.vKernel h z) - Real.log (X.pKernel h z)) ^ 2),
    hnorm (fun z => Real.log (X.vKernel h z) - Real.log (X.pKernel h z))]
  have e5 : ∑ z ∈ S, Tn z * (Real.log (X.vKernel h z) - Real.log (X.pKernel h z)) ^ 2 =
      ∑ z ∈ S, Tn z * (Y z + κ) ^ 2 := Finset.sum_congr rfl fun z hz => by rw [hκ z hz]
  have e6 : ∑ z ∈ S, Tn z * (Real.log (X.vKernel h z) - Real.log (X.pKernel h z)) =
      ∑ z ∈ S, Tn z * (Y z + κ) := Finset.sum_congr rfl fun z hz => by rw [hκ z hz]
  rw [e5, e6]
  -- variance ≤ second moment of Y
  have hvar : ∑ z ∈ S, Tn z * (Y z + κ) ^ 2 - (∑ z ∈ S, Tn z * (Y z + κ)) ^ 2 ≤ ∑ z ∈ S, Tn z * Y z ^ 2 := by
    have e1 : ∑ z ∈ S, Tn z * (Y z + κ) ^ 2 =
        ∑ z ∈ S, Tn z * Y z ^ 2 + 2 * κ * ∑ z ∈ S, Tn z * Y z + κ ^ 2 * ∑ z ∈ S, Tn z := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    have e2 : ∑ z ∈ S, Tn z * (Y z + κ) = ∑ z ∈ S, Tn z * Y z + κ * ∑ z ∈ S, Tn z := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e1, e2, hTn1]
    nlinarith [sq_nonneg (∑ z ∈ S, Tn z * Y z)]
  refine hvar.trans ?_
  -- the three moment bounds
  have hRle : t ^ 2 / s ^ 2 ≤ 1 + k.ε := by have := (abs_le.1 hR').2; linarith
  have hR0 : 0 ≤ t ^ 2 / s ^ 2 := by positivity
  have hb1 : ∑ z ∈ S, Tn z * (a1 * ((z : ℝ) - cv)) ^ 2 ≤
      k.K * gaussC2 * (1 + k.ε) ^ 2 / k.D ^ 3 * X.Δ h ^ 2 := by
    have e : ∑ z ∈ S, Tn z * (a1 * ((z : ℝ) - cv)) ^ 2 = a1 ^ 2 * ∑ z ∈ S, Tn z * ((z : ℝ) - cv) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [e]
    calc a1 ^ 2 * ∑ z ∈ S, Tn z * ((z : ℝ) - cv) ^ 2 ≤ a1 ^ 2 * (k.K * gaussC2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hm2 (sq_nonneg _)
      _ = k.K * gaussC2 * (t ^ 2 / s ^ 2) ^ 2 / d ^ 3 * X.Δ h ^ 2 := by
          rw [hσ2, ha1]; simp only [PrefixData.Δ, ← hcdef, ← hc0def, ← htdef]; field_simp
      _ ≤ k.K * gaussC2 * (1 + k.ε) ^ 2 / k.D ^ 3 * X.Δ h ^ 2 := by
          have hC2 : 0 ≤ k.K * gaussC2 := mul_nonneg hKpos (by unfold gaussC2; positivity)
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          rw [mul_div_assoc, mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ hC2
          exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hR0 hRle 2) (by positivity)
            (pow_le_pow_left₀ hD.le hdD 3)
  set B1 := k.ε * Real.sqrt (k.K * gaussC4) / (2 * k.D) with hB1
  have hC4 : 0 ≤ k.K * gaussC4 := mul_nonneg hKpos (by unfold gaussC4; positivity)
  have hB1nn : 0 ≤ B1 := by positivity
  have hb2 : ∑ z ∈ S, Tn z * (a2 * ((z : ℝ) - cv) ^ 2) ^ 2 ≤ B1 ^ 2 := by
    have e : ∑ z ∈ S, Tn z * (a2 * ((z : ℝ) - cv) ^ 2) ^ 2 = a2 ^ 2 * ∑ z ∈ S, Tn z * ((z : ℝ) - cv) ^ 4 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [e]
    calc a2 ^ 2 * ∑ z ∈ S, Tn z * ((z : ℝ) - cv) ^ 4 ≤ a2 ^ 2 * (k.K * gaussC4 * σ ^ 4) :=
          mul_le_mul_of_nonneg_left hm4 (sq_nonneg _)
      _ = (t ^ 2 / s ^ 2 - 1) ^ 2 * (k.K * gaussC4) / (4 * d ^ 2) := by
          rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ2, ha2]; field_simp; ring
      _ ≤ k.ε ^ 2 * (k.K * gaussC4) / (4 * k.D ^ 2) := by
          apply div_le_div₀ (by positivity) _ (by positivity)
            (by have := pow_le_pow_left₀ hD.le hdD 2; linarith)
          apply mul_le_mul_of_nonneg_right _ hC4
          have := abs_le.1 hR'; exact sq_le_sq' this.1 this.2
      _ = B1 ^ 2 := by rw [hB1, div_pow, mul_pow, Real.sq_sqrt hC4]; ring
  have hb3 : ∑ z ∈ S, Tn z * (Real.log (w z) + k.ℓ / 2) ^ 2 ≤ (k.ℓ / 2) ^ 2 := by
    calc ∑ z ∈ S, Tn z * (Real.log (w z) + k.ℓ / 2) ^ 2 ≤ ∑ z ∈ S, Tn z * (k.ℓ / 2) ^ 2 := by
          refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (hTn0 z hz)
          have h1 : -k.ℓ ≤ Real.log (w z) := by
            have := Real.log_le_log (Real.exp_pos _) (hw z hz).1; rwa [Real.log_exp] at this
          have h2 : Real.log (w z) ≤ 0 := Real.log_nonpos (hwpos z hz).le (hw z hz).2
          have h3 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ Real.log (w z) + k.ℓ) h2
          have e : (Real.log (w z) + k.ℓ / 2) ^ 2 =
              (k.ℓ / 2) ^ 2 + (Real.log (w z) + k.ℓ) * Real.log (w z) := by ring
          rw [e]; linarith
      _ = (k.ℓ / 2) ^ 2 := by rw [← Finset.sum_mul, hTn1, one_mul]
  have hmink := weighted_add_sq_le S Tn (fun z => a2 * ((z : ℝ) - cv) ^ 2)
    (fun z => Real.log (w z) + k.ℓ / 2) hTn0 hB1nn (by positivity) hb2 hb3
  have hcoef : 0 ≤ k.K * gaussC2 * (1+k.ε)^2 / k.D^3 := by
    have hC2 : 0 ≤ gaussC2 := by unfold gaussC2; positivity
    positivity
  have hab : (Real.sqrt (k.K * gaussC2 * (1+k.ε)^2 / k.D^3) * |X.Δ h|)^2 =
      k.K * gaussC2 * (1+k.ε)^2 / k.D^3 * X.Δ h^2 := by
    rw [mul_pow, Real.sq_sqrt hcoef, sq_abs]
  exact weighted_add_sq_le S Tn (fun z => a1 * ((z:ℝ)-cv))
    (fun z => a2 * ((z:ℝ)-cv)^2 + (Real.log (w z) + k.ℓ/2)) hTn0
    (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (add_nonneg hB1nn (by positivity))
    (hb1.trans_eq hab.symm) hmink

theorem vKernel_pos (X : PrefixData) (h : List ℤ) (ht : 0 < X.t h) (hSne : (X.S h).Nonempty)
    (hw : ∀ z ∈ X.S h, 0 < X.w h z) : ∀ z ∈ X.S h, 0 < X.vKernel h z := by
  have ht0 : (1 / X.t h) ≠ 0 := one_div_ne_zero ht.ne'
  have hvW : ∀ z ∈ X.S h, 0 < X.vWeight h z := fun z hz => by
    simp only [PrefixData.vWeight, if_pos hz]
    exact mul_pos (hw z hz) (discreteGaussian_pos ht0 z)
  have hZ : 0 < ∑ y ∈ X.S h, X.vWeight h y := Finset.sum_pos hvW hSne
  intro z hz
  exact div_pos (hvW z hz) hZ

theorem vKernel_sum (X : PrefixData) (h : List ℤ) (ht : 0 < X.t h) (hSne : (X.S h).Nonempty)
    (hw : ∀ z ∈ X.S h, 0 < X.w h z) : ∑ z ∈ X.S h, X.vKernel h z = 1 := by
  have ht0 : (1 / X.t h) ≠ 0 := one_div_ne_zero ht.ne'
  have hvW : ∀ z ∈ X.S h, 0 < X.vWeight h z := fun z hz => by
    simp only [PrefixData.vWeight, if_pos hz]
    exact mul_pos (hw z hz) (discreteGaussian_pos ht0 z)
  have hZ : 0 < ∑ y ∈ X.S h, X.vWeight h y := Finset.sum_pos hvW hSne
  simp only [PrefixData.vKernel]
  rw [← Finset.sum_div, div_self hZ.ne']

theorem vKernel_zero (X : PrefixData) (h : List ℤ) (z : ℤ) (hz : z ∉ X.S h) : X.vKernel h z = 0 := by
  simp [PrefixData.vKernel, PrefixData.vWeight, hz]

theorem t_ge_of_sigma (X : PrefixData) (h : List ℤ) {γ : ℝ} (hγ : 1 < γ)
    (hsigma : ∀ v : ℝ, 0 ≤ v → v ≤ γ → 5 / 4 ≤ X.t h / Real.sqrt (mixD (X.t h) (X.s h) v)) :
    5 / 4 ≤ X.t h := by
  have := hsigma 1 zero_le_one hγ.le
  simpa [mixD] using this

/-- Curvature of the log likelihood at a fixed prefix bounds its conditional moment. -/
theorem prefix_moment_of_curvature (k : Consts) (X : PrefixData) (h : List ℤ)
    (hγ : 1 < k.γ) (M : ℝ)
    (htail : Real.exp (-k.tStar) ≤ ∑ z ∈ X.S h, X.pKernel h z)
    (hw : ∀ z ∈ X.S h, Real.exp (-k.ℓ) ≤ X.w h z ∧ X.w h z ≤ 1)
    (hs : 0 < X.s h)
    (hsigma : ∀ v : ℝ, 0 ≤ v → v ≤ k.γ → 5 / 4 ≤ X.t h / Real.sqrt (mixD (X.t h) (X.s h) v))
    (hvar : ∀ v : ℝ, 0 < v → v < k.γ →
      (∑ z ∈ X.S h, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v) *
        (Real.log (X.vKernel h z) - Real.log (X.pKernel h z)) ^ 2) /
        (∑ z ∈ X.S h, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v)) -
      ((∑ z ∈ X.S h, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v) *
        (Real.log (X.vKernel h z) - Real.log (X.pKernel h z))) /
        (∑ z ∈ X.S h, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v))) ^ 2 ≤ M) :
    ∑ z ∈ X.S h, X.vKernel h z ^ k.γ * X.pKernel h z ^ (1 - k.γ) ≤
      Real.exp (k.γ * (k.γ - 1) / 2 * M + (k.γ - 1) * k.tStar) := by
  classical
  have ht : 0 < X.t h := lt_of_lt_of_le (by norm_num) (t_ge_of_sigma X h hγ hsigma)
  have hSne : (X.S h).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at htail
    linarith [Real.exp_pos (-k.tStar)]
  have hwpos : ∀ z ∈ X.S h, 0 < X.w h z := fun z hz =>
    lt_of_lt_of_le (Real.exp_pos _) (hw z hz).1
  have hV := vKernel_pos X h ht hSne hwpos
  have hP : ∀ z, 0 < X.pKernel h z := fun z => discreteGaussian_pos (one_div_ne_zero hs.ne') z
  have : Nonempty (X.S h) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  have h3 := tilt_three_point (ι := X.S h) (fun i => X.vKernel h i) (fun i => X.pKernel h i)
    (fun i => hV i i.2) (fun i => hP i) hγ (M := M) (by
      intro v hv0 hvγ
      have := hvar v hv0 hvγ
      simpa only [Finset.sum_coe_sort (X.S h)
        (fun z => X.vKernel h z ^ v * X.pKernel h z ^ (1 - v) *
          (Real.log (X.vKernel h z) - Real.log (X.pKernel h z)) ^ 2),
        Finset.sum_coe_sort (X.S h) (fun z => X.vKernel h z ^ v * X.pKernel h z ^ (1 - v)),
        Finset.sum_coe_sort (X.S h) (fun z => X.vKernel h z ^ v * X.pKernel h z ^ (1 - v) *
          (Real.log (X.vKernel h z) - Real.log (X.pKernel h z)))] using this)
  rw [Finset.sum_coe_sort (X.S h) (fun z => X.vKernel h z ^ k.γ * X.pKernel h z ^ (1 - k.γ)),
    Finset.sum_coe_sort (X.S h) (fun z => X.vKernel h z),
    Finset.sum_coe_sort (X.S h) (fun z => X.pKernel h z),
    vKernel_sum X h ht hSne hwpos, Real.log_one, mul_zero, add_zero] at h3
  have hlogP : -k.tStar ≤ Real.log (∑ z ∈ X.S h, X.pKernel h z) := by
    have := Real.log_le_log (Real.exp_pos _) htail
    rwa [Real.log_exp] at this
  have hpos : 0 < ∑ z ∈ X.S h, X.vKernel h z ^ k.γ * X.pKernel h z ^ (1 - k.γ) :=
    Finset.sum_pos (fun z hz => mul_pos (Real.rpow_pos_of_pos (hV z hz) _)
      (Real.rpow_pos_of_pos (hP z) _)) hSne
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.2
  have hγ1 : 0 ≤ k.γ - 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hlogP hγ1]

/-- `-log(1-u) ≤ u/(1-u₀)` for `0 ≤ u ≤ u₀ < 1`. -/
theorem neg_log_one_sub_le_div {u u₀ : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ u₀) (hu₀ : u₀ < 1) :
    -Real.log (1 - u) ≤ u / (1 - u₀) := by
  have h1 : 0 < 1 - u := by linarith
  have h0 : 0 < 1 - u₀ := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos h1
  have e : 1 - (1 - u)⁻¹ = -(u / (1 - u)) := by field_simp; ring
  rw [e] at hl
  have h2 : u / (1 - u) ≤ u / (1 - u₀) := div_le_div_of_nonneg_left hu0 h0 (by linarith)
  linarith

theorem prodAlong_eq_prod (g : List ℤ → ℤ → ℝ) :
    ∀ (x pre : List ℤ), prodAlong g pre x =
      ∏ i ∈ Finset.range x.length, g (pre ++ x.take i) (x.getD i 0)
  | [], pre => by simp [prodAlong]
  | z :: zs, pre => by
    rw [prodAlong, prodAlong_eq_prod g zs (pre ++ [z]), List.length_cons, Finset.prod_range_succ']
    simp only [List.take_succ_cons, List.getD_cons_succ, List.take_zero, List.append_nil,
      List.getD_cons_zero, List.append_assoc, List.singleton_append]
    ring

theorem supported_take {α : Type} (S : List α → Set α) (pre x : List α) (hx : Supported S pre x)
    (j : ℕ) : Supported S pre (x.take j) := by
  intro i hi
  have hi' : i < x.length := by simp at hi; omega
  have := hx i hi'
  simp only [List.getElem_take, List.take_take]
  rwa [min_eq_left (by simp at hi; omega)]

theorem supported_getD (S : List ℤ → Set ℤ) (x : List ℤ) (hx : Supported S [] x) (i : ℕ)
    (hi : i < x.length) : x.getD i 0 ∈ S (x.take i) := by
  have := hx i hi
  simp only [List.nil_append] at this
  rwa [List.getD_eq_getElem _ _ hi]

theorem discreteGaussian_nonneg' (c v : ℝ) (z : ℤ) : 0 ≤ discreteGaussian c v z :=
  div_nonneg (gaussWeight_pos c v z).le (tsum_nonneg fun y => (gaussWeight_pos c v y).le)

set_option maxHeartbeats 1000000 in
/-- Domination of the normalised tilt by `K · G_{i,v}` (`gaussian.tex` §`sec:adaptive-proof`). -/
theorem tilt_dom (k : Consts) (X : PrefixData) (h : List ℤ) (v : ℝ) (hv0 : 0 ≤ v)
    (hvγ : v ≤ k.γ) (hτ1 : k.τ < 1)
    (hK : Real.exp (k.γ * k.ℓ) / (1 - k.τ) ≤ k.K) (hD : 0 < k.D) (hSne : (X.S h).Nonempty)
    (hw : ∀ z ∈ X.S h, Real.exp (-k.ℓ) ≤ X.w h z ∧ X.w h z ≤ 1)
    (hs : 0 < X.s h) (hR : |X.R h - 1| ≤ k.ε) (ht : 0 < X.t h)
    (htilt : 1 - k.τ ≤ ∑ z ∈ X.S h, X.mixGauss h v z) (z : ℤ) (hz : z ∈ X.S h) :
    X.vKernel h z ^ v * X.pKernel h z ^ (1 - v) /
        (∑ y ∈ X.S h, X.vKernel h y ^ v * X.pKernel h y ^ (1 - v)) ≤ k.K * X.mixGauss h v z := by
  classical
  set S := X.S h with hSdef
  set t := X.t h with htdef
  set s := X.s h with hsdef
  set c := X.c h with hcdef
  set c0 := X.c0 h with hc0def
  set w := X.w h with hwdef
  have hR' : |t ^ 2 / s ^ 2 - 1| ≤ k.ε := hR
  obtain ⟨z0, hz0⟩ := hSne
  have hℓ : 0 ≤ k.ℓ := by
    have := (hw z0 hz0).1.trans (hw z0 hz0).2
    have h2 : -k.ℓ ≤ 0 := by
      by_contra hc; push_neg at hc
      have := Real.one_lt_exp_iff.2 hc; linarith
    linarith
  set d := mixD t s v with hddef
  have hdD : k.D ≤ d := D_le_mixD k t s v hR' hv0 hvγ
  have hd : 0 < d := lt_of_lt_of_le hD hdD
  set cv := mixCenter c c0 t s v with hcvdef
  set iw := mixIsigma t s v with hiwdef
  have hiw0 : iw ≠ 0 := by
    rw [hiwdef, mixIsigma]; exact div_ne_zero (Real.sqrt_pos.2 hd).ne' ht.ne'
  set G : ℤ → ℝ := fun z => discreteGaussian cv iw z with hGdef
  have hG : ∀ z, X.mixGauss h v z = G z := fun z => rfl
  have hGpos : ∀ z, 0 < G z := fun z => discreteGaussian_pos hiw0 z
  have ht0 : (1 / t) ≠ 0 := one_div_ne_zero ht.ne'
  have hs0 : (1 / s) ≠ 0 := one_div_ne_zero hs.ne'
  obtain ⟨hsumm, hmix⟩ := discreteGaussian_mix c c0 t s v ht hs hd
  set Zt := ∑' y : ℤ, discreteGaussian c (1 / t) y ^ v * discreteGaussian c0 (1 / s) y ^ (1 - v)
    with hZt
  have hZtpos : 0 < Zt := hsumm.tsum_pos (fun y => mul_nonneg
    (Real.rpow_nonneg (discreteGaussian_pos ht0 y).le _)
    (Real.rpow_nonneg (discreteGaussian_pos hs0 y).le _)) 0
    (mul_pos (Real.rpow_pos_of_pos (discreteGaussian_pos ht0 0) _)
      (Real.rpow_pos_of_pos (discreteGaussian_pos hs0 0) _))
  have hwpos : ∀ z ∈ S, 0 < w z := fun z hz => lt_of_lt_of_le (Real.exp_pos _) (hw z hz).1
  set Zv := ∑ y ∈ S, X.vWeight h y with hZv
  have hvW : ∀ z ∈ S, X.vWeight h z = w z * discreteGaussian c (1 / t) z := fun z hz => by
    simp [PrefixData.vWeight, show z ∈ X.S h from hz, hwdef, hcdef, htdef]
  have hZvpos : 0 < Zv := Finset.sum_pos (fun y hy => by
    rw [hvW y hy]; exact mul_pos (hwpos y hy) (discreteGaussian_pos ht0 y)) ⟨z0, hz0⟩
  have hV : ∀ z ∈ S, X.vKernel h z = w z * discreteGaussian c (1 / t) z / Zv := fun z hz => by
    show X.vWeight h z / ∑ y ∈ X.S h, X.vWeight h y = _
    rw [hvW z hz]
  have hPdef : ∀ z, X.pKernel h z = discreteGaussian c0 (1 / s) z := fun z => rfl
  set cst := Zt / Zv ^ v with hcst
  have hcstpos : 0 < cst := div_pos hZtpos (Real.rpow_pos_of_pos hZvpos _)
  have hq : ∀ z ∈ S, X.vKernel h z ^ v * X.pKernel h z ^ (1 - v) = cst * (w z ^ v * G z) := by
    intro z hz
    have hm := hmix z
    rw [div_eq_iff hZtpos.ne'] at hm
    rw [hV z hz, hPdef, Real.div_rpow (mul_nonneg (hwpos z hz).le (discreteGaussian_pos ht0 z).le)
      hZvpos.le, Real.mul_rpow (hwpos z hz).le (discreteGaussian_pos ht0 z).le]
    have e : w z ^ v * discreteGaussian c (1 / t) z ^ v / Zv ^ v * discreteGaussian c0 (1 / s) z ^ (1 - v)
        = w z ^ v * (discreteGaussian c (1 / t) z ^ v * discreteGaussian c0 (1 / s) z ^ (1 - v)) / Zv ^ v := by
      ring
    rw [e, hm, hcst]
    simp only [hGdef, hcvdef, hiwdef]
    ring
  set A := ∑ z ∈ S, w z ^ v * G z with hA
  have hwv_lo : ∀ z ∈ S, Real.exp (-(v * k.ℓ)) ≤ w z ^ v := by
    intro z hz
    have := Real.rpow_le_rpow (Real.exp_pos _).le (hw z hz).1 hv0
    rwa [← Real.exp_mul, show -k.ℓ * v = -(v * k.ℓ) by ring] at this
  have hwv_hi : ∀ z ∈ S, w z ^ v ≤ 1 := fun z hz => Real.rpow_le_one (hwpos z hz).le (hw z hz).2 hv0
  have hA_lo : Real.exp (-(v * k.ℓ)) * (1 - k.τ) ≤ A := by
    calc Real.exp (-(v * k.ℓ)) * (1 - k.τ) ≤ Real.exp (-(v * k.ℓ)) * ∑ z ∈ S, G z :=
          mul_le_mul_of_nonneg_left (by simpa [hG] using htilt) (Real.exp_pos _).le
      _ = ∑ z ∈ S, Real.exp (-(v * k.ℓ)) * G z := Finset.mul_sum _ _ _
      _ ≤ A := Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hwv_lo z hz) (hGpos z).le
  have hApos : 0 < A := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (by linarith)) hA_lo
  have hQ : ∑ y ∈ S, X.vKernel h y ^ v * X.pKernel h y ^ (1 - v) = cst * A := by
    rw [hA, Finset.mul_sum]; exact Finset.sum_congr rfl fun y hy => hq y hy
  rw [hQ, hq z hz, hG, mul_div_mul_left _ _ hcstpos.ne']
  have h1 : w z ^ v * G z / A ≤ G z / (Real.exp (-(v * k.ℓ)) * (1 - k.τ)) := by
    calc w z ^ v * G z / A ≤ 1 * G z / A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hwv_hi z hz) (hGpos z).le) hApos.le
      _ ≤ G z / (Real.exp (-(v * k.ℓ)) * (1 - k.τ)) := by
          rw [one_mul]
          exact div_le_div_of_nonneg_left (hGpos z).le (mul_pos (Real.exp_pos _) (by linarith)) hA_lo
  have h2 : G z / (Real.exp (-(v * k.ℓ)) * (1 - k.τ)) = Real.exp (v * k.ℓ) / (1 - k.τ) * G z := by
    rw [Real.exp_neg]; field_simp
  have h3 : Real.exp (v * k.ℓ) / (1 - k.τ) ≤ k.K := by
    refine le_trans ?_ hK
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hvγ hℓ)
  calc w z ^ v * G z / A ≤ _ := h1
    _ = _ := h2
    _ ≤ k.K * G z := mul_le_mul_of_nonneg_right h3 (hGpos z).le

end FalconQ64.Math.Adaptive
