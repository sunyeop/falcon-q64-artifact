/-
The geometric mixture of two discrete Gaussians
(completing the square on `ℤ`) and the common omitted mass `τ` outside the forty offsets for a
center displaced by at most `η`.

Paper:
* `main_gaussian_transfer.tex` (`thm:adaptive-moment`): `R_i = t_i²/s_i²`,
  `Δ_i = (c_i - c_i⁰)/t_i`, `D = 1 - max(1,γ-1)ε`, "G_{i,v} be the Gaussian proportional to
  G_{t_i,c_i}^v G_{s_i,c_i⁰}^{1-v}"; `gaussian.tex` §`sec:adaptive-proof` (completing the square:
  standard deviation `t_i/√d_v`, center `c_i + (v-1)R_i t_i Δ_i/d_v`, `d_v = 1 - (v-1)(R_i - 1) ≥ D`).
* `composition.tex`: displacement `η = 2^-18`; the interpolated center lies in `[-η, 1+η]` in
  offset coordinates; the first omitted offsets `-20` and `21` are at distances summing to `41`,
  the nearer at least `a = 20 - η`, the farther at least `41/2`; `Z_* = √(2π)(1 - δ_θ)`,
  `vZ(v) ≥ Z_*`; `v e^{-d²v²/2}` decreases in `v` for `d ≥ a` since `aω > 1`; the farther first
  term is at most `1/16` of the nearer bound, successive terms decrease by at least `512`, so
    τ = (16ω/(15 Z_*)) exp(-a²ω²/2)   (`commonTail η ω`).
Here the offsets are `offsets = {-19, …, 20}` and the Gaussians are
`discreteGaussian c v` (reciprocal standard deviation `v`). Standard deviations `t, s` of Theorem `thm:adaptive-moment` enter as `1/t`, `1/s`.

No Rust function (pure math). Python counterpart: `checks/kernels/transfer.py::bounded_comparison`
(`eta`, `near`, `w`, `z0`, `tau`).
-/
import FalconQ64.Math.GaussianNormalizer
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace FalconQ64.Math

open Finset

/-! ### Geometric mixture `G_{t,c}^v G_{s,c⁰}^{1-v}` (completing the square) -/

/-- `d_v = 1 - (v-1)(R-1)`, `R = t²/s²` (`gaussian.tex` §`sec:adaptive-proof`). -/
noncomputable def mixD (t s v : ℝ) : ℝ := 1 - (v - 1) * (t ^ 2 / s ^ 2 - 1)

/-- Center of `G_{i,v}`: `c + (v-1)R tΔ/d_v = c + (v-1)R(c - c⁰)/d_v`. -/
noncomputable def mixCenter (c c₀ t s v : ℝ) : ℝ :=
  c + (v - 1) * (t ^ 2 / s ^ 2) * (c - c₀) / mixD t s v

/-- Reciprocal standard deviation of `G_{i,v}`: `√d_v / t` (standard deviation `t/√d_v`). -/
noncomputable def mixIsigma (t s v : ℝ) : ℝ := Real.sqrt (mixD t s v) / t

/-- Completing the square for two precisions `p₁ + p₂ ≠ 0` (proof helper). -/
private theorem complete_square (p1 p2 x c c₀ : ℝ) (h : p1 + p2 ≠ 0) :
    p1 * (x - c) ^ 2 + p2 * (x - c₀) ^ 2 =
      (p1 + p2) * (x - (p1 * c + p2 * c₀) / (p1 + p2)) ^ 2 + p1 * p2 / (p1 + p2) * (c - c₀) ^ 2 := by
  first | (field_simp; ring) | field_simp | ring

/-- Completing the square, unnormalised and exact: for `t, s > 0`, `d_v > 0`,
`w_{1/t,c}(z)^v w_{1/s,c⁰}(z)^{1-v} = e^{-v(1-v)(c-c⁰)²/(2 d_v s²)} · w_{√d_v/t, c_v}(z)`. -/
theorem gaussWeight_mix (c c₀ t s v : ℝ) (ht : 0 < t) (hs : 0 < s) (hd : 0 < mixD t s v)
    (z : ℤ) :
    gaussWeight c (1 / t) z ^ v * gaussWeight c₀ (1 / s) z ^ (1 - v) =
      Real.exp (-(v * (1 - v) * (c - c₀) ^ 2) / (2 * mixD t s v * s ^ 2)) *
        gaussWeight (mixCenter c c₀ t s v) (mixIsigma t s v) z := by
  have ht' : t ≠ 0 := ht.ne'
  have hs' : s ≠ 0 := hs.ne'
  have ht2 : t ^ 2 ≠ 0 := by positivity
  have hD0 : mixD t s v ≠ 0 := hd.ne'
  -- the precision of the mixture: `d_v/t² = v/t² + (1-v)/s²`
  have hP : mixD t s v / t ^ 2 = v / t ^ 2 + (1 - v) / s ^ 2 := by
    unfold mixD; first | (field_simp; ring) | field_simp | ring
  have hP0 : v / t ^ 2 + (1 - v) / s ^ 2 ≠ 0 := by rw [← hP]; exact div_ne_zero hD0 ht2
  -- the center of the mixture
  have hC : mixCenter c c₀ t s v =
      (v / t ^ 2 * c + (1 - v) / s ^ 2 * c₀) / (mixD t s v / t ^ 2) := by
    rw [show v / t ^ 2 * c + (1 - v) / s ^ 2 * c₀ =
      (v / t ^ 2 + (1 - v) / s ^ 2) * c + (1 - v) / s ^ 2 * (c₀ - c) by ring, ← hP]
    unfold mixCenter
    generalize mixD t s v = D at hD0 ⊢
    first | (field_simp; ring) | field_simp | ring
  -- the constant
  have hK : v / t ^ 2 * ((1 - v) / s ^ 2) / (mixD t s v / t ^ 2) =
      v * (1 - v) / (mixD t s v * s ^ 2) := by
    generalize mixD t s v = D at hD0 ⊢
    first | (field_simp; ring) | field_simp | ring
  have hsq0 := complete_square (v / t ^ 2) ((1 - v) / s ^ 2) (z : ℝ) c c₀ hP0
  rw [← hP] at hsq0
  have hsq : (Real.sqrt (mixD t s v) / t) ^ 2 = mixD t s v / t ^ 2 := by
    rw [div_pow, Real.sq_sqrt hd.le]
  unfold gaussWeight mixIsigma
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, hsq, ← Real.exp_add]
  congr 1
  rw [hC]
  have key : -((1 / t) ^ 2 * ((z : ℝ) - c) ^ 2) / 2 * v + -((1 / s) ^ 2 * ((z : ℝ) - c₀) ^ 2) / 2 * (1 - v) =
      -(v / t ^ 2 * ((z : ℝ) - c) ^ 2 + (1 - v) / s ^ 2 * ((z : ℝ) - c₀) ^ 2) / 2 := by ring
  rw [key, hsq0, hK]
  ring

/-- **Completing the square on `ℤ`** (`gaussian.tex` §`sec:adaptive-proof`): the normalised geometric
mixture `G_{t,c}^v G_{s,c⁰}^{1-v} / Σ(⋯)` is the discrete Gaussian of standard deviation `t/√d_v` and
center `c + (v-1)R tΔ/d_v`, for every real `v` with `d_v > 0`. -/
theorem discreteGaussian_mix (c c₀ t s v : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hd : 0 < mixD t s v) :
    Summable (fun z : ℤ =>
      discreteGaussian c (1 / t) z ^ v * discreteGaussian c₀ (1 / s) z ^ (1 - v)) ∧
    ∀ z : ℤ, discreteGaussian c (1 / t) z ^ v * discreteGaussian c₀ (1 / s) z ^ (1 - v) /
        (∑' y : ℤ, discreteGaussian c (1 / t) y ^ v * discreteGaussian c₀ (1 / s) y ^ (1 - v)) =
      discreteGaussian (mixCenter c c₀ t s v) (mixIsigma t s v) z := by
  have hv1 : (1 / t) ≠ 0 := by positivity
  have hv2 : (1 / s) ≠ 0 := by positivity
  have hw : mixIsigma t s v ≠ 0 := by
    unfold mixIsigma; exact div_ne_zero (Real.sqrt_pos.mpr hd).ne' ht.ne'
  have hN1 := gaussNorm_pos (c := c) hv1
  have hN2 := gaussNorm_pos (c := c₀) hv2
  have hM : 0 < gaussNorm c (1 / t) ^ v * gaussNorm c₀ (1 / s) ^ (1 - v) :=
    mul_pos (Real.rpow_pos_of_pos hN1 _) (Real.rpow_pos_of_pos hN2 _)
  have hκ : 0 < Real.exp (-(v * (1 - v) * (c - c₀) ^ 2) / (2 * mixD t s v * s ^ 2)) /
      (gaussNorm c (1 / t) ^ v * gaussNorm c₀ (1 / s) ^ (1 - v)) := div_pos (Real.exp_pos _) hM
  have hpt : ∀ z : ℤ, discreteGaussian c (1 / t) z ^ v * discreteGaussian c₀ (1 / s) z ^ (1 - v) =
      Real.exp (-(v * (1 - v) * (c - c₀) ^ 2) / (2 * mixD t s v * s ^ 2)) /
        (gaussNorm c (1 / t) ^ v * gaussNorm c₀ (1 / s) ^ (1 - v)) *
        gaussWeight (mixCenter c c₀ t s v) (mixIsigma t s v) z := by
    intro z
    unfold discreteGaussian
    rw [Real.div_rpow (gaussWeight_pos _ _ _).le hN1.le,
      Real.div_rpow (gaussWeight_pos _ _ _).le hN2.le, div_mul_div_comm,
      gaussWeight_mix c c₀ t s v ht hs hd z]
    ring
  refine ⟨((gaussWeight_summable hw).mul_left _).congr (fun z => (hpt z).symm), fun z => ?_⟩
  rw [hpt z, tsum_congr hpt, tsum_mul_left, mul_div_mul_left _ _ hκ.ne']
  rfl

/-- End points: `G_{i,0} = G_{s,c⁰}` (`t, s > 0`). -/
theorem mix_at_zero (c c₀ t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    mixD t s 0 = t ^ 2 / s ^ 2 ∧ mixCenter c c₀ t s 0 = c₀ ∧ mixIsigma t s 0 = 1 / s := by
  have hR : mixD t s 0 = t ^ 2 / s ^ 2 := by unfold mixD; ring
  have hR0 : t ^ 2 / s ^ 2 ≠ 0 := by positivity
  refine ⟨hR, ?_, ?_⟩
  · unfold mixCenter; rw [hR]; field_simp; ring
  · unfold mixIsigma
    rw [hR, show t ^ 2 / s ^ 2 = (t / s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp

/-- `D ≤ d_v ≤ 2 - D` on `0 ≤ v ≤ γ` when `|R - 1| ≤ ε` (`gaussian.tex` §`sec:adaptive-proof`,
`D = 1 - max(1, γ-1)ε`). -/
theorem mixD_bounds (t s v γ ε : ℝ) (hε : |t ^ 2 / s ^ 2 - 1| ≤ ε) (hv0 : 0 ≤ v)
    (hvγ : v ≤ γ) :
    1 - max 1 (γ - 1) * ε ≤ mixD t s v ∧ mixD t s v ≤ 1 + max 1 (γ - 1) * ε := by
  have hM : |v - 1| ≤ max 1 (γ - 1) := abs_le.mpr
    ⟨by have := le_max_left 1 (γ - 1); linarith, by have := le_max_right 1 (γ - 1); linarith⟩
  have hM0 : 0 ≤ max 1 (γ - 1) := le_trans zero_le_one (le_max_left _ _)
  have h : |(v - 1) * (t ^ 2 / s ^ 2 - 1)| ≤ max 1 (γ - 1) * ε := by
    rw [abs_mul]; exact mul_le_mul hM hε (abs_nonneg _) hM0
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold mixD
  constructor <;> linarith

/-- Displacement of the interpolated center (`composition.tex`):
`|c_v - c| ≤ max(1,γ-1)(1+ε)/D · |c - c⁰|` on `0 ≤ v ≤ γ`, `|R - 1| ≤ ε`, `D > 0`. -/
theorem mixCenter_displacement (c c₀ t s v γ ε : ℝ) (hε : |t ^ 2 / s ^ 2 - 1| ≤ ε)
    (hv0 : 0 ≤ v) (hvγ : v ≤ γ) (hD : 0 < 1 - max 1 (γ - 1) * ε) :
    |mixCenter c c₀ t s v - c| ≤
      max 1 (γ - 1) * (1 + ε) / (1 - max 1 (γ - 1) * ε) * |c - c₀| := by
  have hd := (mixD_bounds t s v γ ε hε hv0 hvγ).1
  have hdpos : 0 < mixD t s v := lt_of_lt_of_le hD hd
  have hR0 : 0 ≤ t ^ 2 / s ^ 2 := by positivity
  have hR : t ^ 2 / s ^ 2 ≤ 1 + ε := by linarith [(abs_le.mp hε).2]
  have hM : |v - 1| ≤ max 1 (γ - 1) := abs_le.mpr
    ⟨by have := le_max_left 1 (γ - 1); linarith, by have := le_max_right 1 (γ - 1); linarith⟩
  have hM0 : 0 ≤ max 1 (γ - 1) := le_trans zero_le_one (le_max_left _ _)
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) hε
  have hDne : 1 - max 1 (γ - 1) * ε ≠ 0 := hD.ne'
  unfold mixCenter
  rw [add_sub_cancel_left, abs_div, abs_mul, abs_mul, abs_of_nonneg hR0, abs_of_pos hdpos,
    div_le_iff₀ hdpos]
  have hnum : 0 ≤ max 1 (γ - 1) * (1 + ε) / (1 - max 1 (γ - 1) * ε) * |c - c₀| :=
    mul_nonneg (div_nonneg (mul_nonneg hM0 (by linarith)) hD.le) (abs_nonneg _)
  calc |v - 1| * (t ^ 2 / s ^ 2) * |c - c₀| ≤ max 1 (γ - 1) * (1 + ε) * |c - c₀| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact mul_le_mul hM hR hR0 hM0
    _ = max 1 (γ - 1) * (1 + ε) / (1 - max 1 (γ - 1) * ε) * |c - c₀| *
          (1 - max 1 (γ - 1) * ε) := by field_simp
    _ ≤ max 1 (γ - 1) * (1 + ε) / (1 - max 1 (γ - 1) * ε) * |c - c₀| * mixD t s v :=
        mul_le_mul_of_nonneg_left hd hnum

/-! ### Proof helpers for the omitted mass (private) -/

/-- `g_v(x) = e^{-v²x²/2}`, so that `gaussWeight c v z = g_v(z - c)`. -/
private noncomputable def gExp (v x : ℝ) : ℝ := Real.exp (-(v ^ 2 * x ^ 2) / 2)

private theorem gExp_pos (v x : ℝ) : 0 < gExp v x := Real.exp_pos _

private theorem gExp_anti (v x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : gExp v y ≤ gExp v x := by
  unfold gExp
  apply Real.exp_le_exp.mpr
  have h : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg v)]

private theorem gExp_geom (v d : ℝ) (hd : 0 ≤ d) (i : ℕ) :
    gExp v (d + i) ≤ gExp v d * Real.exp (-((2 * d + 1) * v ^ 2) / 2) ^ i := by
  unfold gExp
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hi : (i : ℝ) ≤ (i : ℝ) * i := by exact_mod_cast Nat.le_mul_self i
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hi hv2,
    mul_nonneg (mul_nonneg hv2 hd) (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

private theorem gExp_tsum (v d : ℝ) (hv : 0 < v) (hd : 0 ≤ d) :
    Summable (fun i : ℕ => gExp v (d + i)) ∧
    ∑' i : ℕ, gExp v (d + i) ≤ gExp v d / (1 - Real.exp (-((2 * d + 1) * v ^ 2) / 2)) := by
  have hr0 : 0 ≤ Real.exp (-((2 * d + 1) * v ^ 2) / 2) := (Real.exp_pos _).le
  have hr1 : Real.exp (-((2 * d + 1) * v ^ 2) / 2) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have : 0 < (2 * d + 1) * v ^ 2 := mul_pos (by linarith) (by positivity)
    linarith
  have hg : Summable (fun i : ℕ => gExp v d * Real.exp (-((2 * d + 1) * v ^ 2) / 2) ^ i) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hb : ∀ i : ℕ, gExp v (d + i) ≤ gExp v d * Real.exp (-((2 * d + 1) * v ^ 2) / 2) ^ i :=
    fun i => gExp_geom v d hd i
  have hs : Summable (fun i : ℕ => gExp v (d + i)) :=
    Summable.of_nonneg_of_le (fun i => (gExp_pos _ _).le) hb hg
  refine ⟨hs, (hs.tsum_le_tsum hb hg).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv]

/-- Monotonicity of `v e^{-v²d²/2}` in `v` for `v₀ d ≥ 1` (`composition.tex`). -/
private theorem gExp_mono (v₀ v d : ℝ) (hv₀ : 0 < v₀) (hv : v₀ ≤ v) (hd : 1 ≤ v₀ * d) :
    v * gExp v d ≤ v₀ * gExp v₀ d := by
  have hlin : v / v₀ - 1 ≤ (v ^ 2 - v₀ ^ 2) * d ^ 2 / 2 := by
    rw [div_sub_one hv₀.ne', div_le_iff₀ hv₀]
    have h1 : 0 ≤ v - v₀ := by linarith
    have h2 : 1 ≤ (v₀ * d) ^ 2 := by nlinarith
    have p1 := mul_nonneg h1 (sub_nonneg.mpr h2)
    have p2 := mul_nonneg (mul_nonneg h1 h1) (mul_nonneg hv₀.le (sq_nonneg d))
    nlinarith [p1, p2]
  have he := Real.add_one_le_exp (v / v₀ - 1)
  rw [sub_add_cancel] at he
  have hvv : v₀ * (v / v₀) = v := by field_simp
  unfold gExp
  calc v * Real.exp (-(v ^ 2 * d ^ 2) / 2)
      = v₀ * (v / v₀) * Real.exp (-(v ^ 2 * d ^ 2) / 2) := by rw [hvv]
    _ ≤ v₀ * Real.exp (v / v₀ - 1) * Real.exp (-(v ^ 2 * d ^ 2) / 2) := by gcongr
    _ ≤ v₀ * Real.exp ((v ^ 2 - v₀ ^ 2) * d ^ 2 / 2) * Real.exp (-(v ^ 2 * d ^ 2) / 2) := by
        gcongr
    _ = v₀ * Real.exp (-(v₀ ^ 2 * d ^ 2) / 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Split the omitted weight exactly at the first omitted integers, 21 and -20. -/
private theorem omitted_rays (v c : ℝ) (hv : 0 < v) :
    gaussNorm c v - ∑ z ∈ offsets, gaussWeight c v z =
      (∑' i : ℕ, gExp v (21-c+i)) + ∑' i : ℕ, gExp v (20+c+i) := by
  -- the split of `ℤ \ offsets` into the two rays
  have hf : Summable (gaussWeight c v) := gaussWeight_summable hv.ne'
  obtain ⟨T, hT⟩ : ∃ T : ℤ → ℝ, T = fun z => if z ∈ offsets then 0 else gaussWeight c v z :=
    ⟨_, rfl⟩
  have hT0 : ∀ z, 0 ≤ T z := fun z => by
    simp only [hT]
    split_ifs
    · exact le_rfl
    · exact (gaussWeight_pos c v z).le
  have hTf : ∀ z, T z ≤ gaussWeight c v z := fun z => by
    simp only [hT]
    split_ifs
    · exact (gaussWeight_pos c v z).le
    · exact le_rfl
  have hTs : Summable T := Summable.of_nonneg_of_le hT0 hTf hf
  have hsplit : gaussNorm c v - ∑ z ∈ offsets, gaussWeight c v z = ∑' z, T z := by
    have h2 : Summable (fun z => if z ∈ offsets then gaussWeight c v z else 0) :=
      summable_of_ne_finset_zero (s := offsets) (fun z hz => by simp [hz])
    have h1 : ∑' z, (if z ∈ offsets then gaussWeight c v z else 0) =
        ∑ z ∈ offsets, gaussWeight c v z := by
      rw [tsum_eq_sum (s := offsets) (fun z hz => by simp [hz])]
      exact Finset.sum_congr rfl fun z hz => by simp [hz]
    have h3 : gaussNorm c v =
        ∑' z, ((if z ∈ offsets then gaussWeight c v z else 0) + T z) := by
      unfold gaussNorm
      congr 1
      funext z
      simp only [hT]
      split_ifs <;> simp
    rw [h3, h2.tsum_add hTs, h1]
    ring
  rw [hsplit]
  have hneg_inj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := fun a b h => by
    simpa using h
  have hpos_s : Summable (fun n : ℕ => T n) := hTs.comp_injective Nat.cast_injective
  have hneg_s : Summable (fun n : ℕ => T (-(n + 1))) := hTs.comp_injective hneg_inj
  rw [tsum_of_nat_of_neg_add_one hpos_s hneg_s]
  have hz1 : ∑' n : ℕ, T n = ∑' i : ℕ, T ((i + 21 : ℕ) : ℤ) := by
    rw [← hpos_s.sum_add_tsum_nat_add 21]
    have hz : ∑ i ∈ Finset.range 21, T (i : ℤ) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : (i : ℤ) ∈ offsets := by
        simp only [Finset.mem_range] at hi
        simp only [offsets, Finset.mem_Icc]
        omega
      simp only [hT, if_pos hi']
    rw [hz, zero_add]
  have hz2 : ∑' n : ℕ, T (-(n + 1)) = ∑' i : ℕ, T (-(((i + 19 : ℕ) : ℤ) + 1)) := by
    rw [← hneg_s.sum_add_tsum_nat_add 19]
    have hz : ∑ i ∈ Finset.range 19, T (-((i : ℤ) + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : -((i : ℤ) + 1) ∈ offsets := by
        simp only [Finset.mem_range] at hi
        simp only [offsets, Finset.mem_Icc]
        omega
      simp only [hT, if_pos hi']
    rw [hz, zero_add]
  rw [hz1, hz2]
  congr 1
  · apply tsum_congr; intro i
    have ho : ((i+21 : ℕ) : ℤ) ∉ offsets := by simp [offsets]; omega
    simp only [hT, if_neg ho]
    unfold gaussWeight gExp
    congr 1; push_cast; ring
  · apply tsum_congr; intro i
    have ho : -(((i+19 : ℕ) : ℤ)+1) ∉ offsets := by simp [offsets]; omega
    simp only [hT, if_neg ho]
    unfold gaussWeight gExp
    congr 1; push_cast; ring

/-- A single omitted-mass estimate for all interpolated standard deviations. -/
noncomputable def commonTail (η w : ℝ) : ℝ :=
  (16/15) * w / zStar * Real.exp (-((20-η)*w)^2/2)

/-- The two initial omitted distances sum to 41. One exceeds 41/2 and both
exceed 20−η; every later term is at most 1/512 of its predecessor. -/
theorem common_omitted_mass (I : ℤ) (η w v c : ℝ) (hη0 : 0 ≤ η) (hη : η < 1/2)
    (hw : 0 < w) (hwv : w ≤ v) (hv : v ≤ 4/5) (hmono : 1 ≤ w*(20-η))
    (hfar : Real.exp (-(((41/2:ℝ)^2-(20-η)^2)*w^2)/2) ≤ 1/16)
    (hratio : Real.exp (-((41-2*η)*w^2)/2) ≤ 1/512)
    (hc0 : (I:ℝ)-η ≤ c) (hc1 : c ≤ I+1+η) :
    1 - ∑ z ∈ offsets, discreteGaussian c v (I+z) ≤ commonTail η w := by
  let c' := c - I
  have htranslate (z : ℤ) : discreteGaussian c v (I+z) = discreteGaussian c' v z := by
    have := discreteGaussian_translate c' v I z
    simpa [c', add_comm z I] using this
  simp_rw [htranslate]
  let a := 20-η
  let b : ℝ := 41/2
  have hvp := hw.trans_le hwv
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hs := pow_le_pow_left₀ hw.le hwv 2
  have hdiff : 0 ≤ b^2-a^2 := sub_nonneg.mpr (pow_le_pow_left₀ ha hab 2)
  have hfarv : gExp v b ≤ gExp v a / 16 := by
    have he : Real.exp (-((b^2-a^2)*v^2)/2) ≤ 1/16 := by
      apply le_trans ?_ hfar
      apply Real.exp_le_exp.mpr
      change -((b^2-a^2)*v^2)/2 ≤ -((b^2-a^2)*w^2)/2
      exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hs hdiff)) (by norm_num)
    have hid : gExp v b = gExp v a * Real.exp (-((b^2-a^2)*v^2)/2) := by
      unfold gExp; rw [← Real.exp_add]; congr 1; ring
    rw [hid]; simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he (gExp_pos _ _).le
  have hgeom (d : ℝ) (hd : a ≤ d) :
      ∑' i : ℕ, gExp v (d+i) ≤ gExp v d / (1-1/512) := by
    have hcoef : 0 ≤ 41 - 2*η := by linarith
    have hle : (41-2*η)*w^2 ≤ (2*d+1)*v^2 :=
      mul_le_mul (by dsimp [a] at hd; linarith) hs (sq_nonneg _) (by linarith [ha.trans hd])
    have hr : Real.exp (-((2*d+1)*v^2)/2) ≤ 1/512 := by
      apply le_trans ?_ hratio; apply Real.exp_le_exp.mpr; linarith
    exact (gExp_tsum v d hvp (ha.trans hd)).2.trans
      (div_le_div_of_nonneg_left (gExp_pos _ _).le (by norm_num) (by linarith))
  have hx : a ≤ 21-c' := by dsimp [a,c']; linarith
  have hy : a ≤ 20+c' := by dsimp [a,c']; linarith
  have hsum : gExp v (21-c') + gExp v (20+c') ≤ gExp v a + gExp v a / 16 := by
    by_cases h : b ≤ 21-c'
    · have := (gExp_anti v b _ (ha.trans hab) h).trans hfarv
      linarith [gExp_anti v a _ ha hy]
    · have hb : b ≤ 20+c' := by dsimp [b] at *; linarith
      exact add_le_add (gExp_anti v a _ ha hx) ((gExp_anti v b _ (ha.trans hab) hb).trans hfarv)
  have hW : gaussNorm c' v - ∑ z ∈ offsets, gaussWeight c' v z ≤ 16/15 * gExp v a := by
    rw [omitted_rays _ _ hvp]
    have hp := add_le_add (hgeom _ hx) (hgeom _ hy)
    apply hp.trans; rw [← add_div]; apply (div_le_div_of_nonneg_right hsum (by norm_num)).trans
    ring_nf; linarith only [gExp_pos v a]
  have hZ := zStar_le_mul_gaussNorm c' v hvp hv
  have hN := gaussNorm_pos (c := c') hvp.ne'
  have hweight := gExp_mono w v a hw hwv hmono
  have pre : 0 ≤ 16/15 * gExp v a := by positivity [gExp_pos v a]
  have hz' : 1 / gaussNorm c' v ≤ v / zStar := by
    rw [div_le_div_iff₀ hN zStar_pos]; linarith
  simp only [discreteGaussian, ← Finset.sum_div]
  rw [one_sub_div hN.ne']
  calc _ ≤ (16/15 * gExp v a) / gaussNorm c' v := div_le_div_of_nonneg_right hW hN.le
       _ ≤ (16/15 * gExp v a) * (v / zStar) := by
         simpa only [one_div, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hz' pre
       _ ≤ (16/15 / zStar) * (w * gExp w a) := by
         calc _ = (16/15/zStar)*(v*gExp v a) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hweight (by positivity [zStar_pos])
       _ = _ := by unfold commonTail gExp; dsimp [a]; ring_nf

end FalconQ64.Math
