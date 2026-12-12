/-
Squared-norm tail for the product of 2n discrete Gaussians.
Exponential tilting and a one-dimensional theta estimate give the Chernoff
bound. Rational enclosures evaluate it at the two supported degrees.
-/
import FalconQ64.Math.QueryGeometry
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option exponentiation.threshold 2000

namespace FalconQ64.Math.GateDensity
theorem fourier_zero_lower (A : ℝ) (pos : 0 < A) : 1 ≤ GaussianTheta.theta A 0 := by
  have sum := GaussianTheta.summable_decay A pos
  have h := sum.sum_le_tsum ({0} : Finset ℤ) (fun _ _ => (Real.exp_pos _).le)
  simpa [GaussianTheta.theta] using h

end FalconQ64.Math.GateDensity
namespace FalconQ64.Math.NormTail

open MeasureTheory Set
open FalconQ64.Spec
open FalconQ64.Spec.PathDist (prob dens seqDist)
open FalconQ64.Spec.Output (normLimit degreeN)
open FalconQ64.Math.GateEvents (prodDist normFail)

noncomputable section

/-! ### The explicit bound -/

/-- The 1-D theta majorant `T₁(v) = (1+e^{-v})/(1-e^{-v}) ≥ Σ_{m∈ℤ} e^{-vm²}` (`v > 0`). -/
def thetaT1 (v : ℝ) : ℝ := (1 + Real.exp (-v)) / (1 - Real.exp (-v))

/-- The integer energy exceeds L exactly when it is at least L + 1. -/
def tiltB (n L : ℕ) (s : ℝ) : ℝ := ((L : ℝ) + 1) / (2 * n * s ^ 2)

/-- `t² = b's²`. -/
def tiltT2 (n L : ℕ) (s : ℝ) : ℝ := tiltB n L s * s ^ 2

/-- `β = (b'-1)√n`. -/
def tiltRate (n L : ℕ) (s : ℝ) : ℝ := (tiltB n L s - 1) * Real.sqrt n

/-- `A = 2π²t²`. -/
def tiltA (n L : ℕ) (s : ℝ) : ℝ := 2 * Real.pi ^ 2 * tiltT2 n L s

/-- `e^{n(ln b' + 1 - b')} = b'^n e^{n(1-b')}`. -/
def tiltPrefactor (n L : ℕ) (s : ℝ) : ℝ := tiltB n L s ^ n * Real.exp (n * (1 - tiltB n L s))

/-- Plain Chernoff with the 1-D theta. -/
def normChernoffAt (n L : ℕ) (s : ℝ) : ℝ := tiltPrefactor n L s * thetaT1 (tiltA n L s) ^ (2 * n)

def normChernoff (deg : Degree) (s : ℝ) : ℝ := normChernoffAt (degreeN deg) (normLimit deg) s

/-! ### Events and the product law in `Fin` form -/

/-- `‖x‖² > L` on point lists (`normFail deg = normEvent (normLimit deg)`). -/
def normEvent (L : ℕ) : Set (List ℤ) := {x | (L : ℤ) < (x.map (· ^ 2)).sum}

theorem normFail_eq (deg : Degree) : normFail deg = normEvent (normLimit deg) := rfl

/-- `‖x‖²` of a point vector. -/
def energy {m : ℕ} (x : Fin m → ℤ) : ℤ := ∑ i, x i ^ 2

/-- `Y = (‖x‖²/(2t²) - n)/√n`. -/
def tiltY (n : ℕ) (t2 e : ℝ) : ℝ := (e / (2 * t2) - n) / Real.sqrt n

def cutoff (a y : ℝ) : ℝ := if 0 ≤ y then Real.exp (-a * y) else 0

/-- The sequential density of a constant kernel. -/
theorem seqDens_const (g : ℤ → ℝ) : ∀ (m : ℕ) (pre p : List ℤ),
    PathDist.seqDens (fun _ => g) m pre p = if p.length = m then (p.map g).prod else 0
  | 0, pre, [] => by simp [PathDist.seqDens]
  | 0, pre, _ :: _ => by simp [PathDist.seqDens]
  | m + 1, pre, [] => by simp [PathDist.seqDens]
  | m + 1, pre, z :: zs => by
    rw [PathDist.seqDens_succ_cons, seqDens_const g m (pre ++ [z]) zs]
    by_cases h : zs.length = m <;> simp [h]

/-- Product of an absolutely summable series over `Fin m → ℤ`. -/
theorem hasSum_pi_fin
    (f : ℤ → ℝ) (hf : Summable fun k => ‖f k‖) (m : ℕ) :
    Summable (fun x : Fin m → ℤ => ‖∏ i, f (x i)‖) ∧
      HasSum (fun x : Fin m → ℤ => ∏ i, f (x i)) ((∑' k, f k) ^ m) := by
  induction m with
  | zero =>
    have hs : ∀ g : (Fin 0 → ℤ) → ℝ, HasSum g (g (fun i => i.elim0)) := fun g =>
      hasSum_single _ (fun b hb => absurd (Subsingleton.elim b _) hb)
    refine ⟨(hs _).summable, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => ℤ)
    have key : ∀ p : ℤ × (Fin m → ℤ), ∏ i, f (e p i) = f p.1 * ∏ i, f (p.2 i) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [e, Fin.consEquiv_apply]
    have hfs : HasSum f (∑' k, f k) := hf.of_norm.hasSum
    have hprod : HasSum (fun p : ℤ × (Fin m → ℤ) => f p.1 * ∏ i, f (p.2 i))
        ((∑' k, f k) * (∑' k, f k) ^ m) :=
      HasSum.mul (f := f) (g := fun x : Fin m → ℤ => ∏ i, f (x i)) hfs ih2
        (summable_mul_of_summable_norm (f := f) (g := fun x : Fin m → ℤ => ∏ i, f (x i)) hf ih1)
    have hnorm : Summable (fun p : ℤ × (Fin m → ℤ) => ‖f p.1 * ∏ i, f (p.2 i)‖) :=
      Summable.mul_norm (f := f) (g := fun x : Fin m → ℤ => ∏ i, f (x i)) hf ih1
    have hcomp : ((fun x : Fin (m + 1) → ℤ => ∏ i, f (x i)) ∘ e) =
        fun p => f p.1 * ∏ i, f (p.2 i) := funext key
    have hcomp' : ((fun x : Fin (m + 1) → ℤ => ‖∏ i, f (x i)‖) ∘ e) =
        fun p => ‖f p.1 * ∏ i, f (p.2 i)‖ := funext fun p => congrArg norm (key p)
    constructor
    · rw [← e.summable_iff, hcomp']
      exact hnorm
    · rw [← e.hasSum_iff, hcomp, pow_succ']
      exact hprod

/-- `∏ e^{-x_i²/(2t²)} = e^{-‖x‖²/(2t²)}`. -/
theorem prod_gaussWeight {m : ℕ} (t : ℝ) (ht : 0 < t) (x : Fin m → ℤ) :
    ∏ i, gaussWeight 0 (1 / t) (x i) = Real.exp (-((energy x : ℤ) : ℝ) / (2 * t ^ 2)) := by
  simp only [gaussWeight_sigma 0 t ht, sub_zero]
  rw [← Real.exp_sum]
  congr 1
  simp only [energy, Int.cast_sum, Int.cast_pow, Finset.sum_div, ← Finset.sum_neg_distrib, neg_div]

theorem exp_neg_lt_one {v : ℝ} (hv : 0 < v) : Real.exp (-v) < 1 :=
  Real.exp_lt_one_iff.2 (by linarith)

/-- `Σ_k e^{-V k²} ≤ T₁(V)` (`fourier_tail` at center `0`). -/
theorem theta_sum_le (V : ℝ) (hV : 0 < V) :
    ∑' k : ℤ, Real.exp (-V * (k : ℝ) ^ 2) ≤ thetaT1 V := by
  have h1 := exp_neg_lt_one hV
  have f := GateDensity.fourier_tail V 0 _ hV le_rfl h1
  have e : GaussianTheta.theta V 0 = ∑' k : ℤ, Real.exp (-V * (k : ℝ) ^ 2) := by
    unfold GaussianTheta.theta; simp
  rw [e] at f
  unfold thetaT1
  have hne : 1 - Real.exp (-V) ≠ 0 := by linarith
  have : 1 + 2 * Real.exp (-V) / (1 - Real.exp (-V)) =
      (1 + Real.exp (-V)) / (1 - Real.exp (-V)) := by field_simp; ring
  linarith [(abs_le.mp f).2]

/-- Product of the scalar densities on lists of length 2n. -/
theorem prodDist_dens (n : ℕ) (s : ℝ) (hs : 0 < s) (x : List ℤ) :
    dens (prodDist n s) x =
      if x.length = 2 * n then (x.map (discreteGaussian 0 (1 / s))).prod else 0 := by
  unfold prodDist
  rw [PathDist.seqDist_toReal]
  have e : (fun _ : List ℤ => dens (CandidateDist.gaussPMF 0 (1 / s))) =
      fun _ => discreteGaussian 0 (1 / s) := by
    funext h z
    exact CandidateDist.gaussPMF_dens 0 (1 / s) (one_div_ne_zero hs.ne') z
  rw [e]
  exact seqDens_const _ _ _ _

theorem prob_prodDist_fin (n : ℕ) (s : ℝ) (hs : 0 < s) (E : Set (List ℤ)) :
    prob (prodDist n s) E =
      ∑' x : Fin (2 * n) → ℤ,
        E.indicator (fun l => (l.map (discreteGaussian 0 (1 / s))).prod) (List.ofFn x) := by
  classical
  have hdens := prodDist_dens n s hs
  have fin : ∀ l, E.indicator (prodDist n s) l ≠ ⊤ := by
    intro l
    by_cases hl : l ∈ E
    · rw [Set.indicator_of_mem hl]; exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem hl]; exact ENNReal.zero_ne_top
  unfold prob
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fin]
  let F : List ℤ → ℝ := E.indicator (fun l => if l.length = 2 * n then
    (l.map (discreteGaussian 0 (1 / s))).prod else 0)
  have h1 : ∀ l, (E.indicator (prodDist n s) l).toReal = F l := by
    intro l
    by_cases hl : l ∈ E
    · simp only [F, Set.indicator_of_mem hl]
      exact hdens l
    · simp only [F, Set.indicator_of_notMem hl]
      rfl
  simp_rw [h1]
  have hsupp : Function.support F ⊆ Set.range (List.ofFn : (Fin (2 * n) → ℤ) → List ℤ) := by
    intro l hl
    have hlen : l.length = 2 * n := by
      by_contra hne
      apply hl
      by_cases hlE : l ∈ E
      · simp only [F, Set.indicator_of_mem hlE]; simp [hne]
      · simp only [F, Set.indicator_of_notMem hlE]
    refine ⟨fun i => l[(i : ℕ)]'(by rw [hlen]; exact i.2), ?_⟩
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp
  rw [← (List.ofFn_injective).tsum_eq hsupp]
  refine tsum_congr fun x => ?_
  by_cases hx : List.ofFn x ∈ E
  · simp only [F, Set.indicator_of_mem hx]
    simp
  · simp only [F, Set.indicator_of_notMem hx]

theorem gaussNorm_ge (s : ℝ) (hs : 0 < s) :
    Real.sqrt (2 * Real.pi) * s ≤ gaussNorm 0 (1 / s) := by
  rw [← normalizer_eq_gaussNorm s 0 hs, GateDensity.normalizer_fourier s 0 hs]
  unfold GateDensity.unitScale
  have h := GateDensity.fourier_zero_lower (2 * Real.pi ^ 2 * s ^ 2) (by positivity)
  have h0 : 0 ≤ Real.sqrt (2 * Real.pi) * s := by positivity
  exact le_mul_of_one_le_right h0 h

theorem gaussNorm_le_thetaT1 (t : ℝ) (ht : 0 < t) :
    gaussNorm 0 (1 / t) ≤ Real.sqrt (2 * Real.pi) * t * thetaT1 (2 * Real.pi ^ 2 * t ^ 2) := by
  rw [← normalizer_eq_gaussNorm t 0 ht, GateDensity.normalizer_fourier t 0 ht]
  unfold GateDensity.unitScale
  have hA : 0 < 2 * Real.pi ^ 2 * t ^ 2 := by positivity
  have e : GaussianTheta.theta (2 * Real.pi ^ 2 * t ^ 2) 0 =
      ∑' k : ℤ, Real.exp (-(2 * Real.pi ^ 2 * t ^ 2) * (k : ℝ) ^ 2) := by
    unfold GaussianTheta.theta; simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (theta_sum_le _ hA) (by positivity)

theorem gauss_sum_fin (m : ℕ) (t : ℝ) (ht : 0 < t) :
    HasSum (fun x : Fin m → ℤ => Real.exp (-((energy x : ℤ) : ℝ) / (2 * t ^ 2)))
      (gaussNorm 0 (1 / t) ^ m) := by
  have hf : Summable fun k : ℤ => ‖gaussWeight 0 (1 / t) k‖ := by
    simpa [Real.norm_eq_abs, abs_of_pos (gaussWeight_pos _ _ _)] using
      gaussWeight_summable (c := 0) (one_div_ne_zero ht.ne')
  have h := (hasSum_pi_fin (gaussWeight 0 (1 / t)) hf m).2
  simp only [prod_gaussWeight t ht] at h
  exact h

theorem cutoff_mem (a y : ℝ) (ha : 0 ≤ a) : cutoff a y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cutoff
  split
  · next hy =>
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha hy])⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The tilt identity without the hypothesis `b' > 1` (only `b' > 0` is used). -/
theorem tilt_pointwise_core (n L : ℕ) (s : ℝ) (hn : 0 < n) (hs : 0 < s) (e : ℤ) :
    (if (L : ℤ) < e then Real.exp (-(e : ℝ) / (2 * s ^ 2)) else 0) =
      Real.exp (n * (1 - tiltB n L s)) * Real.exp (-(e : ℝ) / (2 * tiltT2 n L s)) *
        cutoff (tiltRate n L s) (tiltY n (tiltT2 n L s) e) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hb0 : 0 < tiltB n L s := by unfold tiltB; positivity
  have hT : tiltT2 n L s = tiltB n L s * s ^ 2 := rfl
  have hcut : (n : ℝ) * (2 * (tiltB n L s * s ^ 2)) = (L : ℝ) + 1 := by
    unfold tiltB; field_simp
  have key : 0 ≤ tiltY n (tiltT2 n L s) e ↔ (L : ℤ) < e := by
    rw [hT]
    unfold tiltY
    rw [le_div_iff₀ hsq, zero_mul, sub_nonneg, le_div_iff₀ (by positivity), hcut]
    constructor
    · intro h
      have : ((L : ℤ) + 1 : ℤ) ≤ e := by exact_mod_cast h
      omega
    · intro h
      have : ((L : ℤ) + 1 : ℤ) ≤ e := by omega
      exact_mod_cast this
  unfold cutoff
  by_cases he : (L : ℤ) < e
  · rw [ite_eq_left he, ite_eq_left (key.2 he), ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hT]
    unfold tiltY tiltRate
    field_simp
    ring
  · rw [ite_eq_right he, ite_eq_right (fun h => he (key.1 h)), mul_zero]

/-- Tilted form of the norm tail without `b' > 1`. -/
theorem tilt_bound_core (n L : ℕ) (s : ℝ) (hn : 0 < n) (hs : 0 < s) :
    prob (prodDist n s) (normEvent L) ≤
      ((Real.sqrt (2 * Real.pi) * s) ^ (2 * n))⁻¹ * Real.exp (n * (1 - tiltB n L s)) *
        ∑' x : Fin (2 * n) → ℤ, Real.exp (-((energy x : ℤ) : ℝ) / (2 * tiltT2 n L s)) *
          cutoff (tiltRate n L s) (tiltY n (tiltT2 n L s) (energy x)) := by
  classical
  have hZpos : 0 < gaussNorm 0 (1 / s) := gaussNorm_pos (one_div_ne_zero hs.ne')
  have term : ∀ x : Fin (2 * n) → ℤ,
      (normEvent L).indicator (fun l => (l.map (discreteGaussian 0 (1 / s))).prod) (List.ofFn x) =
        (gaussNorm 0 (1 / s) ^ (2 * n))⁻¹ * (Real.exp (n * (1 - tiltB n L s)) *
          (Real.exp (-((energy x : ℤ) : ℝ) / (2 * tiltT2 n L s)) *
            cutoff (tiltRate n L s) (tiltY n (tiltT2 n L s) (energy x)))) := by
    intro x
    have hprod : ((List.ofFn x).map (discreteGaussian 0 (1 / s))).prod =
        Real.exp (-((energy x : ℤ) : ℝ) / (2 * s ^ 2)) / gaussNorm 0 (1 / s) ^ (2 * n) := by
      rw [List.map_ofFn, List.prod_ofFn]
      simp only [Function.comp_apply, discreteGaussian]
      rw [Finset.prod_div_distrib, prod_gaussWeight s hs x, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hmem : List.ofFn x ∈ normEvent L ↔ (L : ℤ) < energy x := by
      unfold normEvent energy
      simp [List.map_ofFn, List.sum_ofFn]
    have ht := tilt_pointwise_core n L s hn hs (energy x)
    by_cases hx : (L : ℤ) < energy x
    · rw [Set.indicator_of_mem (hmem.2 hx), hprod]
      rw [ite_eq_left hx] at ht
      rw [ht, div_eq_mul_inv]
      ring
    · rw [Set.indicator_of_notMem (fun h => hx (hmem.1 h))]
      rw [ite_eq_right hx] at ht
      rw [← mul_assoc (Real.exp (n * (1 - tiltB n L s))), ← ht, mul_zero]
  rw [prob_prodDist_fin n s hs, tsum_congr term, tsum_mul_left, tsum_mul_left]
  have hG0 : 0 ≤ Real.exp (n * (1 - tiltB n L s)) *
      ∑' x : Fin (2 * n) → ℤ, Real.exp (-((energy x : ℤ) : ℝ) / (2 * tiltT2 n L s)) *
          cutoff (tiltRate n L s) (tiltY n (tiltT2 n L s) (energy x)) := by
    apply mul_nonneg (Real.exp_pos _).le
    apply tsum_nonneg
    intro x
    apply mul_nonneg (Real.exp_pos _).le
    unfold cutoff; split <;> positivity
  have hZle : (gaussNorm 0 (1 / s) ^ (2 * n))⁻¹ ≤ ((Real.sqrt (2 * Real.pi) * s) ^ (2 * n))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (gaussNorm_ge s hs) _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hZle hG0

theorem tiltB_ge_one (n L : ℕ) (s : ℝ) (hn : 0 < n) (hs : 0 < s)
    (hb : 2 * (n : ℝ) * s ^ 2 ≤ (L : ℝ) + 1) : 1 ≤ tiltB n L s := by
  unfold tiltB
  rw [one_le_div (by positivity)]
  linarith

/-- `(√(2π)t)^{2n} / (√(2π)s)^{2n} = b'^n` for `t² = b's²`. -/
theorem width_ratio (n L : ℕ) (s : ℝ) (hn : 0 < n) (hs : 0 < s) :
    ((Real.sqrt (2 * Real.pi) * s) ^ (2 * n))⁻¹ *
        (Real.sqrt (2 * Real.pi) * Real.sqrt (tiltT2 n L s)) ^ (2 * n) = tiltB n L s ^ n := by
  have hb0 : 0 < tiltB n L s := by unfold tiltB; positivity
  have hT : 0 ≤ tiltT2 n L s := by unfold tiltT2; positivity
  have h1 : (Real.sqrt (2 * Real.pi) * s) ^ 2 = 2 * Real.pi * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h2 : (Real.sqrt (2 * Real.pi) * Real.sqrt (tiltT2 n L s)) ^ 2 =
      2 * Real.pi * tiltT2 n L s := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hT]
  rw [pow_mul, pow_mul, h1, h2, ← inv_pow, ← mul_pow]
  congr 1
  unfold tiltT2
  have : 0 < Real.pi := Real.pi_pos
  field_simp

/-- Chernoff bound using a one-dimensional theta estimate. -/
theorem normTail_chernoff_gen (n L : ℕ) (s : ℝ) (hn : 0 < n) (hs : 0 < s)
    (hb : 2 * (n : ℝ) * s ^ 2 ≤ (L : ℝ) + 1) :
    prob (prodDist n s) (normEvent L) ≤ normChernoffAt n L s := by
  have hb1 := tiltB_ge_one n L s hn hs hb
  have ht2 : 0 < tiltT2 n L s := by unfold tiltT2; have := hs; positivity
  have ht : 0 < Real.sqrt (tiltT2 n L s) := Real.sqrt_pos.2 ht2
  have htt : Real.sqrt (tiltT2 n L s) ^ 2 = tiltT2 n L s := Real.sq_sqrt ht2.le
  have hβ : 0 ≤ tiltRate n L s := by
    unfold tiltRate
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hsum := gauss_sum_fin (2 * n) (Real.sqrt (tiltT2 n L s)) ht
  rw [htt] at hsum
  have hle : (∑' x : Fin (2 * n) → ℤ, Real.exp (-((energy x : ℤ) : ℝ) / (2 * tiltT2 n L s)) *
        cutoff (tiltRate n L s) (tiltY n (tiltT2 n L s) (energy x))) ≤
      gaussNorm 0 (1 / Real.sqrt (tiltT2 n L s)) ^ (2 * n) := by
    rw [← hsum.tsum_eq]
    refine Summable.tsum_le_tsum (fun x => ?_) ?_ hsum.summable
    · exact mul_le_of_le_one_right (Real.exp_pos _).le (cutoff_mem _ _ hβ).2
    · exact Summable.of_nonneg_of_le
        (fun x => mul_nonneg (Real.exp_pos _).le (cutoff_mem _ _ hβ).1)
        (fun x => mul_le_of_le_one_right (Real.exp_pos _).le (cutoff_mem _ _ hβ).2)
        hsum.summable
  have hZ : gaussNorm 0 (1 / Real.sqrt (tiltT2 n L s)) ^ (2 * n) ≤
      (Real.sqrt (2 * Real.pi) * Real.sqrt (tiltT2 n L s)) ^ (2 * n) *
        thetaT1 (2 * Real.pi ^ 2 * tiltT2 n L s) ^ (2 * n) := by
    rw [← mul_pow]
    have h := gaussNorm_le_thetaT1 (Real.sqrt (tiltT2 n L s)) ht
    rw [htt] at h
    exact pow_le_pow_left₀ (gaussNorm_pos (one_div_ne_zero ht.ne')).le h _
  have C0 : 0 ≤ ((Real.sqrt (2 * Real.pi) * s) ^ (2 * n))⁻¹ * Real.exp (n * (1 - tiltB n L s)) := by
    positivity
  refine (tilt_bound_core n L s hn hs).trans
    ((mul_le_mul_of_nonneg_left (hle.trans hZ) C0).trans_eq ?_)
  have hr := width_ratio n L s hn hs
  unfold normChernoffAt tiltPrefactor tiltA
  rw [← hr]
  ring

theorem normTail_chernoff (deg : Degree) (s : ℝ) (hs : 0 < s)
    (hb : 2 * (degreeN deg : ℝ) * s ^ 2 ≤ (normLimit deg : ℝ) + 1) :
    prob (prodDist (degreeN deg) s) (normFail deg) ≤ normChernoff deg s := by
  rw [normFail_eq]
  have hn : 0 < degreeN deg := by cases deg <;> decide
  exact normTail_chernoff_gen _ _ s hn hs hb

end

end FalconQ64.Math.NormTail

namespace FalconQ64.Math.GateNumbers

open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Output (degreeN normLimit)
open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Math.GateEvents (prodDist normFail)

/-- The plain Chernoff bound as a function of `b′` only. -/
noncomputable def normChernoffOfB (n L : ℕ) (b : ℝ) : ℝ :=
  b ^ n * Real.exp (n * (1 - b)) * NormTail.thetaT1 (Real.pi ^ 2 * ((L : ℝ) + 1) / n) ^ (2 * n)

private theorem tiltA_eq (n L : ℕ) (s : ℝ) (hn : 0 < n) (hs : 0 < s) :
    NormTail.tiltA n L s = Real.pi ^ 2 * ((L : ℝ) + 1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold NormTail.tiltA NormTail.tiltT2 NormTail.tiltB
  field_simp

theorem normChernoffAt_eq_ofB (n L : ℕ) (s : ℝ) (hn : 0 < n) (hs : 0 < s) :
    NormTail.normChernoffAt n L s = normChernoffOfB n L (NormTail.tiltB n L s) := by
  unfold NormTail.normChernoffAt NormTail.tiltPrefactor normChernoffOfB
  rw [tiltA_eq n L s hn hs]

/-- `b ↦ b^n e^{n(1−b)}` decreases on `[1, ∞)` (`b/a ≤ 1 + (b−a) ≤ e^{b−a}` for `1 ≤ a ≤ b`). -/
private theorem pref_anti (n : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b ^ n * Real.exp (n * (1 - b)) ≤ a ^ n * Real.exp (n * (1 - a)) := by
  have ha0 : 0 ≤ a := by linarith
  have h1 : b ≤ a * Real.exp (b - a) := by
    have he := Real.add_one_le_exp (b - a)
    have : a * (b - a + 1) ≤ a * Real.exp (b - a) := mul_le_mul_of_nonneg_left he ha0
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a - 1) (by linarith : (0:ℝ) ≤ b - a)]
  have h2 : b ^ n ≤ a ^ n * Real.exp (n * (b - a)) := by
    calc b ^ n ≤ (a * Real.exp (b - a)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
      _ = a ^ n * Real.exp (n * (b - a)) := by rw [mul_pow, ← Real.exp_nat_mul]
  calc b ^ n * Real.exp (n * (1 - b)) ≤ a ^ n * Real.exp (n * (b - a)) * Real.exp (n * (1 - b)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = a ^ n * Real.exp (n * (1 - a)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem thetaT1_pos (v : ℝ) (hv : 0 < v) : 0 < NormTail.thetaT1 v := by
  unfold NormTail.thetaT1
  have h : Real.exp (-v) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact div_pos (by positivity) (by linarith)

theorem normChernoffOfB_antitoneOn (n L : ℕ) (hn : 0 < n) :
    AntitoneOn (fun b => normChernoffOfB n L b) (Set.Ici 1) := by
  intro a ha b _ hab
  simp only [Set.mem_Ici] at ha
  have hA : 0 < Real.pi ^ 2 * ((L : ℝ) + 1) / n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  unfold normChernoffOfB
  exact mul_le_mul_of_nonneg_right (pref_anti n ha hab) (pow_nonneg (thetaT1_pos _ hA).le _)

/-- Taylor upper bound `e^{-x} ≤ T₁₀(−x) + R₁₀` for `0 ≤ x ≤ 1` (`Real.exp_bound`). -/
private def taylorHi (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 10, (-x) ^ j / (j.factorial : ℚ) + x ^ 10 * (11 / ((10 : ℕ).factorial * 10))

private theorem exp_neg_le_taylor (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-(x : ℝ)) ≤ (taylorHi x : ℝ) := by
  have hx : |(-(x : ℝ))| ≤ 1 := by rw [abs_neg, abs_of_nonneg (by exact_mod_cast hx0)]; exact_mod_cast hx1
  have b := abs_le.mp (Real.exp_bound hx (by decide : 0 < 10))
  have e : (taylorHi x : ℝ) = (∑ j ∈ Finset.range 10, (-(x : ℝ)) ^ j / (j.factorial : ℝ)) +
      |(-(x : ℝ))| ^ 10 * (((10 : ℕ).succ : ℝ) / (((10 : ℕ).factorial : ℝ) * (10 : ℕ))) := by
    rw [abs_neg, abs_of_nonneg (by exact_mod_cast hx0)]
    simp [taylorHi]
  rw [e]; linarith [b.2]

/-- `e^{-19} ≤ 1/100000000`. -/
private theorem exp_neg19 : Real.exp (-19) ≤ 1 / 10 ^ 8 := by
  have he : (27182818283 / 10 ^ 10 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  have hp : ((27182818283 : ℝ) / 10 ^ 10) ^ 19 ≤ Real.exp 1 ^ 19 := pow_le_pow_left₀ (by norm_num) he 19
  have hk : Real.exp 19 = Real.exp 1 ^ 19 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, hk, one_div]
  apply inv_anti₀ (by positivity)
  exact le_trans (by norm_num) hp

/-- `T₁(v)^{2n} ≤ ((1+1/100000000)/(1−1/100000000))^{2n}` for `v ≥ 19`. -/
private theorem thetaT1_pow_le (m : ℕ) (v : ℝ) (hv : 19 ≤ v) :
    NormTail.thetaT1 v ^ m ≤ ((1 + 1 / 10 ^ 8) / (1 - 1 / 10 ^ 8)) ^ m := by
  have hu : Real.exp (-v) ≤ 1 / 10 ^ 8 := (Real.exp_le_exp.2 (by linarith)).trans exp_neg19
  have hu0 := (Real.exp_pos (-v)).le
  apply pow_le_pow_left₀ (thetaT1_pos v (by linarith)).le
  unfold NormTail.thetaT1
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- `e^{n(1−b)}` with `n(b − 1) = q + f`, `q ∈ ℕ`, `0 ≤ f ≤ 1`: `≤ 0.3678794412^q · T(−f)`. -/
private theorem exp_split_le (q : ℕ) (f : ℚ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (y : ℝ) (hy : y = -(q + (f : ℝ))) :
    Real.exp y ≤ (0.3678794412 : ℝ) ^ q * (taylorHi f : ℝ) := by
  rw [hy, show -((q : ℝ) + f) = q * (-1) + (-(f : ℝ)) by ring, Real.exp_add, Real.exp_nat_mul]
  apply mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le q)
    (exp_neg_le_taylor f hf0 hf1) (Real.exp_pos _).le (by positivity)

private theorem sigma_tiltB (d : Degree) :
    (121 / 100 : ℝ) ≤ NormTail.tiltB (degreeN d) (normLimit d) (sigmaSig (degreeN d)) := by
  obtain ⟨-, hi⟩ := sigmaSig_bounds d
  have sp : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  have h2 : sigmaSig (degreeN d) ^ 2 ≤ (sHi d : ℝ) ^ 2 := pow_le_pow_left₀ sp.le hi 2
  have hn : (0 : ℝ) < degreeN d := by cases d <;> norm_num [degreeN]
  unfold NormTail.tiltB
  rw [le_div_iff₀ (by positivity)]
  calc (121 / 100 : ℝ) * (2 * (degreeN d : ℝ) * sigmaSig (degreeN d) ^ 2)
      ≤ (121 / 100) * (2 * (degreeN d : ℝ) * (sHi d : ℝ) ^ 2) := by gcongr
    _ ≤ ((normLimit d : ℕ) : ℝ) + 1 := by cases d <;> norm_num [sHi, degreeN, normLimit]

private theorem normChernoffOfB_512_le :
    normChernoffOfB 512 34034726 (121 / 100) ≤ 491 / 10 ^ 7 := by
  have hA : 19 ≤ Real.pi ^ 2 * (((34034726 : ℕ) : ℝ) + 1) / ((512 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]; push_cast
    have hp2 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [hp2]
  have hP : Real.exp ((512 : ℕ) * (1 - 121 / 100)) ≤ (0.3678794412 : ℝ) ^ 107 * (taylorHi (52 / 100) : ℝ) :=
    exp_split_le 107 (52 / 100) (by norm_num) (by norm_num) _ (by push_cast; norm_num)
  unfold normChernoffOfB
  calc _ ≤ (121 / 100 : ℝ) ^ 512 * ((0.3678794412 : ℝ) ^ 107 * (taylorHi (52 / 100) : ℝ)) *
        ((1 + 1 / 10 ^ 8) / (1 - 1 / 10 ^ 8)) ^ (2 * 512) := by
        have ht4 : (0 : ℝ) ≤ (taylorHi (52 / 100) : ℝ) := by
          have : (0 : ℚ) ≤ taylorHi (52 / 100) := by decide +kernel
          exact_mod_cast this
        apply mul_le_mul (mul_le_mul_of_nonneg_left hP (by positivity)) (thetaT1_pow_le _ _ hA)
          (pow_nonneg (thetaT1_pos _ (by linarith)).le _)
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) ht4))
    _ ≤ 491 / 10 ^ 7 := by
        have key : (121 / 100 : ℚ) ^ 512 * ((0.3678794412 : ℚ) ^ 107 * taylorHi (52 / 100)) *
            ((1 + 1 / 10 ^ 8) / (1 - 1 / 10 ^ 8)) ^ (2 * 512) ≤ 491 / 10 ^ 7 := by decide +kernel
        have k := (Rat.cast_le (K := ℝ)).2 key
        push_cast at k
        exact k

private theorem normChernoffOfB_1024_le :
    normChernoffOfB 1024 70265242 (121 / 100) ≤ 1 / 10 ^ 8 := by
  have hA : 19 ≤ Real.pi ^ 2 * (((70265242 : ℕ) : ℝ) + 1) / ((1024 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]; push_cast
    have hp2 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [hp2]
  have hP : Real.exp ((1024 : ℕ) * (1 - 121 / 100)) ≤ (0.3678794412 : ℝ) ^ 215 * (taylorHi (4 / 100) : ℝ) :=
    exp_split_le 215 (4 / 100) (by norm_num) (by norm_num) _ (by push_cast; norm_num)
  unfold normChernoffOfB
  calc _ ≤ (121 / 100 : ℝ) ^ 1024 * ((0.3678794412 : ℝ) ^ 215 * (taylorHi (4 / 100) : ℝ)) *
        ((1 + 1 / 10 ^ 8) / (1 - 1 / 10 ^ 8)) ^ (2 * 1024) := by
        have ht4 : (0 : ℝ) ≤ (taylorHi (4 / 100) : ℝ) := by
          have : (0 : ℚ) ≤ taylorHi (4 / 100) := by decide +kernel
          exact_mod_cast this
        apply mul_le_mul (mul_le_mul_of_nonneg_left hP (by positivity)) (thetaT1_pow_le _ _ hA)
          (pow_nonneg (thetaT1_pos _ (by linarith)).le _)
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) ht4))
    _ ≤ 1 / 10 ^ 8 := by
        have key : (121 / 100 : ℚ) ^ 1024 * ((0.3678794412 : ℚ) ^ 215 * taylorHi (4 / 100)) *
            ((1 + 1 / 10 ^ 8) / (1 - 1 / 10 ^ 8)) ^ (2 * 1024) ≤ 1 / 10 ^ 8 := by decide +kernel
        have k := (Rat.cast_le (K := ℝ)).2 key
        push_cast at k
        exact k

def normHi : Degree → ℚ | .n512 => 491 / 10 ^ 7 | .n1024 => 1 / 10 ^ 8

theorem normBound_le (d : Degree) :
    NormTail.normChernoff d (sigmaSig (degreeN d)) ≤ (normHi d : ℝ) := by
  have hs : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  have hb := sigma_tiltB d
  cases d

  · show NormTail.normChernoffAt 512 34034726 (sigmaSig (degreeN .n512)) ≤ _
    rw [normChernoffAt_eq_ofB 512 34034726 _ (by norm_num) hs]
    refine le_trans (normChernoffOfB_antitoneOn 512 34034726 (by norm_num)
      (by simp only [Set.mem_Ici]; norm_num)
      (by simp only [Set.mem_Ici]; exact le_trans (by norm_num) hb) hb) ?_
    refine normChernoffOfB_512_le.trans (le_of_eq ?_)
    simp [normHi]

  · show NormTail.normChernoffAt 1024 70265242 (sigmaSig (degreeN .n1024)) ≤ _
    rw [normChernoffAt_eq_ofB 1024 70265242 _ (by norm_num) hs]
    refine le_trans (normChernoffOfB_antitoneOn 1024 70265242 (by norm_num)
      (by simp only [Set.mem_Ici]; norm_num)
      (by simp only [Set.mem_Ici]; exact le_trans (by norm_num) hb) hb) ?_
    refine normChernoffOfB_1024_le.trans (le_of_eq ?_)
    simp [normHi]

theorem normTail_side (d : Degree) :
    2 * (degreeN d : ℝ) * sigmaSig (degreeN d) ^ 2 < (normLimit d : ℝ) + 1 := by
  have hb := sigma_tiltB d
  have hs : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  have hpos : 0 < 2 * (degreeN d : ℝ) * sigmaSig (degreeN d) ^ 2 := by
    have : (0 : ℝ) < degreeN d := by cases d <;> norm_num [degreeN]
    positivity
  unfold NormTail.tiltB at hb
  rw [le_div_iff₀ hpos] at hb
  linarith

theorem normFail_le (d : Degree) :
    prob (prodDist (degreeN d) (sigmaSig (degreeN d))) (normFail d) ≤ (normHi d : ℝ) := by
  have hs : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  have hside := normTail_side d

  exact (NormTail.normTail_chernoff d _ hs hside.le).trans (normBound_le d)
end FalconQ64.Math.GateNumbers
