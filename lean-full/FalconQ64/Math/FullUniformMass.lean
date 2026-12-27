/-
Uniform hashed target in b4413e1. The normalizer upper bound in each
conditional law supplies a pointwise lower bound. Its product on the
integer lattice is a subprobability, with no additional coset factor.
-/
import FalconQ64.Math.QueryUniform
import FalconQ64.Math.FullUniformGeometry

set_option autoImplicit false

noncomputable section

namespace FalconQ64.Math.FullUniform

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly KeyCond Matching)
open FalconQ64.Math.GateEvents FalconQ64.Math.CandidateDist
open FalconQ64.Math.ProductReference (sq2_xOf sigmaSig_ge prod_gauss summable_reference)

variable {n : ℕ}

def ZUpper (s : ℝ) := (1 + deltaTheta) * (Real.sqrt (2 * Real.pi) * s)

def atomWeight (s : ℝ) (a : ℤ) :=
  Real.exp (-((a : ℝ) ^ 2) / (2 * s ^ 2)) / ZUpper s

def massRatio (s : ℝ) := gaussNorm 0 (1 / s) / ZUpper s

theorem upper_pos {s : ℝ} (hs : 0 < s) : 0 < ZUpper s := by
  have hd : 0 < deltaTheta := by norm_num [deltaTheta, poissonQ0]
  unfold ZUpper
  positivity

theorem atomWeight_pos {s : ℝ} (hs : 0 < s) (a : ℤ) : 0 < atomWeight s a :=
  div_pos (Real.exp_pos _) (upper_pos hs)

theorem ratio_pos {s : ℝ} (hs : 0 < s) : 0 < massRatio s :=
  div_pos (gaussNorm_pos (one_div_ne_zero hs.ne')) (upper_pos hs)

theorem ratio_le_one {s : ℝ} (hs : 5 / 4 ≤ s) : massRatio s ≤ 1 :=
  (div_le_one (upper_pos (by linarith : 0 < s))).mpr (gaussNorm_bounds 0 s hs).2

theorem atom_eq {s : ℝ} (hs : 0 < s) (a : ℤ) :
    atomWeight s a = massRatio s * discreteGaussian 0 (1 / s) a := by
  have hZ := gaussNorm_pos (c := 0) (v := 1 / s) (one_div_ne_zero hs.ne')
  have hu := upper_pos hs
  unfold massRatio atomWeight discreteGaussian gaussWeight
  have he : -((1 / s) ^ 2 * ((a : ℝ) - 0) ^ 2) / 2 =
      -((a : ℝ) ^ 2) / (2 * s ^ 2) := by field_simp; ring
  rw [he]
  field_simp

theorem atom_mass_le_one {s : ℝ} (hs : 5 / 4 ≤ s) :
    Summable (atomWeight s) ∧ ∑' a, atomWeight s a ≤ 1 := by
  have hp : 0 < s := by linarith
  have hv := one_div_ne_zero hp.ne'
  rw [show atomWeight s = fun a => massRatio s * discreteGaussian 0 (1 / s) a
    from funext (atom_eq hp)]
  rw [tsum_mul_left, discreteGaussian_tsum hv, mul_one]
  exact ⟨(discreteGaussian_summable hv).mul_left _, ratio_le_one hs⟩

def weight (s : ℝ) (x : List ℤ) := (x.map (atomWeight s)).prod

theorem weight_neg (s : ℝ) (x : List ℤ) : weight s (x.map Neg.neg) = weight s x := by
  simp [weight, List.map_map, Function.comp_def, atomWeight]
  rfl

theorem weight_eq {s : ℝ} (hs : 0 < s) (x : List ℤ) :
    weight s x = massRatio s ^ x.length * (x.map (discreteGaussian 0 (1 / s))).prod := by
  unfold weight
  induction x with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ, atom_eq hs]
    ring

theorem weight_eq_exp {s : ℝ} (hs : 0 < s) (x : List ℤ) :
    weight s x = Real.exp (-((x.map fun a : ℤ => (a : ℝ)^2).sum) /
        (2 * s ^ 2)) / ZUpper s ^ x.length := by
  have hZ := gaussNorm_pos (c := 0) (v := 1 / s) (one_div_ne_zero hs.ne')
  have hu := upper_pos hs
  rw [weight_eq hs, prod_gauss s hs, massRatio, div_pow]
  field_simp

def density (n : ℕ) (s : ℝ) (x : List ℤ) :=
  if x.length = 2*n then weight s x else 0

theorem density_eq (n : ℕ) {s : ℝ} (hs : 0 < s) (x : List ℤ) :
    density n s x = massRatio s ^ (2*n) * dens (prodDist n s) x := by
  rw [density, NormTail.prodDist_dens n _ hs]
  by_cases hx : x.length = 2*n
  · rw [ite_eq_left hx, ite_eq_left hx, weight_eq hs, hx]
  · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]

theorem density_nonneg (n : ℕ) {s : ℝ} (hs : 0 < s) (x : List ℤ) :
    0 ≤ density n s x := by
  rw [density_eq n hs]
  exact mul_nonneg (pow_nonneg (ratio_pos hs).le _) ((dens_isProb _).nonneg _)

theorem density_summable (n : ℕ) {s : ℝ} (hs : 0 < s) : Summable (density n s) := by
  rw [funext (density_eq n hs)]
  exact (dens_isProb _).summable.mul_left _

theorem density_total (n : ℕ) {s : ℝ} (hs : 5 / 4 ≤ s) :
    ∑' x, density n s x ≤ 1 := by
  have hp : 0 < s := by linarith
  rw [funext (density_eq n hp), tsum_mul_left, (dens_isProb _).tsum_one, mul_one]
  exact pow_le_one₀ (ratio_pos hp).le (ratio_le_one hs)

def mass (n : ℕ) (s : ℝ) (E : Set (List ℤ)) := ∑' x, E.indicator (density n s) x

theorem mass_eq (n : ℕ) {s : ℝ} (hs : 0 < s) (E : Set (List ℤ)) :
    mass n s E = massRatio s ^ (2*n) * prob (prodDist n s) E := by
  classical
  rw [mass, prob_eq_massOn, massOn, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases h : x ∈ E <;> simp [h, density_eq n hs]

/-- Equation for one path in the manuscript convention. The direction is
the first component of distP_dens_bounds, using the normalizer upper bound. -/
theorem dens_lower (f g F G : Poly n) (hk : KeyCond n f g F G) (c : Fin n → Fin 12289)
    (zs : List ℤ) (hl : zs.length = 2*n) :
    (12289 : ℝ) ^ n * weight (sigmaSig n) (paperList f g F G c zs) ≤
      dens (distP f g F G (targetOf f F c)) zs := by
  have hs : 0 < sigmaSig n := by linarith [sigmaSig_ge hk.deg]
  have hb := (IdealDensity.distP_dens_bounds hk (targetOf f F c) zs hl).1
  unfold IdealDensity.refDens at hb
  rw [sq2_xOf f g F G hk c zs] at hb
  rw [paperList_eq, weight_neg, weight_eq_exp hs, TargetCoset.xList_length,
    ZUpper, mul_pow]
  refine le_trans (le_of_eq ?_) hb
  rw [← div_mul_eq_div_div, mul_div_assoc', mul_comm ((1 + deltaTheta) ^ (2*n))]

/-- Average over all q^n uniform targets, cancelling q^n after the
bijective change of variables. E is expressed in the xList convention. -/
theorem mass_le_average (f g F G : Poly n) (h : Fin n → ℕ) (hk : KeyCond n f g F G)
    (hm : Matching n f g h) (E : Set (List ℤ)) :
    mass n (sigmaSig n) E ≤
      (∑ c : Fin n → Fin 12289,
        prob (distP f g F G (targetOf f F c)) {zs | xList f g F G c zs ∈ E}) /
        (12289 : ℝ) ^ n := by
  classical
  have hs : 0 < sigmaSig n := by linarith [sigmaSig_ge hk.deg]
  let Φ : List ℤ → ℝ := fun x =>
    (12289 : ℝ) ^ n * E.indicator (density n (sigmaSig n)) x
  have hΦs : Summable Φ := ((density_summable n hs).indicator E).mul_left _
  have hΦL : ∀ x, x.length ≠ 2*n → Φ x = 0 := by
    intro x hx
    by_cases h : x ∈ E <;> simp [Φ, h, density, hx]
  have key := coset_sum_eq f g F G h hk hm Φ hΦL hΦs
  have hq : 0 < (12289 : ℝ) ^ n := by positivity
  rw [le_div_iff₀ hq, mul_comm]
  have htotal : (12289 : ℝ)^n * mass n (sigmaSig n) E = ∑' x, Φ x := by
    unfold Φ mass
    rw [tsum_mul_left]
  rw [htotal, ← key]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [prob_eq_massOn, massOn]
  have hp := dens_isProb (distP f g F G (targetOf f F c))
  refine (summable_reference f g F G h hk hm c Φ hΦs).tsum_le_tsum (fun zs => ?_)
    (hp.summable.indicator _)
  by_cases hl : zs.length = 2*n
  · rw [ite_eq_left hl]
    by_cases he : xList f g F G c zs ∈ E
    · have hx := dens_lower f g F G hk c zs hl
      rw [paperList_eq, weight_neg] at hx
      rw [Set.indicator_of_mem (show zs ∈ {zs | xList f g F G c zs ∈ E} from he)]
      unfold Φ
      rw [Set.indicator_of_mem he, density, ite_eq_left (TargetCoset.xList_length f g F G c zs)]
      exact hx
    · rw [Set.indicator_of_notMem (show zs ∉ {zs | xList f g F G c zs ∈ E} from he)]
      simp [Φ, he]
  · rw [ite_eq_right hl]
    exact Set.indicator_nonneg (fun x _ => hp.nonneg x) zs

end FalconQ64.Math.FullUniform
