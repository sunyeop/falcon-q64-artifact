/-
Uniform target in b4413e1. Remove the failed norm test by the exact
weight ratio at s and s√u, taking u = L / (2 n s²).
-/
import FalconQ64.Math.FullUniformMass

set_option autoImplicit false

noncomputable section

namespace FalconQ64.Math.FullUniform

open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Output (degreeN normLimit)
open FalconQ64.Math.GateEvents (normFail)
open FalconQ64.Math.GateNumbers (sigmaSig_bounds sigmaSig_range sHi normHi)

def tilt (n L : ℕ) (s : ℝ) : ℝ := (L : ℝ) / (2 * (n : ℝ) * s ^ 2)

def normTerm (n : ℕ) (u : ℝ) := Real.exp ((n : ℝ) * (1 - u + Real.log u))

def normSq (x : List ℤ) : ℝ := (x.map fun a : ℤ => (a : ℝ)^2).sum

theorem normSq_eq (x : List ℤ) : normSq x = ((x.map (· ^ 2)).sum : ℤ) := by
  unfold normSq
  induction x with
  | nil => simp
  | cons a x ih => simp [ih]

/-- Identity in the norm comparison of the full version. -/
theorem weight_ratio {n : ℕ} {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (x : List ℤ) (hx : x.length = 2*n) :
    weight s x =
      u^n * Real.exp (-(1 - 1/u) * normSq x / (2 * s^2)) * weight (s * Real.sqrt u) x := by
  have hw : 0 < s * Real.sqrt u := by positivity
  have hz := upper_pos hs
  have hZ : ZUpper (s * Real.sqrt u) = ZUpper s * Real.sqrt u := by unfold ZUpper; ring
  have hE : -((x.map fun a : ℤ => (a : ℝ)^2).sum) / (2 * s ^ 2) =
      -(1 - 1/u) * normSq x / (2 * s ^ 2) +
      -((x.map fun a : ℤ => (a : ℝ)^2).sum) / (2 * (s * Real.sqrt u)^2) := by
    rw [mul_pow s, Real.sq_sqrt hu.le]
    unfold normSq
    field_simp
    ring
  rw [weight_eq_exp hs, weight_eq_exp hw, hx, hZ, mul_pow (ZUpper s), pow_mul (Real.sqrt u),
    Real.sq_sqrt hu.le, hE, Real.exp_add]
  field_simp

theorem weight_le_normTerm {n L : ℕ} {s u : ℝ} (hn : 0 < n)
    (hs : 0 < s) (hu : 1 < u) (he : u = tilt n L s)
    (x : List ℤ) (hx : x.length = 2*n) (hL : (L : ℝ) < normSq x) :
    weight s x ≤ normTerm n u * weight (s * Real.sqrt u) x := by
  have hp : 0 < u := by linarith
  have hL' : (L : ℝ) = u * (2 * (n : ℝ) * s^2) := by
    rw [he, tilt, div_mul_cancel₀ _ (by positivity)]
  have hra : 0 < 1 - 1/u := sub_pos.mpr ((div_lt_one hp).mpr hu)
  have hExp : -(1 - 1/u) * normSq x / (2 * s^2) ≤ (n : ℝ) * (1-u) := by
    calc
      _ ≤ -(1 - 1/u) * (L : ℝ) / (2 * s^2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hL.le (by linarith))
          (by positivity)
      _ = _ := by rw [hL']; field_simp; ring
  rw [weight_ratio hs hp x hx]
  apply mul_le_mul_of_nonneg_right
  · rw [← Real.exp_log hp, ← Real.exp_nat_mul]
    rw [← Real.exp_add, normTerm, Real.exp_le_exp]
    rw [Real.log_exp, Real.exp_log hp]
    linarith
  · rw [weight_eq_exp (by positivity : 0 < s * Real.sqrt u)]
    exact div_nonneg (Real.exp_pos _).le (pow_nonneg (upper_pos (by positivity)).le _)

theorem u_lower (d : Degree) :
    (1.2099999 : ℝ) ≤ tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d)) := by
  obtain ⟨-, hi⟩ := sigmaSig_bounds d
  have sp : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  have h2 : sigmaSig (degreeN d) ^ 2 ≤ (sHi d : ℝ) ^ 2 := pow_le_pow_left₀ sp.le hi 2
  have hn : (0 : ℝ) < degreeN d := by cases d <;> norm_num [degreeN]
  unfold tilt
  rw [le_div_iff₀ (by positivity)]
  calc (1.2099999 : ℝ) * (2 * (degreeN d : ℝ) * sigmaSig (degreeN d) ^ 2)
      ≤ (1.2099999) * (2 * (degreeN d : ℝ) * (sHi d : ℝ) ^ 2) := by gcongr
    _ ≤ ((normLimit d : ℕ) : ℝ) := by cases d <;> norm_num [sHi, degreeN, normLimit]

/-- Sum the pointwise comparison over the excluded integer vectors. -/
theorem mass_norm_le (d : Degree) :
    mass (degreeN d) (sigmaSig (degreeN d)) (normFail d) ≤
      normTerm (degreeN d) (tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d))) := by
  let n := degreeN d
  let s := sigmaSig (degreeN d)
  let u := tilt n (normLimit d) s
  have hn : 0 < n := by cases d <;> norm_num [n, degreeN]
  have hs : 5/4 ≤ s := (sigmaSig_range d).1
  have hp : 0 < s := by linarith
  have hu : 1 < u := lt_of_lt_of_le (by norm_num) (u_lower d)
  have hw : 5/4 ≤ s * Real.sqrt u :=
    hs.trans (le_mul_of_one_le_right hp.le (Real.one_le_sqrt.mpr hu.le))
  have hw0 : 0 < s * Real.sqrt u := by linarith
  have ht : 0 ≤ normTerm n u := (Real.exp_pos _).le
  calc
    _ ≤ ∑' x, normTerm n u * density n (s * Real.sqrt u) x := by
      refine ((density_summable n hp).indicator (normFail d)).tsum_le_tsum (fun x => ?_)
        ((density_summable n hw0).mul_left _)
      by_cases hx : x ∈ normFail d
      · rw [Set.indicator_of_mem hx]
        change (normLimit d : ℤ) < (x.map (· ^ 2)).sum at hx
        by_cases hl : x.length = 2*n
        · rw [density, density, ite_eq_left hl, ite_eq_left hl]
          apply weight_le_normTerm (L := normLimit d) hn hp hu rfl x hl
          rw [normSq_eq]
          exact_mod_cast hx
        · rw [density, density, ite_eq_right hl, ite_eq_right hl, mul_zero]
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg ht (density_nonneg n hw0 x)
    _ ≤ normTerm n u := by
      rw [tsum_mul_left]
      exact mul_le_of_le_one_right ht (density_total n hw)

/-- Without rounding L up to the next integer, u is slightly below 1.21.
The common rational comparison point is 1.2099999. -/
private theorem log_bound : Real.log 1.2099999 ≤ (0.1906209 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hb := (abs_le.mp (Real.exp_bound (by norm_num : |(0.1906209 : ℝ)| ≤ 1)
    (by decide : 0 < 8))).1
  norm_num [Nat.factorial, Finset.sum_range_succ] at hb
  linarith

private theorem exponent_bound (u : ℝ) (hu : 1.2099999 ≤ u) :
    512 * (1-u+Real.log u) ≤ -(9.922 : ℝ) := by
  have hp : 0 < u := by linarith
  have hx := Real.log_le_sub_one_of_pos (show 0 < u / 1.2099999 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at hx
  have hl := log_bound
  have ha : Real.log u - Real.log 1.2099999 + 1 ≤ u / 1.2099999 := by linarith only [hx]
  rw [le_div_iff₀ (by norm_num)] at ha
  linarith only [hu, ha, hl]

private theorem exp_bound : Real.exp (-(9.922 : ℝ)) ≤ 491 / 10 ^ 7 := by
  have hb := (abs_le.mp (Real.exp_bound (by norm_num : |(0.620125 : ℝ)| ≤ 1)
    (by decide : 0 < 8))).1
  norm_num [Nat.factorial, Finset.sum_range_succ] at hb
  have h : (1.85914 : ℝ) ≤ Real.exp 0.620125 := by linarith
  rw [Real.exp_neg, show (9.922 : ℝ) = (16 : ℕ) * 0.620125 by norm_num, Real.exp_nat_mul]
  calc
    _ ≤ ((1.85914 : ℝ)^16)⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h 16)
    _ ≤ _ := by norm_num

theorem normTerm_bound (d : Degree) :
    normTerm (degreeN d) (tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d))) ≤
      (normHi d : ℝ) := by
  have h := exponent_bound _ (u_lower d)
  have h' := (Real.exp_le_exp.mpr h).trans exp_bound
  unfold normTerm
  cases d with
  | n512 => simpa only [normHi, degreeN, Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_pow] using h'
  | n1024 =>
    let u := tilt (degreeN .n1024) (normLimit .n1024) (sigmaSig (degreeN .n1024))
    change Real.exp (((1024 : ℕ) : ℝ) * (1 - u + Real.log u)) ≤ _
    have he : ((1024 : ℕ) : ℝ) * (1 - u + Real.log u) =
        512 * (1 - u + Real.log u) + 512 * (1 - u + Real.log u) := by push_cast; ring
    rw [he, Real.exp_add, ← sq]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h' 2).trans (by norm_num [normHi])

end FalconQ64.Math.FullUniform
