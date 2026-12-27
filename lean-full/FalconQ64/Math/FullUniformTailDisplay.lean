/-
The norm tail in the uniform-target calculation.  To enclose the real
expression, use exp(n(1-u+log u)) = (u*exp(1-u))^n.  This avoids
rounding a logarithm near 0.19 before multiplying by n.
-/
import FalconQ64.Math.FullUniformNorm
import FalconQ64.Math.ExpEnclosure

set_option autoImplicit false
namespace FalconQ64.Math.FullUniform.Display
open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Output (degreeN normLimit)
open FalconQ64.Math.GateNumbers (sLo sHi sigmaSig_bounds sigmaSig_range)

def uLo : Degree → ℚ
  | .n512 => 1.2099999751103023
  | .n1024 => 1.2099999962195002
def uHi : Degree → ℚ
  | .n512 => 1.2099999751103024
  | .n1024 => 1.2099999962195003
def expLo : Degree → ℚ
  | .n512 => 0.8105842661453840
  | .n1024 => 0.8105842490346005
def expHi : Degree → ℚ
  | .n512 => 0.8105842661453843
  | .n1024 => 0.8105842490346008
def tailLo : Degree → ℕ | .n512 => 4906455545 | .n1024 => 240732
def tailHi : Degree → ℕ | .n512 => 4906455546 | .n1024 => 240733

theorem tilt_bounds (d : Degree) :
    (uLo d : ℝ) ≤ tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d)) ∧
      tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d)) ≤ (uHi d : ℝ) := by
  have ⟨hL, hH⟩ := sigmaSig_bounds d
  have hp : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  have hn : (0 : ℝ) < degreeN d := by cases d <;> norm_num [degreeN]
  have hlo : (0 : ℝ) < sLo d := by cases d <;> norm_num [sLo]
  have h1 : (0 : ℝ) < uLo d := by cases d <;> norm_num [uLo]
  have h2 : (0 : ℝ) < uHi d := by cases d <;> norm_num [uHi]
  unfold tilt
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · refine le_trans (b := (uLo d : ℝ) * (2 * (degreeN d : ℝ) * (sHi d : ℝ)^2))
      (by gcongr) ?_
    cases d <;> norm_num [uLo, sHi, degreeN, normLimit]
  · refine le_trans (b := (uHi d : ℝ) * (2 * (degreeN d : ℝ) * (sLo d : ℝ)^2))
      ?_ (by gcongr)
    cases d <;> norm_num [uHi, sLo, degreeN, normLimit]

theorem exp_bounds (d : Degree) {u : ℝ} (hlo : (uLo d : ℝ) ≤ u) (hhi : u ≤ (uHi d : ℝ)) :
    (expLo d : ℝ) ≤ Real.exp (1-u) ∧ Real.exp (1-u) ≤ (expHi d : ℝ) := by
  have hl : expLo d ≤ ExpEnclosure.tr (1-uHi d) - ExpEnclosure.err (1-uHi d) := by cases d <;> decide +kernel
  have hh : ExpEnclosure.tr (1-uLo d) + ExpEnclosure.err (1-uLo d) ≤ expHi d := by cases d <;> decide +kernel
  have h1 := ((Rat.cast_le (K := ℝ)).2 hl).trans
    (ExpEnclosure.enclosure _ (by cases d <;> decide +kernel)).1
  have h2 := (ExpEnclosure.enclosure _ (by cases d <;> decide +kernel)).2.trans ((Rat.cast_le (K := ℝ)).2 hh)
  rw [Rat.cast_sub, Rat.cast_one] at h1 h2
  exact ⟨h1.trans (Real.exp_le_exp.mpr (sub_le_sub_left hhi _)),
    (Real.exp_le_exp.mpr (sub_le_sub_left hlo _)).trans h2⟩

theorem tail_powers (d : Degree) :
    (tailLo d : ℚ) / 10^14 ≤ (uLo d * expLo d) ^ degreeN d ∧
      (uHi d * expHi d) ^ degreeN d ≤ (tailHi d : ℚ) / 10^14 := by
  cases d <;> decide +kernel

theorem tail_bounds (d : Degree) :
    let u := tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d))
    (tailLo d : ℝ) / 10^14 ≤ normTerm (degreeN d) u ∧
      normTerm (degreeN d) u ≤ (tailHi d : ℝ) / 10^14 := by
  intro u
  obtain ⟨hl, hh⟩ := tilt_bounds d
  have hpos : (0 : ℝ) < uLo d := by cases d <;> norm_num [uLo]
  have hp : 0 < u := hpos.trans_le hl
  have he : (0 : ℝ) < expLo d := by cases d <;> norm_num [expLo]
  obtain ⟨h1, h2⟩ := exp_bounds d hl hh
  have lo := (Rat.cast_le (K := ℝ)).2 (tail_powers d).1
  have hi := (Rat.cast_le (K := ℝ)).2 (tail_powers d).2
  push_cast at lo hi
  rw [normTerm, Real.exp_nat_mul, Real.exp_add, Real.exp_log hp, mul_comm _ u]
  exact ⟨lo.trans (pow_le_pow_left₀ (mul_pos hpos he).le
      (mul_le_mul hl h1 he.le hp.le) _),
    (pow_le_pow_left₀ (by positivity) (mul_le_mul hh h2 (Real.exp_pos _).le
      (hp.le.trans hh)) _).trans hi⟩

end FalconQ64.Math.FullUniform.Display
