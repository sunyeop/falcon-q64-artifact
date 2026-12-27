/-
The twelve-digit upward rounding printed by check80.py for the uniform
hashed point.  The interval encloses the analytical rejection bound.
It does not give a lower bound on the probability of rejection.
-/
import FalconQ64.Math.FullUniformAcceptance
import FalconQ64.Math.FullUniformDisplay
import FalconQ64.Math.FullUniformTailDisplay

set_option autoImplicit false
namespace FalconQ64.Math.FullUniform.Display
open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Output (degreeN normLimit)

def rounded : Degree → ℕ | .n512 => 453746140 | .n1024 => 2172718333

def Encloses (d : Degree) (x : ℝ) : Prop :=
  (rounded d : ℝ) - 1 < x * 10^12 ∧ x * 10^12 < (rounded d : ℝ)

theorem rejection_interval (d : Degree) :
    Encloses d (1 - A d (sigmaSig (degreeN d)) +
      normTerm (degreeN d) (tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d)))) := by
  obtain ⟨lA, hA⟩ := mass_bounds d
  obtain ⟨lT, hT⟩ := tail_bounds d
  have left : (rounded d : ℝ) - 1 <
      (1 - (massHi d : ℝ) / 10^14 + (tailLo d : ℝ) / 10^14) * 10^12 := by
    cases d <;> norm_num [rounded, massHi, tailLo]
  have right : (1 - (massLo d : ℝ) / 10^14 + (tailHi d : ℝ) / 10^14) * 10^12 <
      (rounded d : ℝ) := by
    cases d <;> norm_num [rounded, massLo, tailHi]
  exact ⟨left.trans_le (mul_le_mul_of_nonneg_right
      (add_le_add (sub_le_sub_left hA _) lT) (by norm_num)),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (sub_le_sub_left lA _) hT) (by norm_num)) right⟩

theorem derivative_interval (d : Degree) :
    Encloses d (1 - byDerivativeMass d (sigmaSig (degreeN d)) +
      normTerm (degreeN d) (tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d)))) := by
  rw [(numerical_agreement d).1]
  exact rejection_interval d

theorem below_limit (d : Degree) :
    (rounded d : ℝ) / 10^12 <
      (if degreeN d = 512 then 454 / 1000000 else 2173 / 1000000) := by
  cases d <;> norm_num [rounded, degreeN]

end FalconQ64.Math.FullUniform.Display
