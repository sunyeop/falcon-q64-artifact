/-
Appendix A.2. The four slots are canonical modulo q² after the final
forward reductions. The determinant uses an unsigned offset of q⁴.
-/
import FalconQ64.Math.Gram

set_option autoImplicit false

namespace FalconQ64.Math.Gram
open FalconQ64.Spec.Gram

/-- Common bound for Gram entries and the sum before either subtraction. -/
theorem lifted_accumulator_limit :
    2 * (QQ * QQ) = 2 * Q ^ 4 ∧ 2 * Q ^ 4 < 2 ^ 56 := by
  decide +kernel

private theorem accumulator_lt {s : ℕ} (h : s < 2 * (QQ * QQ)) : s < 2 ^ 56 :=
  h.trans (lifted_accumulator_limit.1.trans_lt lifted_accumulator_limit.2)

theorem lifted_dot_lt {a b c d : ℕ}
    (ha : a < QQ) (hb : b < QQ) (hc : c < QQ) (hd : d < QQ) :
    a * b + c * d < 2 ^ 56 := by
  apply accumulator_lt
  rw [two_mul]
  exact Nat.add_lt_add (Nat.mul_lt_mul'' ha hb) (Nat.mul_lt_mul'' hc hd)

theorem lifted_offset_lt {a d : ℕ} (ha : a < QQ) (hd : d < QQ) :
    a * d + QQ * QQ < 2 ^ 56 := by
  apply accumulator_lt
  rw [two_mul]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul'' ha hd) _

theorem lifted_subtrahend_le {b c : ℕ} (hb : b < QQ) (hc : c < QQ) :
    b * c ≤ QQ * QQ - Q := by
  have h : (QQ - 1) * (QQ - 1) ≤ QQ * QQ - Q := by decide +kernel
  exact (Nat.mul_le_mul (Nat.le_sub_one_of_lt hb) (Nat.le_sub_one_of_lt hc)).trans h

theorem lifted_determinant_lt {a b c d : ℕ}
    (ha : a < QQ) (hb : b < QQ) (hc : c < QQ) (hd : d < QQ) :
    Q + b * c ≤ a * d + QQ * QQ ∧ a * d + QQ * QQ - Q - b * c < 2 ^ 56 := by
  have h := lifted_offset_lt ha hd
  have h' := lifted_subtrahend_le hb hc
  have hq : Q ≤ QQ * QQ := by decide +kernel
  omega

end FalconQ64.Math.Gram
