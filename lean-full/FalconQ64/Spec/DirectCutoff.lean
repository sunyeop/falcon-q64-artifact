/-
Both Rust samplers use the same Q64 arithmetic before the final shift.
The unsigned prefix has 20 bits in the shared sampler and 16 in independent80.
-/
import FalconQ64.Spec.DirectGroup

set_option autoImplicit false

namespace FalconQ64.Spec.DirectGroup

/-- The two words of the integer threshold at the chosen prefix precision.
Shifts giving a zero result are made explicit at the word boundaries. -/
def splitCutoff (bits mass power : ℕ) : ℕ × ℕ :=
  let hi := if power < bits then mass / 2 ^ (power + (64 - bits)) else 0
  let lo := if power < bits then mass * 2 ^ (bits - power) % 2 ^ 64
    else if power < 64 + bits then mass / 2 ^ (power - bits) % 2 ^ 64 else 0
  (hi, lo)

/-- Q64 mass before shifting by the integer part of the exponent. -/
def endpointMass (y scale : ℕ) : ℕ :=
  let fraction := y * 2 ^ 12 % 2 ^ 64
  let q0 := 18446744073709550324 - highProduct fraction 399572145162490215
  let q2 := 4327536027821671 - highProduct fraction 31246030782652
  let q4 := 169195038448 - highProduct fraction 725120990
  let square := highProduct fraction fraction
  let weight := q0 + highProduct square (q2 + highProduct square q4)
  highProduct scale (squareFive weight)

/-- The polynomial and five squarings are independent of the prefix width. -/
def endpointAt (bits distance scaledSquare scale : ℕ) : ℕ × ℕ :=
  let y := highProduct (highProduct distance distance) scaledSquare
  let power := y / 2 ^ 52
  splitCutoff bits (endpointMass y scale) power

theorem endpointAt_shared (d ss sc : ℕ) : endpointAt 20 d ss sc = endpoint d ss sc := rfl

/-- Recombining the two words gives a single floor, including underflow. -/
theorem splitCutoff_word (bits M p : ℕ) (hb : bits ≤ 64) (hM : M < 2 ^ 64) :
    2 ^ 64 * (splitCutoff bits M p).1 + (splitCutoff bits M p).2 = M * 2 ^ bits / 2 ^ p := by
  simp only [splitCutoff]
  by_cases h : p < bits
  · rw [ite_eq_left h, ite_eq_left h]
    have e1 : M * 2 ^ bits / 2 ^ p = M * 2 ^ (bits - p) := by
      rw [show (2 : ℕ) ^ bits = 2 ^ (bits - p) * 2 ^ p by rw [← pow_add]; congr 1; omega, ← mul_assoc,
        Nat.mul_div_cancel _ (by positivity)]
    have e2 : M * 2 ^ (bits - p) / 2 ^ 64 = M / 2 ^ (p + (64 - bits)) := by
      rw [show (2 : ℕ) ^ 64 = 2 ^ (p + (64 - bits)) * 2 ^ (bits - p) by rw [← pow_add]; congr 1; omega,
        Nat.mul_div_mul_right _ _ (by positivity)]
    rw [e1, ← e2, Nat.div_add_mod]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_add]
    have e1 : M * 2 ^ bits / 2 ^ p = M / 2 ^ (p - bits) := by
      rw [show (2 : ℕ) ^ p = 2 ^ (p - bits) * 2 ^ bits by rw [← pow_add]; congr 1; omega,
        Nat.mul_div_mul_right _ _ (by positivity)]
    rw [e1]
    by_cases hlim : p < 64 + bits
    · rw [ite_eq_left hlim]
      apply Nat.mod_eq_of_lt
      calc M / 2 ^ (p - bits) ≤ M := Nat.div_le_self _ _
        _ < 2 ^ 64 := hM
    · rw [ite_eq_right hlim]
      symm
      apply Nat.div_eq_of_lt
      calc M < 2 ^ 64 := hM
        _ ≤ 2 ^ (p - bits) := Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem hp_le_left (a b : ℕ) (hb : b < 2 ^ 64) : highProduct a b ≤ a := by
  unfold highProduct
  rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
  have := Nat.mul_le_mul_left a hb.le
  omega

private theorem hp_le_right (a b : ℕ) (ha : a < 2 ^ 64) : highProduct a b ≤ b := by
  simpa only [highProduct, Nat.mul_comm a b] using hp_le_left b a ha

private theorem hp_square (a : ℕ) (ha : a < 2 ^ 64) : highProduct a a < 2 ^ 64 :=
  (hp_le_left a a ha).trans_lt ha

/-- The subtracted linear term dominates the remaining positive terms in the
fixed-point polynomial. This also bounds all five squarings and the last product. -/
theorem endpointMass_lt (y sc : ℕ) (hsc : sc < 2 ^ 64) : endpointMass y sc < 2 ^ 64 := by
  let f := y * 2 ^ 12 % 2 ^ 64
  let q4 := 169195038448 - highProduct f 725120990
  let q2 := 4327536027821671 - highProduct f 31246030782652 + highProduct (highProduct f f) q4
  let w := 18446744073709550324 - highProduct f 399572145162490215 + highProduct (highProduct f f) q2
  have hf : f < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have h4 := hp_le_right _ q4 (hp_square _ hf)
  have hq : q2 ≤ 399572145162490215 := by
    have hq4 : q4 ≤ 169195038448 := Nat.sub_le _ _
    unfold q2
    omega
  have hsub := hp_le_right _ 399572145162490215 hf
  have hrest : highProduct (highProduct f f) q2 ≤ highProduct f 399572145162490215 :=
    Nat.div_le_div_right (Nat.mul_le_mul (hp_le_left _ _ hf) hq)
  have hw : w < 2 ^ 64 := by unfold w; omega
  have hs : squareFive w < 2 ^ 64 :=
    hp_square _ (hp_square _ (hp_square _ (hp_square _ (hp_square _ hw))))
  exact (hp_le_left sc _ hs).trans_lt hsc

theorem endpointAt_lo_lt (bits d ss sc : ℕ) : (endpointAt bits d ss sc).2 < 2 ^ 64 := by
  simp only [endpointAt, splitCutoff]
  split_ifs <;> first | exact Nat.mod_lt _ (by norm_num) | norm_num

/-- The independent80 threshold drops four low bits of the shared threshold.
Thus the same error analysis for the Q64 mass applies to either precision. -/
theorem endpointAt_16_word (d ss sc : ℕ) (hsc : sc < 2 ^ 64) :
    2 ^ 64 * (endpointAt 16 d ss sc).1 + (endpointAt 16 d ss sc).2 =
      (2 ^ 64 * (endpoint d ss sc).1 + (endpoint d ss sc).2) / 16 := by
  rw [← endpointAt_shared]
  simp only [endpointAt]
  rw [splitCutoff_word 16 _ _ (by norm_num) (endpointMass_lt _ _ hsc),
      splitCutoff_word 20 _ _ (by norm_num) (endpointMass_lt _ _ hsc), Nat.div_div_eq_div_mul]
  rw [show (2 : ℕ) ^ 20 = 2 ^ 16 * 16 by norm_num, ← mul_assoc,
      Nat.mul_div_mul_right _ _ (by norm_num)]

end FalconQ64.Spec.DirectGroup
