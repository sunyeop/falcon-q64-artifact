/-
The integer Weight algorithm of Appendix C for both prefix lengths.
The algorithm uses a remainder modulo 2^52. The Q64 implementation shifts
first and then keeps the low 64 bits. These operations agree exactly.
-/
import FalconQ64.Math.IndependentLeafAlgorithm

set_option autoImplicit false

namespace FalconQ64.Math.IndependentLeafAlgorithm

open FalconQ64.Spec FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.DirectGroup (highProduct scaledSquareOf scaleOf squareFive endpointMass)
open FalconQ64.Math.DirectCellMass (cellW)

/-- Weight with the two scale constants and six coefficients printed in the
paper. The final division is in unbounded natural numbers. -/
def algorithmWeight (bits w : ℕ) (c z : ℤ) : ℕ :=
  let D := distance c z
  let Y := highProduct (highProduct w w) 13306513097844322492
  let Y' := highProduct w 7359186146747302452
  let x := highProduct (highProduct D D) Y
  let ω := x / 2 ^ 52
  let ρ := 2 ^ 12 * (x % 2 ^ 52)
  let ρ₂ := highProduct ρ ρ
  let χ₀ := 18446744073709550324 - highProduct ρ 399572145162490215
  let χ₁ := 4327536027821671 - highProduct ρ 31246030782652
  let χ₂ := 169195038448 - highProduct ρ 725120990
  let Φ := χ₀ + highProduct ρ₂ (χ₁ + highProduct ρ₂ χ₂)
  2 ^ bits * highProduct Y' (squareFive Φ) / 2 ^ ω

theorem fraction_shift (x : ℕ) : 2 ^ 12 * (x % 2 ^ 52) = x * 2 ^ 12 % 2 ^ 64 := by
  omega

theorem algorithmWeight_eq (bits w : ℕ) (c z : ℤ) :
    algorithmWeight bits w c z =
      let d := distance c z
      let x := highProduct (highProduct d d) (scaledSquareOf w)
      endpointMass x (scaleOf w) * 2 ^ bits / 2 ^ (x / 2 ^ 52) := by
  simp only [algorithmWeight, fraction_shift]
  rw [Nat.mul_comm (2 ^ bits)]
  rfl

theorem weight16_paper (w : ℕ) (c z : ℤ) : algorithmWeight 16 w c z = weight16 w c z :=
  algorithmWeight_eq 16 w c z

/-- Four low bits of the larger cutoff are lost and no other term changes. -/
theorem weight_precision (w : ℕ) (c z : ℤ) :
    algorithmWeight 16 w c z = algorithmWeight 20 w c z / 16 := by
  simp only [algorithmWeight_eq, Nat.div_div_eq_div_mul]
  rw [show (2 : ℕ) ^ 20 = 2 ^ 16 * 16 by norm_num, ← mul_assoc,
    Nat.mul_div_mul_right _ _ (by norm_num)]

/-- The same signed-center formula gives the shared cutoff before depletion. -/
theorem weight20_paper (w : ℕ) (c : ℤ) (j : ℕ) (hj : j < 36) (hw : w < 2 ^ 64) :
    algorithmWeight 20 w c (neighbor c j) = cellW w (fraction c) j := by
  simp only [algorithmWeight_eq, distance_eq c j hj]
  exact (DirectGroup.splitCutoff_word 20 _ _ (by norm_num)
    (DirectGroup.endpointMass_lt _ _ (scaleOf_lt w hw))).symm

namespace PaperExample

/- The example in the independent-input section and check80.py's
check_prefix_example. The center is 10.25, represented exactly in Q64. -/
def V : ℕ := (2 * 2 ^ 64) / 3
def C : ℤ := 41 * 2 ^ 62
def W : ℕ := 162800950996345618497536
def low : ℕ := 8434545858825486336

theorem prefix_range (p : ℕ) (hp : p < 2 ^ 16) :
    interval .n512 p = 33 ↔ 20776 ≤ p ∧ p < 31348 := by
  rw [interval_eq, cellIndex, Cert.DirectDecoder.cellIndex_eq_iff _ _ _ (by omega) (by decide)]
  rw [show DirectGroup.starts .n512 33 = 5194 by decide,
    show DirectGroup.starts .n512 (33 + 1) = 7837 by decide]
  omega

theorem check_prefix_example :
    nearest C = 10 ∧ neighbor C 33 = 12 ∧ distance C 12 = 7 * 2 ^ 56 ∧
    algorithmWeight 16 V C 12 = W ∧
    4 * 5194 + W / 2 ^ 64 = 29601 ∧ W % 2 ^ 64 = low ∧
    2 ^ 62 < low ∧ low < 2 ^ 63 ∧
    88254565 * 2 ^ 64 < W * 10000 ∧ W * 10000 < 88254575 * 2 ^ 64 := by
  decide +kernel

def input (r : ℕ) (hr : r < 2 ^ 64) : Fin (2 ^ 80) :=
  ⟨2 ^ 64 * 29601 + r, by omega⟩

/-- Every low word is covered, including equality with the cutoff. -/
theorem boundary (r : ℕ) (hr : r < 2 ^ 64) :
    draw80 .n512 V C (input r hr) = if r < low then 12 else 10 := by
  obtain ⟨hm, hz, -, hw, ht, hs, -⟩ := check_prefix_example
  rw [weight16_paper] at hw
  have hp : (input r hr).val / 2 ^ 64 = 29601 := by simp only [input]; omega
  have hl : (input r hr).val % 2 ^ 64 = r := by simp only [input]; omega
  have hi := (prefix_range 29601 (by decide)).2 (by decide)
  have ha : DirectGroup.starts .n512 33 = 5194 := by decide
  have hh : W / 2 ^ 64 = 8825 := by omega
  simp only [draw80, hp, hl, hi, ha, hz, hw, hh, hs, hm]
  norm_num

theorem outputs :
    draw80 .n512 V C (input (2 ^ 62) (by decide)) = 12 ∧
    draw80 .n512 V C (input (2 ^ 63) (by decide)) = 10 ∧
    draw80 .n512 V C (input low (by decide)) = 10 := by
  rw [boundary, boundary, boundary]
  decide +kernel

end PaperExample

end FalconQ64.Math.IndependentLeafAlgorithm
