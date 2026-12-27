import FalconQ64.Math.IndependentCellFormula

/-!
# One Falcon-512 draw with either source of randomness

`IndependentLeafAlgorithm.PaperExample` chooses center 10.25 and reciprocal
standard deviation `floor (2^64 * 2 / 3) / 2^64`. Its `outputs` theorem
checks prefix 29601 on the 80-bit grid. Here we follow all 16 extensions
of that prefix on the 84-bit grid using the same leaf parameters.
-/

namespace FalconQ64.Math.SamplerExamples

open FalconQ64.Spec
open IndependentLeafAlgorithm.PaperExample (V C)

/-- The low word of the weight on the 84-bit grid. -/
def sharedLow : ℕ := IndependentLeafAlgorithm.algorithmWeight 20 V C 12 % 2 ^ 64

/-- The integer part of the center is added back after the call. The Boolean
records a request even when the supplied word is the exhaustion sentinel. -/
def shared (p w : ℕ) : ℤ × Bool :=
  let r := DirectGroup.oneCore .n512 (C.toNat % 2 ^ 64) p
    (DirectGroup.scaledSquareOf V) (DirectGroup.scaleOf V) w
  (C / 2 ^ 64 + r.1, r.2)

/-- Only the extension ending in 7 requests a word. On that extension the
outcome depends on a strict comparison with the low 64 bits of the weight. -/
theorem shared_extensions (j w : ℕ) (hj : j < 16) :
    shared (16 * 29601 + j) w =
      (if j < 7 ∨ j = 7 ∧ w < sharedLow then 12 else 10, decide (j = 7)) := by
  have hi : DirectGroup.cellIndex .n512 (16 * 29601 + j) = 33 := by
    unfold DirectGroup.cellIndex
    rw [show (16 * 29601 + j) / 64 = 7400 by omega]
    decide +kernel
  have hr : DirectGroup.cellRow .n512 (16 * 29601 + j) = 141200 + j := by
    rw [DirectGroup.cellRow, hi, show DirectGroup.starts .n512 33 = 5194 by decide]
    omega
  simp only [shared, DirectGroup.oneCore, hi, hr]
  change (10 + ((0 : ℤ) + (1 - 2 * 0) *
    ((if (decide (141200 + j < 141207) ||
        (decide (141200 + j = 141207) && decide (w < sharedLow))) then
        (2 : ℕ) else 0 : ℕ) : ℤ)), decide (141200 + j = 141207)) = _
  have hlt : 141200 + j < 141207 ↔ j < 7 := by omega
  have heq : 141200 + j = 141207 ↔ j = 7 := by omega
  simp only [hlt, heq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  split <;> norm_num

/-- After one draw, the same output 12 can leave either seven or six words.
With the all-ones sentinel the matching prefix instead returns 10. -/
theorem reserve_request_hidden :
    shared 473622 (2 ^ 62) = (12, false) ∧
    shared 473623 (2 ^ 62) = (12, true) ∧
    shared 473623 (2 ^ 63) = (10, true) ∧
    shared 473623 DirectGroup.reserveSentinel = (10, true) := by
  decide +kernel

end FalconQ64.Math.SamplerExamples
