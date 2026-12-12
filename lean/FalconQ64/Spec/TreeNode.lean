/-
The internal-node step of the expansion tree.
Paper: implementation.tex, Algorithm `alg:expand` (`ln:ratio`, the child step after it, `ln:store`) and
Proposition `prop:newton-work`; preparation.tex §"Roundoff in the two child diagonals" and
§`sec:expansion-word-ranges`.
Rust (`preparation/`), transcribed line by line:
  `arith::rounded_product`      (arith.rs)
  `strict_tree::rounded_pair`   (strict_tree.rs)
with the helpers `arith::round_up`, `strict_tree::selection_mask`, `strict_tree::select`,
`crate::select_mask`, all already in `Spec/InvSqrt.lean` (`roundUp`, `selectionMask`, `select`,
and `mask` for `select_mask`), and `arith::normalized_quotient` = `Spec.normalizedQuotient`
(`Spec/Reciprocal.lean`).
Extracted: `preparation.strict_tree.rounded_pair`, `preparation.arith.rounded_product`
(`Generated/Funs`).

Conventions, as in `Spec/Reciprocal.lean`: unsigned words are `ℕ`, the
signed `phase : i128` is `ℤ`. Plain Rust `+ - *` are exact (`ℕ` subtraction where Rust would
panic on underflow; Refine proves it does not). `>>` is floor division (`ℤ` `/` = `Int.ediv`,
the arithmetic shift of an `i128`). `<<` on a `u128` drops high bits (`% 2^128`). `as u64` is
`% 2^64`, `as u128` of an `i128` is `asUnsigned 128`, `wrapping_sub` is `wrapSub`.
`u64::leading_zeros` follows Aeneas' `BitVec.leadingZeros` (`Aeneas/Std/Scalar/LeadingZeros.lean`).
The rounding rule is the code's: nearest with ties up, `R(x) = ⌊x + 1/2⌋` for every rounded
real value (signed), halving of the sum rounds down, the quotient is an exact floor.
Nothing here imports Generated or Math.
-/
import FalconQ64.Spec.Reciprocal
import FalconQ64.Spec.InvSqrt
import Mathlib.Data.Nat.Log

namespace FalconQ64.Spec.TreeNode

open FalconQ64.Spec FalconQ64.Spec.InvSqrt

/-- `u64::leading_zeros`, as Aeneas models it (`BitVec.leadingZeros` on 64 bits):
`64` at zero, otherwise `64 - log₂ w - 1`. -/
def leadingZeros64 (w : ℕ) : ℕ := if w = 0 then 64 else 64 - Nat.log 2 w - 1

/-- `rounded_product(x, t)` (arith.rs):
`low = u128::from(x as u64) * u128::from(t)`,
`head = (x >> 64) * u128::from(t) + (low >> 64)`, `remainder = low as u64`,
`half = 1u64 << 63`, `head + u128::from(round_up(remainder > half, remainder == half, false))`.
Doc comment: `R(x t / 2^64)` for an unsigned two-limb `x`. -/
def roundedProduct (x t : ℕ) : ℕ :=
  let low := x % 2 ^ 64 * t
  let head := x / 2 ^ 64 * t + low / 2 ^ 64
  let remainder := low % 2 ^ 64
  let half := 2 ^ 63
  head + if roundUp (decide (remainder > half)) (decide (remainder = half)) false then 1 else 0

/-! ### `rounded_pair(x, y, phase)`, strict_tree.rs, one definition per line -/

/-- `let swap = selection_mask(x < y);` -/
def pairSwap (x y : ℕ) : ℕ := selectionMask (decide (x < y))

/-- `let smaller = select(y, x, swap);` -/
def pairSmaller (x y : ℕ) : ℕ := select y x (pairSwap x y)

/-- `let sum = x + y;` -/
def pairSum (x y : ℕ) : ℕ := x + y

/-- `let delta = sum - 2 * smaller;` -/
def pairDelta (x y : ℕ) : ℕ := pairSum x y - 2 * pairSmaller x y

/-- `let shift = (((sum >> 64) as u64) | 1).leading_zeros();` -/
def pairShift (x y : ℕ) : ℕ := leadingZeros64 (pairSum x y / 2 ^ 64 % 2 ^ 64 ||| 1)

/-- `let d = ((sum << shift) >> 64) as u64;` -/
def pairDivisor (x y : ℕ) : ℕ := pairSum x y * 2 ^ pairShift x y % 2 ^ 128 / 2 ^ 64 % 2 ^ 64

/-- `let numerator = delta << shift;` -/
def pairNumerator (x y : ℕ) : ℕ := pairDelta x y * 2 ^ pairShift x y % 2 ^ 128

/-- `let ratio = normalized_quotient(numerator, d);` -/
def pairRatio (x y : ℕ) : ℕ := normalizedQuotient (pairNumerator x y) (pairDivisor x y)

/-- `let left = sum >> 1;` (the arithmetic-mean child, halving rounds down). -/
def pairLeft (x y : ℕ) : ℕ := pairSum x y / 2

/-- `let right = smaller + rounded_product(smaller, ratio);` (the harmonic-mean child). -/
def pairRight (x y : ℕ) : ℕ := pairSmaller x y + roundedProduct (pairSmaller x y) (pairRatio x y)

/-- `let phase_sign = (phase >> 127) as u128;` -/
def phaseSign (phase : ℤ) : ℕ := asUnsigned 128 (phase / 2 ^ 127)

/-- `let phase_magnitude = ((phase as u128) ^ phase_sign).wrapping_sub(phase_sign);` -/
def phaseMagnitude (phase : ℤ) : ℕ :=
  wrapSub 128 (asUnsigned 128 phase ^^^ phaseSign phase) (phaseSign phase)

/-- The node word of `rounded_pair` from `swap`, `ratio`, `phase` and the format parameter `compact`
(the code has `compact = 1`: `magnitude = product >> 65`, `half = 1u128 << 64`):
`product = phase_magnitude * u128::from(ratio)`, `magnitude = product >> (64 + compact)`,
`half = 1u128 << (63 + compact)`, `remainder = product & ((half << 1) - 1)`,
`sign = swap ^ phase_sign`,
`magnitude = magnitude + u128::from(round_up(remainder > half, remainder == half, sign != 0))`,
`node = (magnitude ^ sign).wrapping_sub(sign)`. -/
def nodeWord (swap ratio : ℕ) (phase : ℤ) (compact : ℕ) : ℕ :=
  let product := phaseMagnitude phase * ratio
  let magnitude := product / 2 ^ (64 + compact)
  let half := 2 ^ (63 + compact) % 2 ^ 128
  let remainder := product &&& (half * 2 % 2 ^ 128 - 1)
  let sign := swap ^^^ phaseSign phase
  let magnitude := magnitude +
    if roundUp (decide (remainder > half)) (decide (remainder = half)) (decide (sign ≠ 0))
    then 1 else 0
  wrapSub 128 (magnitude ^^^ sign) sign

/-- `rounded_pair(x, y, phase)` = `(left, right, node)` with the format parameter `compact = 1`,
strict_tree.rs. -/
def roundedPair (x y : ℕ) (phase : ℤ) (compact : ℕ) : ℕ × ℕ × ℕ :=
  (pairLeft x y, pairRight x y, nodeWord (pairSwap x y) (pairRatio x y) phase compact)

end FalconQ64.Spec.TreeNode
