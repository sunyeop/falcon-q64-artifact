/-
The inverse square root inside the leaf isigma words.
Paper: primitive.tex §`app:paired-widths`
(paired reciprocal standard deviations from one inverse square root): `v = R(D/2^15)`, `t = 7/8 - ⌊3v/4⌋_u`,
four times `z = ⌊v ⌊t²⌋_u⌋_u`, `t ← t + ⌊4t(1/8 - z)⌋_u`; each stored word rounds
the exact product of `t` with `512 v w_s` or `q w_s / 64` once.
Here `R(x) = ⌊x + 1/2⌋` (nearest, ties up).
Rust: `preparation/strict_tree.rs::rounded_leaf_isigmas` (clamp, `v`, `t`, the
`while stage < 4` loop, the two words, before the two `put_word` writes), with the helpers
`selection_mask`, `select`, `clipped`, `lib.rs::select_mask` and `preparation/arith.rs::round_up`,
`rounded_shift`. The arithmetic of the whole function is `roundedLeafIsigmas` at the end.
Python counterpart: `checks/kernels/rounded_transfer.py`.

Words are natural numbers below `2^64`; a word `w` stands for the real `w / 2^64`.
Each definition follows one Rust line. Casts `as u64` are `% 2^64`,
`wrapping_*` is modular, `as i64` of a `u64` is the two's-complement reading,
`>>` of an `i128` is floor division (`Int` `/` by a positive number).
Plain `-` in `seed` is exact in Rust (a panic on underflow); here it is `ℕ`
truncated subtraction, and `Refine` shows that no underflow occurs. Plain `*`, `+`
on `u128` are exact (`Refine` shows that none overflows).
Nothing here imports the code extracted from Rust.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Iterate

namespace FalconQ64.Spec.InvSqrt

/-! ### `preparation::arith` helpers -/

/-- `round_up(above, tie, negative)` (arith.rs): `above | (tie & !negative)`. -/
def roundUp (above tie negative : Bool) : Bool := above || (tie && !negative)

/-- `rounded_shift(head, low, shift)` (arith.rs):
`quotient = head >> shift`, `fraction = head as u64 & ((1u64 << shift) - 1)`,
`half = 1u64 << (shift - 1)`, `above = (fraction > half) | ((fraction == half) & (low != 0))`,
`tie = (fraction == half) & (low == 0)`, `quotient + u128::from(round_up(above, tie, false))`.
For `0 < shift < 64` the mask `(1 << shift) - 1` is `2^shift - 1`, so the `&` is `% 2^shift`. -/
def roundedShift (head low shift : ℕ) : ℕ :=
  let quotient := head / 2 ^ shift
  let fraction := head % 2 ^ 64 % 2 ^ shift
  let half := 2 ^ (shift - 1)
  let above := decide (fraction > half) || (decide (fraction = half) && decide (low ≠ 0))
  let tie := decide (fraction = half) && decide (low = 0)
  quotient + if roundUp above tie false then 1 else 0

/-! ### The inverse square root -/

/-- `let x = clipped(x, 8192 * ONE, 18432 * ONE)` with `ONE = 2^64`. -/
def clampDiag (x : ℕ) : ℕ :=
  let x := if x < 8192 * 2 ^ 64 then 8192 * 2 ^ 64 else x
  if x > 18432 * 2 ^ 64 then 18432 * 2 ^ 64 else x

/-- `v = (x >> 15) as u64`, `remainder = x as u64 & 32767`,
`v + u64::from(round_up(remainder > 16384, remainder == 16384, false))`,
i.e. `R(x / 2^15)` on the clamped diagonal. -/
def normV (x : ℕ) : ℕ :=
  let x := clampDiag x
  let v := x / 2 ^ 15 % 2 ^ 64
  let remainder := x % 2 ^ 64 % 2 ^ 15
  v + if roundUp (decide (remainder > 16384)) (decide (remainder = 16384)) false then 1 else 0

/-- `t = (7 << 61) - ((3 * u128::from(v)) >> 2) as u64`. -/
def seed (v : ℕ) : ℕ := 7 * 2 ^ 61 - 3 * v / 4 % 2 ^ 64

/-- `as i64` of a `u64` word: two's-complement reading. -/
def toI64 (w : ℕ) : ℤ := if w < 2 ^ 63 then (w : ℤ) else (w : ℤ) - 2 ^ 64

/-- A pass of the loop body:
`sq = ((t * t) >> 64) as u64`, `z = ((v * sq) >> 64) as u64`,
`error = (1 << 61).wrapping_sub(z) as i64`,
`correction = (i128::from(t) * i128::from(error)) >> 62`,
`t = t.wrapping_add(correction as u64)`. -/
def update (v t : ℕ) : ℕ :=
  let sq := t * t / 2 ^ 64 % 2 ^ 64
  let z := v * sq / 2 ^ 64 % 2 ^ 64
  let error := toI64 ((2 ^ 61 + 2 ^ 64 - z) % 2 ^ 64)
  let correction : ℤ := (t : ℤ) * error / 2 ^ 62
  (t + (correction % 2 ^ 64).toNat) % 2 ^ 64

/-- The value of `t` after `j` passes of the loop. -/
def iter (v t : ℕ) (j : ℕ) : ℕ := (update v)^[j] t

/-- The inverse square root estimate of `rounded_leaf_isigmas` (after the loop)
for a normalized `v`. -/
def invSqrt (v : ℕ) : ℕ := iter v (seed v) 4

/-! ### The arithmetic of `rounded_leaf_isigmas` (strict_tree.rs) -/

/-- `crate::select_mask(take)` (lib.rs): `select_unpredictable(take, u64::MAX, 0)`, the all-ones
word when `take` holds and zero otherwise. -/
def mask (take : Bool) : ℕ := (2 ^ 64 - (if take then 1 else 0)) % 2 ^ 64

/-- `selection_mask(take)`: `word = crate::select_mask(take)`,
`(u128::from(word) << 64) | u128::from(word)`. -/
def selectionMask (take : Bool) : ℕ :=
  let word := mask take
  word * 2 ^ 64 % 2 ^ 128 ||| word

/-- `select(keep, take, mask)`: `keep ^ ((keep ^ take) & mask)`. -/
def select (keep take mask : ℕ) : ℕ := keep ^^^ ((keep ^^^ take) &&& mask)

/-- `clipped(x, lo, hi)`. -/
def clipped (x lo hi : ℕ) : ℕ :=
  let x := select x lo (selectionMask (decide (x < lo)))
  select x hi (selectionMask (decide (x > hi)))

/-- The direct word of `rounded_leaf_isigmas`: `direct_scale = u128::from(scale) * u128::from(v)`,
`low = u128::from(direct_scale as u64) * u128::from(t)`,
`head = (direct_scale >> 64) * u128::from(t) + (low >> 64)`,
`direct = rounded_shift(head, low as u64, 55)`. -/
def directWord (v t scale : ℕ) : ℕ :=
  let directScale := scale * v
  let low := directScale % 2 ^ 64 * t
  let head := directScale / 2 ^ 64 * t + low / 2 ^ 64
  roundedShift head (low % 2 ^ 64) 55

/-- The mirror word of `rounded_leaf_isigmas`: `mirror_scale = u128::from(Q) * u128::from(scale)`
with `Q = 12289`, the same two-limb product with `t`, `mirror = rounded_shift(head, low as u64, 6)`. -/
def mirrorWord (t scale : ℕ) : ℕ :=
  let mirrorScale := 12289 * scale
  let low := mirrorScale % 2 ^ 64 * t
  let head := mirrorScale / 2 ^ 64 * t + low / 2 ^ 64
  roundedShift head (low % 2 ^ 64) 6

/-- The two clipped words of `rounded_leaf_isigmas(cfg, x, path, leaves)` with
`cfg = {scale, lo, hi, ..}`, line by line; the code writes them to leaves `path` and
`n - 1 - path`. -/
def roundedLeafIsigmas (x scale lo hi : ℕ) : ℕ × ℕ :=
  let x := clipped x (8192 * 2 ^ 64) (18432 * 2 ^ 64)
  let v := x / 2 ^ 15 % 2 ^ 64
  let remainder := x % 2 ^ 64 % 32768
  let v := v + if roundUp (decide (remainder > 16384)) (decide (remainder = 16384)) false
    then 1 else 0
  let t := seed v
  let t := iter v t 4
  (clipped (directWord v t scale) lo hi, clipped (mirrorWord t scale) lo hi)

end FalconQ64.Spec.InvSqrt
