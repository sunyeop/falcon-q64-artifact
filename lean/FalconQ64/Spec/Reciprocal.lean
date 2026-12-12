/-
Exact reciprocal and quotient digit.
Paper: `primitive.tex` §`app:expansion-division`: the normalized preinverse `P = ⌊(H^2-1)/d⌋`, the trial quotient
`AP/H^2` with one remainder correction, the affine seed `r`, the Q35 argument and
the factored geometric series `(1+x+x^2+x^3)(1+x^4)`, the root preinverse from the
complemented product, and the internal-node digit `⌊4zN/H^2⌋` (a lower estimate of `⌊N/d⌋`
from the uncorrected Newton reciprocal `z`).

Rust (preparation/arith.rs, where the tree ratio is the lower estimate `floor(4 z N / 2^128)`
from the uncorrected Newton reciprocal), transcribed line by line:
  `limb_product`       
  `short_seed`         
  `short_newton`       
  `short_preinverse`   
  `preinverted_digit`  
  `normalized_quotient`
Rust tests: `normalized_quotient_is_a_close_lower_estimate`,
`short_preinverse_is_the_exact_normalized_reciprocal` (arith.rs).

Conventions: unsigned words are `ℕ`, signed words are `ℤ`.
Plain Rust `+ - *` are exact here (`ℕ` subtraction is written where Rust would
panic on underflow; Refine proves it does not). Shifts right are floor division
(`ℤ` `/` is `Int.ediv`, the floor for a positive divisor, i.e. the arithmetic
shift). `<<` drops high bits (`% 2^bits`). `as` casts, `wrapping_*` and masks keep
their own meaning via the helpers below. Nothing here imports Generated or Math.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic

namespace FalconQ64.Spec

/-! ### Cast and wrapping helpers -/

/-- Reinterpret the low `n` bits of `w` as a two's-complement signed integer
(Rust `as iN` from an unsigned or wider value). -/
def asSigned (n w : ℕ) : ℤ :=
  if w % 2 ^ n < 2 ^ (n - 1) then ((w % 2 ^ n : ℕ) : ℤ) else ((w % 2 ^ n : ℕ) : ℤ) - 2 ^ n

/-- The low `n` bits of an integer, as an unsigned word (Rust `as uN` from a signed value). -/
def asUnsigned (n : ℕ) (z : ℤ) : ℕ := (z % 2 ^ n).toNat

/-- `wrapping_add` on `n`-bit words. -/
def wrapAdd (n a b : ℕ) : ℕ := (a + b) % 2 ^ n

/-- `wrapping_sub` on `n`-bit words. -/
def wrapSub (n a b : ℕ) : ℕ := (a + (2 ^ n - b % 2 ^ n)) % 2 ^ n

/-- `wrapping_mul` on `n`-bit words. -/
def wrapMul (n a b : ℕ) : ℕ := a * b % 2 ^ n

/-! ### `short_seed` -/

/-- `let r = 2960685 - (((d >> 42) * 986895) >> 21);` (scale `2^21`). -/
def seedRoot (d : ℕ) : ℕ := 2960685 - d / 2 ^ 42 * 986895 / 2 ^ 21

/-- `let x = d >> 28; let one = 1i64 << 35;`
`let e = one - ((x * r) >> 21) as i64;` -- the Q35 argument. -/
def seedE (d : ℕ) : ℤ := 2 ^ 35 - asSigned 64 (d / 2 ^ 28 * seedRoot d / 2 ^ 21)

/-- `let e2 = (e * e) >> 35;` -/
def seedE2 (d : ℕ) : ℤ := seedE d * seedE d / 2 ^ 35

/-- `let e3 = (e * e2) >> 35;` -/
def seedE3 (d : ℕ) : ℤ := seedE d * seedE2 d / 2 ^ 35

/-- `let e4 = (e2 * e2) >> 35;` -/
def seedE4 (d : ℕ) : ℤ := seedE2 d * seedE2 d / 2 ^ 35

/-- `let first = e + e2 + e3;` (first factor `1+x+x^2+x^3`, minus one, Q35). -/
def seedFirst (d : ℕ) : ℤ := seedE d + seedE2 d + seedE3 d

/-- `let correction = first + e4 + ((first * e4) >> 35);`
so `one + correction = ⌊(one + first)(one + e4) / one⌋`. -/
def seedCorrection (d : ℕ) : ℤ := seedFirst d + seedE4 d + seedFirst d * seedE4 d / 2 ^ 35

/-- `(r * (one + correction) as u64) << 7`. Rust: `arith::short_seed`.
The paper's `s = Z(1+e)` with `Z = 2^126/d`. -/
def shortSeed (d : ℕ) : ℕ :=
  seedRoot d * asUnsigned 64 (2 ^ 35 + seedCorrection d) * 2 ^ 7 % 2 ^ 64

/-! ### `short_newton` -/

/-- `let product = ((u128::from(d) * u128::from(seed)) >> 63) as u64;` -/
def preinvProduct (d : ℕ) : ℕ := d * shortSeed d / 2 ^ 63 % 2 ^ 64

/-- `((u128::from(seed) * u128::from(!product)) >> 63) as u64`
(`!product = 2^64 - 1 - product` on a `u64`). Rust: `arith::short_newton`; doc comment:
a lower estimate of `floor(2^126/d)` with deficit `< 3`. -/
def shortNewton (d : ℕ) : ℕ := shortSeed d * (2 ^ 64 - 1 - preinvProduct d) / 2 ^ 63 % 2 ^ 64

/-! ### `short_preinverse` -/

/-- `let z = short_newton(d);` -/
def preinvZ (d : ℕ) : ℕ := shortNewton d

/-! ### `limb_product`, `preinverted_digit`, `normalized_quotient` -/

/-- `fn limb_product(a: u64, b: u64) -> u128 { u128::from(a) * u128::from(b) }`
(a plain `*`, exact). -/
def limbProduct (a b : ℕ) : ℕ := a * b

/-- `let z = u128::from(short_newton(divisor));`
`let t = z * (numerator >> 64) + ((z * u128::from(numerator as u64)) >> 64);`
`(t >> 62) as u64`. Rust: `arith::normalized_quotient`; doc comment: `floor(4 z numerator /
2^128)` for `2^63 <= divisor < 2^64` and `numerator < divisor * 2^64`, a lower estimate of
`floor(numerator / divisor)` below `numerator/divisor` by less than
`1 + 12 numerator/(2^64 divisor)`. -/
def normalizedQuotient (N d : ℕ) : ℕ :=
  (shortNewton d * (N / 2 ^ 64) + shortNewton d * (N % 2 ^ 64) / 2 ^ 64) / 2 ^ 62 % 2 ^ 64

end FalconQ64.Spec
