/-
The Q64 FFT of `f, g, B` and the root spectrum (Algorithm `alg:expand`).

Paper: `implementation.tex` (Algorithm `alg:expand`, `ln:spectra`);
`preparation.tex` §`sec:root-evaluation`, table `tab:prep-errors`.

Rust: `preparation/strict_spectrum.rs` (source commit d26109e), transcribed function by function:
  `q64_twiddles`        -> `twiddle64`, `tw64`
  `mul_twiddle`         -> `mulTwiddle`
  `first_rotation`      -> `firstRotation`
  `four_coefficients`   -> `fourCoeffs`
  `join_layer`          -> `butterfly`, `joinLayer`
  `eight_coefficients`  -> `eightCoeffs`
  `fft_to`              -> `fftTo`
  `root_reciprocal`     -> `newtonPrepare` (`roundWord`, `newtonSeed`, `newtonStep`)
  `round_root`          -> `newtonRoundRoot`
  `evaluate`            -> `evaluate` (`evaluateD`, `evaluateSlotD`; the Gram words come from
                           the self-adjoint transform of `Spec/SelfAdjoint.lean`)
with `mod.rs` constants `DIAGONAL_MIN`, `DIAGONAL_MAX`, `SAFE_DIAGONAL`, `lib.rs::ROOT_LIMIT`.
This file was also mirrored in Python and compared with an independent Python oracle (`fft`,
`spectrum`, rounding to nearest with ties up).

Conventions (as in `Spec/Reciprocal.lean`): signed words are `ℤ`, unsigned
words `ℕ`; plain Rust `+ - *` are exact (Refine shows that no `i128`/`u128` operation
overflows); `>>` of an `i128` is floor division; `as u64`/`as u128` of a signed value is
`asUnsigned`; `as i128` of a `u128` is `asSigned 128`; `wrapping_*` keep their meaning.

Modelling choices:
* LANES. Rust stores one FFT slot as `[f.re, f.im, g.re, g.im, c.re, c.im]` and runs the
  butterfly loop `while k < 6 { ...; k += 2 }` over three lanes that never interact. Here a
  lane is a pair `(re, im)` and each polynomial is transformed separately (`fftTo` on one
  input function); `evaluate` zips the three lanes. Refine shows slot lane `k/2` equals the
  lane transform.
* SHARED NAMES: `KeyDomain.bitRev`, `Storage.rootLimit` and `TreeNode.leadingZeros64` are used
  instead of local copies.
* TABLE. The public table `TWIDDLE126` is the argument `T : Table126` (`T i c` is
  `TWIDDLE126[i][c]`); Refine instantiates it with `TWIDDLE126_word (2 i + c)`. Spec does not
  import the extracted code.

Nothing here imports Generated or Math.
-/
import FalconQ64.Spec.Reciprocal
import FalconQ64.Spec.InvSqrt
import FalconQ64.Spec.KeyDomain
import FalconQ64.Spec.Storage
import FalconQ64.Spec.TreeNode
import FalconQ64.Spec.SelfAdjoint

namespace FalconQ64.Spec.Spectrum

open FalconQ64.Spec

/-! ### The public rotation table -/

/-- `T i c` stands for `TWIDDLE126[i][c]` (row `i < 512`, column `c < 2`). -/
abbrev Table126 := ℕ → ℕ → ℤ

/-- The public angle of row `i` (`1 ≤ i < 512`) is `π · twiddleNum i / 1024`:
for `i = 2^k + j` (`j < 2^k`) it is `π (4 rev_k(j) + 1) / 2^(k+2)`.
(twiddle126.rs carries no formula; this is the angle the FFT needs, and
`Cert/Twiddle.lean` certifies every stored word against it.) -/
def twiddleNum (i : ℕ) : ℕ :=
  (4 * KeyDomain.bitRev (Nat.log2 i) (i - 2 ^ Nat.log2 i) + 1) * 2 ^ (8 - Nat.log2 i)

/-- `(TWIDDLE126[i][c] + (1i128 << 61)) >> 62` (`q64_twiddles`). -/
def twiddle64 (w : ℤ) : ℤ := (w + 2 ^ 61) / 2 ^ 62

/-- `TWIDDLE64[i][c]`. -/
def tw64 (T : Table126) (i c : ℕ) : ℤ := twiddle64 (T i c)

/-! ### Products on the Q64 grid -/

/-- `mul_twiddle(value, twiddle)`:
`low = twiddle as u64`, `product = limb_product(value as u64, low)`,
`floor = (value >> 64) * i128::from(low) + (product >> 64) as i128 - (value & (twiddle >> 127))`,
`rem = product as u64`, `floor + i128::from(round_up(rem > half, rem == half, false))`.
For an `i128` twiddle, `twiddle >> 127` is `0` or `-1` (all ones), so the `&` keeps `value`
exactly when `twiddle < 0`. -/
def mulTwiddle (value twiddle : ℤ) : ℤ :=
  let low := asUnsigned 64 twiddle
  let product := limbProduct (asUnsigned 64 value) low
  let floor := value / 2 ^ 64 * (low : ℤ) + ((product / 2 ^ 64 : ℕ) : ℤ)
    - (if twiddle < 0 then value else 0)
  let rem := product % 2 ^ 64
  floor + (InvSqrt.roundUp (decide (rem > 2 ^ 63)) (decide (rem = 2 ^ 63)) false).toNat

/-! ### The FFT of one lane -/

/-- One complex value `(re, im)` of one polynomial, in Q64 units. -/
abbrev Lane := ℤ × ℤ

/-- `a << 64` on `i128` (Aeneas: wrapping shift). -/
def shl64 (a : ℤ) : ℤ := asSigned 128 (asUnsigned 128 a * 2 ^ 64)

/-- `first_rotation(a, x, b, y)` with `t = TWIDDLE64[1][0]`:
returns `[a + re, b + im, a - re, b - im]` as two lanes. -/
def firstRotation (T : Table126) (a x b y : ℤ) : Lane × Lane :=
  let t := tw64 T 1 0
  let a := shl64 a
  let b := shl64 b
  let re := t * (x - y)
  let im := t * (x + y)
  ((a + re, b + im), (a - re, b - im))

/-- `four_coefficients`, one lane: inputs `p (start + k stride)`, `k < 4`. -/
def fourCoeffs (T : Table126) (p : ℕ → ℤ) (start stride : ℕ) : List Lane :=
  let r := firstRotation T (p start) (p (start + stride)) (p (start + 2 * stride))
    (p (start + 3 * stride))
  [r.1, r.2]

/-- Loop body of `join_layer` on one lane, with `[c, s] = TWIDDLE64[idx]`. -/
def butterfly (T : Table126) (idx : ℕ) (a b : Lane) : Lane × Lane :=
  let c := tw64 T idx 0
  let s := tw64 T idx 1
  let re := mulTwiddle b.1 c - mulTwiddle b.2 s
  let im := mulTwiddle b.1 s + mulTwiddle b.2 c
  ((a.1 + re, a.2 + im), (a.1 - re, a.2 - im))

/-- `join_layer(output, scratch)`, one lane: `half = scratch.len() / 2`,
`output[2j], output[2j+1]` from `scratch[j]`, `scratch[half + j]` and `TWIDDLE64[half + j]`. -/
def joinLayer (T : Table126) (scratch : List Lane) : List Lane :=
  let half := scratch.length / 2
  (List.range half).flatMap fun j =>
    let r := butterfly T (half + j) (scratch.getD j (0, 0)) (scratch.getD (half + j) (0, 0))
    [r.1, r.2]

/-- `eight_coefficients`, one lane. -/
def eightCoeffs (T : Table126) (p : ℕ → ℤ) (start stride : ℕ) : List Lane :=
  joinLayer T (fourCoeffs T p start (2 * stride) ++ fourCoeffs T p (start + stride) (2 * stride))

/-- `fft_to`, one lane, for an output of `2^(d+3)` lanes. The Rust recursion
is on the slice length (`half == 4` is the base); `d` counts the levels above it. -/
def fftTo (T : Table126) (p : ℕ → ℤ) : ℕ → ℕ → ℕ → List Lane
  | 0, start, stride =>
      joinLayer T (eightCoeffs T p start (2 * stride) ++ eightCoeffs T p (start + stride) (2 * stride))
  | d + 1, start, stride =>
      joinLayer T (fftTo T p d start (2 * stride) ++ fftTo T p d (start + stride) (2 * stride))

/-- `d` with `2^(d+3) = n/2` slots: `5` at degree 512, `6` at degree 1024. -/
def fftDepth (n : ℕ) : ℕ := Nat.log2 n - 4

/-! ### Root division -/

/-- `DIAGONAL_MIN = 16 << 64` (`mod.rs`). -/
def diagonalMin : ℕ := 16 * 2 ^ 64

/-- `DIAGONAL_MAX = 1 << 88` (`mod.rs`). -/
def diagonalMax : ℕ := 2 ^ 88

/-- `SAFE_DIAGONAL = (Q as u128) << 64` (`mod.rs`). -/
def safeDiagonal : ℕ := 12289 * 2 ^ 64

/-! `ROOT_LIMIT` is `Storage.rootLimit`. -/

/-! `u64::leading_zeros` is `TreeNode.leadingZeros64` (Aeneas form). -/

/-! ### `evaluate` -/

/-- `crate::mask(bit)` widened to `u128`: `(u128::from(word) << 64) | u128::from(word)`. -/
def mask128 (bit : Bool) : ℕ := if bit then 2 ^ 128 - 1 else 0

/-- One slot of the loop in `evaluate`. Inputs: the lanes of `f`, `g` and
the cross polynomial at slot `j`. Output: Gram word, the two root words, and the flag. -/
structure SlotOut where
  gram : ℤ
  re : ℤ
  im : ℤ
  bad : Bool

/-- Result of `evaluate`: the `n/2` Gram words, the `n` root words (real parts first), and
whether the returned `u32` is nonzero. -/
structure SpectrumOut where
  diagonal : List ℤ
  roots : List ℤ
  bad : Bool

/-! ### Root division by the normalized Newton reciprocal

The root division of `evaluate` (C `newton_root_prepare`, `newton_round_root`, after Pornin's
`rx_div_spec` in `sign_rx.c` of c-fn-dsa). Words are Q64 integers (value `· 2^64`). For an admitted diagonal word
`D` (`16 · 2^64 < D < 2^88`):

* `e` = bit length of `⌊D / 2^64⌋` (in `[5, 24]`), `t = ⌊D / 2^e⌋` (the Q64 word of
  `⌊a′ / 2^e⌋_u ∈ [1/2, 1)`);
* the seed `48/17 − R(32/17 · t)` and five Newton steps `x ← x + R((1 − R(x t)) x)` give `x ≈ 1/t`;
* each component is `R(x · ⌊B′_c / 2^e⌋_u)`.

`R` rounds a product of two Q64 words to the nearest Q64 word (ties up). The definitions are
exact integer arithmetic; the code computes the same words with wrapping 64/128-bit operations
on in-range values. -/

/-- The nearest Q64 word of a product of two Q64 words: `⌊(z + 2^63) / 2^64⌋`. -/
def roundWord (z : ℤ) : ℤ := (z + 2 ^ 63) / 2 ^ 64

/-- The nearest Q64 word of `32/17` (Pornin's `RX_32_17`; `17` is odd, so no tie). -/
def newtonK32 : ℤ := (64 * 2 ^ 64 + 17) / 34

/-- The nearest Q64 word of `48/17` (Pornin's `RX_48_17`). -/
def newtonK48 : ℤ := (96 * 2 ^ 64 + 17) / 34

/-- Seed `48/17 − R(32/17 · t)`. -/
def newtonSeed (t : ℤ) : ℤ := newtonK48 - roundWord (newtonK32 * t)

/-- One Newton step `x + R((1 − R(x t)) x)`. -/
def newtonStep (t x : ℤ) : ℤ := x + roundWord ((2 ^ 64 - roundWord (x * t)) * x)

/-- The shared reciprocal of a slot: the Q64 word `x ≈ 2^e / a′` and the shift `e`. -/
structure NewtonRoot where
  x : ℤ
  e : ℕ

/-- `newton_root_prepare(denominator)`. -/
def newtonPrepare (D : ℕ) : NewtonRoot :=
  let e := Nat.log2 (D / 2 ^ 64) + 1
  let t : ℤ := ((D / 2 ^ e : ℕ) : ℤ)
  { x := (newtonStep t)^[5] (newtonSeed t), e := e }

/-- `newton_round_root(cross, r)`: `R(x · ⌊cross / 2^e⌋)`. -/
def newtonRoundRoot (cross : ℤ) (r : NewtonRoot) : ℤ := roundWord (cross / 2 ^ r.e * r.x)

/-! ### `evaluate` with the diagonal word supplied

The Gram diagonal of slot `j` is the Q64 word of the self-adjoint transform of the integer `A = f f* + g g*`
(`Spec/SelfAdjoint.lean`, exact `rx → Q64` sign extension). The cross lane, the admission, the
Newton root division and the range checks follow in `evaluateSlotD`. -/

/-- Loop body of `evaluate` with the Gram word `gram` given. -/
def evaluateSlotD (gram : ℤ) (cl : Lane) : SlotOut :=
  let invalid := decide (gram ≤ (diagonalMin : ℤ)) || decide (gram ≥ (diagonalMax : ℤ))
  let mask := mask128 invalid
  let admitted := (asUnsigned 128 gram &&& (2 ^ 128 - 1 - mask)) ||| (safeDiagonal &&& mask)
  let reciprocal := newtonPrepare admitted
  let re := newtonRoundRoot cl.1 reciprocal
  let im := newtonRoundRoot cl.2 reciprocal
  { gram := gram, re := re, im := im,
    bad := invalid || decide (re < -Storage.rootLimit) || decide (re ≥ Storage.rootLimit)
      || decide (im < -Storage.rootLimit) || decide (im ≥ Storage.rootLimit) }

/-- `evaluate` with the Gram words `D j` (`j < n/2`) given and the cross polynomial transformed
by `fftTo`. -/
def evaluateD (T : Table126) (n : ℕ) (D : ℕ → ℤ) (cross : ℕ → ℤ) : SpectrumOut :=
  let C := fftTo T cross (fftDepth n) 0 1
  let slots := (List.range (n / 2)).map fun j => evaluateSlotD (D j) (C.getD j (0, 0))
  { diagonal := slots.map (·.gram)
    roots := slots.map (·.re) ++ slots.map (·.im)
    bad := slots.any (·.bad) }

/-- `strict_spectrum.rs::evaluate`: `gram` holds the first `n/2`
coefficients of `A = f f* + g g*`, whose self-adjoint transform (`SelfAdjoint.fftSelfAdj`, constants
`C` of `selfadj_tables.rs`, `logn = log₂ n`) gives the Gram word of every slot; `cross` is the
cross polynomial. -/
def evaluate (T : Table126) (C : SelfAdjoint.Consts) (n logn : ℕ) (gram cross : ℕ → ℤ) :
    SpectrumOut :=
  evaluateD T n (SelfAdjoint.fftSelfAdj C logn gram) cross

end FalconQ64.Spec.Spectrum
