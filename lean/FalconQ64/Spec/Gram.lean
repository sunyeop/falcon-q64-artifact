/-
Recovery of the public key `h`, of `G` and of the integer Gram cross term `B = F f* + G g*`.
Paper: implementation.tex, Algorithm `alg:expand`, lines `ln:recover` and `ln:gram`;
preparation.tex, Appendix `sec:gram-recovery` and its paragraph "Modular transforms for the
determinant and Gram entries".
The three forward transforms of `f, g, F` run modulo `q^2 = 151019521` with the 2048th root
`40652019 ≡ 7 (mod q)`; their outputs reduced modulo `q` give the public key `h = g/f mod q`
(batch inversion: prefix products, a Fermat inverse, backward sweep) and `F h mod q`, whose
inverse transform modulo `q` (root `7`) gives `G`. The determinant check and `B` are computed
modulo `q^2`. The public key is not an input: `bind_lifted` returns it.

Rust: preparation/gram_ntt.rs (source commit d26109e), transcribed function by function:
  `Twiddle`, `shoup_twiddle`, `twiddles`, `IGM`, `reduce`,
  `product`, `canonical`, `forward_butterfly`,
  `inverse_butterfly`, `butterfly`, `butterfly_block`,
  `transform_stage`, `inverse_scales`, `Q_SCALE`, `inverse`,
  `lift_coefficients`, `dot`, `q_product`, `centered`,
  `Q_SQUARED`, `LIFTED`, `LIFTED_INV`, `LIFTED_SCALE`, `lifted_forward`,
  `lifted_eval`, `inverse_q`, `bind_lifted`,
  `cross_coefficients`.
`preparation/mod.rs::prepare_key_q64` calls `bind_lifted`, rejects when its flag or
`norm >= 16823` is set, and then calls `cross_coefficients`; `strictCross` below is that
composition.
Extracted: `Generated/Funs` (`preparation.gram_ntt.*`).

Conventions (as in `Spec/Reciprocal.lean`): unsigned words are `ℕ`, signed
words are `ℤ`. Plain Rust `+ - *` are exact (`ℕ` truncated subtraction stands where Rust would
panic on underflow; `Refine` shows that no overflow or underflow occurs). `wrapping_*` and
`as` casts keep their meaning through `wrapAdd`, `wrapSub`, `wrapMul`, `asSigned`,
`asUnsigned`. A slice is a `List`; reading an index uses `getD _ 0` (Refine shows every index
is in range). Loops are written as recursion on the loop counter; the two `while m ...` loops
over the stage size use a fuel argument equal to the slice length (more than the number of
iterations, `Refine` shows the loop ends first). The accumulating loops (`bad |= ..`) are
written as `List.foldl` over `List.range n`, element-wise updates as `List.map` over
`List.range n`.
Nothing here imports Generated or Math.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import FalconQ64.Spec.Reciprocal

namespace FalconQ64.Spec.Gram

open FalconQ64.Spec

/-- `crate::Q`. -/
def Q : ℕ := 12289

/-- `Q_SQUARED = Q * Q`. -/
def QQ : ℕ := 151019521

/-- The generator of `LIFTED`, `LIFTED_INV`, a 2048th root of unity
modulo `q^2` congruent to `7` modulo `q`. -/
def liftedRoot : ℕ := 40652019

/-- The generator of `IGM`. -/
def qRoot : ℕ := 7

/-- `struct Twiddle { value: u32, quotient: u32 }`. -/
structure Twiddle where
  value : ℕ
  quotient : ℕ
deriving DecidableEq, Repr

/-- `shoup_twiddle(value, p)`:
`quotient: (((value as u64) << 32) / p as u64) as u32`. -/
def shoupTwiddle (value p : ℕ) : Twiddle :=
  ⟨value, value * 2 ^ 32 % 2 ^ 64 / p % 2 ^ 32⟩

/-! ### `twiddles(p, root, inverse)` -/

/-- First loop: `powers[0] = 1`, `powers[i] = ((powers[i-1] as u64 * root as u64)
% p as u64) as u32`. -/
def powers (p root : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => powers p root i * root % p % 2 ^ 32

/-- Inner loop: `k = (k << 1) | ((i >> bit) & 1)` for `bit` in `0..10`
(`k < 2^10`, so the shift does not drop bits). -/
def bitrev10 (i : ℕ) : ℕ :=
  (List.range 10).foldl (fun k bit => (k * 2) ||| (i / 2 ^ bit % 2)) 0

/-- Lines 27-38: entry `i` is the Shoup pair of `powers[k]` (forward) or
`powers[(2048 - k) & 2047]` (inverse), with `k` the ten-bit reversal of `i`. -/
def twiddles (p root : ℕ) (inverse : Bool) : List Twiddle :=
  (List.range 1024).map fun i =>
    let k := bitrev10 i
    let value := powers p root (if inverse then (2048 - k) &&& 2047 else k)
    shoupTwiddle value p

/-- `IGM = twiddles(Q, 7, true)`. -/
def IGM : List Twiddle := twiddles Q qRoot true

/-- `LIFTED = twiddles(Q_SQUARED, 40652019, false)`. -/
def LIFTED : List Twiddle := twiddles QQ liftedRoot false

/-- `LIFTED_INV = twiddles(Q_SQUARED, 40652019, true)`. -/
def LIFTED_INV : List Twiddle := twiddles QQ liftedRoot true

/-- `inverse_scales(p)`: the Shoup pairs of `p - (p - 1) / 512` and
`p - (p - 1) / 1024`, which are `n⁻¹ mod p` for `n = 512, 1024` when `n` divides `p - 1`. -/
def inverseScales (p : ℕ) : List Twiddle :=
  [shoupTwiddle (p - (p - 1) / 512) p, shoupTwiddle (p - (p - 1) / 1024) p]

/-- `scales[usize::from(n == 1024)]`: the scale entry selected by the
transform length. -/
def scaleFor (p n : ℕ) : Twiddle := (inverseScales p).getD (decide (n = 1024)).toNat ⟨0, 0⟩

/-! ### Residue words -/

/-- `reduce(x, p)`: `d = x.wrapping_sub(p)`,
`d.wrapping_add(0u32.wrapping_sub(d >> 31) & p)`. -/
def reduce (x p : ℕ) : ℕ :=
  let d := wrapSub 32 x p
  wrapAdd 32 d (wrapSub 32 0 (d / 2 ^ 31) &&& p)

/-- `product::<P>(x, twiddle)`: `q = ((x as u64 * quotient as u64) >> 32) as u32`,
`x.wrapping_mul(value).wrapping_sub(q.wrapping_mul(P))`. -/
def product (P x : ℕ) (t : Twiddle) : ℕ :=
  let q := x * t.quotient / 2 ^ 32 % 2 ^ 32
  wrapSub 32 (wrapMul 32 x t.value) (wrapMul 32 q P)

/-- `canonical::<P>(x)`: `reduce(reduce(x, 2 * P), P)`. -/
def canonical (P x : ℕ) : ℕ := reduce (reduce x (2 * P)) P

/-- `reduce(product::<P>(x, scale), P)`: the scaling step after the inverse stages
(`inverse`, `cross_coefficients`). -/
def scaled (P x : ℕ) (scale : Twiddle) : ℕ := reduce (product P x scale) P

/-- `forward_butterfly::<P>(x, y, t)`:
`u = reduce(x, 2 * P)`, `v = product::<P>(y, t)`, `(u + v, u + 2 * P - v)`. -/
def forwardButterfly (P x y : ℕ) (t : Twiddle) : ℕ × ℕ :=
  let u := reduce x (2 * P)
  let v := product P y t
  (u + v, u + 2 * P - v)

/-- `inverse_butterfly::<P>(x, y, t)`:
`(u, v) = (reduce(x, 2 * P), reduce(y, 2 * P))`, `(u + v, product::<P>(u + 2 * P - v, t))`. -/
def inverseButterfly (P x y : ℕ) (t : Twiddle) : ℕ × ℕ :=
  let u := reduce x (2 * P)
  let v := reduce y (2 * P)
  (u + v, product P (u + 2 * P - v) t)

/-- `butterfly::<P, INVERSE>`. -/
def butterfly (P : ℕ) (inverse : Bool) (x y : ℕ) (t : Twiddle) : ℕ × ℕ :=
  if inverse then inverseButterfly P x y t else forwardButterfly P x y t

/-! ### Stages -/

/-- The loop of `butterfly_block`: for `j < count`,
`(lo[j], hi[j]) = butterfly(lo[j], hi[j], t)`. -/
def blockLoop (P : ℕ) (inverse : Bool) (t : Twiddle) (count : ℕ) (lo hi : List ℕ) (j : ℕ) :
    List ℕ × List ℕ :=
  if _h : j < count then
    let pair := butterfly P inverse (lo.getD j 0) (hi.getD j 0) t
    blockLoop P inverse t count (lo.set j pair.1) (hi.set j pair.2) (j + 1)
  else (lo, hi)
termination_by count - j

/-- `butterfly_block::<P, INVERSE>(lo, hi, t)`, `count = lo.len().min(hi.len())`. -/
def butterflyBlock (P : ℕ) (inverse : Bool) (lo hi : List ℕ) (t : Twiddle) : List ℕ × List ℕ :=
  blockLoop P inverse t (min lo.length hi.length) lo hi 0

/-- The loop of `transform_stage`. `done` is the part of the slice already
split off (the `split_at_mut` continuation of the extraction), `remaining` the rest:
`(block, tail) = remaining.split_at_mut(len)`, `(lo, hi) = block.split_at_mut(half)`,
`butterfly_block(lo, hi, table[m + i])`, `remaining = tail`. -/
def stageLoop (P : ℕ) (inverse : Bool) (table : List Twiddle) (m len half : ℕ)
    (done remaining : List ℕ) (i : ℕ) : List ℕ :=
  if _h : i < m then
    let block := remaining.take len
    let tail := remaining.drop len
    let lo := block.take half
    let hi := block.drop half
    let out := butterflyBlock P inverse lo hi (table.getD (m + i) ⟨0, 0⟩)
    stageLoop P inverse table m len half (done ++ (out.1 ++ out.2)) tail (i + 1)
  else done ++ remaining
termination_by m - i

/-- `transform_stage::<P, INVERSE>(remaining, table, m)`:
`len = remaining.len() / m`, `half = len / 2`. -/
def transformStage (P : ℕ) (inverse : Bool) (a : List ℕ) (table : List Twiddle) (m : ℕ) :
    List ℕ :=
  let len := a.length / m
  let half := len / 2
  stageLoop P inverse table m len half [] a 0

/-- `while m > 0 { transform_stage::<P, true>(a, table, m); m /= 2; }`
(the inverse stage loops of `inverse` and of `cross_coefficients`). -/
def inverseLoop (P : ℕ) (table : List Twiddle) (a : List ℕ) (m : ℕ) : List ℕ :=
  if _h : 0 < m then inverseLoop P table (transformStage P true a table m) (m / 2) else a
termination_by m
decreasing_by omega

/-- `let mut m = 1; while m < a.len() { transform_stage::<P, false>(a, table, m); m *= 2; }`
(with fuel). -/
def forwardLoop (P : ℕ) (table : List Twiddle) : ℕ → List ℕ → ℕ → List ℕ
  | 0, a, _ => a
  | fuel + 1, a, m =>
    if m < a.length then forwardLoop P table fuel (transformStage P false a table m) (m * 2)
    else a

/-- `inverse(a)`: the inverse stages modulo `q` with `IGM`, then
`scale = Q_SCALE[usize::from(a.len() == 1024)]` and `a[j] = reduce(product::<Q>(a[j], scale), Q)`. -/
def inverse (a : List ℕ) : List ℕ :=
  let a := inverseLoop Q IGM a (a.length / 2)
  let scale := scaleFor Q a.length
  a.map fun x => scaled Q x scale

/-- `lift_coefficients::<P>(v)`: `a[i] = (P as i32 + i32::from(v[i])) as u32`. -/
def liftCoefficients (P : ℕ) (v : List ℤ) : List ℕ :=
  v.map fun x => asUnsigned 32 (asSigned 32 P + x)

/-- `dot::<M>(x, y, u, v)`:
`((x as u64 * y as u64 + u as u64 * v as u64) % M as u64) as u32`. -/
def dot (M x y u v : ℕ) : ℕ := (x * y + u * v) % M % 2 ^ 32

/-- `q_product(x, h)`: `x * h % Q` (plain `u32` product). -/
def qProduct (x h : ℕ) : ℕ := x * h % Q

/-- `centered::<P>(r)`: `r as i32 - i32::from(r > P / 2) * P as i32`. -/
def centered (P r : ℕ) : ℤ :=
  asSigned 32 r - (if r > P / 2 then 1 else 0) * asSigned 32 P

/-- `lifted_forward(a)`: the forward stages modulo `q^2` with `LIFTED`, then
`a[i] = canonical::<Q_SQUARED>(a[i])`. -/
def liftedForward (a : List ℕ) : List ℕ :=
  (forwardLoop QQ LIFTED a.length a 1).map (canonical QQ)

/-- `lifted_eval(v)`. -/
def liftedEval (v : List ℤ) : List ℕ := liftedForward (liftCoefficients QQ v)

/-- The loop of `inverse_q(x)` from `(r, bit)`: `bit -= 1`,
`r = q_product(r, r)`, and `r = q_product(r, x)` if `((Q - 2) >> bit) & 1 == 1`. -/
def inverseQLoop (x : ℕ) : ℕ → ℕ → ℕ
  | r, 0 => r
  | r, bit + 1 =>
    let r1 := qProduct r r
    inverseQLoop x (if (Q - 2) / 2 ^ bit % 2 = 1 then qProduct r1 x else r1) bit

/-- `inverse_q(x)`: `x^(q-2) mod q` by square-and-multiply, `r = 1`,
`bit = 14`. -/
def inverseQ (x : ℕ) : ℕ := inverseQLoop x 1 14

/-! ### `bind_lifted(f, g, big_f, work, public)` -/

/-- `a + u32::from(a == 0)` with `a = fe[i] % Q`: the slot of `f`
modulo `q`, a zero slot replaced by `1`. -/
def unitSlot (x : ℕ) : ℕ := x % Q + (decide (x % Q = 0)).toNat

/-- Loop 0, `prefix = q_product(prefix, a + zero)` from `prefix = 1`:
`prefixAt fe i` is the value before iteration `i`, which the loop stores as `big_ge[i]`;
`prefixAt fe n` is the final value. -/
def prefixAt (fe : List ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => qProduct (prefixAt fe i) (unitSlot (fe.getD i 0))

/-- Loop 0, `bad |= zero` with `zero = u32::from(fe[i] % Q == 0)`. -/
def zeroBad (n : ℕ) (fe : List ℕ) (bad : ℕ) : ℕ :=
  (List.range n).foldl (fun bad i => bad ||| (decide (fe.getD i 0 % Q = 0)).toNat) bad

/-- `inv = inverse_q(prefix)` and loop 1,
`inv = q_product(inv, unit)` at `i = n - 1, ..., 0`: `invFrom fe n i` is the value of `inv`
after the iterations `n - 1, ..., i` (`invFrom fe n n = inverse_q(prefix)`). -/
def invFrom (fe : List ℕ) (n i : ℕ) : ℕ :=
  if _h : i < n then qProduct (invFrom fe n (i + 1)) (unitSlot (fe.getD i 0))
  else inverseQ (prefixAt fe n)
termination_by n - i

/-- Loop 1, `h = q_product(ge[i] % Q, q_product(inv, big_ge[i]))`, where `big_ge[i]` still holds
the prefix product of loop 0 and `inv` the value after the iterations above `i`. -/
def publicAt (n : ℕ) (fe ge : List ℕ) (i : ℕ) : ℕ :=
  qProduct (ge.getD i 0 % Q) (qProduct (invFrom fe n (i + 1)) (prefixAt fe i))

/-- Loop 1, `public[i] = h as u16`. -/
def publicSlots (n : ℕ) (fe ge : List ℕ) : List ℕ :=
  (List.range n).map fun i => publicAt n fe ge i % 2 ^ 16

/-- Loop 1, `big_ge[i] = q_product(big_fe[i] % Q, h)`. -/
def gProducts (n : ℕ) (fe ge bigFe : List ℕ) : List ℕ :=
  (List.range n).map fun i => qProduct (bigFe.getD i 0 % Q) (publicAt n fe ge i)

/-- Loop 2, the flag of a slot: `v = centered::<Q>(big_ge[i])`,
`u32::from(v < -127) | u32::from(v > 127)`. -/
def gFlag (r : ℕ) : ℕ :=
  (decide (centered Q r < -127)).toNat ||| (decide (centered Q r > 127)).toNat

/-- Loop 2, the new word of a slot: `low = v as u32 & 255`,
`Q_SQUARED + low - 2 * (low & 128)` (the signed byte of `v` lifted by `q^2`). -/
def gLiftWord (r : ℕ) : ℕ :=
  let low := asUnsigned 32 (centered Q r) &&& 255
  QQ + low - 2 * (low &&& 128)

/-- Loop 2, `bad |= u32::from(v < -127) | u32::from(v > 127)`. -/
def gBad (n : ℕ) (bigGe : List ℕ) (bad : ℕ) : ℕ :=
  (List.range n).foldl (fun bad i => bad ||| gFlag (bigGe.getD i 0)) bad

/-- Loop 2, `big_ge[i] = Q_SQUARED + low - 2 * (low & 128)`. -/
def gLift (n : ℕ) (bigGe : List ℕ) : List ℕ :=
  (List.range n).map fun i => gLiftWord (bigGe.getD i 0)

/-- Loop 3, the flag of a slot with `a = fe[i]`, `b = ge[i]`, `c = big_fe[i]`,
`d = big_ge[i]`: `determinant = u64::from(a) * u64::from(d) + u64::from(Q_SQUARED) *
u64::from(Q_SQUARED) - u64::from(Q) - u64::from(b) * u64::from(c)`,
`u32::from(determinant % u64::from(Q_SQUARED) != 0)`. -/
def determinantFlag (a b c d : ℕ) : ℕ :=
  (decide ((a * d + QQ * QQ - Q - b * c) % QQ ≠ 0)).toNat

/-- Loop 3, `bad |= u32::from(determinant % u64::from(Q_SQUARED) != 0)`. -/
def determinantBad (n : ℕ) (fe ge bigFe bigGe : List ℕ) (bad : ℕ) : ℕ :=
  (List.range n).foldl
    (fun bad i => bad ||| determinantFlag (fe.getD i 0) (ge.getD i 0) (bigFe.getD i 0)
      (bigGe.getD i 0)) bad

/-- `bind_lifted(f, g, big_f, work, public)`, line by line, for `n = f.len()`:
the returned flag, the work buffer `fe ‖ ge ‖ big_fe ‖ big_ge` (the four transforms, `n` words
each, joined back by the `split_at_mut` continuations) and the public key `public`. -/
def bindLifted (f g bigF : List ℤ) : ℕ × List ℕ × List ℕ :=
  let n := f.length
  let fe := liftedEval f
  let ge := liftedEval g
  let bigFe := liftedEval bigF
  -- loop 0
  let bad := zeroBad n fe 0
  -- `inv = inverse_q(prefix)`, loop 1
  let pub := publicSlots n fe ge
  let bigGe := gProducts n fe ge bigFe
  -- `inverse(big_ge)`
  let bigGe := inverse bigGe
  -- loop 2
  let bad := gBad n bigGe bad
  let bigGe := gLift n bigGe
  -- `lifted_forward(big_ge)`
  let bigGe := liftedForward bigGe
  -- loop 3
  let bad := determinantBad n fe ge bigFe bigGe bad
  (bad, fe ++ (ge ++ (bigFe ++ bigGe)), pub)

/-! ### `cross_coefficients(work, cross)` -/

/-- Loop 0: for `i < n / 2`, `j = n - 1 - i`,
`(ci, cj) = (big_fe[i], big_fe[j])`, `big_fe[i] = dot::<Q_SQUARED>(ci, fe[j], big_ge[i], ge[j])`,
`big_fe[j] = dot::<Q_SQUARED>(cj, fe[i], big_ge[j], ge[i])`. Step `i` reads slots `i` and
`n - 1 - i` before writing them and touches no other slot, so for even `n` slot `k` ends as
`dot(big_fe[k], fe[n-1-k], big_ge[k], ge[n-1-k])` of the input; this is the list written here
(`Refine.Gram.cross_coefficients_loop0_triple` follows the loop). -/
def crossProducts (n : ℕ) (fe ge bigFe bigGe : List ℕ) : List ℕ :=
  (List.range n).map fun i =>
    dot QQ (bigFe.getD i 0) (fe.getD (n - 1 - i) 0) (bigGe.getD i 0) (ge.getD (n - 1 - i) 0)

/-- `cross_coefficients(work, cross)`, line by line, for `n = cross.len()`:
the three `split_at_mut(n)` of `work`, loop 0, the inverse stages modulo `q^2` with
`LIFTED_INV` (loop 1), `scale = LIFTED_SCALE[usize::from(n == 1024)]` and
`cross[i] = centered::<Q_SQUARED>(reduce(product::<Q_SQUARED>(big_fe[i], scale), Q_SQUARED))`
(loop 2). -/
def crossCoefficients (n : ℕ) (work : List ℕ) : List ℤ :=
  let fe := work.take n
  let rest := work.drop n
  let ge := rest.take n
  let rest := rest.drop n
  let bigFe := rest.take n
  let bigGe := rest.drop n
  -- loop 0
  let bigFe := crossProducts n fe ge bigFe bigGe
  -- loop 1: `m = n / 2; while m != 0 { transform_stage::<Q_SQUARED, true>(.., &LIFTED_INV, m) }`
  let bigFe := inverseLoop QQ LIFTED_INV bigFe (n / 2)
  let scale := scaleFor QQ n
  -- loop 2
  (List.range n).map fun i => centered QQ (scaled QQ (bigFe.getD i 0) scale)

/-- `gram_ntt.rs::gram_coefficients(work, scratch, gram)`: the integer Gram diagonal
`A = f f* + g g*` from the work buffer of `bind_lifted`: the slot products `f̂_i f̂_{n-1-i} + ĝ_i ĝ_{n-1-i}`
modulo `q²` (`crossProducts` with `(F, G) := (f, g)`), the inverse stages with `LIFTED_INV`, the
scale of `LIFTED_SCALE`, centering, and the first `n/2` coefficients (`A` is self-adjoint, so
these determine it). -/
def gramA (n : ℕ) (work : List ℕ) : List ℤ :=
  let fe := work.take n
  let ge := (work.drop n).take n
  let p := crossProducts n fe ge fe ge
  let p := inverseLoop QQ LIFTED_INV p (n / 2)
  (List.range (n / 2)).map fun i => centered QQ (scaled QQ (p.getD i 0) (scaleFor QQ n))

/-! ### The checks of `prepare_key_q64` -/

/-- The squared norm `Σ (f_i² + g_i²)` of `(f, g)` (the value `decode_secret` accumulates). -/
def normSum (n : ℕ) (f g : List ℤ) : ℤ :=
  (List.range n).foldl
    (fun norm i => norm + (f.getD i 0 * f.getD i 0 + g.getD i 0 * g.getD i 0)) 0

/-- Lines 77-82 of `preparation/mod.rs::prepare_key_q64`: `bad = bind_lifted(..) |
u32::from(norm >= 16823)`; `None` when `bad != 0`, otherwise `cross_coefficients` on the work
buffer left by `bind_lifted`. The result is the public key and the cross term. -/
def strictCross (f g bigF : List ℤ) : Option (List ℕ × List ℤ) :=
  let r := bindLifted f g bigF
  if r.1 ≠ 0 ∨ normSum f.length f g > 16822 then none
  else some (r.2.2, crossCoefficients f.length r.2.1)

end FalconQ64.Spec.Gram
