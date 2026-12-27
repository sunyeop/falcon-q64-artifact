/-
The machine words of the signer, line by line.

Rust: `signing/fixed.rs` (`word`, `mul`, `TreeWord`, `pack`, `unpack`, `add`,
`sub`, `neg`, `half`, `mul_ufrac`, `split`, `merge`, `correct`, `mul_root`), `signing/center.rs`
(`residue_word`, `mu_word`, `checked_integer`), `signing/mod.rs` (`adjust_branch`,
`leaf_value`).
Paper: online.tex §"Fixed-point representation of the signing traversal" (signed 96-bit words with
64 fractional bits), §"Word ranges along the signing traversal" (machine = virtual up to a
first overflow).
The Rust operations were also transcribed literally in Python and compared with this file on
boundary and random words.

Values are unpacked words as integers: a `TreeWord` stands for `int·2^64 + frac`. Rust `+ − *` on
`i128` are exact here (no overflow happens for word inputs: `Refine/FixedLimb.lean`); `<<` on `i128`
wraps (`Int.bmod · 2^128`), `as` casts keep their meaning (`as u64` = mod `2^64`, `as i32` =
`Int.bmod · 2^32`, `as i16` = `Int.bmod · 2^16`), `>>` is floor division, `/` on `i32` truncates.
`fixedArith` is the machine arithmetic in the interface of `Spec/Walk.lean`; on the range of
`WalkOut.temps` it coincides with `Walk.fxArith` (`Math.Walk.fixed_walk_eq_virtual`).
-/
import FalconQ64.Spec.Walk

namespace FalconQ64.Spec.Fixed

open FalconQ64.Spec FalconQ64.Spec.Walk

/-- `word(a) = (a << 32) >> 32`: the low 96 bits of `a` read as a signed number. -/
def word (a : ℤ) : ℤ := Int.bmod a (2 ^ 96)

/-- The range of a signed 96-bit word, `[−2^95, 2^95)`: `word x = x` exactly there. The range
hypotheses of the refinement ask every value of `WalkOut.temps` to lie in it. -/
def InWord (x : ℤ) : Prop := -2 ^ 95 ≤ x ∧ x < 2 ^ 95

/-- `TreeWord { frac: u64, int: i32 }`. -/
structure TreeWord where
  frac : ℕ
  int : ℤ
  deriving DecidableEq, Repr

/-- `pack(x) = TreeWord { frac: x as u64, int: (x >> 64) as i32 }`. -/
def pack (x : ℤ) : TreeWord := ⟨(x % 2 ^ 64).toNat, Int.bmod (x / 2 ^ 64) (2 ^ 32)⟩

/-- `unpack(w) = ((w.int as i128) << 64) | (w.frac as i128)`. -/
def unpack (w : TreeWord) : ℤ := w.int * 2 ^ 64 + w.frac

/-- `unpack(pack(x))` (`= word x`, `Math.Walk.unpack_pack`), used for every stored value. -/
def pk (x : ℤ) : ℤ := unpack (pack x)

/-- `mul(a, b)`: `x = a as u64`, `y = b as u64`, `rounded = (x y + 2^63) >> 64` (u128),
`hi = a >> 64`, `hj = b >> 64`, `word(((hi hj) << 64) + hi y + hj x + rounded)`. -/
def mul (a b : ℤ) : ℤ :=
  let x := a % 2 ^ 64
  let y := b % 2 ^ 64
  let rounded := (x * y + 2 ^ 63) / 2 ^ 64
  let hi := a / 2 ^ 64
  let hj := b / 2 ^ 64
  word (Int.bmod (hi * hj * 2 ^ 64) (2 ^ 128) + hi * y + hj * x + rounded)

/-- `mul_ufrac(a, b)`: `low = ((a as u64) b + 2^63) >> 64`, `word(low + (a >> 64) b)`. -/
def mulUfrac (a : ℤ) (b : ℕ) : ℤ :=
  let low := ((a % 2 ^ 64) * b + 2 ^ 63) / 2 ^ 64
  word (low + a / 2 ^ 64 * b)

/-- `add`, `sub`, `neg`: the exact result wrapped by `word`; `half(a) = a >> 1`. -/
def add (a b : ℤ) : ℤ := word (a + b)
def sub (a b : ℤ) : ℤ := word (a - b)
def neg (a : ℤ) : ℤ := word (-a)
def half (a : ℤ) : ℤ := a / 2

/-! ### `center.rs` -/

/-- The stored value of Rust `residue_word(d)` on centered residues `|d| ≤ 6144`
(`Refine.FixedLimb.residue_word_spec`): `d·1501077717772768 + correction` with
`correction = trunc((d·5664 + 16384·q + 6144) / q) − 16384`. -/
def residueQ64 (d : ℤ) : ℤ :=
  d * 1501077717772768 + (Int.tdiv (d * 5664 + (16384 * 12289 + 6144)) 12289 - 16384)

/-- `mu_word`: the word of `base` plus the tree word `residue_word(residue)`, modulo `2^128`. -/
def muWord (base d : ℤ) : ℤ := word (Int.bmod (base + residueQ64 d) (2 ^ 128))

/-- `checked_integer(integer)`: `(integer & mask(valid), !valid)`,
`valid = −32748 ≤ integer ≤ 32746`. -/
def checkedInteger (I : ℤ) : ℤ × Bool :=
  if -32748 ≤ I ∧ I ≤ 32746 then (I, false) else (0, true)

/-! ### `leaf_value` (signing/mod.rs), for a sampled offset `o` -/

/-- The leaf center: `mu_word(base, z)` with `base = 0` under `ZERO_INPUT`. -/
def leafMu (zeroInput : Bool) (value : ℤ) (d : ℤ) : ℤ :=
  muWord (if zeroInput then 0 else value) d

/-- `checked_integer((center >> 64) as i32)`. -/
def leafInteger (c : ℤ) : ℤ × Bool := checkedInteger (Int.bmod (c / 2 ^ 64) (2 ^ 32))

/-- `*z = (integer + offset) as i16`. -/
def leafZ (c o : ℤ) : ℤ := Int.bmod ((leafInteger c).1 + o) (2 ^ 16)

/-- `*value = pack((center as u64) as i128 − (i128::from(offset) << 64))`, unpacked. -/
def leafValue (c o : ℤ) : ℤ := pk (c % 2 ^ 64 - o * 2 ^ 64)

/-! ### `split`, `merge`, `correct`, `mul_root`, `adjust_branch` -/

/-- One child slot `k < m/4` of `split` (`m = 2 hn` words in `f`): the stored values
`(f0 re, f0 im, f1 re, f1 im)`. `hn = 2`: the block before the first pass; otherwise the first
or second half of the loop step `i = k − k % 2`. -/
def splitSlot (S : Tables) (m : ℕ) (t : WalkPoly ℤ) (k : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let hn := m / 2
  let qn := m / 4
  let a := t (2 * k)
  let b := t (2 * k + 1)
  let c := t (hn + 2 * k)
  let d := t (hn + 2 * k + 1)
  let tre := add a b
  let ure := sub a b
  let tim := add c d
  let uim := sub c d
  if hn = 2 then
    let s := S.sine 1
    let t0 := mulUfrac ure s
    let t1 := mulUfrac uim s
    (pk (half tre), pk (half tim), pk (half (add t0 t1)), pk (half (sub t1 t0)))
  else
    let i := k - k % 2
    let sre := S.sine (hn - 1 - i / 2)
    let sim := S.sine (qn + i / 2)
    if k % 2 = 0 then
      let t0 := mulUfrac ure sre
      let t1 := mulUfrac uim sim
      let t2 := mulUfrac ure sim
      let t3 := mulUfrac uim sre
      (pk (half tre), pk (half tim), pk (half (add t0 t1)), pk (half (sub t3 t2)))
    else
      let t0 := mulUfrac ure sim
      let t1 := mulUfrac uim sre
      let t2 := mulUfrac ure sre
      let t3 := mulUfrac uim sim
      (pk (half tre), pk (half tim), pk (half (sub t1 t0)), pk (half (neg (add t2 t3))))

/-- `split(f, f1)`: `f0` (the first `hn` words of `f` afterwards) and `f1`. -/
def split (S : Tables) (m : ℕ) (t : WalkPoly ℤ) : WalkPoly ℤ × WalkPoly ℤ :=
  let qn := m / 4
  (fun i => if i < qn then (splitSlot S m t i).1 else (splitSlot S m t (i - qn)).2.1,
   fun i => if i < qn then (splitSlot S m t i).2.2.1 else (splitSlot S m t (i - qn)).2.2.2)

/-- One child slot `k < m/4` of `merge(f, f0, f1)`: `(f re 2k, f re 2k+1, f im 2k, f im 2k+1)`. -/
def mergeSlot (S : Tables) (m : ℕ) (f0 f1 : WalkPoly ℤ) (k : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let hn := m / 2
  let qn := m / 4
  let x := f1 k
  let y := f1 (qn + k)
  let are := f0 k
  let aim := f0 (qn + k)
  if hn = 2 then
    let s := S.sine 1
    let bre := mulUfrac (sub x y) s
    let bim := mulUfrac (add x y) s
    (pk (add are bre), pk (sub are bre), pk (add aim bim), pk (sub aim bim))
  else
    let i := k - k % 2
    let sre := S.sine (hn - 1 - i / 2)
    let sim := S.sine (qn + i / 2)
    let t0 := mulUfrac x sre
    let t1 := mulUfrac y sim
    let t2 := mulUfrac x sim
    let t3 := mulUfrac y sre
    if k % 2 = 0 then
      let bre := sub t0 t1
      let bim := add t2 t3
      (pk (add are bre), pk (sub are bre), pk (add aim bim), pk (sub aim bim))
    else
      let bre := add t2 t3
      let bim := sub t0 t1
      (pk (sub are bre), pk (add are bre), pk (add aim bim), pk (sub aim bim))

/-- `merge(f, f0, f1)`: the `m` words of `f`. -/
def merge (S : Tables) (m : ℕ) (f0 f1 : WalkPoly ℤ) : WalkPoly ℤ := fun i =>
  let hn := m / 2
  if i < hn then
    let r := mergeSlot S m f0 f1 (i / 2)
    if i % 2 = 0 then r.1 else r.2.1
  else
    let r := mergeSlot S m f0 f1 ((i - hn) / 2)
    if (i - hn) % 2 = 0 then r.2.2.1 else r.2.2.2

/-- One slot `i < h` of `correct(dst, a, gamma, stride)` (`h = a.len()/2 = m/4`, `j = h + i`,
`v = gamma_word(gamma, i, stride)` = the node word `nodeWord t d p i`). -/
def correctSlot (S : Tables) (t : Storage.ExpandedKey) (m d p : ℕ) (r : WalkPoly ℤ) (i : ℕ) : ℤ × ℤ :=
  let h := m / 4
  let j := h + i
  let re := r i
  let im := r (h + i)
  let v := nodeWord t d p i
  let xy : ℤ × ℤ :=
    if swapped S j then
      let alt := S.slope (j ^^^ 1)
      (mul re alt - im, mul im alt + re)
    else
      (mul im (S.slope j) + re, im - mul re (S.slope j))
  (pk (mul (word xy.1) v), pk (mul (word xy.2) v))

/-- `correct`: the `m/2` words of `dst`. -/
def correct (S : Tables) (t : Storage.ExpandedKey) (m d p : ℕ) (r : WalkPoly ℤ) : WalkPoly ℤ := fun i =>
  let h := m / 4
  if i < h then (correctSlot S t m d p r i).1 else (correctSlot S t m d p r (i - h)).2

/-- One slot `i < n/2` of `mul_root(t, root)` (`c`, `d` = `read_root` of cells `i`, `h + i`). -/
def rootSlot (t : Storage.ExpandedKey) (x : WalkPoly ℤ) (i : ℕ) : ℤ × ℤ :=
  let h := t.n / 2
  let a := x i
  let b := x (h + i)
  let c := rootWord t i
  let d := rootWord t (h + i)
  let ac := mul a c
  let bd := mul b d
  let total := mul (word (a + b)) (word (c + d))
  (pk (ac - bd), pk (total - ac - bd))

/-- `mul_root`: the `n` words of `t`. -/
def mulRoot (t : Storage.ExpandedKey) (x : WalkPoly ℤ) : WalkPoly ℤ := fun i =>
  let h := t.n / 2
  if i < h then (rootSlot t x i).1 else (rootSlot t x (i - h)).2

/-- `adjust_branch(left, correction, subtract)` on one word: `pack(a − b)` or `pack(a + b)`. -/
def adjust (subtract : Bool) (a b : ℤ) : ℤ := if subtract then pk (a - b) else pk (a + b)

/-- The machine arithmetic in the interface of `Spec/Walk.lean`. The leaf return for the virtual
integer `z` uses the offset `z − ⌊c/2^64⌋` (`leafValue`); `ret` and `center` are the code's. -/
def fixedArith (S : Tables) (t : Storage.ExpandedKey) : Arith ℤ where
  zero := 0
  add := fun a b => adjust false a b
  sub := fun a b => adjust true a b
  split := split S
  merge := merge S
  correct := correct S t
  rootMul := mulRoot t
  center := fun b d => muWord b d
  ret := fun c z => leafValue c (z - c / 2 ^ 64)

end FalconQ64.Spec.Fixed
