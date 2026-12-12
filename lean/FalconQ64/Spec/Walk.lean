/-
The traversal of Algorithm `alg:sign` (the `Traverse` step) as a
Spec that does not refer to the Rust code.

Paper:
* `signing.tex` Algorithm `alg:sign` (the `Traverse` step), §"Computing the Gaussian centers from earlier samples": the odd
  (right) child of every internal node first; the correction of the even child is the stored
  multiplier applied to the odd child's return; at the NTRU root the completed right polynomial
  corrects the left one; at a leaf the rounded `d/q` is added to the accumulated correction, the
  center is `I + C/H`, the returned integer is `I + x` and the residual `C/H − x`; the correction
  added on entry to a child is subtracted on leaving it.
* `center_error.tex` §"Ideal and fixed-point centers for the same history": a fixed
  integer history
  `z ∈ ℤ^{2n}` in traversal order, the ideal centers `c⁰` (ideal tree), the fixed-point centers
  `c^fx` (virtual traversal: the rounding rules with unbounded integers), the centers `c̃` of
  the stored tree in exact arithmetic.
* online.tex §"Local rounding errors in splits, products and merges" eq. `eq:on-return` (a subtree in exact arithmetic returns
  `t + F_v(b_v − z_v)`), §"Fixed-point representation of the signing traversal" (word layout:
  real parts then imaginary parts; slot roots `ω_{m,j} = exp(iπ(4 rev_{k−1}(j)+1)/m)`;
  splitting sends `x = t(ζ), y = t(−ζ)` to `((x+y)/2, (x−y)/(2ζ))`; leaf coordinates
  `j = rev_{log n − 1}(n/2 − 1 − r)` and `j + n/2`; the other polynomial tree uses the complement
  position and the opposite sign; three-product root multiplication; zero initial right input).

Model.
* A polynomial of `m` coordinates (`m = 2^k`, `m ≥ 2`) is a function `ℕ → α` (`WalkPoly α`); index `i < m/2`
  is the real part and `m/2 + i` the imaginary part of Fourier slot `i` (the code's word layout).
* `Arith α` collects the operations of one arithmetic: `split`, `merge` (degree `m` of the
  parent), `correct m d p` (multiplier of the stored node at depth `d`, stored position `p`,
  applied to the odd child's return), `rootMul` (root multiplier applied to the right return),
  `center base d` (leaf center from the accumulated value and the centered residue `d`) and
  `ret c z` (the value returned for center `c` and integer `z`, `c − z`). The `*T` fields list
  the values that the fixed-point code passes through `word`/`pack` (its range obligations);
  they are empty for exact arithmetic.
* `walkTree A n tree res z k d p t`: the subtree at depth `d`, position `p` (`k` levels above the
  leaves), input `t`, polynomial `tree = true` (right polynomial `z₁`, the `q²/a` tree, visited
  first) or `false` (left polynomial `z₀`, the `a` tree), centered residues `res` (coefficient
  indexed), local history `z` (indexed by the step inside the polynomial). Leaves of a polynomial
  are visited in decreasing position; the leaf at position `p` takes the local steps
  `2(n/2 − 1 − p)` and `+1`.
* `walk A n tg z`: the whole traversal on the history `z` (traversal order: steps `0..n−1` for
  `z₁`, then `n..2n−1` for `z₀`).
* Instances: `fxArith` (virtual fixed point, unbounded `ℤ`, Q64 words), `storedArith` (exact
  arithmetic, stored multipliers), `idealArith` (exact arithmetic, ideal tree). Centers: `cFx`,
  `cStored`, `cIdeal`.
* `drive`: the same traversal when each leaf integer is drawn from an oracle (the sampler on a
  stream): `virtual_walk_recurrence` (Math/Walk.lean) says it equals `walk` on its own output.

The definitions were also transcribed exactly in Python and compared with a Gram–Schmidt sampler
and a literal emulation of `signing/mod.rs`.
Nothing here imports Generated, Math or Refine.
-/
import FalconQ64.Spec.Storage
import FalconQ64.Spec.Spectrum
import FalconQ64.Spec.Degree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace FalconQ64.Spec.Walk

open FalconQ64.Spec

/-! ## Shapes, indices and the history -/

/-- A polynomial of the traversal in the word layout (see the header). -/
abbrev WalkPoly (α : Type) := ℕ → α

/-- An integer history in traversal order: `z i` is the integer drawn at step `i < 2n`. -/
abbrev History := ℕ → ℤ

/-- The leaf level `log₂ n − 1` (internal nodes have depth `< leafLevel n`). -/
def leafLevel (n : ℕ) : ℕ := Nat.log2 n - 1

/-- Coefficient index of the first coordinate sampled at leaf position `p`:
`rev_{log₂ n − 1}(p)` (Rust: `reverse_low_bits(off, logn − 1)`). -/
def leafCoord (n p : ℕ) : ℕ := KeyDomain.bitRev (leafLevel n) p

/-- Leaf position of local step `s < n` of a polynomial. -/
def stepPos (n s : ℕ) : ℕ := n / 2 - 1 - s / 2

/-- Coordinate of traversal step `i < 2n` in the coefficient vector `(z₀ | z₁)` of length `2n`
(index `j` for `z₀[j]`, `n + j` for `z₁[j]`). -/
def stepCoord (n i : ℕ) : ℕ :=
  let s := if i < n then i else i - n
  let j := leafCoord n (stepPos n s) + (s % 2) * (n / 2)
  if i < n then n + j else j

/-- Stored leaf slot (reciprocal standard deviation) used at traversal step `i < 2n`: `n/2 + p` in the right
polynomial (`q²/a` tree, mirror slots), `p` in the left one. -/
def stepSlot (n i : ℕ) : ℕ :=
  let s := if i < n then i else i - n
  if i < n then n / 2 + stepPos n s else stepPos n s

/-- Inverse of `stepCoord`: the traversal step of coordinate
`k < 2n` of `(z₀ | z₁)`. -/
def coordStep (n k : ℕ) : ℕ :=
  let j := if k < n then k else k - n
  let p := leafCoord n (j % (n / 2))
  let s := 2 * (n / 2 - 1 - p) + j / (n / 2)
  if k < n then n + s else s

/-- A history in traversal order as the two coefficient vectors `(z₀, z₁)`:
`z₀[j]` is drawn at step `coordStep n j`, `z₁[j]` at step `coordStep n (n + j)`. -/
def histVec (n : ℕ) (zs : List ℤ) : (Fin n → ℤ) × (Fin n → ℤ) :=
  (fun j => zs.getD (coordStep n j) 0, fun j => zs.getD (coordStep n (n + j)) 0)

/-- Centered target residues `(a₀, a₁)`, coefficient indexed: `a₀ = cent_q(−cF)`,
`a₁ = cent_q(cf)` (signing.tex §`sec:reconstruction-main`); the base target is `(a₀, a₁)/q`. -/
structure Target where
  a0 : ℕ → ℤ
  a1 : ℕ → ℤ

/-! ## The arithmetic interface and the traversal -/

/-- Operations of one arithmetic (see the header). `m` is the number of coordinates of the
parent polynomial; `correct m d p r` multiplies the odd child's return `r` (`m/2` coordinates)
by the multiplier of the `a`-tree node at depth `d`, stored position `p`. -/
structure Arith (α : Type) where
  zero : α
  add : α → α → α
  sub : α → α → α
  split : ℕ → WalkPoly α → WalkPoly α × WalkPoly α
  merge : ℕ → WalkPoly α → WalkPoly α → WalkPoly α
  correct : ℕ → ℕ → ℕ → WalkPoly α → WalkPoly α
  rootMul : WalkPoly α → WalkPoly α
  center : α → ℤ → α
  ret : α → ℤ → α
  splitT : ℕ → WalkPoly α → List α := fun _ _ => []
  mergeT : ℕ → WalkPoly α → WalkPoly α → List α := fun _ _ _ => []
  correctT : ℕ → ℕ → ℕ → WalkPoly α → List α := fun _ _ _ _ => []
  rootMulT : WalkPoly α → List α := fun _ => []

/-- One leaf visit: coordinate (inside its polynomial while in `walkTree`; in `(z₀ | z₁)` after
`WalkOut.visits`), stored leaf slot of its standard deviation, and center. -/
structure Visit (α : Type) where
  coord : ℕ
  slot : ℕ
  center : α

/-- Result of a subtree: visits in traversal order, the returned polynomial and the list of
range-relevant values (`Arith.*T`, the adjusted child inputs and returns, leaf centers and
returns). -/
structure SubOut (α : Type) where
  visits : List (Visit α)
  ret : WalkPoly α
  temps : List α

/-- The subtree traversal (see the header). Internal node with `k + 1` levels below it:
`m = 2^(k+2)` coordinates, split, odd (right) child at position `2p + 1`, correction from its
return with the stored position `p` (or `2^d − 1 − p` in the right polynomial), added to the
even child's input (subtracted in the right polynomial), even (left) child at `2p`, the same
correction removed from its return, merge. -/
def walkTree {α : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ) (z : History) :
    ℕ → ℕ → ℕ → WalkPoly α → SubOut α
  | 0, _, p, t =>
    let j := leafCoord n p
    let s := 2 * (n / 2 - 1 - p)
    let slot := if tree then n / 2 + p else p
    let c0 := A.center (t 0) (res j)
    let c1 := A.center (t 1) (res (j + n / 2))
    let r0 := A.ret c0 (z s)
    let r1 := A.ret c1 (z (s + 1))
    { visits := [⟨j, slot, c0⟩, ⟨j + n / 2, slot, c1⟩]
      ret := fun i => if i = 0 then r0 else r1
      temps := [c0, c1, r0, r1] }
  | k + 1, d, p, t =>
    let m := 2 ^ (k + 2)
    let st := A.split m t
    let R := walkTree A n tree res z k (d + 1) (2 * p + 1) st.2
    let ps := if tree then 2 ^ d - 1 - p else p
    let corr := A.correct m d ps R.ret
    let tL : WalkPoly α := fun i => if tree then A.sub (st.1 i) (corr i) else A.add (st.1 i) (corr i)
    let L := walkTree A n tree res z k (d + 1) (2 * p) tL
    let rL : WalkPoly α := fun i => if tree then A.add (L.ret i) (corr i) else A.sub (L.ret i) (corr i)
    { visits := R.visits ++ L.visits
      ret := A.merge m rL R.ret
      temps := A.splitT m t ++ R.temps ++ A.correctT m d ps R.ret ++
        (List.range (2 ^ (k + 1))).map tL ++ L.temps ++
        (List.range (2 ^ (k + 1))).map rL ++ A.mergeT m rL R.ret }

/-- The whole traversal: right polynomial from the zero input, root multiplier applied to its
return, left polynomial from that input. -/
structure WalkOut (α : Type) where
  right : SubOut α
  leftIn : WalkPoly α
  left : SubOut α

/-- Algorithm `alg:sign`, the `Traverse` step, on a fixed history `z` (traversal order). -/
def walk {α : Type} (A : Arith α) (n : ℕ) (tg : Target) (z : History) : WalkOut α :=
  let R := walkTree A n true tg.a1 z (leafLevel n) 0 0 (fun _ => A.zero)
  let tL := A.rootMul R.ret
  let L := walkTree A n false tg.a0 (fun s => z (n + s)) (leafLevel n) 0 0 tL
  { right := R, leftIn := tL, left := L }

/-- All `2n` visits in traversal order, coordinates in `(z₀ | z₁)`. -/
def WalkOut.visits {α : Type} (w : WalkOut α) (n : ℕ) : List (Visit α) :=
  w.right.visits.map (fun v => { v with coord := n + v.coord }) ++ w.left.visits

/-- The centers in traversal order. -/
def WalkOut.centers {α : Type} (w : WalkOut α) (n : ℕ) : List α := (w.visits n).map (·.center)

/-- All range-relevant values of the traversal. -/
def WalkOut.temps {α : Type} (A : Arith α) (w : WalkOut α) : List α :=
  w.right.temps ++ A.rootMulT w.right.ret ++ w.left.temps

/-! ## Virtual fixed-point arithmetic (Q64 words, unbounded integers) -/

/-- The public tables of the signer: `sine i` (unsigned Q64 word, `signing/sin.bin`) and
`slope i` (signed Q64 word, `signing/slopes.bin`). Concrete values: `Spec.DirectSigner.sineTable` / `slopeTable` (`Spec/DirectCode.lean`). -/
structure Tables where
  sine : ℕ → ℕ
  slope : ℕ → ℤ

/-- Product of two Q64 words rounded to the nearest word, ties up: `⌊(a b + 2^63)/2^64⌋`
(online.tex: "Real multiplication rounds to the nearest grid point with ties rounded upward"). -/
def rmul (a b : ℤ) : ℤ := (a * b + 2 ^ 63) / 2 ^ 64

/-- The nearest Q64 grid point to `d/q` (`q = 12289` odd, so no tie): `⌊(d 2^64 + 6144)/q⌋`. -/
def qGrid (d : ℤ) : ℤ := (d * 2 ^ 64 + 6144) / 12289

/-- One child slot `k < m/4` of the fixed-point split of a parent with `m` coordinates:
`(even re, even im, odd re, odd im)` and the values passed to `word`. Halving rounds down. -/
def fxSplitSlot (S : Tables) (m : ℕ) (t : WalkPoly ℤ) (k : ℕ) : (ℤ × ℤ × ℤ × ℤ) × List ℤ :=
  let hn := m / 2
  let qn := m / 4
  let a := t (2 * k)
  let b := t (2 * k + 1)
  let c := t (hn + 2 * k)
  let d := t (hn + 2 * k + 1)
  let tre := a + b
  let ure := a - b
  let tim := c + d
  let uim := c - d
  if hn = 2 then
    let s : ℤ := S.sine 1
    let t0 := rmul ure s
    let t1 := rmul uim s
    ((tre / 2, tim / 2, (t0 + t1) / 2, (t1 - t0) / 2),
      [tre, ure, tim, uim, t0, t1, t0 + t1, t1 - t0])
  else
    let i := k - k % 2
    let sre : ℤ := S.sine (hn - 1 - i / 2)
    let sim : ℤ := S.sine (qn + i / 2)
    if k % 2 = 0 then
      let t0 := rmul ure sre
      let t1 := rmul uim sim
      let t2 := rmul ure sim
      let t3 := rmul uim sre
      ((tre / 2, tim / 2, (t0 + t1) / 2, (t3 - t2) / 2),
        [tre, ure, tim, uim, t0, t1, t2, t3, t0 + t1, t3 - t2])
    else
      let t0 := rmul ure sim
      let t1 := rmul uim sre
      let t2 := rmul ure sre
      let t3 := rmul uim sim
      ((tre / 2, tim / 2, (t1 - t0) / 2, -(t2 + t3) / 2),
        [tre, ure, tim, uim, t0, t1, t2, t3, t1 - t0, t2 + t3, -(t2 + t3)])

/-- Fixed-point split: (even child, odd child), `m/2` coordinates each. -/
def fxSplit (S : Tables) (m : ℕ) (t : WalkPoly ℤ) : WalkPoly ℤ × WalkPoly ℤ :=
  let qn := m / 4
  (fun i => if i < qn then (fxSplitSlot S m t i).1.1 else (fxSplitSlot S m t (i - qn)).1.2.1,
   fun i => if i < qn then (fxSplitSlot S m t i).1.2.2.1 else (fxSplitSlot S m t (i - qn)).1.2.2.2)

/-- Values of the split passed to `word`. -/
def fxSplitT (S : Tables) (m : ℕ) (t : WalkPoly ℤ) : List ℤ :=
  (List.range (m / 4)).flatMap fun k => (fxSplitSlot S m t k).2

/-- One child slot `k < m/4` of the fixed-point merge: the parent coordinates
`(re 2k, re 2k+1, im 2k, im 2k+1)` and the values passed to `word`. -/
def fxMergeSlot (S : Tables) (m : ℕ) (f0 f1 : WalkPoly ℤ) (k : ℕ) : (ℤ × ℤ × ℤ × ℤ) × List ℤ :=
  let hn := m / 2
  let qn := m / 4
  let x := f1 k
  let y := f1 (qn + k)
  let are := f0 k
  let aim := f0 (qn + k)
  if hn = 2 then
    let s : ℤ := S.sine 1
    let bre := rmul (x - y) s
    let bim := rmul (x + y) s
    ((are + bre, are - bre, aim + bim, aim - bim),
      [x - y, x + y, bre, bim, are + bre, are - bre, aim + bim, aim - bim])
  else
    let i := k - k % 2
    let sre : ℤ := S.sine (hn - 1 - i / 2)
    let sim : ℤ := S.sine (qn + i / 2)
    let t0 := rmul x sre
    let t1 := rmul y sim
    let t2 := rmul x sim
    let t3 := rmul y sre
    if k % 2 = 0 then
      let bre := t0 - t1
      let bim := t2 + t3
      ((are + bre, are - bre, aim + bim, aim - bim),
        [t0, t1, t2, t3, bre, bim, are + bre, are - bre, aim + bim, aim - bim])
    else
      let bre := t2 + t3
      let bim := t0 - t1
      ((are - bre, are + bre, aim + bim, aim - bim),
        [t0, t1, t2, t3, bre, bim, are - bre, are + bre, aim + bim, aim - bim])

/-- Fixed-point merge of the even child `f0` and the odd child `f1` into `m` coordinates. -/
def fxMerge (S : Tables) (m : ℕ) (f0 f1 : WalkPoly ℤ) : WalkPoly ℤ := fun i =>
  let hn := m / 2
  if i < hn then
    let r := (fxMergeSlot S m f0 f1 (i / 2)).1
    if i % 2 = 0 then r.1 else r.2.1
  else
    let r := (fxMergeSlot S m f0 f1 ((i - hn) / 2)).1
    if (i - hn) % 2 = 0 then r.2.2.1 else r.2.2.2

/-- Values of the merge passed to `word`. -/
def fxMergeT (S : Tables) (m : ℕ) (f0 f1 : WalkPoly ℤ) : List ℤ :=
  (List.range (m / 4)).flatMap fun k => (fxMergeSlot S m f0 f1 k).2

/-- The stored multiplier word of node `(d, p)`, slot `j`, on the online grid (64 fractional
bits: a compact word is shifted left by one). -/
def nodeWord (t : Storage.ExpandedKey) (d p j : ℕ) : ℤ :=
  Storage.nodeOnline t.compact (t.nodes.getD (Storage.nodeSlot t.logn d p j) 0)

/-- Root component `i` (Q64; real parts at `i < n/2`, imaginary parts at `n/2 + i`). -/
def rootWord (t : Storage.ExpandedKey) (i : ℕ) : ℤ := t.roots.getD i 0

/-- Whether slot `j` uses the swapped axis (`|slope| > 1`): then the partner slope `j ^^^ 1`
approximates `cot θ` and the direction is `(alt + i)`; otherwise the direction is `(1 − i s)`. -/
def swapped (S : Tables) (j : ℕ) : Prop := S.slope j < -2 ^ 64 ∨ 2 ^ 64 < S.slope j

instance (S : Tables) (j : ℕ) : Decidable (swapped S j) := by unfold swapped; infer_instance

/-- One child slot `i < m/4` of the fixed-point correction: the odd child's return slot
`(re, im)` times the stored complex multiplier `v · direction`, and the values passed to `word`. -/
def fxCorrectSlot (S : Tables) (t : Storage.ExpandedKey) (m d p : ℕ) (r : WalkPoly ℤ) (i : ℕ) :
    (ℤ × ℤ) × List ℤ :=
  let h := m / 4
  let j := h + i
  let re := r i
  let im := r (h + i)
  let v := nodeWord t d p i
  if swapped S j then
    let alt := S.slope (j ^^^ 1)
    let p1 := rmul re alt
    let p2 := rmul im alt
    let x := p1 - im
    let y := p2 + re
    ((rmul x v, rmul y v), [p1, p2, x, y, rmul x v, rmul y v])
  else
    let s := S.slope j
    let p1 := rmul im s
    let p2 := rmul re s
    let x := p1 + re
    let y := im - p2
    ((rmul x v, rmul y v), [p1, p2, x, y, rmul x v, rmul y v])

/-- Fixed-point correction (`m/2` coordinates). -/
def fxCorrect (S : Tables) (t : Storage.ExpandedKey) (m d p : ℕ) (r : WalkPoly ℤ) : WalkPoly ℤ := fun i =>
  let h := m / 4
  if i < h then (fxCorrectSlot S t m d p r i).1.1 else (fxCorrectSlot S t m d p r (i - h)).1.2

/-- Values of the correction passed to `word`. -/
def fxCorrectT (S : Tables) (t : Storage.ExpandedKey) (m d p : ℕ) (r : WalkPoly ℤ) : List ℤ :=
  (List.range (m / 4)).flatMap fun i => (fxCorrectSlot S t m d p r i).2

/-- One slot `i < n/2` of the three-product root multiplication (`mul_root`). -/
def fxRootSlot (t : Storage.ExpandedKey) (x : WalkPoly ℤ) (i : ℕ) : (ℤ × ℤ) × List ℤ :=
  let h := t.n / 2
  let a := x i
  let b := x (h + i)
  let c := rootWord t i
  let d := rootWord t (h + i)
  let ac := rmul a c
  let bd := rmul b d
  let tot := rmul (a + b) (c + d)
  ((ac - bd, tot - ac - bd), [ac, bd, a + b, c + d, tot, ac - bd, tot - ac - bd])

/-- Root multiplication of the right return (`n` coordinates). -/
def fxRootMul (t : Storage.ExpandedKey) (x : WalkPoly ℤ) : WalkPoly ℤ := fun i =>
  let h := t.n / 2
  if i < h then (fxRootSlot t x i).1.1 else (fxRootSlot t x (i - h)).1.2

/-- Values of the root multiplication passed to `word`/`pack`. -/
def fxRootMulT (t : Storage.ExpandedKey) (x : WalkPoly ℤ) : List ℤ :=
  (List.range (t.n / 2)).flatMap fun i => (fxRootSlot t x i).2

/-- The virtual fixed-point arithmetic of an expanded key: every quantity is an integer in units
of `2^-64`, every rounding rule is the code's, no word wraps. Leaf: center `base + qGrid d`,
return `c − z·2^64` (`= C − x·2^64` for `I = ⌊c/2^64⌋`, `C = c mod 2^64`, `z = I + x`). -/
def fxArith (S : Tables) (t : Storage.ExpandedKey) : Arith ℤ where
  zero := 0
  add := fun a b => a + b
  sub := fun a b => a - b
  split := fxSplit S
  merge := fxMerge S
  correct := fxCorrect S t
  rootMul := fxRootMul t
  center := fun b d => b + qGrid d
  ret := fun c z => c - z * 2 ^ 64
  splitT := fxSplitT S
  mergeT := fxMergeT S
  correctT := fxCorrectT S t
  rootMulT := fxRootMulT t

/-! ## Exact arithmetic (stored tree and ideal tree) -/

/-- The public angle of slot `i` (`1 ≤ i < 512`): `π · twiddleNum i / 1024`, i.e.
`π (4 rev_k(j) + 1)/2^(k+2)` for `i = 2^k + j` (= `Math.Spectrum.theta`). The root of child slot
`k` of a parent with `m` coordinates is `ζ = exp(i θ(m/4 + k))`, and slot `m/4 + j` is also the
index of the slope word and the projection factor of that slot. -/
noncomputable def theta (i : ℕ) : ℝ := Real.pi * (Spectrum.twiddleNum i : ℝ) / 1024

/-- Exact split of child slot `k`: `x = t(ζ)`, `y = t(−ζ)` ↦ `((x+y)/2, (x−y) ζ̄/2)`. -/
noncomputable def exSplitSlot (m : ℕ) (t : WalkPoly ℝ) (k : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  let hn := m / 2
  let xr := t (2 * k)
  let yr := t (2 * k + 1)
  let xi := t (hn + 2 * k)
  let yi := t (hn + 2 * k + 1)
  let c := Real.cos (theta (m / 4 + k))
  let s := Real.sin (theta (m / 4 + k))
  ((xr + yr) / 2, (xi + yi) / 2, ((xr - yr) * c + (xi - yi) * s) / 2,
    ((xi - yi) * c - (xr - yr) * s) / 2)

/-- Exact split. -/
noncomputable def exSplit (m : ℕ) (t : WalkPoly ℝ) : WalkPoly ℝ × WalkPoly ℝ :=
  let qn := m / 4
  (fun i => if i < qn then (exSplitSlot m t i).1 else (exSplitSlot m t (i - qn)).2.1,
   fun i => if i < qn then (exSplitSlot m t i).2.2.1 else (exSplitSlot m t (i - qn)).2.2.2)

/-- Exact merge of child slot `k`: `(f₀ + ζ f₁, f₀ − ζ f₁)` as `(re 2k, re 2k+1, im 2k, im 2k+1)`. -/
noncomputable def exMergeSlot (m : ℕ) (f0 f1 : WalkPoly ℝ) (k : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  let qn := m / 4
  let ar := f0 k
  let ai := f0 (qn + k)
  let br := f1 k
  let bi := f1 (qn + k)
  let c := Real.cos (theta (m / 4 + k))
  let s := Real.sin (theta (m / 4 + k))
  let wr := br * c - bi * s
  let wi := br * s + bi * c
  (ar + wr, ar - wr, ai + wi, ai - wi)

/-- Exact merge. -/
noncomputable def exMerge (m : ℕ) (f0 f1 : WalkPoly ℝ) : WalkPoly ℝ := fun i =>
  let hn := m / 2
  if i < hn then
    let r := exMergeSlot m f0 f1 (i / 2)
    if i % 2 = 0 then r.1 else r.2.1
  else
    let r := exMergeSlot m f0 f1 ((i - hn) / 2)
    if (i - hn) % 2 = 0 then r.2.2.1 else r.2.2.2

/-- Exact arithmetic in real units with the given node and root multipliers: exact split and
merge, center `base + d/q`, return `c − z`. -/
noncomputable def exactArith (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (rm : WalkPoly ℝ → WalkPoly ℝ) :
    Arith ℝ where
  zero := 0
  add := fun a b => a + b
  sub := fun a b => a - b
  split := exSplit
  merge := exMerge
  correct := cor
  rootMul := rm
  center := fun b d => b + (d : ℝ) / 12289
  ret := fun c z => c - (z : ℝ)

/-- Product of the slot `(re, im)` with the complex number `(wr, wi)`. -/
def cmul {R : Type} [Ring R] (re im wr wi : R) : R × R := (re * wr - im * wi, re * wi + im * wr)

/-- The stored complex multiplier of node `(d, p)`, child slot `i` (`h = m/4`), in exact
arithmetic: `v̂ (1 − i ŝ)` on the direct axis, `v̂ (â + i)` on the swapped axis, with
`v̂ = nodeWord/2^64`, `ŝ = slope/2^64`, `â = slope(j ^^^ 1)/2^64`, `j = h + i`. -/
noncomputable def storedMult (S : Tables) (t : Storage.ExpandedKey) (m d p i : ℕ) : ℝ × ℝ :=
  let j := m / 4 + i
  let v : ℝ := (nodeWord t d p i : ℝ) / 2 ^ 64
  if swapped S j then ((S.slope (j ^^^ 1) : ℝ) / 2 ^ 64 * v, v)
  else (v, -((S.slope j : ℝ) / 2 ^ 64) * v)

/-- Multiplication of a polynomial with `m/2` coordinates by slot multipliers `w i`. -/
def slotMul {R : Type} [Ring R] (m : ℕ) (w : ℕ → R × R) (r : WalkPoly R) : WalkPoly R := fun i =>
  let h := m / 4
  if i < h then (cmul (r i) (r (h + i)) (w i).1 (w i).2).1
  else (cmul (r (i - h)) (r i) (w (i - h)).1 (w (i - h)).2).2

/-- Exact correction with the stored multipliers. -/
noncomputable def storedCorrect (S : Tables) (t : Storage.ExpandedKey) (m d p : ℕ) (r : WalkPoly ℝ) :
    WalkPoly ℝ :=
  slotMul m (storedMult S t m d p) r

/-- Exact root multiplication with the stored root components (`n` coordinates). -/
noncomputable def storedRoot (t : Storage.ExpandedKey) (x : WalkPoly ℝ) : WalkPoly ℝ :=
  slotMul (2 * t.n) (fun i => ((rootWord t i : ℝ) / 2 ^ 64, (rootWord t (t.n / 2 + i) : ℝ) / 2 ^ 64)) x

/-- The stored tree evaluated in exact arithmetic (`c̃` of center_error.tex). -/
noncomputable def storedArith (S : Tables) (t : Storage.ExpandedKey) : Arith ℝ :=
  exactArith (storedCorrect S t) (storedRoot t)

/-- The ideal tree of a key: the ideal diagonals of the first Gram diagonal `a` level by level in
the work-array layout of `Spec.Tree.levels` (`level d i`; level `d` has `n/2` entries in blocks of
`2w`, `w = n/2^(d+2)`, the arithmetic children of block `p` first), and the ideal root multipliers
`b_j/a_j` at slot `j`. For a key: `Math.Walk.idealTreeOf` (`idealLevel` of
`slotDiag`, and `slotMult`). -/
structure IdealTree where
  level : ℕ → ℕ → ℝ
  root : ℕ → ℂ

/-- The ideal multiplier of `a`-tree node `(d, p)`, child slot `i` of a parent with `m`
coordinates: `L₁₀ = r ζ` with `r = (x − y)/(x + y)` for the pair `(x, y)` of the node and
`ζ = exp(i θ(m/4 + i))`. -/
noncomputable def idealMult (T : IdealTree) (m d p i : ℕ) : ℝ × ℝ :=
  let w := m / 4
  let x := T.level d (2 * p * w + 2 * i)
  let y := T.level d (2 * p * w + 2 * i + 1)
  let r := (x - y) / (x + y)
  (r * Real.cos (theta (w + i)), r * Real.sin (theta (w + i)))

/-- Exact correction with the ideal multipliers. -/
noncomputable def idealCorrect (T : IdealTree) (m d p : ℕ) (r : WalkPoly ℝ) : WalkPoly ℝ :=
  slotMul m (idealMult T m d p) r

/-- Exact root multiplication with the ideal root multipliers (`n` coordinates). -/
noncomputable def idealRoot (T : IdealTree) (n : ℕ) (x : WalkPoly ℝ) : WalkPoly ℝ :=
  slotMul (2 * n) (fun i => ((T.root i).re, (T.root i).im)) x

/-- The ideal tree in exact arithmetic (`c⁰` of center_error.tex). -/
noncomputable def idealArith (T : IdealTree) (n : ℕ) : Arith ℝ :=
  exactArith (idealCorrect T) (idealRoot T n)

/-! ## The three center sequences on a common history -/

/-- `c^fx`: the fixed-point centers (Q64 integers, traversal order) of the virtual traversal of
the expanded key `t` on the history `z`. -/
def cFx (S : Tables) (t : Storage.ExpandedKey) (tg : Target) (z : History) : List ℤ :=
  (walk (fxArith S t) t.n tg z).centers t.n

/-- `c̃`: centers of the stored tree evaluated in exact arithmetic (real units). -/
noncomputable def cStored (S : Tables) (t : Storage.ExpandedKey) (tg : Target) (z : History) : List ℝ :=
  (walk (storedArith S t) t.n tg z).centers t.n

/-- `c⁰`: centers of the ideal tree (real units). -/
noncomputable def cIdeal (T : IdealTree) (n : ℕ) (tg : Target) (z : History) : List ℝ :=
  (walk (idealArith T n) n tg z).centers n

/-- The stored standard deviation `σ̃_i = 2^64 / V` at traversal step `i`. -/
noncomputable def storedSigma (t : Storage.ExpandedKey) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ 64 / (t.leaves.getD (stepSlot t.n i) 0 : ℝ)

/-- The standardized residual `x_i = (z_i − c_i^fx)/σ̃_i` of Theorem `thm:online-majorant`. -/
noncomputable def stdResidual (S : Tables) (t : Storage.ExpandedKey) (tg : Target) (z : History)
    (i : ℕ) : ℝ :=
  ((z i : ℝ) - ((cFx S t tg z).getD i 0 : ℝ) / 2 ^ 64) / storedSigma t i

/-! ## The integer-part range check and the machine output -/

/-- The integer-part range check of a leaf (Rust `checked_integer`): `−32748 ≤ I ≤ 32746`. -/
def intRangeOk (I : ℤ) : Prop := -32748 ≤ I ∧ I ≤ 32746

instance (I : ℤ) : Decidable (intRangeOk I) := by unfold intRangeOk; infer_instance

/-- The integer the implementation writes at a leaf with fixed-point center `c` and virtual
integer `z = ⌊c/2^64⌋ + x`: `z` itself, or the offset `x` when the range check fails (masked). -/
def machineZ (c z : ℤ) : ℤ := if intRangeOk (c / 2 ^ 64) then z else z - c / 2 ^ 64

/-! ## The traversal driven by a leaf oracle -/

/-- Answer of a leaf oracle: an integer and the next state, a stop (the call ends), or no verdict
(the SamplerZAC oracle never gets stuck on a long enough stream, `Math.DirectCandidate`). -/
inductive Draw (σ : Type) where
  | ok (z : ℤ) (s : σ)
  | stop
  | stuck

/-- Result of a driven traversal: output, the drawn integers in traversal order, final state. -/
inductive Driven (σ β : Type) where
  | ok (out : β) (zs : List ℤ) (s : σ)
  | stop
  | stuck

/-- The subtree traversal where leaf integers come from `draw state slot center`. -/
def driveTree {α σ : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (draw : σ → ℕ → α → Draw σ) : ℕ → ℕ → ℕ → WalkPoly α → σ → Driven σ (SubOut α)
  | 0, _, p, t, s =>
    let j := leafCoord n p
    let slot := if tree then n / 2 + p else p
    let c0 := A.center (t 0) (res j)
    let c1 := A.center (t 1) (res (j + n / 2))
    match draw s slot c0 with
    | .stop => .stop
    | .stuck => .stuck
    | .ok z0 s1 =>
      match draw s1 slot c1 with
      | .stop => .stop
      | .stuck => .stuck
      | .ok z1 s2 =>
        let r0 := A.ret c0 z0
        let r1 := A.ret c1 z1
        .ok { visits := [⟨j, slot, c0⟩, ⟨j + n / 2, slot, c1⟩]
              ret := fun i => if i = 0 then r0 else r1
              temps := [c0, c1, r0, r1] } [z0, z1] s2
  | k + 1, d, p, t, s =>
    let m := 2 ^ (k + 2)
    let st := A.split m t
    match driveTree A n tree res draw k (d + 1) (2 * p + 1) st.2 s with
    | .stop => .stop
    | .stuck => .stuck
    | .ok R zR s1 =>
      let ps := if tree then 2 ^ d - 1 - p else p
      let corr := A.correct m d ps R.ret
      let tL : WalkPoly α := fun i => if tree then A.sub (st.1 i) (corr i) else A.add (st.1 i) (corr i)
      match driveTree A n tree res draw k (d + 1) (2 * p) tL s1 with
      | .stop => .stop
      | .stuck => .stuck
      | .ok L zL s2 =>
        let rL : WalkPoly α := fun i => if tree then A.add (L.ret i) (corr i) else A.sub (L.ret i) (corr i)
        .ok { visits := R.visits ++ L.visits
              ret := A.merge m rL R.ret
              temps := A.splitT m t ++ R.temps ++ A.correctT m d ps R.ret ++
                (List.range (2 ^ (k + 1))).map tL ++ L.temps ++
                (List.range (2 ^ (k + 1))).map rL ++ A.mergeT m rL R.ret } (zR ++ zL) s2

/-- The whole traversal driven by a leaf oracle (Algorithm `alg:sign`, the `Traverse` step). -/
def drive {α σ : Type} (A : Arith α) (n : ℕ) (tg : Target) (draw : σ → ℕ → α → Draw σ) (s : σ) :
    Driven σ (WalkOut α) :=
  match driveTree A n true tg.a1 draw (leafLevel n) 0 0 (fun _ => A.zero) s with
  | .stop => .stop
  | .stuck => .stuck
  | .ok R zR s1 =>
    let tL := A.rootMul R.ret
    match driveTree A n false tg.a0 draw (leafLevel n) 0 0 tL s1 with
    | .stop => .stop
    | .stuck => .stuck
    | .ok L zL s2 => .ok { right := R, leftIn := tL, left := L } (zR ++ zL) s2

end FalconQ64.Spec.Walk
