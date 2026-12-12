/-
The words of the expansion tree as one Spec function `buildLayout`, in breadth-first order.

Paper: `implementation.tex` Algorithm `alg:expand` (`Visit`: `ln:ratio`, the child step after it,
`ln:store`, `ln:leaf`); preparation.tex §"Roundoff in the two child diagonals" and §`sec:expansion-word-ranges`; primitive.tex §`app:expanded-key-layout`.
Rust: `preparation/strict_tree.rs`: `build` (admission check of the diagonal words, then the
tree), `descend` (the node `(depth, path)`: its node words at slot
`depth * quarter + path * half + j` with phase `PHASE[half + j]`, the arithmetic children `left[j]`
and the harmonic children `right[j]`, then the recursive calls on `left` (path `2 path`) and
`right` (path `2 path + 1`)), `rounded_leaf_isigmas` (direct word at leaf `path`, mirror word at
leaf `n - 1 - path`); `scalar.rs` (`Degree::isigma_scale`). The byte writes `put_word` are not
modelled here (`Spec.Storage`'s `nodeCell`, `leafCell`; `Refine.Tree`).

The code visits the tree depth first (as the C `q64_descend`); the model computes the same words
level by level: `levelPass` is depth `d` for all `2^d` paths at once, `levels` runs the depths and
concatenates their node words, so slot `d (n/4) + p w + j` of the model is the word that
`descend` writes for node `(d, p)` (`Refine.Tree.descend_spec`).

Model: the work words of a depth are a list (`2^d` blocks of `2w` words, block `p` = the
diagonal words of node `(d, p)`); `levels` returns the last such list and all node words (u128
two's complement words) in slot order; `workAt` gives the list at depth `d`.
Nothing here imports the extracted code or Math.
-/
import FalconQ64.Spec.Spectrum
import FalconQ64.Spec.TreeNode
import FalconQ64.Spec.InvSqrt
import FalconQ64.Spec.Degree

namespace FalconQ64.Spec.Tree

open FalconQ64.Spec

/-- `Degree::isigma_scale` (scalar.rs): the scale word `w_s` (preparation.tex §`sec:expansion-word-ranges`). -/
def isigmaScale : Degree → ℕ
  | .n512 => 111301560193809557
  | .n1024 => 109548670169493017

/-- `build`: `let degree = if n == 512 { Degree::N512 } else { Degree::N1024 };`. -/
def treeDegree (n : ℕ) : Degree := if n = 512 then .n512 else .n1024

/-- The admission loop of `build` for a diagonal word: `x = diag[j] as u128`,
`bad |= (x <= DIAGONAL_MIN) | (x >= DIAGONAL_MAX)`. Returns the model's work word and the flag. When the
flag is raised, `build` returns 1 before visiting the tree, so the model's word there (`q 2^64`,
a placeholder in the admitted range) is never used; on admitted words it is `x`. -/
def admit (d : ℤ) : ℕ × Bool :=
  let x := asUnsigned 128 d
  let invalid := decide (x ≤ Spectrum.diagonalMin) || decide (x ≥ Spectrum.diagonalMax)
  (InvSqrt.select x Spectrum.safeDiagonal (InvSqrt.selectionMask invalid), invalid)

/-- Depth `d` of the tree for all `P = 2^d` nodes at once, `w = half` words per child (the frequency
loop of `descend` for every path), reading the work words `cur` (`2 P w` words, block `path` =
the `vals` of node `(d, path)`). Returns the next work words (block `path` holds the `w`
arithmetic children `left`, then the `w` harmonic children `right`, which are the `vals` of
the nodes `(d + 1, 2 path)` and `(d + 1, 2 path + 1)`) and the node words of the depth in slot
order (`path w + j`). `c` is the format parameter of `rounded_pair` (1 in the code). -/
def levelPass (phase : ℕ → ℤ) (c w P : ℕ) (cur : List ℕ) : List ℕ × List ℕ :=
  let pair := fun path j =>
    TreeNode.roundedPair (cur.getD (2 * path * w + 2 * j) 0) (cur.getD (2 * path * w + 2 * j + 1) 0)
      (phase (w + j)) c
  ((List.range P).flatMap fun path =>
      (List.range w).map (fun j => (pair path j).1) ++ (List.range w).map (fun j => (pair path j).2.1),
    (List.range P).flatMap fun path => (List.range w).map fun j => (pair path j).2.2)

/-- All depths: `w` halves and the number of paths doubles from one depth to the next, and the node
words of successive depths are concatenated (`quarter` words per depth). Returns the last work
words (the leaf diagonals, indexed by `path`) and all node words in slot order. -/
def levels (phase : ℕ → ℤ) (c w P : ℕ) (cur : List ℕ) : List ℕ × List ℕ :=
  if _hw : w = 0 then (cur, [])
  else
    let r := levelPass phase c w P cur
    let s := levels phase c (w / 2) (2 * P) r.1
    (s.1, r.2 ++ s.2)
termination_by w
decreasing_by omega

/-- The work words at depth `d`, for `N` root entries (depth `d` has `2^d` nodes with
`N / 2^d` words each). -/
def workAt (phase : ℕ → ℤ) (c N : ℕ) (cur : List ℕ) : ℕ → List ℕ
  | 0 => cur
  | d + 1 => (levelPass phase c (N / 2 ^ (d + 1)) (2 ^ d) (workAt phase c N cur d)).1

/-- The leaves (`descend` at `vals.len() == 1`): `rounded_leaf_isigmas` of the leaf diagonal of
path `path < n / 2` writes `direct` at leaf slot `path` and `mirror` at slot `n - 1 - path`.
Returns the `n` leaf words in slot order. -/
def leafWords (d : Degree) (n : ℕ) (fin : List ℕ) : List ℕ :=
  (List.range n).map fun i =>
    if i < n / 2 then
      (InvSqrt.roundedLeafIsigmas (fin.getD i 0) (isigmaScale d) (isigmaBounds d).1
        (isigmaBounds d).2).1
    else
      (InvSqrt.roundedLeafIsigmas (fin.getD (n - 1 - i) 0) (isigmaScale d) (isigmaBounds d).1
        (isigmaBounds d).2).2

/-- Result of the tree pass: the returned flag (`bad != 0`), the `n` leaf words (slot order)
and the `(log₂ n − 1) n / 4` node words as `u128` two's-complement words (slot order). -/
structure TreeOut where
  bad : Bool
  leaves : List ℕ
  nodes : List ℕ

/-- `build(diag, leaves, nodes)` as values: the returned flag and the leaf and node words (the
byte writes `put_word` are in `Refine.Tree`). The code has `compact = true` (format parameter 1
of `rounded_pair`). -/
def buildLayout (phase : ℕ → ℤ) (compact : Bool) (diag : List ℤ) : TreeOut :=
  let half := diag.length
  let n := 2 * half
  let quarter := half / 2
  let c := if compact then 1 else 0
  let adm := diag.map admit
  let lv := levels phase c quarter 1 (adm.map (·.1))
  { bad := adm.any (·.2), leaves := leafWords (treeDegree n) n lv.1, nodes := lv.2 }

end FalconQ64.Spec.Tree
