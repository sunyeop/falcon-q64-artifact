/-
The ideal tree, the error recursion down the
tree, the mirror leaves, the leaf standard deviations and the internal multipliers.

Paper:
* `preparation.tex` eq. `prep-recur`:
  `η_{m/2} ≤ η_m + (1+η_m)u + u/(2 d_{m/2}^-)`, with `d_m^- = 2q²/(m T_*)` from
  eq. `tree-diagonal-interval`; the root error `η_n` is `root_diagonal` of `Math/Spectrum.lean`
  (`preparation.tex` §`sec:root-evaluation`).
* `implementation.tex` §`sec:paired-tree` and Figure `fig:paired-split` (one traversal for both
  trees; the leaf `q²/D` of the second tree sits at slot `n − 1 − t`).
* `preparation.tex` §`sec:expansion-word-ranges`: clamping to `[8192, 18432]`, the `12u` allowance
  (`leaf_allowance`), `e_w = (1+12u)/√(1−η_2) − 1 + u/(2 v_min)`, `v_min = w_s q/(H√T_*)`,
  the scale ratio `σ̂_sig/σ_sig`, canonical relative standard-deviation bounds `2^-53.01` / `2^-51.86`;
  Theorem `thm:admission`: standard deviations in `[1.27, 1.821]`, relative error below
  `2^-52` / `2^-51`.
* Table `tab:prep-errors`, internal multiplier `2^-52.06` / `2^-50.89`; `T/H < 1 − 2u`, projection
  factor of magnitude below one (§`sec:expansion-word-ranges`).
  Error terms of one node: input perturbation `η/(1−η)` (ratio `(x−y)/(x+y)` of perturbed
  inputs), quotient `< 2u` (Proposition `prop:newton-work`), projection word `|κ̂ − κ| ≤ 3u/4`
  (`primitive.tex` §`app:expansion-constants`, `Cert/Projection.lean`), final rounding half a
  cell (`u` compact, `u/2` full).
Python: `checks/kernels/rounded_transfer.py::rounded_geometry`
(the same recursion; its "complex_error" per level and "width_relative").

Definitions used by `Math/Theorem1.lean`: `idealLevel`, `idealLeaf`, `idealCoeff`, `sigmaSig`,
`idealLeafSigma`, `nodeErrBound`, `sigmaErrBound`, `nodeScale`. The predicates `PhaseBounded` /
`PhaseClose` of `Math/Theorem1.lean` appear here as explicit hypotheses of the same form.

Hypotheses on the root, explicit: `N = 2^L` ideal diagonals `a i > 0` with
`Σ_{i<N} a i ≤ N T_*` and `Σ_{i<N} q²/a i ≤ N T_*` (`Smean_le`, `rootMean_recip_le` via
`slotDiag_sum`), and root words `X_i` admitted with `|X_i/H − a_i| ≤ e₀ a_i`,
`e₀ ≤ etaRootBound n` (`root_diagonal` gives `e₀ = eta n`; the numeric fact
`eta n ≤ etaRootBound n` is `Math.Spectrum.eta_le_etaRootBound`, from math_transfer.py's value
rounded up).
Proofs: helper lemmas `te_*` (level recursion, block invariant of the ideal tree, one pair, one node,
clamps and roundings of the leaf words, the scale-ratio certificate from `Real.pi_gt_d20`, `pi_lt_d20`
and a series for `log 2`); numerical comparisons with printed powers of two
through `Cert.ExpPoly.le_two_rpow_of_nat` (`decide +kernel` on 100th powers).
-/
import FalconQ64.Spec.Tree
import FalconQ64.Spec.Storage
import FalconQ64.Math.Storage
import FalconQ64.Math.TreeNode
import FalconQ64.Math.TreeLayout
import FalconQ64.Math.FullExpansionEndpoints
import FalconQ64.Math.SpectralInvariant
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import FalconQ64.Cert.ExpPoly
import FalconQ64.Math.InvSqrtStep
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace FalconQ64.Math

open FalconQ64.Spec FalconQ64.Spec.Tree FalconQ64.Spec.TreeNode FalconQ64.Spec.Storage

/-! ### The ideal tree (exact arithmetic) in the code's index layout -/

/-- Level `d` of the ideal paired traversal of the root diagonal `a` (`N = n/2` entries, slot
order). Level `d + 1` is produced from level `d` with `width w = N / 2^(d+1)`: block `s` of
`2w` entries holds the `w` arithmetic children `(x+y)/2`, then the `w` harmonic children
`2xy/(x+y)` of the adjacent pairs of the same block of level `d` (as `Spec.Tree.buildLayout`). -/
noncomputable def idealLevel (a : ℕ → ℝ) (N : ℕ) : ℕ → ℕ → ℝ
  | 0, i => a i
  | d + 1, i =>
    let w := N / 2 ^ (d + 1)
    let s := i / (2 * w) * (2 * w)
    let e := i % (2 * w)
    if e < w then
      (idealLevel a N d (s + 2 * e) + idealLevel a N d (s + 2 * e + 1)) / 2
    else
      2 * idealLevel a N d (s + 2 * (e - w)) * idealLevel a N d (s + 2 * (e - w) + 1) /
        (idealLevel a N d (s + 2 * (e - w)) + idealLevel a N d (s + 2 * (e - w) + 1))

/-- Ideal leaf diagonal at path position `p` (after `log₂ N` levels). -/
noncomputable def idealLeaf (a : ℕ → ℝ) (N p : ℕ) : ℝ := idealLevel a N (Nat.log2 N) p

/-- Ideal internal coefficient of node `(d, p, j)`: `r κ_{w+j}` with `r = (x−y)/(x+y)` for the
adjacent pair `(x, y)` of block `p` at level `d`, `w = N / 2^(d+1)` (Algorithm `alg:expand`, line `ln:store`:
`sgn(x−y)|r|κ`; Rust reads `PHASE[width + j]`). -/
noncomputable def idealCoeff (kappa : ℕ → ℝ) (a : ℕ → ℝ) (N d p j : ℕ) : ℝ :=
  let w := N / 2 ^ (d + 1)
  let x := idealLevel a N d (2 * p * w + 2 * j)
  let y := idealLevel a N d (2 * p * w + 2 * j + 1)
  (x - y) / (x + y) * kappa (w + j)

/-- Falcon's signature standard deviation `σ_sig = 1.17 √q √(ln(4n(1 + √((n/4) 2^64))) / (2π²))`
(`construction.tex`). -/
noncomputable def sigmaSig (n : ℕ) : ℝ :=
  117 / 100 * Real.sqrt 12289 *
    Real.sqrt (Real.log (4 * n * (1 + Real.sqrt ((n : ℝ) / 4 * 2 ^ 64))) / (2 * Real.pi ^ 2))

/-- Ideal Gaussian standard deviation at leaf slot `i < n`: `σ_sig/√D` at slot `p < N` and
`σ_sig/√(q²/D) = σ_sig √D / q` at slot `n − 1 − p` (Algorithm `alg:expand`, line `ln:leaf`). -/
noncomputable def idealLeafSigma (a : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if i < n / 2 then sigmaSig n / Real.sqrt (idealLeaf a (n / 2) i)
  else sigmaSig n * Real.sqrt (idealLeaf a (n / 2) (n - 1 - i)) / 12289

/-- Table `tab:prep-errors`, internal multiplier: `2^-52.04` (n = 512), `2^-50.88` (n = 1024). -/
noncomputable def nodeErrBound (n : ℕ) : ℝ :=
  if n = 512 then (2 : ℝ) ^ (-(5204 : ℝ) / 100) else (2 : ℝ) ^ (-(5088 : ℝ) / 100)

/-- Theorem `thm:admission`, relative standard-deviation error: `2^-52` (n = 512), `2^-51` (n = 1024). -/
noncomputable def sigmaErrBound (n : ℕ) : ℝ :=
  if n = 512 then (2 : ℝ) ^ (-(52 : ℝ)) else (2 : ℝ) ^ (-(51 : ℝ))

/-- Scale of a stored internal integer: 63 fractional bits (compact), 64 (full). -/
noncomputable def nodeScale (compact : Bool) : ℝ := if compact then 2 ^ 63 else 2 ^ 64

/-! ### Constants of the error analysis -/

/-- eq. `prep-recur` in level form: level `d+1` entries belong to nodes with `k = N/2^(d+1)`
entries (degree `2k`), whose ideal lower bound is `d^- = 2q²/(2k T_*) = q²/(k T_*)`. -/
noncomputable def etaLevel (N : ℕ) (e0 : ℝ) : ℕ → ℝ
  | 0 => e0
  | d + 1 => etaLevel N e0 d + (1 + etaLevel N e0 d) * (13 / 2 * uT) +
      uT / (2 * (12289 ^ 2 / ((N / 2 ^ (d + 1) : ℕ) * 16823)))

/-- Canonical relative standard-deviation bound (§`sec:expansion-word-ranges`): `2^-53.01` (n = 512), `2^-51.86` (n = 1024). -/
noncomputable def sigmaCanonBound (n : ℕ) : ℝ :=
  if n = 512 then (2 : ℝ) ^ (-(5301 : ℝ) / 100) else (2 : ℝ) ^ (-(5186 : ℝ) / 100)

/-- `v_min = w_s q/(H √T_*)` (§`sec:expansion-word-ranges`). -/
noncomputable def vMin (n : ℕ) : ℝ :=
  (isigmaScale (treeDegree n) : ℝ) * 12289 / (2 ^ 64 * Real.sqrt 16823)

/-- `e_w(η) = (1+12u)/√(1−η) − 1 + u/(2 v_min)` (§`sec:expansion-word-ranges`), the relative error of a stored inverse
isigma word against `w_s √D` (direct) or `w_s q/√D` (mirror). -/
noncomputable def isigmaErr (n : ℕ) (η : ℝ) : ℝ :=
  (1 + 12 * uT) / Real.sqrt (1 - η) - 1 + uT / (2 * vMin n)

/-- Tolerance for the scale ratio `σ̂_sig/σ_sig − 1`, `σ̂_sig = H/w_s` (§`sec:expansion-word-ranges`): `1.8·10^-18` (n = 512),
`3.0·10^-18` (n = 1024) (Python: `1.7145·10^-18`, `−2.5796·10^-18`). The canonical standard-deviation bounds
leave only about `5·10^-20` (n = 512) and `2·10^-19` (n = 1024) of room above these. -/
noncomputable def scaleTol (n : ℕ) : ℝ := if n = 512 then 18 / 10 ^ 19 else 30 / 10 ^ 19

/-! ### Helper lemmas: the level recursion grows linearly -/

theorem te_uT_pos : 0 < uT := by unfold uT; positivity

/-- The rounding term of one level is at most `u/70` (`k ≤ 256` entries per node). -/
theorem te_eta_term_le (N d : ℕ) (hN : N ≤ 512) :
    uT / (2 * (12289 ^ 2 / ((N / 2 ^ (d + 1) : ℕ) * 16823))) ≤ uT / 70 := by
  have hk : (N / 2 ^ (d + 1) : ℕ) ≤ 256 := by
    have : N / 2 ^ (d + 1) ≤ N / 2 := Nat.div_le_div_left (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
    omega
  have hu := te_uT_pos
  rcases Nat.eq_zero_or_pos (N / 2 ^ (d + 1)) with h0 | h0
  · rw [h0]; simp; positivity
  · have hk' : ((N / 2 ^ (d + 1) : ℕ) : ℝ) ≤ 256 := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < ((N / 2 ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast h0
    have h70 : (70 : ℝ) ≤ 2 * (12289 ^ 2 / (((N / 2 ^ (d + 1) : ℕ) : ℝ) * 16823)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    exact div_le_div_of_nonneg_left hu.le (by norm_num) h70

/-- `etaLevel` stays below `e₀ + d·(6.515 u)` (for `N ≤ 512`, `d ≤ 10`, `e₀ ≤ 2^-50`). -/
theorem te_etaLevel_le (N : ℕ) (hN : N ≤ 512) (e0 : ℝ) (he0 : 0 ≤ e0) (he1 : e0 ≤ 1 / 2 ^ 50)
    (d : ℕ) (hd : d ≤ 10) :
    0 ≤ etaLevel N e0 d ∧ etaLevel N e0 d ≤ e0 + d * (1303 / 200 * uT) := by
  have hu := te_uT_pos
  induction d with
  | zero => simp [etaLevel, he0]
  | succ d ih =>
    obtain ⟨h0, h1⟩ := ih (by omega)
    have ht := te_eta_term_le N d hN
    have ht0 : 0 ≤ uT / (2 * (12289 ^ 2 / ((N / 2 ^ (d + 1) : ℕ) * 16823))) := by positivity
    have hsmall : etaLevel N e0 d ≤ 1 / 2 ^ 49 := by
      have : (d : ℝ) ≤ 10 := by exact_mod_cast (show d ≤ 10 by omega)
      have : e0 + d * (1303 / 200 * uT) ≤ 1 / 2 ^ 49 := by
        unfold uT at *; nlinarith
      linarith
    have hstep : etaLevel N e0 (d + 1) = etaLevel N e0 d + (1 + etaLevel N e0 d) * (13 / 2 * uT) +
        uT / (2 * (12289 ^ 2 / ((N / 2 ^ (d + 1) : ℕ) * 16823))) := rfl
    rw [hstep]
    push_cast
    constructor
    · positivity
    · have : (1 + etaLevel N e0 d) * (13 / 2 * uT) ≤ (1 + 1 / 2 ^ 49) * (13 / 2 * uT) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      have : (1 + 1 / 2 ^ 49 : ℝ) * (13 / 2 * uT) + uT / 70 ≤ 1303 / 200 * uT := by
        have : (1 + 1 / 2 ^ 49 : ℝ) * (13 / 2) + 1 / 70 ≤ 1303 / 200 := by norm_num
        nlinarith
      nlinarith

/-! ### Helper lemmas for one pair -/

theorem te_harm_mono (a b a' b' : ℝ) (ha : 0 < a) (hb : 0 < b) (haa : a ≤ a') (hbb : b ≤ b') :
    2 * a * b / (a + b) ≤ 2 * a' * b' / (a' + b') := by
  have ha' : 0 < a' := lt_of_lt_of_le ha haa
  have hb' : 0 < b' := lt_of_lt_of_le hb hbb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha.le ha'.le) (sub_nonneg.2 hbb),
    mul_nonneg (mul_nonneg hb.le hb'.le) (sub_nonneg.2 haa)]

/-- The harmonic mean of inputs within relative error `η` is within `η` of the ideal one. -/
theorem te_harm_pert (x y X Y η : ℝ) (hx : 0 < x) (hy : 0 < y) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hX : |X - x| ≤ η * x) (hY : |Y - y| ≤ η * y) :
    |2 * X * Y / (X + Y) - 2 * x * y / (x + y)| ≤ η * (2 * x * y / (x + y)) := by
  rw [abs_le] at hX hY
  have hlo := te_harm_mono ((1 - η) * x) ((1 - η) * y) X Y (by nlinarith) (by nlinarith)
    (by linarith) (by linarith)
  have hhi := te_harm_mono X Y ((1 + η) * x) ((1 + η) * y) (by nlinarith) (by nlinarith)
    (by linarith) (by linarith)
  have e1 : 2 * ((1 - η) * x) * ((1 - η) * y) / ((1 - η) * x + (1 - η) * y) =
      (1 - η) * (2 * x * y / (x + y)) := by
    have : (1 - η) ≠ 0 := by linarith
    field_simp
  have e2 : 2 * ((1 + η) * x) * ((1 + η) * y) / ((1 + η) * x + (1 + η) * y) =
      (1 + η) * (2 * x * y / (x + y)) := by
    have : (1 + η) ≠ 0 := by linarith
    field_simp
  rw [e1] at hlo; rw [e2] at hhi
  rw [abs_le]; constructor <;> nlinarith

/-! ### Helper lemmas for the ideal tree -/

theorem te_idealLevel_arith (a : ℕ → ℝ) (N d t j : ℕ) (hw : 0 < N / 2 ^ (d + 1))
    (hj : j < N / 2 ^ (d + 1)) :
    idealLevel a N (d + 1) (t * (2 * (N / 2 ^ (d + 1))) + j) =
      (idealLevel a N d (t * (2 * (N / 2 ^ (d + 1))) + 2 * j) +
        idealLevel a N d (t * (2 * (N / 2 ^ (d + 1))) + 2 * j + 1)) / 2 := by
  set w := N / 2 ^ (d + 1)
  have h1 : (t * (2 * w) + j) / (2 * w) = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (t * (2 * w) + j) % (2 * w) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  show (let w := N / 2 ^ (d + 1); let s := (t * (2 * w) + j) / (2 * w) * (2 * w);
    let e := (t * (2 * w) + j) % (2 * w);
    if e < w then (idealLevel a N d (s + 2 * e) + idealLevel a N d (s + 2 * e + 1)) / 2
    else 2 * idealLevel a N d (s + 2 * (e - w)) * idealLevel a N d (s + 2 * (e - w) + 1) /
      (idealLevel a N d (s + 2 * (e - w)) + idealLevel a N d (s + 2 * (e - w) + 1))) = _
  simp only []
  rw [h1, h2, ite_eq_left hj]

theorem te_idealLevel_harm (a : ℕ → ℝ) (N d t j : ℕ) (hw : 0 < N / 2 ^ (d + 1))
    (hj : j < N / 2 ^ (d + 1)) :
    idealLevel a N (d + 1) (t * (2 * (N / 2 ^ (d + 1))) + (N / 2 ^ (d + 1)) + j) =
      2 * idealLevel a N d (t * (2 * (N / 2 ^ (d + 1))) + 2 * j) *
          idealLevel a N d (t * (2 * (N / 2 ^ (d + 1))) + 2 * j + 1) /
        (idealLevel a N d (t * (2 * (N / 2 ^ (d + 1))) + 2 * j) +
          idealLevel a N d (t * (2 * (N / 2 ^ (d + 1))) + 2 * j + 1)) := by
  set w := N / 2 ^ (d + 1)
  have h1 : (t * (2 * w) + w + j) / (2 * w) = t := by
    rw [add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      zero_add]
  have h2 : (t * (2 * w) + w + j) % (2 * w) = w + j := by
    rw [add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  show (let w := N / 2 ^ (d + 1); let s := (t * (2 * w) + w + j) / (2 * w) * (2 * w);
    let e := (t * (2 * w) + w + j) % (2 * w);
    if e < w then (idealLevel a N d (s + 2 * e) + idealLevel a N d (s + 2 * e + 1)) / 2
    else 2 * idealLevel a N d (s + 2 * (e - w)) * idealLevel a N d (s + 2 * (e - w) + 1) /
      (idealLevel a N d (s + 2 * (e - w)) + idealLevel a N d (s + 2 * (e - w) + 1))) = _
  simp only []
  rw [h1, h2, ite_eq_right (by omega), show w + j - w = j by omega]

/-- The block invariant: at level `d` every block of `k = 2^L/2^d` entries is positive with both
sums at most `k T_*` (the two-sided bound of `Math/SpectralInvariant.lean` on each node). -/
theorem te_block_inv (a : ℕ → ℝ) (L : ℕ) (ha : ∀ i < 2 ^ L, 0 < a i)
    (hS : ∑ i ∈ Finset.range (2 ^ L), a i ≤ 2 ^ L * 16823)
    (hT : ∑ i ∈ Finset.range (2 ^ L), (12289 : ℝ) ^ 2 / a i ≤ 2 ^ L * 16823)
    (d : ℕ) (hd : d ≤ L) (t : ℕ) (ht : t < 2 ^ d) :
    (∀ j < 2 ^ L / 2 ^ d, 0 < idealLevel a (2 ^ L) d (t * (2 ^ L / 2 ^ d) + j)) ∧
      ∑ j ∈ Finset.range (2 ^ L / 2 ^ d), idealLevel a (2 ^ L) d (t * (2 ^ L / 2 ^ d) + j) ≤
        ((2 ^ L / 2 ^ d : ℕ) : ℝ) * 16823 ∧
      ∑ j ∈ Finset.range (2 ^ L / 2 ^ d), (12289 : ℝ) ^ 2 / idealLevel a (2 ^ L) d (t * (2 ^ L / 2 ^ d) + j) ≤
        ((2 ^ L / 2 ^ d : ℕ) : ℝ) * 16823 := by
  induction d generalizing t with
  | zero =>
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    simp only [pow_zero, Nat.div_one, zero_mul, zero_add]
    refine ⟨fun j hj => ha j hj, ?_, ?_⟩
    · push_cast; exact hS
    · push_cast; exact hT
  | succ d ih =>
    have hdL : d < L := by omega
    set w := 2 ^ L / 2 ^ (d + 1) with hwdef
    have hw : 0 < w := by rw [hwdef, tl_pow_div L (d + 1) (by omega)]; positivity
    have hk : 2 ^ L / 2 ^ d = 2 * w := by
      rw [hwdef, tl_pow_div L d (by omega), tl_pow_div L (d + 1) (by omega), ← pow_succ']
      congr 1; omega
    obtain ⟨p0, s0, r0⟩ := ih (by omega) (t / 2) (by
      have : t < 2 * 2 ^ d := by rw [← pow_succ']; exact ht
      omega)
    rw [hk] at p0 s0 r0
    set T := t / 2
    set A := fun j => idealLevel a (2 ^ L) d (T * (2 * w) + j) with hA
    have hApos : ∀ j < 2 * w, 0 < A j := fun j hj => p0 j hj
    have hsum2 : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (2 * w), f j =
        ∑ j ∈ Finset.range w, (f (2 * j) + f (2 * j + 1)) := fun f => si_sum_range_pairs f w
    have hT2 : t = 2 * T + t % 2 := by omega
    -- the level-(d+1) block `t` is the arithmetic (t even) or harmonic (t odd) half of block `T`
    have hidx : ∀ j < w, t * w + j = T * (2 * w) + (t % 2) * w + j := by
      intro j _; conv_lhs => rw [hT2]
      ring
    have hpos2 : ∀ j < w, 0 < A (2 * j) ∧ 0 < A (2 * j + 1) := fun j hj =>
      ⟨hApos _ (by omega), hApos _ (by omega)⟩
    rcases Nat.mod_two_eq_zero_or_one t with hp | hp
    · -- arithmetic half
      have hval : ∀ j < w, idealLevel a (2 ^ L) (d + 1) (t * w + j) = (A (2 * j) + A (2 * j + 1)) / 2 :=
        fun j hj => by rw [hidx j hj, hp, zero_mul, add_zero]; exact te_idealLevel_arith a _ d T j hw hj
      refine ⟨fun j hj => ?_, ?_, ?_⟩
      · rw [hval j hj]; obtain ⟨h1, h2⟩ := hpos2 j hj; positivity
      · rw [Finset.sum_congr rfl (fun j hj => hval j (Finset.mem_range.1 hj)), ← Finset.sum_div,
          ← hsum2 A]
        push_cast at s0 ⊢; linarith
      · have e : ∀ j < w, (12289 : ℝ) ^ 2 / ((A (2 * j) + A (2 * j + 1)) / 2) =
            2 * (12289 ^ 2 / A (2 * j)) * (12289 ^ 2 / A (2 * j + 1)) /
              (12289 ^ 2 / A (2 * j) + 12289 ^ 2 / A (2 * j + 1)) := fun j hj => by
          obtain ⟨h1, h2⟩ := hpos2 j hj; field_simp; ring
        rw [Finset.sum_congr rfl (fun j hj => by rw [hval j (Finset.mem_range.1 hj), e j (Finset.mem_range.1 hj)])]
        have hle : ∑ j ∈ Finset.range w, 2 * (12289 ^ 2 / A (2 * j)) * (12289 ^ 2 / A (2 * j + 1)) /
            (12289 ^ 2 / A (2 * j) + 12289 ^ 2 / A (2 * j + 1)) ≤
            ∑ j ∈ Finset.range w, (12289 ^ 2 / A (2 * j) + 12289 ^ 2 / A (2 * j + 1)) / 2 :=
          Finset.sum_le_sum fun j hj => by
            obtain ⟨h1, h2⟩ := hpos2 j (Finset.mem_range.1 hj)
            exact harm_le_arith_nonneg _ _ (by positivity) (by positivity)
        rw [← Finset.sum_div, ← hsum2 (fun j => (12289 : ℝ) ^ 2 / A j)] at hle
        push_cast at r0 ⊢; linarith
    · -- harmonic half
      have hval : ∀ j < w, idealLevel a (2 ^ L) (d + 1) (t * w + j) =
          2 * A (2 * j) * A (2 * j + 1) / (A (2 * j) + A (2 * j + 1)) :=
        fun j hj => by rw [hidx j hj, hp, one_mul]; exact te_idealLevel_harm a _ d T j hw hj
      refine ⟨fun j hj => ?_, ?_, ?_⟩
      · rw [hval j hj]; obtain ⟨h1, h2⟩ := hpos2 j hj; positivity
      · rw [Finset.sum_congr rfl (fun j hj => hval j (Finset.mem_range.1 hj))]
        have hle : ∑ j ∈ Finset.range w, 2 * A (2 * j) * A (2 * j + 1) / (A (2 * j) + A (2 * j + 1)) ≤
            ∑ j ∈ Finset.range w, (A (2 * j) + A (2 * j + 1)) / 2 :=
          Finset.sum_le_sum fun j hj => by
            obtain ⟨h1, h2⟩ := hpos2 j (Finset.mem_range.1 hj)
            exact harm_le_arith _ _ h1 h2
        rw [← Finset.sum_div, ← hsum2 A] at hle
        push_cast at s0 ⊢; linarith
      · have e : ∀ j < w, (12289 : ℝ) ^ 2 / (2 * A (2 * j) * A (2 * j + 1) / (A (2 * j) + A (2 * j + 1))) =
            (12289 ^ 2 / A (2 * j) + 12289 ^ 2 / A (2 * j + 1)) / 2 := fun j hj => by
          obtain ⟨h1, h2⟩ := hpos2 j hj; field_simp; ring
        rw [Finset.sum_congr rfl (fun j hj => by rw [hval j (Finset.mem_range.1 hj), e j (Finset.mem_range.1 hj)]),
          ← Finset.sum_div, ← hsum2 (fun j => (12289 : ℝ) ^ 2 / A j)]
        push_cast at r0 ⊢; linarith

/-! ### The ideal tree satisfies the two-sided bound; the error recursion -/

/-- Entries of level `d` of the ideal tree lie in `[q²/(k T_*), k T_*]`, `k = N/2^d` entries per
node (eq. `tree-diagonal-interval` with `m = 2k`; from the block invariant of `idealLevel`). -/
theorem idealLevel_bounds (a : ℕ → ℝ) (L : ℕ) (ha : ∀ i < 2 ^ L, 0 < a i)
    (hS : ∑ i ∈ Finset.range (2 ^ L), a i ≤ 2 ^ L * 16823)
    (hT : ∑ i ∈ Finset.range (2 ^ L), (12289 : ℝ) ^ 2 / a i ≤ 2 ^ L * 16823)
    (d : ℕ) (hd : d ≤ L) (i : ℕ) (hi : i < 2 ^ L) :
    (12289 : ℝ) ^ 2 / ((2 ^ L / 2 ^ d : ℕ) * 16823) ≤ idealLevel a (2 ^ L) d i ∧
      idealLevel a (2 ^ L) d i ≤ (2 ^ L / 2 ^ d : ℕ) * 16823 := by
  set k := 2 ^ L / 2 ^ d with hkdef
  have hk : 0 < k := by rw [hkdef, tl_pow_div L d hd]; positivity
  have hkd : k * 2 ^ d = 2 ^ L := by
    rw [hkdef, tl_pow_div L d hd, ← pow_add]; congr 1; omega
  have ht : i / k < 2 ^ d := by rw [Nat.div_lt_iff_lt_mul hk, mul_comm, hkd]; exact hi
  have hiq : i = i / k * k + i % k := by rw [Nat.div_add_mod' i k]
  have hj : i % k < k := Nat.mod_lt _ hk
  obtain ⟨p, s, r⟩ := te_block_inv a L ha hS hT d hd (i / k) ht
  have hpos : 0 < idealLevel a (2 ^ L) d i := by rw [hiq]; exact p _ hj
  have h1 : idealLevel a (2 ^ L) d i ≤
      ∑ j ∈ Finset.range k, idealLevel a (2 ^ L) d (i / k * k + j) := by
    conv_lhs => rw [hiq]
    exact Finset.single_le_sum (f := fun j => idealLevel a (2 ^ L) d (i / k * k + j))
      (fun j hj => (p j (Finset.mem_range.1 hj)).le) (Finset.mem_range.2 hj)
  have h2 : (12289 : ℝ) ^ 2 / idealLevel a (2 ^ L) d i ≤
      ∑ j ∈ Finset.range k, (12289 : ℝ) ^ 2 / idealLevel a (2 ^ L) d (i / k * k + j) := by
    conv_lhs => rw [hiq]
    exact Finset.single_le_sum (f := fun j => (12289 : ℝ) ^ 2 / idealLevel a (2 ^ L) d (i / k * k + j))
      (fun j hj => by have := p j (Finset.mem_range.1 hj); positivity) (Finset.mem_range.2 hj)
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  constructor
  · have h3 := le_trans h2 r
    rw [div_le_iff₀ hpos] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith
  · exact le_trans h1 s

/-- One pair (eq. `prep-recur`): inputs within relative error `η` of ideal values give the left child
within `η` plus half a word and the right child within `η + (1+η)u` plus half a word
(monotone homogeneous means; `pair_left_error`, `pair_right_error_unrounded`). -/
theorem pair_child_error (X Y : ℕ) (hx1 : 16 * 2 ^ 64 < X) (hx2 : X < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < Y) (hy2 : Y < 2 ^ 88) (x y η : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hX : |(X : ℝ) / 2 ^ 64 - x| ≤ η * x) (hY : |(Y : ℝ) / 2 ^ 64 - y| ≤ η * y) :
    |(pairLeft X Y : ℝ) / 2 ^ 64 - (x + y) / 2| ≤ η * ((x + y) / 2) + uT / 2 ∧
      |(pairRight X Y : ℝ) / 2 ^ 64 - 2 * x * y / (x + y)| ≤
        (η + (1 + η) * (13 / 2 * uT)) * (2 * x * y / (x + y)) + uT / 2 := by
  have hu := te_uT_pos
  have hH : (0 : ℝ) < 2 ^ 64 := by positivity
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  constructor
  · obtain ⟨l1, l2⟩ := pair_left_error X Y
    have l1' : (0 : ℝ) ≤ ((X : ℝ) + Y) / 2 - (pairLeft X Y : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr l1; push_cast at this; exact this
    have l2' : ((X : ℝ) + Y) / 2 - (pairLeft X Y : ℝ) ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr l2; push_cast at this; exact this
    rw [abs_le] at hX hY
    rw [abs_le]
    have e : (pairLeft X Y : ℝ) / 2 ^ 64 =
        ((X : ℝ) / 2 ^ 64 + Y / 2 ^ 64) / 2 - (((X : ℝ) + Y) / 2 - pairLeft X Y) / 2 ^ 64 := by
      field_simp; ring
    have b1 : 0 ≤ (((X : ℝ) + Y) / 2 - pairLeft X Y) / 2 ^ 64 := div_nonneg l1' hH.le
    have b2 : (((X : ℝ) + Y) / 2 - pairLeft X Y) / 2 ^ 64 ≤ uT / 2 := by
      unfold uT; rw [div_le_iff₀ hH]; field_simp; linarith
    rw [e]; constructor <;> nlinarith
  · obtain hr := pair_right_error_unrounded X Y hx1 hx2 hy1 hy2
    have hR := pair_right_error X Y hx1 hx2 hy1 hy2
    have hR' : |(pairRight X Y : ℝ) - 2 * X * Y / ((X : ℝ) + Y)| <
        13 / 2 * (2 * X * Y / ((X : ℝ) + Y) / 2 ^ 64) + 1 / 2 := by
      have := (Rat.cast_lt (K := ℝ)).mpr hR; push_cast at this; exact this
    have hpert := te_harm_pert x y ((X : ℝ) / 2 ^ 64) ((Y : ℝ) / 2 ^ 64) η hx hy hη0 hη1 hX hY
    have eh : 2 * ((X : ℝ) / 2 ^ 64) * (Y / 2 ^ 64) / (X / 2 ^ 64 + Y / 2 ^ 64) =
        2 * X * Y / ((X : ℝ) + Y) / 2 ^ 64 := by field_simp
    rw [eh] at hpert
    set h := 2 * x * y / (x + y)
    set hR0 := 2 * (X : ℝ) * Y / ((X : ℝ) + Y) / 2 ^ 64
    have hh0 : 0 < h := by positivity
    have hstep : |(pairRight X Y : ℝ) / 2 ^ 64 - hR0| ≤ hR0 * (13 / 2 * uT) + uT / 2 := by
      have e : (pairRight X Y : ℝ) / 2 ^ 64 - hR0 =
          ((pairRight X Y : ℝ) - 2 * X * Y / ((X : ℝ) + Y)) / 2 ^ 64 := by
        simp only [hR0]; ring
      rw [e, abs_div, abs_of_pos hH, div_le_iff₀ hH]
      have : (hR0 * (13 / 2 * uT) + uT / 2) * 2 ^ 64 =
          13 / 2 * (2 * X * Y / ((X : ℝ) + Y) / 2 ^ 64) + 1 / 2 := by
        simp only [hR0]; unfold uT; field_simp
      rw [this]; exact hR'.le
    have hR0le : hR0 ≤ (1 + η) * h := by
      have := (abs_le.1 hpert).2; linarith
    calc |(pairRight X Y : ℝ) / 2 ^ 64 - h| ≤ |(pairRight X Y : ℝ) / 2 ^ 64 - hR0| + |hR0 - h| :=
          abs_sub_le _ _ _
      _ ≤ (hR0 * (13 / 2 * uT) + uT / 2) + η * h := add_le_add hstep hpert
      _ ≤ ((1 + η) * h * (13 / 2 * uT) + uT / 2) + η * h := by
          have := mul_le_mul_of_nonneg_right hR0le (by positivity : (0 : ℝ) ≤ 13 / 2 * uT)
          linarith
      _ = (η + (1 + η) * (13 / 2 * uT)) * h + uT / 2 := by ring

/-- Eq. `prep-recur` over the whole tree: every work word of level `d` has relative error at
most `etaLevel N e₀ d` against the ideal tree. -/
theorem tree_error (phase : ℕ → ℤ) (c L : ℕ) (hL1 : 1 ≤ L) (hL9 : L ≤ 9) (a : ℕ → ℝ)
    (ha : ∀ i < 2 ^ L, 0 < a i)
    (hS : ∑ i ∈ Finset.range (2 ^ L), a i ≤ 2 ^ L * 16823)
    (hT : ∑ i ∈ Finset.range (2 ^ L), (12289 : ℝ) ^ 2 / a i ≤ 2 ^ L * 16823)
    (cur : List ℕ) (hlen : cur.length = 2 ^ L) (hadm : ∀ x ∈ cur, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88)
    (e0 : ℝ) (he0 : 0 ≤ e0) (he1 : e0 ≤ 1 / 2 ^ 50)
    (hroot : ∀ i < 2 ^ L, |(cur.getD i 0 : ℝ) / 2 ^ 64 - a i| ≤ e0 * a i)
    (d : ℕ) (hd : d ≤ L) (i : ℕ) (hi : i < 2 ^ L) :
    |((workAt phase c (2 ^ L) cur d).getD i 0 : ℝ) / 2 ^ 64 - idealLevel a (2 ^ L) d i| ≤
      etaLevel (2 ^ L) e0 d * idealLevel a (2 ^ L) d i := by
  have hu := te_uT_pos
  have hN : 2 ^ L ≤ 512 := by
    calc 2 ^ L ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hL9
      _ = 512 := by norm_num
  induction d generalizing i with
  | zero => exact hroot i hi
  | succ d ih =>
    have hdL : d < L := by omega
    set η := etaLevel (2 ^ L) e0 d with hηdef
    obtain ⟨hη0, hηb⟩ := te_etaLevel_le (2 ^ L) hN e0 he0 he1 d (by omega)
    have hη1 : η ≤ 1 / 2 := by
      have : (d : ℝ) ≤ 10 := by exact_mod_cast (show d ≤ 10 by omega)
      have : e0 + d * (1303 / 200 * uT) ≤ 1 / 2 := by unfold uT at *; nlinarith
      linarith
    obtain ⟨_, hadmW⟩ := workAt_admitted phase c L cur hlen hadm d (by omega)
    have hlenW := workAt_length phase c L cur hlen d (by omega)
    set W := workAt phase c (2 ^ L) cur d
    have hgetW : ∀ k < 2 ^ L, 16 * 2 ^ 64 < W.getD k 0 ∧ W.getD k 0 < 2 ^ 88 := fun k hk => by
      apply hadmW; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    set w := 2 ^ L / 2 ^ (d + 1) with hwdef
    have hw : 0 < w := by rw [hwdef, tl_pow_div L (d + 1) (by omega)]; positivity
    have hstep : etaLevel (2 ^ L) e0 (d + 1) = η + (1 + η) * (13 / 2 * uT) +
        uT / (2 * (12289 ^ 2 / ((2 ^ L / 2 ^ (d + 1) : ℕ) * 16823))) := rfl
    have hI : idealLevel a (2 ^ L) (d + 1) i =
        if i % (2 * w) < w then
          (idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w))) +
            idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w)) + 1)) / 2
        else
          2 * idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w)) *
              idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w) + 1) /
            (idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w)) +
              idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w) + 1)) := rfl
    have hW := workAt_succ_getD phase c L d cur hdL i hi
    simp only [] at hW
    rw [← hwdef] at hW
    -- lower bound of the child and the rounding term
    obtain ⟨hlow, _⟩ := idealLevel_bounds a L ha hS hT (d + 1) (by omega) i hi
    set Dm := (12289 : ℝ) ^ 2 / ((2 ^ L / 2 ^ (d + 1) : ℕ) * 16823)
    have hDm : 0 < Dm := by
      have : (0 : ℝ) < ((2 ^ L / 2 ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast hw
      positivity
    have hround : ∀ v : ℝ, Dm ≤ v → uT / 2 ≤ uT / (2 * Dm) * v := fun v hv => by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hpair : ∀ e, e < w → (∀ x y : ℝ, x = idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * e) →
        y = idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * e + 1) →
        |(W.getD (i / (2 * w) * (2 * w) + 2 * e) 0 : ℝ) / 2 ^ 64 - x| ≤ η * x ∧
        |(W.getD (i / (2 * w) * (2 * w) + 2 * e + 1) 0 : ℝ) / 2 ^ 64 - y| ≤ η * y ∧ 0 < x ∧ 0 < y) := by
      intro e he x y hx hy
      have hidx : i / (2 * w) * (2 * w) + 2 * e + 1 < 2 ^ L := tl_index_lt L d i hdL hi e he
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hx]; exact ih (by omega) _ (by omega)
      · rw [hy]; exact ih (by omega) _ hidx
      · rw [hx]; have := (idealLevel_bounds a L ha hS hT d (by omega) (i / (2 * w) * (2 * w) + 2 * e) (by omega)).1
        refine lt_of_lt_of_le ?_ this
        have : (0 : ℝ) < ((2 ^ L / 2 ^ d : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < 2 ^ L / 2 ^ d by rw [tl_pow_div L d (by omega)]; positivity)
        positivity
      · rw [hy]; have := (idealLevel_bounds a L ha hS hT d (by omega) _ hidx).1
        refine lt_of_lt_of_le ?_ this
        have : (0 : ℝ) < ((2 ^ L / 2 ^ d : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < 2 ^ L / 2 ^ d by rw [tl_pow_div L d (by omega)]; positivity)
        positivity
    rw [hW, hstep]
    rw [hI] at hlow ⊢
    by_cases he : i % (2 * w) < w
    · simp only [ite_eq_left he] at hlow ⊢
      set x := idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w)))
      set y := idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w)) + 1)
      obtain ⟨hX, hY, hx, hy⟩ := hpair _ he x y rfl rfl
      have hidx : i / (2 * w) * (2 * w) + 2 * (i % (2 * w)) + 1 < 2 ^ L := tl_index_lt L d i hdL hi _ he
      obtain ⟨a1, a2⟩ := hgetW (i / (2 * w) * (2 * w) + 2 * (i % (2 * w))) (by omega)
      obtain ⟨b1, b2⟩ := hgetW _ hidx
      have hc := (pair_child_error _ _ a1 a2 b1 b2 x y η hx hy hη0 hη1 hX hY).1
      have hr := hround _ hlow
      have hcpos : 0 ≤ (x + y) / 2 := by positivity
      show |(pairLeft _ _ : ℝ) / 2 ^ 64 - (x + y) / 2| ≤ _
      have : 0 ≤ (1 + η) * (13 / 2 * uT) * ((x + y) / 2) := by positivity
      nlinarith
    · simp only [ite_eq_right he] at hlow ⊢
      have he' : i % (2 * w) - w < w := by
        have := Nat.mod_lt i (show 0 < 2 * w by omega); omega
      set x := idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w))
      set y := idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w) + 1)
      obtain ⟨hX, hY, hx, hy⟩ := hpair _ he' x y rfl rfl
      have hidx : i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w) + 1 < 2 ^ L :=
        tl_index_lt L d i hdL hi _ he'
      obtain ⟨a1, a2⟩ := hgetW (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w)) (by omega)
      obtain ⟨b1, b2⟩ := hgetW _ hidx
      have hc := (pair_child_error _ _ a1 a2 b1 b2 x y η hx hy hη0 hη1 hX hY).2
      have hr := hround _ hlow
      show |(pairRight _ _ : ℝ) / 2 ^ 64 - 2 * x * y / (x + y)| ≤ _
      nlinarith

/-- `etaLevel` is monotone in the root error. -/
theorem etaLevel_mono (N : ℕ) (e0 e1 : ℝ) (_h0 : 0 ≤ e0) (h : e0 ≤ e1) (d : ℕ) :
    etaLevel N e0 d ≤ etaLevel N e1 d := by
  induction d with
  | zero => exact h
  | succ d ih =>
    have s0 : etaLevel N e0 (d + 1) = etaLevel N e0 d + (1 + etaLevel N e0 d) * (13 / 2 * uT) +
        uT / (2 * (12289 ^ 2 / ((N / 2 ^ (d + 1) : ℕ) * 16823))) := rfl
    have s1 : etaLevel N e1 (d + 1) = etaLevel N e1 d + (1 + etaLevel N e1 d) * (13 / 2 * uT) +
        uT / (2 * (12289 ^ 2 / ((N / 2 ^ (d + 1) : ℕ) * 16823))) := rfl
    rw [s0, s1]
    have hu := te_uT_pos
    nlinarith

/-! ### Helper lemmas for the mirror leaves -/

/-- Ideal entries are positive (only the root positivity is needed). -/
theorem te_idealLevel_pos (a : ℕ → ℝ) (L : ℕ) (ha : ∀ i < 2 ^ L, 0 < a i) (d : ℕ) (hd : d ≤ L)
    (i : ℕ) (hi : i < 2 ^ L) : 0 < idealLevel a (2 ^ L) d i := by
  induction d generalizing i with
  | zero => exact ha i hi
  | succ d ih =>
    set w := 2 ^ L / 2 ^ (d + 1) with hwdef
    have hw : 0 < w := by rw [hwdef, tl_pow_div L (d + 1) (by omega)]; positivity
    have hI : idealLevel a (2 ^ L) (d + 1) i =
        if i % (2 * w) < w then
          (idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w))) +
            idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w)) + 1)) / 2
        else
          2 * idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w)) *
              idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w) + 1) /
            (idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w)) +
              idealLevel a (2 ^ L) d (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w) + 1)) := rfl
    rw [hI]
    split_ifs with he
    · have h1 : i / (2 * w) * (2 * w) + 2 * (i % (2 * w)) + 1 < 2 ^ L :=
        tl_index_lt L d i (by omega) hi _ he
      have := ih (by omega) (i / (2 * w) * (2 * w) + 2 * (i % (2 * w))) (by omega)
      have := ih (by omega) _ h1; positivity
    · have he' : i % (2 * w) - w < w := by have := Nat.mod_lt i (show 0 < 2 * w by omega); omega
      have h1 : i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w) + 1 < 2 ^ L :=
        tl_index_lt L d i (by omega) hi _ he'
      have := ih (by omega) (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w)) (by omega)
      have := ih (by omega) _ h1; positivity

/-! ### Helper lemmas for the leaf standard deviations -/

theorem te_bounds_deg (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    (isigmaBounds (treeDegree n)).1 ≤ (isigmaBounds (treeDegree n)).2 ∧
      (isigmaBounds (treeDegree n)).2 < 2 ^ 64 ∧ isigmaScale (treeDegree n) < 2 ^ 64 := by
  rcases hn with rfl | rfl <;> simp [treeDegree, isigmaBounds, isigmaScale]

/-- Both output words of `rounded_leaf_isigmas` are the decoder clamps of single roundings. -/
theorem te_riw_closed (n : ℕ) (hn : n = 512 ∨ n = 1024) (X : ℕ) (hX : X < 2 ^ 128) :
    InvSqrt.roundedLeafIsigmas X (isigmaScale (treeDegree n))
        (isigmaBounds (treeDegree n)).1 (isigmaBounds (treeDegree n)).2 =
      (min (max ((isigmaScale (treeDegree n) * InvSqrt.normV X * InvSqrt.invSqrt (InvSqrt.normV X) +
          2 ^ 118) / 2 ^ 119) (isigmaBounds (treeDegree n)).1) (isigmaBounds (treeDegree n)).2,
       min (max ((12289 * isigmaScale (treeDegree n) * InvSqrt.invSqrt (InvSqrt.normV X) + 2 ^ 69) / 2 ^ 70)
          (isigmaBounds (treeDegree n)).1) (isigmaBounds (treeDegree n)).2) := by
  obtain ⟨h1, h2, h3⟩ := te_bounds_deg n hn
  exact roundedLeafIsigmas_closed X _ _ _ hX h3 (by omega) h2

/-- The outputs always lie in `[V₋, V₊]` (no hypothesis on the input). -/
theorem te_riw_mem (n : ℕ) (hn : n = 512 ∨ n = 1024) (X : ℕ) :
    let r := InvSqrt.roundedLeafIsigmas X (isigmaScale (treeDegree n))
      (isigmaBounds (treeDegree n)).1 (isigmaBounds (treeDegree n)).2
    (isigmaBounds (treeDegree n)).1 ≤ r.1 ∧ r.1 ≤ (isigmaBounds (treeDegree n)).2 ∧
      (isigmaBounds (treeDegree n)).1 ≤ r.2 ∧ r.2 ≤ (isigmaBounds (treeDegree n)).2 := by
  intro r
  obtain ⟨h1, h2, hsD⟩ := te_bounds_deg n hn
  simp only [r]
  unfold InvSqrt.roundedLeafIsigmas
  simp only []
  generalize InvSqrt.clipped X (8192 * 2 ^ 64) (18432 * 2 ^ 64) = cx
  generalize hvv : cx / 2 ^ 15 % 2 ^ 64 + (if InvSqrt.roundUp (decide (cx % 2 ^ 64 % 32768 > 16384))
    (decide (cx % 2 ^ 64 % 32768 = 16384)) false then 1 else 0) = vv
  have hvle : vv ≤ 2 ^ 64 := by
    rw [← hvv]; have := Nat.mod_lt (cx / 2 ^ 15) (show 0 < 2 ^ 64 by positivity); split_ifs <;> omega
  have htt : InvSqrt.iter vv (InvSqrt.seed vv) 4 < 2 ^ 64 := by
    unfold InvSqrt.iter; rw [Function.iterate_succ_apply']; exact update_lt _ _
  generalize InvSqrt.iter vv (InvSqrt.seed vv) 4 = t at htt
  have hd : InvSqrt.directWord vv t (isigmaScale (treeDegree n)) < 2 ^ 128 := by
    rw [directWord_eq]
    have : isigmaScale (treeDegree n) * vv * t ≤ 2 ^ 64 * 2 ^ 64 * 2 ^ 64 :=
      Nat.mul_le_mul (Nat.mul_le_mul hsD.le hvle) htt.le
    omega
  have hm : InvSqrt.mirrorWord t (isigmaScale (treeDegree n)) < 2 ^ 128 := mirrorWord_lt htt hsD
  rw [clipped_eq hd (by omega) (by omega), clipped_eq hm (by omega) (by omega)]
  omega

/-- Clamping toward an interval containing the target does not increase the distance. -/
theorem te_clamp_dist (R lo hi : ℕ) (T : ℝ) (h1 : (lo : ℝ) ≤ T) (h2 : T ≤ hi) :
    |((min (max R lo) hi : ℕ) : ℝ) - T| ≤ |(R : ℝ) - T| := by
  have hR : ((min (max R lo) hi : ℕ) : ℝ) = min (max (R : ℝ) lo) hi := by push_cast; rfl
  rw [hR]
  rcases le_total (R : ℝ) lo with h | h
  · rw [max_eq_right h]
    rcases le_total (lo : ℝ) hi with h' | h'
    · rw [min_eq_left h', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right h', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left h]
    rcases le_total (R : ℝ) hi with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- A rounded quotient `⌊(A + h)/B⌋` with `2h = B` is within half a unit of `A/B`. -/
theorem te_round_half (A h B : ℕ) (hB : 0 < B) (hh : h * 2 = B) :
    |(((A + h) / B : ℕ) : ℝ) - (A : ℝ) / B| ≤ 1 / 2 := by
  set R := (A + h) / B
  have hlo : R * B ≤ A + h := Nat.div_mul_le_self _ _
  have hhi : A + h < (R + 1) * B := by rw [← Nat.div_lt_iff_lt_mul hB]; omega
  have qB : (0 : ℝ) < B := by exact_mod_cast hB
  have qh : (h : ℝ) * 2 = B := by exact_mod_cast hh
  have qlo : (R : ℝ) * B ≤ A + h := by exact_mod_cast hlo
  have qhi : (A : ℝ) + h < (R + 1) * B := by exact_mod_cast hhi
  rw [abs_le]; constructor
  · have : (A : ℝ) / B ≤ R + 1 / 2 := by rw [div_le_iff₀ qB]; nlinarith
    linarith
  · have : (R : ℝ) ≤ A / B + 1 / 2 := by rw [div_add' _ _ _ qB.ne', le_div_iff₀ qB]; nlinarith
    linarith

theorem te_round_half' (A k m : ℕ) (hkm : k + 1 = m) :
    |(((A + 2 ^ k) / 2 ^ m : ℕ) : ℝ) - (A : ℝ) / (2 : ℝ) ^ m| ≤ 1 / 2 := by
  have := te_round_half A (2 ^ k) (2 ^ m) (by positivity) (by rw [← hkm, pow_succ])
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

theorem te_sqrt_lower_upper (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    Real.sqrt (1 + η) ≤ 1 / Real.sqrt (1 - η) ∧ Real.sqrt (1 - η) ≤ 1 / Real.sqrt (1 + η) := by
  have ha : 0 < Real.sqrt (1 - η) := Real.sqrt_pos.2 (by linarith)
  have hb : 0 < Real.sqrt (1 + η) := Real.sqrt_pos.2 (by linarith)
  have hprod : Real.sqrt (1 + η) * Real.sqrt (1 - η) ≤ 1 := by
    rw [← Real.sqrt_mul (by linarith)]
    have := Real.sqrt_le_sqrt (show (1 + η) * (1 - η) ≤ 1 by nlinarith)
    rwa [Real.sqrt_one] at this
  constructor
  · rw [le_div_iff₀ ha]; exact hprod
  · rw [le_div_iff₀ hb, mul_comm]; exact hprod

/-- `1 − (1 − e) s ≤ (1 + e)/s − 1` for `0 < s ≤ 1`, `0 ≤ e`. -/
theorem te_two_sided (s e : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (he : 0 ≤ e) :
    1 - (1 - e) * s ≤ (1 + e) / s - 1 := by
  rw [div_sub_one hs.ne', le_div_iff₀ hs]
  nlinarith [sq_nonneg (1 - s), mul_nonneg he (show 0 ≤ 1 - s ^ 2 by nlinarith)]

/-- Clamping the leaf word to `[8192, 18432]` moves it toward an ideal `D` in that interval. -/
theorem te_clampDiag_dist (X : ℕ) (D : ℝ) (h1 : 8192 ≤ D) (h2 : D ≤ 18432) :
    |(InvSqrt.clampDiag X : ℝ) / 2 ^ 64 - D| ≤ |(X : ℝ) / 2 ^ 64 - D| := by
  unfold InvSqrt.clampDiag
  simp only []
  have hH : (0 : ℝ) < 2 ^ 64 := by positivity
  split_ifs with ha hb hb
  · exfalso; omega
  · have : (X : ℝ) < 8192 * 2 ^ 64 := by exact_mod_cast ha
    have hx : (X : ℝ) / 2 ^ 64 < 8192 := by rw [div_lt_iff₀ hH]; linarith
    rw [show ((8192 * 2 ^ 64 : ℕ) : ℝ) / 2 ^ 64 = 8192 by push_cast; norm_num]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have : (18432 * 2 ^ 64 : ℝ) < X := by exact_mod_cast hb
    have hx : 18432 < (X : ℝ) / 2 ^ 64 := by rw [lt_div_iff₀ hH]; linarith
    rw [show ((18432 * 2 ^ 64 : ℕ) : ℝ) / 2 ^ 64 = 18432 by push_cast; norm_num]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · exact le_rfl

theorem te_sqrt_facts (D : ℝ) (hD1 : (12289 : ℝ) ^ 2 / 16823 ≤ D) (hD2 : D ≤ 16823) :
    0 < Real.sqrt D ∧ 12289 / Real.sqrt 16823 ≤ Real.sqrt D ∧ Real.sqrt D ≤ Real.sqrt 16823 := by
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num) hD1
  have hS : 0 < Real.sqrt 16823 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨Real.sqrt_pos.2 hD0, ?_, Real.sqrt_le_sqrt hD2⟩
  rw [div_le_iff₀ hS, ← Real.sqrt_mul hD0.le]
  apply Real.le_sqrt_of_sq_le
  rw [div_le_iff₀ (by norm_num)] at hD1; linarith

/-- The ideal isigma words lie in `[V₋, V₊]`: `V₋ ≤ w_s q/√T_*` and `w_s √T_* ≤ V₊`. -/
theorem te_ideal_in_bounds (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    ((isigmaBounds (treeDegree n)).1 : ℝ) ≤ isigmaScale (treeDegree n) * 12289 / Real.sqrt 16823 ∧
      (isigmaScale (treeDegree n) : ℝ) * Real.sqrt 16823 ≤ (isigmaBounds (treeDegree n)).2 := by
  obtain ⟨hl, hh⟩ := FullExpansion.Precision.endpoint_margin hn
  exact ⟨by linarith only [hl], by linarith only [hh]⟩

/-- Appendix A.5. Each ideal target lies at least half a word inside
the clipping interval. Clamping the rounded word cannot increase its
distance from this target. The two bounds on T are proved separately
for the direct and mirror targets in the leaf error proof. -/
theorem te_clip_leaf_word {n : ℕ} (hn : n = 512 ∨ n = 1024) (R : ℕ) (T : ℝ)
    (hlo : (isigmaScale (treeDegree n) : ℝ) * 12289 / Real.sqrt 16823 ≤ T)
    (hhi : T ≤ (isigmaScale (treeDegree n) : ℝ) * Real.sqrt 16823) :
    |((min (max R (isigmaBounds (treeDegree n)).1) (isigmaBounds (treeDegree n)).2 : ℕ) : ℝ)
      - T| ≤ |(R : ℝ) - T| := by
  obtain ⟨hl, hh⟩ := FullExpansion.Precision.ideal_word_margin hn hlo hhi
  exact te_clamp_dist _ _ _ T (by linarith only [hl]) (by linarith only [hh])

/-! ### Helper lemmas for the scale ratio (π, log 2, log(1+x)) -/

/-- `log 2 = −3 log(1 − 1/5) − log(1 − 3/128)`. -/
theorem te_log2_split : Real.log 2 = -3 * Real.log (1 - 1 / 5) - Real.log (1 - 3 / 128) := by
  have h : Real.log ((1 - 1 / 5) ^ 3 * (1 - 3 / 128) : ℝ) = 3 * Real.log (1 - 1 / 5) + Real.log (1 - 3 / 128) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  have e : ((1 - 1 / 5) ^ 3 * (1 - 3 / 128) : ℝ) = 2⁻¹ := by norm_num
  rw [e, Real.log_inv] at h
  linarith

/-- Rational brackets for `log 2` from the two series (30 and 13 terms). -/
theorem te_log2_bounds :
    (69314718055994530941 : ℝ) / 10 ^ 20 ≤ Real.log 2 ∧ Real.log 2 ≤ (69314718055994530943 : ℝ) / 10 ^ 20 := by
  have h5 := Real.abs_log_sub_add_sum_range_le (x := (1 / 5 : ℝ)) (by norm_num) 30
  have h3 := Real.abs_log_sub_add_sum_range_le (x := (3 / 128 : ℝ)) (by norm_num) 13
  rw [abs_le] at h5 h3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h5 h3
  norm_num at h5 h3
  rw [te_log2_split]
  constructor <;> norm_num <;> linarith [h5.1, h5.2, h3.1, h3.2]

theorem te_log_one_add_bounds (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  have h1 : 0 < 1 + x := by linarith
  constructor
  · have := Real.one_sub_inv_le_log_of_pos h1
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [e] at this
    have : x - x ^ 2 ≤ x / (1 + x) := by
      rw [le_div_iff₀ h1]; nlinarith [sq_nonneg x, mul_nonneg hx (sq_nonneg x)]
    linarith
  · have := Real.log_le_sub_one_of_pos h1; linarith

/-- From bounds on `ρ²`, a bound on `|ρ − 1|`. -/
theorem te_abs_of_sq (ρ t : ℝ) (hρ : 0 < ρ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (h1 : (1 - t) ^ 2 ≤ ρ ^ 2)
    (h2 : ρ ^ 2 ≤ (1 + t) ^ 2) : |ρ - 1| ≤ t := by
  have a : ρ ≤ 1 + t := (pow_le_pow_iff_left₀ hρ.le (by linarith) (by norm_num : (2 : ℕ) ≠ 0)).1 h2
  have b : 1 - t ≤ ρ := (pow_le_pow_iff_left₀ (by linarith) hρ.le (by norm_num : (2 : ℕ) ≠ 0)).1 h1
  rw [abs_le]; constructor <;> linarith

/-- The scale ratio through `ρ²`, for a logarithm `Lg` with rational brackets. -/
theorem te_scale_finish (ws Lg L1 L2 t : ℝ) (hws : 0 < ws) (hL1p : 0 < L1) (hL1 : L1 ≤ Lg)
    (hL2 : Lg ≤ L2) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hlo : (1 - t) ^ 2 ≤ 2 ^ 129 * (314159265358979323846 / 10 ^ 20) ^ 2 /
      (ws ^ 2 * ((117 / 100) ^ 2 * 12289) * L2))
    (hhi : 2 ^ 129 * (314159265358979323847 / 10 ^ 20) ^ 2 /
      (ws ^ 2 * ((117 / 100) ^ 2 * 12289) * L1) ≤ (1 + t) ^ 2) :
    |2 ^ 64 / ws / (117 / 100 * Real.sqrt 12289 * Real.sqrt (Lg / (2 * Real.pi ^ 2))) - 1| ≤ t := by
  have hπ1 : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20; norm_num at h ⊢; linarith
  have hπ2 : Real.pi < (314159265358979323847 / 10 ^ 20 : ℝ) := by
    have h := Real.pi_lt_d20; norm_num at h ⊢; linarith
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hLg : 0 < Lg := lt_of_lt_of_le hL1p hL1
  have hq : Real.sqrt 12289 ^ 2 = 12289 := Real.sq_sqrt (by norm_num)
  have hl : Real.sqrt (Lg / (2 * Real.pi ^ 2)) ^ 2 = Lg / (2 * Real.pi ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hσ : 0 < 117 / 100 * Real.sqrt 12289 * Real.sqrt (Lg / (2 * Real.pi ^ 2)) := by
    have := Real.sqrt_pos.2 (show (0 : ℝ) < 12289 by norm_num)
    have := Real.sqrt_pos.2 (show 0 < Lg / (2 * Real.pi ^ 2) by positivity)
    positivity
  have hsq : (2 ^ 64 / ws / (117 / 100 * Real.sqrt 12289 * Real.sqrt (Lg / (2 * Real.pi ^ 2)))) ^ 2 =
      2 ^ 129 * Real.pi ^ 2 / (ws ^ 2 * ((117 / 100) ^ 2 * 12289) * Lg) := by
    rw [div_pow, div_pow, mul_pow, mul_pow, hq, hl]
    field_simp
  apply te_abs_of_sq _ t (by positivity) ht ht1
  · rw [hsq]
    refine le_trans hlo ?_
    apply div_le_div₀ (by positivity) (by
      apply mul_le_mul_of_nonneg_left
      exact pow_le_pow_left₀ (by norm_num) hπ1.le 2
      norm_num) (by positivity) (by
      apply mul_le_mul_of_nonneg_left hL2 (by positivity))
  · rw [hsq]
    refine le_trans ?_ hhi
    apply div_le_div₀ (by positivity) (by
      apply mul_le_mul_of_nonneg_left
      exact pow_le_pow_left₀ hπ0.le hπ2.le 2
      norm_num) (by positivity) (by
      apply mul_le_mul_of_nonneg_left hL1 (by positivity))

/-! ### Helper lemmas for the canonical standard-deviation bound -/

theorem te_inv_sqrt_le (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    1 / Real.sqrt (1 - η) ≤ 1 + η / 2 + η ^ 2 := by
  have hs : 0 < Real.sqrt (1 - η) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_iff₀ hs]
  have hsq : Real.sqrt (1 - η) ^ 2 = 1 - η := Real.sq_sqrt (by linarith)
  have hpoly : 1 ≤ (1 + η / 2 + η ^ 2) ^ 2 * (1 - η) := by
    nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_nonneg (mul_nonneg h0 h0) (mul_nonneg h0 h0)]
  have hpos : 0 ≤ (1 + η / 2 + η ^ 2) * Real.sqrt (1 - η) := by positivity
  nlinarith [sq_nonneg ((1 + η / 2 + η ^ 2) * Real.sqrt (1 - η) - 1)]

/-- From the isigma error and the scale ratio to the standard-deviation error. -/
theorem te_sigma_rel (V T ρs ew tol w : ℝ) (hT : 0 < T) (hw : 0 < w) (hew : 0 ≤ ew) (hew1 : ew < 1)
    (htol : 0 ≤ tol) (htol1 : tol ≤ 1) (hV : |V - T| ≤ ew * T) (hρ : |ρs - 1| ≤ tol) (hHT : 2 ^ 64 / T = ρs * w) :
    |2 ^ 64 / V - w| ≤ (tol + ew) / (1 - ew) * w := by
  rw [abs_le] at hV hρ
  have hV0 : 0 < V := by nlinarith
  have e : 2 ^ 64 / V - w = w * (ρs * (T / V) - 1) := by
    have : 2 ^ 64 / V = 2 ^ 64 / T * (T / V) := by field_simp
    rw [this, hHT]; ring
  rw [e, abs_mul, abs_of_pos hw, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hw.le
  have hTV1 : T / V ≤ 1 / (1 - ew) := by
    rw [div_le_div_iff₀ hV0 (by linarith)]; nlinarith
  have hTV2 : 1 / (1 + ew) ≤ T / V := by
    rw [div_le_div_iff₀ (by linarith) hV0]; nlinarith
  have hTV0 : 0 < T / V := div_pos hT hV0
  rw [abs_le]; constructor
  · have : (1 - tol) * (1 / (1 + ew)) ≤ ρs * (T / V) := by
      exact mul_le_mul (by linarith) hTV2 (by positivity) (by linarith)
    have : 1 - (1 - tol) * (1 / (1 + ew)) ≤ (tol + ew) / (1 - ew) := by
      have h1 : 1 - (1 - tol) * (1 / (1 + ew)) = (tol + ew) / (1 + ew) := by field_simp; ring
      rw [h1]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    linarith
  · have : ρs * (T / V) ≤ (1 + tol) * (1 / (1 - ew)) :=
      mul_le_mul (by linarith) hTV1 hTV0.le (by linarith)
    have h1 : (1 + tol) * (1 / (1 - ew)) - 1 = (tol + ew) / (1 - ew) := by
      field_simp; ring
    linarith

/-! ### Leaf standard deviations -/

/-- The clamp alone puts every represented standard deviation `2^64/V` in `[1.27, 1.821]`
(`2^64/V₊ = 1.2778 / 1.2983`, `2^64/V₋ = 1.7492 / 1.7772`). -/
theorem sigma_range_clamp (n : ℕ) (hn : n = 512 ∨ n = 1024) (X : ℕ) :
    let r := InvSqrt.roundedLeafIsigmas X (isigmaScale (treeDegree n))
      (isigmaBounds (treeDegree n)).1 (isigmaBounds (treeDegree n)).2
    ((127 : ℝ) / 100 ≤ 2 ^ 64 / (r.1 : ℝ) ∧ 2 ^ 64 / (r.1 : ℝ) ≤ 1821 / 1000) ∧
      ((127 : ℝ) / 100 ≤ 2 ^ 64 / (r.2 : ℝ) ∧ 2 ^ 64 / (r.2 : ℝ) ≤ 1821 / 1000) := by
  intro r
  obtain ⟨m1, m2, m3, m4⟩ := te_riw_mem n hn X
  simp only [r] at *
  have key : ∀ V : ℕ, (isigmaBounds (treeDegree n)).1 ≤ V → V ≤ (isigmaBounds (treeDegree n)).2 →
      (127 : ℝ) / 100 ≤ 2 ^ 64 / (V : ℝ) ∧ 2 ^ 64 / (V : ℝ) ≤ 1821 / 1000 := by
    intro V h1 h2
    have q1 : ((isigmaBounds (treeDegree n)).1 : ℝ) ≤ V := by exact_mod_cast h1
    have q2 : (V : ℝ) ≤ (isigmaBounds (treeDegree n)).2 := by exact_mod_cast h2
    have hlo : (0 : ℝ) < (isigmaBounds (treeDegree n)).1 := by
      rcases hn with rfl | rfl <;> norm_num [treeDegree, isigmaBounds]
    have hV : (0 : ℝ) < V := lt_of_lt_of_le hlo q1
    constructor
    · rw [le_div_iff₀ hV]
      have : (127 : ℝ) / 100 * (isigmaBounds (treeDegree n)).2 ≤ 2 ^ 64 := by
        rcases hn with rfl | rfl <;> norm_num [treeDegree, isigmaBounds]
      nlinarith
    · rw [div_le_iff₀ hV]
      have : (2 : ℝ) ^ 64 ≤ 1821 / 1000 * (isigmaBounds (treeDegree n)).1 := by
        rcases hn with rfl | rfl <;> norm_num [treeDegree, isigmaBounds]
      nlinarith
  exact ⟨key _ m1 m2, key _ m3 m4⟩

set_option maxHeartbeats 2000000 in
/-- §`sec:expansion-word-ranges`: the two stored reciprocal standard deviations have relative error at most `e_w(η)` against
`w_s √D` and `w_s q/√D`, for a represented leaf word within relative error `η` of an ideal leaf
`D ∈ [q²/T_*, T_*]` (clamping cannot increase the error; `leaf_allowance` gives `12u`; the final
rounding costs `u/(2 v_min)`; the decoder clamp cannot increase the error since the ideal words
lie strictly inside `[V₋, V₊]`). -/
theorem isigma_error (n : ℕ) (hn : n = 512 ∨ n = 1024) (X : ℕ) (D η : ℝ)
    (hD1 : (12289 : ℝ) ^ 2 / 16823 ≤ D) (hD2 : D ≤ 16823) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2 ^ 50)
    (hX : |(X : ℝ) / 2 ^ 64 - D| ≤ η * D) :
    let r := InvSqrt.roundedLeafIsigmas X (isigmaScale (treeDegree n))
      (isigmaBounds (treeDegree n)).1 (isigmaBounds (treeDegree n)).2
    |(r.1 : ℝ) - isigmaScale (treeDegree n) * Real.sqrt D| ≤
        isigmaErr n η * (isigmaScale (treeDegree n) * Real.sqrt D) ∧
      |(r.2 : ℝ) - isigmaScale (treeDegree n) * 12289 / Real.sqrt D| ≤
        isigmaErr n η * (isigmaScale (treeDegree n) * 12289 / Real.sqrt D) := by
  intro r
  have hu := te_uT_pos
  have hH : (0 : ℝ) < 2 ^ 64 := by positivity
  have hη2 : η ≤ 1 / 2 := le_trans hη1 (by norm_num)
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num) hD1
  obtain ⟨hsD, hsDlo, hsDhi⟩ := te_sqrt_facts D hD1 hD2
  have hS : 0 < Real.sqrt 16823 := Real.sqrt_pos.2 (by norm_num)
  -- the leaf word is a valid u128
  have hXlt : X < 2 ^ 128 := by
    have h := (abs_le.1 hX).2
    have : (X : ℝ) / 2 ^ 64 ≤ 2 * 16823 := by nlinarith
    rw [div_le_iff₀ hH] at this
    have : (X : ℝ) < 2 ^ 128 := by nlinarith
    exact_mod_cast this
  have hr := te_riw_closed n hn X hXlt
  simp only [r, hr]
  set ws := isigmaScale (treeDegree n) with hws
  have hws0 : (0 : ℝ) < ws := by rw [hws]; rcases hn with rfl | rfl <;> norm_num [treeDegree, isigmaScale]
  set v := InvSqrt.normV X
  set t := InvSqrt.invSqrt v
  set Dc := (InvSqrt.clampDiag X : ℝ) / 2 ^ 64
  obtain ⟨hc1, hc2⟩ := clampDiag_range X
  have hDc0 : 0 < Dc := by
    simp only [Dc]; have : (8192 * 2 ^ 64 : ℝ) ≤ InvSqrt.clampDiag X := by exact_mod_cast hc1
    positivity
  have hsC : 0 < Real.sqrt Dc := Real.sqrt_pos.2 hDc0
  -- |Dc − D| ≤ ηD
  have hDc : |Dc - D| ≤ η * D := le_trans (te_clampDiag_dist X D (by
    have : (12289 : ℝ) ^ 2 / 16823 ≥ 8192 := by norm_num
    linarith) (by linarith)) hX
  obtain ⟨hDcl, hDcu⟩ := abs_le.1 hDc
  -- ratio r = √Dc/√D in [√(1−η), √(1+η)]
  set ρ := Real.sqrt Dc / Real.sqrt D
  have hρ0 : 0 < ρ := div_pos hsC hsD
  have hρsq : ρ ^ 2 = Dc / D := by
    simp only [ρ]; rw [div_pow, Real.sq_sqrt hDc0.le, Real.sq_sqrt hD0.le]
  have hρlo : Real.sqrt (1 - η) ≤ ρ := by
    rw [← Real.sqrt_sq hρ0.le]; apply Real.sqrt_le_sqrt
    rw [hρsq, le_div_iff₀ hD0]; linarith
  have hρhi : ρ ≤ Real.sqrt (1 + η) := by
    rw [← Real.sqrt_sq hρ0.le]; apply Real.sqrt_le_sqrt
    rw [hρsq, div_le_iff₀ hD0]; linarith
  obtain ⟨sq1, sq2⟩ := te_sqrt_lower_upper η hη0 hη2
  have hs1 : 0 < Real.sqrt (1 - η) := Real.sqrt_pos.2 (by linarith)
  have hs1le : Real.sqrt (1 - η) ≤ 1 := by
    have := Real.sqrt_le_sqrt (show 1 - η ≤ 1 by linarith); rwa [Real.sqrt_one] at this
  have hs2 : 0 < Real.sqrt (1 + η) := Real.sqrt_pos.2 (by linarith)
  -- the leaf allowance
  obtain ⟨d1, d2⟩ := leaf_allowance X
  have hu12 : 12 * uT < 1 := by unfold uT; norm_num
  have h12 : ((12 * u : ℚ) : ℝ) = 12 * uT := by unfold u uT; push_cast; ring
  rw [h12] at d1 d2
  set E := (1 + 12 * uT) / Real.sqrt (1 - η) - 1
  have hE : isigmaErr n η = E + uT / (2 * vMin n) := rfl
  -- half a word against the target
  have hvmin : vMin n * 2 ^ 64 = ws * 12289 / Real.sqrt 16823 := by
    unfold vMin; rw [← hws]; field_simp
  have hhalf : ∀ T : ℝ, (ws : ℝ) * 12289 / Real.sqrt 16823 ≤ T → 1 / 2 ≤ uT / (2 * vMin n) * T := by
    intro T hT
    have hv0 : 0 < vMin n := by unfold vMin; rw [← hws]; positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    unfold uT; rw [← hvmin] at hT
    field_simp; nlinarith
  constructor
  · -- direct word
    set T1 := (ws : ℝ) * Real.sqrt D
    have hT1lo : (ws : ℝ) * 12289 / Real.sqrt 16823 ≤ T1 := by
      simp only [T1]; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsDlo (by positivity)
    have hT1hi : T1 ≤ (ws : ℝ) * Real.sqrt 16823 :=
      mul_le_mul_of_nonneg_left hsDhi (by positivity)
    refine le_trans (te_clip_leaf_word hn _ T1 hT1lo hT1hi) ?_
    -- exact product
    have hprod : (ws : ℝ) * v * t / 2 ^ 119 = ws * Real.sqrt Dc * (1 + directRatio X) := by
      unfold directRatio
      simp only [Dc] at hsC ⊢
      field_simp; ring
    have hround := te_round_half' (ws * v * t) 118 119 rfl
    rw [Nat.cast_mul, Nat.cast_mul] at hround
    rw [hprod] at hround
    have hmid : |(ws : ℝ) * Real.sqrt Dc * (1 + directRatio X) - T1| ≤ T1 * E := by
      have e : (ws : ℝ) * Real.sqrt Dc * (1 + directRatio X) - T1 =
          T1 * (ρ * (1 + directRatio X) - 1) := by
        simp only [T1, ρ]; field_simp
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      obtain ⟨dl, du⟩ := abs_lt.1 d1
      rw [abs_le]; constructor
      · have : (1 - 12 * uT) * Real.sqrt (1 - η) ≤ ρ * (1 + directRatio X) := by
          nlinarith [mul_le_mul hρlo (show 1 - 12 * uT ≤ 1 + directRatio X by linarith)
            (show (0 : ℝ) ≤ 1 - 12 * uT by unfold uT; norm_num) hρ0.le]
        have := te_two_sided (Real.sqrt (1 - η)) (12 * uT) hs1 hs1le (by positivity)
        simp only [E]; linarith
      · have : ρ * (1 + directRatio X) ≤ (1 + 12 * uT) / Real.sqrt (1 - η) := by
          calc ρ * (1 + directRatio X) ≤ Real.sqrt (1 + η) * (1 + 12 * uT) :=
                mul_le_mul hρhi (by linarith) (by linarith) hs2.le
            _ ≤ 1 / Real.sqrt (1 - η) * (1 + 12 * uT) :=
                mul_le_mul_of_nonneg_right sq1 (by positivity)
            _ = (1 + 12 * uT) / Real.sqrt (1 - η) := by ring
        simp only [E]; linarith
    have hh := hhalf T1 hT1lo
    rw [hE]
    calc |(((ws * v * t + 2 ^ 118) / 2 ^ 119 : ℕ) : ℝ) - T1|
        ≤ |(((ws * v * t + 2 ^ 118) / 2 ^ 119 : ℕ) : ℝ) - ws * Real.sqrt Dc * (1 + directRatio X)| +
          |(ws : ℝ) * Real.sqrt Dc * (1 + directRatio X) - T1| := abs_sub_le _ _ _
      _ ≤ 1 / 2 + T1 * E := add_le_add hround hmid
      _ ≤ (E + uT / (2 * vMin n)) * T1 := by nlinarith
  · -- mirror word
    set T2 := (ws : ℝ) * 12289 / Real.sqrt D
    have hT2lo : (ws : ℝ) * 12289 / Real.sqrt 16823 ≤ T2 :=
      div_le_div_of_nonneg_left (by positivity) hsD hsDhi
    have hT2hi : T2 ≤ (ws : ℝ) * Real.sqrt 16823 := by
      simp only [T2]
      rw [div_le_iff₀ hsD]
      have : (12289 : ℝ) ≤ Real.sqrt D * Real.sqrt 16823 := by
        rw [div_le_iff₀ hS] at hsDlo; linarith
      nlinarith
    refine le_trans (te_clip_leaf_word hn _ T2 hT2lo hT2hi) ?_
    have hprod : 12289 * (ws : ℝ) * t / 2 ^ 70 = ws * 12289 / Real.sqrt Dc * (1 + mirrorRatio X) := by
      unfold mirrorRatio
      simp only [Dc] at hsC ⊢
      field_simp; ring
    have hround := te_round_half' (12289 * ws * t) 69 70 rfl
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hround
    rw [hprod] at hround
    set ρ' := Real.sqrt D / Real.sqrt Dc
    have hρ'0 : 0 < ρ' := div_pos hsD hsC
    have hρ'inv : ρ' = 1 / ρ := by simp only [ρ', ρ]; field_simp
    have hρ'hi : ρ' ≤ 1 / Real.sqrt (1 - η) := by
      rw [hρ'inv]; exact one_div_le_one_div_of_le hs1 hρlo
    have hρ'lo : Real.sqrt (1 - η) ≤ ρ' := by
      rw [hρ'inv]; exact le_trans sq2 (one_div_le_one_div_of_le hρ0 hρhi)
    have hmid : |(ws : ℝ) * 12289 / Real.sqrt Dc * (1 + mirrorRatio X) - T2| ≤ T2 * E := by
      have e : (ws : ℝ) * 12289 / Real.sqrt Dc * (1 + mirrorRatio X) - T2 =
          T2 * (ρ' * (1 + mirrorRatio X) - 1) := by
        simp only [T2, ρ']; field_simp
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      obtain ⟨dl, du⟩ := abs_lt.1 d2
      rw [abs_le]; constructor
      · have : (1 - 12 * uT) * Real.sqrt (1 - η) ≤ ρ' * (1 + mirrorRatio X) := by
          nlinarith [mul_le_mul hρ'lo (show 1 - 12 * uT ≤ 1 + mirrorRatio X by linarith)
            (show (0 : ℝ) ≤ 1 - 12 * uT by unfold uT; norm_num) hρ'0.le]
        have := te_two_sided (Real.sqrt (1 - η)) (12 * uT) hs1 hs1le (by positivity)
        simp only [E]; linarith
      · have : ρ' * (1 + mirrorRatio X) ≤ (1 + 12 * uT) / Real.sqrt (1 - η) := by
          calc ρ' * (1 + mirrorRatio X) ≤ 1 / Real.sqrt (1 - η) * (1 + 12 * uT) :=
                mul_le_mul hρ'hi (by linarith) (by linarith) (by positivity)
            _ = (1 + 12 * uT) / Real.sqrt (1 - η) := by ring
        simp only [E]; linarith
    have hh := hhalf T2 hT2lo
    rw [hE]
    calc |(((12289 * ws * t + 2 ^ 69) / 2 ^ 70 : ℕ) : ℝ) - T2|
        ≤ |(((12289 * ws * t + 2 ^ 69) / 2 ^ 70 : ℕ) : ℝ) - ws * 12289 / Real.sqrt Dc * (1 + mirrorRatio X)| +
          |(ws : ℝ) * 12289 / Real.sqrt Dc * (1 + mirrorRatio X) - T2| := abs_sub_le _ _ _
      _ ≤ 1 / 2 + T2 * E := add_le_add hround hmid
      _ ≤ (E + uT / (2 * vMin n)) * T2 := by nlinarith

/-- The public scale word against Falcon's standard deviation: `|σ̂_sig/σ_sig − 1| ≤ scaleTol n`,
`σ̂_sig = 2^64/w_s` (numerical certificate: `Real.pi_gt_d20`, `Real.pi_lt_d20`, a series for
`log 2`, brackets for `log(1+t)`, comparison of `ρ²` instead of square roots). -/
theorem scale_ratio (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    |2 ^ 64 / (isigmaScale (treeDegree n) : ℝ) / sigmaSig n - 1| ≤ scaleTol n := by
  obtain ⟨l1, l2⟩ := te_log2_bounds
  rcases hn with rfl | rfl
  · -- n = 512: √(512/4·2^64) = 2^35 √2
    set r2 := Real.sqrt 2 with hr2def
    have hr2sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr20 : 0 ≤ r2 := Real.sqrt_nonneg 2
    have hr2a : (1414213562373095 : ℝ) / 10 ^ 15 ≤ r2 := by
      by_contra h; push Not at h; nlinarith
    have hr2b : r2 ≤ (1414213562373096 : ℝ) / 10 ^ 15 := by
      by_contra h; push Not at h; nlinarith
    have hr2p : 0 < r2 := by linarith
    have hs : Real.sqrt ((512 : ℕ) / 4 * 2 ^ 64 : ℝ) = 2 ^ 35 * r2 := by
      rw [show ((512 : ℕ) / 4 * 2 ^ 64 : ℝ) = (2 ^ 35) ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    set x := 1 / (2 ^ 35 * r2) with hxdef
    have hx0 : 0 ≤ x := by positivity
    have harg : (4 * ((512 : ℕ) : ℝ) * (1 + 2 ^ 35 * r2)) = 2 ^ 46 * r2 * (1 + x) := by
      rw [hxdef]; push_cast; field_simp; ring
    have hLg : Real.log (4 * ((512 : ℕ) : ℝ) * (1 + Real.sqrt ((512 : ℕ) / 4 * 2 ^ 64 : ℝ))) =
        93 / 2 * Real.log 2 + Real.log (1 + x) := by
      rw [hs, harg, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hr2p.ne',
        Real.log_pow, hr2def, Real.log_sqrt (by norm_num)]
      push_cast; ring
    obtain ⟨x1, x2⟩ := te_log_one_add_bounds x hx0
    have hxlo : 1 / (2 ^ 35 * ((1414213562373096 : ℝ) / 10 ^ 15)) ≤ x := by
      rw [hxdef]; apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left hr2b (by positivity)
    have hxhi : x ≤ 1 / (2 ^ 35 * ((1414213562373095 : ℝ) / 10 ^ 15)) := by
      rw [hxdef]; apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left hr2a (by positivity)
    have hx2 : x ^ 2 ≤ (1 / (2 ^ 35 * ((1414213562373095 : ℝ) / 10 ^ 15))) ^ 2 :=
      pow_le_pow_left₀ hx0 hxhi 2
    unfold sigmaSig scaleTol
    rw [ite_eq_left rfl, hLg]
    have hws : (isigmaScale (treeDegree 512) : ℝ) = 111301560193809557 := by
      simp [treeDegree, isigmaScale]
    rw [hws]
    apply te_scale_finish _ _ (93 / 2 * (69314718055994530941 / 10 ^ 20) +
        1 / (2 ^ 35 * ((1414213562373096 : ℝ) / 10 ^ 15)) -
        (1 / (2 ^ 35 * ((1414213562373095 : ℝ) / 10 ^ 15))) ^ 2)
      (93 / 2 * (69314718055994530943 / 10 ^ 20) + 1 / (2 ^ 35 * ((1414213562373095 : ℝ) / 10 ^ 15)))
      _ (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
    · norm_num
    · norm_num
  · -- n = 1024: √(1024/4·2^64) = 2^36
    have hs : Real.sqrt ((1024 : ℕ) / 4 * 2 ^ 64 : ℝ) = 2 ^ 36 := by
      rw [show ((1024 : ℕ) / 4 * 2 ^ 64 : ℝ) = (2 ^ 36) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have harg : (4 * ((1024 : ℕ) : ℝ) * (1 + 2 ^ 36)) = 2 ^ 48 * (1 + 1 / 2 ^ 36) := by
      push_cast; field_simp; ring
    have hLg : Real.log (4 * ((1024 : ℕ) : ℝ) * (1 + Real.sqrt ((1024 : ℕ) / 4 * 2 ^ 64 : ℝ))) =
        48 * Real.log 2 + Real.log (1 + 1 / 2 ^ 36) := by
      rw [hs, harg, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    obtain ⟨x1, x2⟩ := te_log_one_add_bounds (1 / 2 ^ 36) (by positivity)
    unfold sigmaSig scaleTol
    rw [ite_eq_right (by norm_num), hLg]
    have hws : (isigmaScale (treeDegree 1024) : ℝ) = 109548670169493017 := by
      simp [treeDegree, isigmaScale]
    rw [hws]
    apply te_scale_finish _ _ (48 * (69314718055994530941 / 10 ^ 20) + 1 / 2 ^ 36 - (1 / 2 ^ 36) ^ 2)
      (48 * (69314718055994530943 / 10 ^ 20) + 1 / 2 ^ 36)
      _ (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
    · norm_num
    · norm_num

/-- §`sec:expansion-word-ranges`, canonical relative standard-deviation bounds `2^-53.01` / `2^-51.86`, and Theorem `thm:admission`'s `2^-52` /
`2^-51`, for a leaf word within relative error `η ≤ etaLevel N (etaRootBound n) L` of the ideal
leaf `D ∈ [q²/T_*, T_*]`. -/
theorem leaf_sigma_error_strict (n : ℕ) (hn : n = 512 ∨ n = 1024) (X : ℕ) (D η : ℝ)
    (hD1 : (12289 : ℝ) ^ 2 / 16823 ≤ D) (hD2 : D ≤ 16823) (hη0 : 0 ≤ η)
    (hη1 : η ≤ etaLevel (n / 2) (etaRootBound n) (Nat.log2 (n / 2)))
    (hX : |(X : ℝ) / 2 ^ 64 - D| ≤ η * D) :
    let r := InvSqrt.roundedLeafIsigmas X (isigmaScale (treeDegree n))
      (isigmaBounds (treeDegree n)).1 (isigmaBounds (treeDegree n)).2
    |2 ^ 64 / (r.1 : ℝ) - sigmaSig n / Real.sqrt D| < sigmaCanonBound n * (sigmaSig n / Real.sqrt D) ∧
      |2 ^ 64 / (r.2 : ℝ) - sigmaSig n * Real.sqrt D / 12289| <
        sigmaCanonBound n * (sigmaSig n * Real.sqrt D / 12289) ∧
      sigmaCanonBound n < sigmaErrBound n := by
  intro r
  have hu := te_uT_pos
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num) hD1
  obtain ⟨hsD, _, _⟩ := te_sqrt_facts D hD1 hD2
  -- the leaf error bound, linearly
  have hlin : η ≤ etaRootBound n + (Nat.log2 (n / 2) : ℝ) * (1303 / 200 * uT) ∧
      (Nat.log2 (n / 2) : ℝ) ≤ 9 := by
    have hL : Nat.log2 (n / 2) ≤ 9 := by
      rcases hn with rfl | rfl
      · rw [show (512 / 2 : ℕ) = 2 ^ 8 by norm_num, Nat.log2_two_pow]; norm_num
      · rw [show (1024 / 2 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]
    have hN : n / 2 ≤ 512 := by rcases hn with rfl | rfl <;> norm_num
    have he := te_etaLevel_le (n / 2) hN (etaRootBound n)
      (by unfold etaRootBound; split_ifs <;> norm_num) (by unfold etaRootBound; split_ifs <;> norm_num)
      (Nat.log2 (n / 2)) (by omega)
    exact ⟨le_trans hη1 he.2, by exact_mod_cast hL⟩
  obtain ⟨hlin, hL9⟩ := hlin
  have hbig : etaRootBound n + (Nat.log2 (n / 2) : ℝ) * (1303 / 200 * uT) ≤ 1 / 2 ^ 50 := by
    have h1 : etaRootBound n ≤ 47774 / 10 ^ 20 := by unfold etaRootBound; split_ifs <;> norm_num
    have h2 : (Nat.log2 (n / 2) : ℝ) * (1303 / 200 * uT) ≤ 9 * (1303 / 200 * uT) :=
      mul_le_mul_of_nonneg_right hL9 (by positivity)
    have h3 : (47774 : ℝ) / 10 ^ 20 + 9 * (1303 / 200 * uT) ≤ 1 / 2 ^ 50 := by unfold uT; norm_num
    linarith
  have hηsmall : η ≤ 1 / 2 ^ 50 := le_trans hlin hbig
  obtain ⟨iw1, iw2⟩ := isigma_error n hn X D η hD1 hD2 hη0 hηsmall hX
  have hsr := scale_ratio n hn
  have hws0 : (0 : ℝ) < isigmaScale (treeDegree n) := by
    rcases hn with rfl | rfl <;> norm_num [treeDegree, isigmaScale]
  have hσ0 : 0 < sigmaSig n := by
    unfold sigmaSig
    have h4 : (1 : ℝ) < 4 * (n : ℝ) * (1 + Real.sqrt ((n : ℝ) / 4 * 2 ^ 64)) := by
      have : (1 : ℝ) ≤ n := by rcases hn with rfl | rfl <;> norm_num
      have := Real.sqrt_nonneg ((n : ℝ) / 4 * 2 ^ 64)
      nlinarith
    have := Real.log_pos h4
    have := Real.sqrt_pos.2 (show (0 : ℝ) < 12289 by norm_num)
    have := Real.sqrt_pos.2 (show 0 < Real.log (4 * (n : ℝ) * (1 + Real.sqrt ((n : ℝ) / 4 * 2 ^ 64))) /
      (2 * Real.pi ^ 2) by positivity)
    positivity
  -- the isigma error as a rational bound
  set ew := isigmaErr n η
  have hew0 : 0 ≤ ew := by
    have hvm : 0 < vMin n := by unfold vMin; positivity
    have : 1 ≤ (1 + 12 * uT) / Real.sqrt (1 - η) := by
      have hs : 0 < Real.sqrt (1 - η) := Real.sqrt_pos.2 (by linarith)
      have hs1 : Real.sqrt (1 - η) ≤ 1 := by
        have := Real.sqrt_le_sqrt (show 1 - η ≤ 1 by linarith); rwa [Real.sqrt_one] at this
      rw [le_div_iff₀ hs]; nlinarith
    show 0 ≤ (1 + 12 * uT) / Real.sqrt (1 - η) - 1 + uT / (2 * vMin n)
    have : 0 ≤ uT / (2 * vMin n) := by positivity
    linarith
  have hvm : uT / (2 * vMin n) ≤ 12971 / 100 / (2 * isigmaScale (treeDegree n) * 12289) := by
    have hS : Real.sqrt 16823 ≤ 12971 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have e : uT / (2 * vMin n) = Real.sqrt 16823 / (2 * isigmaScale (treeDegree n) * 12289) := by
      unfold uT vMin; field_simp
    rw [e]; exact div_le_div_of_nonneg_right hS (by positivity)
  set η' := etaRootBound n + (Nat.log2 (n / 2) : ℝ) * (1303 / 200 * uT)
  have hη'h : η' ≤ 1 / 2 := le_trans hbig (by norm_num)
  have hew : ew ≤ (1 + 12 * uT) * (1 + η' / 2 + η' ^ 2) - 1 +
      12971 / 100 / (2 * isigmaScale (treeDegree n) * 12289) := by
    show (1 + 12 * uT) / Real.sqrt (1 - η) - 1 + uT / (2 * vMin n) ≤ _
    have h1 := te_inv_sqrt_le η hη0 (le_trans hηsmall (by norm_num))
    have h2 : 1 + η / 2 + η ^ 2 ≤ 1 + η' / 2 + η' ^ 2 := by nlinarith
    have h3 : (1 + 12 * uT) / Real.sqrt (1 - η) ≤ (1 + 12 * uT) * (1 + η' / 2 + η' ^ 2) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)
    linarith
  -- Both rational ceilings have positive slack, even before conversion to powers of two.
  have hcanon : (scaleTol n + ew) / (1 - ew) < sigmaCanonBound n := by
    have key : ∀ (EW : ℝ) (a b k : ℕ), ew ≤ EW → EW < 1 →
        (scaleTol n + EW) / (1 - EW) < (a : ℝ) / b →
        (a : ℝ) / b ≤ (2 : ℝ) ^ (-(k : ℝ) / 100) →
        (scaleTol n + ew) / (1 - ew) < (2 : ℝ) ^ (-(k : ℝ) / 100) := by
      intro EW a b k h1 h2 h3 h4
      have ht : 0 ≤ scaleTol n := by unfold scaleTol; split_ifs <;> norm_num
      refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h3 h4)
      exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    rcases hn with rfl | rfl
    · have hL : Nat.log2 (512 / 2) = 8 := by
        rw [show (512 / 2 : ℕ) = 2 ^ 8 by norm_num, Nat.log2_two_pow]
      unfold sigmaCanonBound; rw [ite_eq_left rfl]
      have hη'v : η' = 21196 / 10 ^ 20 + 8 * (1303 / 200 * uT) := by
        simp only [η', hL]; unfold etaRootBound; norm_num
      have hwsv : (isigmaScale (treeDegree 512) : ℝ) = 111301560193809557 := by simp [treeDegree, isigmaScale]
      rw [hη'v, hwsv] at hew
      have := key _ 109891 (10 ^ 21) 5301 hew (by unfold uT; norm_num)
        (by unfold uT scaleTol; norm_num)
        (FalconQ64.Cert.ExpPoly.le_two_rpow_of_nat 109891 (10 ^ 21) 5301 (by norm_num) (by decide +kernel))
      simpa using this
    · have hL : Nat.log2 (1024 / 2) = 9 := by
        rw [show (1024 / 2 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]
      unfold sigmaCanonBound; rw [ite_eq_right (by norm_num)]
      have hη'v : η' = 47774 / 10 ^ 20 + 9 * (1303 / 200 * uT) := by
        simp only [η', hL]; unfold etaRootBound; norm_num
      have hwsv : (isigmaScale (treeDegree 1024) : ℝ) = 109548670169493017 := by simp [treeDegree, isigmaScale]
      rw [hη'v, hwsv] at hew
      have := key _ 244159 (10 ^ 21) 5186 hew (by unfold uT; norm_num)
        (by unfold uT scaleTol; norm_num)
        (FalconQ64.Cert.ExpPoly.le_two_rpow_of_nat 244159 (10 ^ 21) 5186 (by norm_num) (by decide +kernel))
      simpa using this
  have hew1 : ew < 1 := by
    by_contra h; push Not at h
    have hb : (1 + 12 * uT) * (1 + η' / 2 + η' ^ 2) - 1 + 12971 / 100 / (2 * isigmaScale (treeDegree n) * 12289) < 1 := by
      have : (12971 / 100 : ℝ) / (2 * isigmaScale (treeDegree n) * 12289) ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ isigmaScale (treeDegree n) := by rcases hn with rfl | rfl <;> norm_num [treeDegree, isigmaScale]
        nlinarith
      have hη'0 : 0 ≤ η' := by
        have : 0 ≤ etaRootBound n := by unfold etaRootBound; split_ifs <;> norm_num
        positivity
      unfold uT at *; nlinarith
    linarith
  have htol0 : 0 ≤ scaleTol n := by unfold scaleTol; split_ifs <;> norm_num
  have htol1 : scaleTol n ≤ 1 := by unfold scaleTol; split_ifs <;> norm_num
  set ρs := 2 ^ 64 / (isigmaScale (treeDegree n) : ℝ) / sigmaSig n
  refine ⟨?_, ?_, ?_⟩
  · have := te_sigma_rel (r.1 : ℝ) (isigmaScale (treeDegree n) * Real.sqrt D) ρs ew (scaleTol n)
      (sigmaSig n / Real.sqrt D) (by positivity) (by positivity) hew0 hew1 htol0 htol1 iw1 hsr
      (by simp only [ρs]; field_simp)
    calc _ ≤ (scaleTol n + ew) / (1 - ew) * (sigmaSig n / Real.sqrt D) := this
      _ < sigmaCanonBound n * (sigmaSig n / Real.sqrt D) :=
          mul_lt_mul_of_pos_right hcanon (by positivity)
  · have := te_sigma_rel (r.2 : ℝ) (isigmaScale (treeDegree n) * 12289 / Real.sqrt D) ρs ew (scaleTol n)
      (sigmaSig n * Real.sqrt D / 12289) (by positivity) (by positivity) hew0 hew1 htol0 htol1 iw2 hsr
      (by simp only [ρs]; field_simp)
    calc _ ≤ (scaleTol n + ew) / (1 - ew) * (sigmaSig n * Real.sqrt D / 12289) := this
      _ < sigmaCanonBound n * (sigmaSig n * Real.sqrt D / 12289) :=
          mul_lt_mul_of_pos_right hcanon (by positivity)
  · unfold sigmaCanonBound sigmaErrBound
    split_ifs
    · exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    · exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

/-- The non-strict form used by the original leaf estimates. -/
theorem leaf_sigma_error (n : ℕ) (hn : n = 512 ∨ n = 1024) (X : ℕ) (D η : ℝ)
    (hD1 : (12289 : ℝ) ^ 2 / 16823 ≤ D) (hD2 : D ≤ 16823) (hη0 : 0 ≤ η)
    (hη1 : η ≤ etaLevel (n / 2) (etaRootBound n) (Nat.log2 (n / 2)))
    (hX : |(X : ℝ) / 2 ^ 64 - D| ≤ η * D) :
    let r := InvSqrt.roundedLeafIsigmas X (isigmaScale (treeDegree n))
      (isigmaBounds (treeDegree n)).1 (isigmaBounds (treeDegree n)).2
    |2 ^ 64 / (r.1 : ℝ) - sigmaSig n / Real.sqrt D| ≤ sigmaCanonBound n * (sigmaSig n / Real.sqrt D) ∧
      |2 ^ 64 / (r.2 : ℝ) - sigmaSig n * Real.sqrt D / 12289| ≤
        sigmaCanonBound n * (sigmaSig n * Real.sqrt D / 12289) ∧
      sigmaCanonBound n < sigmaErrBound n := by
  obtain ⟨h₁, h₂, h₃⟩ := leaf_sigma_error_strict n hn X D η hD1 hD2 hη0 hη1 hX
  exact ⟨h₁.le, h₂.le, h₃⟩

/-! ### Helper lemmas for one node -/

/-- The ratio `(x−y)/(x+y)` of inputs within relative error `η` moves by at most `η/(1−η)`. -/
theorem te_ratio_pert (x y X Y η : ℝ) (hx : 0 < x) (hy : 0 < y) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hX : |X - x| ≤ η * x) (hY : |Y - y| ≤ η * y) :
    |(X - Y) / (X + Y) - (x - y) / (x + y)| ≤ η / (1 - η) := by
  rw [abs_le] at hX hY
  have hs : 0 < x + y := by linarith
  have hS : (1 - η) * (x + y) ≤ X + Y := by nlinarith
  have hS0 : 0 < X + Y := by nlinarith
  have e : (X - Y) / (X + Y) - (x - y) / (x + y) = 2 * (X * y - x * Y) / ((X + Y) * (x + y)) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (X + Y) * (x + y)),
    div_le_div_iff₀ (by positivity) (by linarith)]
  have hnum : |2 * (X * y - x * Y)| ≤ 4 * η * x * y := by
    have : X * y - x * Y = (X - x) * y - x * (Y - y) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : |(X - x) * y - x * (Y - y)| ≤ 2 * η * x * y := by
      rw [abs_le]; constructor <;> nlinarith
    linarith
  have hxy : 4 * x * y ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  calc |2 * (X * y - x * Y)| * (1 - η) ≤ 4 * η * x * y * (1 - η) :=
        mul_le_mul_of_nonneg_right hnum (by linarith)
    _ ≤ η * ((1 - η) * (x + y) * (x + y)) := by
        nlinarith [mul_le_mul_of_nonneg_left hxy (mul_nonneg hη0 (show (0 : ℝ) ≤ 1 - η by linarith))]
    _ ≤ η * ((X + Y) * (x + y)) := by
        apply mul_le_mul_of_nonneg_left _ hη0
        exact mul_le_mul_of_nonneg_right hS hs.le

/-! ### Internal multipliers -/

/-- One node, split into its two error sources (the center-error proof uses the complex-multiplier
form): with `ρ = sgn(X − Y)·T/H` the signed computed ratio (`T = pairRatio X Y`, sign `−1` iff
`X < Y`), (i) the ratio error `|ρ − (x−y)/(x+y)| ≤ η/(1−η) + 2u` (input perturbation and
Proposition `prop:newton-work`), and (ii) the storage error `|stored − ρ·phase/H| ≤ 2^c u/2` (one rounding to the
cell of `64 − c` fractional bits). -/
theorem node_split_error (X Y : ℕ) (hx1 : 16 * 2 ^ 64 < X) (hx2 : X < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < Y) (hy2 : Y < 2 ^ 88) (x y η : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2 ^ 50)
    (hX : |(X : ℝ) / 2 ^ 64 - x| ≤ η * x) (hY : |(Y : ℝ) / 2 ^ 64 - y| ≤ η * y)
    (phase : ℤ) (hp1 : -2 ^ 64 < phase) (hp2 : phase < 2 ^ 64) (c : ℕ) (hc : c ≤ 1) :
    |(if X < Y then -1 else 1 : ℝ) * (pairRatio X Y : ℝ) / 2 ^ 64 - (x - y) / (x + y)| ≤
        η / (1 - η) + 13 * uT ∧
      |(asSigned 128 (nodeWord (pairSwap X Y) (pairRatio X Y) phase c) : ℝ) / 2 ^ (64 - c) -
          (if X < Y then -1 else 1 : ℝ) * (pairRatio X Y : ℝ) / 2 ^ 64 * ((phase : ℝ) / 2 ^ 64)| ≤
        2 ^ c * uT / 2 := by
  have hu := te_uT_pos
  have hη2 : η ≤ 1 / 2 := le_trans hη1 (by norm_num)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  set s : ℝ := if X < Y then -1 else 1 with hsdef
  constructor
  · -- ratio error
    have hpert := te_ratio_pert x y ((X : ℝ) / 2 ^ 64) ((Y : ℝ) / 2 ^ 64) η hx hy hη0 hη2 hX hY
    have er : ((X : ℝ) / 2 ^ 64 - Y / 2 ^ 64) / (X / 2 ^ 64 + Y / 2 ^ 64) = (X - Y) / (X + Y) := by
      field_simp
    rw [er] at hpert
    have hq : |s * (pairRatio X Y : ℝ) / 2 ^ 64 - (X - Y) / (X + Y)| ≤ 13 * uT := by
      by_cases hxy : X = Y
      · subst hxy
        rw [pair_ratio_eq_zero X hx1 hx2]; simp; positivity
      have hb := pair_rounding_bound_paper X Y hx1 hx2 hy1 hy2 hxy
      have hb1 : -(13 / 2 ^ 64 : ℝ) < (pairRatio X Y : ℝ) / 2 ^ 64 - |(X : ℝ) - Y| / ((X : ℝ) + Y) := by
        have := (Rat.cast_lt (K := ℝ)).mpr hb.1; push_cast at this; exact this
      have hb2 : (pairRatio X Y : ℝ) / 2 ^ 64 - |(X : ℝ) - Y| / ((X : ℝ) + Y) < 2 / 2 ^ 64 := by
        have := (Rat.cast_lt (K := ℝ)).mpr hb.2; push_cast at this; exact this
      have hsabs : s * (|(X : ℝ) - Y| / ((X : ℝ) + Y)) = (X - Y) / (X + Y) := by
        rw [hsdef]
        split_ifs with h
        · have : (X : ℝ) < Y := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; ring
        · have : (Y : ℝ) ≤ X := by exact_mod_cast (not_lt.1 h)
          rw [abs_of_nonneg (by linarith)]; ring
      have hsq : |s| = 1 := by rw [hsdef]; split_ifs <;> simp
      have : s * (pairRatio X Y : ℝ) / 2 ^ 64 - (X - Y) / (X + Y) =
          s * ((pairRatio X Y : ℝ) / 2 ^ 64 - |(X : ℝ) - Y| / ((X : ℝ) + Y)) := by
        rw [mul_sub, hsabs]; ring
      rw [this, abs_mul, hsq, one_mul, abs_le]
      unfold uT; constructor <;> linarith
    calc |s * (pairRatio X Y : ℝ) / 2 ^ 64 - (x - y) / (x + y)|
        ≤ |s * (pairRatio X Y : ℝ) / 2 ^ 64 - (X - Y) / (X + Y)| +
          |((X : ℝ) - Y) / (X + Y) - (x - y) / (x + y)| := abs_sub_le _ _ _
      _ ≤ 13 * uT + η / (1 - η) := add_le_add hq hpert
      _ = η / (1 - η) + 13 * uT := by ring
  · -- storage error
    have hv := pair_node_value X Y phase c hx1 hx2 hy1 hy2 hp1 hp2 hc
    set q : ℚ := ((if decide (X < Y) = decide (phase < 0) then 1 else -1 : ℤ) * |phase| *
      (pairRatio X Y : ℤ) : ℚ) / 2 ^ (64 + c) with hqdef
    set z := asSigned 128 (nodeWord (pairSwap X Y) (pairRatio X Y) phase c)
    have hz1 : (z : ℚ) ≤ q + 1 / 2 := by rw [hv]; exact Int.floor_le _
    have hz2 : q + 1 / 2 < (z : ℚ) + 1 := by rw [hv]; exact Int.lt_floor_add_one _
    have hz1' : (z : ℝ) ≤ (q : ℝ) + 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr hz1; push_cast at this; exact this
    have hz2' : (q : ℝ) + 1 / 2 < (z : ℝ) + 1 := by
      have := (Rat.cast_lt (K := ℝ)).mpr hz2; push_cast at this; exact this
    have hsg : ((if decide (X < Y) = decide (phase < 0) then 1 else -1 : ℤ) : ℝ) * |(phase : ℝ)| =
        s * phase := by
      rw [hsdef]
      by_cases h1 : X < Y <;> by_cases h2 : phase < 0
      · simp [h1, h2, abs_of_neg (show (phase : ℝ) < 0 by exact_mod_cast h2)]
      · simp [h1, h2, abs_of_nonneg (show (0 : ℝ) ≤ phase by exact_mod_cast (not_lt.1 h2))]
      · simp [h1, h2, abs_of_neg (show (phase : ℝ) < 0 by exact_mod_cast h2)]
      · simp [h1, h2, abs_of_nonneg (show (0 : ℝ) ≤ phase by exact_mod_cast (not_lt.1 h2))]
    have hqv : (q : ℝ) / 2 ^ (64 - c) = s * (pairRatio X Y : ℝ) / 2 ^ 64 * ((phase : ℝ) / 2 ^ 64) := by
      rw [hqdef]
      push_cast
      have hpow : (2 : ℝ) ^ (64 + c) * 2 ^ (64 - c) = 2 ^ 64 * 2 ^ 64 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [div_div, hpow, hsdef]
      by_cases h1 : X < Y <;> by_cases h2 : phase < 0
      · have ha : |(phase : ℝ)| = -phase := abs_of_neg (by exact_mod_cast h2)
        simp [h1, h2, ha]; field_simp
      · have ha : |(phase : ℝ)| = phase := abs_of_nonneg (by exact_mod_cast (not_lt.1 h2))
        simp [h1, h2, ha]; field_simp
      · have ha : |(phase : ℝ)| = -phase := abs_of_neg (by exact_mod_cast h2)
        simp [h1, h2, ha]; field_simp
      · have ha : |(phase : ℝ)| = phase := abs_of_nonneg (by exact_mod_cast (not_lt.1 h2))
        simp [h1, h2, ha]; field_simp
    have hcell : (0 : ℝ) < 2 ^ (64 - c) := by positivity
    have e : (z : ℝ) / 2 ^ (64 - c) - s * (pairRatio X Y : ℝ) / 2 ^ 64 * ((phase : ℝ) / 2 ^ 64) =
        ((z : ℝ) - q) / 2 ^ (64 - c) := by rw [← hqv]; ring
    rw [e, abs_div, abs_of_pos hcell, div_le_iff₀ hcell]
    have habs : |(z : ℝ) - q| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have hpc : (2 : ℝ) ^ c * uT / 2 * 2 ^ (64 - c) = 1 / 2 := by
      unfold uT
      have : (2 : ℝ) ^ c * 2 ^ (64 - c) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
      field_simp
      linarith
    rw [hpc]; exact habs

/-- One node (§`sec:expansion-word-ranges`, Table `tab:prep-errors`): with inputs within relative error `η` of ideal
values `x, y` and a phase word within `3u/4` of a factor `κ`, `|κ| ≤ 1`, the stored coefficient
(scale `2^(64−c)`) differs from `r κ = (x−y)/(x+y) κ` by at most
`η/(1−η) + 3u + 2^c u/2` (input ratio, quotient `< 2u` and projection `3u/4` together `≤ 3u`,
half a cell). -/
theorem node_local_error (X Y : ℕ) (hx1 : 16 * 2 ^ 64 < X) (hx2 : X < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < Y) (hy2 : Y < 2 ^ 88) (x y η : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2 ^ 50)
    (hX : |(X : ℝ) / 2 ^ 64 - x| ≤ η * x) (hY : |(Y : ℝ) / 2 ^ 64 - y| ≤ η * y)
    (phase : ℤ) (hp1 : -2 ^ 64 < phase) (hp2 : phase < 2 ^ 64) (κ : ℝ)
    (hκ : |(phase : ℝ) / 2 ^ 64 - κ| ≤ 3 / 4 * uT) (hκ1 : |κ| ≤ 1) (c : ℕ) (hc : c ≤ 1) :
    |(asSigned 128 (nodeWord (pairSwap X Y) (pairRatio X Y) phase c) : ℝ) / 2 ^ (64 - c) -
        (x - y) / (x + y) * κ| ≤ η / (1 - η) + 14 * uT + 2 ^ c * uT / 2 := by
  have hu := te_uT_pos
  obtain ⟨h1, h2⟩ := node_split_error X Y hx1 hx2 hy1 hy2 x y η hx hy hη0 hη1 hX hY phase hp1 hp2 c hc
  set ρ := (if X < Y then -1 else 1 : ℝ) * (pairRatio X Y : ℝ) / 2 ^ 64 with hρdef
  have hρ : |ρ| ≤ 1 := by
    have hT := pair_ratio_lt X Y hx1 hx2 hy1 hy2
    have hTr : ((pairRatio X Y : ℕ) : ℝ) + 2 < 2 ^ 64 := by exact_mod_cast hT
    have hT0 : (0 : ℝ) ≤ (pairRatio X Y : ℕ) := Nat.cast_nonneg _
    rw [hρdef, abs_div, abs_mul, div_le_one (by positivity)]
    have : |(if X < Y then -1 else 1 : ℝ)| = 1 := by split_ifs <;> simp
    rw [this, one_mul, abs_of_nonneg hT0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; linarith
  have hfr : 0 ≤ η / (1 - η) := div_nonneg hη0 (by
    have : η ≤ 1 / 2 := le_trans hη1 (by norm_num); linarith)
  have e : (asSigned 128 (nodeWord (pairSwap X Y) (pairRatio X Y) phase c) : ℝ) / 2 ^ (64 - c) -
      (x - y) / (x + y) * κ =
      ((asSigned 128 (nodeWord (pairSwap X Y) (pairRatio X Y) phase c) : ℝ) / 2 ^ (64 - c) -
        ρ * ((phase : ℝ) / 2 ^ 64)) + ρ * ((phase : ℝ) / 2 ^ 64 - κ) +
      (ρ - (x - y) / (x + y)) * κ := by ring
  rw [e]
  have t2 : |ρ * ((phase : ℝ) / 2 ^ 64 - κ)| ≤ 3 / 4 * uT := by
    rw [abs_mul]
    calc |ρ| * |(phase : ℝ) / 2 ^ 64 - κ| ≤ 1 * (3 / 4 * uT) :=
          mul_le_mul hρ hκ (abs_nonneg _) (by norm_num)
      _ = 3 / 4 * uT := one_mul _
  have t3 : |(ρ - (x - y) / (x + y)) * κ| ≤ η / (1 - η) + 13 * uT := by
    rw [abs_mul]
    calc |ρ - (x - y) / (x + y)| * |κ| ≤ (η / (1 - η) + 13 * uT) * 1 :=
          mul_le_mul h1 hκ1 (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have t1 : |(asSigned 128 (nodeWord (pairSwap X Y) (pairRatio X Y) phase c) : ℝ) / 2 ^ (64 - c) -
      ρ * ((phase : ℝ) / 2 ^ 64)| ≤ 2 ^ c * uT / 2 := h2
  calc _ ≤ |(asSigned 128 (nodeWord (pairSwap X Y) (pairRatio X Y) phase c) : ℝ) / 2 ^ (64 - c) -
        ρ * ((phase : ℝ) / 2 ^ 64)| + |ρ * ((phase : ℝ) / 2 ^ 64 - κ)| +
        |(ρ - (x - y) / (x + y)) * κ| := abs_add_three _ _ _
    _ ≤ 2 ^ c * uT / 2 + 3 / 4 * uT + (η / (1 - η) + 13 * uT) := by linarith
    _ ≤ η / (1 - η) + 14 * uT + 2 ^ c * uT / 2 := by linarith

/-- The numbers of Table `tab:prep-errors`: at every node level `d ≤ L − 2` the local bound with
`η = etaLevel N (etaRootBound n) d` is at most `2^-52.04` / `2^-50.88` (both layouts). -/
theorem node_error_numeric (n : ℕ) (hn : n = 512 ∨ n = 1024) (c : ℕ) (hc : c ≤ 1) (d : ℕ)
    (hd : d + 2 ≤ Nat.log2 n) :
    etaLevel (n / 2) (etaRootBound n) d / (1 - etaLevel (n / 2) (etaRootBound n) d) + 14 * uT +
      2 ^ c * uT / 2 ≤ nodeErrBound n := by
  have hu := te_uT_pos
  have hc2 : (2 : ℝ) ^ c ≤ 2 := by interval_cases c <;> norm_num
  have key : ∀ (E B : ℚ) (k : ℕ), 0 ≤ (E : ℝ) → (E : ℝ) ≤ 1 / 2 →
      etaLevel (n / 2) (etaRootBound n) d ≤ E →
      (E : ℝ) / (1 - E) + 14 * uT + 2 * uT / 2 ≤ B →
      (B : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ) / 100) →
      etaLevel (n / 2) (etaRootBound n) d / (1 - etaLevel (n / 2) (etaRootBound n) d) + 14 * uT +
        2 ^ c * uT / 2 ≤ (2 : ℝ) ^ (-(k : ℝ) / 100) := by
    intro E B k hE0 hE1 hle hB hBk
    have hn0 : 0 ≤ etaLevel (n / 2) (etaRootBound n) d := by
      rcases hn with rfl | rfl
      · exact (te_etaLevel_le 256 (by norm_num) _ (by unfold etaRootBound; norm_num)
          (by unfold etaRootBound; norm_num) d (by
            have : Nat.log2 512 = 9 := by
              rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]
            omega)).1
      · exact (te_etaLevel_le 512 (by norm_num) _ (by unfold etaRootBound; norm_num)
          (by unfold etaRootBound; norm_num) d (by
            have : Nat.log2 1024 = 10 := by
              rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log2_two_pow]
            omega)).1
    have h1 : etaLevel (n / 2) (etaRootBound n) d / (1 - etaLevel (n / 2) (etaRootBound n) d) ≤
        (E : ℝ) / (1 - E) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h2 : 2 ^ c * uT / 2 ≤ 2 * uT / 2 := by
      have := mul_le_mul_of_nonneg_right hc2 hu.le; linarith
    linarith
  rcases hn with rfl | rfl
  · have hl : Nat.log2 512 = 9 := by rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]
    have hE := (te_etaLevel_le 256 (by norm_num) (etaRootBound 512) (by unfold etaRootBound; norm_num)
      (by unfold etaRootBound; norm_num) d (by omega)).2
    have hd' : (d : ℝ) ≤ 7 := by exact_mod_cast (show d ≤ 7 by omega)
    have hB := FalconQ64.Cert.ExpPoly.le_two_rpow_of_nat 21525 (10 ^ 20) 5204 (by norm_num) (by decide +kernel)
    unfold nodeErrBound
    rw [ite_eq_left rfl]
    have := key (21196 / 10 ^ 20 + 7 * (1303 / 200 / 2 ^ 64)) (21525 / 10 ^ 20) 5204
      (by norm_num) (by norm_num)
      (by
        have hb : etaRootBound 512 = 21196 / 10 ^ 20 := by unfold etaRootBound; norm_num
        refine hE.trans ?_
        rw [hb]; push_cast; unfold uT; nlinarith)
      (by unfold uT; push_cast; norm_num)
      (by norm_num at hB ⊢; exact hB)
    simpa using this
  · have hl : Nat.log2 1024 = 10 := by rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log2_two_pow]
    have hE := (te_etaLevel_le 512 (by norm_num) (etaRootBound 1024) (by unfold etaRootBound; norm_num)
      (by unfold etaRootBound; norm_num) d (by omega)).2
    have hd' : (d : ℝ) ≤ 8 := by exact_mod_cast (show d ≤ 8 by omega)
    have hB := FalconQ64.Cert.ExpPoly.le_two_rpow_of_nat 48138 (10 ^ 20) 5088 (by norm_num) (by decide +kernel)
    unfold nodeErrBound
    rw [ite_eq_right (by norm_num)]
    have := key (47774 / 10 ^ 20 + 8 * (1303 / 200 / 2 ^ 64)) (48138 / 10 ^ 20) 5088
      (by norm_num) (by norm_num)
      (by
        have hb : etaRootBound 1024 = 47774 / 10 ^ 20 := by unfold etaRootBound; norm_num
        refine hE.trans ?_
        rw [hb]; push_cast; unfold uT; nlinarith)
      (by unfold uT; push_cast; norm_num)
      (by norm_num at hB ⊢; exact hB)
    simpa using this

/-! ### Helper lemmas for the assembled forms -/

theorem te_deg_facts (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    ∃ L, n / 2 = 2 ^ L ∧ Nat.log2 n = L + 1 ∧ Nat.log2 (n / 2) = L ∧ 1 ≤ L ∧ L ≤ 9 ∧ n = 2 ^ (L + 1) := by
  rcases hn with rfl | rfl
  · refine ⟨8, by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
    · rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]
    · rw [show (512 / 2 : ℕ) = 2 ^ 8 by norm_num, Nat.log2_two_pow]
  · refine ⟨9, by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
    · rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log2_two_pow]
    · rw [show (1024 / 2 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]

/-- The admitted root words as the work array of level 0, with the root error. -/
theorem te_root_cur (diag : List ℤ) (hadm : ∀ x ∈ diag, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88) (i : ℕ) :
    ((diag.map (fun x => (checkDiagonal x).1)).getD i 0 : ℝ) = (diag.getD i 0 : ℝ) := by
  rcases lt_or_ge i diag.length with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
    have hm := hadm _ (List.getElem_mem h)
    rw [checkDiagonal_eq _ (by omega) (by omega), ite_eq_left hm]
    simp only []
    have : (0 : ℤ) ≤ diag[i] := by omega
    exact_mod_cast Int.toNat_of_nonneg this
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ h]; simp

theorem te_cur_admitted (diag : List ℤ) (hadm : ∀ x ∈ diag, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88) :
    ∀ x ∈ diag.map (fun x => (checkDiagonal x).1), 16 * 2 ^ 64 < x ∧ x < 2 ^ 88 := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  have := hadm d hd
  rw [checkDiagonal_eq d (by omega) (by omega), ite_eq_left this]
  simp only []
  omega

/-! ### Assembled forms for Theorem `thm:admission` (`Guarantee.node_error`, `sigma_range`, `sigma_error`) -/

/-- Every stored internal coefficient of `buildLayout` is within `2^-52.04` / `2^-50.88` of the
ideal `r κ` (`nodeSlot`, `NodeIndex`; `idealCoeff`), for every `κ` within `3u/4` of
the phase words. -/
theorem tree_node_error (n : ℕ) (hn : n = 512 ∨ n = 1024) (phase : ℕ → ℤ)
    (hP : ∀ i < 512, -(2 : ℤ) ^ 64 < phase i ∧ phase i < 2 ^ 64) (kappa : ℕ → ℝ)
    (hκ : ∀ i, 1 ≤ i → i < 512 → |(phase i : ℝ) / 2 ^ 64 - kappa i| ≤ 3 / 4 * uT ∧ |kappa i| ≤ 1)
    (compact : Bool) (a : ℕ → ℝ) (ha : ∀ i < n / 2, 0 < a i)
    (hS : ∑ i ∈ Finset.range (n / 2), a i ≤ (n / 2 : ℕ) * 16823)
    (hT : ∑ i ∈ Finset.range (n / 2), (12289 : ℝ) ^ 2 / a i ≤ (n / 2 : ℕ) * 16823)
    (diag : List ℤ) (hlen : diag.length = n / 2) (hadm : ∀ x ∈ diag, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88)
    (e0 : ℝ) (he0 : 0 ≤ e0) (he1 : e0 ≤ etaRootBound n)
    (hroot : ∀ i < n / 2, |(diag.getD i 0 : ℝ) / 2 ^ 64 - a i| ≤ e0 * a i)
    (d p j : ℕ) (hidx : Math.Storage.NodeIndex (Nat.log2 n) d p j) :
    |(asSigned 128 ((buildLayout phase compact diag).nodes.getD (nodeSlot (Nat.log2 n) d p j) 0) : ℝ)
        / nodeScale compact - idealCoeff kappa a (n / 2) d p j| ≤ nodeErrBound n := by
  have hu := te_uT_pos
  obtain ⟨L, hn2, hlog, _, hL1, hL9, _⟩ := te_deg_facts n hn
  rw [hlog] at hidx ⊢
  have hidx' := hidx
  obtain ⟨hd, hp, hj⟩ := hidx
  have hN : (2 : ℝ) ^ L = ((n / 2 : ℕ) : ℝ) := by rw [hn2]; push_cast; ring
  rw [hn2] at ha hlen hroot hS hT ⊢
  push_cast at hS hT
  set c := if compact then 1 else 0 with hcdef
  have hc : c ≤ 1 := by rw [hcdef]; split_ifs <;> omega
  set cur := diag.map (fun x => (checkDiagonal x).1)
  have hcur : cur.length = 2 ^ L := by simp [cur, hlen]
  have hcadm := te_cur_admitted diag hadm
  have hroot' : ∀ i < 2 ^ L, |(cur.getD i 0 : ℝ) / 2 ^ 64 - a i| ≤ e0 * a i := fun i hi => by
    rw [te_root_cur diag hadm i]; exact hroot i hi
  have he1' : e0 ≤ 1 / 2 ^ 50 := le_trans he1 (by unfold etaRootBound; split_ifs <;> norm_num)
  -- the node word through `buildLayout_node`
  rw [buildLayout_node phase compact diag L hlen hL1 d p j hidx']
  set w := 2 ^ L / 2 ^ (d + 1) with hwdef
  have hdL : d < L := by omega
  have hw : 0 < w := by rw [hwdef, tl_pow_div L (d + 1) (by omega)]; positivity
  have hj' : j < w := by
    have : 2 ^ (L + 1) / 2 ^ (d + 2) = w := by
      rw [hwdef, tl_pow_div _ _ (by omega), tl_pow_div _ _ (by omega)]; congr 1; omega
    omega
  have hsz : 2 ^ d * (2 * w) = 2 ^ L := tl_level_size L d hdL
  have hidx1 : 2 * p * w + 2 * j + 1 < 2 ^ L := by
    have : (p + 1) * (2 * w) ≤ 2 ^ d * (2 * w) := Nat.mul_le_mul_right _ hp
    nlinarith
  obtain ⟨_, hadmW⟩ := workAt_admitted phase c L cur hcur hcadm d (by omega)
  have hlenW := workAt_length phase c L cur hcur d (by omega)
  set W := workAt phase c (2 ^ L) cur d
  have hgetW : ∀ k < 2 ^ L, 16 * 2 ^ 64 < W.getD k 0 ∧ W.getD k 0 < 2 ^ 88 := fun k hk => by
    apply hadmW; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  obtain ⟨a1, a2⟩ := hgetW (2 * p * w + 2 * j) (by omega)
  obtain ⟨b1, b2⟩ := hgetW (2 * p * w + 2 * j + 1) hidx1
  set x := idealLevel a (2 ^ L) d (2 * p * w + 2 * j)
  set y := idealLevel a (2 ^ L) d (2 * p * w + 2 * j + 1)
  have hkpos : (0 : ℝ) < ((2 ^ L / 2 ^ d : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 ^ L / 2 ^ d by rw [tl_pow_div L d (by omega)]; positivity)
  have hS' : ∑ i ∈ Finset.range (2 ^ L), a i ≤ 2 ^ L * 16823 := by exact_mod_cast hS
  have hT' : ∑ i ∈ Finset.range (2 ^ L), (12289 : ℝ) ^ 2 / a i ≤ 2 ^ L * 16823 := by exact_mod_cast hT
  have hx : 0 < x := lt_of_lt_of_le (by positivity)
    (idealLevel_bounds a L ha hS' hT' d (by omega) (2 * p * w + 2 * j) (by omega)).1
  have hy : 0 < y := lt_of_lt_of_le (by positivity)
    (idealLevel_bounds a L ha hS' hT' d (by omega) (2 * p * w + 2 * j + 1) hidx1).1
  have hX := tree_error phase c L hL1 hL9 a ha hS' hT' cur hcur hcadm e0 he0 he1' hroot' d (by omega)
    (2 * p * w + 2 * j) (by omega)
  have hY := tree_error phase c L hL1 hL9 a ha hS' hT' cur hcur hcadm e0 he0 he1' hroot' d (by omega) _ hidx1
  -- level error bounds
  have hN512 : 2 ^ L ≤ 512 := by
    calc 2 ^ L ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hL9
      _ = 512 := by norm_num
  obtain ⟨hη0, hηlin⟩ := te_etaLevel_le (2 ^ L) hN512 e0 he0 he1' d (by omega)
  have hηsmall : etaLevel (2 ^ L) e0 d ≤ 1 / 2 ^ 50 := by
    have h2 : (d : ℝ) * (1303 / 200 * uT) ≤ 9 * (1303 / 200 * uT) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ 9 by omega)) (by positivity)
    have h1 : e0 ≤ 47774 / 10 ^ 20 := le_trans he1 (by unfold etaRootBound; split_ifs <;> norm_num)
    have h3 : (47774 : ℝ) / 10 ^ 20 + 9 * (1303 / 200 * uT) ≤ 1 / 2 ^ 50 := by unfold uT; norm_num
    linarith
  -- phase index
  have hph : w + j < 512 := by
    have : w * 2 ≤ 2 ^ L := by
      have := tl_level_size L d hdL
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      nlinarith
    omega
  obtain ⟨hκ1, hκ2⟩ := hκ (w + j) (by omega) hph
  have hloc := node_local_error _ _ a1 a2 b1 b2 x y (etaLevel (2 ^ L) e0 d) hx hy hη0 hηsmall hX hY
    (phase (w + j)) (hP _ hph).1 (hP _ hph).2 (kappa (w + j)) hκ1 hκ2 c hc
  -- compare with the numeric level bound
  have hmono := etaLevel_mono (2 ^ L) e0 (etaRootBound n) he0 he1 d
  have hnum := node_error_numeric n hn c hc d (by rw [hlog]; omega)
  rw [hn2] at hnum
  have hscale : nodeScale compact = 2 ^ (64 - c) := by
    rw [hcdef]; unfold nodeScale; split_ifs <;> norm_num
  rw [hscale]
  have hcoef : idealCoeff kappa a (2 ^ L) d p j = (x - y) / (x + y) * kappa (w + j) := rfl
  rw [hcoef]
  have hfrac : etaLevel (2 ^ L) e0 d / (1 - etaLevel (2 ^ L) e0 d) ≤
      etaLevel (2 ^ L) (etaRootBound n) d / (1 - etaLevel (2 ^ L) (etaRootBound n) d) := by
    have hb : etaLevel (2 ^ L) (etaRootBound n) d ≤ 1 / 2 := by
      obtain ⟨_, hb⟩ := te_etaLevel_le (2 ^ L) hN512 (etaRootBound n)
        (by unfold etaRootBound; split_ifs <;> norm_num) (by unfold etaRootBound; split_ifs <;> norm_num) d (by omega)
      have h2 : (d : ℝ) * (1303 / 200 * uT) ≤ 9 * (1303 / 200 * uT) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ 9 by omega)) (by positivity)
      have h1 : etaRootBound n ≤ 47774 / 10 ^ 20 := by unfold etaRootBound; split_ifs <;> norm_num
      have h3 : (47774 : ℝ) / 10 ^ 20 + 9 * (1303 / 200 * uT) ≤ 1 / 2 := by unfold uT; norm_num
      linarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hroundpair : (roundedPair (W.getD (2 * p * w + 2 * j) 0) (W.getD (2 * p * w + 2 * j + 1) 0)
      (phase (w + j)) c).2.2 = nodeWord (pairSwap (W.getD (2 * p * w + 2 * j) 0)
        (W.getD (2 * p * w + 2 * j + 1) 0)) (pairRatio (W.getD (2 * p * w + 2 * j) 0)
        (W.getD (2 * p * w + 2 * j + 1) 0)) (phase (w + j)) c := rfl
  rw [hroundpair]
  linarith

/-- Every leaf standard deviation of `buildLayout` lies in `[1.27, 1.821]` and has relative error below
`2^-52` / `2^-51` against `idealLeafSigma` (direct slot `p`: `σ_sig/√D`, mirror slot
`n − 1 − p`: `σ_sig √D/q`). -/
theorem tree_leaf_sigma_strict (n : ℕ) (hn : n = 512 ∨ n = 1024) (phase : ℕ → ℤ) (compact : Bool)
    (a : ℕ → ℝ) (ha : ∀ i < n / 2, 0 < a i)
    (hS : ∑ i ∈ Finset.range (n / 2), a i ≤ (n / 2 : ℕ) * 16823)
    (hT : ∑ i ∈ Finset.range (n / 2), (12289 : ℝ) ^ 2 / a i ≤ (n / 2 : ℕ) * 16823)
    (diag : List ℤ) (hlen : diag.length = n / 2) (hadm : ∀ x ∈ diag, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88)
    (e0 : ℝ) (he0 : 0 ≤ e0) (he1 : e0 ≤ etaRootBound n)
    (hroot : ∀ i < n / 2, |(diag.getD i 0 : ℝ) / 2 ^ 64 - a i| ≤ e0 * a i)
    (i : ℕ) (hi : i < n) :
    ((127 : ℝ) / 100 ≤ 2 ^ 64 / ((buildLayout phase compact diag).leaves.getD i 0 : ℝ) ∧
      2 ^ 64 / ((buildLayout phase compact diag).leaves.getD i 0 : ℝ) ≤ 1821 / 1000) ∧
    |2 ^ 64 / ((buildLayout phase compact diag).leaves.getD i 0 : ℝ) - idealLeafSigma a n i| <
      sigmaErrBound n * idealLeafSigma a n i ∧
    |2 ^ 64 / ((buildLayout phase compact diag).leaves.getD i 0 : ℝ) - idealLeafSigma a n i| <
      sigmaCanonBound n * idealLeafSigma a n i := by
  have hu := te_uT_pos
  obtain ⟨L, hn2, hlog, hlog2, hL1, hL9, hnL⟩ := te_deg_facts n hn
  rw [hn2] at ha hlen hroot hS hT
  push_cast at hS hT
  set c := if compact then 1 else 0 with hcdef
  set cur := diag.map (fun x => (checkDiagonal x).1)
  have hcur : cur.length = 2 ^ L := by simp [cur, hlen]
  have hcadm := te_cur_admitted diag hadm
  have hroot' : ∀ i < 2 ^ L, |(cur.getD i 0 : ℝ) / 2 ^ 64 - a i| ≤ e0 * a i := fun i hi => by
    rw [te_root_cur diag hadm i]; exact hroot i hi
  have he1' : e0 ≤ 1 / 2 ^ 50 := le_trans he1 (by unfold etaRootBound; split_ifs <;> norm_num)
  have hS' : ∑ i ∈ Finset.range (2 ^ L), a i ≤ 2 ^ L * 16823 := by exact_mod_cast hS
  have hT' : ∑ i ∈ Finset.range (2 ^ L), (12289 : ℝ) ^ 2 / a i ≤ 2 ^ L * 16823 := by exact_mod_cast hT
  -- the leaf position p and the slot
  set p := if i < 2 ^ L then i else 2 ^ (L + 1) - 1 - i with hpdef
  have hp : p < 2 ^ L := by
    rw [hpdef]; split_ifs with h
    · exact h
    · rw [hnL] at hi; rw [pow_succ] at hi ⊢; omega
  have hleaf := buildLayout_leaf phase compact diag L hlen p hp
  simp only [] at hleaf
  obtain ⟨hl1, hl2⟩ := hleaf
  set X := (workAt phase c (2 ^ L) cur L).getD p 0
  -- the ideal leaf
  set D := idealLevel a (2 ^ L) L p
  have hk1 : ((2 ^ L / 2 ^ L : ℕ) : ℝ) = 1 := by rw [Nat.div_self (by positivity)]; norm_num
  obtain ⟨hD1, hD2⟩ := idealLevel_bounds a L ha hS' hT' L le_rfl p hp
  rw [hk1] at hD1 hD2
  simp only [one_mul] at hD1 hD2
  have hX := tree_error phase c L hL1 hL9 a ha hS' hT' cur hcur hcadm e0 he0 he1' hroot' L le_rfl p hp
  have hmono := etaLevel_mono (2 ^ L) e0 (etaRootBound n) he0 he1 L
  have hη0 : 0 ≤ etaLevel (2 ^ L) e0 L := (te_etaLevel_le (2 ^ L) (by
      calc 2 ^ L ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hL9
        _ = 512 := by norm_num) e0 he0 he1' L (by omega)).1
  have hlwe := leaf_sigma_error_strict n hn X D (etaLevel (2 ^ L) e0 L) hD1 hD2 hη0
    (by rw [hn2, Nat.log2_two_pow]; exact hmono) hX
  simp only [] at hlwe
  obtain ⟨w1, w2, wlt⟩ := hlwe
  have hrange := sigma_range_clamp n hn X
  simp only [] at hrange
  have hdeg : treeDegree (2 ^ (L + 1)) = treeDegree n := by rw [hnL]
  rw [hdeg] at hl1 hl2
  have hσ0 : 0 < sigmaSig n := by
    unfold sigmaSig
    have h4 : (1 : ℝ) < 4 * (n : ℝ) * (1 + Real.sqrt ((n : ℝ) / 4 * 2 ^ 64)) := by
      have : (1 : ℝ) ≤ n := by rcases hn with rfl | rfl <;> norm_num
      have := Real.sqrt_nonneg ((n : ℝ) / 4 * 2 ^ 64)
      nlinarith
    have := Real.log_pos h4
    have := Real.sqrt_pos.2 (show (0 : ℝ) < 12289 by norm_num)
    have := Real.sqrt_pos.2 (show 0 < Real.log (4 * (n : ℝ) * (1 + Real.sqrt ((n : ℝ) / 4 * 2 ^ 64))) /
      (2 * Real.pi ^ 2) by positivity)
    positivity
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num) hD1
  have hsD := Real.sqrt_pos.2 hD0
  have hleafD : idealLeaf a (n / 2) p = D := by
    unfold idealLeaf; rw [hn2, Nat.log2_two_pow]
  by_cases hi2 : i < 2 ^ L
  · have hpi : p = i := by rw [hpdef, ite_eq_left hi2]
    have hw : idealLeafSigma a n i = sigmaSig n / Real.sqrt D := by
      unfold idealLeafSigma; rw [ite_eq_left (by rw [hn2]; exact hi2), ← hpi, hleafD]
    rw [hw, ← hpi, hl1]
    refine ⟨hrange.1, lt_trans w1 ?_, w1⟩
    exact mul_lt_mul_of_pos_right wlt (by positivity)
  · have hpi : p = 2 ^ (L + 1) - 1 - i := by rw [hpdef, ite_eq_right hi2]
    have hii : i = 2 ^ (L + 1) - 1 - p := by
      rw [hpi]; rw [hnL] at hi; rw [pow_succ] at hi ⊢; omega
    have hw : idealLeafSigma a n i = sigmaSig n * Real.sqrt D / 12289 := by
      unfold idealLeafSigma
      rw [ite_eq_right (by rw [hn2]; exact hi2)]
      have : n - 1 - i = p := by rw [hpi, hnL]
      rw [this, hleafD]
    rw [hw, hii, hl2]
    refine ⟨hrange.2, lt_trans w2 ?_, w2⟩
    exact mul_lt_mul_of_pos_right wlt (by positivity)

/-- Non-strict projection retained for the original tree interface. -/
theorem tree_leaf_sigma (n : ℕ) (hn : n = 512 ∨ n = 1024) (phase : ℕ → ℤ) (compact : Bool)
    (a : ℕ → ℝ) (ha : ∀ i < n / 2, 0 < a i)
    (hS : ∑ i ∈ Finset.range (n / 2), a i ≤ (n / 2 : ℕ) * 16823)
    (hT : ∑ i ∈ Finset.range (n / 2), (12289 : ℝ) ^ 2 / a i ≤ (n / 2 : ℕ) * 16823)
    (diag : List ℤ) (hlen : diag.length = n / 2) (hadm : ∀ x ∈ diag, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88)
    (e0 : ℝ) (he0 : 0 ≤ e0) (he1 : e0 ≤ etaRootBound n)
    (hroot : ∀ i < n / 2, |(diag.getD i 0 : ℝ) / 2 ^ 64 - a i| ≤ e0 * a i)
    (i : ℕ) (hi : i < n) :
    ((127 : ℝ) / 100 ≤ 2 ^ 64 / ((buildLayout phase compact diag).leaves.getD i 0 : ℝ) ∧
      2 ^ 64 / ((buildLayout phase compact diag).leaves.getD i 0 : ℝ) ≤ 1821 / 1000) ∧
    |2 ^ 64 / ((buildLayout phase compact diag).leaves.getD i 0 : ℝ) - idealLeafSigma a n i| <
      sigmaErrBound n * idealLeafSigma a n i ∧
    |2 ^ 64 / ((buildLayout phase compact diag).leaves.getD i 0 : ℝ) - idealLeafSigma a n i| ≤
      sigmaCanonBound n * idealLeafSigma a n i := by
  obtain ⟨h₁, h₂, h₃⟩ := tree_leaf_sigma_strict n hn phase compact a ha hS hT diag hlen hadm
    e0 he0 he1 hroot i hi
  exact ⟨h₁, h₂, h₃.le⟩

end FalconQ64.Math
