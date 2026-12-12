/-
Center error, part 1: Lemma `lem:tree-sensitivity` (sensitivity of the diagonal recursion) and the
storage constants of the stored triangular map.

Paper: `online.tex`
* §`sec:online-multiplier` ("Accumulation of multiplier errors"):
  `J_v = 2 Σ_j |ℓ_j − ℓ̃_j|² A_j/H_j`, Lemma `lem:tree-sensitivity`,
  eq. `eq:on-sensitivity` (`Σ_{internal pairs} A/H ≤ 𝓛_N = N log₂N/2 + Nt + N²t²/2`, `t = S_*/q − 1`),
  eq. `eq:on-pair` (`√(A/H) ≤ 1 + (φ(x)+φ(y))/4 ≤ 1 + ht/2`, `φ(x) = x/q + q/x − 2`), the drop of
  `Σφ` when a pair is replaced by its children (`(A/H−1)(H/q+q/A) ≥ 2(A/H−1)/√(A/H)`),
  eq. `eq:on-close` (`J = (1+ρ_w)^4 [J_root + (√J_input + √J_quot + √J_proj)²]`), `M = J/(1−√J)²`.
* §`sec:online-storage` ("Bounding the perturbation of the triangular factor"):
  `J_input ≤ 2 exp(2η/(1−η)) (b_n^log + kβ)²`, `J_quot ≤ 4u²(4𝓛_N − 3C/ρ)`, `C = (N/2) log₂N`,
  `J_proj ≤ 4[(e_∥² + u²/4) 𝓛_N − (u²/4)(N/2)]`.
Rust: none (the key-expansion tree, `preparation/strict_tree.rs::build`, enters through
Theorem `thm:admission`).
Python: `checks/kernels/transfer.py::spectral` (`sensitivity`),
`checks/kernels/rounded_transfer.py::rounded_geometry`
(`ratio_j`, `j_quot`, `j_projection`, `j_inner`).

Ideal tree: `Math.idealLevel a N d i` (level `d`, `N = 2^L` entries, block layout of the
code). At level `d` the internal pairs are the entries `(2k, 2k+1)`, `k < N/2` (block `p`, offset
`j` of the paper's pair `(2pw+2j, 2pw+2j+1)` is `k = pw + j`). The ratio `A/H` of a pair is
`ratioAH x y = ((x+y)/2) / (2xy/(x+y))`. The second polynomial tree (leaves `q²/D`) has the
reciprocal pairs, whose `A/H` is the same (`ratioAH_recip`), so Lemma `lem:tree-sensitivity` covers "either tree".

Root hypotheses (explicit, as in `Math/TreeError.lean`): `a i > 0`, `Σ_{i<N} a i ≤ N S_*`,
`Σ_{i<N} q²/a i ≤ N S_*` (`Smean_le`, `rootMean_recip_le` through `slotDiag_sum`).

The weighted sums `pairJ` count one tree and one member of each conjugate pair; the paper's
`J_v` has the factor two for conjugates, and both trees are added (`J_inner = 2·pairJ(tree 1) +
2·pairJ(tree 2)`).

The production center-error proof uses per-level input errors and node mean bounds
(`LevelInput`, `LevelWeights`, and `LevelNumbers`). The telescope and angle-based estimates
here also give sharper constants; the final numerical certificate does not require them.
-/
import FalconQ64.Math.TreeError
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace FalconQ64.Math.Sensitivity

open FalconQ64.Math (idealLevel)

/-! ### Constants -/

/-- `t = S_*/q − 1` with `S_* = 16823`, `q = 12289`. -/
noncomputable def tEx : ℝ := 16823 / 12289 - 1

/-- `φ(x) = x/q + q/x − 2`. -/
noncomputable def phi (x : ℝ) : ℝ := x / 12289 + 12289 / x - 2

/-- Arithmetic-mean child of a pair. -/
noncomputable def arith (x y : ℝ) : ℝ := (x + y) / 2

/-- Harmonic-mean child of a pair. -/
noncomputable def harm (x y : ℝ) : ℝ := 2 * x * y / (x + y)

/-- `A/H` of a pair. -/
noncomputable def ratioAH (x y : ℝ) : ℝ := arith x y / harm x y

/-- Signed ratio `p = (x − y)/(x + y)` of a pair (the scalar part of the ideal multiplier). -/
noncomputable def signedRatio (x y : ℝ) : ℝ := (x - y) / (x + y)

/-- One level step of the paired traversal applied to an arbitrary level `f` (the body of
`idealLevel`'s successor case): entry `i` of level `d + 1`, block width `w = N/2^(d+1)`. -/
noncomputable def childStep (f : ℕ → ℝ) (N d i : ℕ) : ℝ :=
  let w := N / 2 ^ (d + 1)
  let s := i / (2 * w) * (2 * w)
  let e := i % (2 * w)
  if e < w then arith (f (s + 2 * e)) (f (s + 2 * e + 1))
  else harm (f (s + 2 * (e - w))) (f (s + 2 * (e - w) + 1))

/-- Left entry of pair `k` at level `d` of the ideal tree. -/
noncomputable def pairX (a : ℕ → ℝ) (N d k : ℕ) : ℝ := idealLevel a N d (2 * k)

/-- Right entry of pair `k` at level `d` of the ideal tree. -/
noncomputable def pairY (a : ℕ → ℝ) (N d k : ℕ) : ℝ := idealLevel a N d (2 * k + 1)

/-- Sum of `A/H` over the internal pairs of one tree: `log₂N` levels of `N/2` pairs. -/
noncomputable def treeRatioSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (Nat.log2 N), ∑ k ∈ Finset.range (N / 2),
    ratioAH (pairX a N d k) (pairY a N d k)

/-- Weighted squared error over the internal pairs of one tree, one conjugate:
`Σ_{d,k} err(d,k)² · A/H(d,k)`. -/
noncomputable def pairJ (a : ℕ → ℝ) (N : ℕ) (err : ℕ → ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.range (Nat.log2 N), ∑ k ∈ Finset.range (N / 2),
    err d k ^ 2 * ratioAH (pairX a N d k) (pairY a N d k)

/-- The root hypotheses: `N = 2^L` positive diagonals with both spectral mean bounds. -/
structure RootMeans (a : ℕ → ℝ) (L : ℕ) : Prop where
  pos : ∀ i < 2 ^ L, 0 < a i
  mean : ∑ i ∈ Finset.range (2 ^ L), a i ≤ (2 ^ L : ℝ) * 16823
  recip_mean : ∑ i ∈ Finset.range (2 ^ L), (12289 : ℝ) ^ 2 / a i ≤ (2 ^ L : ℝ) * 16823

/-- `idealLevel` is the iteration of `childStep`. -/
theorem idealLevel_succ (a : ℕ → ℝ) (N d i : ℕ) :
    idealLevel a N (d + 1) i = childStep (idealLevel a N d) N d i := by
  rfl

/-! ### One pair (eq. `eq:on-pair` and the drop of `Σφ`) -/

theorem phi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ phi x := by
  unfold phi
  have h : x / 12289 + 12289 / x - 2 = (x - 12289) ^ 2 / (12289 * x) := by field_simp; ring
  rw [h]; positivity

/-- `A/H ≥ 1`. -/
theorem one_le_ratioAH {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 1 ≤ ratioAH x y := by
  unfold ratioAH arith harm
  rw [le_div_iff₀ (by positivity), one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (x - y)]

/-- The reciprocal pair (second polynomial tree) has the same `A/H`. -/
theorem ratioAH_recip {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    ratioAH (c / x) (c / y) = ratioAH x y := by
  unfold ratioAH arith harm
  field_simp
  ring

/-- eq. `eq:on-pair`, first inequality: `√(A/H) ≤ 1 + (φ(x) + φ(y))/4`. -/
theorem pair_sqrt_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (ratioAH x y) ≤ 1 + (phi x + phi y) / 4 := by
  have hs : 0 < x + y := by linarith
  have key : ratioAH x y = (x + y) ^ 2 / (4 * x * y) := by
    unfold ratioAH arith harm; field_simp; ring
  have hR : 1 + (phi x + phi y) / 4 = ((x + y) / 12289 + 12289 * (x + y) / (x * y)) / 4 := by
    unfold phi; field_simp; ring
  rw [hR, key]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · set a := (x + y) / 12289
    set b := 12289 * (x + y) / (x * y)
    have hab : a * b = (x + y) ^ 2 / (x * y) := by simp only [a, b]; field_simp
    have h4 : (x + y) ^ 2 / (4 * x * y) = a * b / 4 := by rw [hab]; field_simp
    rw [h4]
    nlinarith [sq_nonneg (a - b)]

/-! ### Reindexing the levels -/

theorem sum_blocks (g : ℕ → ℝ) (B M : ℕ) :
    ∑ i ∈ Finset.range (B * M), g i = ∑ b ∈ Finset.range B, ∑ e ∈ Finset.range M, g (b * M + e) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show (B + 1) * M = B * M + M by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem sum_pairs (g : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range (2 * K), g i = ∑ k ∈ Finset.range K, (g (2 * k) + g (2 * k + 1)) := by
  rw [show 2 * K = K * 2 by ring, sum_blocks]
  apply Finset.sum_congr rfl; intro k _
  simp [Finset.sum_range_succ, mul_comm]

/-- Block width at level `d` (`w = 2^(L−d−1)`) and its arithmetic. -/
theorem block_facts (L d : ℕ) (hd : d < L) :
    0 < 2 ^ L / 2 ^ (d + 1) ∧ 2 ^ d * (2 * (2 ^ L / 2 ^ (d + 1))) = 2 ^ L ∧
      2 ^ d * (2 ^ L / 2 ^ (d + 1)) = 2 ^ L / 2 := by
  have e1 : 2 ^ L / 2 ^ (d + 1) = 2 ^ (L - (d + 1)) := Nat.pow_div (by omega) (by norm_num)
  have e2 : 2 ^ L = 2 ^ d * 2 * 2 ^ (L - (d + 1)) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [e1]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [e2]; ring
  · rw [e2, show 2 ^ d * 2 * 2 ^ (L - (d + 1)) = 2 * (2 ^ d * 2 ^ (L - (d + 1))) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]

theorem lv_succ_arith (a : ℕ → ℝ) (N d b e w : ℕ) (hwd : N / 2 ^ (d + 1) = w) (hw : 0 < w) (he : e < w) :
    idealLevel a N (d + 1) (b * (2 * w) + e) =
      arith (pairX a N d (b * w + e)) (pairY a N d (b * w + e)) := by
  rw [idealLevel_succ]
  unfold childStep pairX pairY
  simp only [hwd]
  have h1 : (b * (2 * w) + e) / (2 * w) = b := by
    rw [show b * (2 * w) + e = 2 * w * b + e by ring, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
      add_zero]
  have h2 : (b * (2 * w) + e) % (2 * w) = e := by
    rw [show b * (2 * w) + e = 2 * w * b + e by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [h1, h2, if_pos he]
  congr 2 <;> ring_nf

theorem lv_succ_harm (a : ℕ → ℝ) (N d b e w : ℕ) (hwd : N / 2 ^ (d + 1) = w) (hw : 0 < w) (he : e < w) :
    idealLevel a N (d + 1) (b * (2 * w) + (w + e)) =
      harm (pairX a N d (b * w + e)) (pairY a N d (b * w + e)) := by
  rw [idealLevel_succ]
  unfold childStep pairX pairY
  simp only [hwd]
  have h1 : (b * (2 * w) + (w + e)) / (2 * w) = b := by
    rw [show b * (2 * w) + (w + e) = 2 * w * b + (w + e) by ring, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), add_zero]
  have h2 : (b * (2 * w) + (w + e)) % (2 * w) = w + e := by
    rw [show b * (2 * w) + (w + e) = 2 * w * b + (w + e) by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h3 : ¬ (w + e < w) := by omega
  simp only [h1, h2, if_neg h3, show w + e - w = e by omega]
  congr 2 <;> ring_nf

theorem pair_index_lt (L k : ℕ) (hk : k < 2 ^ L / 2) : 2 * k + 1 < 2 ^ L := by
  have : 2 * (2 ^ L / 2) ≤ 2 ^ L := Nat.mul_div_le _ _
  omega

/-! ### eq. `eq:on-close`: the three storage terms -/

/-- `e_∥ = √2 (u/2 + d_s)`, `d_s = u` (compact) or `u/2` (full). -/
noncomputable def eParallel (compact : Bool) : ℝ :=
  Real.sqrt 2 * ((2 : ℝ) ^ (-(64 : ℤ)) / 2 + if compact then (2 : ℝ) ^ (-(64 : ℤ)) else (2 : ℝ) ^ (-(64 : ℤ)) / 2)

/-! ### Weighted sums over the pairs -/

/-- Minkowski for a weighted Euclidean norm. -/
theorem mink {ι : Type*} (t : Finset ι) (w f g : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i) :
    Real.sqrt (∑ i ∈ t, (f i + g i) ^ 2 * w i) ≤
      Real.sqrt (∑ i ∈ t, f i ^ 2 * w i) + Real.sqrt (∑ i ∈ t, g i ^ 2 * w i) := by
  set A := ∑ i ∈ t, f i ^ 2 * w i
  set B := ∑ i ∈ t, g i ^ 2 * w i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (hw i hi)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (hw i hi)
  have hcs : ∑ i ∈ t, f i * g i * w i ≤ Real.sqrt A * Real.sqrt B := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq t (fun i => f i * Real.sqrt (w i))
      (fun i => g i * Real.sqrt (w i))
    have e1 : ∀ i ∈ t, f i * Real.sqrt (w i) * (g i * Real.sqrt (w i)) = f i * g i * w i := by
      intro i hi; rw [show f i * Real.sqrt (w i) * (g i * Real.sqrt (w i)) =
        f i * g i * (Real.sqrt (w i) * Real.sqrt (w i)) by ring, Real.mul_self_sqrt (hw i hi)]
    have e2 : ∀ i ∈ t, (f i * Real.sqrt (w i)) ^ 2 = f i ^ 2 * w i := by
      intro i hi; rw [mul_pow, Real.sq_sqrt (hw i hi)]
    have e3 : ∀ i ∈ t, (g i * Real.sqrt (w i)) ^ 2 = g i ^ 2 * w i := by
      intro i hi; rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
    have := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul hA, Real.sqrt_sq_eq_abs] at this
    exact le_trans (le_abs_self _) this
  rw [Real.sqrt_le_left (by positivity)]
  have hexp : ∑ i ∈ t, (f i + g i) ^ 2 * w i = A + 2 * ∑ i ∈ t, f i * g i * w i + B := by
    simp only [A, B, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  nlinarith

/-- `pairJ` as a sum over the product index set. -/
theorem pairJ_product (a : ℕ → ℝ) (N : ℕ) (err : ℕ → ℕ → ℝ) :
    pairJ a N err = ∑ p ∈ Finset.range (Nat.log2 N) ×ˢ Finset.range (N / 2),
      err p.1 p.2 ^ 2 * ratioAH (pairX a N p.1 p.2) (pairY a N p.1 p.2) := by
  rw [Finset.sum_product]; rfl

/-- The pair weights of the tree are at least one. -/
theorem pair_weight_ge_one (L : ℕ) (a : ℕ → ℝ) (hR : RootMeans a L) (d k : ℕ) (hd : d < L)
    (hk : k < 2 ^ L / 2) : 1 ≤ ratioAH (pairX a (2 ^ L) d k) (pairY a (2 ^ L) d k) := by
  have hpos := FalconQ64.Math.te_idealLevel_pos a L hR.pos d hd.le
  have hi := pair_index_lt L k hk
  exact one_le_ratioAH (hpos _ (by omega)) (hpos _ hi)

/-- Triangle inequality of eq. `eq:on-close` (weighted Euclidean norm over the pairs):
a pointwise split `|err| ≤ e₁ + e₂ + e₃` gives `pairJ err ≤ (√pairJ e₁ + √pairJ e₂ + √pairJ e₃)²`. -/
theorem pairJ_triangle (L : ℕ) (a : ℕ → ℝ) (hR : RootMeans a L) (err e₁ e₂ e₃ : ℕ → ℕ → ℝ)
    (h₁ : ∀ d k, 0 ≤ e₁ d k) (h₂ : ∀ d k, 0 ≤ e₂ d k) (h₃ : ∀ d k, 0 ≤ e₃ d k)
    (hsplit : ∀ d < L, ∀ k < 2 ^ L / 2, |err d k| ≤ e₁ d k + e₂ d k + e₃ d k) :
    pairJ a (2 ^ L) err ≤
      (Real.sqrt (pairJ a (2 ^ L) e₁) + Real.sqrt (pairJ a (2 ^ L) e₂) +
        Real.sqrt (pairJ a (2 ^ L) e₃)) ^ 2 := by
  have hlog : Nat.log2 (2 ^ L) = L := Nat.log2_two_pow
  set t := Finset.range (Nat.log2 (2 ^ L)) ×ˢ Finset.range (2 ^ L / 2)
  set w : ℕ × ℕ → ℝ := fun p => ratioAH (pairX a (2 ^ L) p.1 p.2) (pairY a (2 ^ L) p.1 p.2)
  have hw : ∀ p ∈ t, 0 ≤ w p := by
    intro p hp
    simp only [t, Finset.mem_product, Finset.mem_range, hlog] at hp
    exact le_trans zero_le_one (pair_weight_ge_one L a hR p.1 p.2 hp.1 hp.2)
  simp only [pairJ_product]
  have h12 := mink t w (fun p => e₁ p.1 p.2) (fun p => e₂ p.1 p.2) hw
  have h123 := mink t w (fun p => e₁ p.1 p.2 + e₂ p.1 p.2) (fun p => e₃ p.1 p.2) hw
  have hle : ∑ p ∈ t, err p.1 p.2 ^ 2 * w p ≤ ∑ p ∈ t, (e₁ p.1 p.2 + e₂ p.1 p.2 + e₃ p.1 p.2) ^ 2 * w p := by
    apply Finset.sum_le_sum; intro p hp
    have hp' := hp
    simp only [t, Finset.mem_product, Finset.mem_range, hlog] at hp'
    apply mul_le_mul_of_nonneg_right _ (hw p hp)
    have h := hsplit p.1 hp'.1 p.2 hp'.2
    have h0 : 0 ≤ e₁ p.1 p.2 + e₂ p.1 p.2 + e₃ p.1 p.2 := by
      have := h₁ p.1 p.2; have := h₂ p.1 p.2; have := h₃ p.1 p.2; linarith
    rw [← sq_abs (err p.1 p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hS0 : 0 ≤ ∑ p ∈ t, err p.1 p.2 ^ 2 * w p :=
    Finset.sum_nonneg fun p hp => mul_nonneg (sq_nonneg _) (hw p hp)
  have hS1 : 0 ≤ ∑ p ∈ t, (e₁ p.1 p.2 + e₂ p.1 p.2 + e₃ p.1 p.2) ^ 2 * w p :=
    Finset.sum_nonneg fun p hp => mul_nonneg (sq_nonneg _) (hw p hp)
  have hsq : Real.sqrt (∑ p ∈ t, err p.1 p.2 ^ 2 * w p) ≤
      Real.sqrt (∑ p ∈ t, e₁ p.1 p.2 ^ 2 * w p) + Real.sqrt (∑ p ∈ t, e₂ p.1 p.2 ^ 2 * w p) +
        Real.sqrt (∑ p ∈ t, e₃ p.1 p.2 ^ 2 * w p) :=
    le_trans (Real.sqrt_le_sqrt hle) (le_trans h123 (by linarith))
  calc ∑ p ∈ t, err p.1 p.2 ^ 2 * w p
      = Real.sqrt (∑ p ∈ t, err p.1 p.2 ^ 2 * w p) ^ 2 := (Real.sq_sqrt hS0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2

/-! ### Input perturbation: the angle coordinates of the pairs (`online.tex` §`sec:online-storage`)

For a pair `(x, y)` put `s = (ln x + ln y)/2`, `δ = (ln x − ln y)/2` and `θ = gd δ = arctan(sinh δ)`
(`= arcsin(tanh δ)`). Then `ln A = s + ln cosh δ`, `ln H = s − ln cosh δ`, the signed ratio is
`tanh δ` and `A/H = cosh² δ`. The curve `δ ↦ (ln cosh δ, gd δ)` has unit speed, so appending
`√2 θ` to the child logs is nonexpansive. -/

/-- `sinh' = cosh` (through `sinh = (exp − exp(−·))/2`). -/
theorem ip_hasDerivAt_sinh (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h : HasDerivAt (fun y => (Real.exp y - Real.exp (-y)) / 2) ((Real.exp x + Real.exp (-x)) / 2) x :=
    (((Real.hasDerivAt_exp x).sub (hasDerivAt_neg x).exp).div_const 2).congr_deriv (by ring)
  rw [show Real.sinh = fun y => (Real.exp y - Real.exp (-y)) / 2 from funext Real.sinh_eq, Real.cosh_eq]
  exact h

/-- `cosh' = sinh`. -/
theorem ip_hasDerivAt_cosh (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h : HasDerivAt (fun y => (Real.exp y + Real.exp (-y)) / 2) ((Real.exp x - Real.exp (-x)) / 2) x :=
    (((Real.hasDerivAt_exp x).add (hasDerivAt_neg x).exp).div_const 2).congr_deriv (by ring)
  rw [show Real.cosh = fun y => (Real.exp y + Real.exp (-y)) / 2 from funext Real.cosh_eq, Real.sinh_eq]
  exact h

theorem ip_hasDerivAt_lc (x : ℝ) :
    HasDerivAt (fun y => Real.log (Real.cosh y)) (Real.sinh x / Real.cosh x) x :=
  (ip_hasDerivAt_cosh x).log (Real.cosh_pos x).ne'

/-- Mean value theorem: a derivative bounded by `M` gives an `M`-Lipschitz function. -/
theorem ip_lip {f f' : ℝ → ℝ} {M : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |f' x| ≤ M)
    (a b : ℝ) : |f a - f b| ≤ M * |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (s := Set.univ)
    (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact hb x)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs] using this

theorem ip_cosh_le (a b : ℝ) : Real.cosh a ≤ Real.exp |a - b| * Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp a ≤ Real.exp |a - b| * Real.exp b := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith [le_abs_self (a - b)]
  have h2 : Real.exp (-a) ≤ Real.exp |a - b| * Real.exp (-b) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith [neg_le_abs (a - b)]
  nlinarith

/-- The pair in the coordinates `(s, δ)`. -/
theorem ip_pair_param {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    arith x y = Real.exp ((Real.log x + Real.log y) / 2) * Real.cosh ((Real.log x - Real.log y) / 2) ∧
    harm x y = Real.exp ((Real.log x + Real.log y) / 2) / Real.cosh ((Real.log x - Real.log y) / 2) ∧
    signedRatio x y = Real.sinh ((Real.log x - Real.log y) / 2) / Real.cosh ((Real.log x - Real.log y) / 2) ∧
    ratioAH x y = Real.cosh ((Real.log x - Real.log y) / 2) ^ 2 := by
  set s := (Real.log x + Real.log y) / 2 with hs
  set δ := (Real.log x - Real.log y) / 2 with hδ
  have hE : 0 < Real.exp s := Real.exp_pos _
  have hD : 0 < Real.exp δ := Real.exp_pos _
  have ex : x = Real.exp s * Real.exp δ := by
    rw [← Real.exp_add, show s + δ = Real.log x by rw [hs, hδ]; ring, Real.exp_log hx]
  have ey : y = Real.exp s / Real.exp δ := by
    rw [← Real.exp_sub, show s - δ = Real.log y by rw [hs, hδ]; ring, Real.exp_log hy]
  have hc : Real.cosh δ = (Real.exp δ + (Real.exp δ)⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg]
  have hsh : Real.sinh δ = (Real.exp δ - (Real.exp δ)⁻¹) / 2 := by rw [Real.sinh_eq, Real.exp_neg]
  rw [hc, hsh, ex, ey]
  unfold ratioAH arith harm signedRatio
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by field_simp <;> ring, by field_simp <;> ring⟩

theorem ip_log_arith {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (arith x y) = (Real.log x + Real.log y) / 2 + Real.log (Real.cosh ((Real.log x - Real.log y) / 2)) := by
  rw [(ip_pair_param hx hy).1, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]

theorem ip_log_harm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (harm x y) = (Real.log x + Real.log y) / 2 - Real.log (Real.cosh ((Real.log x - Real.log y) / 2)) := by
  rw [(ip_pair_param hx hy).2.1, Real.log_div (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]

/-- `|ln r| ≤ η/(1−η)` when `|r − 1| ≤ η < 1`. -/
theorem ip_abs_log_le {r η : ℝ} (hr : 0 < r) (hη1 : η < 1) (h : |r - 1| ≤ η) :
    |Real.log r| ≤ η / (1 - η) := by
  have h1 := Real.log_le_sub_one_of_pos hr
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hr)
  rw [Real.log_inv] at h2
  obtain ⟨a1, a2⟩ := abs_le.1 h
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) h
  have h1e : 0 < 1 - η := by linarith
  have hfr : η ≤ η / (1 - η) := by
    rw [le_div_iff₀ h1e]; nlinarith
  rw [abs_le]; constructor
  · have : r⁻¹ - 1 ≤ η / (1 - η) := by
      have hr' : 1 - η ≤ r := by linarith
      rw [inv_eq_one_div, div_sub_one hr.ne', div_le_div_iff₀ hr h1e]
      nlinarith
    linarith
  · linarith

/-- Generic reindexing of one level step (two vectors, any function of the two children). -/
theorem cs_arith (f : ℕ → ℝ) (N d b e w : ℕ) (hwd : N / 2 ^ (d + 1) = w) (hw : 0 < w) (he : e < w) :
    childStep f N d (b * (2 * w) + e) = arith (f (2 * (b * w + e))) (f (2 * (b * w + e) + 1)) := by
  unfold childStep
  simp only [hwd]
  have h1 : (b * (2 * w) + e) / (2 * w) = b := by
    rw [show b * (2 * w) + e = 2 * w * b + e by ring, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
      add_zero]
  have h2 : (b * (2 * w) + e) % (2 * w) = e := by
    rw [show b * (2 * w) + e = 2 * w * b + e by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [h1, h2, if_pos he]
  congr 2 <;> ring_nf

theorem cs_harm (f : ℕ → ℝ) (N d b e w : ℕ) (hwd : N / 2 ^ (d + 1) = w) (hw : 0 < w) (he : e < w) :
    childStep f N d (b * (2 * w) + (w + e)) = harm (f (2 * (b * w + e))) (f (2 * (b * w + e) + 1)) := by
  unfold childStep
  simp only [hwd]
  have h1 : (b * (2 * w) + (w + e)) / (2 * w) = b := by
    rw [show b * (2 * w) + (w + e) = 2 * w * b + (w + e) by ring, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), add_zero]
  have h2 : (b * (2 * w) + (w + e)) % (2 * w) = w + e := by
    rw [show b * (2 * w) + (w + e) = 2 * w * b + (w + e) by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h3 : ¬ (w + e < w) := by omega
  simp only [h1, h2, if_neg h3, show w + e - w = e by omega]
  congr 2 <;> ring_nf

theorem childStep_sum2 (U V : ℕ → ℝ) (L d : ℕ) (hd : d < L) (F : ℝ → ℝ → ℝ) :
    ∑ i ∈ Finset.range (2 ^ L), F (childStep U (2 ^ L) d i) (childStep V (2 ^ L) d i) =
      ∑ k ∈ Finset.range (2 ^ L / 2),
        (F (arith (U (2 * k)) (U (2 * k + 1))) (arith (V (2 * k)) (V (2 * k + 1))) +
          F (harm (U (2 * k)) (U (2 * k + 1))) (harm (V (2 * k)) (V (2 * k + 1)))) := by
  obtain ⟨hw, hN, hN2⟩ := block_facts L d hd
  generalize hwd : 2 ^ L / 2 ^ (d + 1) = w at hw hN hN2
  have e1 : Finset.range (2 ^ L) = Finset.range (2 ^ d * (2 * w)) := by rw [hN]
  have e2 : Finset.range (2 ^ L / 2) = Finset.range (2 ^ d * w) := by rw [hN2]
  rw [e1, e2, sum_blocks, sum_blocks]
  apply Finset.sum_congr rfl; intro b _
  rw [show Finset.range (2 * w) = Finset.range (w + w) by rw [two_mul], Finset.sum_range_add,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e he
  have he' : e < w := Finset.mem_range.1 he
  rw [cs_arith U _ d b e w hwd hw he', cs_arith V _ d b e w hwd hw he',
    cs_harm U _ d b e w hwd hw he', cs_harm V _ d b e w hwd hw he']

theorem sum_pairs_pow (g : ℕ → ℝ) (L : ℕ) (hL : 1 ≤ L) :
    ∑ i ∈ Finset.range (2 ^ L), g i = ∑ k ∈ Finset.range (2 ^ L / 2), (g (2 * k) + g (2 * k + 1)) := by
  have h : 2 ^ L = 2 * (2 ^ L / 2) := by
    have : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
    omega
  rw [show Finset.range (2 ^ L) = Finset.range (2 * (2 ^ L / 2)) by rw [← h], sum_pairs]

/-- `√(Σ(a+b)² + C) ≤ √(Σa²) + √(Σb² + C)` for `C ≥ 0`. -/
theorem ip_mink_const (t : Finset ℕ) (a b : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) :
    Real.sqrt (∑ i ∈ t, (a i + b i) ^ 2 + C) ≤
      Real.sqrt (∑ i ∈ t, a i ^ 2) + Real.sqrt (∑ i ∈ t, b i ^ 2 + C) := by
  have hm := mink t (fun _ => 1) a b (fun _ _ => zero_le_one)
  simp only [mul_one] at hm
  set A := Real.sqrt (∑ i ∈ t, a i ^ 2)
  set B := Real.sqrt (∑ i ∈ t, b i ^ 2)
  set S := ∑ i ∈ t, (a i + b i) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB2 : 0 ≤ ∑ i ∈ t, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hBB : B ^ 2 = ∑ i ∈ t, b i ^ 2 := Real.sq_sqrt hB2
  have hS2 : S ≤ (A + B) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
    rwa [Real.sq_sqrt hS] at this
  set D := Real.sqrt (∑ i ∈ t, b i ^ 2 + C)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = ∑ i ∈ t, b i ^ 2 + C := Real.sq_sqrt (by linarith)
  have hBD : B ≤ D := Real.sqrt_le_sqrt (by linarith)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hBD hA0]

/-- `2^(-k/100) ≤ 2^(-j)` for `j ≤ k/100`. -/
theorem rpow_le_inv_pow (k j : ℕ) (h : (j : ℝ) ≤ (k : ℝ) / 100) :
    (2 : ℝ) ^ (-(k : ℝ) / 100) ≤ 1 / 2 ^ j := by
  have : (2 : ℝ) ^ (-(k : ℝ) / 100) ≤ (2 : ℝ) ^ (-(j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rwa [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div] at this

/-- `exp x ≤ 1 + 2x` on `[0, 1]`. -/
theorem exp_le_one_add_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 1) (by norm_num)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.succ_eq_add_one, Nat.reduceAdd, mul_one] at h
  rw [abs_of_nonneg h0] at h
  have := (abs_le.1 h).2
  norm_num at this
  linarith

end FalconQ64.Math.Sensitivity
