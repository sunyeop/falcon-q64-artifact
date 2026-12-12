/-
The ideal tree is a Gram–Schmidt (Klein) sampler for the key basis `𝓑 = [[g, −f], [G, −F]]`.
Main names: `Vec2`, `dot2`, `sq2`, `bRow`, `stepRow`,
`revGS`, `gsVec`, `stepSigma`, `idealCenters`, `resid`, `sigPointR`, `stepSigma_ge`,
`gsVec_orthogonal`, `residual_identity`, `energy_identity`, `parseval`,
`residual_bound`, `sigPointR_eq_signaturePoint`, `sigPointR_inverse`.

Paper:
* `gates.tex` §`sec:output-map-coupling` (`X = (z − b)𝓑`, `b = (a₀, a₁)/q`, "In sampling order …
  `Γ = 𝓑𝓑ᵀ = UDUᵀ` … `σ_{0,i} = s/√D_i`"; paragraph "Orthogonal decomposition of the sampled vector",
  eq. `eq:gate-nearest-plane`);
* `center_error.tex` §"Ideal and fixed-point centers for the same history" (the ideal
  centers `c⁰`);
* `gates.tex`, paragraphs "Paths on which reconstruction agrees" and "Exceptional paths" (the
  residual bound `|z_i − c⁰_i| ≤ ‖X‖σ_i/s`, the inverse-basis columns `u_i`).
Rust: none (exact mathematics of the ideal tree; the implemented tree is compared with it by
Theorem `thm:online-majorant`).
Python: arb ≥ 200 bits on real keys of both degrees with random targets and random (also
unsupported and large) integer histories, and toy degrees 4, 8, 16 with exactly solved NTRU keys.

Model.
* `Vec2 n`: a point of `ℝ^{2n}` as the coefficient blocks `(X₀, X₁)` (layout of
  `Spec.Output.signaturePoint`); `dot2`, `sq2` the Euclidean inner product and squared norm.
* `bRow f g F G k` (`k < 2n`): row `k` of `𝓑` in the coordinate order `(z₀ | z₁)`:
  `(x^k g, −x^k f)` for `k < n`, `(x^{k−n} G, −x^{k−n} F)` for `n ≤ k`.
  `stepRow j = bRow (stepCoord n j)`: the rows in traversal (sampling) order.
* `revGS row N j`: reverse Gram–Schmidt, `V_j = row_j − Σ_{j<k<N} ⟨row_j, V_k⟩/‖V_k‖² · V_k`
  (orthogonalisation against the LATER rows: step `j` is sampled after the steps `< j`, its
  center depends on `z_{<j}`, so `Γ = UDUᵀ` with `U` unit upper triangular in step order).
  `gsVec f g F G j = revGS (stepRow f g F G) (2n) j`: depends on the key only.
* `stepSigma f g j = idealLeafSigma (slotDiag f g) n (stepSlot n j)`: the standard deviation `σ_j` of `distP` at
  step `j` (`CandidateDist.pLeaf`).
* `sigPointR f g F G tg z`: the real point `(z − b)𝓑` of a history in traversal order (no
  rounding; for a matching target it is the cast of `signaturePoint` on `histVec`, see
  `sigPointR_eq_signaturePoint`). `resid … z j = z_j − c⁰_j(z)`.

Checked numerically: the identities below hold on
real keys of both degrees at 256-bit working precision to the rounding level (`< 2^-230`
relative), including histories far outside the sampler's support; the index layout
(stepCoord/stepSlot, mirror slots, the `q²/a` tree visited first) is as stated.
-/
import FalconQ64.Math.Walk
import FalconQ64.Math.TreeError
import FalconQ64.Math.Sensitivity
import FalconQ64.Math.KeyCondition
import FalconQ64.Spec.Output

namespace FalconQ64.Math.IdealGeometry

open FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly negMul KeyCond)
open FalconQ64.Math.Spectrum (slotDiag)

/-! ### Vectors of `ℝ^{2n}` in the block layout `(X₀, X₁)` -/

/-- A point of `ℝ^{2n}` as its two coefficient blocks. -/
abbrev Vec2 (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- Euclidean inner product on `ℝ^{2n}`. -/
def dot2 {n : ℕ} (x y : Vec2 n) : ℝ := ∑ k, x.1 k * y.1 k + ∑ k, x.2 k * y.2 k

/-- Squared Euclidean norm on `ℝ^{2n}`. -/
def sq2 {n : ℕ} (x : Vec2 n) : ℝ := dot2 x x

/-- An integer polynomial as a real coefficient vector. -/
def polyR {n : ℕ} (a : Poly n) : Fin n → ℝ := fun k => (a k : ℝ)

/-- The monomial `x^k` as a real coefficient vector. -/
def monoR {n : ℕ} (k : ℕ) : Fin n → ℝ := fun i => if i.val = k then 1 else 0

/-! ### The basis `𝓑 = [[g, −f], [G, −F]]` and its reverse Gram–Schmidt vectors -/

/-- Row `k < 2n` of `𝓑` in the coordinate order `(z₀ | z₁)`. -/
noncomputable def bRow {n : ℕ} (f g F G : Poly n) (k : ℕ) : Vec2 n :=
  if k < n then (negMul (monoR k) (polyR g), -negMul (monoR k) (polyR f))
  else (negMul (monoR (k - n)) (polyR G), -negMul (monoR (k - n)) (polyR F))

/-- The rows of `𝓑` in traversal (sampling) order. -/
noncomputable def stepRow {n : ℕ} (f g F G : Poly n) (j : ℕ) : Vec2 n := bRow f g F G (stepCoord n j)

/-- Reverse Gram–Schmidt of `row 0, …, row (N−1)`: `row j` minus its projections on the vectors of
the later rows. -/
noncomputable def revGS {n : ℕ} (row : ℕ → Vec2 n) (N : ℕ) (j : ℕ) : Vec2 n :=
  row j - ∑ k ∈ (Finset.Ico (j + 1) N).attach,
    (dot2 (row j) (revGS row N k.1) / sq2 (revGS row N k.1)) • revGS row N k.1
termination_by N - j
decreasing_by
  have h := Finset.mem_Ico.1 k.2
  omega

/-- The Gram–Schmidt vector `V_j` of step `j` (key only). -/
noncomputable def gsVec {n : ℕ} (f g F G : Poly n) (j : ℕ) : Vec2 n := revGS (stepRow f g F G) (2 * n) j

/-- The ideal standard deviation `σ_j` of step `j` (`CandidateDist.pLeaf` at `stepSlot n j`). -/
noncomputable def stepSigma {n : ℕ} (f g : Poly n) (j : ℕ) : ℝ :=
  idealLeafSigma (slotDiag f g) n (stepSlot n j)

/-! ### Ideal centers, residuals and the real signature point -/

/-- The ideal centers `c⁰(z)` in traversal order (`Spec.Walk.cIdeal` of the key's ideal tree). -/
noncomputable def idealCenters {n : ℕ} (f g F G : Poly n) (tg : Target) (z : History) : List ℝ :=
  cIdeal (Math.Walk.idealTreeOf f g F G) n tg z

/-- The residual `z_j − c⁰_j(z)`. -/
noncomputable def resid {n : ℕ} (f g F G : Poly n) (tg : Target) (z : History) (j : ℕ) : ℝ :=
  (z j : ℝ) - (idealCenters f g F G tg z).getD j 0

/-- The real point `X = (z − b)𝓑`, `b = (a₀, a₁)/q`, of a history `z` in traversal order
(`z₀[k] = z (coordStep n k)`, `z₁[k] = z (coordStep n (n + k))`, as `histVec`):
`X₀ = (z₀ − a₀/q) g + (z₁ − a₁/q) G`, `X₁ = −((z₀ − a₀/q) f + (z₁ − a₁/q) F)`. -/
noncomputable def sigPointR {n : ℕ} (f g F G : Poly n) (tg : Target) (z : History) : Vec2 n :=
  let w0 : Fin n → ℝ := fun k => (z (coordStep n k) : ℝ) - (tg.a0 k.val : ℝ) / 12289
  let w1 : Fin n → ℝ := fun k => (z (coordStep n (n + k.val)) : ℝ) - (tg.a1 k.val : ℝ) / 12289
  (negMul w0 (polyR g) + negMul w1 (polyR G), -(negMul w0 (polyR f) + negMul w1 (polyR F)))

/-! ### Statements -/

variable {n : ℕ} {f g F G : Poly n}

/-! ### Helper lemmas: degree, root means, leaf diagonals, `σ_sig` -/

/-- The root means (as `MultiplierError.me_setup`, with `KeyCond` only). -/
theorem ig_rootMeans (hK : KeyCond n f g F G) :
    ∃ L, n / 2 = 2 ^ L ∧ Nat.log2 (n / 2) = L ∧ n = 2 ^ (L + 1) ∧
      Math.Sensitivity.RootMeans (slotDiag f g) L := by
  have hn := hK.deg
  obtain ⟨L, hn2, -, hlog2, -, -, hnL⟩ := Math.te_deg_facts n hn
  have hN : 0 < n / 2 := by rw [hn2]; positivity
  have ha : ∀ i < n / 2, 0 < slotDiag f g i := fun i hi =>
    lt_of_lt_of_le (Math.Spectrum.aMin_pos n) (Math.Spectrum.slotDiag_bounds hK i hi).1
  have hNr : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hN
  have hS' : ∑ i ∈ Finset.range (n / 2), slotDiag f g i ≤ (n / 2 : ℕ) * 16823 := by
    have hsum := Math.Spectrum.slotDiag_sum hn f g id
    simp only [id] at hsum
    have hSm := Math.KeyCondition.Smean_le hK
    unfold KeyDomain.Smean KeyDomain.Sstar at hSm
    rw [one_div, inv_mul_le_iff₀ hNr] at hSm
    rw [hsum]
    push_cast at hSm
    linarith
  have hT' : ∑ i ∈ Finset.range (n / 2), (12289 : ℝ) ^ 2 / slotDiag f g i ≤ (n / 2 : ℕ) * 16823 := by
    have hsum := Math.Spectrum.slotDiag_sum hn f g (fun x => (12289 : ℝ) ^ 2 / x)
    have hTm := Math.KeyCondition.rootMean_recip_le hK
    unfold KeyDomain.Tmean KeyDomain.Tstar KeyDomain.q at hTm
    rw [one_div, inv_mul_le_iff₀ hNr] at hTm
    rw [hsum]
    push_cast at hTm
    linarith
  rw [hn2] at ha hS' hT'
  push_cast at hS' hT'
  exact ⟨L, hn2, hlog2, hnL, ⟨ha, hS', hT'⟩⟩

/-- Every ideal leaf diagonal lies in `[q²/T_*, T_*]`. -/
theorem ig_leaf_bounds (hK : KeyCond n f g F G) (p : ℕ) (hp : p < n / 2) :
    (12289 : ℝ) ^ 2 / 16823 ≤ idealLeaf (slotDiag f g) (n / 2) p ∧
      idealLeaf (slotDiag f g) (n / 2) p ≤ 16823 := by
  obtain ⟨L, hn2, hlog2, -, hR⟩ := ig_rootMeans hK
  unfold idealLeaf
  rw [hlog2, hn2]
  rw [hn2] at hp
  have h := idealLevel_bounds (slotDiag f g) L hR.pos hR.mean hR.recip_mean L le_rfl p hp
  rw [Nat.div_self (by positivity : 0 < 2 ^ L)] at h
  simpa using h

theorem ig_ratio (c σ tol : ℝ) (h : |c / σ - 1| ≤ tol) (ht : tol ≤ 1 / 100)
    (hc1 : (163 : ℝ) * (101 / 100) ≤ c) (hc2 : c ≤ 189 * (99 / 100)) : 163 ≤ σ ∧ σ ≤ 189 := by
  have hc0 : 0 < c := by linarith
  have hb := abs_le.1 (h.trans ht)
  have hσ : 0 < σ := by
    by_contra hneg
    push_neg at hneg
    have : c / σ ≤ 0 := div_nonpos_iff.2 (Or.inl ⟨hc0.le, hneg⟩)
    linarith [hb.1]
  have hx1 : 99 / 100 ≤ c / σ := by linarith [hb.1]
  have hx2 : c / σ ≤ 101 / 100 := by linarith [hb.2]
  rw [le_div_iff₀ hσ] at hx1
  rw [div_le_iff₀ hσ] at hx2
  constructor <;> nlinarith

/-- `σ_sig ∈ [163, 189]` (from the scale-ratio certificate `scale_ratio`). -/
theorem ig_sigma_bounds (hn : n = 512 ∨ n = 1024) : 163 ≤ sigmaSig n ∧ sigmaSig n ≤ 189 := by
  refine ig_ratio _ _ _ (scale_ratio n hn) (by unfold scaleTol; split_ifs <;> norm_num) ?_ ?_ <;>
    rcases hn with rfl | rfl <;> norm_num [Spec.Tree.treeDegree, Spec.Tree.isigmaScale]

/-- The leaf standard-deviation core: for `σ ∈ [163, 189]` and `D ∈ [q²/T_*, T_*]` both `σ/√D` and `σ√D/q`
lie in `[5/4, 2]`. -/
theorem ig_leafSigma_core (σ D : ℝ) (hσ1 : 163 ≤ σ) (hσ2 : σ ≤ 189) (hD1 : (12289 : ℝ) ^ 2 / 16823 ≤ D)
    (hD2 : D ≤ 16823) :
    (5 : ℝ) / 4 ≤ σ / Real.sqrt D ∧ σ / Real.sqrt D ≤ 2 ∧
      (5 : ℝ) / 4 ≤ σ * Real.sqrt D / 12289 ∧ σ * Real.sqrt D / 12289 ≤ 2 := by
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num) hD1
  set r := Real.sqrt D with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hD0
  have hrr : r * r = D := Real.mul_self_sqrt hD0.le
  have hD1' : (12289 : ℝ) ^ 2 ≤ 16823 * D := by
    rw [div_le_iff₀ (by norm_num)] at hD1; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hr0]; nlinarith
  · rw [div_le_iff₀ hr0]; nlinarith
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem ig_stepSlot_lt (n i : ℕ) (hn : 2 ≤ n) (hi : i < 2 * n) : stepSlot n i < n := by
  unfold stepSlot stepPos
  split_ifs <;> simp only [] <;> omega

/-- Both bounds of the ideal standard deviation at any leaf slot `i < n`. -/
theorem ig_leafSigma_bounds (hK : KeyCond n f g F G) (i : ℕ) (hi : i < n) :
    (5 : ℝ) / 4 ≤ idealLeafSigma (slotDiag f g) n i ∧ idealLeafSigma (slotDiag f g) n i ≤ 2 := by
  obtain ⟨hσ1, hσ2⟩ := ig_sigma_bounds (n := n) hK.deg
  have hn2 : 2 ≤ n := by rcases hK.deg with h | h <;> omega
  unfold idealLeafSigma
  split_ifs with h
  · obtain ⟨hD1, hD2⟩ := ig_leaf_bounds hK i h
    obtain ⟨a1, a2, -, -⟩ := ig_leafSigma_core _ _ hσ1 hσ2 hD1 hD2
    exact ⟨a1, a2⟩
  · have hp : n - 1 - i < n / 2 := by rcases hK.deg with rfl | rfl <;> omega
    obtain ⟨hD1, hD2⟩ := ig_leaf_bounds hK (n - 1 - i) hp
    obtain ⟨-, -, a3, a4⟩ := ig_leafSigma_core _ _ hσ1 hσ2 hD1 hD2
    exact ⟨a3, a4⟩

/-- The ideal standard deviations are at least `5/4` (in fact `≥ σ_sig/√T_* > 1.277`; `idealLevel_bounds`
at the leaf level with the mean bounds of the key domain), so the normaliser bounds of
`Math/GaussianNormalizer.lean` apply at every step. -/
theorem stepSigma_ge (hK : KeyCond n f g F G) (j : ℕ) (hj : j < 2 * n) :
    (5 : ℝ) / 4 ≤ stepSigma f g j := by
  have hn2 : 2 ≤ n := by rcases hK.deg with h | h <;> omega
  exact (ig_leafSigma_bounds hK _ (ig_stepSlot_lt n j hn2 hj)).1

/-- The ideal standard deviations are at most `2` (`≤ σ_sig √T_*/q < 1.78` on the key domain;
the range-check argument of `Math/IntegerReference.lean` needs `≤ 8`). -/
theorem stepSigma_le (hK : KeyCond n f g F G) (j : ℕ) (hj : j < 2 * n) : stepSigma f g j ≤ 2 := by
  have hn2 : 2 ≤ n := by rcases hK.deg with h | h <;> omega
  exact (ig_leafSigma_bounds hK _ (ig_stepSlot_lt n j hn2 hj)).2

/-! #### Energy of a subtree of the ideal traversal (the per-node 2×2 LDL) -/

/-- Diagonal of the node `(tree, k, d, p)` (`2^k` slots) at slot `s`: the `a`-tree level, or the
reciprocal tree `q²/a` read at the mirrored block `2^d − 1 − p`. -/
noncomputable def ig_nodeDiag (a : ℕ → ℝ) (N : ℕ) (tree : Bool) (k d p s : ℕ) : ℝ :=
  if tree then 12289 ^ 2 / idealLevel a N d ((2 ^ d - 1 - p) * 2 ^ k + s)
  else idealLevel a N d (p * 2 ^ k + s)

/-- Weighted slot energy of a polynomial with `2^(k+1)` coordinates (word layout). -/
noncomputable def ig_slotQ (lam : ℕ → ℝ) (k : ℕ) (W : WalkPoly ℝ) : ℝ :=
  ∑ s ∈ Finset.range (2 ^ k), lam s * (W s ^ 2 + W (2 ^ k + s) ^ 2)

/-- Weighted residual energy of a list of visits taking the steps `s0, s0 + 1, …`. -/
noncomputable def ig_visE (w : ℕ → ℝ) (zl : ℕ → ℝ) : List (Visit ℝ) → ℕ → ℝ
  | [], _ => 0
  | v :: vs, s0 => w v.slot * (zl s0 - v.center) ^ 2 + ig_visE w zl vs (s0 + 1)

theorem ig_visE_append (w zl : ℕ → ℝ) (A B : List (Visit ℝ)) (s0 : ℕ) :
    ig_visE w zl (A ++ B) s0 = ig_visE w zl A s0 + ig_visE w zl B (s0 + A.length) := by
  induction A generalizing s0 with
  | nil => simp [ig_visE]
  | cons v vs ih =>
    simp only [List.cons_append, ig_visE, ih, List.length_cons]
    rw [show s0 + 1 + vs.length = s0 + (vs.length + 1) by ring]
    ring

-- the statement of `Math.WalkError.exMerge_at`, restated so that this file does not import WalkError
theorem ig_exMerge_at (q k : ℕ) (hk : k < q) (f0 f1 : WalkPoly ℝ) :
    exMerge (4 * q) f0 f1 (2 * k) = (exMergeSlot (4 * q) f0 f1 k).1 ∧
      exMerge (4 * q) f0 f1 (2 * k + 1) = (exMergeSlot (4 * q) f0 f1 k).2.1 ∧
      exMerge (4 * q) f0 f1 (2 * q + 2 * k) = (exMergeSlot (4 * q) f0 f1 k).2.2.1 ∧
      exMerge (4 * q) f0 f1 (2 * q + 2 * k + 1) = (exMergeSlot (4 * q) f0 f1 k).2.2.2 := by
  have e1 : 4 * q / 2 = 2 * q := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [exMerge, e1]
  · have a : 2 * k < 2 * q := by omega
    have b : 2 * k % 2 = 0 := by omega
    have c : 2 * k / 2 = k := by omega
    simp only [a, b, c, ↓reduceIte]
  · have a : 2 * k + 1 < 2 * q := by omega
    have b : ¬ ((2 * k + 1) % 2 = 0) := by omega
    have c : (2 * k + 1) / 2 = k := by omega
    simp only [a, b, c, ↓reduceIte]
  · have a : ¬ (2 * q + 2 * k < 2 * q) := by omega
    have b : (2 * q + 2 * k - 2 * q) % 2 = 0 := by omega
    have c : (2 * q + 2 * k - 2 * q) / 2 = k := by omega
    simp only [a, b, c, ↓reduceIte]
  · have a : ¬ (2 * q + 2 * k + 1 < 2 * q) := by omega
    have b : ¬ ((2 * q + 2 * k + 1 - 2 * q) % 2 = 0) := by omega
    have c : (2 * q + 2 * k + 1 - 2 * q) / 2 = k := by omega
    simp only [a, b, c, ↓reduceIte]

-- the statement of `Math.WalkError.slotMul_at`, restated
theorem ig_slotMul_at {R : Type} [Ring R] (q k : ℕ) (hk : k < q) (w : ℕ → R × R) (r : WalkPoly R) :
    slotMul (4 * q) w r k = (cmul (r k) (r (q + k)) (w k).1 (w k).2).1 ∧
      slotMul (4 * q) w r (q + k) = (cmul (r k) (r (q + k)) (w k).1 (w k).2).2 := by
  have e1 : 4 * q / 4 = q := by omega
  have b : ¬ (q + k < q) := by omega
  have c : q + k - q = k := by omega
  constructor <;> simp only [slotMul, e1, hk, b, c, ↓reduceIte]

theorem ig_slot_core (x y Ur Ui wr wi : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x * ((Ur - (x - y) / (x + y) * wr + wr) ^ 2 + (Ui - (x - y) / (x + y) * wi + wi) ^ 2) +
      y * ((Ur - (x - y) / (x + y) * wr - wr) ^ 2 + (Ui - (x - y) / (x + y) * wi - wi) ^ 2) =
    2 * ((x + y) / 2 * (Ur ^ 2 + Ui ^ 2) + 2 * x * y / (x + y) * (wr ^ 2 + wi ^ 2)) := by
  have h : x + y ≠ 0 := by positivity
  field_simp
  ring

/-- One merge: the parent energy is twice the children's energies (arithmetic child `U`, harmonic
child `V`, even input corrected by `−ρ ζ V`). -/
theorem ig_merge_energy (k : ℕ) (lam lamL lamR : ℕ → ℝ) (U V rL : WalkPoly ℝ)
    (hpos : ∀ c < 2 ^ k, 0 < lam (2 * c) ∧ 0 < lam (2 * c + 1))
    (hL : ∀ c < 2 ^ k, lamL c = (lam (2 * c) + lam (2 * c + 1)) / 2)
    (hR : ∀ c < 2 ^ k, lamR c = 2 * lam (2 * c) * lam (2 * c + 1) / (lam (2 * c) + lam (2 * c + 1)))
    (hr : ∀ c < 2 ^ k,
      rL c = U c - (lam (2 * c) - lam (2 * c + 1)) / (lam (2 * c) + lam (2 * c + 1)) *
          (V c * Real.cos (theta (2 ^ k + c)) - V (2 ^ k + c) * Real.sin (theta (2 ^ k + c))) ∧
      rL (2 ^ k + c) = U (2 ^ k + c) - (lam (2 * c) - lam (2 * c + 1)) / (lam (2 * c) + lam (2 * c + 1)) *
          (V c * Real.sin (theta (2 ^ k + c)) + V (2 ^ k + c) * Real.cos (theta (2 ^ k + c)))) :
    ig_slotQ lam (k + 1) (exMerge (4 * 2 ^ k) rL V) = 2 * (ig_slotQ lamL k U + ig_slotQ lamR k V) := by
  unfold ig_slotQ
  rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring, Math.Sensitivity.sum_pairs, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.mem_range] at hc
  try dsimp only
  obtain ⟨e0, e1, e2, e3⟩ := ig_exMerge_at (2 ^ k) c hc rL V
  rw [show 2 * 2 ^ k + (2 * c + 1) = 2 * 2 ^ k + 2 * c + 1 by ring, e0, e1, e2, e3]
  unfold exMergeSlot
  rw [show 4 * 2 ^ k / 4 = 2 ^ k by omega]
  simp only []
  obtain ⟨h1, h2⟩ := hr c hc
  obtain ⟨hx, hy⟩ := hpos c hc
  rw [h1, h2, hL c hc, hR c hc]
  set C := Real.cos (theta (2 ^ k + c))
  set S := Real.sin (theta (2 ^ k + c))
  have hcs : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have core := ig_slot_core (lam (2 * c)) (lam (2 * c + 1)) (U c) (U (2 ^ k + c))
    (V c * C - V (2 ^ k + c) * S) (V c * S + V (2 ^ k + c) * C) hx hy
  have hw : (V c * C - V (2 ^ k + c) * S) ^ 2 + (V c * S + V (2 ^ k + c) * C) ^ 2 =
      V c ^ 2 + V (2 ^ k + c) ^ 2 := by
    linear_combination (V c ^ 2 + V (2 ^ k + c) ^ 2) * hcs
  rw [hw] at core
  linear_combination core

/-- The ideal correction at child slot `c` (`m = 2^(k+2)`). -/
theorem ig_corr_at (T : IdealTree) (k d ps c : ℕ) (hc : c < 2 ^ k) (r : WalkPoly ℝ) :
    idealCorrect T (2 ^ (k + 1 + 1)) d ps r c =
        (T.level d (2 * ps * 2 ^ k + 2 * c) - T.level d (2 * ps * 2 ^ k + 2 * c + 1)) /
            (T.level d (2 * ps * 2 ^ k + 2 * c) + T.level d (2 * ps * 2 ^ k + 2 * c + 1)) *
          (r c * Real.cos (theta (2 ^ k + c)) - r (2 ^ k + c) * Real.sin (theta (2 ^ k + c))) ∧
      idealCorrect T (2 ^ (k + 1 + 1)) d ps r (2 ^ k + c) =
        (T.level d (2 * ps * 2 ^ k + 2 * c) - T.level d (2 * ps * 2 ^ k + 2 * c + 1)) /
            (T.level d (2 * ps * 2 ^ k + 2 * c) + T.level d (2 * ps * 2 ^ k + 2 * c + 1)) *
          (r c * Real.sin (theta (2 ^ k + c)) + r (2 ^ k + c) * Real.cos (theta (2 ^ k + c))) := by
  unfold idealCorrect
  rw [show 2 ^ (k + 1 + 1) = 4 * 2 ^ k by ring]
  obtain ⟨h1, h2⟩ := ig_slotMul_at (2 ^ k) c hc (idealMult T (4 * 2 ^ k) d ps) r
  rw [h1, h2]
  simp only [idealMult, cmul]
  rw [show 4 * 2 ^ k / 4 = 2 ^ k by omega]
  constructor <;> ring

/-- `2^L / 2^(d+1) = 2^k` when `d + 1 + k = L`. -/
theorem ig_pow_div (L d k : ℕ) (h : d + 1 + k = L) : 2 ^ L / 2 ^ (d + 1) = 2 ^ k := by
  rw [← h, pow_add, Nat.mul_div_cancel_left _ (by positivity)]

/-- **Energy of a subtree** (ideal tree, any input `t`, any target residues and history):
`2^k Σ_{visits} w_slot (z − c)² = Σ_s λ_s (W_s² + W_{2^k+s}²)` for the returned polynomial `W`. -/
theorem ig_tree_energy {n : ℕ} (f g F G : Poly n) (L : ℕ) (hN : n / 2 = 2 ^ L)
    (ha : ∀ i < 2 ^ L, 0 < slotDiag f g i) (tree : Bool) (res : ℕ → ℤ) (z : History)
    (w : ℕ → ℝ)
    (hw : ∀ p < 2 ^ L, w (if tree then n / 2 + p else p) = ig_nodeDiag (slotDiag f g) (2 ^ L) tree 0 L p 0) :
    ∀ k d p (t : WalkPoly ℝ), d + k = L → p < 2 ^ d →
      2 ^ k * ig_visE w (fun s => (z s : ℝ))
          (walkTree (idealArith (Math.Walk.idealTreeOf f g F G) n) n tree res z k d p t).visits
          (2 * (2 ^ L - (p + 1) * 2 ^ k)) =
        ig_slotQ (fun s => ig_nodeDiag (slotDiag f g) (2 ^ L) tree k d p s) k
          (walkTree (idealArith (Math.Walk.idealTreeOf f g F G) n) n tree res z k d p t).ret := by
  set T := Math.Walk.idealTreeOf f g F G with hTdef
  have hTl : ∀ d i, T.level d i = idealLevel (slotDiag f g) (2 ^ L) d i := by
    intro d i; show idealLevel _ (n / 2) d i = _; rw [hN]
  have hlpos : ∀ d, d ≤ L → ∀ i < 2 ^ L, 0 < idealLevel (slotDiag f g) (2 ^ L) d i :=
    fun d hd i hi => te_idealLevel_pos _ L ha d hd i hi
  intro k
  induction k with
  | zero =>
    intro d p t hd hp
    have hdL : d = L := by omega
    rw [hdL]
    have hpL : p < 2 ^ L := hdL ▸ hp
    have hw' := hw p hpL
    have hs : 2 * (2 ^ L - (p + 1) * 2 ^ 0) = 2 * (n / 2 - 1 - p) := by rw [hN]; simp; omega
    rw [hs]
    simp only [walkTree, idealArith, exactArith, ig_visE, ig_slotQ, pow_zero, Finset.range_one,
      Finset.sum_singleton, add_zero, one_mul]
    rw [hw']
    simp only [one_ne_zero, ite_false, ite_true]
    ring
  | succ k ih =>
    intro d p t hd hp
    have hk2 : (2 : ℕ) ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    have hwk : 2 ^ L / 2 ^ (d + 1) = 2 ^ k := ig_pow_div L d k (by omega)
    have hD : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hLp : 2 ^ L = 2 ^ d * 2 ^ (k + 1) := by rw [← pow_add]; congr 1; omega
    have hb : (p + 1) * 2 ^ (k + 1) ≤ 2 ^ L := by rw [hLp]; exact Nat.mul_le_mul_right _ hp
    set R := walkTree (idealArith T n) n tree res z k (d + 1) (2 * p + 1)
      (exSplit (2 ^ (k + 1 + 1)) t).2 with hR
    set ps := (if tree then 2 ^ d - 1 - p else p) with hps
    set corr := idealCorrect T (2 ^ (k + 1 + 1)) d ps R.ret with hcorr
    set tL : WalkPoly ℝ := fun i => if tree then (exSplit (2 ^ (k + 1 + 1)) t).1 i - corr i
      else (exSplit (2 ^ (k + 1 + 1)) t).1 i + corr i with htL
    set Lw := walkTree (idealArith T n) n tree res z k (d + 1) (2 * p) tL with hLw
    have hvis : (walkTree (idealArith T n) n tree res z (k + 1) d p t).visits = R.visits ++ Lw.visits := rfl
    have hret : (walkTree (idealArith T n) n tree res z (k + 1) d p t).ret =
        exMerge (2 ^ (k + 1 + 1)) (fun i => if tree then Lw.ret i + corr i else Lw.ret i - corr i) R.ret := rfl
    have hRlen : R.visits.length = 2 ^ (k + 1) := Math.Walk.walkTree_len _ _ _ _ _ _ _ _ _
    rw [hvis, hret, ig_visE_append, hRlen]
    have ihR := ih (d + 1) (2 * p + 1) (exSplit (2 ^ (k + 1 + 1)) t).2 (by omega) (by rw [hD]; omega)
    have ihL := ih (d + 1) (2 * p) tL (by omega) (by rw [hD]; omega)
    rw [← hR] at ihR
    rw [← hLw] at ihL
    have e1 : 2 * (2 ^ L - (p + 1) * 2 ^ (k + 1)) = 2 * (2 ^ L - (2 * p + 1 + 1) * 2 ^ k) := by
      rw [show (2 * p + 1 + 1) * 2 ^ k = (p + 1) * 2 ^ (k + 1) by ring]
    have e2 : 2 * (2 ^ L - (p + 1) * 2 ^ (k + 1)) + 2 ^ (k + 1) = 2 * (2 ^ L - (2 * p + 1) * 2 ^ k) := by
      have h3 : (p + 1) * 2 ^ (k + 1) = (2 * p + 1) * 2 ^ k + 2 ^ k := by ring
      have h4 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [h3] at hb ⊢; rw [h4]
      generalize (2 * p + 1) * 2 ^ k = X at *
      omega
    rw [e2, e1]
    have hsplit : (2 : ℝ) ^ (k + 1) * (ig_visE w (fun s => (z s : ℝ)) R.visits
        (2 * (2 ^ L - (2 * p + 1 + 1) * 2 ^ k)) + ig_visE w (fun s => (z s : ℝ)) Lw.visits
        (2 * (2 ^ L - (2 * p + 1) * 2 ^ k))) =
        2 * (2 ^ k * ig_visE w (fun s => (z s : ℝ)) Lw.visits (2 * (2 ^ L - (2 * p + 1) * 2 ^ k)) +
          2 ^ k * ig_visE w (fun s => (z s : ℝ)) R.visits (2 * (2 ^ L - (2 * p + 1 + 1) * 2 ^ k))) := by
      ring
    rw [hsplit, ihR, ihL, hk2]
    -- index facts
    have hidx : ∀ c < 2 ^ k, p * 2 ^ (k + 1) + 2 * c + 1 < 2 ^ L ∧
        (2 ^ d - 1 - p) * 2 ^ (k + 1) + 2 * c + 1 < 2 ^ L := by
      intro c hc
      have h5 : (2 ^ d - 1 - p) + 1 ≤ 2 ^ d := by omega
      have h6 : ((2 ^ d - 1 - p) + 1) * 2 ^ (k + 1) ≤ 2 ^ L := by rw [hLp]; exact Nat.mul_le_mul_right _ h5
      have h7 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have h8 : (p + 1) * 2 ^ (k + 1) = p * 2 ^ (k + 1) + 2 * 2 ^ k := by ring
      have h9 : ((2 ^ d - 1 - p) + 1) * 2 ^ (k + 1) = (2 ^ d - 1 - p) * 2 ^ (k + 1) + 2 * 2 ^ k := by ring
      rw [h8] at hb; rw [h9] at h6
      generalize p * 2 ^ (k + 1) = P at *
      generalize (2 ^ d - 1 - p) * 2 ^ (k + 1) = P' at *
      constructor <;> omega
    have hdL : d ≤ L := by omega
    have hdL1 : d + 1 ≤ L := by omega
    cases tree with
    | false =>
      refine (ig_merge_energy k _ _ _ Lw.ret R.ret _ ?_ ?_ ?_ ?_).symm
      · intro c hc
        simp only [ig_nodeDiag, Bool.false_eq_true, ↓reduceIte, ← add_assoc]
        exact ⟨hlpos d hdL _ (by have := (hidx c hc).1; omega), hlpos d hdL _ (hidx c hc).1⟩
      · intro c hc
        simp only [ig_nodeDiag, Bool.false_eq_true, ↓reduceIte, ← add_assoc]
        have := te_idealLevel_arith (slotDiag f g) (2 ^ L) d p c (by rw [hwk]; positivity) (by rw [hwk]; exact hc)
        rw [hwk] at this
        rw [show 2 * p * 2 ^ k + c = p * (2 * 2 ^ k) + c by ring, this,
          show p * 2 ^ (k + 1) = p * (2 * 2 ^ k) by ring]
      · intro c hc
        simp only [ig_nodeDiag, Bool.false_eq_true, ↓reduceIte, ← add_assoc]
        have := te_idealLevel_harm (slotDiag f g) (2 ^ L) d p c (by rw [hwk]; positivity) (by rw [hwk]; exact hc)
        rw [hwk] at this
        rw [show (2 * p + 1) * 2 ^ k + c = p * (2 * 2 ^ k) + 2 ^ k + c by ring, this,
          show p * 2 ^ (k + 1) = p * (2 * 2 ^ k) by ring]
      · intro c hc
        have hpp : ps = p := by simp [hps]
        obtain ⟨c1, c2⟩ := ig_corr_at T k d p c hc R.ret
        rw [show 2 * p * 2 ^ k = p * 2 ^ (k + 1) by ring] at c1 c2
        simp only [hTl] at c1 c2
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hcorr, hpp, c1, c2]
        simp only [ig_nodeDiag, Bool.false_eq_true, ↓reduceIte, ← add_assoc]
        exact ⟨trivial, trivial⟩
    | true =>
      have hps' : ps = 2 ^ d - 1 - p := by simp [hps]
      have ex1 : ∀ c < 2 ^ k, 0 < idealLevel (slotDiag f g) (2 ^ L) d (ps * 2 ^ (k + 1) + 2 * c) ∧
          0 < idealLevel (slotDiag f g) (2 ^ L) d (ps * 2 ^ (k + 1) + 2 * c + 1) := by
        intro c hc
        rw [hps']
        exact ⟨hlpos d hdL _ (by have := (hidx c hc).2; omega), hlpos d hdL _ (hidx c hc).2⟩
      refine (ig_merge_energy k _ _ _ Lw.ret R.ret _ ?_ ?_ ?_ ?_).symm
      · intro c hc
        simp only [ig_nodeDiag, ↓reduceIte, ← add_assoc]
        obtain ⟨x1, x2⟩ := ex1 c hc
        rw [← hps']
        exact ⟨by positivity, by positivity⟩
      · intro c hc
        simp only [ig_nodeDiag, ↓reduceIte, ← add_assoc]
        have hi : (2 ^ (d + 1) - 1 - 2 * p) * 2 ^ k + c = ps * (2 * 2 ^ k) + 2 ^ k + c := by
          have : 2 ^ (d + 1) - 1 - 2 * p = 2 * ps + 1 := by rw [hps', hD]; omega
          rw [this]; ring
        have := te_idealLevel_harm (slotDiag f g) (2 ^ L) d ps c (by rw [hwk]; positivity) (by rw [hwk]; exact hc)
        rw [hwk] at this
        rw [hi, this, ← hps', show ps * 2 ^ (k + 1) = ps * (2 * 2 ^ k) by ring]
        obtain ⟨x1, x2⟩ := ex1 c hc
        rw [show ps * 2 ^ (k + 1) = ps * (2 * 2 ^ k) by ring] at x1 x2
        have := x1.ne'
        have := x2.ne'
        have : idealLevel (slotDiag f g) (2 ^ L) d (ps * (2 * 2 ^ k) + 2 * c) +
            idealLevel (slotDiag f g) (2 ^ L) d (ps * (2 * 2 ^ k) + 2 * c + 1) ≠ 0 := by positivity
        field_simp
        ring
      · intro c hc
        simp only [ig_nodeDiag, ↓reduceIte, ← add_assoc]
        have hi : (2 ^ (d + 1) - 1 - (2 * p + 1)) * 2 ^ k + c = ps * (2 * 2 ^ k) + c := by
          have : 2 ^ (d + 1) - 1 - (2 * p + 1) = 2 * ps := by rw [hps', hD]; omega
          rw [this]; ring
        have := te_idealLevel_arith (slotDiag f g) (2 ^ L) d ps c (by rw [hwk]; positivity) (by rw [hwk]; exact hc)
        rw [hwk] at this
        rw [hi, this, ← hps', show ps * 2 ^ (k + 1) = ps * (2 * 2 ^ k) by ring]
        obtain ⟨x1, x2⟩ := ex1 c hc
        rw [show ps * 2 ^ (k + 1) = ps * (2 * 2 ^ k) by ring] at x1 x2
        have := x1.ne'
        have := x2.ne'
        have : idealLevel (slotDiag f g) (2 ^ L) d (ps * (2 * 2 ^ k) + 2 * c) +
            idealLevel (slotDiag f g) (2 ^ L) d (ps * (2 * 2 ^ k) + 2 * c + 1) ≠ 0 := by positivity
        field_simp
        ring
      · intro c hc
        obtain ⟨c1, c2⟩ := ig_corr_at T k d ps c hc R.ret
        rw [show 2 * ps * 2 ^ k = ps * 2 ^ (k + 1) by ring] at c1 c2
        simp only [hTl] at c1 c2
        obtain ⟨x1, x2⟩ := ex1 c hc
        simp only [↓reduceIte]
        rw [hcorr, c1, c2]
        simp only [ig_nodeDiag, ↓reduceIte, ← hps', ← add_assoc]
        set x := idealLevel (slotDiag f g) (2 ^ L) d (ps * 2 ^ (k + 1) + 2 * c)
        set y := idealLevel (slotDiag f g) (2 ^ L) d (ps * 2 ^ (k + 1) + 2 * c + 1)
        have hxy : x + y ≠ 0 := by positivity
        have hx0 := x1.ne'
        have hy0 := x2.ne'
        have hρ : (x - y) / (x + y) = -((12289 ^ 2 / x - 12289 ^ 2 / y) / (12289 ^ 2 / x + 12289 ^ 2 / y)) := by
          field_simp
          ring
        rw [hρ]
        constructor <;> ring

/-! #### The merge tree evaluates the subtree polynomial (exact FFT) -/

/-- Evaluation point of slot `s` of a node with `2^k` slots (`i` at a leaf). -/
noncomputable def ig_rootK (k s : ℕ) : ℂ := if k = 0 then Complex.I else Math.Spectrum.rootAt (2 ^ k) s

theorem ig_rootK_sq (k c : ℕ) (hk : k + 1 ≤ 9) (hc : c < 2 ^ k) :
    Math.Spectrum.omega (2 ^ k + c) ^ 2 = ig_rootK k c := by
  unfold ig_rootK
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    have hc0 : c = 0 := by simpa using hc
    subst hc0
    have h := Math.Spectrum.rootAt_two_sq 0 (by norm_num)
    simp only [Math.Spectrum.rootAt, pow_zero, if_true] at h ⊢
    simpa using h
  · rw [if_neg (by omega)]
    exact Math.Spectrum.omega_sq k c hpos (by omega) hc

theorem ig_rootK_succ (k c : ℕ) :
    ig_rootK (k + 1) (2 * c) = Math.Spectrum.omega (2 ^ k + c) ∧
      ig_rootK (k + 1) (2 * c + 1) = -Math.Spectrum.omega (2 ^ k + c) := by
  unfold ig_rootK Math.Spectrum.rootAt
  have e1 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
  have e2 : 2 * c / 2 = c := by omega
  have e3 : (2 * c + 1) / 2 = c := by omega
  have e4 : 2 * c % 2 = 0 := by omega
  have e5 : (2 * c + 1) % 2 = 1 := by omega
  simp only [Nat.succ_ne_zero, if_false, e1, e2, e3, e4, e5, if_true, one_ne_zero]
  constructor <;> ring

theorem ig_merge_cv (k c : ℕ) (hc : c < 2 ^ k) (f0 f1 : WalkPoly ℝ) :
    (⟨exMerge (4 * 2 ^ k) f0 f1 (2 * c), exMerge (4 * 2 ^ k) f0 f1 (2 * 2 ^ k + 2 * c)⟩ : ℂ) =
        ⟨f0 c, f0 (2 ^ k + c)⟩ + Math.Spectrum.omega (2 ^ k + c) * ⟨f1 c, f1 (2 ^ k + c)⟩ ∧
      (⟨exMerge (4 * 2 ^ k) f0 f1 (2 * c + 1), exMerge (4 * 2 ^ k) f0 f1 (2 * 2 ^ k + 2 * c + 1)⟩ : ℂ) =
        ⟨f0 c, f0 (2 ^ k + c)⟩ - Math.Spectrum.omega (2 ^ k + c) * ⟨f1 c, f1 (2 ^ k + c)⟩ := by
  obtain ⟨e0, e1, e2, e3⟩ := ig_exMerge_at (2 ^ k) c hc f0 f1
  rw [e0, e1, e2, e3]
  unfold exMergeSlot
  rw [show 4 * 2 ^ k / 4 = 2 ^ k by omega]
  constructor <;> apply Complex.ext <;>
    simp [Math.Spectrum.omega, Complex.mul_re, Complex.mul_im, Math.Walk.theta_eq] <;> ring

theorem ig_bitRev_even (b p : ℕ) : KeyDomain.bitRev (b + 1) (2 * p) = KeyDomain.bitRev b p := by
  simp [KeyDomain.bitRev]

theorem ig_bitRev_odd (b p : ℕ) : KeyDomain.bitRev (b + 1) (2 * p + 1) = 2 ^ b + KeyDomain.bitRev b p := by
  simp only [KeyDomain.bitRev]
  rw [show (2 * p + 1) % 2 = 1 by omega, show (2 * p + 1) / 2 = p by omega, one_mul]

/-- **Exact FFT of a subtree**: slot `s` of `F_v(b_v − z_v)` (as a complex number) is the subtree
polynomial (coefficients `V(st + i·2^(L−k))`, `st = rev_{L−k}(p)`) at the slot's root, divided by `q`. -/
theorem ig_fft (n L : ℕ) (hn : n = 2 ^ (L + 1)) (hL : L ≤ 9) (res : ℕ → ℤ) (zl : History) (V : ℕ → ℤ)
    (hV : ∀ p < 2 ^ L, V (leafCoord n p) = res (leafCoord n p) - 12289 * zl (2 * (n / 2 - 1 - p)) ∧
      V (leafCoord n p + 2 ^ L) = res (leafCoord n p + n / 2) - 12289 * zl (2 * (n / 2 - 1 - p) + 1)) :
    ∀ k p, k ≤ L → p < 2 ^ (L - k) → ∀ s < 2 ^ k,
      (⟨Math.Walk.fourierReturn n res zl k p s, Math.Walk.fourierReturn n res zl k p (2 ^ k + s)⟩ : ℂ) =
        Math.Spectrum.lanePoly V (KeyDomain.bitRev (L - k) p) (2 ^ (L - k)) (2 ^ (k + 1)) (ig_rootK k s) /
          12289 := by
  obtain ⟨hLL, hN⟩ := Math.Walk.mw_leafLevel L n hn
  intro k
  induction k with
  | zero =>
    intro p _ hp s hs
    have hs0 : s = 0 := by simpa using hs
    subst hs0
    obtain ⟨v1, v2⟩ := hV p (by simpa using hp)
    have hlc : leafCoord n p = KeyDomain.bitRev L p := by unfold leafCoord; rw [hLL]
    simp only [Math.Walk.fourierReturn, Nat.sub_zero, pow_zero, zero_add, if_true, one_ne_zero, if_false,
      ig_rootK]
    unfold Math.Spectrum.lanePoly
    rw [← hlc, show (2 : ℕ) ^ (0 + 1) = 2 by norm_num]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one,
      zero_mul, add_zero, one_mul, pow_one]
    rw [v1, v2, hN]
    apply Complex.ext <;> simp <;> ring
  | succ k ih =>
    intro p hk hp s hs
    have hkL : k + 1 ≤ L := hk
    have hLk : L - k = (L - (k + 1)) + 1 := by omega
    have hp2 : 2 * p + 1 < 2 ^ (L - k) := by rw [hLk, pow_succ]; omega
    have h4 : (2 : ℕ) ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    set b := L - (k + 1) with hb
    have hst0 : KeyDomain.bitRev (L - k) (2 * p) = KeyDomain.bitRev b p := by rw [hLk, ig_bitRev_even]
    have hst1 : KeyDomain.bitRev (L - k) (2 * p + 1) = KeyDomain.bitRev b p + 2 ^ b := by
      rw [hLk, ig_bitRev_odd, add_comm]
    have hstr : (2 : ℕ) ^ (L - k) = 2 * 2 ^ b := by rw [hLk, pow_succ]; ring
    obtain ⟨c, rfl | rfl⟩ : ∃ c, s = 2 * c ∨ s = 2 * c + 1 := ⟨s / 2, by omega⟩
    all_goals
      have hc : c < 2 ^ k := by omega
      have i0 := ih (2 * p) (by omega) (by omega) c hc
      have i1 := ih (2 * p + 1) (by omega) hp2 c hc
      rw [hst0, hstr] at i0
      rw [hst1, hstr] at i1
      obtain ⟨m0, m1⟩ := ig_merge_cv k c hc (Math.Walk.fourierReturn n res zl k (2 * p))
        (Math.Walk.fourierReturn n res zl k (2 * p + 1))
      obtain ⟨r0, r1⟩ := ig_rootK_succ k c
      have hsq := ig_rootK_sq k c (by omega) hc
      show (⟨exMerge (2 ^ (k + 1 + 1)) _ _ _, exMerge (2 ^ (k + 1 + 1)) _ _ _⟩ : ℂ) = _
      rw [h4, h2]
      rw [h2] at i0 i1
      conv_rhs => rw [show (4 * 2 ^ k : ℕ) = 2 * (2 * 2 ^ k) by ring]
      rw [Math.Spectrum.lanePoly_split]
    · rw [m0, i0, i1, r0, hsq]
      ring
    · rw [show 2 * 2 ^ k + (2 * c + 1) = 2 * 2 ^ k + 2 * c + 1 by ring, m1, i0, i1, r1, neg_sq, hsq]
      ring

/-! #### Root level: the energy identity of the whole traversal -/

theorem ig_visE_sum (w zl : ℕ → ℝ) (dv : Visit ℝ) : ∀ (vs : List (Visit ℝ)) (s0 : ℕ),
    ig_visE w zl vs s0 = ∑ i ∈ Finset.range vs.length,
      w (vs.getD i dv).slot * (zl (s0 + i) - (vs.getD i dv).center) ^ 2
  | [], _ => by simp [ig_visE]
  | v :: vs, s0 => by
    rw [ig_visE, ig_visE_sum w zl dv vs (s0 + 1), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show s0 + 1 + i = s0 + (i + 1) by ring]

theorem ig_visE_map (w zl : ℕ → ℝ) (c : ℕ) : ∀ (vs : List (Visit ℝ)) (s0 : ℕ),
    ig_visE w zl (vs.map (fun v => { v with coord := c + v.coord })) s0 = ig_visE w zl vs s0
  | [], _ => rfl
  | v :: vs, s0 => by simp only [List.map_cons, ig_visE, ig_visE_map w zl c vs]

theorem ig_visE_shift (w zl : ℕ → ℝ) (m : ℕ) : ∀ (vs : List (Visit ℝ)) (s0 : ℕ),
    ig_visE w zl vs (m + s0) = ig_visE w (fun s => zl (m + s)) vs s0
  | [], _ => rfl
  | v :: vs, s0 => by
    simp only [ig_visE]
    rw [← ig_visE_shift w zl m vs (s0 + 1), add_assoc]

theorem ig_coordStep_leaf (n L : ℕ) (hn : n = 2 ^ (L + 1)) (p : ℕ) (hp : p < n / 2) :
    coordStep n (n + leafCoord n p) = 2 * (n / 2 - 1 - p) ∧
      coordStep n (n + (leafCoord n p + n / 2)) = 2 * (n / 2 - 1 - p) + 1 := by
  obtain ⟨hL, hN⟩ := Math.Walk.mw_leafLevel L n hn
  have hj : leafCoord n p < n / 2 := by
    unfold leafCoord; rw [hL, hN]; exact Math.Walk.mw_bitRev_lt _ _
  have hinv : leafCoord n (leafCoord n p) = p := by
    unfold leafCoord; rw [hL]; exact Math.Walk.mw_bitRev_invol L p (by rw [← hN]; exact hp)
  have hN0 : 0 < n / 2 := by omega
  constructor
  · simp only [coordStep]
    rw [if_neg (by omega), if_neg (by omega), show n + leafCoord n p - n = leafCoord n p by omega,
      Nat.mod_eq_of_lt hj, hinv, Nat.div_eq_of_lt hj, add_zero]
  · simp only [coordStep]
    rw [if_neg (by omega), if_neg (by omega),
      show n + (leafCoord n p + n / 2) - n = leafCoord n p + n / 2 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj, hinv,
      show (leafCoord n p + n / 2) / (n / 2) = 1 by
        rw [Nat.add_div_right _ hN0, Nat.div_eq_of_lt hj]]

theorem ig_coordStep_left (n k : ℕ) (hk : k < n) : coordStep n k = n + coordStep n (n + k) := by
  simp only [coordStep]
  rw [if_pos hk, if_pos hk, if_neg (by omega), if_neg (by omega), show n + k - n = k by omega]

theorem ig_lanePoly_eval {n : ℕ} (V : ℕ → ℤ) (z : ℂ) :
    Math.Spectrum.lanePoly V 0 1 n z = KeyDomain.eval (fun k : Fin n => V k) z := by
  unfold Math.Spectrum.lanePoly KeyDomain.eval
  rw [← Fin.sum_univ_eq_sum_range (fun k => (V (0 + k * 1) : ℂ) * z ^ k)]
  simp

theorem ig_eval_zero {n : ℕ} (z : ℂ) : KeyDomain.eval (0 : Poly n) z = 0 := by
  simp [KeyDomain.eval]

/-- Parseval in slot order. -/
theorem ig_slot_parseval {n : ℕ} (hn : n = 512 ∨ n = 1024) (a : Poly n) :
    ∑ j ∈ Finset.range (n / 2), Complex.normSq (KeyDomain.eval a (Math.Spectrum.slotRoot n j)) =
      ((n / 2 : ℕ) : ℝ) * (KeyDomain.sqNorm a : ℝ) := by
  have h := Math.Spectrum.slotDiag_sum hn a 0 id
  simp only [id, slotDiag, KeyDomain.diag, ig_eval_zero, map_zero, add_zero] at h
  rw [h, Math.KeyCondition.parseval (by rcases hn with rfl | rfl <;> norm_num)
    (by rcases hn with rfl | rfl <;> norm_num) a]

theorem ig_root_core (x1 x2 y1 y2 f1 f2 g1 g2 F1 F2 G1 G2 : ℝ)
    (ha : 0 < f1 ^ 2 + f2 ^ 2 + g1 ^ 2 + g2 ^ 2) :
    ((f1 ^ 2 + f2 ^ 2 + g1 ^ 2 + g2 ^ 2) * (F1 ^ 2 + F2 ^ 2 + G1 ^ 2 + G2 ^ 2) -
        ((F1 * f1 + F2 * f2 + G1 * g1 + G2 * g2) ^ 2 + (F2 * f1 - F1 * f2 + G2 * g1 - G1 * g2) ^ 2)) /
        (f1 ^ 2 + f2 ^ 2 + g1 ^ 2 + g2 ^ 2) * (y1 ^ 2 + y2 ^ 2) +
      (f1 ^ 2 + f2 ^ 2 + g1 ^ 2 + g2 ^ 2) *
        (((F1 * f1 + F2 * f2 + G1 * g1 + G2 * g2) / (f1 ^ 2 + f2 ^ 2 + g1 ^ 2 + g2 ^ 2) * y1 -
              (F2 * f1 - F1 * f2 + G2 * g1 - G1 * g2) / (f1 ^ 2 + f2 ^ 2 + g1 ^ 2 + g2 ^ 2) * y2 + x1) ^ 2 +
          ((F1 * f1 + F2 * f2 + G1 * g1 + G2 * g2) / (f1 ^ 2 + f2 ^ 2 + g1 ^ 2 + g2 ^ 2) * y2 +
              (F2 * f1 - F1 * f2 + G2 * g1 - G1 * g2) / (f1 ^ 2 + f2 ^ 2 + g1 ^ 2 + g2 ^ 2) * y1 + x2) ^ 2) =
    (x1 * g1 - x2 * g2 + (y1 * G1 - y2 * G2)) ^ 2 + (x1 * g2 + x2 * g1 + (y1 * G2 + y2 * G1)) ^ 2 +
      ((x1 * f1 - x2 * f2 + (y1 * F1 - y2 * F2)) ^ 2 + (x1 * f2 + x2 * f1 + (y1 * F2 + y2 * F1)) ^ 2) := by
  have h : f1 ^ 2 + f2 ^ 2 + g1 ^ 2 + g2 ^ 2 ≠ 0 := ha.ne'
  field_simp
  ring

/-- `negMul` of a scaled integer vector with an integer polynomial, over `ℝ`. -/
theorem ig_negMul_scale {n : ℕ} (u g : Poly n) (c : ℝ) (k : Fin n) :
    negMul (fun i => c * (u i : ℝ)) (polyR g) k = c * ((negMul u g k : ℤ) : ℝ) := by
  unfold negMul polyR
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> ring

theorem ig_slot_complex (x y fh gh Fh Gh : ℂ) (ha : 0 < Complex.normSq fh + Complex.normSq gh) :
    ((Complex.normSq fh + Complex.normSq gh) * (Complex.normSq Fh + Complex.normSq Gh) -
        Complex.normSq (Fh * (starRingEnd ℂ) fh + Gh * (starRingEnd ℂ) gh)) /
        (Complex.normSq fh + Complex.normSq gh) * Complex.normSq y +
      (Complex.normSq fh + Complex.normSq gh) *
        Complex.normSq ((Fh * (starRingEnd ℂ) fh + Gh * (starRingEnd ℂ) gh) /
          ((Complex.normSq fh + Complex.normSq gh : ℝ) : ℂ) * y + x) =
    Complex.normSq (x * gh + y * Gh) + Complex.normSq (x * fh + y * Fh) := by
  have ha' : 0 < fh.re ^ 2 + fh.im ^ 2 + gh.re ^ 2 + gh.im ^ 2 := by
    simp only [Complex.normSq_apply] at ha; nlinarith
  have core := ig_root_core x.re x.im y.re y.im fh.re fh.im gh.re gh.im Fh.re Fh.im Gh.re Gh.im ha'
  have e : Complex.normSq fh + Complex.normSq gh = fh.re ^ 2 + fh.im ^ 2 + gh.re ^ 2 + gh.im ^ 2 := by
    simp only [Complex.normSq_apply]; ring
  rw [e]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
  linear_combination core

/-- The real point in terms of the integer polynomials `P₀ = a₀ − q z₀`, `P₁ = a₁ − q z₁`. -/
theorem ig_sigPoint_P {n : ℕ} (f g F G : Poly n) (tg : Target) (z : History) (P0 P1 : Poly n)
    (h0 : ∀ k : Fin n, P0 k = tg.a0 k.val - 12289 * z (coordStep n k))
    (h1 : ∀ k : Fin n, P1 k = tg.a1 k.val - 12289 * z (coordStep n (n + k.val))) :
    sq2 (sigPointR f g F G tg z) =
      (((KeyDomain.sqNorm (negMul P0 g + negMul P1 G) : ℤ) : ℝ) +
        ((KeyDomain.sqNorm (negMul P0 f + negMul P1 F) : ℤ) : ℝ)) / 12289 ^ 2 := by
  have e0 : (fun k : Fin n => (z (coordStep n k) : ℝ) - (tg.a0 k.val : ℝ) / 12289) =
      fun k => (-1 / 12289 : ℝ) * (P0 k : ℝ) := by
    funext k; rw [h0 k]; push_cast; ring
  have e1 : (fun k : Fin n => (z (coordStep n (n + k.val)) : ℝ) - (tg.a1 k.val : ℝ) / 12289) =
      fun k => (-1 / 12289 : ℝ) * (P1 k : ℝ) := by
    funext k; rw [h1 k]; push_cast; ring
  unfold sq2 dot2 sigPointR
  simp only []
  rw [e0, e1]
  unfold KeyDomain.sqNorm
  push_cast
  rw [add_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Pi.add_apply, ig_negMul_scale]
    push_cast
    ring
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Pi.add_apply, Pi.neg_apply, ig_negMul_scale]
    push_cast
    ring

theorem ig_slot_term (r l x y fh gh Fh Gh : ℂ) (ha : 0 < Complex.normSq fh + Complex.normSq gh)
    (hdet : (Complex.normSq fh + Complex.normSq gh) * (Complex.normSq Fh + Complex.normSq Gh) -
      Complex.normSq (Fh * (starRingEnd ℂ) fh + Gh * (starRingEnd ℂ) gh) = 12289 ^ 2)
    (hr : r = y / 12289)
    (hl : l = (Fh * (starRingEnd ℂ) fh + Gh * (starRingEnd ℂ) gh) /
      ((Complex.normSq fh + Complex.normSq gh : ℝ) : ℂ) * r + x / 12289) :
    12289 ^ 2 / (Complex.normSq fh + Complex.normSq gh) * Complex.normSq r +
        (Complex.normSq fh + Complex.normSq gh) * Complex.normSq l =
      (Complex.normSq (x * gh + y * Gh) + Complex.normSq (x * fh + y * Fh)) / 12289 ^ 2 := by
  have core := ig_slot_complex x y fh gh Fh Gh ha
  rw [hdet] at core
  have hl' : l = ((Fh * (starRingEnd ℂ) fh + Gh * (starRingEnd ℂ) gh) /
      ((Complex.normSq fh + Complex.normSq gh : ℝ) : ℂ) * y + x) / (12289 : ℂ) := by
    rw [hl, hr]; ring
  rw [hl', hr, Complex.normSq_div, Complex.normSq_div]
  have hq : Complex.normSq (12289 : ℂ) = 12289 ^ 2 := by
    rw [show (12289 : ℂ) = ((12289 : ℝ) : ℂ) by norm_cast, Complex.normSq_ofReal]; ring
  rw [hq, ← core]
  have := ha.ne'
  field_simp

/-- **Energy identity of the ideal traversal** (integer histories, any target): the weighted
residual energy equals `‖X‖²`. -/
theorem ig_energy {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (tg : Target) (z : History) :
    ∑ j ∈ Finset.range (2 * n), (sigmaSig n / stepSigma f g j) ^ 2 * resid f g F G tg z j ^ 2 =
      sq2 (sigPointR f g F G tg z) := by
  obtain ⟨L, hN, -, hn, hR⟩ := ig_rootMeans hK
  have hL19 : 1 ≤ L ∧ L ≤ 9 := by
    obtain ⟨L', hn2', -, -, h1, h9, -⟩ := Math.te_deg_facts n hK.deg
    have : L' = L := Nat.pow_right_injective (le_refl 2) (hn2'.symm.trans hN)
    omega
  obtain ⟨hLL, -⟩ := Math.Walk.mw_leafLevel L n hn
  have ha : ∀ i < 2 ^ L, 0 < slotDiag f g i := hR.pos
  have hn2 : n = 2 * 2 ^ L := by rw [hn, pow_succ]; ring
  set a := slotDiag f g with hadef
  set T := Math.Walk.idealTreeOf f g F G with hTdef
  have hσ : 0 < sigmaSig n := by linarith [(ig_sigma_bounds hK.deg).1]
  set w : ℕ → ℝ := fun sl => (sigmaSig n / idealLeafSigma a n sl) ^ 2 with hwdef
  have hleafEq : ∀ p, idealLeaf a (n / 2) p = idealLevel a (2 ^ L) L p := fun p => by
    unfold idealLeaf; rw [hN, Nat.log2_two_pow]
  have hleaf : ∀ p < 2 ^ L, 0 < idealLevel a (2 ^ L) L p := fun p hp =>
    te_idealLevel_pos a L ha L le_rfl p hp
  have hwF : ∀ p < 2 ^ L, w (if false = true then n / 2 + p else p) = ig_nodeDiag a (2 ^ L) false 0 L p 0 := by
    intro p hp
    simp only [Bool.false_eq_true, ↓reduceIte, hwdef, ig_nodeDiag, pow_zero, mul_one, add_zero]
    unfold idealLeafSigma
    rw [if_pos (by omega), hleafEq]
    have hD := hleaf p hp
    have hs := Real.sqrt_pos.2 hD
    rw [show sigmaSig n / (sigmaSig n / Real.sqrt (idealLevel a (2 ^ L) L p)) =
      Real.sqrt (idealLevel a (2 ^ L) L p) by field_simp]
    exact Real.sq_sqrt hD.le
  have hwT : ∀ p < 2 ^ L, w (if true = true then n / 2 + p else p) = ig_nodeDiag a (2 ^ L) true 0 L p 0 := by
    intro p hp
    simp only [↓reduceIte, hwdef, ig_nodeDiag, pow_zero, mul_one, add_zero]
    unfold idealLeafSigma
    rw [if_neg (by omega), hleafEq, show n - 1 - (n / 2 + p) = 2 ^ L - 1 - p by omega]
    have hD := hleaf (2 ^ L - 1 - p) (by omega)
    have hs := Real.sqrt_pos.2 hD
    rw [show sigmaSig n / (sigmaSig n * Real.sqrt (idealLevel a (2 ^ L) L (2 ^ L - 1 - p)) / 12289) =
      12289 / Real.sqrt (idealLevel a (2 ^ L) L (2 ^ L - 1 - p)) by field_simp, div_pow, Real.sq_sqrt hD.le]
  -- the two trees
  set Rt := walkTree (idealArith T n) n true tg.a1 z L 0 0 (fun _ => 0) with hRt
  set tL := idealRoot T n Rt.ret with htL
  set Lt := walkTree (idealArith T n) n false tg.a0 (fun s => z (n + s)) L 0 0 tL with hLt
  have hwalk : (walk (idealArith T n) n tg z).visits n =
      Rt.visits.map (fun v => { v with coord := n + v.coord }) ++ Lt.visits := by
    simp only [walk, WalkOut.visits, hLL]; rfl
  have hv := Math.Walk.walk_visit_coords (idealArith T n) L n hn tg z
  -- LHS as a visit energy
  have hLHS : ∑ j ∈ Finset.range (2 * n), (sigmaSig n / stepSigma f g j) ^ 2 * resid f g F G tg z j ^ 2 =
      ig_visE w (fun s => (z s : ℝ)) ((walk (idealArith T n) n tg z).visits n) 0 := by
    rw [ig_visE_sum w _ ⟨0, 0, (idealArith T n).zero⟩, hv.1]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hs := (hv.2 j hj).2
    unfold stepSigma resid idealCenters cIdeal WalkOut.centers
    rw [zero_add, ← hs]
    have hjl : j < ((walk (idealArith T n) n tg z).visits n).length := by rw [hv.1]; exact hj
    have hc : (((walk (idealArith T n) n tg z).visits n).map (fun v : Visit ℝ => v.center)).getD j 0 =
        (((walk (idealArith T n) n tg z).visits n).getD j ⟨0, 0, (idealArith T n).zero⟩).center := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjl), List.getD_eq_getElem _ _ hjl,
        List.getElem_map]
    rw [hc]
  have hE_R := ig_tree_energy f g F G L hN ha true tg.a1 z w hwT L 0 0 (fun _ => 0) (by omega) (by simp)
  have hE_L := ig_tree_energy f g F G L hN ha false tg.a0 (fun s => z (n + s)) w hwF L 0 0 tL (by omega) (by simp)
  rw [← hRt] at hE_R
  rw [← hLt] at hE_L
  have h00 : 2 * (2 ^ L - (0 + 1) * 2 ^ L) = 0 := by simp
  rw [h00] at hE_R hE_L
  have hlen : Rt.visits.length = n := by rw [Math.Walk.walkTree_len, hn]
  have hsplit : ig_visE w (fun s => (z s : ℝ)) ((walk (idealArith T n) n tg z).visits n) 0 =
      ig_visE w (fun s => (z s : ℝ)) Rt.visits 0 + ig_visE w (fun s => (z (n + s) : ℝ)) Lt.visits 0 := by
    rw [hwalk, ig_visE_append, ig_visE_map, List.length_map, hlen, zero_add,
      show n = n + 0 by ring, ig_visE_shift]
    simp only [add_zero]
  rw [hLHS, hsplit]
  -- returns
  have hRret : ∀ i < 2 ^ (L + 1), Rt.ret i = Math.Walk.fourierReturn n tg.a1 z L 0 i := by
    intro i hi
    have := Math.Walk.walk_return_cancellation (idealCorrect T) (idealRoot T n) n true tg.a1 z L 0 0
      (fun _ => 0) i hi
    rw [zero_add] at this
    exact this
  have hLret : ∀ i < 2 ^ (L + 1), Lt.ret i = tL i + Math.Walk.fourierReturn n tg.a0 (fun s => z (n + s)) L 0 i :=
    fun i hi => Math.Walk.walk_return_cancellation (idealCorrect T) (idealRoot T n) n false tg.a0
      (fun s => z (n + s)) L 0 0 tL i hi
  -- the integer polynomials and their transforms
  set P0 : Poly n := fun k => tg.a0 k.val - 12289 * z (coordStep n k) with hP0
  set P1 : Poly n := fun k => tg.a1 k.val - 12289 * z (coordStep n (n + k.val)) with hP1
  have hX := ig_sigPoint_P f g F G tg z P0 P1 (fun k => rfl) (fun k => rfl)
  have hV1 : ∀ p < 2 ^ L, (fun k => tg.a1 k - 12289 * z (coordStep n (n + k))) (leafCoord n p) =
      tg.a1 (leafCoord n p) - 12289 * z (2 * (n / 2 - 1 - p)) ∧
      (fun k => tg.a1 k - 12289 * z (coordStep n (n + k))) (leafCoord n p + 2 ^ L) =
      tg.a1 (leafCoord n p + n / 2) - 12289 * z (2 * (n / 2 - 1 - p) + 1) := by
    intro p hp
    obtain ⟨c1, c2⟩ := ig_coordStep_leaf n L hn p (by omega)
    simp only []
    rw [c1, ← hN, c2]
    exact ⟨rfl, rfl⟩
  have hV0 : ∀ p < 2 ^ L, (fun k => tg.a0 k - 12289 * z (coordStep n k)) (leafCoord n p) =
      tg.a0 (leafCoord n p) - 12289 * (fun s => z (n + s)) (2 * (n / 2 - 1 - p)) ∧
      (fun k => tg.a0 k - 12289 * z (coordStep n k)) (leafCoord n p + 2 ^ L) =
      tg.a0 (leafCoord n p + n / 2) - 12289 * (fun s => z (n + s)) (2 * (n / 2 - 1 - p) + 1) := by
    intro p hp
    obtain ⟨c1, c2⟩ := ig_coordStep_leaf n L hn p (by omega)
    have hj : leafCoord n p < n / 2 := by
      unfold leafCoord; rw [hLL, hN]; exact Math.Walk.mw_bitRev_lt _ _
    simp only []
    rw [ig_coordStep_left n _ (by omega), c1, ← hN, ig_coordStep_left n _ (by omega), c2]
    exact ⟨rfl, rfl⟩
  have hF1 := ig_fft n L hn hL19.2 tg.a1 z (fun k => tg.a1 k - 12289 * z (coordStep n (n + k))) hV1 L 0 le_rfl (by simp)
  have hF0 := ig_fft n L hn hL19.2 tg.a0 (fun s => z (n + s)) (fun k => tg.a0 k - 12289 * z (coordStep n k)) hV0 L 0 le_rfl (by simp)
  have hrootK : ∀ s, ig_rootK L s = Math.Spectrum.slotRoot n s := by
    intro s; unfold ig_rootK Math.Spectrum.slotRoot; rw [if_neg (by omega), hN]
  have hLn : 2 ^ (L + 1) = n := hn.symm
  simp only [Nat.sub_self, KeyDomain.bitRev, pow_zero, hLn, hrootK, ig_lanePoly_eval] at hF1 hF0
  -- per-slot identity
  have hslot : ∀ s < 2 ^ L,
      ig_nodeDiag a (2 ^ L) true L 0 0 s * (Rt.ret s ^ 2 + Rt.ret (2 ^ L + s) ^ 2) +
        ig_nodeDiag a (2 ^ L) false L 0 0 s * (Lt.ret s ^ 2 + Lt.ret (2 ^ L + s) ^ 2) =
      (Complex.normSq (KeyDomain.eval (negMul P0 g + negMul P1 G) (Math.Spectrum.slotRoot n s)) +
        Complex.normSq (KeyDomain.eval (negMul P0 f + negMul P1 F) (Math.Spectrum.slotRoot n s))) / 12289 ^ 2 := by
    intro s hs
    have hsn : s < n / 2 := by omega
    set ρ := Math.Spectrum.slotRoot n s with hρ
    have hρn : ρ ^ n = -1 := by rw [hρ]; unfold Math.Spectrum.slotRoot; exact Math.Spectrum.rootAt_pow n hK.deg s hsn
    have hρ1 : ‖ρ‖ = 1 := Math.Spectrum.norm_rootAt _ _
    have hi1 : s < 2 ^ (L + 1) := by rw [pow_succ]; omega
    have hi2 : 2 ^ L + s < 2 ^ (L + 1) := by rw [pow_succ]; omega
    have hr : (⟨Rt.ret s, Rt.ret (2 ^ L + s)⟩ : ℂ) = KeyDomain.eval P1 ρ / 12289 := by
      rw [hRret s hi1, hRret _ hi2]; exact hF1 s hs
    have hx : (⟨Math.Walk.fourierReturn n tg.a0 (fun s => z (n + s)) L 0 s,
        Math.Walk.fourierReturn n tg.a0 (fun s => z (n + s)) L 0 (2 ^ L + s)⟩ : ℂ) = KeyDomain.eval P0 ρ / 12289 :=
      hF0 s hs
    obtain ⟨t1, t2⟩ := ig_slotMul_at (2 ^ L) s hs (fun i => ((T.root i).re, (T.root i).im)) Rt.ret
    have htl : tL = slotMul (4 * 2 ^ L) (fun i => ((T.root i).re, (T.root i).im)) Rt.ret := by
      rw [htL]; unfold idealRoot; rw [show 2 * n = 4 * 2 ^ L by omega]
    have hl : (⟨Lt.ret s, Lt.ret (2 ^ L + s)⟩ : ℂ) =
        T.root s * ⟨Rt.ret s, Rt.ret (2 ^ L + s)⟩ + KeyDomain.eval P0 ρ / 12289 := by
      rw [hLret s hi1, hLret _ hi2, ← hx, htl, t1, t2]
      apply Complex.ext <;> simp [cmul, Complex.mul_re, Complex.mul_im] <;> ring
    have hroot : T.root s = KeyDomain.eval (KeyDomain.crossPoly f g F G) ρ / ((a s : ℝ) : ℂ) := rfl
    have hB : KeyDomain.eval (KeyDomain.crossPoly f g F G) ρ =
        KeyDomain.eval F ρ * (starRingEnd ℂ) (KeyDomain.eval f ρ) +
          KeyDomain.eval G ρ * (starRingEnd ℂ) (KeyDomain.eval g ρ) := by
      unfold KeyDomain.crossPoly
      rw [Math.KeyCondition.eval_add, Math.KeyCondition.eval_negMul _ _ _ hρn,
        Math.KeyCondition.eval_negMul _ _ _ hρn, Math.KeyCondition.eval_adj _ _ hρn hρ1,
        Math.KeyCondition.eval_adj _ _ hρn hρ1]
    have hdet := Math.Spectrum.slot_gram_det hK s hsn
    rw [← hρ] at hdet
    have hadef' : a s = Complex.normSq (KeyDomain.eval f ρ) + Complex.normSq (KeyDomain.eval g ρ) := rfl
    have hFG : slotDiag F G s = Complex.normSq (KeyDomain.eval F ρ) + Complex.normSq (KeyDomain.eval G ρ) := rfl
    rw [hB, ← hadef, hadef', hFG] at hdet
    unfold Math.Spectrum.qR at hdet
    have hapos : 0 < Complex.normSq (KeyDomain.eval f ρ) + Complex.normSq (KeyDomain.eval g ρ) := by
      rw [← hadef']; exact ha s hs
    have key := ig_slot_term ⟨Rt.ret s, Rt.ret (2 ^ L + s)⟩ ⟨Lt.ret s, Lt.ret (2 ^ L + s)⟩
      (KeyDomain.eval P0 ρ) (KeyDomain.eval P1 ρ) (KeyDomain.eval f ρ) (KeyDomain.eval g ρ)
      (KeyDomain.eval F ρ) (KeyDomain.eval G ρ) hapos hdet hr
      (by rw [hl, hroot, hB, hadef'])
    have hnd1 : ig_nodeDiag a (2 ^ L) true L 0 0 s = 12289 ^ 2 / a s := by
      simp [ig_nodeDiag, idealLevel]
    have hnd0 : ig_nodeDiag a (2 ^ L) false L 0 0 s = a s := by
      simp [ig_nodeDiag, idealLevel]
    rw [hnd1, hnd0, hadef']
    rw [Math.KeyCondition.eval_add, Math.KeyCondition.eval_negMul _ _ _ hρn,
      Math.KeyCondition.eval_negMul _ _ _ hρn, Math.KeyCondition.eval_add,
      Math.KeyCondition.eval_negMul _ _ _ hρn, Math.KeyCondition.eval_negMul _ _ _ hρn]
    rw [← key]
    simp only [Complex.normSq_apply]
    ring
  have hsumQ : ig_slotQ (fun s => ig_nodeDiag a (2 ^ L) true L 0 0 s) L Rt.ret +
      ig_slotQ (fun s => ig_nodeDiag a (2 ^ L) false L 0 0 s) L Lt.ret = 2 ^ L * sq2 (sigPointR f g F G tg z) := by
    unfold ig_slotQ
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun s hs => hslot s (Finset.mem_range.1 hs)),
      ← Finset.sum_div, Finset.sum_add_distrib, ← hN, ig_slot_parseval hK.deg, ig_slot_parseval hK.deg, hX, hN]
    push_cast
    ring
  have hpow : (0 : ℝ) < 2 ^ L := by positivity
  try beta_reduce at hE_L
  rw [← hE_R, ← hE_L] at hsumQ
  apply mul_left_cancel₀ hpow.ne'
  rw [mul_add]
  exact hsumQ

/-! #### Linearity of the ideal traversal in (target residues, history, input) -/

theorem ig_split_lin (m : ℕ) (α β : ℝ) (t1 t2 : WalkPoly ℝ) :
    (exSplit m (fun i => α * t1 i + β * t2 i)).1 = (fun i => α * (exSplit m t1).1 i + β * (exSplit m t2).1 i) ∧
    (exSplit m (fun i => α * t1 i + β * t2 i)).2 = (fun i => α * (exSplit m t1).2 i + β * (exSplit m t2).2 i) := by
  constructor <;> funext i <;> simp only [exSplit, exSplitSlot] <;> split_ifs <;> ring

theorem ig_merge_lin (m : ℕ) (α β : ℝ) (f0 f1 g0 g1 : WalkPoly ℝ) :
    exMerge m (fun i => α * f0 i + β * g0 i) (fun i => α * f1 i + β * g1 i) =
      fun i => α * exMerge m f0 f1 i + β * exMerge m g0 g1 i := by
  funext i; simp only [exMerge, exMergeSlot]; split_ifs <;> ring

theorem ig_slotMul_lin (m : ℕ) (w : ℕ → ℝ × ℝ) (α β : ℝ) (r1 r2 : WalkPoly ℝ) :
    slotMul m w (fun i => α * r1 i + β * r2 i) = fun i => α * slotMul m w r1 i + β * slotMul m w r2 i := by
  funext i; simp only [slotMul, cmul]; split_ifs <;> ring

theorem ig_wt_linear (T : IdealTree) (n : ℕ) (tree : Bool) (α β : ℤ) (r1 r2 : ℕ → ℤ) (z1 z2 : History) :
    ∀ k d p (t1 t2 : WalkPoly ℝ),
      (∀ i, (walkTree (idealArith T n) n tree (fun j => α * r1 j + β * r2 j) (fun s => α * z1 s + β * z2 s)
          k d p (fun i => (α : ℝ) * t1 i + (β : ℝ) * t2 i)).ret i =
        α * (walkTree (idealArith T n) n tree r1 z1 k d p t1).ret i +
          β * (walkTree (idealArith T n) n tree r2 z2 k d p t2).ret i) ∧
      (∀ j, ((walkTree (idealArith T n) n tree (fun j => α * r1 j + β * r2 j) (fun s => α * z1 s + β * z2 s)
          k d p (fun i => (α : ℝ) * t1 i + (β : ℝ) * t2 i)).visits.getD j ⟨0, 0, 0⟩).center =
        α * ((walkTree (idealArith T n) n tree r1 z1 k d p t1).visits.getD j ⟨0, 0, 0⟩).center +
          β * ((walkTree (idealArith T n) n tree r2 z2 k d p t2).visits.getD j ⟨0, 0, 0⟩).center) := by
  intro k
  induction k with
  | zero =>
    intro d p t1 t2
    constructor
    · intro i
      simp only [walkTree, idealArith, exactArith]
      split_ifs <;> push_cast <;> ring
    · intro j
      match j with
      | 0 => simp only [walkTree, idealArith, exactArith, List.getD_cons_zero]; push_cast; ring
      | 1 => simp only [walkTree, idealArith, exactArith, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
      | j + 2 => simp [walkTree]
  | succ k ih =>
    intro d p t1 t2
    set A := idealArith T n with hA
    set rc : ℕ → ℤ := fun j => α * r1 j + β * r2 j with hrc
    set zc : History := fun s => α * z1 s + β * z2 s with hzc
    set tc : WalkPoly ℝ := fun i => (α : ℝ) * t1 i + (β : ℝ) * t2 i with htc
    set m := 2 ^ (k + 1 + 1) with hm
    set ps := (if tree then 2 ^ d - 1 - p else p) with hps
    obtain ⟨s1, s2⟩ := ig_split_lin m α β t1 t2
    -- right children
    set R1 := walkTree A n tree r1 z1 k (d + 1) (2 * p + 1) (exSplit m t1).2 with hR1
    set R2 := walkTree A n tree r2 z2 k (d + 1) (2 * p + 1) (exSplit m t2).2 with hR2
    set Rc := walkTree A n tree rc zc k (d + 1) (2 * p + 1) (exSplit m tc).2 with hRc
    have ihR := ih (d + 1) (2 * p + 1) (exSplit m t1).2 (exSplit m t2).2
    rw [← s2, ← hR1, ← hR2] at ihR
    rw [← hRc] at ihR
    have hRret : Rc.ret = fun i => (α : ℝ) * R1.ret i + (β : ℝ) * R2.ret i := funext ihR.1
    -- corrections
    set c1 := idealCorrect T m d ps R1.ret with hc1
    set c2 := idealCorrect T m d ps R2.ret with hc2
    set cc := idealCorrect T m d ps Rc.ret with hcc
    have hcorr : cc = fun i => (α : ℝ) * c1 i + (β : ℝ) * c2 i := by
      rw [hcc, hRret]; unfold idealCorrect; rw [ig_slotMul_lin]; rfl
    -- left children
    set tL1 : WalkPoly ℝ := fun i => if tree then (exSplit m t1).1 i - c1 i else (exSplit m t1).1 i + c1 i with htL1
    set tL2 : WalkPoly ℝ := fun i => if tree then (exSplit m t2).1 i - c2 i else (exSplit m t2).1 i + c2 i with htL2
    set tLc : WalkPoly ℝ := fun i => if tree then (exSplit m tc).1 i - cc i else (exSplit m tc).1 i + cc i with htLc
    have htLeq : tLc = fun i => (α : ℝ) * tL1 i + (β : ℝ) * tL2 i := by
      rw [htLc, hcorr, s1]; funext i; simp only [htL1, htL2]; split_ifs <;> ring
    set L1 := walkTree A n tree r1 z1 k (d + 1) (2 * p) tL1 with hL1
    set L2 := walkTree A n tree r2 z2 k (d + 1) (2 * p) tL2 with hL2
    set Lc := walkTree A n tree rc zc k (d + 1) (2 * p) tLc with hLc
    have ihL := ih (d + 1) (2 * p) tL1 tL2
    rw [← htLeq, ← hL1, ← hL2, ← hLc] at ihL
    have hLret : Lc.ret = fun i => (α : ℝ) * L1.ret i + (β : ℝ) * L2.ret i := funext ihL.1
    -- the three subtrees
    have e1 : walkTree A n tree r1 z1 (k + 1) d p t1 =
        { visits := R1.visits ++ L1.visits
          ret := exMerge m (fun i => if tree then L1.ret i + c1 i else L1.ret i - c1 i) R1.ret
          temps := (walkTree A n tree r1 z1 (k + 1) d p t1).temps } := rfl
    have e2 : walkTree A n tree r2 z2 (k + 1) d p t2 =
        { visits := R2.visits ++ L2.visits
          ret := exMerge m (fun i => if tree then L2.ret i + c2 i else L2.ret i - c2 i) R2.ret
          temps := (walkTree A n tree r2 z2 (k + 1) d p t2).temps } := rfl
    have ec : walkTree A n tree rc zc (k + 1) d p tc =
        { visits := Rc.visits ++ Lc.visits
          ret := exMerge m (fun i => if tree then Lc.ret i + cc i else Lc.ret i - cc i) Rc.ret
          temps := (walkTree A n tree rc zc (k + 1) d p tc).temps } := rfl
    rw [e1, e2, ec]
    constructor
    · intro i
      simp only []
      have hrL : (fun i => if tree then Lc.ret i + cc i else Lc.ret i - cc i) =
          fun i => (α : ℝ) * (if tree then L1.ret i + c1 i else L1.ret i - c1 i) +
            (β : ℝ) * (if tree then L2.ret i + c2 i else L2.ret i - c2 i) := by
        rw [hLret, hcorr]; funext i; split_ifs <;> ring
      rw [hrL, hRret, ig_merge_lin]
    · intro j
      simp only []
      have l1 : R1.visits.length = 2 ^ (k + 1) := Math.Walk.walkTree_len _ _ _ _ _ _ _ _ _
      have l2 : R2.visits.length = 2 ^ (k + 1) := Math.Walk.walkTree_len _ _ _ _ _ _ _ _ _
      have lc : Rc.visits.length = 2 ^ (k + 1) := Math.Walk.walkTree_len _ _ _ _ _ _ _ _ _
      by_cases hj : j < 2 ^ (k + 1)
      · rw [List.getD_append _ _ _ _ (by simp only [l1, l2, lc]; exact hj),
          List.getD_append _ _ _ _ (by simp only [l1, l2, lc]; exact hj),
          List.getD_append _ _ _ _ (by simp only [l1, l2, lc]; exact hj)]
        exact ihR.2 j
      · rw [List.getD_append_right _ _ _ _ (by simp only [l1, l2, lc]; omega),
          List.getD_append_right _ _ _ _ (by simp only [l1, l2, lc]; omega),
          List.getD_append_right _ _ _ _ (by simp only [l1, l2, lc]; omega), l1, l2, lc]
        exact ihL.2 _

/-! #### Linearity at the level of the whole traversal, the point `X`, and the row expansion -/

/-- Integer combination of two targets. -/
def ig_tgc (α β : ℤ) (t1 t2 : Target) : Target :=
  ⟨fun k => α * t1.a0 k + β * t2.a0 k, fun k => α * t1.a1 k + β * t2.a1 k⟩

/-- The zero target. -/
def ig_tg0 : Target := ⟨fun _ => 0, fun _ => 0⟩

theorem ig_centers_getD (l : List (Visit ℝ)) (j : ℕ) :
    (l.map (fun v => v.center)).getD j 0 = (l.getD j ⟨0, 0, 0⟩).center := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

theorem ig_map_center (l : List (Visit ℝ)) (c j : ℕ) (hj : j < l.length) :
    ((l.map (fun v : Visit ℝ => { v with coord := c + v.coord })).getD j (⟨0, 0, 0⟩ : Visit ℝ)).center =
      (l.getD j (⟨0, 0, 0⟩ : Visit ℝ)).center := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj, List.getElem_map]

theorem ig_negMul_lin {n : ℕ} (α β : ℝ) (u v h : Fin n → ℝ) :
    negMul (fun i => α * u i + β * v i) h = fun k => α * negMul u h k + β * negMul v h k := by
  funext k
  unfold negMul
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> ring

theorem ig_sigPoint_linear {n : ℕ} (f g F G : Poly n) (α β : ℤ) (tg1 tg2 : Target) (z1 z2 : History) :
    sigPointR f g F G (ig_tgc α β tg1 tg2) (fun s => α * z1 s + β * z2 s) =
      (α : ℝ) • sigPointR f g F G tg1 z1 + (β : ℝ) • sigPointR f g F G tg2 z2 := by
  unfold sigPointR ig_tgc
  simp only []
  have e0 : (fun k : Fin n => (((α * z1 (coordStep n k) + β * z2 (coordStep n k) : ℤ)) : ℝ) -
      ((α * tg1.a0 k.val + β * tg2.a0 k.val : ℤ) : ℝ) / 12289) =
      fun k : Fin n => (α : ℝ) * ((z1 (coordStep n k) : ℝ) - (tg1.a0 k.val : ℝ) / 12289) +
        (β : ℝ) * ((z2 (coordStep n k) : ℝ) - (tg2.a0 k.val : ℝ) / 12289) := by
    funext k; push_cast; ring
  have e1 : (fun k : Fin n => (((α * z1 (coordStep n (n + k.val)) + β * z2 (coordStep n (n + k.val)) : ℤ)) : ℝ) -
      ((α * tg1.a1 k.val + β * tg2.a1 k.val : ℤ) : ℝ) / 12289) =
      fun k : Fin n => (α : ℝ) * ((z1 (coordStep n (n + k.val)) : ℝ) - (tg1.a1 k.val : ℝ) / 12289) +
        (β : ℝ) * ((z2 (coordStep n (n + k.val)) : ℝ) - (tg2.a1 k.val : ℝ) / 12289) := by
    funext k; push_cast; ring
  rw [e0, e1, ig_negMul_lin, ig_negMul_lin, ig_negMul_lin, ig_negMul_lin]
  ext k <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Pi.neg_apply] <;> ring

/-- Visit `j` of the whole traversal (center) from the visits of the two trees. -/
theorem ig_walk_center {n : ℕ} (T : IdealTree) (L : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target) (z : History)
    (j : ℕ) :
    (((walk (idealArith T n) n tg z).visits n).getD j ⟨0, 0, 0⟩).center =
      if j < n then ((walkTree (idealArith T n) n true tg.a1 z L 0 0 (fun _ => 0)).visits.getD j ⟨0, 0, 0⟩).center
      else ((walkTree (idealArith T n) n false tg.a0 (fun s => z (n + s)) L 0 0
        (idealRoot T n (walkTree (idealArith T n) n true tg.a1 z L 0 0 (fun _ => 0)).ret)).visits.getD (j - n)
          ⟨0, 0, 0⟩).center := by
  obtain ⟨hLL, hN⟩ := Math.Walk.mw_leafLevel L n hn
  have hlen : ∀ (tree : Bool) res (z' : History) t,
      (walkTree (idealArith T n) n tree res z' L 0 0 t).visits.length = n := by
    intros; rw [Math.Walk.walkTree_len, hn]
  unfold walk WalkOut.visits
  simp only [hLL]
  split_ifs with hj
  · rw [List.getD_append _ _ _ _ (by simp [hlen]; exact hj)]
    exact ig_map_center _ _ _ (by rw [hlen]; exact hj)
  · rw [List.getD_append_right _ _ _ _ (by simp [hlen]; omega)]
    simp only [List.length_map, hlen]
    rfl

/-- The residuals of the ideal traversal are jointly `ℤ`-linear in (target residues, history). -/
theorem ig_resid_linear {n : ℕ} (f g F G : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1)) (α β : ℤ)
    (tg1 tg2 : Target) (z1 z2 : History) (j : ℕ) :
    resid f g F G (ig_tgc α β tg1 tg2) (fun s => α * z1 s + β * z2 s) j =
      α * resid f g F G tg1 z1 j + β * resid f g F G tg2 z2 j := by
  have hz : (fun _ : ℕ => (0 : ℝ)) =
      fun i => (α : ℝ) * (fun _ : ℕ => (0 : ℝ)) i + (β : ℝ) * (fun _ : ℕ => (0 : ℝ)) i := by
    funext i; simp
  have hR := ig_wt_linear (Math.Walk.idealTreeOf f g F G) n true α β tg1.a1 tg2.a1 z1 z2 L 0 0
    (fun _ => 0) (fun _ => 0)
  rw [← hz] at hR
  have htL : idealRoot (Math.Walk.idealTreeOf f g F G) n
      (walkTree (idealArith (Math.Walk.idealTreeOf f g F G) n) n true (fun j => α * tg1.a1 j + β * tg2.a1 j)
        (fun s => α * z1 s + β * z2 s) L 0 0 (fun _ => 0)).ret =
      fun i => (α : ℝ) * idealRoot (Math.Walk.idealTreeOf f g F G) n
          (walkTree (idealArith (Math.Walk.idealTreeOf f g F G) n) n true tg1.a1 z1 L 0 0 (fun _ => 0)).ret i +
        (β : ℝ) * idealRoot (Math.Walk.idealTreeOf f g F G) n
          (walkTree (idealArith (Math.Walk.idealTreeOf f g F G) n) n true tg2.a1 z2 L 0 0 (fun _ => 0)).ret i := by
    rw [funext hR.1]; unfold idealRoot; rw [ig_slotMul_lin]
  have hL := ig_wt_linear (Math.Walk.idealTreeOf f g F G) n false α β tg1.a0 tg2.a0
    (fun s => z1 (n + s)) (fun s => z2 (n + s)) L 0 0
    (idealRoot (Math.Walk.idealTreeOf f g F G) n
      (walkTree (idealArith (Math.Walk.idealTreeOf f g F G) n) n true tg1.a1 z1 L 0 0 (fun _ => 0)).ret)
    (idealRoot (Math.Walk.idealTreeOf f g F G) n
      (walkTree (idealArith (Math.Walk.idealTreeOf f g F G) n) n true tg2.a1 z2 L 0 0 (fun _ => 0)).ret)
  rw [← htL] at hL
  beta_reduce at hL
  unfold resid idealCenters cIdeal WalkOut.centers
  rw [ig_centers_getD, ig_centers_getD, ig_centers_getD, ig_walk_center _ L hn, ig_walk_center _ L hn,
    ig_walk_center _ L hn]
  simp only [ig_tgc]
  split_ifs with hj
  · rw [hR.2 j]; push_cast; ring
  · rw [hL.2 (j - n)]; push_cast; ring

theorem ig_tgc_self (tg : Target) : ig_tgc 1 1 tg ig_tg0 = tg := by
  unfold ig_tgc ig_tg0; cases tg; simp

theorem ig_tgc_zero : ig_tgc 0 0 ig_tg0 ig_tg0 = ig_tg0 := by
  unfold ig_tgc ig_tg0; simp

theorem ig_resid_zero {n : ℕ} (f g F G : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1)) (j : ℕ) :
    resid f g F G ig_tg0 (fun _ => 0) j = 0 := by
  have h := ig_resid_linear f g F G L hn 0 0 ig_tg0 ig_tg0 (fun _ => 0) (fun _ => 0) j
  rw [ig_tgc_zero] at h
  simpa using h

/-! #### Reverse Gram–Schmidt from an energy identity (helpers `ig_gs_`) -/

theorem ig_gs_dot2_comm (x y : Vec2 n) : dot2 x y = dot2 y x := by
  unfold dot2
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ig_gs_dot2_add (u x y : Vec2 n) : dot2 u (x + y) = dot2 u x + dot2 u y := by
  unfold dot2
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem ig_gs_dot2_smul (u x : Vec2 n) (r : ℝ) : dot2 u (r • x) = r * dot2 u x := by
  unfold dot2
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring

theorem ig_gs_dot2_sub (u x y : Vec2 n) : dot2 u (x - y) = dot2 u x - dot2 u y := by
  have h := ig_gs_dot2_smul u y (-1)
  rw [neg_one_smul] at h
  rw [sub_eq_add_neg, ig_gs_dot2_add, h]
  ring

theorem ig_gs_dot2_zero (u : Vec2 n) : dot2 u 0 = 0 := by
  unfold dot2
  simp

theorem ig_gs_dot2_sum (u : Vec2 n) (s : Finset ℕ) (r : ℕ → ℝ) (W : ℕ → Vec2 n) :
    dot2 u (∑ k ∈ s, r k • W k) = ∑ k ∈ s, r k * dot2 u (W k) := by
  refine Finset.induction_on s ?_ ?_
  · simp [ig_gs_dot2_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ig_gs_dot2_add, ig_gs_dot2_smul, ih]

theorem ig_gs_sq_add (a b : Vec2 n) : sq2 (a + b) = sq2 a + 2 * dot2 a b + sq2 b := by
  unfold sq2
  rw [ig_gs_dot2_add, ig_gs_dot2_comm (a + b) a, ig_gs_dot2_comm (a + b) b, ig_gs_dot2_add,
    ig_gs_dot2_add, ig_gs_dot2_comm b a]
  ring

/-- Polarisation of the energy identity: the Gram matrix of the rows is `U D Uᵀ`. -/
theorem ig_gs_gram (N : ℕ) (row : ℕ → Vec2 n) (D : ℕ → ℝ) (U : ℕ → ℕ → ℝ)
    (hE : ∀ c : ℕ → ℤ, sq2 (∑ i ∈ Finset.range N, (c i : ℝ) • row i) =
      ∑ j ∈ Finset.range N, D j * (∑ i ∈ Finset.range N, (c i : ℝ) * U i j) ^ 2)
    (i j : ℕ) (hi : i < N) (hj : j < N) :
    dot2 (row i) (row j) = ∑ m ∈ Finset.range N, D m * (U i m * U j m) := by
  have hs1 : ∀ a < N, ∑ k ∈ Finset.range N, (((if k = a then 1 else 0 : ℤ)) : ℝ) • row k = row a := by
    intro a ha
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_range.2 ha) h
  have hs2 : ∀ a < N, ∀ p, ∑ k ∈ Finset.range N, (((if k = a then 1 else 0 : ℤ)) : ℝ) * U k p = U a p := by
    intro a ha p
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_range.2 ha) h
  have h1 : ∀ a < N, sq2 (row a) = ∑ m ∈ Finset.range N, D m * U a m ^ 2 := by
    intro a ha
    have h := hE (fun m => if m = a then 1 else 0)
    beta_reduce at h
    rw [hs1 a ha] at h
    simp only [hs2 a ha] at h
    exact h
  have h2 : sq2 (row i + row j) = ∑ m ∈ Finset.range N, D m * (U i m + U j m) ^ 2 := by
    have h := hE (fun m => (if m = i then 1 else 0) + (if m = j then 1 else 0))
    beta_reduce at h
    simp only [Int.cast_add, add_smul, add_mul, Finset.sum_add_distrib] at h
    rw [hs1 i hi, hs1 j hj] at h
    simp only [hs2 i hi, hs2 j hj] at h
    exact h
  have hx : ∑ m ∈ Finset.range N, D m * (U i m + U j m) ^ 2 =
      ∑ m ∈ Finset.range N, D m * U i m ^ 2 + 2 * ∑ m ∈ Finset.range N, D m * (U i m * U j m) +
        ∑ m ∈ Finset.range N, D m * U j m ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hsa := ig_gs_sq_add (row i) (row j)
  have hi1 := h1 i hi
  have hj1 := h1 j hj
  linarith

/-- One step of the reverse Gram–Schmidt recursion once the later coefficients are known. -/
theorem ig_gs_step (N : ℕ) (row : ℕ → Vec2 n) (D : ℕ → ℝ) (U : ℕ → ℕ → ℝ) (i : ℕ)
    (hD : ∀ k, i < k → k < N → D k ≠ 0)
    (hrow : ∀ k, i < k → k < N → dot2 (row i) (revGS row N k) = U i k * D k)
    (hsq : ∀ k, i < k → k < N → sq2 (revGS row N k) = D k) :
    revGS row N i = row i - ∑ k ∈ Finset.Ico (i + 1) N, U i k • revGS row N k := by
  rw [revGS, Finset.sum_attach (Finset.Ico (i + 1) N)
    (fun k => (dot2 (row i) (revGS row N k) / sq2 (revGS row N k)) • revGS row N k)]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
  rw [hrow k (by omega) hk2, hsq k (by omega) hk2, mul_div_assoc, div_self (hD k (by omega) hk2),
    mul_one]

theorem ig_gs_of_energy {n : ℕ} (N : ℕ) (row : ℕ → Vec2 n) (D : ℕ → ℝ) (U : ℕ → ℕ → ℝ)
    (hD : ∀ j < N, 0 < D j) (hU1 : ∀ i < N, U i i = 1) (hU0 : ∀ i < N, ∀ j < i, U i j = 0)
    (hE : ∀ c : ℕ → ℤ, sq2 (∑ i ∈ Finset.range N, (c i : ℝ) • row i) =
      ∑ j ∈ Finset.range N, D j * (∑ i ∈ Finset.range N, (c i : ℝ) * U i j) ^ 2) :
    (∀ i < N, ∀ j < N, dot2 (revGS row N i) (revGS row N j) = if i = j then D j else 0) ∧
    (∀ i < N, row i = ∑ j ∈ Finset.range N, U i j • revGS row N j) := by
  have hG := ig_gs_gram N row D U hE
  -- downward induction: the facts for all steps `k ≥ N - t`
  have hQ : ∀ t ≤ N, ∀ k, N - t ≤ k → k < N →
      (∀ m < N, dot2 (row m) (revGS row N k) = U m k * D k) ∧
      (∀ l, N - t ≤ l → l < N → dot2 (revGS row N k) (revGS row N l) = if k = l then D l else 0) := by
    intro t
    induction t with
    | zero =>
      intro _ k hk hkN
      omega
    | succ t ih =>
      intro ht
      have hQ1' := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i, N - (t + 1) = i := ⟨_, rfl⟩
      rw [hi]
      have hiN : i < N := by omega
      have hQ1 : ∀ k, i + 1 ≤ k → k < N →
          (∀ m < N, dot2 (row m) (revGS row N k) = U m k * D k) ∧
          (∀ l, i + 1 ≤ l → l < N →
            dot2 (revGS row N k) (revGS row N l) = if k = l then D l else 0) := by
        intro k hk hkN
        have h := hQ1' k (by omega) hkN
        exact ⟨h.1, fun l hl hlN => h.2 l (by omega) hlN⟩
      have hVi := ig_gs_step N row D U i (fun k _ hk => (hD k hk).ne')
        (fun k hik hk => (hQ1 k (by omega) hk).1 i hiN)
        (fun k hik hk => by
          have h := (hQ1 k (by omega) hk).2 k (by omega) hk
          rw [ite_eq_left rfl] at h
          exact h)
      have hB : ∀ m < N, dot2 (row m) (revGS row N i) = U m i * D i := by
        intro m hm
        have e1 : ∑ k ∈ Finset.Ico (i + 1) N, U i k * dot2 (row m) (revGS row N k) =
            ∑ k ∈ Finset.Ico (i + 1) N, D k * (U m k * U i k) :=
          Finset.sum_congr rfl fun k hk => by
            obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
            rw [(hQ1 k hk1 hk2).1 m hm]
            ring
        have e2 : ∑ p ∈ Finset.range N, D p * (U m p * U i p) =
            ∑ p ∈ Finset.range (i + 1), D p * (U m p * U i p) +
              ∑ p ∈ Finset.Ico (i + 1) N, D p * (U m p * U i p) :=
          (Finset.sum_range_add_sum_Ico _ (by omega)).symm
        have e3 : ∑ p ∈ Finset.range (i + 1), D p * (U m p * U i p) = U m i * D i := by
          rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun p hp => by
            rw [hU0 i hiN p (Finset.mem_range.1 hp)]; ring), hU1 i hiN]
          ring
        rw [hVi, ig_gs_dot2_sub, ig_gs_dot2_sum, hG m i hm hiN, e1, e2, e3]
        ring
      have hA1 : ∀ l, i < l → l < N → dot2 (revGS row N i) (revGS row N l) = 0 := by
        intro l hil hl
        have e : ∑ k ∈ Finset.Ico (i + 1) N, U i k * dot2 (revGS row N l) (revGS row N k) =
            ∑ k ∈ Finset.Ico (i + 1) N, if l = k then U i k * D k else 0 :=
          Finset.sum_congr rfl fun k hk => by
            obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
            rw [(hQ1 l (by omega) hl).2 k hk1 hk2]
            split_ifs <;> ring
        rw [ig_gs_dot2_comm, hVi, ig_gs_dot2_sub, ig_gs_dot2_sum,
          ig_gs_dot2_comm (revGS row N l) (row i), (hQ1 l (by omega) hl).1 i hiN, e,
          Finset.sum_ite_eq, ite_eq_left (Finset.mem_Ico.2 ⟨by omega, hl⟩)]
        ring
      have hA2 : dot2 (revGS row N i) (revGS row N i) = D i := by
        have h : dot2 (revGS row N i) (revGS row N i) =
            dot2 (revGS row N i) (row i - ∑ k ∈ Finset.Ico (i + 1) N, U i k • revGS row N k) := by
          rw [← hVi]
        rw [h, ig_gs_dot2_sub, ig_gs_dot2_sum, ig_gs_dot2_comm (revGS row N i) (row i), hB i hiN,
          hU1 i hiN, Finset.sum_eq_zero (fun k hk => by
            rw [hA1 k (by have := (Finset.mem_Ico.1 hk).1; omega) (Finset.mem_Ico.1 hk).2, mul_zero])]
        ring
      intro k hik hkN
      by_cases hki : k = i
      · rw [hki]
        refine ⟨hB, fun l hil hl => ?_⟩
        by_cases hli : l = i
        · rw [hli, ite_eq_left rfl]
          exact hA2
        · rw [ite_eq_right (Ne.symm hli)]
          exact hA1 l (by omega) hl
      · have hk1 : i + 1 ≤ k := by omega
        refine ⟨(hQ1 k hk1 hkN).1, fun l hil hl => ?_⟩
        by_cases hli : l = i
        · rw [hli, ite_eq_right hki, ig_gs_dot2_comm]
          exact hA1 k (by omega) hkN
        · exact (hQ1 k hk1 hkN).2 l (by omega) hl
  constructor
  · intro i hi j hj
    exact (hQ N le_rfl i (by omega) hi).2 j (by omega) hj
  · intro i hi
    have hQi := hQ (N - (i + 1)) (by omega)
    have hVi := ig_gs_step N row D U i (fun k _ hk => (hD k hk).ne')
      (fun k hik hk => (hQi k (by omega) hk).1 i hi)
      (fun k hik hk => by
        have h := (hQi k (by omega) hk).2 k (by omega) hk
        rw [ite_eq_left rfl] at h
        exact h)
    rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ N by omega), Finset.sum_range_succ,
      Finset.sum_eq_zero (fun j hj => by rw [hU0 i hi j (Finset.mem_range.1 hj), zero_smul]),
      hU1 i hi, one_smul, zero_add, hVi, sub_add_cancel]

/-! #### The rows of `𝓑` and the residual matrix `U` -/

theorem ig_negMul_expand {n : ℕ} (w h : Fin n → ℝ) :
    negMul w h = ∑ k : Fin n, w k • negMul (monoR k.val) h := by
  funext m
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold negMul monoR
  have inner : ∀ k : Fin n, (∑ i : Fin n, ∑ j : Fin n,
      if i.val + j.val = m.val then (if i.val = k.val then (1 : ℝ) else 0) * h j
      else if i.val + j.val = m.val + n then -((if i.val = k.val then (1 : ℝ) else 0) * h j) else 0) =
      ∑ j : Fin n, (if k.val + j.val = m.val then h j else if k.val + j.val = m.val + n then -h j else 0) := by
    intro k
    rw [Finset.sum_eq_single k]
    · apply Finset.sum_congr rfl; intro j _; simp
    · intro i _ hik
      apply Finset.sum_eq_zero
      intro j _
      have : i.val ≠ k.val := fun h => hik (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ k) h
  simp only [inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem ig_stepCoord_lt (L n : ℕ) (hn : n = 2 ^ (L + 1)) (i : ℕ) (hi : i < 2 * n) : stepCoord n i < 2 * n := by
  obtain ⟨hL, hN⟩ := Math.Walk.mw_leafLevel L n hn
  have hlc : ∀ p, leafCoord n p < n / 2 := fun p => by
    unfold leafCoord; rw [hL, hN]; exact Math.Walk.mw_bitRev_lt _ _
  have hm : ∀ x, x % 2 * (n / 2) ≤ n / 2 := fun x => by
    have : x % 2 ≤ 1 := by omega
    calc _ ≤ 1 * (n / 2) := Nat.mul_le_mul_right _ this
      _ = n / 2 := one_mul _
  have hn2 : n = 2 * (n / 2) := by rw [hN, hn, pow_succ]; ring
  unfold stepCoord
  simp only []
  split_ifs with h
  · have h1 := hlc (stepPos n i); have h2 := hm i; omega
  · have h1 := hlc (stepPos n (i - n)); have h2 := hm (i - n); omega

/-- Row expansion: with the zero target, `X(z) = Σ_i z_i · stepRow i`. -/
theorem ig_sigPoint_rows {n : ℕ} (f g F G : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1)) (z : History) :
    sigPointR f g F G ig_tg0 z = ∑ i ∈ Finset.range (2 * n), (z i : ℝ) • stepRow f g F G i := by
  have hre : ∑ i ∈ Finset.range (2 * n), (z i : ℝ) • stepRow f g F G i =
      ∑ c ∈ Finset.range (2 * n), (z (coordStep n c) : ℝ) • bRow f g F G c := by
    apply Finset.sum_nbij' (stepCoord n) (coordStep n)
    · intro a ha; simp only [Finset.mem_range] at ha ⊢; exact ig_stepCoord_lt L n hn a ha
    · intro a ha; simp only [Finset.mem_range] at ha ⊢
      exact (Math.Walk.stepCoord_coordStep L n hn a ha).2
    · intro a ha; simp only [Finset.mem_range] at ha
      exact Math.Walk.coordStep_stepCoord L n hn a ha
    · intro a ha; simp only [Finset.mem_range] at ha
      exact (Math.Walk.stepCoord_coordStep L n hn a ha).1
    · intro a ha; simp only [Finset.mem_range] at ha
      rw [Math.Walk.coordStep_stepCoord L n hn a ha]; rfl
  rw [hre, two_mul, Finset.sum_range_add]
  have hb0 : ∀ c ∈ Finset.range n, (z (coordStep n c) : ℝ) • bRow f g F G c =
      (z (coordStep n c) : ℝ) • (negMul (monoR c) (polyR g), -negMul (monoR c) (polyR f)) := by
    intro c hc; rw [Finset.mem_range] at hc; unfold bRow; rw [if_pos hc]
  have hb1 : ∀ c ∈ Finset.range n, (z (coordStep n (n + c)) : ℝ) • bRow f g F G (n + c) =
      (z (coordStep n (n + c)) : ℝ) • (negMul (monoR c) (polyR G), -negMul (monoR c) (polyR F)) := by
    intro c hc; unfold bRow; rw [if_neg (by omega), show n + c - n = c by omega]
  rw [Finset.sum_congr rfl hb0, Finset.sum_congr rfl hb1]
  unfold sigPointR ig_tg0
  simp only [Int.cast_zero, zero_div, sub_zero]
  rw [ig_negMul_expand, ig_negMul_expand, ig_negMul_expand, ig_negMul_expand]
  rw [← Fin.sum_univ_eq_sum_range (fun c => (z (coordStep n c) : ℝ) •
      (negMul (monoR c) (polyR g), -negMul (monoR c) (polyR f))) n,
    ← Fin.sum_univ_eq_sum_range (fun c => (z (coordStep n (n + c)) : ℝ) •
      (negMul (monoR c) (polyR G), -negMul (monoR c) (polyR F))) n]
  ext k <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_neg_distrib,
    mul_neg, neg_add]

/-- The unit history `e_i`. -/
def ig_e (i : ℕ) : History := fun s => if s = i then 1 else 0

theorem ig_resid_prefix {n : ℕ} (f g F G : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target)
    (z z' : History) (j : ℕ) (hj : j < 2 * n) (hz : ∀ k < j, z k = z' k) :
    (idealCenters f g F G tg z).getD j 0 = (idealCenters f g F G tg z').getD j 0 := by
  unfold idealCenters cIdeal WalkOut.centers
  rw [ig_centers_getD, ig_centers_getD]
  have h := Math.Walk.walk_center_prefix (idealArith (Math.Walk.idealTreeOf f g F G) n) L n hn tg z z' j hj hz
  exact congrArg Visit.center h

theorem ig_resid_sum {n : ℕ} (f g F G : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1)) (c : ℕ → ℤ) (j : ℕ) :
    ∀ s : Finset ℕ, resid f g F G ig_tg0 (fun x => ∑ i ∈ s, c i * ig_e i x) j =
      ∑ i ∈ s, (c i : ℝ) * resid f g F G ig_tg0 (ig_e i) j := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ig_resid_zero f g F G L hn j
  | insert a s ha ih =>
    have hz : (fun x => ∑ i ∈ insert a s, c i * ig_e i x) =
        fun x => c a * ig_e a x + 1 * (fun x => ∑ i ∈ s, c i * ig_e i x) x := by
      funext x; rw [Finset.sum_insert ha]; ring
    have ht : ig_tg0 = ig_tgc (c a) 1 ig_tg0 ig_tg0 := by unfold ig_tgc ig_tg0; simp
    rw [hz, Finset.sum_insert ha, ← ih]
    conv_lhs => rw [ht]
    rw [ig_resid_linear f g F G L hn]
    push_cast; ring

/-- The residual matrix of the ideal traversal with the zero target. -/
noncomputable def ig_U {n : ℕ} (f g F G : Poly n) (i j : ℕ) : ℝ := resid f g F G ig_tg0 (ig_e i) j

theorem ig_U_tri {n : ℕ} (f g F G : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1)) (i j : ℕ) (hj : j < 2 * n)
    (hji : j ≤ i) : ig_U f g F G i j = if j = i then 1 else 0 := by
  unfold ig_U
  have h0 := ig_resid_zero f g F G L hn j
  have hp := ig_resid_prefix f g F G L hn ig_tg0 (ig_e i) (fun _ => 0) j hj
    (fun k hk => by unfold ig_e; rw [if_neg (by omega)])
  unfold resid at h0 ⊢
  rw [hp]
  have hc : (idealCenters f g F G ig_tg0 (fun _ => 0)).getD j 0 = 0 := by
    simp only [Int.cast_zero, zero_sub, neg_eq_zero] at h0; exact h0
  rw [hc]
  unfold ig_e
  split_ifs <;> simp

theorem ig_energy_rows {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (L : ℕ) (hn : n = 2 ^ (L + 1))
    (c : ℕ → ℤ) :
    sq2 (∑ i ∈ Finset.range (2 * n), (c i : ℝ) • stepRow f g F G i) =
      ∑ j ∈ Finset.range (2 * n), (sigmaSig n / stepSigma f g j) ^ 2 *
        (∑ i ∈ Finset.range (2 * n), (c i : ℝ) * ig_U f g F G i j) ^ 2 := by
  have hE := ig_energy hK ig_tg0 (fun x => ∑ i ∈ Finset.range (2 * n), c i * ig_e i x)
  rw [ig_sigPoint_rows f g F G L hn] at hE
  have hzc : ∀ i ∈ Finset.range (2 * n),
      (((fun x => ∑ i ∈ Finset.range (2 * n), c i * ig_e i x) i : ℤ) : ℝ) • stepRow f g F G i =
        (c i : ℝ) • stepRow f g F G i := by
    intro i hi
    congr 2
    simp only [ig_e, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos hi]
  rw [Finset.sum_congr rfl hzc] at hE
  rw [← hE]
  apply Finset.sum_congr rfl
  intro j _
  rw [ig_resid_sum f g F G L hn c j]
  rfl

theorem ig_gs_main {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) :
    (∀ i < 2 * n, ∀ j < 2 * n, dot2 (gsVec f g F G i) (gsVec f g F G j) =
      if i = j then (sigmaSig n / stepSigma f g j) ^ 2 else 0) ∧
    (∀ i < 2 * n, stepRow f g F G i = ∑ j ∈ Finset.range (2 * n), ig_U f g F G i j • gsVec f g F G j) := by
  obtain ⟨L, -, -, hn, -⟩ := ig_rootMeans hK
  have hσ : 0 < sigmaSig n := by linarith [(ig_sigma_bounds hK.deg).1]
  have hD : ∀ j < 2 * n, 0 < (sigmaSig n / stepSigma f g j) ^ 2 := by
    intro j hj
    have := stepSigma_ge hK j hj
    have : 0 < stepSigma f g j := by linarith
    positivity
  have hU1 : ∀ i < 2 * n, ig_U f g F G i i = 1 := by
    intro i hi; rw [ig_U_tri f g F G L hn i i hi le_rfl, if_pos rfl]
  have hU0 : ∀ i < 2 * n, ∀ j < i, ig_U f g F G i j = 0 := by
    intro i hi j hj; rw [ig_U_tri f g F G L hn i j (by omega) hj.le, if_neg (by omega)]
  exact ig_gs_of_energy (2 * n) (stepRow f g F G) (fun j => (sigmaSig n / stepSigma f g j) ^ 2)
    (ig_U f g F G) hD hU1 hU0 (ig_energy_rows hK L hn)

/-! #### The residual identity for every target and history -/

/-- The defect of the residual identity. -/
noncomputable def ig_Delta {n : ℕ} (f g F G : Poly n) (tg : Target) (z : History) : Vec2 n :=
  sigPointR f g F G tg z - ∑ j ∈ Finset.range (2 * n), resid f g F G tg z j • gsVec f g F G j

theorem ig_Delta_linear {n : ℕ} (f g F G : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1)) (α β : ℤ)
    (tg1 tg2 : Target) (z1 z2 : History) :
    ig_Delta f g F G (ig_tgc α β tg1 tg2) (fun s => α * z1 s + β * z2 s) =
      (α : ℝ) • ig_Delta f g F G tg1 z1 + (β : ℝ) • ig_Delta f g F G tg2 z2 := by
  unfold ig_Delta
  rw [ig_sigPoint_linear]
  simp only [ig_resid_linear f g F G L hn, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
    smul_sub]
  abel

theorem ig_Delta_zero_target {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (L : ℕ)
    (hn : n = 2 ^ (L + 1)) (z : History) : ig_Delta f g F G ig_tg0 z = 0 := by
  have hmain := (ig_gs_main hK).2
  unfold ig_Delta
  rw [sub_eq_zero, ig_sigPoint_rows f g F G L hn]
  have h1 : ∑ i ∈ Finset.range (2 * n), (z i : ℝ) • stepRow f g F G i =
      ∑ j ∈ Finset.range (2 * n), (∑ i ∈ Finset.range (2 * n), (z i : ℝ) * ig_U f g F G i j) • gsVec f g F G j := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [hmain i (Finset.mem_range.1 hi)])]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_smul]
  rw [h1]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  congr 1
  have hzt := ig_resid_sum f g F G L hn z j (Finset.range (2 * n))
  simp only [ig_U]
  rw [← hzt]
  unfold resid
  have hzj : ((fun x => ∑ i ∈ Finset.range (2 * n), z i * ig_e i x) j) = z j := by
    simp only [ig_e, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hj)]
  rw [ig_resid_prefix f g F G L hn ig_tg0 z (fun x => ∑ i ∈ Finset.range (2 * n), z i * ig_e i x) j hj
    (fun k hk => by
      simp only [ig_e, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))])]
  simp only [sub_left_inj]
  exact_mod_cast hzj

theorem ig_negMul_zero {n : ℕ} (h : Fin n → ℝ) : negMul (fun _ : Fin n => (0 : ℝ)) h = 0 := by
  funext k; simp [negMul]

theorem ig_Delta_matched {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (L : ℕ)
    (hn : n = 2 ^ (L + 1)) (tg : Target) :
    ig_Delta f g F G (ig_tgc 12289 0 tg tg)
      (fun s => if stepCoord n s < n then tg.a0 (stepCoord n s) else tg.a1 (stepCoord n s - n)) = 0 := by
  set za : History := fun s => if stepCoord n s < n then tg.a0 (stepCoord n s) else tg.a1 (stepCoord n s - n)
    with hza
  have hX : sigPointR f g F G (ig_tgc 12289 0 tg tg) za = 0 := by
    have e0 : (fun k : Fin n => (za (coordStep n k) : ℝ) - ((ig_tgc 12289 0 tg tg).a0 k.val : ℝ) / 12289) =
        fun _ => 0 := by
      funext k
      have h := Math.Walk.stepCoord_coordStep L n hn k.val (by omega)
      simp only [hza, h.1, if_pos k.isLt, ig_tgc]
      push_cast; ring
    have e1 : (fun k : Fin n => (za (coordStep n (n + k.val)) : ℝ) - ((ig_tgc 12289 0 tg tg).a1 k.val : ℝ) / 12289) =
        fun _ => 0 := by
      funext k
      have h := Math.Walk.stepCoord_coordStep L n hn (n + k.val) (by omega)
      simp only [hza, h.1, if_neg (show ¬ (n + k.val < n) by omega), show n + k.val - n = k.val by omega, ig_tgc]
      push_cast; ring
    unfold sigPointR
    simp only []
    rw [e0, e1, ig_negMul_zero, ig_negMul_zero, ig_negMul_zero, ig_negMul_zero]
    ext k <;> simp
  have hE := ig_energy hK (ig_tgc 12289 0 tg tg) za
  rw [hX] at hE
  have h0 : sq2 (0 : Vec2 n) = 0 := by simp [sq2, dot2]
  rw [h0] at hE
  have hr : ∀ j ∈ Finset.range (2 * n), resid f g F G (ig_tgc 12289 0 tg tg) za j = 0 := by
    have hnn : ∀ j ∈ Finset.range (2 * n),
        0 ≤ (sigmaSig n / stepSigma f g j) ^ 2 * resid f g F G (ig_tgc 12289 0 tg tg) za j ^ 2 :=
      fun j _ => by positivity
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hE
    intro j hj
    have hσ : 0 < sigmaSig n := by linarith [(ig_sigma_bounds hK.deg).1]
    have hw : 0 < stepSigma f g j := by linarith [stepSigma_ge hK j (Finset.mem_range.1 hj)]
    have hD : (sigmaSig n / stepSigma f g j) ^ 2 ≠ 0 := by positivity
    have := hz j hj
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hD
    · exact pow_eq_zero_iff (by norm_num) |>.1 h
  unfold ig_Delta
  rw [hX, Finset.sum_congr rfl (fun j hj => by rw [hr j hj, zero_smul]), Finset.sum_const_zero, sub_zero]

/-- **Residual identity** (helper form, every target and history). -/
theorem ig_residual_identity {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (tg : Target) (z : History) :
    sigPointR f g F G tg z = ∑ j ∈ Finset.range (2 * n), resid f g F G tg z j • gsVec f g F G j := by
  obtain ⟨L, -, -, hn, -⟩ := ig_rootMeans hK
  set za : History := fun s => if stepCoord n s < n then tg.a0 (stepCoord n s) else tg.a1 (stepCoord n s - n)
    with hza
  have h1 := ig_Delta_linear f g F G L hn 12289 0 tg tg z z
  have h2 := ig_Delta_linear f g F G L hn 1 1 (ig_tgc 12289 0 tg tg) ig_tg0 za
    (fun s => (12289 * z s + 0 * z s) - za s)
  rw [ig_tgc_self] at h2
  have hfun : (fun s => (1 : ℤ) * za s + 1 * ((12289 * z s + 0 * z s) - za s)) = fun s => 12289 * z s + 0 * z s := by
    funext s; ring
  rw [hfun, ig_Delta_matched hK L hn tg, ig_Delta_zero_target hK L hn, h1] at h2
  simp only [smul_zero, add_zero, zero_smul, Int.cast_ofNat, Int.cast_one, Int.cast_zero] at h2
  have hD : ig_Delta f g F G tg z = 0 := by
    have hq : (12289 : ℝ) ≠ 0 := by norm_num
    exact (smul_eq_zero.1 h2).resolve_left hq
  unfold ig_Delta at hD
  exact sub_eq_zero.1 hD

/-! ### End of helpers -/

/-- **Orthogonality.** The Gram–Schmidt vectors are pairwise orthogonal and
`‖V_j‖ = σ_sig/σ_j` (`gates.tex` §`sec:output-map-coupling`: `σ_{0,j} = s/√D_j`, `D_j = ‖V_j‖²`). -/
theorem gsVec_orthogonal (hK : KeyCond n f g F G) (i j : ℕ) (hi : i < 2 * n) (hj : j < 2 * n) :
    dot2 (gsVec f g F G i) (gsVec f g F G j) =
      if i = j then (sigmaSig n / stepSigma f g j) ^ 2 else 0 := by
  exact (ig_gs_main hK).1 i hi j hj

/-- **Residual identity.** For every target and every integer history (supported or not),
`(z − b)𝓑 = Σ_{j<2n} (z_j − c⁰_j(z)) V_j`: the ideal tree computes the Klein (nearest-plane)
centers of `𝓑` in traversal order. -/
theorem residual_identity (hK : KeyCond n f g F G) (tg : Target) (z : History) :
    sigPointR f g F G tg z = ∑ j ∈ Finset.range (2 * n), resid f g F G tg z j • gsVec f g F G j := by
  exact ig_residual_identity hK tg z

/-! ### Helpers for the energy identity -/

-- the negacyclic-extension lemmas of `Math.Output.Aux` (`ex`, `ex_add_n`, `negMul_eq_ex`,
-- `sum_periodic`, ...), restated with the prefix `i2g_` so that this file does not import
-- Math.Output

section i2gRing
variable {R : Type*} [CommRing R]

/-- `b̂(m) = (−1)^⌊m/n⌋ b_(m mod n)`. -/
def i2g_ex (hn : 0 < n) (b : Fin n → R) (m : ℤ) : R :=
  (-1) ^ (m / n).natAbs * b ⟨(m % n).toNat, by
    have h1 := Int.emod_nonneg m (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos m (by exact_mod_cast hn : (0 : ℤ) < n)
    omega⟩

theorem i2g_neg_one_pow_natAbs_succ (q : ℤ) : ((-1 : R) ^ (q + 1).natAbs) = -(-1) ^ q.natAbs := by
  rcases le_or_gt 0 q with h | h
  · rw [show (q + 1).natAbs = q.natAbs + 1 by omega, pow_succ]; ring
  · rw [show q.natAbs = (q + 1).natAbs + 1 by omega, pow_succ]; ring

theorem i2g_ex_add_n (hn : 0 < n) (b : Fin n → R) (m : ℤ) : i2g_ex hn b (m + n) = -i2g_ex hn b m := by
  unfold i2g_ex
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : (m + n) / n = m / n + 1 := by rw [Int.add_ediv_of_dvd_right ⟨1, by ring⟩, Int.ediv_self hn']
  have e2 : (m + n) % n = m % n := Int.add_emod_right _ _
  simp only [e1, e2, i2g_neg_one_pow_natAbs_succ]; ring

theorem i2g_ex_sub_n (hn : 0 < n) (b : Fin n → R) (m : ℤ) : i2g_ex hn b (m - n) = -i2g_ex hn b m := by
  have := i2g_ex_add_n hn b (m - n); rw [sub_add_cancel] at this; rw [this]; ring

theorem i2g_ex_of_lt (hn : 0 < n) (b : Fin n → R) (m : ℕ) (hm : m < n) : i2g_ex hn b m = b ⟨m, hm⟩ := by
  unfold i2g_ex
  have e1 : (m : ℤ) / n = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hm)
  have e2 : (m : ℤ) % n = m := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hm)
  simp only [e1, e2, Int.natAbs_zero, pow_zero, one_mul, Int.toNat_natCast]

theorem i2g_ex_add_mul (hn : 0 < n) (b : Fin n → R) (m : ℤ) :
    ∀ q : ℕ, i2g_ex hn b (m + q * n) = (-1) ^ q * i2g_ex hn b m ∧ i2g_ex hn b (m - q * n) = (-1) ^ q * i2g_ex hn b m := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    push_cast
    constructor
    · rw [show m + (q + 1) * (n : ℤ) = (m + q * n) + n by ring, i2g_ex_add_n, ih.1]; ring
    · rw [show m - (q + 1) * (n : ℤ) = (m - q * n) - n by ring, i2g_ex_sub_n, ih.2]; ring

/-- Product formula with the extension of the second factor. -/
theorem i2g_negMul_eq_ex (hn : 0 < n) (a b : Fin n → R) (k : Fin n) :
    negMul a b k = ∑ i : Fin n, a i * i2g_ex hn b ((k : ℤ) - i) := by
  unfold negMul
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hk := k.isLt; have hi := i.isLt
  by_cases hik : i.val ≤ k.val
  · rw [Finset.sum_eq_single ⟨k.val - i.val, by omega⟩]
    · rw [if_pos (by simp; omega), show ((k : ℤ) - i) = ((k.val - i.val : ℕ) : ℤ) by push_cast [hik]; ring,
        i2g_ex_of_lt hn b _ (by omega)]
    · intro j _ hj
      have hj' : j.val ≠ k.val - i.val := fun e => hj (Fin.ext e)
      have := j.isLt
      rw [if_neg (by omega), if_neg (by omega)]
    · simp
  · rw [Finset.sum_eq_single ⟨k.val + n - i.val, by omega⟩]
    · rw [if_neg (by simp; omega), if_pos (by simp; omega)]
      have e : ((k : ℤ) - i) = ((k.val + n - i.val : ℕ) : ℤ) - n := by push_cast [show i.val ≤ k.val + n by omega]; ring
      rw [e, i2g_ex_sub_n, i2g_ex_of_lt hn b _ (by omega)]; ring
    · intro j _ hj
      have hj' : j.val ≠ k.val + n - i.val := fun e => hj (Fin.ext e)
      have := j.isLt
      rw [if_neg (by omega), if_neg (by omega)]
    · simp

theorem i2g_ex_negMul (hn : 0 < n) (a b : Fin n → R) (m : ℤ) :
    i2g_ex hn (negMul a b) m = ∑ i : Fin n, a i * i2g_ex hn b (m - i) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨r, hr0, hrn, q, rfl⟩ : ∃ r : ℕ, 0 ≤ (r : ℤ) ∧ r < n ∧ ∃ q : ℤ, m = r + q * n := by
    refine ⟨(m % n).toNat, by omega, ?_, m / n, ?_⟩
    · have := Int.emod_lt_of_pos m hn'; have := Int.emod_nonneg m hn'.ne'; omega
    · have := Int.emod_add_mul_ediv m n; have := Int.emod_nonneg m hn'.ne'
      rw [Int.toNat_of_nonneg this]; linarith
  have base : i2g_ex hn (negMul a b) r = ∑ i : Fin n, a i * i2g_ex hn b ((r : ℤ) - i) := by
    rw [i2g_ex_of_lt hn _ r hrn, i2g_negMul_eq_ex hn a b ⟨r, hrn⟩]
  rcases le_or_gt 0 q with hq | hq
  · obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' := ⟨q.toNat, by omega⟩
    rw [(i2g_ex_add_mul hn _ _ q').1, base, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show (r : ℤ) + q' * n - i = (r - i) + q' * n by ring, (i2g_ex_add_mul hn _ _ q').1]; ring
  · obtain ⟨q', hq'⟩ : ∃ q' : ℕ, q = -(q' : ℤ) := ⟨(-q).toNat, by omega⟩
    subst hq'
    rw [show (r : ℤ) + -(q' : ℤ) * n = r - q' * n by ring, (i2g_ex_add_mul hn _ _ q').2, base, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show (r : ℤ) - q' * n - i = (r - i) - q' * n by ring, (i2g_ex_add_mul hn _ _ q').2]; ring

/-- Sums of `n`-periodic functions over any `n` consecutive integers agree. -/
theorem i2g_sum_periodic (hn : 0 < n) (h : ℤ → R) (hp : ∀ m, h (m + n) = h m) (s : ℤ) :
    ∑ l : Fin n, h (l + s) = ∑ l : Fin n, h l := by
  have key : ∀ t : ℤ, ∑ l : Fin n, h (l + (t + 1)) = ∑ l : Fin n, h (l + t) := by
    intro t
    rw [Fin.sum_univ_eq_sum_range (fun l => h (l + (t + 1))), Fin.sum_univ_eq_sum_range (fun l => h (l + t))]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have e : h ((n' : ℕ) + (t + 1)) = h ((0 : ℕ) + t) := by
      rw [← hp ((0 : ℕ) + t)]; push_cast; ring_nf
    rw [e]
    congr 1
    refine Finset.sum_congr rfl (fun l _ => ?_); push_cast; ring_nf
  have up : ∀ t : ℕ, ∑ l : Fin n, h (l + (t : ℤ)) = ∑ l : Fin n, h l := by
    intro t; induction t with
    | zero => simp
    | succ t ih => push_cast; rw [key, ih]
  have hp' : ∀ m (k : ℕ), h (m + k * n) = h m := by
    intro m k; induction k with
    | zero => simp
    | succ k ih => push_cast; rw [show m + ((k : ℤ) + 1) * n = (m + k * n) + n by ring, hp, ih]
  have hpz : ∀ m (k : ℤ), h (m + k * n) = h m := by
    intro m k
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' := ⟨k.toNat, by omega⟩
      exact hp' m k'
    · obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = -(k' : ℤ) := ⟨(-k).toNat, by omega⟩
      subst hk'
      rw [← hp' (m + -(k' : ℤ) * n) k']; congr 1; ring
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have e : ∀ l : Fin n, h (l + s) = h (l + ((s % n).toNat : ℤ)) := by
    intro l
    rw [Int.toNat_of_nonneg (Int.emod_nonneg s hn'.ne'), ← hpz (l + s % n) (s / n)]
    congr 1; have := Int.emod_add_mul_ediv s n; linarith
  rw [Finset.sum_congr rfl (fun l _ => e l), up]

end i2gRing

section i2gLaws
variable {R : Type*} [CommRing R]

theorem i2g_negMul_comm' (a b : Fin n → R) : negMul a b = negMul b a := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; funext k; exact k.elim0
  funext k
  rw [i2g_negMul_eq_ex hn, i2g_negMul_eq_ex hn]
  set h : ℤ → R := fun m => i2g_ex hn a m * i2g_ex hn b (k - m) with hh
  have hp : ∀ m, h (m + n) = h m := by
    intro m; simp only [hh]
    rw [i2g_ex_add_n, show (k : ℤ) - (m + n) = (k - m) - n by ring, i2g_ex_sub_n]; ring
  have e1 : ∑ i : Fin n, a i * i2g_ex hn b ((k : ℤ) - i) = ∑ i : Fin n, h i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hh]; rw [i2g_ex_of_lt hn a i i.isLt]
  have e2 : ∑ j : Fin n, b j * i2g_ex hn a ((k : ℤ) - j) = ∑ j : Fin n, h ((j : ℤ) + ((k : ℤ) - (n - 1))) := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hh, Fin.revPerm_apply]
    have hj := j.isLt
    have e3 : (k : ℤ) - ((j : ℤ) + ((k : ℤ) - (n - 1))) = ((j.rev : ℕ) : ℤ) := by
      rw [Fin.val_rev]; push_cast [show j.val + 1 ≤ n by omega]; ring
    have e4 : (k : ℤ) - ((j.rev : ℕ) : ℤ) = (j : ℤ) + ((k : ℤ) - (n - 1)) := by
      rw [Fin.val_rev]; push_cast [show j.val + 1 ≤ n by omega]; ring
    rw [e3, e4, i2g_ex_of_lt hn b _ j.rev.isLt, mul_comm]
  rw [e1, e2, i2g_sum_periodic hn h hp]

theorem i2g_negMul_assoc' (a b c : Fin n → R) : negMul (negMul a b) c = negMul a (negMul b c) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; funext k; exact k.elim0
  funext k
  rw [i2g_negMul_eq_ex hn, i2g_negMul_eq_ex hn a]
  have lhs : ∑ l : Fin n, negMul a b l * i2g_ex hn c ((k : ℤ) - l) =
      ∑ i : Fin n, a i * ∑ l : Fin n, i2g_ex hn b ((l : ℤ) - i) * i2g_ex hn c ((k : ℤ) - l) := by
    have : ∀ l : Fin n, negMul a b l = ∑ i : Fin n, a i * i2g_ex hn b ((l : ℤ) - i) := fun l => by
      rw [← i2g_ex_negMul hn a b l, i2g_ex_of_lt hn _ l l.isLt]
    simp only [this, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by ring))
  rw [lhs]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  rw [i2g_ex_negMul hn b c]
  set g : ℤ → R := fun l => i2g_ex hn b (l - i) * i2g_ex hn c (k - l) with hg
  have hp : ∀ m, g (m + n) = g m := by
    intro m; simp only [hg]
    rw [show m + (n : ℤ) - i = (m - i) + n by ring, i2g_ex_add_n,
      show (k : ℤ) - (m + n) = (k - m) - n by ring, i2g_ex_sub_n]; ring
  have e1 := i2g_sum_periodic hn g hp i
  simp only [hg] at e1 ⊢
  rw [← e1]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show (j : ℤ) + i - i = j by ring, i2g_ex_of_lt hn b j j.isLt,
    show (k : ℤ) - (j + i) = k - i - j by ring]

theorem i2g_negMul_add_left (a b c : Fin n → R) : negMul (a + b) c = negMul a c + negMul b c := by
  funext k; simp only [negMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  split_ifs <;> ring

def i2g_one' (n : ℕ) : Fin n → R := fun k => if k.val = 0 then 1 else 0

theorem i2g_negMul_one' (a : Fin n → R) : negMul a (i2g_one' n) = a := by
  funext k
  unfold negMul i2g_one'
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single ⟨0, by have := k.isLt; omega⟩]
    · simp
    · intro j _ hj
      have : j.val ≠ 0 := fun e => hj (Fin.ext e)
      simp [this]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hi' : i.val ≠ k.val := fun e => hi (Fin.ext e)
    have := i.isLt; have := j.isLt; have := k.isLt
    split_ifs <;> first | (exfalso; omega) | simp_all
  · simp

theorem i2g_negMul_map {S : Type*} [CommRing S] (φ : R →+* S) (a b : Fin n → R) :
    (fun k => φ (negMul a b k)) = negMul (fun k => φ (a k)) (fun k => φ (b k)) := by
  funext k
  simp only [negMul, map_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  split_ifs <;> simp

end i2gLaws

/-! #### Further negacyclic distributions over `ℝ` and the casts of integer polynomials -/

theorem i2g_negMul_neg_left (a b : Fin n → ℝ) : negMul (-a) b = -negMul a b := by
  funext k; simp only [negMul, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  split_ifs <;> ring

theorem i2g_negMul_smul_left (r : ℝ) (a b : Fin n → ℝ) : negMul (r • a) b = r • negMul a b := by
  funext k; simp only [negMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  split_ifs <;> ring

theorem i2g_negMul_sub_left (a b c : Fin n → ℝ) : negMul (a - b) c = negMul a c - negMul b c := by
  rw [sub_eq_add_neg, i2g_negMul_add_left, i2g_negMul_neg_left, ← sub_eq_add_neg]

theorem i2g_negMul_sub_right (a b c : Fin n → ℝ) : negMul a (b - c) = negMul a b - negMul a c := by
  rw [i2g_negMul_comm', i2g_negMul_sub_left, i2g_negMul_comm' b, i2g_negMul_comm' c]

theorem i2g_negMul_smul_right (r : ℝ) (a b : Fin n → ℝ) : negMul a (r • b) = r • negMul a b := by
  rw [i2g_negMul_comm', i2g_negMul_smul_left, i2g_negMul_comm']

/-- The cast of a negacyclic product of integer polynomials. -/
theorem i2g_polyR_negMul (a b : Poly n) : polyR (negMul a b) = negMul (polyR a) (polyR b) := by
  have h := i2g_negMul_map (Int.castRingHom ℝ) a b
  simp only [eq_intCast] at h
  exact h

/-- `polyR (qConst n) = q · 1`, so multiplication by it is multiplication by `q`. -/
theorem i2g_negMul_qConst (w : Fin n → ℝ) : negMul w (polyR (KeyDomain.qConst n)) = (12289 : ℝ) • w := by
  have hq : polyR (KeyDomain.qConst n) = (12289 : ℝ) • (i2g_one' n : Fin n → ℝ) := by
    funext k
    by_cases hk : k.val = 0 <;> simp [polyR, KeyDomain.qConst, i2g_one', KeyDomain.q, hk]
  rw [hq, i2g_negMul_smul_right, i2g_negMul_one']

/-- The NTRU equation over `ℝ`. -/
theorem i2g_ntru_real (hK : KeyCond n f g F G) :
    negMul (polyR f) (polyR G) - negMul (polyR g) (polyR F) = polyR (KeyDomain.qConst n) := by
  rw [← i2g_polyR_negMul, ← i2g_polyR_negMul, ← hK.ntru]
  funext k
  simp [polyR]

/-- The inversion algebra of `X = (w₀, w₁)𝓑` with `fG − gF = Q`. -/
theorem i2g_inv_alg (w0 w1 f g F G Q : Fin n → ℝ) (hQ : negMul f G - negMul g F = Q) :
    -(negMul (negMul w0 g + negMul w1 G) F + negMul (-(negMul w0 f + negMul w1 F)) G) = negMul w0 Q ∧
      negMul (negMul w0 g + negMul w1 G) f + negMul (-(negMul w0 f + negMul w1 F)) g =
        negMul w1 Q := by
  subst hQ
  simp only [i2g_negMul_add_left, i2g_negMul_neg_left, i2g_negMul_assoc', i2g_negMul_sub_right]
  constructor
  · rw [i2g_negMul_comm' G F]
    abel
  · rw [i2g_negMul_comm' g f, i2g_negMul_comm' G f, i2g_negMul_comm' F g]
    abel

/-- The first block of `sigPointR` as a linear expression. -/
theorem i2g_sigPointR_fst (tg : Target) (z : History) :
    (sigPointR f g F G tg z).1 =
      negMul (fun k : Fin n => (z (coordStep n k) : ℝ)) (polyR g) +
        negMul (fun k : Fin n => (z (coordStep n (n + k.val)) : ℝ)) (polyR G) -
      (1 / 12289 : ℝ) • (negMul (fun k : Fin n => (tg.a0 k.val : ℝ)) (polyR g) +
        negMul (fun k : Fin n => (tg.a1 k.val : ℝ)) (polyR G)) := by
  have h0 : (fun k : Fin n => (z (coordStep n k) : ℝ) - (tg.a0 k.val : ℝ) / 12289) =
      (fun k : Fin n => (z (coordStep n k) : ℝ)) - (1 / 12289 : ℝ) • (fun k : Fin n => (tg.a0 k.val : ℝ)) := by
    funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1 : (fun k : Fin n => (z (coordStep n (n + k.val)) : ℝ) - (tg.a1 k.val : ℝ) / 12289) =
      (fun k : Fin n => (z (coordStep n (n + k.val)) : ℝ)) -
        (1 / 12289 : ℝ) • (fun k : Fin n => (tg.a1 k.val : ℝ)) := by
    funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  show negMul (fun k : Fin n => (z (coordStep n k) : ℝ) - (tg.a0 k.val : ℝ) / 12289) (polyR g) +
      negMul (fun k : Fin n => (z (coordStep n (n + k.val)) : ℝ) - (tg.a1 k.val : ℝ) / 12289) (polyR G) = _
  rw [h0, h1, i2g_negMul_sub_left, i2g_negMul_sub_left, i2g_negMul_smul_left, i2g_negMul_smul_left,
    smul_add]
  abel

/-- The second block of `sigPointR` as a linear expression. -/
theorem i2g_sigPointR_snd (tg : Target) (z : History) :
    (sigPointR f g F G tg z).2 =
      -(negMul (fun k : Fin n => (z (coordStep n k) : ℝ)) (polyR f) +
        negMul (fun k : Fin n => (z (coordStep n (n + k.val)) : ℝ)) (polyR F)) +
      (1 / 12289 : ℝ) • (negMul (fun k : Fin n => (tg.a0 k.val : ℝ)) (polyR f) +
        negMul (fun k : Fin n => (tg.a1 k.val : ℝ)) (polyR F)) := by
  have h0 : (fun k : Fin n => (z (coordStep n k) : ℝ) - (tg.a0 k.val : ℝ) / 12289) =
      (fun k : Fin n => (z (coordStep n k) : ℝ)) - (1 / 12289 : ℝ) • (fun k : Fin n => (tg.a0 k.val : ℝ)) := by
    funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1 : (fun k : Fin n => (z (coordStep n (n + k.val)) : ℝ) - (tg.a1 k.val : ℝ) / 12289) =
      (fun k : Fin n => (z (coordStep n (n + k.val)) : ℝ)) -
        (1 / 12289 : ℝ) • (fun k : Fin n => (tg.a1 k.val : ℝ)) := by
    funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  show -(negMul (fun k : Fin n => (z (coordStep n k) : ℝ) - (tg.a0 k.val : ℝ) / 12289) (polyR f) +
      negMul (fun k : Fin n => (z (coordStep n (n + k.val)) : ℝ) - (tg.a1 k.val : ℝ) / 12289) (polyR F)) = _
  rw [h0, h1, i2g_negMul_sub_left, i2g_negMul_sub_left, i2g_negMul_smul_left, i2g_negMul_smul_left,
    smul_add]
  abel

/-! #### `dot2` algebra and the Gram–Schmidt expansions -/

theorem i2g_dot2_comm (x y : Vec2 n) : dot2 x y = dot2 y x := by
  unfold dot2
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem i2g_dot2_add (u x y : Vec2 n) : dot2 u (x + y) = dot2 u x + dot2 u y := by
  unfold dot2
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem i2g_dot2_smul (u x : Vec2 n) (r : ℝ) : dot2 u (r • x) = r * dot2 u x := by
  unfold dot2
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring

theorem i2g_dot2_zero (u : Vec2 n) : dot2 u 0 = 0 := by
  unfold dot2
  simp

theorem i2g_dot2_finsum {ι : Type*} [DecidableEq ι] (u : Vec2 n) (s : Finset ι) (r : ι → ℝ)
    (V : ι → Vec2 n) : dot2 u (∑ i ∈ s, r i • V i) = ∑ i ∈ s, r i * dot2 u (V i) := by
  refine Finset.induction_on s ?_ ?_
  · simp [i2g_dot2_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, i2g_dot2_add, i2g_dot2_smul, ih]

theorem i2g_sigma_pos (hK : KeyCond n f g F G) : 0 < sigmaSig n := by
  linarith [(ig_sigma_bounds (n := n) hK.deg).1]

theorem i2g_leafSigma_pos (hK : KeyCond n f g F G) (j : ℕ) (hj : j < 2 * n) : 0 < stepSigma f g j := by
  linarith [stepSigma_ge hK j hj]

/-- `⟨Σ_i r_i V_i, V_j⟩ = r_j ‖V_j‖²` (orthogonality). -/
theorem i2g_dot_gs (hK : KeyCond n f g F G) (r : ℕ → ℝ) (j : ℕ) (hj : j < 2 * n) :
    dot2 (∑ i ∈ Finset.range (2 * n), r i • gsVec f g F G i) (gsVec f g F G j) =
      r j * (sigmaSig n / stepSigma f g j) ^ 2 := by
  rw [i2g_dot2_comm, i2g_dot2_finsum]
  have h : ∀ i ∈ Finset.range (2 * n), r i * dot2 (gsVec f g F G j) (gsVec f g F G i) =
      if j = i then r i * (sigmaSig n / stepSigma f g i) ^ 2 else 0 := by
    intro i hi
    rw [gsVec_orthogonal hK j i hj (Finset.mem_range.1 hi)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hj)]

/-- `‖Σ_i r_i V_i‖² = Σ_j r_j² ‖V_j‖²`. -/
theorem i2g_sq_gs (hK : KeyCond n f g F G) (r : ℕ → ℝ) :
    sq2 (∑ i ∈ Finset.range (2 * n), r i • gsVec f g F G i) =
      ∑ j ∈ Finset.range (2 * n), r j * (r j * (sigmaSig n / stepSigma f g j) ^ 2) := by
  unfold sq2
  rw [i2g_dot2_finsum]
  exact Finset.sum_congr rfl fun j hj => by rw [i2g_dot_gs hK r j (Finset.mem_range.1 hj)]

/-- A sum over `Fin (2n)` as a sum over `range (2n)`. -/
theorem i2g_fin_sum (w : Fin (2 * n) → ℝ) :
    ∑ k : Fin (2 * n), w k • gsVec f g F G k =
      ∑ m ∈ Finset.range (2 * n), (if h : m < 2 * n then w ⟨m, h⟩ else 0) • gsVec f g F G m := by
  calc ∑ k : Fin (2 * n), w k • gsVec f g F G k
      = ∑ k : Fin (2 * n), (fun m => (if h : m < 2 * n then w ⟨m, h⟩ else 0) • gsVec f g F G m) k :=
        Finset.sum_congr rfl fun k _ => by
          show _ = (if h : (k : ℕ) < 2 * n then w ⟨k, h⟩ else 0) • gsVec f g F G k
          rw [dite_eq_left k.isLt]
    _ = _ := Fin.sum_univ_eq_sum_range
        (fun m => (if h : m < 2 * n then w ⟨m, h⟩ else 0) • gsVec f g F G m) (2 * n)

/-- The Gram–Schmidt vectors span `ℝ^{2n}`: they are `2n` pairwise orthogonal nonzero vectors. -/
theorem i2g_span (hK : KeyCond n f g F G) (u : Vec2 n) :
    ∃ c : ℕ → ℝ, u = ∑ i ∈ Finset.range (2 * n), c i • gsVec f g F G i := by
  classical
  have hn : 0 < 2 * n := by rcases hK.deg with h | h <;> omega
  have hs := i2g_sigma_pos hK
  have hli : LinearIndependent ℝ (fun i : Fin (2 * n) => gsVec f g F G i) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    have h0 := i2g_dot_gs hK (fun m => if h : m < 2 * n then w ⟨m, h⟩ else 0) i i.isLt
    have hz : (∑ m ∈ Finset.range (2 * n), (if h : m < 2 * n then w ⟨m, h⟩ else 0) • gsVec f g F G m) =
        0 := (i2g_fin_sum w).symm.trans hw
    beta_reduce at h0
    rw [hz, i2g_dot2_comm, i2g_dot2_zero, dite_eq_left i.isLt] at h0
    have hσ := i2g_leafSigma_pos hK i i.isLt
    have hpos : 0 < (sigmaSig n / stepSigma f g i) ^ 2 := by positivity
    have : w ⟨i, i.isLt⟩ = 0 := by
      rcases mul_eq_zero.1 h0.symm with h | h
      · exact h
      · exact absurd h hpos.ne'
    simpa using this
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, hn⟩⟩
  have hspan := hli.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_fin, Module.finrank_prod, Module.finrank_fin_fun]
    ring)
  have hu : u ∈ Submodule.span ℝ (Set.range (fun i : Fin (2 * n) => gsVec f g F G i)) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
  exact ⟨fun m => if h : m < 2 * n then c ⟨m, h⟩ else 0, hc.symm.trans (i2g_fin_sum c)⟩

/-! ### End of helpers for the energy identity -/

/-- **Energy identity.** `‖X‖² = σ_sig² Σ_j ((z_j − c⁰_j)/σ_j)²`. -/
theorem energy_identity (hK : KeyCond n f g F G) (tg : Target) (z : History) :
    sq2 (sigPointR f g F G tg z) =
      sigmaSig n ^ 2 * ∑ j ∈ Finset.range (2 * n), (resid f g F G tg z j / stepSigma f g j) ^ 2 := by
  rw [residual_identity hK tg z, i2g_sq_gs hK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hσ := i2g_leafSigma_pos hK j (Finset.mem_range.1 hj)
  field_simp

/-- Parseval in the Gram–Schmidt basis: `‖u‖² = Σ_j (σ_j/σ_sig)² ⟨u, V_j⟩²` for every `u ∈ ℝ^{2n}`
(the `V_j σ_j/σ_sig` are an orthonormal basis). Used by the sequential MGF:
`Σ_j σ_j² ⟨u, V_j⟩² = σ_sig² ‖u‖²`. -/
theorem parseval (hK : KeyCond n f g F G) (u : Vec2 n) :
    sq2 u = ∑ j ∈ Finset.range (2 * n), (stepSigma f g j / sigmaSig n) ^ 2 * dot2 u (gsVec f g F G j) ^ 2 := by
  have hs := i2g_sigma_pos hK
  obtain ⟨c, hc⟩ := i2g_span hK u
  subst hc
  rw [i2g_sq_gs hK]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hσ := i2g_leafSigma_pos hK j (Finset.mem_range.1 hj)
  rw [i2g_dot_gs hK c j (Finset.mem_range.1 hj)]
  field_simp

/-- **Residual bound.** `|z_j − c⁰_j(z)| ≤ ‖X‖ σ_j/σ_sig` on every history
(`z_j − c⁰_j = ⟨X, V_j⟩/‖V_j‖²` and Cauchy–Schwarz). -/
theorem residual_bound (hK : KeyCond n f g F G) (tg : Target) (z : History) (j : ℕ) (hj : j < 2 * n) :
    |resid f g F G tg z j| ≤ Real.sqrt (sq2 (sigPointR f g F G tg z)) * stepSigma f g j / sigmaSig n := by
  have hs := i2g_sigma_pos hK
  have hσ := i2g_leafSigma_pos hK j hj
  have hsingle : (resid f g F G tg z j / stepSigma f g j) ^ 2 ≤
      ∑ i ∈ Finset.range (2 * n), (resid f g F G tg z i / stepSigma f g i) ^ 2 :=
    Finset.single_le_sum (f := fun i => (resid f g F G tg z i / stepSigma f g i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_range.2 hj)
  have hsq : (sigmaSig n * resid f g F G tg z j / stepSigma f g j) ^ 2 ≤
      sq2 (sigPointR f g F G tg z) := by
    rw [energy_identity hK tg z]
    calc (sigmaSig n * resid f g F G tg z j / stepSigma f g j) ^ 2
        = sigmaSig n ^ 2 * (resid f g F G tg z j / stepSigma f g j) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (sq_nonneg _)
  have habs := Real.abs_le_sqrt hsq
  rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos hσ, div_le_iff₀ hσ] at habs
  rw [le_div_iff₀ hs]
  linarith

/-- Bridge to the integer point of `Spec.Output`: when `q` divides `a₀g + a₁G` and `a₀f + a₁F`
coefficientwise (true for a matching target `a₀ ≡ −cF`, `a₁ ≡ cf (mod q)` by `fG − gF = q`), the `Int` divisions of
`signaturePoint` are exact and `sigPointR` on the list history `zs` is its cast (on `histVec`). -/
theorem sigPointR_eq_signaturePoint (tg : Target) (zs : List ℤ)
    (hdiv0 : ∀ k, (12289 : ℤ) ∣
      (negMul (fun i : Fin n => tg.a0 i.val) g + negMul (fun i : Fin n => tg.a1 i.val) G) k)
    (hdiv1 : ∀ k, (12289 : ℤ) ∣
      (negMul (fun i : Fin n => tg.a0 i.val) f + negMul (fun i : Fin n => tg.a1 i.val) F) k) :
    sigPointR f g F G tg (fun j => zs.getD j 0) =
      (polyR (Output.signaturePoint f g F G (fun i => tg.a0 i.val) (fun i => tg.a1 i.val)
          (histVec n zs).1 (histVec n zs).2).1,
       polyR (Output.signaturePoint f g F G (fun i => tg.a0 i.val) (fun i => tg.a1 i.val)
          (histVec n zs).1 (histVec n zs).2).2) := by
  have hq : ((KeyDomain.q : ℕ) : ℤ) = 12289 := by norm_num [KeyDomain.q]
  refine Prod.ext ?_ ?_
  · rw [i2g_sigPointR_fst]
    funext k
    have hc := Int.cast_div (α := ℝ) (hdiv0 k) (by norm_num)
    rw [Pi.add_apply] at hc
    have e : ∀ a b : Poly n, ((negMul a b k : ℤ) : ℝ) = negMul (polyR a) (polyR b) k :=
      fun a b => congrFun (i2g_polyR_negMul a b) k
    have hz : ∀ a : Poly n, polyR a = fun k => ((a k : ℤ) : ℝ) := fun _ => rfl
    simp only [Output.signaturePoint, hq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Int.cast_sub, Int.cast_add, hc, e, histVec, hz]
    push_cast
    ring
  · rw [i2g_sigPointR_snd]
    funext k
    have hc := Int.cast_div (α := ℝ) (hdiv1 k) (by norm_num)
    rw [Pi.add_apply] at hc
    have e : ∀ a b : Poly n, ((negMul a b k : ℤ) : ℝ) = negMul (polyR a) (polyR b) k :=
      fun a b => congrFun (i2g_polyR_negMul a b) k
    have hz : ∀ a : Poly n, polyR a = fun k => ((a k : ℤ) : ℝ) := fun _ => rfl
    simp only [Output.signaturePoint, hq, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, Int.cast_add, Int.cast_neg, hc, e, histVec, hz]
    push_cast
    ring

/-- Inversion of `X = (z − b)𝓑` (by `fG − gF = q`): `z₀ − a₀/q = −(X₀F + X₁G)/q` and
`z₁ − a₁/q = (X₀f + X₁g)/q`, so every coordinate `z_k − b_k` is a linear functional `⟨u_k, X⟩`
with `‖u_k‖² = (‖F‖² + ‖G‖²)/q²` or `(‖f‖² + ‖g‖²)/q²` (for the `|z_k| ≥ 18433` part of the
bad-event bound). -/
theorem sigPointR_inverse (hK : KeyCond n f g F G) (tg : Target) (z : History) (k : Fin n) :
    (z (coordStep n k) : ℝ) - (tg.a0 k.val : ℝ) / 12289 =
        -(negMul (sigPointR f g F G tg z).1 (polyR F) + negMul (sigPointR f g F G tg z).2 (polyR G)) k /
          12289 ∧
      (z (coordStep n (n + k.val)) : ℝ) - (tg.a1 k.val : ℝ) / 12289 =
        (negMul (sigPointR f g F G tg z).1 (polyR f) + negMul (sigPointR f g F G tg z).2 (polyR g)) k /
          12289 := by
  have hQ := i2g_ntru_real hK
  have h1 : (sigPointR f g F G tg z).1 =
      negMul (fun k : Fin n => (z (coordStep n k) : ℝ) - (tg.a0 k.val : ℝ) / 12289) (polyR g) +
        negMul (fun k : Fin n => (z (coordStep n (n + k.val)) : ℝ) - (tg.a1 k.val : ℝ) / 12289)
          (polyR G) := rfl
  have h2 : (sigPointR f g F G tg z).2 =
      -(negMul (fun k : Fin n => (z (coordStep n k) : ℝ) - (tg.a0 k.val : ℝ) / 12289) (polyR f) +
        negMul (fun k : Fin n => (z (coordStep n (n + k.val)) : ℝ) - (tg.a1 k.val : ℝ) / 12289)
          (polyR F)) := rfl
  obtain ⟨e1, e2⟩ := i2g_inv_alg
    (fun k : Fin n => (z (coordStep n k) : ℝ) - (tg.a0 k.val : ℝ) / 12289)
    (fun k : Fin n => (z (coordStep n (n + k.val)) : ℝ) - (tg.a1 k.val : ℝ) / 12289)
    (polyR f) (polyR g) (polyR F) (polyR G) _ hQ
  rw [i2g_negMul_qConst] at e1 e2
  rw [h1, h2]
  constructor
  · have := congrFun e1 k
    rw [Pi.neg_apply] at this
    rw [this, Pi.smul_apply, smul_eq_mul]
    ring
  · have := congrFun e2 k
    rw [this, Pi.smul_apply, smul_eq_mul]
    ring

end FalconQ64.Math.IdealGeometry
