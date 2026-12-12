/-
The error-propagation machinery of the
signing traversal, shared by Theorem `thm:online-majorant` (`Math/CenterError.lean`) and
`supported_walk_word_range` (`Math/WordRange.lean`).

Paper: `online.tex`
* §"Fixed-point representation of the signing traversal": the normalized norm of a
  polynomial with `m` coordinates, `‖t‖_m² = (2/m) Σ_i t_i²` (Parseval), split/merge are isometries,
  a raw component is at most `κ_m = √(m/2)` times the normalized norm;
* eq. `eq:on-primitive`: `s_L = τ`, `s_R(T) = ω_m T + 2τ`,
  `p_m = τ(1 + 1_{m>4} ℓ_m)`, `m_m(𝓤_R) = ω_m 𝓤_R + τ` (m = 4) or `+ 2τ` (m ≥ 8), root product error
  `< 2u` in normalized norm;
* stored multiplier norm `≤ ℓ_m`, root multiplier bound `L₀` (eq. `eq:on-top`);
* eq. `eq:on-rec`: the affine bounds `𝓤_v`, `𝓥_v`, `ρ_v` of a subtree, and eq. `eq:on-top`:
   the left input `T_L`.
Objects: `Spec/Walk.lean` (`fxArith` = virtual fixed point, `storedArith` = exact
arithmetic with the stored tree, `walkTree`, `walk`), the circuit `Cert.Online.levelStep`/`subtree`
for the affine coefficients, the expressions of `Spec.ErrorCircuit` for the residual-dependent parts.

All statements are over a parameter record `P : Cert.Online.Params` that dominates the key's true
constants (`ParamsValid`), so that both the certificate parameters of Theorem `thm:online-majorant`
(`certParams_valid`) and the coarser box of `Math/WordRange.lean` can be used.
-/
import FalconQ64.Spec.Walk
import FalconQ64.Math.Walk
import FalconQ64.Math.SignerSetup
import FalconQ64.Math.ErrorCircuit
import FalconQ64.Math.Sensitivity
import FalconQ64.Math.Spectrum
import FalconQ64.Cert.Online
import FalconQ64.Math.MultiplierError
import FalconQ64.Math.StoredTreeGain

namespace FalconQ64.Math.WalkError

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.Storage
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.ErrorCircuit

/-! ### 1. The normalized norm -/

/-- Real value of a Q64 polynomial (`t_i / 2^64`). -/
noncomputable def toR (t : WalkPoly ℤ) : WalkPoly ℝ := fun i => (t i : ℝ) / 2 ^ 64

/-- Normalized norm of a real polynomial with `m` coordinates: `((2/m) Σ_{i<m} x_i²)^{1/2}`. -/
noncomputable def wnormR (m : ℕ) (x : WalkPoly ℝ) : ℝ :=
  Real.sqrt (2 / m * ∑ i ∈ Finset.range m, x i ^ 2)

/-- Normalized norm of a Q64 polynomial. -/
noncomputable def wnorm (m : ℕ) (t : WalkPoly ℤ) : ℝ := wnormR m (toR t)

/-- Normalized distance between a Q64 polynomial and a real polynomial. -/
noncomputable def wdist (m : ℕ) (t : WalkPoly ℤ) (x : WalkPoly ℝ) : ℝ :=
  wnormR m (fun i => toR t i - x i)

/-- `κ_m = √(m/2)`. -/
noncomputable def kappaM (m : ℕ) : ℝ := Real.sqrt ((m : ℝ) / 2)

/-! #### Helpers for the normalized norm -/

theorem wnormR_sq (m : ℕ) (x : WalkPoly ℝ) :
    wnormR m x ^ 2 = 2 / m * ∑ i ∈ Finset.range m, x i ^ 2 :=
  Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem wnormR_nonneg (m : ℕ) (x : WalkPoly ℝ) : 0 ≤ wnormR m x := Real.sqrt_nonneg _

theorem four_mul_div {m : ℕ} (hm : 4 ≤ m) (hm2 : ∃ k, m = 2 ^ k) : m = 4 * (m / 4) := by
  obtain ⟨k, rfl⟩ := hm2
  have hk : 2 ≤ k := by
    by_contra h
    push Not at h
    interval_cases k <;> norm_num at hm
  have : 2 ^ k = 4 * 2 ^ (k - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  omega

theorem sum_two (g : ℕ → ℝ) (q : ℕ) :
    ∑ j ∈ Finset.range (2 * q), g j = ∑ k ∈ Finset.range q, (g k + g (q + k)) := by
  rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]

theorem sum_four (g : ℕ → ℝ) (q : ℕ) :
    ∑ i ∈ Finset.range (4 * q), g i =
      ∑ k ∈ Finset.range q, (g (2 * k) + g (2 * k + 1) + g (2 * q + 2 * k) + g (2 * q + 2 * k + 1)) := by
  rw [show 4 * q = 2 * q + 2 * q by ring, Finset.sum_range_add, Math.Sensitivity.sum_pairs,
    Math.Sensitivity.sum_pairs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [show 2 * q + (2 * k + 1) = 2 * q + 2 * k + 1 by ring]; ring

theorem exMerge_at (q k : ℕ) (hk : k < q) (f0 f1 : WalkPoly ℝ) :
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

theorem exSplit_at (q k : ℕ) (hk : k < q) (x : WalkPoly ℝ) :
    (exSplit (4 * q) x).1 k = (exSplitSlot (4 * q) x k).1 ∧
      (exSplit (4 * q) x).1 (q + k) = (exSplitSlot (4 * q) x k).2.1 ∧
      (exSplit (4 * q) x).2 k = (exSplitSlot (4 * q) x k).2.2.1 ∧
      (exSplit (4 * q) x).2 (q + k) = (exSplitSlot (4 * q) x k).2.2.2 := by
  have e1 : 4 * q / 4 = q := by omega
  have a : k < q := hk
  have b : ¬ (q + k < q) := by omega
  have c : q + k - q = k := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [exSplit, e1, a, b, c, ↓reduceIte]

/-- 1. Each raw component is at most `κ_m` times the normalized norm (Cauchy–Schwarz). -/
theorem coord_le_kappa (m : ℕ) (hm : 0 < m) (x : WalkPoly ℝ) (i : ℕ) (hi : i < m) :
    |x i| ≤ kappaM m * wnormR m x := by
  unfold kappaM wnormR
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.sqrt_mul (by positivity)]
  rw [show (m : ℝ) / 2 * (2 / m * ∑ i ∈ Finset.range m, x i ^ 2) = ∑ i ∈ Finset.range m, x i ^ 2 by
    field_simp]
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_range.2 hi)

/-- The exact split and merge are isometries of the normalized norm (Parseval). -/
theorem exSplit_isometry (m : ℕ) (hm : 4 ≤ m) (hm2 : ∃ k, m = 2 ^ k) (x : WalkPoly ℝ) :
    wnormR (m / 2) (exSplit m x).1 ^ 2 + wnormR (m / 2) (exSplit m x).2 ^ 2 = wnormR m x ^ 2 ∧
      wnormR m (exMerge m (exSplit m x).1 (exSplit m x).2) = wnormR m x := by
  obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q := ⟨m / 4, four_mul_div hm hm2⟩
  have hq : (0 : ℝ) < q := by
    have : 1 ≤ q := by omega
    exact_mod_cast this
  constructor
  · rw [show 4 * q / 2 = 2 * q by omega, wnormR_sq, wnormR_sq, wnormR_sq, sum_four, sum_two, sum_two]
    have hs : ∀ k ∈ Finset.range q,
        (exSplit (4 * q) x).1 k ^ 2 + (exSplit (4 * q) x).1 (q + k) ^ 2 =
          ((x (2 * k) + x (2 * k + 1)) / 2) ^ 2 + ((x (2 * q + 2 * k) + x (2 * q + 2 * k + 1)) / 2) ^ 2 := by
      intro k hk
      obtain ⟨a, b, -, -⟩ := exSplit_at q k (Finset.mem_range.1 hk) x
      rw [a, b]
      simp only [exSplitSlot, show 4 * q / 2 = 2 * q by omega]
    have hs2 : ∀ k ∈ Finset.range q,
        (exSplit (4 * q) x).2 k ^ 2 + (exSplit (4 * q) x).2 (q + k) ^ 2 =
          ((x (2 * k) - x (2 * k + 1)) ^ 2 + (x (2 * q + 2 * k) - x (2 * q + 2 * k + 1)) ^ 2) / 4 := by
      intro k hk
      obtain ⟨-, -, a, b⟩ := exSplit_at q k (Finset.mem_range.1 hk) x
      rw [a, b]
      simp only [exSplitSlot, show 4 * q / 2 = 2 * q by omega, show 4 * q / 4 = q by omega]
      have hcs := Real.sin_sq_add_cos_sq (theta (q + k))
      linear_combination
        ((x (2 * k) - x (2 * k + 1)) ^ 2 + (x (2 * q + 2 * k) - x (2 * q + 2 * k + 1)) ^ 2) / 4 * hcs
    rw [Finset.sum_congr rfl hs, Finset.sum_congr rfl hs2, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    push_cast
    field_simp
    ring
  · unfold wnormR
    congr 2
    apply Finset.sum_congr rfl; intro i hi
    rw [Math.Walk.exMerge_exSplit (4 * q) hm (by omega) x i (Finset.mem_range.1 hi)]

/-- The exact merge is an isometry for arbitrary children,
`‖merge(f₀, f₁)‖_m² = ‖f₀‖_{m/2}² + ‖f₁‖_{m/2}²` (online.tex, `|ζ| = 1`). -/
theorem exMerge_isometry (m : ℕ) (hm : 4 ≤ m) (hm2 : ∃ k, m = 2 ^ k) (f0 f1 : WalkPoly ℝ) :
    wnormR m (exMerge m f0 f1) ^ 2 = wnormR (m / 2) f0 ^ 2 + wnormR (m / 2) f1 ^ 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q := ⟨m / 4, four_mul_div hm hm2⟩
  have hq : (0 : ℝ) < q := by
    have : 1 ≤ q := by omega
    exact_mod_cast this
  rw [show 4 * q / 2 = 2 * q by omega, wnormR_sq, wnormR_sq, wnormR_sq, sum_four, sum_two, sum_two]
  have hs : ∀ k ∈ Finset.range q,
      exMerge (4 * q) f0 f1 (2 * k) ^ 2 + exMerge (4 * q) f0 f1 (2 * k + 1) ^ 2 +
          exMerge (4 * q) f0 f1 (2 * q + 2 * k) ^ 2 + exMerge (4 * q) f0 f1 (2 * q + 2 * k + 1) ^ 2 =
        2 * (f0 k ^ 2 + f0 (q + k) ^ 2) + 2 * (f1 k ^ 2 + f1 (q + k) ^ 2) := by
    intro k hk
    obtain ⟨a, b, c, d⟩ := exMerge_at q k (Finset.mem_range.1 hk) f0 f1
    rw [a, b, c, d]
    simp only [exMergeSlot, show 4 * q / 4 = q by omega]
    have hcs := Real.sin_sq_add_cos_sq (theta (q + k))
    linear_combination (2 * (f1 k ^ 2 + f1 (q + k) ^ 2)) * hcs
  rw [Finset.sum_congr rfl hs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  push_cast
  field_simp
  ring

/-! ### Parameters dominating the key's constants -/

/-- The weighted multiplier error of the internal nodes, both polynomial trees and both
conjugates: `J_inner = Σ_v J_v`, `J_v = 2 Σ_j |ℓ_j − ℓ̃_j|² A_j/H_j` (online.tex); the
second tree uses the same multipliers up to sign (`walkTree`), hence the factor 4. -/
noncomputable def innerJ (S : Walk.Tables) (t : ExpandedKey) {n : ℕ} (f g F G : Poly n) : ℝ :=
  4 * ∑ d ∈ Finset.range (Walk.leafLevel n), ∑ p ∈ Finset.range (2 ^ d),
    ∑ i ∈ Finset.range (n / 2 ^ d / 4),
      (((Walk.storedMult S t (n / 2 ^ d) d p i).1 -
          (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).1) ^ 2 +
        ((Walk.storedMult S t (n / 2 ^ d) d p i).2 -
          (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).2) ^ 2) *
      Math.Sensitivity.ratioAH
        (Math.idealLevel (Math.Spectrum.slotDiag f g) (n / 2) d (2 * p * (n / 2 ^ (d + 2)) + 2 * i))
        (Math.idealLevel (Math.Spectrum.slotDiag f g) (n / 2) d (2 * p * (n / 2 ^ (d + 2)) + 2 * i + 1))

/-- `P` dominates the true constants of the expanded key `t` of `(f, g, F, G)` with signer tables
`S`: rotation errors (`ω_m`), stored complex multiplier error (`E_*`), stored standard deviations (`σ₊`), standard-deviation
error (`δ`, `ρ_w`), root component error (`e₀`), weighted multiplier errors (`J_root`, `J_inner`),
the root spectral bound (`√c_*`) and the isigma scale word. -/
structure ParamsValid (S : Walk.Tables) (t : ExpandedKey) {n : ℕ} (f g F G : Poly n)
    (P : Cert.Online.Params) : Prop where
  logn : 2 ^ P.logn = n ∧ t.logn = P.logn
  omega : ∀ lm, 2 ≤ lm → lm ≤ P.logn → ∀ p ∈ Cert.Online.rotPairs lm,
    Real.sqrt (Cert.Online.sinErr S.sine p.1 ^ 2 + Cert.Online.sinErr S.sine p.2 ^ 2) ≤ P.omega lm
  eStar : ∀ d p i, d < Walk.leafLevel n → p < 2 ^ d → i < n / 2 ^ d / 4 →
    Real.sqrt (((Walk.storedMult S t (n / 2 ^ d) d p i).1 -
          (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).1) ^ 2 +
        ((Walk.storedMult S t (n / 2 ^ d) d p i).2 -
          (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).2) ^ 2) ≤ P.eStar
  sigma : ∀ i < 2 * n, Walk.storedSigma t i ≤ P.sigma
  delta : ∀ i < 2 * n, |Walk.storedSigma t i / Math.idealLeafSigma (Math.Spectrum.slotDiag f g) n (Walk.stepSlot n i) - 1|
    ≤ P.delta
  rhoW : 0 ≤ P.rhoW
  e0 : ∀ j < n / 2,
    |(t.roots.getD j 0 : ℝ) / 2 ^ 64 - (Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).re| ≤ P.e0 ∧
      |(t.roots.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64 -
        (Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).im| ≤ P.e0
  jRoot : Math.Spectrum.rootWeightedErr f g F G t.roots ≤ P.jRoot
  jInner : innerJ S t f g F G ≤ P.jInner
  sqrtC : Real.sqrt 2 * 127 / Real.sin (Real.pi / (2 * n)) ≤ P.sqrtC
  ws : P.ws = (Spec.Tree.isigmaScale (Spec.Tree.treeDegree n) : ℝ)
  small : P.J < 1 / 4 ∧ 0 ≤ P.delta ∧ P.delta ≤ 1 / 2 ∧ 0 ≤ P.e0 ∧ 0 ≤ P.eStar ∧
    (∀ lm, 0 ≤ P.omega lm)
  /-- The gain hypotheses of `Math.StoredTreeGain`. -/
  gain : Math.StoredTreeGain.GainParams S t f g F G P

/-! #### Helpers for eq. `eq:on-primitive` -/

theorem uR_pos : (0 : ℝ) < Cert.Online.uR := by unfold Cert.Online.uR; positivity

theorem tauR_sq : Cert.Online.tauR ^ 2 = Cert.Online.uR ^ 2 / 2 := by
  unfold Cert.Online.tauR
  rw [div_pow, Real.sq_sqrt (by norm_num)]

theorem tauR_nonneg : 0 ≤ Cert.Online.tauR := by
  unfold Cert.Online.tauR; exact div_nonneg uR_pos.le (Real.sqrt_nonneg _)

/-- A rounded product of Q64 words: `rmul a b / 2^64 = (a/2^64)(b/2^64) + e/2^64`, `|e| ≤ 1/2`. -/
theorem rmul_real (a b : ℤ) : ∃ e : ℝ, |e| ≤ 1 / 2 ∧
    ((rmul a b : ℤ) : ℝ) / 2 ^ 64 = (a : ℝ) / 2 ^ 64 * ((b : ℝ) / 2 ^ 64) + e / 2 ^ 64 := by
  unfold rmul
  have h := Int.ediv_mul_add_emod (a * b + 2 ^ 63) (2 ^ 64)
  have h0 := Int.emod_nonneg (a * b + 2 ^ 63) (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
  have h1 := Int.emod_lt_of_pos (a * b + 2 ^ 63) (by norm_num : (0 : ℤ) < 2 ^ 64)
  set Q := (a * b + 2 ^ 63) / 2 ^ 64
  set r := (a * b + 2 ^ 63) % 2 ^ 64
  have hr : (Q : ℝ) * 2 ^ 64 + r = a * b + 2 ^ 63 := by
    have := congrArg (fun v : ℤ => (v : ℝ)) h; push_cast at this; linarith
  have h0' : (0 : ℝ) ≤ r := by exact_mod_cast h0
  have h1' : (r : ℝ) < 2 ^ 64 := by exact_mod_cast h1
  refine ⟨((2 : ℝ) ^ 63 - r) / 2 ^ 64, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith
  · field_simp; linarith

/-- Floor halving: `⌊Z/2⌋ = Z/2 − h`, `0 ≤ h ≤ 1/2`. -/
theorem half_real (Z : ℤ) : ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 / 2 ∧ ((Z / 2 : ℤ) : ℝ) = (Z : ℝ) / 2 - h := by
  have h := Int.ediv_mul_add_emod Z 2
  have h0 := Int.emod_nonneg Z (by norm_num : (2 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos Z (by norm_num : (0 : ℤ) < 2)
  have hr : ((Z / 2 : ℤ) : ℝ) * 2 + ((Z % 2 : ℤ) : ℝ) = Z := by
    have := congrArg (fun v : ℤ => (v : ℝ)) h; push_cast at this; linarith
  have h0' : (0 : ℝ) ≤ ((Z % 2 : ℤ) : ℝ) := by exact_mod_cast h0
  have h1' : ((Z % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : Z % 2 ≤ 1)
  exact ⟨((Z % 2 : ℤ) : ℝ) / 2, by positivity, by linarith, by linarith⟩

/-- Halving a word known up to `e/2^64` (`|e| ≤ 1`): error at most `u`. -/
theorem half_err (Z : ℤ) (z e : ℝ) (he : |e| ≤ 1) (hZ : (Z : ℝ) / 2 ^ 64 = z + e / 2 ^ 64) :
    ∃ r : ℝ, |r| ≤ Cert.Online.uR ∧ ((Z / 2 : ℤ) : ℝ) / 2 ^ 64 = z / 2 + r := by
  obtain ⟨h, h0, h1, hh⟩ := half_real Z
  refine ⟨(e / 2 - h) / 2 ^ 64, ?_, ?_⟩
  · unfold Cert.Online.uR
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := abs_le.1 he
    rw [abs_le]; constructor <;> linarith
  · rw [hh]
    have : (Z : ℝ) = z * 2 ^ 64 + e := by field_simp at hZ; linarith
    rw [this]; field_simp; ring

/-- 2-D Minkowski. -/
theorem mink2 (r1 r2 p1 p2 A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : r1 ^ 2 + r2 ^ 2 ≤ A ^ 2)
    (h2 : p1 ^ 2 + p2 ^ 2 ≤ B ^ 2) : (r1 + p1) ^ 2 + (r2 + p2) ^ 2 ≤ (A + B) ^ 2 := by
  have hc : (r1 * p1 + r2 * p2) ^ 2 ≤ (A * B) ^ 2 := by
    have e : (r1 * p1 + r2 * p2) ^ 2 + (r1 * p2 - r2 * p1) ^ 2 = (r1 ^ 2 + r2 ^ 2) * (p1 ^ 2 + p2 ^ 2) := by
      ring
    have : (r1 ^ 2 + r2 ^ 2) * (p1 ^ 2 + p2 ^ 2) ≤ A ^ 2 * B ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith [sq_nonneg (r1 * p2 - r2 * p1)]
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have hd : r1 * p1 + r2 * p2 ≤ A * B := by
    by_contra hneg
    push Not at hneg
    nlinarith
  nlinarith

/-- Sum of squares bound in normalized form. -/
theorem sqrt_sum_core (q : ℕ) (hq : 0 < q) (S α β : ℝ) (hS0 : 0 ≤ S) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k)
    (hS : S ≤ ∑ k ∈ Finset.range q, (α + β * Real.sqrt (W k)) ^ 2) :
    Real.sqrt (S / q) ≤ α + β * Real.sqrt ((∑ k ∈ Finset.range q, W k) / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hm := Math.Sensitivity.mink (Finset.range q) (fun _ => 1) (fun _ => α) (fun k => β * Real.sqrt (W k))
    (fun _ _ => zero_le_one)
  simp only [mul_one] at hm
  have h1 : Real.sqrt (∑ _k ∈ Finset.range q, α ^ 2) = α * Real.sqrt q := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq hα]; ring
  have h2 : Real.sqrt (∑ k ∈ Finset.range q, (β * Real.sqrt (W k)) ^ 2) =
      β * Real.sqrt (∑ k ∈ Finset.range q, W k) := by
    simp_rw [mul_pow, Real.sq_sqrt (hW _)]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
  rw [h1, h2] at hm
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  rw [Real.sqrt_div' _ hq0.le, Real.sqrt_div' _ hq0.le, div_le_iff₀ hsq]
  calc Real.sqrt S ≤ Real.sqrt (∑ k ∈ Finset.range q, (α + β * Real.sqrt (W k)) ^ 2) :=
        Real.sqrt_le_sqrt hS
    _ ≤ α * Real.sqrt q + β * Real.sqrt (∑ k ∈ Finset.range q, W k) := hm
    _ = (α + β * (Real.sqrt (∑ k ∈ Finset.range q, W k) / Real.sqrt q)) * Real.sqrt q := by
        field_simp

/-- Normalized norm with `2q` coordinates from slot bounds `(e_k, e_{q+k})`. -/
theorem slot_bound (q : ℕ) (hq : 0 < q) (e : WalkPoly ℝ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k)
    (h : ∀ k < q, e k ^ 2 + e (q + k) ^ 2 ≤ (α + β * Real.sqrt (W k)) ^ 2) :
    wnormR (2 * q) e ≤ α + β * Real.sqrt ((∑ k ∈ Finset.range q, W k) / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold wnormR
  rw [sum_two]
  have e1 : (2 : ℝ) / ((2 * q : ℕ) : ℝ) * ∑ k ∈ Finset.range q, (e k ^ 2 + e (q + k) ^ 2) =
      (∑ k ∈ Finset.range q, (e k ^ 2 + e (q + k) ^ 2)) / q := by
    push_cast; field_simp
  rw [e1]
  exact sqrt_sum_core q hq _ α β (Finset.sum_nonneg fun _ _ => by positivity) hα hβ W hW
    (Finset.sum_le_sum fun k hk => h k (Finset.mem_range.1 hk))

theorem wnormR_le_of_slots (q : ℕ) (hq : 0 < q) (e : WalkPoly ℝ) (α : ℝ) (hα : 0 ≤ α)
    (h : ∀ k < q, e k ^ 2 + e (q + k) ^ 2 ≤ α ^ 2) : wnormR (2 * q) e ≤ α := by
  have := slot_bound q hq e α 0 hα le_rfl (fun _ => 0) (fun _ => le_rfl) (fun k hk => by simpa using h k hk)
  simpa using this

/-- Normalized norm with `4q` coordinates from parent-slot bounds. -/
theorem slot_bound4 (q : ℕ) (hq : 0 < q) (e : WalkPoly ℝ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k)
    (h : ∀ k < q, e (2 * k) ^ 2 + e (2 * k + 1) ^ 2 + e (2 * q + 2 * k) ^ 2 + e (2 * q + 2 * k + 1) ^ 2 ≤
      2 * (α + β * Real.sqrt (W k)) ^ 2) :
    wnormR (4 * q) e ≤ α + β * Real.sqrt ((∑ k ∈ Finset.range q, W k) / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold wnormR
  rw [sum_four]
  set S := ∑ k ∈ Finset.range q,
    (e (2 * k) ^ 2 + e (2 * k + 1) ^ 2 + e (2 * q + 2 * k) ^ 2 + e (2 * q + 2 * k + 1) ^ 2)
  have e1 : (2 : ℝ) / ((4 * q : ℕ) : ℝ) * S = (S / 2) / q := by push_cast; field_simp; ring
  rw [e1]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  refine sqrt_sum_core q hq _ α β (by linarith) hα hβ W hW ?_
  have : S ≤ ∑ k ∈ Finset.range q, 2 * (α + β * Real.sqrt (W k)) ^ 2 :=
    Finset.sum_le_sum fun k hk => h k (Finset.mem_range.1 hk)
  rw [← Finset.mul_sum] at this
  linarith

/-- Split rotation core (one child slot). -/
theorem split_core (U V ch sh c s fre fim r1 r2 ω ρ : ℝ) (hω : 0 ≤ ω) (hρ : 0 ≤ ρ)
    (hre : fre = (U * ch + V * sh) / 2 + r1) (him : fim = (V * ch - U * sh) / 2 + r2)
    (hr : r1 ^ 2 + r2 ^ 2 ≤ ρ ^ 2) (hrot : (ch - c) ^ 2 + (sh - s) ^ 2 ≤ ω ^ 2) :
    (fre - (U * c + V * s) / 2) ^ 2 + (fim - (V * c - U * s) / 2) ^ 2 ≤
      (ρ + ω * Real.sqrt ((U ^ 2 + V ^ 2) / 4)) ^ 2 := by
  have e1 : fre - (U * c + V * s) / 2 = r1 + (U * (ch - c) + V * (sh - s)) / 2 := by rw [hre]; ring
  have e2 : fim - (V * c - U * s) / 2 = r2 + (V * (ch - c) - U * (sh - s)) / 2 := by rw [him]; ring
  rw [e1, e2]
  apply mink2 _ _ _ _ _ _ hρ (by positivity) hr
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have : ((U * (ch - c) + V * (sh - s)) / 2) ^ 2 + ((V * (ch - c) - U * (sh - s)) / 2) ^ 2 =
      (U ^ 2 + V ^ 2) / 4 * ((ch - c) ^ 2 + (sh - s) ^ 2) := by ring
  rw [this, mul_comm (ω ^ 2)]
  exact mul_le_mul_of_nonneg_left hrot (by positivity)

/-- Merge rotation core (one parent slot, four coordinates). -/
theorem merge_core (X Y ch sh c s B1 B2 r1 r2 ω ρ : ℝ) (hω : 0 ≤ ω) (hρ : 0 ≤ ρ)
    (h1 : B1 = X * ch - Y * sh + r1) (h2 : B2 = X * sh + Y * ch + r2)
    (hr : r1 ^ 2 + r2 ^ 2 ≤ ρ ^ 2) (hrot : (ch - c) ^ 2 + (sh - s) ^ 2 ≤ ω ^ 2) :
    (B1 - (X * c - Y * s)) ^ 2 + (-(B1 - (X * c - Y * s))) ^ 2 + (B2 - (X * s + Y * c)) ^ 2 +
        (-(B2 - (X * s + Y * c))) ^ 2 ≤ 2 * (ρ + ω * Real.sqrt (X ^ 2 + Y ^ 2)) ^ 2 := by
  have key : (B1 - (X * c - Y * s)) ^ 2 + (B2 - (X * s + Y * c)) ^ 2 ≤
      (ρ + ω * Real.sqrt (X ^ 2 + Y ^ 2)) ^ 2 := by
    have e1 : B1 - (X * c - Y * s) = r1 + (X * (ch - c) - Y * (sh - s)) := by rw [h1]; ring
    have e2 : B2 - (X * s + Y * c) = r2 + (X * (sh - s) + Y * (ch - c)) := by rw [h2]; ring
    rw [e1, e2]
    apply mink2 _ _ _ _ _ _ hρ (by positivity) hr
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (X * (ch - c) - Y * (sh - s)) ^ 2 + (X * (sh - s) + Y * (ch - c)) ^ 2 =
        (X ^ 2 + Y ^ 2) * ((ch - c) ^ 2 + (sh - s) ^ 2) := by ring
    rw [this, mul_comm (ω ^ 2)]
    exact mul_le_mul_of_nonneg_left hrot (by positivity)
  nlinarith [key]

/-! #### Rotation words against the exact angles -/

/-- Bit-reversal facts behind the sine-table indexing (finite check, m = 8 … 1024). -/
theorem rot_index_table : ∀ lm < 11, 3 ≤ lm → ∀ i < 2 ^ lm / 8,
    Spectrum.twiddleNum (2 ^ lm / 4 + 2 * i) = KeyDomain.bitRev 9 (2 ^ lm / 4 + i) ∧
    KeyDomain.bitRev 9 (2 ^ lm / 2 - 1 - i) + KeyDomain.bitRev 9 (2 ^ lm / 4 + i) = 512 ∧
    Spectrum.twiddleNum (2 ^ lm / 4 + 2 * i + 1) = Spectrum.twiddleNum (2 ^ lm / 4 + 2 * i) + 512 := by
  decide +kernel

theorem rot_index_four : Spectrum.twiddleNum 1 = 256 ∧ KeyDomain.bitRev 9 1 = 256 := by
  decide +kernel

theorem rot_angles (lm : ℕ) (h3 : 3 ≤ lm) (h10 : lm ≤ 10) (i : ℕ) (hi : i < 2 ^ lm / 8) :
    Real.sin (Real.pi * (KeyDomain.bitRev 9 (2 ^ lm / 2 - 1 - i) : ℝ) / 1024) =
        Real.cos (theta (2 ^ lm / 4 + 2 * i)) ∧
      Real.sin (Real.pi * (KeyDomain.bitRev 9 (2 ^ lm / 4 + i) : ℝ) / 1024) =
        Real.sin (theta (2 ^ lm / 4 + 2 * i)) ∧
      Real.cos (theta (2 ^ lm / 4 + 2 * i + 1)) = -Real.sin (theta (2 ^ lm / 4 + 2 * i)) ∧
      Real.sin (theta (2 ^ lm / 4 + 2 * i + 1)) = Real.cos (theta (2 ^ lm / 4 + 2 * i)) := by
  obtain ⟨a, b, c⟩ := rot_index_table lm (by omega) h3 i hi
  have b' : (KeyDomain.bitRev 9 (2 ^ lm / 2 - 1 - i) : ℝ) = 512 - (KeyDomain.bitRev 9 (2 ^ lm / 4 + i) : ℝ) := by
    have := congrArg (fun v : ℕ => (v : ℝ)) b; push_cast at this; linarith
  have ht : theta (2 ^ lm / 4 + 2 * i) = Real.pi * (KeyDomain.bitRev 9 (2 ^ lm / 4 + i) : ℝ) / 1024 := by
    unfold theta; rw [a]
  have ht1 : theta (2 ^ lm / 4 + 2 * i + 1) = theta (2 ^ lm / 4 + 2 * i) + Real.pi / 2 := by
    unfold theta; rw [c]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [b', ht, show Real.pi * (512 - (KeyDomain.bitRev 9 (2 ^ lm / 4 + i) : ℝ)) / 1024 =
      Real.pi / 2 - Real.pi * (KeyDomain.bitRev 9 (2 ^ lm / 4 + i) : ℝ) / 1024 by ring, Real.sin_pi_div_two_sub]
  · rw [ht]
  · rw [ht1, Real.cos_add_pi_div_two]
  · rw [ht1, Real.sin_add_pi_div_two]

theorem sinErr_sq (w : ℕ → ℕ) (j : ℕ) : Cert.Online.sinErr w j ^ 2 =
    ((w j : ℝ) / 2 ^ 64 - Real.sin (Real.pi * (KeyDomain.bitRev 9 j : ℝ) / 1024)) ^ 2 := by
  unfold Cert.Online.sinErr; rw [sq_abs]

/-- The words used for child slot `k` at degree `2^lm ≥ 8`, even `k`. -/
theorem rot_even (S : Walk.Tables) (lm : ℕ) (h3 : 3 ≤ lm) (h10 : lm ≤ 10) (ω : ℝ)
    (hP : ∀ p ∈ Cert.Online.rotPairs lm,
      Real.sqrt (Cert.Online.sinErr S.sine p.1 ^ 2 + Cert.Online.sinErr S.sine p.2 ^ 2) ≤ ω)
    (k : ℕ) (hk : k < 2 ^ lm / 4) (he : k % 2 = 0) :
    ((S.sine (2 ^ lm / 2 - 1 - k / 2) : ℝ) / 2 ^ 64 - Real.cos (theta (2 ^ lm / 4 + k))) ^ 2 +
      ((S.sine (2 ^ lm / 4 + k / 2) : ℝ) / 2 ^ 64 - Real.sin (theta (2 ^ lm / 4 + k))) ^ 2 ≤ ω ^ 2 := by
  have h8 : 2 ^ lm = 8 * (2 ^ lm / 8) := by
    have : 2 ^ lm = 8 * 2 ^ (lm - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
    omega
  have hi : k / 2 < 2 ^ lm / 8 := by omega
  have hmem : (2 ^ lm / 2 - 1 - k / 2, 2 ^ lm / 4 + k / 2) ∈ Cert.Online.rotPairs lm := by
    unfold Cert.Online.rotPairs
    rw [if_neg (by omega)]
    exact List.mem_map.2 ⟨k / 2, List.mem_range.2 hi, rfl⟩
  have h := hP _ hmem
  have hω : 0 ≤ ω := le_trans (Real.sqrt_nonneg _) h
  rw [Real.sqrt_le_left hω, sinErr_sq, sinErr_sq] at h
  obtain ⟨a1, a2, -, -⟩ := rot_angles lm h3 h10 (k / 2) hi
  have hk2 : 2 ^ lm / 4 + k = 2 ^ lm / 4 + 2 * (k / 2) := by omega
  rw [hk2, ← a1, ← a2]
  exact h

/-- Odd `k`: the effective cosine is `−sine(q + k/2)`, the effective sine `sine(2q − 1 − k/2)`. -/
theorem rot_odd (S : Walk.Tables) (lm : ℕ) (h3 : 3 ≤ lm) (h10 : lm ≤ 10) (ω : ℝ)
    (hP : ∀ p ∈ Cert.Online.rotPairs lm,
      Real.sqrt (Cert.Online.sinErr S.sine p.1 ^ 2 + Cert.Online.sinErr S.sine p.2 ^ 2) ≤ ω)
    (k : ℕ) (hk : k < 2 ^ lm / 4) (ho : k % 2 = 1) :
    (-((S.sine (2 ^ lm / 4 + k / 2) : ℝ) / 2 ^ 64) - Real.cos (theta (2 ^ lm / 4 + k))) ^ 2 +
      ((S.sine (2 ^ lm / 2 - 1 - k / 2) : ℝ) / 2 ^ 64 - Real.sin (theta (2 ^ lm / 4 + k))) ^ 2 ≤ ω ^ 2 := by
  have h8 : 2 ^ lm = 8 * (2 ^ lm / 8) := by
    have : 2 ^ lm = 8 * 2 ^ (lm - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
    omega
  have hi : k / 2 < 2 ^ lm / 8 := by omega
  have hmem : (2 ^ lm / 2 - 1 - k / 2, 2 ^ lm / 4 + k / 2) ∈ Cert.Online.rotPairs lm := by
    unfold Cert.Online.rotPairs
    rw [if_neg (by omega)]
    exact List.mem_map.2 ⟨k / 2, List.mem_range.2 hi, rfl⟩
  have h := hP _ hmem
  have hω : 0 ≤ ω := le_trans (Real.sqrt_nonneg _) h
  rw [Real.sqrt_le_left hω, sinErr_sq, sinErr_sq] at h
  obtain ⟨a1, a2, a3, a4⟩ := rot_angles lm h3 h10 (k / 2) hi
  have hk2 : 2 ^ lm / 4 + k = 2 ^ lm / 4 + 2 * (k / 2) + 1 := by omega
  rw [hk2, a3, a4, ← a1, ← a2]
  have e : ∀ x y : ℝ, (-x - -y) ^ 2 = (x - y) ^ 2 := fun x y => by ring
  rw [e]
  linarith

/-- Degree four: the single word `sine 1 ≈ sin(π/4) = cos(π/4)`. -/
theorem rot_four (S : Walk.Tables) (ω : ℝ)
    (hP : ∀ p ∈ Cert.Online.rotPairs 2,
      Real.sqrt (Cert.Online.sinErr S.sine p.1 ^ 2 + Cert.Online.sinErr S.sine p.2 ^ 2) ≤ ω) :
    ((S.sine 1 : ℝ) / 2 ^ 64 - Real.cos (theta 1)) ^ 2 +
      ((S.sine 1 : ℝ) / 2 ^ 64 - Real.sin (theta 1)) ^ 2 ≤ ω ^ 2 := by
  have hmem : ((1 : ℕ), (1 : ℕ)) ∈ Cert.Online.rotPairs 2 := by
    unfold Cert.Online.rotPairs; simp
  have h := hP _ hmem
  have hω : 0 ≤ ω := le_trans (Real.sqrt_nonneg _) h
  rw [Real.sqrt_le_left hω, sinErr_sq] at h
  obtain ⟨a, b⟩ := rot_index_four
  have ht : theta 1 = Real.pi / 4 := by unfold theta; rw [a]; push_cast; ring
  have hs : Real.sin (Real.pi * (KeyDomain.bitRev 9 1 : ℝ) / 1024) = Real.sin (Real.pi / 4) := by
    rw [b]; congr 1 <;> (push_cast; ring)
  rw [hs] at h
  rw [ht, Real.cos_pi_div_four, ← Real.sin_pi_div_four]
  exact h

/-! #### Slot evaluation of the fixed-point split, merge and root product -/

theorem omega_nonneg (S : Walk.Tables) (P : Cert.Online.Params) (lm : ℕ) (hlm : 2 ≤ lm)
    (hP : ∀ p ∈ Cert.Online.rotPairs lm,
      Real.sqrt (Cert.Online.sinErr S.sine p.1 ^ 2 + Cert.Online.sinErr S.sine p.2 ^ 2) ≤ P.omega lm) :
    0 ≤ P.omega lm := by
  by_cases h2 : lm = 2
  · subst h2
    exact le_trans (Real.sqrt_nonneg _) (hP (1, 1) (by unfold Cert.Online.rotPairs; simp))
  · have h8 : 8 ≤ 2 ^ lm := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ lm := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmem : (2 ^ lm / 2 - 1 - 0, 2 ^ lm / 4 + 0) ∈ Cert.Online.rotPairs lm := by
      unfold Cert.Online.rotPairs
      rw [if_neg h2]
      exact List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩
    exact le_trans (Real.sqrt_nonneg _) (hP _ hmem)

/-- Two rounded words combined with signs `±1`, then halved: error at most `u`. -/
theorem half_two (Z A B : ℤ) (a b : ℝ) (σa σb : ℤ) (hσa : σa = 1 ∨ σa = -1) (hσb : σb = 1 ∨ σb = -1)
    (hZ : Z = σa * A + σb * B)
    (hA : ∃ e : ℝ, |e| ≤ 1 / 2 ∧ (A : ℝ) / 2 ^ 64 = a + e / 2 ^ 64)
    (hB : ∃ e : ℝ, |e| ≤ 1 / 2 ∧ (B : ℝ) / 2 ^ 64 = b + e / 2 ^ 64) :
    ∃ r : ℝ, |r| ≤ Cert.Online.uR ∧
      ((Z / 2 : ℤ) : ℝ) / 2 ^ 64 = ((σa : ℝ) * a + (σb : ℝ) * b) / 2 + r := by
  obtain ⟨eA, heA, hA⟩ := hA
  obtain ⟨eB, heB, hB⟩ := hB
  apply half_err Z _ ((σa : ℝ) * eA + (σb : ℝ) * eB)
  · have h1 : |(σa : ℝ)| = 1 := by rcases hσa with rfl | rfl <;> simp
    have h2 : |(σb : ℝ)| = 1 := by rcases hσb with rfl | rfl <;> simp
    calc |(σa : ℝ) * eA + (σb : ℝ) * eB| ≤ |(σa : ℝ) * eA| + |(σb : ℝ) * eB| := abs_add_le _ _
      _ = |eA| + |eB| := by rw [abs_mul, abs_mul, h1, h2, one_mul, one_mul]
      _ ≤ 1 := by linarith
  · rw [hZ]; push_cast
    have eA' : (A : ℝ) = a * 2 ^ 64 + eA := by field_simp at hA; linarith
    have eB' : (B : ℝ) = b * 2 ^ 64 + eB := by field_simp at hB; linarith
    rw [eA', eB']; field_simp; ring

/-- Two rounded words combined with signs, not halved: error at most `u`. -/
theorem sum_two_err (Z A B : ℤ) (a b : ℝ) (σa σb : ℤ) (hσa : σa = 1 ∨ σa = -1) (hσb : σb = 1 ∨ σb = -1)
    (hZ : Z = σa * A + σb * B)
    (hA : ∃ e : ℝ, |e| ≤ 1 / 2 ∧ (A : ℝ) / 2 ^ 64 = a + e / 2 ^ 64)
    (hB : ∃ e : ℝ, |e| ≤ 1 / 2 ∧ (B : ℝ) / 2 ^ 64 = b + e / 2 ^ 64) :
    ∃ r : ℝ, |r| ≤ Cert.Online.uR ∧ (Z : ℝ) / 2 ^ 64 = (σa : ℝ) * a + (σb : ℝ) * b + r := by
  obtain ⟨eA, heA, hA⟩ := hA
  obtain ⟨eB, heB, hB⟩ := hB
  have h1 : |(σa : ℝ)| = 1 := by rcases hσa with rfl | rfl <;> simp
  have h2 : |(σb : ℝ)| = 1 := by rcases hσb with rfl | rfl <;> simp
  refine ⟨((σa : ℝ) * eA + (σb : ℝ) * eB) / 2 ^ 64, ?_, ?_⟩
  · unfold Cert.Online.uR
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc |(σa : ℝ) * eA + (σb : ℝ) * eB| ≤ |(σa : ℝ) * eA| + |(σb : ℝ) * eB| := abs_add_le _ _
      _ = |eA| + |eB| := by rw [abs_mul, abs_mul, h1, h2, one_mul, one_mul]
      _ ≤ 1 := by linarith
  · rw [hZ]; push_cast
    have eA' : (A : ℝ) = a * 2 ^ 64 + eA := by field_simp at hA; linarith
    have eB' : (B : ℝ) = b * 2 ^ 64 + eB := by field_simp at hB; linarith
    rw [eA', eB']; field_simp; ring

/-- `rmul` with the real product written as `(a/2^64)(b/2^64)`. -/
theorem rmul_rep (a b : ℤ) (x y : ℝ) (hx : (a : ℝ) / 2 ^ 64 = x) (hy : (b : ℝ) / 2 ^ 64 = y) :
    ∃ e : ℝ, |e| ≤ 1 / 2 ∧ ((rmul a b : ℤ) : ℝ) / 2 ^ 64 = x * y + e / 2 ^ 64 := by
  obtain ⟨e, he, h⟩ := rmul_real a b
  exact ⟨e, he, by rw [h, hx, hy]⟩

theorem sq_le_of_abs {r B : ℝ} (h : |r| ≤ B) : r ^ 2 ≤ B ^ 2 := by
  have := abs_le.1 h
  nlinarith [abs_nonneg r]

theorem fxSplit_at (S : Walk.Tables) (q k : ℕ) (hk : k < q) (t : WalkPoly ℤ) :
    (fxSplit S (4 * q) t).1 k = (fxSplitSlot S (4 * q) t k).1.1 ∧
      (fxSplit S (4 * q) t).1 (q + k) = (fxSplitSlot S (4 * q) t k).1.2.1 ∧
      (fxSplit S (4 * q) t).2 k = (fxSplitSlot S (4 * q) t k).1.2.2.1 ∧
      (fxSplit S (4 * q) t).2 (q + k) = (fxSplitSlot S (4 * q) t k).1.2.2.2 := by
  have e1 : 4 * q / 4 = q := by omega
  have a : k < q := hk
  have b : ¬ (q + k < q) := by omega
  have c : q + k - q = k := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [fxSplit, e1, a, b, c, ↓reduceIte]

theorem fxSplitSlot_even_vals (S : Walk.Tables) (m : ℕ) (t : WalkPoly ℤ) (k : ℕ) :
    (fxSplitSlot S m t k).1.1 = (t (2 * k) + t (2 * k + 1)) / 2 ∧
      (fxSplitSlot S m t k).1.2.1 = (t (m / 2 + 2 * k) + t (m / 2 + 2 * k + 1)) / 2 := by
  simp only [fxSplitSlot]
  split_ifs <;> exact ⟨rfl, rfl⟩

theorem fxSplitSlot_four (S : Walk.Tables) (m : ℕ) (t : WalkPoly ℤ) (k : ℕ) (h2 : m / 2 = 2) :
    (fxSplitSlot S m t k).1.2.2.1 =
        (rmul (t (2 * k) - t (2 * k + 1)) (S.sine 1) +
          rmul (t (m / 2 + 2 * k) - t (m / 2 + 2 * k + 1)) (S.sine 1)) / 2 ∧
      (fxSplitSlot S m t k).1.2.2.2 =
        (rmul (t (m / 2 + 2 * k) - t (m / 2 + 2 * k + 1)) (S.sine 1) -
          rmul (t (2 * k) - t (2 * k + 1)) (S.sine 1)) / 2 := by
  simp only [fxSplitSlot]
  rw [if_pos h2]
  exact ⟨rfl, rfl⟩

theorem fxSplitSlot_even (S : Walk.Tables) (m : ℕ) (t : WalkPoly ℤ) (k : ℕ) (h2 : ¬ m / 2 = 2)
    (he : k % 2 = 0) :
    (fxSplitSlot S m t k).1.2.2.1 =
        (rmul (t (2 * k) - t (2 * k + 1)) (S.sine (m / 2 - 1 - (k - k % 2) / 2)) +
          rmul (t (m / 2 + 2 * k) - t (m / 2 + 2 * k + 1)) (S.sine (m / 4 + (k - k % 2) / 2))) / 2 ∧
      (fxSplitSlot S m t k).1.2.2.2 =
        (rmul (t (m / 2 + 2 * k) - t (m / 2 + 2 * k + 1)) (S.sine (m / 2 - 1 - (k - k % 2) / 2)) -
          rmul (t (2 * k) - t (2 * k + 1)) (S.sine (m / 4 + (k - k % 2) / 2))) / 2 := by
  simp only [fxSplitSlot]
  rw [if_neg h2, if_pos he]
  exact ⟨rfl, rfl⟩

theorem fxSplitSlot_odd (S : Walk.Tables) (m : ℕ) (t : WalkPoly ℤ) (k : ℕ) (h2 : ¬ m / 2 = 2)
    (ho : ¬ k % 2 = 0) :
    (fxSplitSlot S m t k).1.2.2.1 =
        (rmul (t (m / 2 + 2 * k) - t (m / 2 + 2 * k + 1)) (S.sine (m / 2 - 1 - (k - k % 2) / 2)) -
          rmul (t (2 * k) - t (2 * k + 1)) (S.sine (m / 4 + (k - k % 2) / 2))) / 2 ∧
      (fxSplitSlot S m t k).1.2.2.2 =
        -(rmul (t (2 * k) - t (2 * k + 1)) (S.sine (m / 2 - 1 - (k - k % 2) / 2)) +
          rmul (t (m / 2 + 2 * k) - t (m / 2 + 2 * k + 1)) (S.sine (m / 4 + (k - k % 2) / 2))) / 2 := by
  simp only [fxSplitSlot]
  rw [if_neg h2, if_neg ho]
  exact ⟨rfl, rfl⟩

theorem fxMerge_at (S : Walk.Tables) (q k : ℕ) (hk : k < q) (f0 f1 : WalkPoly ℤ) :
    fxMerge S (4 * q) f0 f1 (2 * k) = (fxMergeSlot S (4 * q) f0 f1 k).1.1 ∧
      fxMerge S (4 * q) f0 f1 (2 * k + 1) = (fxMergeSlot S (4 * q) f0 f1 k).1.2.1 ∧
      fxMerge S (4 * q) f0 f1 (2 * q + 2 * k) = (fxMergeSlot S (4 * q) f0 f1 k).1.2.2.1 ∧
      fxMerge S (4 * q) f0 f1 (2 * q + 2 * k + 1) = (fxMergeSlot S (4 * q) f0 f1 k).1.2.2.2 := by
  have e1 : 4 * q / 2 = 2 * q := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [fxMerge, e1]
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

theorem fxMergeSlot_four (S : Walk.Tables) (m : ℕ) (f0 f1 : WalkPoly ℤ) (k : ℕ) (h2 : m / 2 = 2) :
    (fxMergeSlot S m f0 f1 k).1 =
      (f0 k + rmul (f1 k - f1 (m / 4 + k)) (S.sine 1), f0 k - rmul (f1 k - f1 (m / 4 + k)) (S.sine 1),
        f0 (m / 4 + k) + rmul (f1 k + f1 (m / 4 + k)) (S.sine 1),
        f0 (m / 4 + k) - rmul (f1 k + f1 (m / 4 + k)) (S.sine 1)) := by
  simp only [fxMergeSlot]
  rw [if_pos h2]

theorem fxMergeSlot_even (S : Walk.Tables) (m : ℕ) (f0 f1 : WalkPoly ℤ) (k : ℕ) (h2 : ¬ m / 2 = 2)
    (he : k % 2 = 0) :
    (fxMergeSlot S m f0 f1 k).1 =
      (f0 k + (rmul (f1 k) (S.sine (m / 2 - 1 - (k - k % 2) / 2)) - rmul (f1 (m / 4 + k)) (S.sine (m / 4 + (k - k % 2) / 2))),
       f0 k - (rmul (f1 k) (S.sine (m / 2 - 1 - (k - k % 2) / 2)) - rmul (f1 (m / 4 + k)) (S.sine (m / 4 + (k - k % 2) / 2))),
       f0 (m / 4 + k) + (rmul (f1 k) (S.sine (m / 4 + (k - k % 2) / 2)) + rmul (f1 (m / 4 + k)) (S.sine (m / 2 - 1 - (k - k % 2) / 2))),
       f0 (m / 4 + k) - (rmul (f1 k) (S.sine (m / 4 + (k - k % 2) / 2)) + rmul (f1 (m / 4 + k)) (S.sine (m / 2 - 1 - (k - k % 2) / 2)))) := by
  simp only [fxMergeSlot]
  rw [if_neg h2, if_pos he]

theorem fxMergeSlot_odd (S : Walk.Tables) (m : ℕ) (f0 f1 : WalkPoly ℤ) (k : ℕ) (h2 : ¬ m / 2 = 2)
    (ho : ¬ k % 2 = 0) :
    (fxMergeSlot S m f0 f1 k).1 =
      (f0 k - (rmul (f1 k) (S.sine (m / 4 + (k - k % 2) / 2)) + rmul (f1 (m / 4 + k)) (S.sine (m / 2 - 1 - (k - k % 2) / 2))),
       f0 k + (rmul (f1 k) (S.sine (m / 4 + (k - k % 2) / 2)) + rmul (f1 (m / 4 + k)) (S.sine (m / 2 - 1 - (k - k % 2) / 2))),
       f0 (m / 4 + k) + (rmul (f1 k) (S.sine (m / 2 - 1 - (k - k % 2) / 2)) - rmul (f1 (m / 4 + k)) (S.sine (m / 4 + (k - k % 2) / 2))),
       f0 (m / 4 + k) - (rmul (f1 k) (S.sine (m / 2 - 1 - (k - k % 2) / 2)) - rmul (f1 (m / 4 + k)) (S.sine (m / 4 + (k - k % 2) / 2)))) := by
  simp only [fxMergeSlot]
  rw [if_neg h2, if_neg ho]

/-! #### Node means of the ideal tree and the stored multiplier norm `ℓ_m` -/

-- adapted from `sg_amhm` … `sg_node_means` of `Math/StoredTreeGain.lean`
-- (renamed `ea_*`)
theorem ea_amhm (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (12289 : ℝ) ^ 2 / Sensitivity.arith x y ≤ ((12289 : ℝ) ^ 2 / x + (12289 : ℝ) ^ 2 / y) / 2 := by
  unfold Sensitivity.arith
  have hxy : 0 < x + y := by linarith
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (x + y) / 2)]
  have e : ((12289 : ℝ) ^ 2 / x + (12289 : ℝ) ^ 2 / y) / 2 * ((x + y) / 2) =
      (12289 : ℝ) ^ 2 * ((x + y) ^ 2 / (4 * x * y)) := by field_simp; ring
  rw [e]
  have h4 : 1 ≤ (x + y) ^ 2 / (4 * x * y) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (x - y)]
  nlinarith

theorem ea_harm_recip (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (12289 : ℝ) ^ 2 / Sensitivity.harm x y = ((12289 : ℝ) ^ 2 / x + (12289 : ℝ) ^ 2 / y) / 2 := by
  unfold Sensitivity.harm
  field_simp
  ring

theorem ea_harm_le_arith (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Sensitivity.harm x y ≤ Sensitivity.arith x y := by
  unfold Sensitivity.harm Sensitivity.arith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (x - y)]

theorem ea_arith_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < Sensitivity.arith x y := by
  unfold Sensitivity.arith; positivity

theorem ea_harm_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < Sensitivity.harm x y := by
  unfold Sensitivity.harm; positivity

theorem ea_child_eq (a : ℕ → ℝ) (L d b r j : ℕ) (hd : d < L) (hr : r < 2) (hj : j < 2 ^ (L - (d + 1))) :
    Math.idealLevel a (2 ^ L) (d + 1) ((2 * b + r) * 2 ^ (L - (d + 1)) + j) =
      if r = 0 then
        Sensitivity.arith (Math.idealLevel a (2 ^ L) d (b * 2 ^ (L - d) + 2 * j))
          (Math.idealLevel a (2 ^ L) d (b * 2 ^ (L - d) + 2 * j + 1))
      else
        Sensitivity.harm (Math.idealLevel a (2 ^ L) d (b * 2 ^ (L - d) + 2 * j))
          (Math.idealLevel a (2 ^ L) d (b * 2 ^ (L - d) + 2 * j + 1)) := by
  set w := 2 ^ (L - (d + 1)) with hw
  have hw0 : 0 < w := by positivity
  have hwd : 2 ^ L / 2 ^ (d + 1) = w := Nat.pow_div (by omega) (by norm_num)
  have h2w : 2 ^ (L - d) = 2 * w := by
    rw [hw, ← pow_succ']; congr 1; omega
  have hx : b * 2 ^ (L - d) + 2 * j = 2 * (b * w + j) := by rw [h2w]; ring
  rw [hx]
  interval_cases r
  · simp only [if_true]
    rw [show (2 * b + 0) * w + j = b * (2 * w) + j by ring,
      Sensitivity.lv_succ_arith a (2 ^ L) d b j w hwd hw0 hj]
    rfl
  · simp only [one_ne_zero, if_false]
    rw [show (2 * b + 1) * w + j = b * (2 * w) + (w + j) by ring,
      Sensitivity.lv_succ_harm a (2 ^ L) d b j w hwd hw0 hj]
    rfl

theorem ea_node_means (a : ℕ → ℝ) (L : ℕ) (hR : Sensitivity.RootMeans a L) (d : ℕ) (hd : d ≤ L) :
    ∀ p < 2 ^ d,
      (∀ j < 2 ^ (L - d), 0 < Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + j)) ∧
      ∑ j ∈ Finset.range (2 ^ (L - d)), Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + j) ≤
        (2 : ℝ) ^ (L - d) * 16823 ∧
      ∑ j ∈ Finset.range (2 ^ (L - d)), (12289 : ℝ) ^ 2 / Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + j) ≤
        (2 : ℝ) ^ (L - d) * 16823 := by
  induction d with
  | zero =>
    intro p hp
    have hp0 : p = 0 := by simpa using hp
    subst hp0
    simp only [zero_mul, zero_add, Nat.sub_zero]
    refine ⟨fun j hj => hR.pos j hj, ?_, ?_⟩
    · simpa [Math.idealLevel] using hR.mean
    · simpa [Math.idealLevel] using hR.recip_mean
  | succ d ih =>
    intro p hp
    have hdL : d < L := by omega
    obtain ⟨hpos, hsum, hrec⟩ := ih (by omega) (p / 2) (by rw [pow_succ] at hp; omega)
    set w := 2 ^ (L - (d + 1)) with hw
    have h2w : 2 ^ (L - d) = 2 * w := by rw [hw, ← pow_succ']; congr 1; omega
    have h2wR : (2 : ℝ) ^ (L - d) = 2 * (2 : ℝ) ^ (L - (d + 1)) := by
      rw [← pow_succ']; congr 1; omega
    set b := p / 2
    have hpb : p = 2 * b + p % 2 := by omega
    have hr : p % 2 < 2 := Nat.mod_lt _ (by norm_num)
    set x : ℕ → ℝ := fun j => Math.idealLevel a (2 ^ L) d (b * 2 ^ (L - d) + 2 * j)
    set y : ℕ → ℝ := fun j => Math.idealLevel a (2 ^ L) d (b * 2 ^ (L - d) + 2 * j + 1)
    have hxp : ∀ j < w, 0 < x j := by
      intro j hj
      have := hpos (2 * j) (by rw [h2w]; omega)
      exact this
    have hyp : ∀ j < w, 0 < y j := by
      intro j hj
      have := hpos (2 * j + 1) (by rw [h2w]; omega)
      simp only [x, y] at this ⊢
      rw [show b * 2 ^ (L - d) + 2 * j + 1 = b * 2 ^ (L - d) + (2 * j + 1) by ring]
      exact this
    have hentry : ∀ j < w, Math.idealLevel a (2 ^ L) (d + 1) (p * w + j) =
        if p % 2 = 0 then Sensitivity.arith (x j) (y j) else Sensitivity.harm (x j) (y j) := by
      intro j hj
      have := ea_child_eq a L d b (p % 2) j hdL hr hj
      rw [← hpb] at this
      exact this
    have hpair : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.range (2 ^ (L - d)), g (b * 2 ^ (L - d) + i) =
        ∑ j ∈ Finset.range w, (g (b * 2 ^ (L - d) + 2 * j) + g (b * 2 ^ (L - d) + 2 * j + 1)) := by
      intro g
      rw [h2w, Sensitivity.sum_pairs (fun i => g (b * (2 * w) + i)) w]
      apply Finset.sum_congr rfl; intro j _; simp only [add_assoc]
    have hxy : ∑ j ∈ Finset.range w, (x j + y j) ≤ 2 * (2 : ℝ) ^ (L - (d + 1)) * 16823 := by
      have := hpair (fun i => Math.idealLevel a (2 ^ L) d i)
      rw [← h2wR, ← this]; exact hsum
    have hrxy : ∑ j ∈ Finset.range w, ((12289 : ℝ) ^ 2 / x j + (12289 : ℝ) ^ 2 / y j) ≤
        2 * (2 : ℝ) ^ (L - (d + 1)) * 16823 := by
      have := hpair (fun i => (12289 : ℝ) ^ 2 / Math.idealLevel a (2 ^ L) d i)
      rw [← h2wR, ← this]; exact hrec
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rw [hentry j hj]
      split_ifs
      · exact ea_arith_pos _ _ (hxp j hj) (hyp j hj)
      · exact ea_harm_pos _ _ (hxp j hj) (hyp j hj)
    · rw [Finset.sum_congr rfl (fun j hj => hentry j (Finset.mem_range.1 hj))]
      have hA : ∑ j ∈ Finset.range w, Sensitivity.arith (x j) (y j) ≤ (2 : ℝ) ^ (L - (d + 1)) * 16823 := by
        unfold Sensitivity.arith
        rw [← Finset.sum_div]; linarith
      split_ifs
      · exact hA
      · refine le_trans (Finset.sum_le_sum fun j hj => ?_) hA
        exact ea_harm_le_arith _ _ (hxp j (Finset.mem_range.1 hj)) (hyp j (Finset.mem_range.1 hj))
    · rw [Finset.sum_congr rfl (fun j hj => by rw [hentry j (Finset.mem_range.1 hj)])]
      have hH : ∑ j ∈ Finset.range w, (12289 : ℝ) ^ 2 / Sensitivity.harm (x j) (y j) ≤
          (2 : ℝ) ^ (L - (d + 1)) * 16823 := by
        rw [Finset.sum_congr rfl (fun j hj => ea_harm_recip _ _ (hxp j (Finset.mem_range.1 hj))
          (hyp j (Finset.mem_range.1 hj))), ← Finset.sum_div]
        linarith
      split_ifs
      · refine le_trans (Finset.sum_le_sum fun j hj => ?_) hH
        rw [ea_harm_recip _ _ (hxp j (Finset.mem_range.1 hj)) (hyp j (Finset.mem_range.1 hj))]
        exact ea_amhm _ _ (hxp j (Finset.mem_range.1 hj)) (hyp j (Finset.mem_range.1 hj))
      · exact hH

/-- eq. `eq:on-pair` at a node with `W` entries: `√(A/H) ≤ 1 + W t/2` for every pair of the node. -/
theorem ea_pair_ratio (a : ℕ → ℝ) (L : ℕ) (hR : Sensitivity.RootMeans a L) (d : ℕ) (hd : d ≤ L)
    (p : ℕ) (hp : p < 2 ^ d) (j : ℕ) (hj : 2 * j + 1 < 2 ^ (L - d)) :
    0 < Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + 2 * j) ∧
    0 < Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + 2 * j + 1) ∧
    Real.sqrt (Sensitivity.ratioAH (Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + 2 * j))
      (Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + 2 * j + 1))) ≤
      1 + (2 : ℝ) ^ (L - d) * Sensitivity.tEx / 2 := by
  obtain ⟨hpos, hsum, hrec⟩ := ea_node_means a L hR d hd p hp
  set W := 2 ^ (L - d)
  set e : ℕ → ℝ := fun i => Math.idealLevel a (2 ^ L) d (p * W + i)
  have hx := hpos (2 * j) (by omega)
  have hy := hpos (2 * j + 1) hj
  refine ⟨hx, hy, ?_⟩
  refine le_trans (Sensitivity.pair_sqrt_ratio hx hy) ?_
  have hphi : ∑ i ∈ Finset.range W, Sensitivity.phi (e i) ≤ 2 * (2 : ℝ) ^ (L - d) * Sensitivity.tEx := by
    unfold Sensitivity.phi Sensitivity.tEx
    have e1 : ∑ i ∈ Finset.range W, (e i / 12289 + 12289 / e i - 2) =
        (∑ i ∈ Finset.range W, e i) / 12289 +
          (∑ i ∈ Finset.range W, (12289 : ℝ) ^ 2 / e i) / 12289 - 2 * (2 : ℝ) ^ (L - d) := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro i hi
        have := hpos i (Finset.mem_range.1 hi)
        field_simp
      · simp [W, mul_comm]
    rw [e1]
    have h2 : (0 : ℝ) < 12289 := by norm_num
    have a1 := div_le_div_of_nonneg_right hsum h2.le
    have a2 := div_le_div_of_nonneg_right hrec h2.le
    have : (2 : ℝ) ^ (L - d) * 16823 / 12289 + (2 : ℝ) ^ (L - d) * 16823 / 12289 - 2 * 2 ^ (L - d) =
        2 * (2 : ℝ) ^ (L - d) * (16823 / 12289 - 1) := by ring
    linarith
  have hsub : Sensitivity.phi (e (2 * j)) + Sensitivity.phi (e (2 * j + 1)) ≤
      ∑ i ∈ Finset.range W, Sensitivity.phi (e i) := by
    have hs : ({2 * j, 2 * j + 1} : Finset ℕ) ⊆ Finset.range W := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]; omega
    have := Finset.sum_le_sum_of_subset_of_nonneg hs (fun i hi _ =>
      Sensitivity.phi_nonneg (hpos i (Finset.mem_range.1 hi)))
    rw [Finset.sum_pair (by omega)] at this
    exact this
  have : (2 * (2 : ℝ) ^ (L - d) * Sensitivity.tEx) / 4 = (2 : ℝ) ^ (L - d) * Sensitivity.tEx / 2 := by ring
  have hsub' : Sensitivity.phi (Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + 2 * j)) +
      Sensitivity.phi (Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + 2 * j + 1)) ≤
      ∑ i ∈ Finset.range W, Sensitivity.phi (e i) := by
    have e2 : p * 2 ^ (L - d) + 2 * j + 1 = p * W + (2 * j + 1) := by simp only [W]; ring
    rw [e2]; exact hsub
  linarith

/-- The ideal multiplier of an `a`-tree node with `m = n/2^d` coordinates has
`|r ζ|² ≤ 1 − 4/(2 + (m/2)(s − 1))²`. -/
theorem idealMult_sq_le {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (d p i : ℕ) (hd : d < Walk.leafLevel n) (hp : p < 2 ^ d) (hi : i < n / 2 ^ d / 4) :
    (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).1 ^ 2 +
      (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).2 ^ 2 ≤
      1 - 4 / (2 + ((n / 2 ^ d / 2 : ℕ) : ℝ) * (Cert.Online.sR - 1)) ^ 2 := by
  obtain ⟨L, hn2, hlog, -, -, -, hnL, -, -, hR, -⟩ := MultiplierError.me_setup hS
  have hdL : d < L := by unfold Walk.leafLevel at hd; omega
  have hW : n / 2 ^ d / 2 = 2 ^ (L - d) := by
    rw [hnL, Nat.pow_div (by omega) (by norm_num), show L + 1 - d = (L - d) + 1 by omega, pow_succ]
    simp
  have hw : n / 2 ^ d / 4 = 2 ^ (L - d) / 2 := by
    rw [show n / 2 ^ d / 4 = n / 2 ^ d / 2 / 2 by omega, hW]
  have hW2 : 2 ^ (L - d) = 2 * (2 ^ (L - d) / 2) := by
    have : 2 ^ (L - d) = 2 * 2 ^ (L - d - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hidx : 2 * p * (n / 2 ^ d / 4) + 2 * i = p * 2 ^ (L - d) + 2 * i := by
    rw [hw]; nth_rewrite 2 [hW2]; ring
  have hj : 2 * i + 1 < 2 ^ (L - d) := by rw [hw] at hi; omega
  obtain ⟨hx, hy, hr⟩ := ea_pair_ratio (Math.Spectrum.slotDiag f g) L hR d hdL.le p hp i hj
  unfold Walk.idealMult Math.Walk.idealTreeOf
  simp only
  rw [hn2, hidx]
  set x := Math.idealLevel (Math.Spectrum.slotDiag f g) (2 ^ L) d (p * 2 ^ (L - d) + 2 * i)
  set y := Math.idealLevel (Math.Spectrum.slotDiag f g) (2 ^ L) d (p * 2 ^ (L - d) + 2 * i + 1)
  have hcs := Real.sin_sq_add_cos_sq (theta (n / 2 ^ d / 4 + i))
  have e1 : ((x - y) / (x + y) * Real.cos (theta (n / 2 ^ d / 4 + i))) ^ 2 +
      ((x - y) / (x + y) * Real.sin (theta (n / 2 ^ d / 4 + i))) ^ 2 = ((x - y) / (x + y)) ^ 2 := by
    linear_combination ((x - y) / (x + y)) ^ 2 * hcs
  rw [e1, hW]
  have ht : Cert.Online.sR - 1 = Sensitivity.tEx := by unfold Cert.Online.sR Sensitivity.tEx; ring
  rw [ht]
  push_cast
  set c : ℝ := 1 + (2 : ℝ) ^ (L - d) * Sensitivity.tEx / 2 with hc
  have htE : 0 ≤ Sensitivity.tEx := by unfold Sensitivity.tEx; norm_num
  have hc1 : 1 ≤ c := by simp only [hc]; have : 0 ≤ (2 : ℝ) ^ (L - d) * Sensitivity.tEx := by positivity
                         linarith
  have hra : Sensitivity.ratioAH x y = (x + y) ^ 2 / (4 * x * y) := by
    unfold Sensitivity.ratioAH Sensitivity.arith Sensitivity.harm; field_simp; ring
  have hR0 : 0 ≤ Sensitivity.ratioAH x y := by rw [hra]; positivity
  have hrc : Sensitivity.ratioAH x y ≤ c ^ 2 := by
    rw [← Real.sqrt_le_left (by linarith)]; exact hr
  have hden : 2 + (2 : ℝ) ^ (L - d) * Sensitivity.tEx = 2 * c := by simp only [hc]; ring
  rw [hden]
  have hxy : 0 < x + y := by linarith
  have key : ((x - y) / (x + y)) ^ 2 = 1 - 1 / Sensitivity.ratioAH x y := by
    rw [hra]; field_simp; ring
  rw [key]
  have hpos : 0 < Sensitivity.ratioAH x y := by rw [hra]; positivity
  have : 1 / c ^ 2 ≤ 1 / Sensitivity.ratioAH x y := one_div_le_one_div_of_le hpos hrc
  have e3 : 4 / (2 * c) ^ 2 = 1 / c ^ 2 := by field_simp; ring
  rw [e3]
  linarith

/-- Norm triangle in `ℝ²`. -/
theorem norm2_triangle (a1 a2 b1 b2 : ℝ) :
    Real.sqrt (a1 ^ 2 + a2 ^ 2) ≤ Real.sqrt (b1 ^ 2 + b2 ^ 2) + Real.sqrt ((a1 - b1) ^ 2 + (a2 - b2) ^ 2) := by
  have h := mink2 b1 b2 (a1 - b1) (a2 - b2) (Real.sqrt (b1 ^ 2 + b2 ^ 2))
    (Real.sqrt ((a1 - b1) ^ 2 + (a2 - b2) ^ 2)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by positivity)]) (by rw [Real.sq_sqrt (by positivity)])
  rw [Real.sqrt_le_left (by positivity)]
  convert h using 2 <;> ring

/-- The stored multiplier of every internal node is bounded by `ℓ_m`. -/
theorem storedMult_sq_le {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (P : Cert.Online.Params)
    (hP : ParamsValid S t f g F G P)
    (d p i : ℕ) (hd : d < Walk.leafLevel n) (hp : p < 2 ^ d) (hi : i < n / 2 ^ d / 4) :
    (Walk.storedMult S t (n / 2 ^ d) d p i).1 ^ 2 + (Walk.storedMult S t (n / 2 ^ d) d p i).2 ^ 2 ≤
      P.ell (n / 2 ^ d) ^ 2 := by
  have hI := idealMult_sq_le hS d p i hd hp hi
  have hE := hP.eStar d p i hd hp hi
  obtain ⟨-, -, -, -, hE0, -⟩ := hP.small
  have hT := norm2_triangle (Walk.storedMult S t (n / 2 ^ d) d p i).1 (Walk.storedMult S t (n / 2 ^ d) d p i).2
    (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).1
    (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).2
  have hIs : Real.sqrt ((Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).1 ^ 2 +
      (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).2 ^ 2) ≤
      Real.sqrt (1 - 4 / (2 + ((n / 2 ^ d / 2 : ℕ) : ℝ) * (Cert.Online.sR - 1)) ^ 2) := Real.sqrt_le_sqrt hI
  have hle : Real.sqrt ((Walk.storedMult S t (n / 2 ^ d) d p i).1 ^ 2 +
      (Walk.storedMult S t (n / 2 ^ d) d p i).2 ^ 2) ≤ P.ell (n / 2 ^ d) := by
    unfold Cert.Online.Params.ell; linarith
  have hl0 : 0 ≤ P.ell (n / 2 ^ d) := le_trans (Real.sqrt_nonneg _) hle
  rwa [Real.sqrt_le_left hl0] at hle

theorem rmul_real' (a b : ℤ) : ∃ e : ℝ, |e| ≤ 1 / 2 ∧ ((rmul a b : ℤ) : ℝ) = (a : ℝ) * b / 2 ^ 64 + e := by
  obtain ⟨e, he, h⟩ := rmul_real a b
  exact ⟨e, he, by field_simp at h; linarith⟩

theorem rmul_neg_one (a : ℤ) : rmul a (-2 ^ 64) = -a := by
  unfold rmul
  rw [show a * -2 ^ 64 + 2 ^ 63 = 2 ^ 63 + (-a) * 2 ^ 64 by ring, Int.add_mul_ediv_right _ _ (by norm_num)]
  norm_num

/-- Rounding of one corrected slot: `(a_i + b_i)/2^64` with `|a_i| ≤ c/2`, `|b_i| ≤ 1/2`. -/
theorem corr_err (a1 a2 b1 b2 c : ℝ) (hc : 0 ≤ c) (h1 : |a1| ≤ c / 2) (h2 : |a2| ≤ c / 2)
    (h3 : |b1| ≤ 1 / 2) (h4 : |b2| ≤ 1 / 2) :
    ((a1 + b1) / 2 ^ 64) ^ 2 + ((a2 + b2) / 2 ^ 64) ^ 2 ≤ (Cert.Online.tauR * (1 + c)) ^ 2 := by
  have g1 : |a1 + b1| ≤ (1 + c) / 2 := le_trans (abs_add_le _ _) (by linarith)
  have g2 : |a2 + b2| ≤ (1 + c) / 2 := le_trans (abs_add_le _ _) (by linarith)
  have s1 := sq_le_of_abs g1
  have s2 := sq_le_of_abs g2
  rw [mul_pow, tauR_sq, div_pow, div_pow]
  unfold Cert.Online.uR
  rw [div_pow, one_pow, ← add_div, div_le_iff₀ (by positivity)]
  have : (1 : ℝ) / (2 ^ 64) ^ 2 / 2 * (1 + c) ^ 2 * (2 ^ 64) ^ 2 = (1 + c) ^ 2 / 2 := by
    field_simp
  rw [this]
  nlinarith

/-- `‖w · x‖ ≤ ℓ ‖x‖` slotwise. -/
theorem wnormR_le_mul_of_slots (q : ℕ) (hq : 0 < q) (x y : WalkPoly ℝ) (l : ℝ) (hl : 0 ≤ l)
    (h : ∀ k < q, y k ^ 2 + y (q + k) ^ 2 ≤ l ^ 2 * (x k ^ 2 + x (q + k) ^ 2)) :
    wnormR (2 * q) y ≤ l * wnormR (2 * q) x := by
  unfold wnormR
  rw [sum_two, sum_two, ← Real.sqrt_sq hl, ← Real.sqrt_mul (sq_nonneg l)]
  apply Real.sqrt_le_sqrt
  have hs : ∑ k ∈ Finset.range q, (y k ^ 2 + y (q + k) ^ 2) ≤
      l ^ 2 * ∑ k ∈ Finset.range q, (x k ^ 2 + x (q + k) ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk => h k (Finset.mem_range.1 hk)
  have h2 : (0 : ℝ) ≤ 2 / ((2 * q : ℕ) : ℝ) := by positivity
  calc 2 / ((2 * q : ℕ) : ℝ) * ∑ k ∈ Finset.range q, (y k ^ 2 + y (q + k) ^ 2)
      ≤ 2 / ((2 * q : ℕ) : ℝ) * (l ^ 2 * ∑ k ∈ Finset.range q, (x k ^ 2 + x (q + k) ^ 2)) :=
        mul_le_mul_of_nonneg_left hs h2
    _ = l ^ 2 * (2 / ((2 * q : ℕ) : ℝ) * ∑ k ∈ Finset.range q, (x k ^ 2 + x (q + k) ^ 2)) := by ring

theorem fxCorrect_at (S : Walk.Tables) (t : ExpandedKey) (q d p k : ℕ) (hk : k < q) (r : WalkPoly ℤ) :
    fxCorrect S t (4 * q) d p r k = (fxCorrectSlot S t (4 * q) d p r k).1.1 ∧
      fxCorrect S t (4 * q) d p r (q + k) = (fxCorrectSlot S t (4 * q) d p r k).1.2 := by
  have e1 : 4 * q / 4 = q := by omega
  have b : ¬ (q + k < q) := by omega
  have c : q + k - q = k := by omega
  constructor <;> simp only [fxCorrect, e1, hk, b, c, ↓reduceIte]

theorem slotMul_at {R : Type} [Ring R] (q k : ℕ) (hk : k < q) (w : ℕ → R × R) (r : WalkPoly R) :
    slotMul (4 * q) w r k = (cmul (r k) (r (q + k)) (w k).1 (w k).2).1 ∧
      slotMul (4 * q) w r (q + k) = (cmul (r k) (r (q + k)) (w k).1 (w k).2).2 := by
  have e1 : 4 * q / 4 = q := by omega
  have b : ¬ (q + k < q) := by omega
  have c : q + k - q = k := by omega
  constructor <;> simp only [slotMul, e1, hk, b, c, ↓reduceIte]

/-! ### 2. eq. `eq:on-primitive` for `fxArith` -/

/-- Split (`m = 2^lm ≥ 4` coordinates): the even child is within `s_L = τ`, the odd child within
`s_R(T) = ω_m T + 2τ` of the exact split, `T = ‖t‖_m`. -/
theorem fxSplit_error (S : Walk.Tables) (P : Cert.Online.Params) (lm : ℕ) (hlm : 2 ≤ lm) (hlm' : lm ≤ 10)
    (hP : ∀ p ∈ Cert.Online.rotPairs lm,
      Real.sqrt (Cert.Online.sinErr S.sine p.1 ^ 2 + Cert.Online.sinErr S.sine p.2 ^ 2) ≤ P.omega lm)
    (t : WalkPoly ℤ) :
    wdist (2 ^ lm / 2) (fxSplit S (2 ^ lm) t).1 (exSplit (2 ^ lm) (toR t)).1 ≤ Cert.Online.tauR ∧
      wdist (2 ^ lm / 2) (fxSplit S (2 ^ lm) t).2 (exSplit (2 ^ lm) (toR t)).2 ≤
        P.omega lm * wnorm (2 ^ lm) t + 2 * Cert.Online.tauR := by
  have h4 : 4 ≤ 2 ^ lm := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ lm := Nat.pow_le_pow_right (by norm_num) hlm
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ lm = 4 * q := ⟨2 ^ lm / 4, four_mul_div h4 ⟨lm, rfl⟩⟩
  have hq0 : 0 < q := by omega
  have hω := omega_nonneg S P lm hlm hP
  have e2 : 4 * q / 2 = 2 * q := by omega
  have e4 : 4 * q / 4 = q := by omega
  rw [hq, e2]
  unfold wdist wnorm
  constructor
  · apply wnormR_le_of_slots q hq0 _ _ tauR_nonneg
    intro k hk
    obtain ⟨a, b, -, -⟩ := fxSplit_at S q k hk t
    obtain ⟨c, d, -, -⟩ := exSplit_at q k hk (toR t)
    obtain ⟨v1, v2⟩ := fxSplitSlot_even_vals S (4 * q) t k
    simp only [toR] at c d ⊢
    rw [a, b, c, d, v1, v2]
    simp only [exSplitSlot, e2, toR]
    obtain ⟨h1, h10, h11, g1⟩ := half_real (t (2 * k) + t (2 * k + 1))
    obtain ⟨h2, h20, h21, g2⟩ := half_real (t (2 * q + 2 * k) + t (2 * q + 2 * k + 1))
    rw [g1, g2, tauR_sq]
    unfold Cert.Online.uR
    push_cast
    have key : ∀ A B h : ℝ, (((A + B) / 2 - h) / 2 ^ 64 - (A / 2 ^ 64 + B / 2 ^ 64) / 2) ^ 2 =
        h ^ 2 / 2 ^ 128 := fun A B h => by ring
    rw [key, key]
    have hh1 : h1 ^ 2 ≤ 1 / 4 := by nlinarith
    have hh2 : h2 ^ 2 ≤ 1 / 4 := by nlinarith
    have : (1 / (2 : ℝ) ^ 64) ^ 2 / 2 = (1 / 2) / 2 ^ 128 := by norm_num
    rw [this, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · set W : ℕ → ℝ := fun k => ((toR t (2 * k) - toR t (2 * k + 1)) ^ 2 +
      (toR t (2 * q + 2 * k) - toR t (2 * q + 2 * k + 1)) ^ 2) / 4 with hWdef
    have hW : ∀ k, 0 ≤ W k := fun k => by simp only [hWdef]; positivity
    refine le_trans (slot_bound q hq0 _ (2 * Cert.Online.tauR) (P.omega lm)
      (by linarith [tauR_nonneg]) hω W hW ?_) ?_
    · intro k hk
      obtain ⟨-, -, a, b⟩ := fxSplit_at S q k hk t
      obtain ⟨-, -, c, d⟩ := exSplit_at q k hk (toR t)
      have hWk : W k = (((t (2 * k) : ℝ) / 2 ^ 64 - (t (2 * k + 1) : ℝ) / 2 ^ 64) ^ 2 +
          ((t (2 * q + 2 * k) : ℝ) / 2 ^ 64 - (t (2 * q + 2 * k + 1) : ℝ) / 2 ^ 64) ^ 2) / 4 := rfl
      rw [hWk]
      simp only [toR] at c d ⊢
      rw [a, b, c, d]
      simp only [exSplitSlot, e2, e4, toR]
      set ure : ℤ := t (2 * k) - t (2 * k + 1) with hure
      set uim : ℤ := t (2 * q + 2 * k) - t (2 * q + 2 * k + 1) with huim
      set U : ℝ := (t (2 * k) : ℝ) / 2 ^ 64 - (t (2 * k + 1) : ℝ) / 2 ^ 64 with hU
      set V : ℝ := (t (2 * q + 2 * k) : ℝ) / 2 ^ 64 - (t (2 * q + 2 * k + 1) : ℝ) / 2 ^ 64 with hV
      have cU : (ure : ℝ) / 2 ^ 64 = U := by rw [hure, hU]; push_cast; ring
      have cV : (uim : ℝ) / 2 ^ 64 = V := by rw [huim, hV]; push_cast; ring
      have hr2 : ∀ r1 r2 : ℝ, |r1| ≤ Cert.Online.uR → |r2| ≤ Cert.Online.uR →
          r1 ^ 2 + r2 ^ 2 ≤ (2 * Cert.Online.tauR) ^ 2 := by
        intro r1 r2 h1 h2
        rw [mul_pow, tauR_sq]
        nlinarith [sq_le_of_abs h1, sq_le_of_abs h2]
      have cw : ∀ j, (((S.sine j : ℕ) : ℤ) : ℝ) / 2 ^ 64 = (S.sine j : ℝ) / 2 ^ 64 := fun j => by
        push_cast; ring
      by_cases hq1 : q = 1
      · have h2' : 4 * q / 2 = 2 := by omega
        obtain ⟨v1, v2⟩ := fxSplitSlot_four S (4 * q) t k h2'
        rw [v1, v2, e2, ← hure, ← huim]
        have hk1 : q + k = 1 := by omega
        rw [hk1]
        set ch : ℝ := (S.sine 1 : ℝ) / 2 ^ 64
        obtain ⟨r1, hr1, g1⟩ := half_two (rmul ure (S.sine 1) + rmul uim (S.sine 1)) (rmul ure (S.sine 1))
          (rmul uim (S.sine 1)) (U * ch) (V * ch) 1 1 (Or.inl rfl) (Or.inl rfl) (by ring)
          (rmul_rep _ _ _ _ cU (cw 1)) (rmul_rep _ _ _ _ cV (cw 1))
        obtain ⟨r2, hr2', g2⟩ := half_two (rmul uim (S.sine 1) - rmul ure (S.sine 1)) (rmul uim (S.sine 1))
          (rmul ure (S.sine 1)) (V * ch) (U * ch) 1 (-1) (Or.inl rfl) (Or.inr rfl) (by ring)
          (rmul_rep _ _ _ _ cV (cw 1)) (rmul_rep _ _ _ _ cU (cw 1))
        have hl2 : lm = 2 := by
          by_contra hc
          have : 8 ≤ 2 ^ lm := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ lm := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        subst hl2
        have hrot := rot_four S (P.omega 2) hP
        refine le_trans (le_of_eq ?_) (split_core U V ch ch (Real.cos (theta 1)) (Real.sin (theta 1))
          ((((rmul ure (S.sine 1) + rmul uim (S.sine 1)) / 2 : ℤ) : ℝ) / 2 ^ 64)
          ((((rmul uim (S.sine 1) - rmul ure (S.sine 1)) / 2 : ℤ) : ℝ) / 2 ^ 64) r1 r2 (P.omega 2) (2 * Cert.Online.tauR) hω (by linarith [tauR_nonneg])
          (by rw [g1]; push_cast; ring) (by rw [g2]; push_cast; ring) (hr2 r1 r2 hr1 hr2') hrot)
        ring
      · have h2' : ¬ (4 * q / 2 = 2) := by omega
        have h3 : 3 ≤ lm := by
          by_contra hc
          have : lm = 2 := by omega
          subst this; omega
        have hk' : k < 2 ^ lm / 4 := by rw [hq, e4]; exact hk
        have hkk : (k - k % 2) / 2 = k / 2 := by omega
        by_cases he : k % 2 = 0
        · obtain ⟨v1, v2⟩ := fxSplitSlot_even S (4 * q) t k h2' he
          rw [v1, v2, e2, e4, hkk, ← hure, ← huim]
          set sre := S.sine (2 * q - 1 - k / 2)
          set sim := S.sine (q + k / 2)
          set ch : ℝ := (sre : ℝ) / 2 ^ 64
          set sh : ℝ := (sim : ℝ) / 2 ^ 64
          obtain ⟨r1, hr1, g1⟩ := half_two (rmul ure sre + rmul uim sim) (rmul ure sre)
            (rmul uim sim) (U * ch) (V * sh) 1 1 (Or.inl rfl) (Or.inl rfl) (by ring)
            (rmul_rep _ _ _ _ cU (cw _)) (rmul_rep _ _ _ _ cV (cw _))
          obtain ⟨r2, hr2', g2⟩ := half_two (rmul uim sre - rmul ure sim) (rmul uim sre)
            (rmul ure sim) (V * ch) (U * sh) 1 (-1) (Or.inl rfl) (Or.inr rfl) (by ring)
            (rmul_rep _ _ _ _ cV (cw _)) (rmul_rep _ _ _ _ cU (cw _))
          have hrot := rot_even S lm h3 hlm' (P.omega lm) hP k hk' he
          rw [hq, e2, e4] at hrot
          refine le_trans (le_of_eq ?_) (split_core U V ch sh (Real.cos (theta (q + k))) (Real.sin (theta (q + k)))
            ((((rmul ure sre + rmul uim sim) / 2 : ℤ) : ℝ) / 2 ^ 64)
            ((((rmul uim sre - rmul ure sim) / 2 : ℤ) : ℝ) / 2 ^ 64)
            r1 r2 (P.omega lm) (2 * Cert.Online.tauR) hω (by linarith [tauR_nonneg])
            (by rw [g1]; push_cast; ring) (by rw [g2]; push_cast; ring) (hr2 r1 r2 hr1 hr2') hrot)
          ring
        · obtain ⟨v1, v2⟩ := fxSplitSlot_odd S (4 * q) t k h2' he
          rw [v1, v2, e2, e4, hkk, ← hure, ← huim]
          set sre := S.sine (2 * q - 1 - k / 2)
          set sim := S.sine (q + k / 2)
          set ch : ℝ := -((sim : ℝ) / 2 ^ 64)
          set sh : ℝ := (sre : ℝ) / 2 ^ 64
          obtain ⟨r1, hr1, g1⟩ := half_two (rmul uim sre - rmul ure sim) (rmul uim sre)
            (rmul ure sim) (V * sh) (U * ((sim : ℝ) / 2 ^ 64)) 1 (-1) (Or.inl rfl) (Or.inr rfl) (by ring)
            (rmul_rep _ _ _ _ cV (cw _)) (rmul_rep _ _ _ _ cU (cw _))
          obtain ⟨r2, hr2', g2⟩ := half_two (-(rmul ure sre + rmul uim sim)) (rmul ure sre)
            (rmul uim sim) (U * sh) (V * ((sim : ℝ) / 2 ^ 64)) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (by ring)
            (rmul_rep _ _ _ _ cU (cw _)) (rmul_rep _ _ _ _ cV (cw _))
          have hrot := rot_odd S lm h3 hlm' (P.omega lm) hP k hk' (by omega)
          rw [hq, e2, e4] at hrot
          refine le_trans (le_of_eq ?_) (split_core U V ch sh (Real.cos (theta (q + k))) (Real.sin (theta (q + k)))
            ((((rmul uim sre - rmul ure sim) / 2 : ℤ) : ℝ) / 2 ^ 64)
            (((-(rmul ure sre + rmul uim sim) / 2 : ℤ) : ℝ) / 2 ^ 64)
            r1 r2 (P.omega lm) (2 * Cert.Online.tauR) hω (by linarith [tauR_nonneg])
            (by rw [g1]; simp only [ch]; push_cast; ring) (by rw [g2]; simp only [ch]; push_cast; ring)
            (hr2 r1 r2 hr1 hr2') hrot)
          ring
    · rw [add_comm]
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ hω
      unfold wnormR
      apply Real.sqrt_le_sqrt
      rw [sum_four]
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
      have hsum : ∑ k ∈ Finset.range q, W k ≤ (1 / 2) * ∑ k ∈ Finset.range q,
          (toR t (2 * k) ^ 2 + toR t (2 * k + 1) ^ 2 + toR t (2 * q + 2 * k) ^ 2 +
            toR t (2 * q + 2 * k + 1) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro k _
        simp only [hWdef]
        nlinarith [sq_nonneg (toR t (2 * k) + toR t (2 * k + 1)),
          sq_nonneg (toR t (2 * q + 2 * k) + toR t (2 * q + 2 * k + 1))]
      rw [div_le_iff₀ hq']
      push_cast
      have : 2 / (4 * (q : ℝ)) * q = 1 / 2 := by field_simp; ring
      calc ∑ k ∈ Finset.range q, W k ≤ _ := hsum
        _ = 2 / (4 * (q : ℝ)) * (∑ k ∈ Finset.range q,
            (toR t (2 * k) ^ 2 + toR t (2 * k + 1) ^ 2 + toR t (2 * q + 2 * k) ^ 2 +
              toR t (2 * q + 2 * k + 1) ^ 2)) * q := by rw [mul_right_comm, this]

/-- Merge: within `m_m(𝓤_R) = ω_m ‖f₁‖ + (τ if m = 4 else 2τ)` of the exact merge. -/
theorem fxMerge_error (S : Walk.Tables) (P : Cert.Online.Params) (lm : ℕ) (hlm : 2 ≤ lm) (hlm' : lm ≤ 10)
    (hP : ∀ p ∈ Cert.Online.rotPairs lm,
      Real.sqrt (Cert.Online.sinErr S.sine p.1 ^ 2 + Cert.Online.sinErr S.sine p.2 ^ 2) ≤ P.omega lm)
    (f0 f1 : WalkPoly ℤ) :
    wdist (2 ^ lm) (fxMerge S (2 ^ lm) f0 f1) (exMerge (2 ^ lm) (toR f0) (toR f1)) ≤
      P.omega lm * wnorm (2 ^ lm / 2) f1 + (if lm = 2 then Cert.Online.tauR else 2 * Cert.Online.tauR) := by
  have h4 : 4 ≤ 2 ^ lm := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ lm := Nat.pow_le_pow_right (by norm_num) hlm
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ lm = 4 * q := ⟨2 ^ lm / 4, four_mul_div h4 ⟨lm, rfl⟩⟩
  have hq0 : 0 < q := by omega
  have hω := omega_nonneg S P lm hlm hP
  have e2 : 4 * q / 2 = 2 * q := by omega
  have e4 : 4 * q / 4 = q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  set ρ : ℝ := if lm = 2 then Cert.Online.tauR else 2 * Cert.Online.tauR with hρdef
  have hρ : 0 ≤ ρ := by
    simp only [hρdef]; split_ifs <;> linarith [tauR_nonneg]
  rw [hq, e2]
  unfold wdist wnorm
  set W : ℕ → ℝ := fun k => toR f1 k ^ 2 + toR f1 (q + k) ^ 2 with hWdef
  have hW : ∀ k, 0 ≤ W k := fun k => by simp only [hWdef]; positivity
  refine le_trans (slot_bound4 q hq0 _ ρ (P.omega lm) hρ hω W hW ?_) (le_of_eq ?_)
  · intro k hk
    obtain ⟨a, b, c, d⟩ := fxMerge_at S q k hk f0 f1
    obtain ⟨a', b', c', d'⟩ := exMerge_at q k hk (toR f0) (toR f1)
    have hWk : W k = ((f1 k : ℝ) / 2 ^ 64) ^ 2 + ((f1 (q + k) : ℝ) / 2 ^ 64) ^ 2 := rfl
    rw [hWk]
    simp only [toR] at a' b' c' d' ⊢
    rw [a, b, c, d, a', b', c', d']
    simp only [exMergeSlot, e4, toR]
    set X : ℝ := (f1 k : ℝ) / 2 ^ 64 with hX
    set Y : ℝ := (f1 (q + k) : ℝ) / 2 ^ 64 with hY
    have cw : ∀ j, (((S.sine j : ℕ) : ℤ) : ℝ) / 2 ^ 64 = (S.sine j : ℝ) / 2 ^ 64 := fun j => by
      push_cast; ring
    have cX : ((f1 k : ℤ) : ℝ) / 2 ^ 64 = X := rfl
    have cY : ((f1 (q + k) : ℤ) : ℝ) / 2 ^ 64 = Y := rfl
    by_cases hq1 : q = 1
    · have hl2 : lm = 2 := by
        by_contra hc
        have : 8 ≤ 2 ^ lm := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ lm := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      subst hl2
      have hρ1 : ρ = Cert.Online.tauR := by rw [hρdef]; exact if_pos rfl
      rw [hρ1]
      have h2' : 4 * q / 2 = 2 := by omega
      rw [fxMergeSlot_four S (4 * q) f0 f1 k h2', e4]
      simp only
      have hk1 : q + k = 1 := by omega
      rw [show theta (q + k) = theta 1 by rw [hk1]]
      set ch : ℝ := (S.sine 1 : ℝ) / 2 ^ 64
      obtain ⟨e1, he1, g1⟩ := rmul_rep (f1 k - f1 (q + k)) (S.sine 1) (X - Y) ch
        (by push_cast; ring) (cw 1)
      obtain ⟨e2', he2, g2⟩ := rmul_rep (f1 k + f1 (q + k)) (S.sine 1) (X + Y) ch
        (by push_cast; ring) (cw 1)
      have hrot := rot_four S (P.omega 2) hP
      have hr : (e1 / 2 ^ 64) ^ 2 + (e2' / 2 ^ 64) ^ 2 ≤ Cert.Online.tauR ^ 2 := by
        rw [tauR_sq, div_pow, div_pow]
        unfold Cert.Online.uR
        have := sq_le_of_abs he1
        have := sq_le_of_abs he2
        rw [div_pow, one_pow, div_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      refine le_trans (le_of_eq ?_) (merge_core X Y ch ch (Real.cos (theta 1)) (Real.sin (theta 1))
        (((rmul (f1 k - f1 (q + k)) (S.sine 1) : ℤ) : ℝ) / 2 ^ 64)
        (((rmul (f1 k + f1 (q + k)) (S.sine 1) : ℤ) : ℝ) / 2 ^ 64)
        (e1 / 2 ^ 64) (e2' / 2 ^ 64) (P.omega 2) Cert.Online.tauR hω tauR_nonneg
        (by rw [g1]; ring) (by rw [g2]; ring) hr hrot)
      push_cast; ring
    · have hρ2 : ρ = 2 * Cert.Online.tauR := by
        have hl2 : lm ≠ 2 := by
          intro hc; subst hc; omega
        simp only [hρdef, if_neg hl2]
      rw [hρ2]
      have h2' : ¬ (4 * q / 2 = 2) := by omega
      have h3 : 3 ≤ lm := by
        by_contra hc
        have : lm = 2 := by omega
        subst this; omega
      have hk' : k < 2 ^ lm / 4 := by rw [hq, e4]; exact hk
      have hkk : (k - k % 2) / 2 = k / 2 := by omega
      have hr2 : ∀ r1 r2 : ℝ, |r1| ≤ Cert.Online.uR → |r2| ≤ Cert.Online.uR →
          r1 ^ 2 + r2 ^ 2 ≤ (2 * Cert.Online.tauR) ^ 2 := by
        intro r1 r2 h1 h2
        rw [mul_pow, tauR_sq]
        nlinarith [sq_le_of_abs h1, sq_le_of_abs h2]
      by_cases he : k % 2 = 0
      · rw [fxMergeSlot_even S (4 * q) f0 f1 k h2' he, e2, e4, hkk]
        simp only
        set sre := S.sine (2 * q - 1 - k / 2)
        set sim := S.sine (q + k / 2)
        set ch : ℝ := (sre : ℝ) / 2 ^ 64
        set sh : ℝ := (sim : ℝ) / 2 ^ 64
        obtain ⟨r1, hr1, g1⟩ := sum_two_err (rmul (f1 k) sre - rmul (f1 (q + k)) sim) (rmul (f1 k) sre)
          (rmul (f1 (q + k)) sim) (X * ch) (Y * sh) 1 (-1) (Or.inl rfl) (Or.inr rfl) (by ring)
          (rmul_rep _ _ _ _ cX (cw _)) (rmul_rep _ _ _ _ cY (cw _))
        obtain ⟨r2, hr2', g2⟩ := sum_two_err (rmul (f1 k) sim + rmul (f1 (q + k)) sre) (rmul (f1 k) sim)
          (rmul (f1 (q + k)) sre) (X * sh) (Y * ch) 1 1 (Or.inl rfl) (Or.inl rfl) (by ring)
          (rmul_rep _ _ _ _ cX (cw _)) (rmul_rep _ _ _ _ cY (cw _))
        have hrot := rot_even S lm h3 hlm' (P.omega lm) hP k hk' he
        rw [hq, e2, e4] at hrot
        refine le_trans (le_of_eq ?_) (merge_core X Y ch sh (Real.cos (theta (q + k))) (Real.sin (theta (q + k)))
          (((rmul (f1 k) sre - rmul (f1 (q + k)) sim : ℤ) : ℝ) / 2 ^ 64)
          (((rmul (f1 k) sim + rmul (f1 (q + k)) sre : ℤ) : ℝ) / 2 ^ 64)
          r1 r2 (P.omega lm) (2 * Cert.Online.tauR) hω (by linarith [tauR_nonneg])
          (by rw [g1]; push_cast; ring) (by rw [g2]; push_cast; ring) (hr2 r1 r2 hr1 hr2') hrot)
        push_cast; ring
      · rw [fxMergeSlot_odd S (4 * q) f0 f1 k h2' he, e2, e4, hkk]
        simp only
        set sre := S.sine (2 * q - 1 - k / 2)
        set sim := S.sine (q + k / 2)
        set ch : ℝ := -((sim : ℝ) / 2 ^ 64)
        set sh : ℝ := (sre : ℝ) / 2 ^ 64
        obtain ⟨r1, hr1, g1⟩ := sum_two_err (rmul (f1 k) sim + rmul (f1 (q + k)) sre) (rmul (f1 k) sim)
          (rmul (f1 (q + k)) sre) (X * ((sim : ℝ) / 2 ^ 64)) (Y * sh) 1 1 (Or.inl rfl) (Or.inl rfl) (by ring)
          (rmul_rep _ _ _ _ cX (cw _)) (rmul_rep _ _ _ _ cY (cw _))
        obtain ⟨r2, hr2', g2⟩ := sum_two_err (rmul (f1 k) sre - rmul (f1 (q + k)) sim) (rmul (f1 k) sre)
          (rmul (f1 (q + k)) sim) (X * sh) (Y * ((sim : ℝ) / 2 ^ 64)) 1 (-1) (Or.inl rfl) (Or.inr rfl) (by ring)
          (rmul_rep _ _ _ _ cX (cw _)) (rmul_rep _ _ _ _ cY (cw _))
        have hrot := rot_odd S lm h3 hlm' (P.omega lm) hP k hk' (by omega)
        rw [hq, e2, e4] at hrot
        refine le_trans (le_of_eq ?_) (merge_core X Y ch sh (Real.cos (theta (q + k))) (Real.sin (theta (q + k)))
          (-((((rmul (f1 k) sim + rmul (f1 (q + k)) sre : ℤ) : ℝ) / 2 ^ 64)))
          (((rmul (f1 k) sre - rmul (f1 (q + k)) sim : ℤ) : ℝ) / 2 ^ 64)
          (-r1) r2 (P.omega lm) (2 * Cert.Online.tauR) hω (by linarith [tauR_nonneg])
          (by rw [g1]; simp only [ch]; push_cast; ring) (by rw [g2]; simp only [ch]; push_cast; ring)
          (by have := hr2 r1 r2 hr1 hr2'; rw [neg_sq]; exact this) hrot)
        push_cast; ring
  · have hn : wnormR (2 * q) (toR f1) = Real.sqrt ((∑ k ∈ Finset.range q, W k) / q) := by
      unfold wnormR
      rw [sum_two]
      congr 1
      simp only [hWdef]
      push_cast
      field_simp
    rw [hn]; ring

/-- Correction (stored multiplier of node `(d, p)` on the odd child's return `r`, `m = 2^lm`
coordinates of the parent): rounding error at most `p_m = τ(1 + 1_{m>4} ℓ_m)`, and the exact stored
product has norm at most `ℓ_m ‖r‖` (`ℓ_m = P.ell m`, from `ParamsValid.eStar` and the spectral
bound of the key). -/
theorem fxCorrect_error {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (P : Cert.Online.Params)
    (hP : ParamsValid S t f g F G P) (lm d p : ℕ) (hlm : 2 ≤ lm) (hd : 2 ^ lm = n / 2 ^ d)
    (hp : p < 2 ^ d) (r : WalkPoly ℤ) (x : WalkPoly ℝ) :
    wdist (2 ^ lm / 2) (fxCorrect S t (2 ^ lm) d p r) (storedCorrect S t (2 ^ lm) d p (toR r)) ≤
        Cert.Online.tauR * (1 + if lm = 2 then 0 else P.ell (2 ^ lm)) ∧
      wnormR (2 ^ lm / 2) (storedCorrect S t (2 ^ lm) d p x) ≤ P.ell (2 ^ lm) * wnormR (2 ^ lm / 2) x := by
  obtain ⟨L, -, -, -, -, -, hnL, -⟩ := MultiplierError.me_setup hS
  have h4 : 4 ≤ 2 ^ lm := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ lm := Nat.pow_le_pow_right (by norm_num) hlm
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ lm = 4 * q := ⟨2 ^ lm / 4, four_mul_div h4 ⟨lm, rfl⟩⟩
  have hq0 : 0 < q := by omega
  have e2 : 4 * q / 2 = 2 * q := by omega
  have e4 : 4 * q / 4 = q := by omega
  have hdL : d < Walk.leafLevel n := by
    unfold Walk.leafLevel
    rw [hnL, Nat.log2_two_pow]
    by_contra hc
    have h1 : n / 2 ^ d ≤ n / 2 ^ L :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
    have h2 : n / 2 ^ L = 2 := by
      rw [hnL, pow_succ, Nat.mul_div_cancel_left _ (by positivity)]
    omega
  have hmult : ∀ k < q, (storedMult S t (4 * q) d p k).1 ^ 2 + (storedMult S t (4 * q) d p k).2 ^ 2 ≤
      P.ell (4 * q) ^ 2 := by
    intro k hk
    have := storedMult_sq_le hS P hP d p k hdL hp (by rw [← hd, hq]; omega)
    rwa [← hd, hq] at this
  obtain ⟨-, -, -, -, hE0, -⟩ := hP.small
  have hl0 : 0 ≤ P.ell (4 * q) := by
    unfold Cert.Online.Params.ell; exact add_nonneg (Real.sqrt_nonneg _) hE0
  have habs : ∀ v : ℝ, v ^ 2 ≤ P.ell (4 * q) ^ 2 → |v| ≤ P.ell (4 * q) := fun v hv => by
    have := Real.sqrt_le_sqrt hv
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hl0] at this
  have hmul : ∀ v e : ℝ, |v| ≤ P.ell (4 * q) → |e| ≤ 1 / 2 → |v * e| ≤ P.ell (4 * q) / 2 := by
    intro v e hv he
    rw [abs_mul]
    calc |v| * |e| ≤ P.ell (4 * q) * (1 / 2) := mul_le_mul hv he (abs_nonneg _) hl0
      _ = P.ell (4 * q) / 2 := by ring
  rw [hq, e2]
  constructor
  · unfold wdist
    apply wnormR_le_of_slots q hq0 _ _ (by
      have := tauR_nonneg
      split_ifs <;> positivity)
    intro k hk
    obtain ⟨a, b⟩ := fxCorrect_at S t q d p k hk r
    obtain ⟨c, d'⟩ := slotMul_at q k hk (storedMult S t (4 * q) d p) (toR r)
    have hm := hmult k hk
    simp only [storedCorrect]
    simp only [toR] at c d' ⊢
    rw [a, b, c, d']
    simp only [fxCorrectSlot, cmul, storedMult, e4] at hm ⊢
    by_cases hl2 : lm = 2
    · rw [if_pos hl2]
      have hq1 : q = 1 := by subst hl2; omega
      have hk0 : q + k = 1 := by omega
      have hns : ¬ swapped S 1 := by unfold swapped; rw [hS.slope_one]; norm_num
      rw [hk0, if_neg hns, if_neg hns, hS.slope_one]
      simp only
      rw [rmul_neg_one, rmul_neg_one]
      obtain ⟨e2', he2, g2⟩ := rmul_real' (-r 1 + r k) (nodeWord t d p k)
      obtain ⟨e4', he4, g4⟩ := rmul_real' (r 1 - -r k) (nodeWord t d p k)
      refine le_trans (le_of_eq ?_) (corr_err 0 0 e2' e4' 0 le_rfl (by simp) (by simp) he2 he4)
      rw [g2, g4]; push_cast; ring
    · rw [if_neg hl2]
      by_cases hsw : swapped S (q + k)
      · rw [if_pos hsw, if_pos hsw] at *
        simp only at hm ⊢
        set v := nodeWord t d p k
        set alt := S.slope ((q + k) ^^^ 1)
        have hv : |(v : ℝ) / 2 ^ 64| ≤ P.ell (4 * q) := habs _ (by nlinarith [sq_nonneg ((alt : ℝ) / 2 ^ 64 * (v / 2 ^ 64))])
        obtain ⟨e1, he1, g1⟩ := rmul_real' (r k) alt
        obtain ⟨e3, he3, g3⟩ := rmul_real' (r (q + k)) alt
        obtain ⟨e2', he2, g2⟩ := rmul_real' (rmul (r k) alt - r (q + k)) v
        obtain ⟨e4', he4, g4⟩ := rmul_real' (rmul (r (q + k)) alt + r k) v
        refine le_trans (le_of_eq ?_) (corr_err ((v : ℝ) / 2 ^ 64 * e1) ((v : ℝ) / 2 ^ 64 * e3) e2' e4'
          (P.ell (4 * q)) hl0 (hmul _ _ hv he1) (hmul _ _ hv he3) he2 he4)
        rw [g2, g4]; push_cast; rw [g1, g3]; ring
      · rw [if_neg hsw, if_neg hsw] at *
        simp only at hm ⊢
        set v := nodeWord t d p k
        set s := S.slope (q + k)
        have hv : |(v : ℝ) / 2 ^ 64| ≤ P.ell (4 * q) := habs _ (by nlinarith [sq_nonneg ((s : ℝ) / 2 ^ 64 * (v / 2 ^ 64))])
        obtain ⟨e1, he1, g1⟩ := rmul_real' (r (q + k)) s
        obtain ⟨e3, he3, g3⟩ := rmul_real' (r k) s
        obtain ⟨e2', he2, g2⟩ := rmul_real' (rmul (r (q + k)) s + r k) v
        obtain ⟨e4', he4, g4⟩ := rmul_real' (r (q + k) - rmul (r k) s) v
        have he3' : |-e3| ≤ 1 / 2 := by rwa [abs_neg]
        refine le_trans (le_of_eq ?_) (corr_err ((v : ℝ) / 2 ^ 64 * e1) ((v : ℝ) / 2 ^ 64 * (-e3)) e2' e4'
          (P.ell (4 * q)) hl0 (hmul _ _ hv he1) (hmul _ _ hv he3') he2 he4)
        rw [g2, g4]; push_cast; rw [g1, g3]; ring
  · simp only [storedCorrect]
    apply wnormR_le_mul_of_slots q hq0 _ _ _ hl0
    intro k hk
    obtain ⟨c, d'⟩ := slotMul_at q k hk (storedMult S t (4 * q) d p) x
    rw [c, d']
    simp only [cmul]
    have hm := hmult k hk
    have e : (x k * (storedMult S t (4 * q) d p k).1 - x (q + k) * (storedMult S t (4 * q) d p k).2) ^ 2 +
        (x k * (storedMult S t (4 * q) d p k).2 + x (q + k) * (storedMult S t (4 * q) d p k).1) ^ 2 =
        ((storedMult S t (4 * q) d p k).1 ^ 2 + (storedMult S t (4 * q) d p k).2 ^ 2) *
          (x k ^ 2 + x (q + k) ^ 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hm (by positivity)

/-- Root multiplication (three products): error below `2u` in normalized norm, and the stored root
multiplier is bounded by `L₀ = √(c_* U_{n/2}/q) + √2 e₀` in the stored standard-deviation normalization. -/
theorem fxRootMul_error {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (x : WalkPoly ℤ) :
    wdist n (fxRootMul t x) (storedRoot t (toR x)) ≤ 2 * Cert.Online.uR := by
  have hn : n = 512 ∨ n = 1024 := hS.key.deg
  have htn : t.n = n := by
    unfold ExpandedKey.n; rw [hS.logn_eq]; unfold KeyDomain.logn
    rcases hn with rfl | rfl
    · rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]
    · rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log2_two_pow]
  obtain ⟨h, hh, hpos⟩ : ∃ h, t.n = 2 * h ∧ 0 < h := ⟨t.n / 2, by rcases hn with rfl | rfl <;> omega,
    by rcases hn with rfl | rfl <;> omega⟩
  unfold wdist
  rw [← htn, hh]
  apply wnormR_le_of_slots h hpos _ _ (by linarith [uR_pos])
  intro k hk
  have hk1 : k < t.n / 2 := by omega
  have e1 : fxRootMul t x k = (fxRootSlot t x k).1.1 := by
    simp only [fxRootMul, if_pos hk1]
  have e2 : fxRootMul t x (h + k) = (fxRootSlot t x k).1.2 := by
    simp only [fxRootMul, if_neg (show ¬ (h + k < t.n / 2) by omega), show h + k - t.n / 2 = k by omega]
  simp only [toR]
  rw [e1, e2]
  simp only [storedRoot, slotMul, cmul, show 2 * t.n / 4 = h by omega, if_pos hk,
    if_neg (show ¬ (h + k < h) by omega), show h + k - h = k by omega, fxRootSlot, show t.n / 2 = h by omega]
  simp only [toR]
  set a := x k
  set b := x (h + k)
  set c := rootWord t k
  set d := rootWord t (h + k)
  obtain ⟨r1, hr1, g1⟩ := rmul_real a c
  obtain ⟨r2, hr2, g2⟩ := rmul_real b d
  obtain ⟨r3, hr3, g3⟩ := rmul_real (a + b) (c + d)
  have g1' : ((rmul a c : ℤ) : ℝ) = (a : ℝ) * c / 2 ^ 64 + r1 := by field_simp at g1; linarith
  have g2' : ((rmul b d : ℤ) : ℝ) = (b : ℝ) * d / 2 ^ 64 + r2 := by field_simp at g2; linarith
  have g3' : ((rmul (a + b) (c + d) : ℤ) : ℝ) = ((a : ℝ) + b) * (c + d) / 2 ^ 64 + r3 := by
    field_simp at g3; push_cast at g3; linarith
  push_cast
  rw [g1', g2', g3']
  have k1 : ((a : ℝ) * c / 2 ^ 64 + r1 - ((b : ℝ) * d / 2 ^ 64 + r2)) / 2 ^ 64 -
      ((a : ℝ) / 2 ^ 64 * ((c : ℝ) / 2 ^ 64) - (b : ℝ) / 2 ^ 64 * ((d : ℝ) / 2 ^ 64)) = (r1 - r2) / 2 ^ 64 := by
    ring
  have k2 : (((a : ℝ) + b) * (c + d) / 2 ^ 64 + r3 - ((a : ℝ) * c / 2 ^ 64 + r1) - ((b : ℝ) * d / 2 ^ 64 + r2)) / 2 ^ 64 -
      ((a : ℝ) / 2 ^ 64 * ((d : ℝ) / 2 ^ 64) + (b : ℝ) / 2 ^ 64 * ((c : ℝ) / 2 ^ 64)) = (r3 - r1 - r2) / 2 ^ 64 := by
    ring
  rw [k1, k2]
  have b1 : (r1 - r2) ^ 2 ≤ 1 := by
    have := abs_le.1 hr1; have := abs_le.1 hr2; nlinarith
  have b2 : (r3 - r1 - r2) ^ 2 ≤ 9 / 4 := by
    have := abs_le.1 hr1; have := abs_le.1 hr2; have := abs_le.1 hr3; nlinarith
  unfold Cert.Online.uR
  rw [div_pow, div_pow, ← add_div, mul_pow, div_pow, one_pow, div_le_iff₀ (by positivity)]
  have : (2 : ℝ) ^ 2 * (1 / (2 ^ 64) ^ 2) * (2 ^ 64) ^ 2 = 4 := by field_simp; norm_num
  rw [this]
  linarith

/-! ### 3. Subtree bounds (eq. `eq:on-rec`) and the left input (eq. `eq:on-top`) -/

/-- Normalized center error of the visits of a subtree: `(Σ_v ((c_v^fx/2^64 − c̃_v)/σ̃_v)²)^{1/2}`,
`σ̃_v = 2^64/V` of the visit's stored slot. -/
noncomputable def subCenterErr (t : ExpandedKey) (A : SubOut ℤ) (B : SubOut ℝ) : ℝ :=
  Real.sqrt (((A.visits.zip B.visits).map fun vw =>
    (((vw.1.center : ℝ) / 2 ^ 64 - vw.2.center) / ((2 : ℝ) ^ 64 / (t.leaves.getD vw.1.slot 0 : ℝ))) ^ 2).sum)

/-- Standardized residual of visit `j` of a subtree run `A` (local history `zl`): the visit's leaf
position gives its local step `2(n/2 − 1 − pos) + (j mod 2)` (the `walkTree` leaf), so
`x_j = (zl(step) − c_j/2^64)/σ̃_j`. -/
noncomputable def subResid (t : ExpandedKey) (n : ℕ) (tree : Bool) (zl : Walk.History) (A : SubOut ℤ)
    (j : ℕ) : ℝ :=
  let v := A.visits.getD j ⟨0, 0, 0⟩
  let pos := if tree then v.slot - n / 2 else v.slot
  ((zl (2 * (n / 2 - 1 - pos) + j % 2) : ℝ) - (v.center : ℝ) / 2 ^ 64) /
    ((2 : ℝ) ^ 64 / (t.leaves.getD v.slot 0 : ℝ))

/-- Circuit coordinates of a subtree with `m` visits: `x₀ = 1`, `x_{j+1}` = `subResid … j`. -/
noncomputable def subCoords (t : ExpandedKey) (n : ℕ) (tree : Bool) (zl : Walk.History) (A : SubOut ℤ)
    (m : ℕ) : Fin (m + 1) → ℝ :=
  Fin.cons 1 (fun j : Fin m => subResid t n tree zl A j)

/-! #### Symbolic affine bounds: the circuit of `Cert.Online.levelStep` with
expressions in the residual coordinates instead of pairs -/

/-- Rename the coordinates of an expression. -/
def emap {m m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) : Expr m → Expr m'
  | .coord i => .coord (f i)
  | .scale c e => .scale c (emap f e)
  | .add e g => .add (emap f e) (emap f g)
  | .hyp e g => .hyp (emap f e) (emap f g)

theorem emap_eval {m m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (x : Fin (m' + 1) → ℝ) (e : Expr m) :
    (emap f e).eval x = e.eval (fun i => x (f i)) := by
  induction e with
  | coord i => rfl
  | scale c e ih => simp only [emap, Expr.eval, ih]
  | add e g ih1 ih2 => simp only [emap, Expr.eval, ih1, ih2]
  | hyp e g ih1 ih2 => simp only [emap, Expr.eval, ih1, ih2]

theorem emap_WF {m m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (e : Expr m) (h : e.WF) : (emap f e).WF := by
  induction e with
  | coord i => trivial
  | scale c e ih => exact ⟨h.1, ih h.2⟩
  | add e g ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | hyp e g ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

theorem emap_pair {m m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (hf : ∀ i, f i = 0 ↔ i = 0) (e : Expr m) :
    (emap f e).pair = e.pair := by
  induction e with
  | coord i =>
    simp only [emap, Expr.pair]
    by_cases h : i = 0
    · rw [if_pos h, if_pos ((hf i).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hf i).1 h'))]
  | scale c e ih => simp only [emap, Expr.pair, ih]
  | add e g ih1 ih2 => simp only [emap, Expr.pair, ih1, ih2]
  | hyp e g ih1 ih2 => simp only [emap, Expr.pair, ih1, ih2]

/-- An affine bound `slope · T + base(x)`. -/
structure SAff (m : ℕ) where
  slope : ℝ
  base : Expr m

namespace SAff

variable {m : ℕ}

def zeroE : Expr m := Expr.scale 0 (Expr.coord 0)
def cst (c : ℝ) : SAff m := ⟨0, Expr.scale c (Expr.coord 0)⟩
def fixedE (e : Expr m) : SAff m := ⟨0, e⟩
def add (f g : SAff m) : SAff m := ⟨f.slope + g.slope, Expr.add f.base g.base⟩
def scale (k : ℝ) (f : SAff m) : SAff m := ⟨k * f.slope, Expr.scale k f.base⟩
noncomputable def bracket (f g : SAff m) : SAff m :=
  ⟨Real.sqrt (f.slope ^ 2 + g.slope ^ 2), Expr.hyp f.base g.base⟩
def compose (f inp : SAff m) : SAff m := add (scale f.slope inp) (fixedE f.base)
def emapA {m' : ℕ} (φ : Fin (m + 1) → Fin (m' + 1)) (f : SAff m) : SAff m' := ⟨f.slope, emap φ f.base⟩

/-- The pair version (`Cert.Online.Aff`). -/
noncomputable def toAff (f : SAff m) : Cert.Online.Aff := ⟨f.slope, f.base.pair⟩

/-- The value at input norm `T` and coordinates `x`. -/
noncomputable def ev (f : SAff m) (T : ℝ) (x : Fin (m + 1) → ℝ) : ℝ := f.slope * T + f.base.eval x

/-- Only nonnegative scalings, nonnegative slope. -/
def WF (f : SAff m) : Prop := 0 ≤ f.slope ∧ f.base.WF

@[simp] theorem toAff_add (f g : SAff m) : toAff (add f g) = Cert.Online.Aff.add (toAff f) (toAff g) := rfl
@[simp] theorem toAff_scale (k : ℝ) (f : SAff m) : toAff (scale k f) = Cert.Online.Aff.scale k (toAff f) := rfl
@[simp] theorem toAff_bracket (f g : SAff m) :
    toAff (bracket f g) = Cert.Online.Aff.bracket (toAff f) (toAff g) := rfl
@[simp] theorem toAff_compose (f g : SAff m) :
    toAff (compose f g) = Cert.Online.Aff.compose (toAff f) (toAff g) := rfl
@[simp] theorem toAff_fixedE (e : Expr m) : toAff (fixedE e) = Cert.Online.Aff.fixed e.pair := rfl
@[simp] theorem toAff_cst (c : ℝ) : toAff (cst c : SAff m) = Cert.Online.Aff.fixed (c, 0) := by
  simp [toAff, cst, Expr.pair, Pair.scale, Pair.absolute, Cert.Online.Aff.fixed]
@[simp] theorem toAff_emapA {m' : ℕ} (φ : Fin (m + 1) → Fin (m' + 1)) (hφ : ∀ i, φ i = 0 ↔ i = 0)
    (f : SAff m) : toAff (emapA φ f) = toAff f := by
  simp only [toAff, emapA, emap_pair φ hφ]
theorem zeroE_pair : (zeroE : Expr m).pair = (0, 0) := by
  simp [zeroE, Expr.pair, Pair.scale, Pair.absolute]

theorem ev_add (f g : SAff m) (T : ℝ) (x : Fin (m + 1) → ℝ) : (add f g).ev T x = f.ev T x + g.ev T x := by
  simp only [ev, add, Expr.eval]; ring
theorem ev_scale (k : ℝ) (f : SAff m) (T : ℝ) (x : Fin (m + 1) → ℝ) : (scale k f).ev T x = k * f.ev T x := by
  simp only [ev, scale, Expr.eval]; ring
theorem ev_compose (f g : SAff m) (T : ℝ) (x : Fin (m + 1) → ℝ) :
    (compose f g).ev T x = f.slope * g.ev T x + f.base.eval x := by
  simp only [compose, add, scale, fixedE, ev, Expr.eval]; ring
theorem ev_cst (c : ℝ) (T : ℝ) (x : Fin (m + 1) → ℝ) (hx : x 0 = 1) : (cst c : SAff m).ev T x = c := by
  simp only [ev, cst, Expr.eval, hx, abs_one]; ring
theorem ev_fixedE (e : Expr m) (T : ℝ) (x : Fin (m + 1) → ℝ) : (fixedE e).ev T x = e.eval x := by
  simp only [ev, fixedE]; ring

/-- `hyp(F, G) ≤ [F, G]` (Minkowski), for `T ≥ 0`. -/
theorem hyp_le_bracket (f g : SAff m) (T : ℝ) (hT : 0 ≤ T) (x : Fin (m + 1) → ℝ) :
    Real.sqrt (f.ev T x ^ 2 + g.ev T x ^ 2) ≤ (bracket f g).ev T x := by
  simp only [ev, bracket, Expr.eval]
  have h := mink2 (f.slope * T) (g.slope * T) (f.base.eval x) (g.base.eval x)
    (Real.sqrt (f.slope ^ 2 + g.slope ^ 2) * T) (Real.sqrt (f.base.eval x ^ 2 + g.base.eval x ^ 2))
    (by positivity) (Real.sqrt_nonneg _)
    (by apply le_of_eq; simp only [mul_pow]; rw [Real.sq_sqrt (by positivity)]; ring)
    (by rw [Real.sq_sqrt (by positivity)])
  rw [Real.sqrt_le_left (by positivity)]
  exact h

theorem WF_add {f g : SAff m} (hf : f.WF) (hg : g.WF) : (add f g).WF := ⟨add_nonneg hf.1 hg.1, hf.2, hg.2⟩
theorem WF_scale {k : ℝ} {f : SAff m} (hk : 0 ≤ k) (hf : f.WF) : (scale k f).WF := ⟨mul_nonneg hk hf.1, hk, hf.2⟩
theorem WF_bracket {f g : SAff m} (hf : f.WF) (hg : g.WF) : (bracket f g).WF := ⟨Real.sqrt_nonneg _, hf.2, hg.2⟩
theorem WF_compose {f g : SAff m} (hf : f.WF) (hg : g.WF) : (compose f g).WF :=
  WF_add (WF_scale hf.1 hg) ⟨le_rfl, hf.2⟩
theorem WF_cst {c : ℝ} (hc : 0 ≤ c) : (cst c : SAff m).WF := ⟨le_rfl, hc, trivial⟩
theorem WF_emapA {m' : ℕ} (φ : Fin (m + 1) → Fin (m' + 1)) {f : SAff m} (hf : f.WF) : (emapA φ f).WF :=
  ⟨hf.1, emap_WF φ _ hf.2⟩

end SAff

/-- Three symbolic bounds (return norm, return error, center error). -/
structure SState (m : ℕ) where
  ret : SAff m
  err : SAff m
  center : SAff m

namespace SState

variable {m : ℕ}

noncomputable def toState (s : SState m) : Cert.Online.State := ⟨s.ret.toAff, s.err.toAff, s.center.toAff⟩

def emapS {m' : ℕ} (φ : Fin (m + 1) → Fin (m' + 1)) (s : SState m) : SState m' :=
  ⟨s.ret.emapA φ, s.err.emapA φ, s.center.emapA φ⟩

def WF (s : SState m) : Prop := s.ret.WF ∧ s.err.WF ∧ s.center.WF

end SState

open SAff in
/-- Degree-two leaf. -/
noncomputable def sLeaf (P : Cert.Online.Params) : SState (2 ^ (0 + 1)) where
  ret := ⟨0, Expr.scale P.sigma (Expr.hyp (Expr.coord 1) (Expr.coord 2))⟩
  err := cst Cert.Online.tauR
  center := scale (P.gain 2) (cst Cert.Online.tauR)

open SAff in
/-- eq. `eq:on-rec` symbolically: `cR`, `cL` are the bounds of the odd (right) and even (left) child,
already renamed into the parent's coordinates; `M` the parent's number of visits. -/
noncomputable def sLevel (P : Cert.Online.Params) (lm M : ℕ) (cR cL : SState M) : SState M :=
  let m := 2 ^ lm
  let rot := P.omega lm
  let T : SAff M := ⟨1, zeroE⟩
  let sl : SAff M := cst Cert.Online.tauR
  let sr : SAff M := ⟨rot, Expr.scale (2 * Cert.Online.tauR) (Expr.coord 0)⟩
  let l := P.ell m
  let pm : SAff M := cst (if m = 4 then Cert.Online.tauR else Cert.Online.tauR * (1 + l))
  let odd := add T sr
  let uo := compose cR.ret odd
  let vo := compose cR.err odd
  let product := add (scale l uo) pm
  let K := add T (bracket sr (add sl product))
  let X := add (add sl (scale l (add sr vo))) pm
  let merge := add (scale rot uo) (cst (if m = 4 then Cert.Online.tauR else 2 * Cert.Online.tauR))
  let err := add (add (add (bracket sl sr) (scale cR.err.slope K))
    (fixedE (Expr.hyp cL.err.base cR.err.base))) merge
  let center := add (add (scale cR.center.slope K)
    (fixedE (Expr.hyp cL.center.base cR.center.base))) (scale (P.gain (m / 2)) (bracket sr X))
  let ret := add (scale (P.retGain m) (add (fixedE (Expr.energy (List.finRange M))) center)) err
  { ret := ret, err := err, center := center }

theorem pow_succ_two (k : ℕ) : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring

/-- Right child coordinates inside the parent (visits `0 … N−1`). -/
def embR (k : ℕ) (i : Fin (2 ^ (k + 1) + 1)) : Fin (2 ^ (k + 1 + 1) + 1) :=
  ⟨i.val, by have := i.2; rw [pow_succ_two]; omega⟩

/-- Left child coordinates inside the parent (visits `N … 2N−1`). -/
def embL (k : ℕ) (i : Fin (2 ^ (k + 1) + 1)) : Fin (2 ^ (k + 1 + 1) + 1) :=
  if i.val = 0 then 0 else ⟨2 ^ (k + 1) + i.val, by have := i.2; rw [pow_succ_two]; omega⟩

theorem embR_zero (k : ℕ) (i : Fin (2 ^ (k + 1) + 1)) : embR k i = 0 ↔ i = 0 := by
  simp only [embR, Fin.ext_iff, Fin.val_zero]

theorem embL_zero (k : ℕ) (i : Fin (2 ^ (k + 1) + 1)) : embL k i = 0 ↔ i = 0 := by
  unfold embL
  split_ifs with h
  · simp only [true_iff]; exact Fin.ext h
  · simp only [Fin.ext_iff, Fin.val_zero]
    constructor
    · intro h'; omega
    · intro h'; exact absurd h' h

/-- The symbolic state of a subtree with `2^(k+1)` visits. -/
noncomputable def symState (P : Cert.Online.Params) : (k : ℕ) → SState (2 ^ (k + 1))
  | 0 => sLeaf P
  | k + 1 => sLevel P (k + 2) (2 ^ (k + 1 + 1)) ((symState P k).emapS (embR k)) ((symState P k).emapS (embL k))

theorem symState_toState (P : Cert.Online.Params) (k : ℕ) :
    (symState P k).toState = Cert.Online.subtree P (k + 1) := by
  induction k with
  | zero =>
    have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hp : (Expr.scale P.sigma (Expr.hyp (Expr.coord 1) (Expr.coord 2)) : Expr (2 ^ (0 + 1))).pair =
        (0, Real.sqrt 2 * P.sigma) := by
      simp only [Expr.pair]
      rw [if_neg (by decide), if_neg (by decide), Cert.Online.Pair.hyp_eq]
      simp only [Pair.weight, Pair.scale]
      refine Prod.ext (by simp) ?_
      simp only
      have h2 : Real.sqrt (((0 : ℝ) + 1) ^ 2 + (0 + 1) ^ 2) = Real.sqrt 2 := by norm_num
      rw [h2]
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
      ring
    simp only [symState, sLeaf, SState.toState, Cert.Online.subtree, Cert.Online.leafState,
      SAff.toAff_cst, SAff.toAff_scale]
    simp only [SAff.toAff, hp, Cert.Online.Aff.fixed]
  | succ k ih =>
    have hR : ∀ f : SAff (2 ^ (k + 1)), (f.emapA (embR k)).toAff = f.toAff :=
      fun f => SAff.toAff_emapA _ (embR_zero k) f
    have hL : ∀ f : SAff (2 ^ (k + 1)), (f.emapA (embL k)).toAff = f.toAff :=
      fun f => SAff.toAff_emapA _ (embL_zero k) f
    have hret : (symState P k).ret.toAff = (Cert.Online.subtree P (k + 1)).ret := by rw [← ih]; rfl
    have herr : (symState P k).err.toAff = (Cert.Online.subtree P (k + 1)).err := by rw [← ih]; rfl
    have hcen : (symState P k).center.toAff = (Cert.Online.subtree P (k + 1)).center := by rw [← ih]; rfl
    have hRe := hR (symState P k).err
    have hLe := hL (symState P k).err
    have hRc := hR (symState P k).center
    have hLc := hL (symState P k).center
    have hRr := hR (symState P k).ret
    rw [herr] at hRe hLe
    rw [hcen] at hRc hLc
    rw [hret] at hRr
    have hRe1 : ((symState P k).emapS (embR k)).err.slope = (Cert.Online.subtree P (k + 1)).err.slope := by
      have := congrArg Cert.Online.Aff.slope hRe; exact this
    have hRc1 : ((symState P k).emapS (embR k)).center.slope = (Cert.Online.subtree P (k + 1)).center.slope := by
      have := congrArg Cert.Online.Aff.slope hRc; exact this
    have hLe2 : ((symState P k).emapS (embL k)).err.base.pair = (Cert.Online.subtree P (k + 1)).err.base := by
      have := congrArg Cert.Online.Aff.base hLe; exact this
    have hRe2 : ((symState P k).emapS (embR k)).err.base.pair = (Cert.Online.subtree P (k + 1)).err.base := by
      have := congrArg Cert.Online.Aff.base hRe; exact this
    have hLc2 : ((symState P k).emapS (embL k)).center.base.pair = (Cert.Online.subtree P (k + 1)).center.base := by
      have := congrArg Cert.Online.Aff.base hLc; exact this
    have hRc2 : ((symState P k).emapS (embR k)).center.base.pair = (Cert.Online.subtree P (k + 1)).center.base := by
      have := congrArg Cert.Online.Aff.base hRc; exact this
    have hen : (Expr.energy (List.finRange (2 ^ (k + 1 + 1)))).pair = Pair.energy (2 ^ (k + 2)) := by
      rw [Math.ErrorCircuit.energy_pair, List.length_finRange] <;> rfl
    simp only [symState, sLevel, SState.toState, Cert.Online.subtree, Cert.Online.levelStep,
      SAff.toAff_add, SAff.toAff_scale, SAff.toAff_bracket, SAff.toAff_compose, SAff.toAff_fixedE,
      SAff.toAff_cst, Expr.pair, hen, hRe1, hRc1, hLe2, hRe2, hLc2, hRc2]
    have hT : (SAff.toAff (⟨1, SAff.zeroE⟩ : SAff (2 ^ (k + 1 + 1)))) = ⟨1, (0, 0)⟩ := by
      simp only [SAff.toAff, SAff.zeroE_pair]
    have hsr : (SAff.toAff (⟨P.omega (k + 2), Expr.scale (2 * Cert.Online.tauR) (Expr.coord 0)⟩ :
        SAff (2 ^ (k + 1 + 1)))) = ⟨P.omega (k + 2), (2 * Cert.Online.tauR, 0)⟩ := by
      simp [SAff.toAff, Expr.pair, Pair.scale, Pair.absolute]
    have hR' : ((symState P k).emapS (embR k)).ret.toAff = (Cert.Online.subtree P (k + 1)).ret := hRr
    have hRe' : ((symState P k).emapS (embR k)).err.toAff = (Cert.Online.subtree P (k + 1)).err := hRe
    rw [hT, hsr, hR', hRe']
/-! #### Facts about the key used by the subtree bounds -/

theorem key_n {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) :
    t.n = n ∧ (n = 512 ∨ n = 1024) := by
  have hn : n = 512 ∨ n = 1024 := hS.key.deg
  refine ⟨?_, hn⟩
  unfold ExpandedKey.n; rw [hS.logn_eq]; unfold KeyDomain.logn
  rcases hn with rfl | rfl
  · rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]
  · rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log2_two_pow]

/-- Every leaf slot has a stored standard deviation `0 < 2^64/V ≤ σ₊` (from `ParamsValid.sigma`, `.delta`). -/
theorem slot_sigma {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (P : Cert.Online.Params)
    (hP : ParamsValid S t f g F G P) (slot : ℕ) (hs : slot < n) :
    0 < (2 : ℝ) ^ 64 / (t.leaves.getD slot 0 : ℝ) ∧ (2 : ℝ) ^ 64 / (t.leaves.getD slot 0 : ℝ) ≤ P.sigma := by
  obtain ⟨htn, hn⟩ := key_n hS
  have hn2 : 2 ≤ n := by rcases hn with rfl | rfl <;> norm_num
  obtain ⟨i, hi, hsl⟩ : ∃ i < 2 * n, Walk.stepSlot n i = slot := by
    by_cases h : slot < n / 2
    · refine ⟨n + 2 * (n / 2 - 1 - slot), by omega, ?_⟩
      unfold Walk.stepSlot Walk.stepPos
      simp only [show ¬ (n + 2 * (n / 2 - 1 - slot) < n) by omega, ↓reduceIte]
      omega
    · refine ⟨2 * (n / 2 - 1 - (slot - n / 2)), by omega, ?_⟩
      unfold Walk.stepSlot Walk.stepPos
      simp only [show 2 * (n / 2 - 1 - (slot - n / 2)) < n by omega, ↓reduceIte]
      omega
  have h1 := hP.sigma i hi
  have h2 := hP.delta i hi
  obtain ⟨-, -, hδ, -⟩ := hP.small
  unfold Walk.storedSigma at h1 h2
  rw [htn, hsl] at h1 h2
  refine ⟨?_, h1⟩
  have h0 : 0 ≤ (2 : ℝ) ^ 64 / (t.leaves.getD slot 0 : ℝ) := by positivity
  rcases h0.lt_or_eq with h0 | h0
  · exact h0
  · exfalso
    rw [← h0, zero_div, zero_sub, abs_neg, abs_one] at h2
    linarith

theorem subCoords_succ (t : ExpandedKey) (n : ℕ) (tree : Bool) (zl : Walk.History) (A : SubOut ℤ) (m : ℕ)
    (j : Fin m) : subCoords t n tree zl A m j.succ = subResid t n tree zl A j := rfl

theorem qGrid_err (d : ℤ) : |(qGrid d : ℝ) / 2 ^ 64 - (d : ℝ) / 12289| ≤ 6144 / 12289 / 2 ^ 64 := by
  have h := Math.Walk.qGrid_close d
  have e : (qGrid d : ℝ) / 2 ^ 64 - (d : ℝ) / 12289 = ((qGrid d : ℝ) - (d : ℝ) * 2 ^ 64 / 12289) / 2 ^ 64 := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem qGrid_pair_le (a b : ℝ) (ha : |a| ≤ 6144 / 12289 / 2 ^ 64) (hb : |b| ≤ 6144 / 12289 / 2 ^ 64) :
    a ^ 2 + b ^ 2 ≤ Cert.Online.tauR ^ 2 := by
  rw [tauR_sq]
  have h1 := sq_le_of_abs ha
  have h2 := sq_le_of_abs hb
  unfold Cert.Online.uR
  have : (6144 / 12289 / (2 : ℝ) ^ 64) ^ 2 ≤ (1 / 2 ^ 64) ^ 2 / 4 := by
    rw [div_pow, div_pow, div_pow]; norm_num
  linarith

/-- Signs of the circuit constants under `ParamsValid`. -/
theorem params_signs (S : Walk.Tables) (t : ExpandedKey) {n : ℕ} (f g F G : Poly n)
    (P : Cert.Online.Params) (hP : ParamsValid S t f g F G P) :
    0 ≤ P.k ∧ P.k ≤ 1 ∧ 0 ≤ P.rm ∧ 0 ≤ P.rp ∧ 0 ≤ P.sig := by
  obtain ⟨hJ, hδ0, hδ1, -, -, -⟩ := hP.small
  have hsJ : Real.sqrt P.J ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  refine ⟨P.k_nonneg hsJ, P.k_le_one hsJ, ?_, ?_, ?_⟩
  · unfold Cert.Online.Params.rm; apply div_nonneg zero_le_one; linarith
  · unfold Cert.Online.Params.rp; linarith
  · unfold Cert.Online.Params.sig; rw [hP.ws]; positivity

theorem gain_nonneg (P : Cert.Online.Params) {S : Walk.Tables} {t : ExpandedKey} {n : ℕ} {f g F G : Poly n}
    (hP : ParamsValid S t f g F G P) (m : ℕ) : 0 ≤ P.gain m := by
  obtain ⟨-, hk1, hrm, -, hsig⟩ := params_signs S t f g F G P hP
  unfold Cert.Online.Params.gain
  exact div_nonneg (mul_nonneg hrm (Real.sqrt_nonneg _)) (mul_nonneg hsig (by linarith))

theorem retGain_nonneg (P : Cert.Online.Params) {S : Walk.Tables} {t : ExpandedKey} {n : ℕ} {f g F G : Poly n}
    (hP : ParamsValid S t f g F G P) (m : ℕ) : 0 ≤ P.retGain m := by
  obtain ⟨hk0, -, -, hrp, hsig⟩ := params_signs S t f g F G P hP
  unfold Cert.Online.Params.retGain
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hrp) hsig) (Real.sqrt_nonneg _)

theorem ell_nonneg (P : Cert.Online.Params) {S : Walk.Tables} {t : ExpandedKey} {n : ℕ} {f g F G : Poly n}
    (hP : ParamsValid S t f g F G P) (m : ℕ) : 0 ≤ P.ell m := by
  obtain ⟨-, -, -, -, hE0, -⟩ := hP.small
  unfold Cert.Online.Params.ell; exact add_nonneg (Real.sqrt_nonneg _) hE0

/-- The leaf (`k = 0`) of eq. `eq:on-rec`. -/
theorem leaf_bound {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (P : Cert.Online.Params)
    (hP : ParamsValid S t f g F G P) (hG : Math.StoredTreeGain.GainParams S t f g F G P)
    (tree : Bool) (d p : ℕ) (hk : 0 + 1 + d = Nat.log2 n) (hp : p < 2 ^ d)
    (res : ℕ → ℤ) (tin : WalkPoly ℤ) (zl : Walk.History) :
    wnorm (2 ^ (0 + 1)) (walkTree (fxArith S t) n tree res zl 0 d p tin).ret ≤
        (sLeaf P).ret.ev (wnorm (2 ^ (0 + 1)) tin)
          (subCoords t n tree zl (walkTree (fxArith S t) n tree res zl 0 d p tin) (2 ^ (0 + 1))) ∧
      wdist (2 ^ (0 + 1)) (walkTree (fxArith S t) n tree res zl 0 d p tin).ret
          (walkTree (storedArith S t) n tree res zl 0 d p (toR tin)).ret ≤
        (sLeaf P).err.ev (wnorm (2 ^ (0 + 1)) tin)
          (subCoords t n tree zl (walkTree (fxArith S t) n tree res zl 0 d p tin) (2 ^ (0 + 1))) ∧
      subCenterErr t (walkTree (fxArith S t) n tree res zl 0 d p tin)
          (walkTree (storedArith S t) n tree res zl 0 d p (toR tin)) ≤
        (sLeaf P).center.ev (wnorm (2 ^ (0 + 1)) tin)
          (subCoords t n tree zl (walkTree (fxArith S t) n tree res zl 0 d p tin) (2 ^ (0 + 1))) := by
  obtain ⟨L, hn2, hlog, -, -, -, hnL, -⟩ := MultiplierError.me_setup hS
  have hdL : d = L := by omega
  have hpL : p < n / 2 := by rw [hn2, ← hdL]; exact hp
  obtain ⟨slot, hslot⟩ : ∃ s, s = if tree then n / 2 + p else p := ⟨_, rfl⟩
  have hsl : slot < n := by rw [hslot]; split_ifs <;> omega
  have hpos : (if tree then slot - n / 2 else slot) = p := by rw [hslot]; cases tree <;> simp
  obtain ⟨hσ0, hσ1⟩ := slot_sigma hS P hP slot hsl
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (2 : ℝ) ^ 64 / (t.leaves.getD slot 0 : ℝ) := ⟨_, rfl⟩
  rw [← hσ] at hσ0 hσ1
  set x := subCoords t n tree zl (walkTree (fxArith S t) n tree res zl 0 d p tin) (2 ^ (0 + 1)) with hxdef
  have hx0 : x 0 = 1 := rfl
  have hx1 : σ * x 1 = (zl (2 * (n / 2 - 1 - p)) : ℝ) -
      ((tin 0 + qGrid (res (leafCoord n p)) : ℤ) : ℝ) / 2 ^ 64 := by
    have : x 1 = subResid t n tree zl (walkTree (fxArith S t) n tree res zl 0 d p tin) 0 := rfl
    rw [this]
    simp only [subResid, walkTree, fxArith, List.getD_cons_zero]
    rw [← hslot, hpos, ← hσ, Nat.zero_mod, add_zero, mul_div_cancel₀ _ hσ0.ne']
  have hx2 : σ * x 2 = (zl (2 * (n / 2 - 1 - p) + 1) : ℝ) -
      ((tin 1 + qGrid (res (leafCoord n p + n / 2)) : ℤ) : ℝ) / 2 ^ 64 := by
    have : x 2 = subResid t n tree zl (walkTree (fxArith S t) n tree res zl 0 d p tin) 1 := rfl
    rw [this]
    simp only [subResid, walkTree, fxArith, List.getD_cons_succ, List.getD_cons_zero]
    rw [← hslot, hpos, ← hσ, mul_div_cancel₀ _ hσ0.ne']
  have hd0 := qGrid_err (res (leafCoord n p))
  have hd1 := qGrid_err (res (leafCoord n p + n / 2))
  have hτ := tauR_nonneg
  have hw2 : ∀ y : WalkPoly ℝ, Math.WalkError.wnormR (2 ^ (0 + 1)) y = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
    intro y; unfold Math.WalkError.wnormR; norm_num [Finset.sum_range_succ]
  refine ⟨?_, ?_, ?_⟩
  · -- return norm
    simp only [sLeaf, SAff.ev, Expr.eval, zero_mul, zero_add, sq_abs]
    unfold wnorm
    rw [hw2]
    simp only [toR, walkTree, fxArith, ↓reduceIte, one_ne_zero]
    have e : (((tin 0 + qGrid (res (leafCoord n p)) - zl (2 * (n / 2 - 1 - p)) * 2 ^ 64 : ℤ) : ℝ) / 2 ^ 64) ^ 2 +
        (((tin 1 + qGrid (res (leafCoord n p + n / 2)) - zl (2 * (n / 2 - 1 - p) + 1) * 2 ^ 64 : ℤ) : ℝ) / 2 ^ 64) ^ 2
        = σ ^ 2 * (x 1 ^ 2 + x 2 ^ 2) := by
      have a1 : σ ^ 2 * x 1 ^ 2 = (σ * x 1) ^ 2 := by ring
      have a2 : σ ^ 2 * x 2 ^ 2 = (σ * x 2) ^ 2 := by ring
      rw [mul_add, a1, a2, hx1, hx2]; push_cast; ring
    rw [e, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ0.le]
    exact mul_le_mul_of_nonneg_right hσ1 (Real.sqrt_nonneg _)
  · -- return error
    simp only [sLeaf]
    rw [SAff.ev_cst _ _ _ hx0]
    unfold wdist
    rw [hw2]
    simp only [toR, walkTree, fxArith, storedArith, exactArith, ↓reduceIte, one_ne_zero]
    rw [Real.sqrt_le_left hτ]
    refine le_trans (le_of_eq ?_) (qGrid_pair_le _ _ hd0 hd1)
    push_cast; ring
  · -- center error, through the stored gain at a leaf
    simp only [sLeaf]
    rw [SAff.ev_scale, SAff.ev_cst _ _ _ hx0]
    set δ : WalkPoly ℝ := fun i => if i = 0 then
        (qGrid (res (leafCoord n p)) : ℝ) / 2 ^ 64 - (res (leafCoord n p) : ℝ) / 12289
      else (qGrid (res (leafCoord n p + n / 2)) : ℝ) / 2 ^ 64 - (res (leafCoord n p + n / 2) : ℝ) / 12289
      with hδ
    have hg := Math.StoredTreeGain.stored_gain hS P hG res tree 0 d p hk hp zl
      (fun i => toR tin i + δ i) (toR tin)
    have hce : subCenterErr t (walkTree (fxArith S t) n tree res zl 0 d p tin)
        (walkTree (storedArith S t) n tree res zl 0 d p (toR tin)) =
        Math.StoredTreeGain.centerDiff t (walkTree (storedArith S t) n tree res zl 0 d p (fun i => toR tin i + δ i))
          (walkTree (storedArith S t) n tree res zl 0 d p (toR tin)) := by
      simp only [subCenterErr, Math.StoredTreeGain.centerDiff, Math.StoredTreeGain.centerDiffBy,
        Math.StoredTreeGain.leafSigma, walkTree, fxArith, storedArith, exactArith, List.zip_cons_cons,
        List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hδ, toR,
        ↓reduceIte, one_ne_zero]
      congr 1
      push_cast; ring
    rw [hce]
    refine le_trans hg ?_
    rw [show (2 : ℕ) ^ (0 + 1) = 2 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (gain_nonneg P hP 2)
    have hw2' : Math.StoredTreeGain.wnormR 2 (fun i => toR tin i + δ i - toR tin i) =
        Real.sqrt (δ 0 ^ 2 + δ 1 ^ 2) := by
      unfold Math.StoredTreeGain.wnormR; norm_num [Finset.sum_range_succ]
    rw [hw2', Real.sqrt_le_left hτ]
    simp only [hδ, ↓reduceIte, one_ne_zero]
    exact qGrid_pair_le _ _ hd0 hd1
/-! #### Helpers for the induction step of eq. `eq:on-rec` -/

theorem wR_congr (m : ℕ) (a b : WalkPoly ℝ) (h : ∀ i < m, a i = b i) : wnormR m a = wnormR m b := by
  unfold wnormR; congr 2
  apply Finset.sum_congr rfl; intro i hi; rw [h i (Finset.mem_range.1 hi)]

theorem wR_add_le (m : ℕ) (a b : WalkPoly ℝ) :
    wnormR m (fun i => a i + b i) ≤ wnormR m a + wnormR m b := by
  unfold wnormR
  have hc : (0 : ℝ) ≤ 2 / m := by positivity
  have hm := Math.Sensitivity.mink (Finset.range m) (fun _ => 1) a b (fun _ _ => zero_le_one)
  simp only [mul_one] at hm
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_mul hc, ← mul_add]
  exact mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _)

theorem wR_neg (m : ℕ) (a : WalkPoly ℝ) : wnormR m (fun i => -a i) = wnormR m a := by
  unfold wnormR; simp only [neg_sq]

theorem wR_sub_le (m : ℕ) (a b : WalkPoly ℝ) :
    wnormR m a ≤ wnormR m b + wnormR m (fun i => a i - b i) := by
  have := wR_add_le m b (fun i => a i - b i)
  simp only [add_sub_cancel] at this
  exact this

theorem hyp_mono {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ a') (h2 : b ≤ b') :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (a' ^ 2 + b' ^ 2) := by
  apply Real.sqrt_le_sqrt
  have := mul_le_mul h1 h1 ha (by linarith)
  have := mul_le_mul h2 h2 hb (by linarith)
  nlinarith

theorem hyp_add (a b c d : ℝ) :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  have h := mink2 a b c d (Real.sqrt (a ^ 2 + b ^ 2)) (Real.sqrt (c ^ 2 + d ^ 2)) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by positivity)]) (by rw [Real.sq_sqrt (by positivity)])
  rw [Real.sqrt_le_left (by positivity)]
  exact h

theorem zip_map_sum {α β : Type} (G : α × β → ℝ) (d1 : α) (d2 : β) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      ((l1.zip l2).map G).sum = ∑ j ∈ Finset.range l1.length, G (l1.getD j d1, l2.getD j d2)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ', zip_map_sum G d1 d2 l1 l2 (by simpa using h)]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem list_sq_nonneg {γ : Type} (l : List γ) (F : γ → ℝ) : 0 ≤ (l.map fun v => F v ^ 2).sum :=
  List.sum_nonneg (fun y hy => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy; exact sq_nonneg _)

theorem subCenterErr_append (t : ExpandedKey) (A RA LA : SubOut ℤ) (B RB LB : SubOut ℝ)
    (hA : A.visits = RA.visits ++ LA.visits) (hB : B.visits = RB.visits ++ LB.visits)
    (hl : RA.visits.length = RB.visits.length) :
    subCenterErr t A B = Real.sqrt (subCenterErr t RA RB ^ 2 + subCenterErr t LA LB ^ 2) := by
  unfold subCenterErr
  rw [hA, hB, List.zip_append hl, List.map_append, List.sum_append,
    Real.sq_sqrt (list_sq_nonneg _ _), Real.sq_sqrt (list_sq_nonneg _ _)]

/-- Center error against a second stored run (triangle inequality in stored standard deviations). -/
theorem subCenterErr_tri (t : ExpandedKey) (RA : SubOut ℤ) (RB' RB : SubOut ℝ) (N : ℕ)
    (h1 : RA.visits.length = N) (h2 : RB'.visits.length = N) (h3 : RB.visits.length = N)
    (hs : ∀ j < N, (RA.visits.getD j ⟨0, 0, 0⟩).slot = (RB'.visits.getD j ⟨0, 0, 0⟩).slot) :
    subCenterErr t RA RB ≤ subCenterErr t RA RB' + Math.StoredTreeGain.centerDiff t RB' RB := by
  unfold subCenterErr Math.StoredTreeGain.centerDiff Math.StoredTreeGain.centerDiffBy
  rw [zip_map_sum _ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _ (by rw [h1, h3]),
    zip_map_sum _ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _ (by rw [h1, h2]),
    zip_map_sum _ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _ (by rw [h2, h3]), h1, h2]
  have hm := Math.Sensitivity.mink (Finset.range N) (fun _ => 1)
    (fun j => (((RA.visits.getD j ⟨0, 0, 0⟩).center : ℝ) / 2 ^ 64 - (RB'.visits.getD j ⟨0, 0, 0⟩).center) /
      ((2 : ℝ) ^ 64 / (t.leaves.getD (RA.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ)))
    (fun j => ((RB'.visits.getD j ⟨0, 0, 0⟩).center - (RB.visits.getD j ⟨0, 0, 0⟩).center) /
      ((2 : ℝ) ^ 64 / (t.leaves.getD (RA.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ)))
    (fun _ _ => zero_le_one)
  simp only [mul_one] at hm
  have e1 : ∀ j ∈ Finset.range N,
      ((((RA.visits.getD j ⟨0, 0, 0⟩).center : ℝ) / 2 ^ 64 - (RB.visits.getD j ⟨0, 0, 0⟩).center) /
        ((2 : ℝ) ^ 64 / (t.leaves.getD (RA.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ))) ^ 2 =
      ((((RA.visits.getD j ⟨0, 0, 0⟩).center : ℝ) / 2 ^ 64 - (RB'.visits.getD j ⟨0, 0, 0⟩).center) /
        ((2 : ℝ) ^ 64 / (t.leaves.getD (RA.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ)) +
        ((RB'.visits.getD j ⟨0, 0, 0⟩).center - (RB.visits.getD j ⟨0, 0, 0⟩).center) /
        ((2 : ℝ) ^ 64 / (t.leaves.getD (RA.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ))) ^ 2 := by
    intro j _; congr 1; ring
  have e2 : ∀ j ∈ Finset.range N,
      (((RB'.visits.getD j ⟨0, 0, 0⟩).center - (RB.visits.getD j ⟨0, 0, 0⟩).center) /
        Math.StoredTreeGain.leafSigma t (RB'.visits.getD j ⟨0, 0, 0⟩).slot) ^ 2 =
      (((RB'.visits.getD j ⟨0, 0, 0⟩).center - (RB.visits.getD j ⟨0, 0, 0⟩).center) /
        ((2 : ℝ) ^ 64 / (t.leaves.getD (RA.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ))) ^ 2 := by
    intro j hj
    rw [← hs j (Finset.mem_range.1 hj)]; rfl
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  exact hm

/-- The residuals of the stored run against the fixed-point residuals plus the center error. -/
theorem residNorm_le (t : ExpandedKey) (n : ℕ) (tree : Bool) (zl : Walk.History) (A : SubOut ℤ) (B : SubOut ℝ)
    (M : ℕ) (h1 : A.visits.length = M) (h2 : B.visits.length = M)
    (hs : ∀ j < M, (A.visits.getD j ⟨0, 0, 0⟩).slot = (B.visits.getD j ⟨0, 0, 0⟩).slot) :
    Math.StoredTreeGain.residNorm t n tree zl B M ≤
      (Expr.energy (List.finRange M)).eval (subCoords t n tree zl A M) + subCenterErr t A B := by
  rw [Math.ErrorCircuit.energy_eval, ← Fin.sum_univ_def]
  have e0 : ∑ i : Fin M, subCoords t n tree zl A M i.succ ^ 2 =
      ∑ j ∈ Finset.range M, subResid t n tree zl A j ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun j => subResid t n tree zl A j ^ 2) M
  rw [e0]
  unfold subCenterErr Math.StoredTreeGain.residNorm
  rw [zip_map_sum _ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _ (by rw [h1, h2]), h1]
  have hm := Math.Sensitivity.mink (Finset.range M) (fun _ => 1)
    (fun j => subResid t n tree zl A j)
    (fun j => (((A.visits.getD j ⟨0, 0, 0⟩).center : ℝ) / 2 ^ 64 - (B.visits.getD j ⟨0, 0, 0⟩).center) /
      ((2 : ℝ) ^ 64 / (t.leaves.getD (A.visits.getD j ⟨0, 0, 0⟩).slot 0 : ℝ)))
    (fun _ _ => zero_le_one)
  simp only [mul_one] at hm
  refine le_trans (le_of_eq ?_) hm
  congr 1
  apply Finset.sum_congr rfl; intro j hj
  have hsj := hs j (Finset.mem_range.1 hj)
  simp only [Math.StoredTreeGain.storedResid, subResid, Math.StoredTreeGain.leafSigma, ← hsj]
  congr 1; ring

theorem embR_succ (k : ℕ) (j : Fin (2 ^ (k + 1))) :
    embR k j.succ = Fin.succ ⟨j.val, by have := j.2; rw [pow_succ_two]; omega⟩ := by
  apply Fin.ext; simp [embR]

theorem embL_succ (k : ℕ) (j : Fin (2 ^ (k + 1))) :
    embL k j.succ = Fin.succ ⟨2 ^ (k + 1) + j.val, by have := j.2; rw [pow_succ_two]; omega⟩ := by
  unfold embL
  rw [if_neg (by simp)]
  apply Fin.ext; simp; ring

theorem coords_embR (t : ExpandedKey) (n : ℕ) (tree : Bool) (zl : Walk.History) (A RA LA : SubOut ℤ) (k : ℕ)
    (hA : A.visits = RA.visits ++ LA.visits) (hR : RA.visits.length = 2 ^ (k + 1)) :
    (fun i => subCoords t n tree zl A (2 ^ (k + 1 + 1)) (embR k i)) = subCoords t n tree zl RA (2 ^ (k + 1)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rw [embR_succ, subCoords_succ, subCoords_succ]
    simp only [subResid, hA]
    rw [List.getD_append _ _ _ _ (by rw [hR]; exact j.2)]

theorem coords_embL (t : ExpandedKey) (n : ℕ) (tree : Bool) (zl : Walk.History) (A RA LA : SubOut ℤ) (k : ℕ)
    (hA : A.visits = RA.visits ++ LA.visits) (hR : RA.visits.length = 2 ^ (k + 1)) :
    (fun i => subCoords t n tree zl A (2 ^ (k + 1 + 1)) (embL k i)) = subCoords t n tree zl LA (2 ^ (k + 1)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rw [embL_succ, subCoords_succ, subCoords_succ]
    simp only [subResid, hA]
    rw [List.getD_append_right _ _ _ _ (by rw [hR]; omega), hR,
      show 2 ^ (k + 1) + j.val - 2 ^ (k + 1) = j.val by omega,
      show (2 ^ (k + 1) + j.val) % 2 = j.val % 2 by
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        generalize (j : ℕ) = jj; omega]

theorem hyp3 (a1 a2 b1 b2 c1 c2 : ℝ) :
    Real.sqrt ((a1 + b1 + c1) ^ 2 + (a2 + b2 + c2) ^ 2) ≤
      Real.sqrt (a1 ^ 2 + a2 ^ 2) + Real.sqrt (b1 ^ 2 + b2 ^ 2) + Real.sqrt (c1 ^ 2 + c2 ^ 2) := by
  have h1 := hyp_add (a1 + b1) (a2 + b2) c1 c2
  have h2 := hyp_add a1 a2 b1 b2
  linarith

theorem hyp_scale (c a b : ℝ) (hc : 0 ≤ c) :
    Real.sqrt ((c * a) ^ 2 + (c * b) ^ 2) = c * Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [show (c * a) ^ 2 + (c * b) ^ 2 = c ^ 2 * (a ^ 2 + b ^ 2) by ring, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc]

theorem hyp_comm (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) = Real.sqrt (b ^ 2 + a ^ 2) := by rw [add_comm]

theorem le_hyp_left (a b : ℝ) (ha : 0 ≤ a) : a ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Real.le_sqrt ha (by positivity)]; nlinarith [sq_nonneg b]

/-- The real-number core of the induction step of eq. `eq:on-rec`. -/
theorem step_real (T τ ω ℓ pmv mgv g Rg aU aV aρ bUR bVR bVL bρR bρL nb1 nb2 sR sL TR TL UR VR VL
    ρR' ρL' cdR cdL DL D0 D1 mE E ρ errv Bret B1 B2 B3 : ℝ)
    (hT : 0 ≤ T) (hτ : 0 ≤ τ) (hω : 0 ≤ ω) (hℓ : 0 ≤ ℓ) (hpm : 0 ≤ pmv) (hg : 0 ≤ g) (hRg : 0 ≤ Rg)
    (haU : 0 ≤ aU) (haV : 0 ≤ aV) (haρ : 0 ≤ aρ)
    (hbρR : 0 ≤ bρR) (hbρL : 0 ≤ bρL) (hbVR : 0 ≤ bVR) (hbVL : 0 ≤ bVL)
    (hnb1 : 0 ≤ nb1) (hnb2 : 0 ≤ nb2) (hsR0 : 0 ≤ sR) (hsL0 : 0 ≤ sL) (hTR0 : 0 ≤ TR) (hTL0 : 0 ≤ TL)
    (hUR0 : 0 ≤ UR) (hVR0 : 0 ≤ VR) (hVL0 : 0 ≤ VL) (hρR0 : 0 ≤ ρR') (hρL0 : 0 ≤ ρL')
    (hcdR0 : 0 ≤ cdR) (hcdL0 : 0 ≤ cdL) (hD00 : 0 ≤ D0) (hD10 : 0 ≤ D1) (hDL0 : 0 ≤ DL)
    (hiso : Real.sqrt (nb2 ^ 2 + nb1 ^ 2) = T)
    (hsR : sR ≤ ω * T + 2 * τ) (hsL : sL ≤ τ)
    (hTR : TR ≤ nb2 + sR) (hTL : TL ≤ nb1 + sL + (ℓ * UR + pmv))
    (iUR : UR ≤ aU * TR + bUR) (iVR : VR ≤ aV * TR + bVR) (iVL : VL ≤ aV * TL + bVL)
    (iρR : ρR' ≤ aρ * TR + bρR) (iρL : ρL' ≤ aρ * TL + bρL)
    (hDL : DL ≤ τ + pmv + ℓ * (VR + sR))
    (hcdR : cdR ≤ g * sR) (hcdL : cdL ≤ g * DL)
    (hρ : ρ ≤ Real.sqrt ((ρR' + cdR) ^ 2 + (ρL' + cdL) ^ 2))
    (hD0 : D0 ≤ VL + sL) (hD1 : D1 ≤ VR + sR)
    (hmE : mE ≤ ω * UR + mgv)
    (herr : errv ≤ mE + Real.sqrt (D0 ^ 2 + D1 ^ 2))
    (hret : Bret ≤ Rg * (E + ρ) + errv)
    (hB1 : Real.sqrt ((ω * T + 2 * τ) ^ 2 + (τ + (ℓ * (aU * (T + (ω * T + 2 * τ)) + bUR) + pmv)) ^ 2) ≤ B1)
    (hB2 : Real.sqrt (τ ^ 2 + (ω * T + 2 * τ) ^ 2) ≤ B2)
    (hB3 : Real.sqrt ((ω * T + 2 * τ) ^ 2 +
      (τ + ℓ * ((ω * T + 2 * τ) + (aV * (T + (ω * T + 2 * τ)) + bVR)) + pmv) ^ 2) ≤ B3) :
    ρ ≤ aρ * (T + B1) + Real.sqrt (bρL ^ 2 + bρR ^ 2) + g * B3 ∧
      errv ≤ B2 + aV * (T + B1) + Real.sqrt (bVL ^ 2 + bVR ^ 2) + (ω * (aU * (T + (ω * T + 2 * τ)) + bUR) + mgv) ∧
      Bret ≤ Rg * (E + (aρ * (T + B1) + Real.sqrt (bρL ^ 2 + bρR ^ 2) + g * B3)) +
        (B2 + aV * (T + B1) + Real.sqrt (bVL ^ 2 + bVR ^ 2) + (ω * (aU * (T + (ω * T + 2 * τ)) + bUR) + mgv)) := by
  set sRv := ω * T + 2 * τ with hsRv
  have hsRv0 : 0 ≤ sRv := by positivity
  have hnb2T : nb2 ≤ T := by rw [← hiso]; exact le_hyp_left _ _ hnb2
  have hnb1T : nb1 ≤ T := by rw [← hiso, hyp_comm]; exact le_hyp_left _ _ hnb1
  have hTR' : TR ≤ T + sRv := by linarith
  have huo : UR ≤ aU * (T + sRv) + bUR := le_trans iUR (by linarith [mul_le_mul_of_nonneg_left hTR' haU])
  have hvo : VR ≤ aV * (T + sRv) + bVR := le_trans iVR (by linarith [mul_le_mul_of_nonneg_left hTR' haV])
  have hTL' : TL ≤ nb1 + (τ + (ℓ * (aU * (T + sRv) + bUR) + pmv)) := by
    linarith [mul_le_mul_of_nonneg_left huo hℓ]
  -- K
  have hK : Real.sqrt (TR ^ 2 + TL ^ 2) ≤ T + B1 := by
    have h1 : Real.sqrt (TR ^ 2 + TL ^ 2) ≤
        Real.sqrt ((nb2 + sRv) ^ 2 + (nb1 + (τ + (ℓ * (aU * (T + sRv) + bUR) + pmv))) ^ 2) :=
      hyp_mono hTR0 hTL0 (by linarith) hTL'
    have h2 := hyp_add nb2 nb1 sRv (τ + (ℓ * (aU * (T + sRv) + bUR) + pmv))
    rw [hiso] at h2
    linarith
  have hKs : Real.sqrt (TL ^ 2 + TR ^ 2) ≤ T + B1 := by rw [hyp_comm]; exact hK
  -- X
  have hX : DL ≤ τ + ℓ * (sRv + (aV * (T + sRv) + bVR)) + pmv := by
    have := mul_le_mul_of_nonneg_left (add_le_add hvo hsR) hℓ
    linarith
  -- center
  have hc : ρ ≤ aρ * (T + B1) + Real.sqrt (bρL ^ 2 + bρR ^ 2) + g * B3 := by
    have h1 : Real.sqrt ((ρR' + cdR) ^ 2 + (ρL' + cdL) ^ 2) ≤
        Real.sqrt ((aρ * TR + bρR + g * sRv) ^ 2 + (aρ * TL + bρL + g * (τ + ℓ * (sRv + (aV * (T + sRv) + bVR)) + pmv)) ^ 2) := by
      apply hyp_mono (by positivity) (by positivity)
      · have : cdR ≤ g * sRv := le_trans hcdR (mul_le_mul_of_nonneg_left hsR hg)
        linarith
      · have : cdL ≤ g * (τ + ℓ * (sRv + (aV * (T + sRv) + bVR)) + pmv) :=
          le_trans hcdL (mul_le_mul_of_nonneg_left hX hg)
        linarith
    have h2 := hyp3 (aρ * TR) (aρ * TL) bρR bρL (g * sRv) (g * (τ + ℓ * (sRv + (aV * (T + sRv) + bVR)) + pmv))
    rw [hyp_scale _ _ _ haρ, hyp_scale _ _ _ hg, hyp_comm bρR] at h2
    have h3 : aρ * Real.sqrt (TR ^ 2 + TL ^ 2) ≤ aρ * (T + B1) := mul_le_mul_of_nonneg_left hK haρ
    have h4 : g * Real.sqrt (sRv ^ 2 + (τ + ℓ * (sRv + (aV * (T + sRv) + bVR)) + pmv) ^ 2) ≤ g * B3 :=
      mul_le_mul_of_nonneg_left hB3 hg
    linarith
  -- error
  have he : errv ≤ B2 + aV * (T + B1) + Real.sqrt (bVL ^ 2 + bVR ^ 2) + (ω * (aU * (T + sRv) + bUR) + mgv) := by
    have h1 : Real.sqrt (D0 ^ 2 + D1 ^ 2) ≤
        Real.sqrt ((aV * TL + bVL + τ) ^ 2 + (aV * TR + bVR + sRv) ^ 2) :=
      hyp_mono hD00 hD10 (by linarith) (by linarith)
    have h2 := hyp3 (aV * TL) (aV * TR) bVL bVR τ sRv
    rw [hyp_scale _ _ _ haV] at h2
    have h3 : aV * Real.sqrt (TL ^ 2 + TR ^ 2) ≤ aV * (T + B1) := mul_le_mul_of_nonneg_left hKs haV
    have h4 : mE ≤ ω * (aU * (T + sRv) + bUR) + mgv := le_trans hmE (by linarith [mul_le_mul_of_nonneg_left huo hω])
    linarith
  refine ⟨hc, he, ?_⟩
  have := mul_le_mul_of_nonneg_left (add_le_add_left hc E) hRg
  linarith
/-! #### The induction step of eq. `eq:on-rec` -/

theorem symState_WF (P : Cert.Online.Params) (hσ : 0 ≤ P.sigma) (hg : ∀ m, 0 ≤ P.gain m)
    (hR : ∀ m, 0 ≤ P.retGain m) (hω : ∀ lm, 0 ≤ P.omega lm) (hl : ∀ m, 0 ≤ P.ell m) :
    ∀ k, (symState P k).WF
  | 0 => by
    have hτ := tauR_nonneg
    refine ⟨⟨le_rfl, hσ, trivial, trivial⟩, SAff.WF_cst hτ, SAff.WF_scale (hg 2) (SAff.WF_cst hτ)⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := symState_WF P hσ hg hR hω hl k
    have hτ := tauR_nonneg
    have hRr := SAff.WF_emapA (embR k) h1
    have hRe := SAff.WF_emapA (embR k) h2
    have hRc := SAff.WF_emapA (embR k) h3
    have hLe := SAff.WF_emapA (embL k) h2
    have hLc := SAff.WF_emapA (embL k) h3
    have hT : (⟨1, SAff.zeroE⟩ : SAff (2 ^ (k + 1 + 1))).WF := ⟨zero_le_one, le_rfl, trivial⟩
    have hsr : (⟨P.omega (k + 2), Expr.scale (2 * Cert.Online.tauR) (Expr.coord 0)⟩ :
        SAff (2 ^ (k + 1 + 1))).WF := ⟨hω _, by positivity, trivial⟩
    have hpm : (SAff.cst (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else Cert.Online.tauR * (1 + P.ell (2 ^ (k + 2)))) :
        SAff (2 ^ (k + 1 + 1))).WF := SAff.WF_cst (by split_ifs <;> [exact hτ; exact mul_nonneg hτ (by linarith [hl (2 ^ (k + 2))])])
    have hmg : (SAff.cst (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else 2 * Cert.Online.tauR) :
        SAff (2 ^ (k + 1 + 1))).WF := SAff.WF_cst (by split_ifs <;> linarith)
    have hodd := SAff.WF_add hT hsr
    have huo := SAff.WF_compose hRr hodd
    have hvo := SAff.WF_compose hRe hodd
    have hprod := SAff.WF_add (SAff.WF_scale (hl (2 ^ (k + 2))) huo) hpm
    have hK := SAff.WF_add hT (SAff.WF_bracket hsr (SAff.WF_add (SAff.WF_cst hτ) hprod))
    have hX := SAff.WF_add (SAff.WF_add (SAff.WF_cst hτ) (SAff.WF_scale (hl (2 ^ (k + 2))) (SAff.WF_add hsr hvo))) hpm
    have hmerge := SAff.WF_add (SAff.WF_scale (hω (k + 2)) huo) hmg
    have herr := SAff.WF_add (SAff.WF_add (SAff.WF_add (SAff.WF_bracket (SAff.WF_cst hτ) hsr)
      (SAff.WF_scale hRe.1 hK)) (⟨le_rfl, hLe.2, hRe.2⟩ : SAff.WF (SAff.fixedE (Expr.hyp _ _)))) hmerge
    have hcen := SAff.WF_add (SAff.WF_add (SAff.WF_scale hRc.1 hK)
      (⟨le_rfl, hLc.2, hRc.2⟩ : SAff.WF (SAff.fixedE (Expr.hyp _ _))))
      (SAff.WF_scale (hg (2 ^ (k + 2) / 2)) (SAff.WF_bracket hsr hX))
    have hen : (SAff.fixedE (Expr.energy (List.finRange (2 ^ (k + 1 + 1))))).WF :=
      ⟨le_rfl, Math.ErrorCircuit.energy_WF _⟩
    have hret := SAff.WF_add (SAff.WF_scale (hR (2 ^ (k + 2))) (SAff.WF_add hen hcen)) herr
    exact ⟨hret, herr, hcen⟩

/-- The three bounds of eq. `eq:on-rec` for one subtree position, for every input and history. -/
def Bnd (S : Walk.Tables) (t : ExpandedKey) (n : ℕ) (tree : Bool) (k d p : ℕ)
    (st : SState (2 ^ (k + 1))) : Prop :=
  ∀ (res : ℕ → ℤ) (tin : WalkPoly ℤ) (zl : Walk.History),
    wnorm (2 ^ (k + 1)) (walkTree (fxArith S t) n tree res zl k d p tin).ret ≤
        st.ret.ev (wnorm (2 ^ (k + 1)) tin) (subCoords t n tree zl (walkTree (fxArith S t) n tree res zl k d p tin) (2 ^ (k + 1))) ∧
      wdist (2 ^ (k + 1)) (walkTree (fxArith S t) n tree res zl k d p tin).ret
          (walkTree (storedArith S t) n tree res zl k d p (toR tin)).ret ≤
        st.err.ev (wnorm (2 ^ (k + 1)) tin) (subCoords t n tree zl (walkTree (fxArith S t) n tree res zl k d p tin) (2 ^ (k + 1))) ∧
      subCenterErr t (walkTree (fxArith S t) n tree res zl k d p tin)
          (walkTree (storedArith S t) n tree res zl k d p (toR tin)) ≤
        st.center.ev (wnorm (2 ^ (k + 1)) tin) (subCoords t n tree zl (walkTree (fxArith S t) n tree res zl k d p tin) (2 ^ (k + 1)))

theorem storedCorrect_sub (S : Walk.Tables) (t : ExpandedKey) (m d p : ℕ) (a b : WalkPoly ℝ) (i : ℕ) :
    storedCorrect S t m d p a i - storedCorrect S t m d p b i =
      storedCorrect S t m d p (fun j => a j - b j) i := by
  simp only [storedCorrect, slotMul, cmul]; split_ifs <;> ring

theorem exMerge_sub (m : ℕ) (f0 f1 g0 g1 : WalkPoly ℝ) (i : ℕ) :
    exMerge m f0 f1 i - exMerge m g0 g1 i = exMerge m (fun j => f0 j - g0 j) (fun j => f1 j - g1 j) i := by
  simp only [exMerge, exMergeSlot]; split_ifs <;> ring

theorem wR_sign (m : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) (v : WalkPoly ℝ) :
    wnormR m (fun i => s * v i) = wnormR m v := by
  unfold wnormR; congr 2; apply Finset.sum_congr rfl; intro i _
  rcases hs with rfl | rfl <;> ring

theorem wR_stg (m : ℕ) (x : WalkPoly ℝ) : Math.StoredTreeGain.wnormR m x = wnormR m x := rfl

theorem pow_half' (k : ℕ) : 2 ^ (k + 2) / 2 = 2 ^ (k + 1) := Math.Walk.mw_pow_half k

theorem storedArith_eq (S : Walk.Tables) (t : ExpandedKey) :
    storedArith S t = exactArith (storedCorrect S t) (storedRoot t) := rfl

/-! Components of `sLevel` (definitionally its `let`s). -/
section Comp
open SAff
variable (P : Cert.Online.Params) (lm M : ℕ) (cR : SState M)
noncomputable def cSr : SAff M := ⟨P.omega lm, Expr.scale (2 * Cert.Online.tauR) (Expr.coord 0)⟩
noncomputable def cPm : SAff M :=
  cst (if 2 ^ lm = 4 then Cert.Online.tauR else Cert.Online.tauR * (1 + P.ell (2 ^ lm)))
noncomputable def cOdd : SAff M := add ⟨1, zeroE⟩ (cSr P lm M)
noncomputable def cUo : SAff M := compose cR.ret (cOdd P lm M)
noncomputable def cVo : SAff M := compose cR.err (cOdd P lm M)
noncomputable def cProd : SAff M := add (scale (P.ell (2 ^ lm)) (cUo P lm M cR)) (cPm P lm M)
noncomputable def cK : SAff M := add ⟨1, zeroE⟩ (bracket (cSr P lm M) (add (cst Cert.Online.tauR) (cProd P lm M cR)))
noncomputable def cX : SAff M :=
  add (add (cst Cert.Online.tauR) (scale (P.ell (2 ^ lm)) (add (cSr P lm M) (cVo P lm M cR)))) (cPm P lm M)
noncomputable def cMg : SAff M :=
  add (scale (P.omega lm) (cUo P lm M cR)) (cst (if 2 ^ lm = 4 then Cert.Online.tauR else 2 * Cert.Online.tauR))

theorem sLevel_err (cL : SState M) : (sLevel P lm M cR cL).err =
    add (add (add (bracket (cst Cert.Online.tauR) (cSr P lm M)) (scale cR.err.slope (cK P lm M cR)))
      (fixedE (Expr.hyp cL.err.base cR.err.base))) (cMg P lm M cR) := rfl
theorem sLevel_center (cL : SState M) : (sLevel P lm M cR cL).center =
    add (add (scale cR.center.slope (cK P lm M cR)) (fixedE (Expr.hyp cL.center.base cR.center.base)))
      (scale (P.gain (2 ^ lm / 2)) (bracket (cSr P lm M) (cX P lm M cR))) := rfl
theorem sLevel_ret (cL : SState M) : (sLevel P lm M cR cL).ret =
    add (scale (P.retGain (2 ^ lm)) (add (fixedE (Expr.energy (List.finRange M))) (sLevel P lm M cR cL).center))
      (sLevel P lm M cR cL).err := rfl
end Comp

theorem ev_T {M : ℕ} (T : ℝ) (x : Fin (M + 1) → ℝ) : (⟨1, SAff.zeroE⟩ : SAff M).ev T x = T := by
  simp [SAff.ev, SAff.zeroE, Expr.eval]

theorem ev_cSr (P : Cert.Online.Params) (lm M : ℕ) (T : ℝ) (x : Fin (M + 1) → ℝ) (hx : x 0 = 1) :
    (cSr P lm M).ev T x = P.omega lm * T + 2 * Cert.Online.tauR := by
  simp [cSr, SAff.ev, Expr.eval, hx]

/-- The induction step. -/
theorem step_bound {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (P : Cert.Online.Params)
    (hP : ParamsValid S t f g F G P) (hG : Math.StoredTreeGain.GainParams S t f g F G P)
    (tree : Bool) (k d p : ℕ) (hk : k + 1 + 1 + d = Nat.log2 n) (hp : p < 2 ^ d)
    (ihR : Bnd S t n tree k (d + 1) (2 * p + 1) (symState P k))
    (ihL : Bnd S t n tree k (d + 1) (2 * p) (symState P k)) :
    Bnd S t n tree (k + 1) d p (symState P (k + 1)) := by
  intro res tin zl
  obtain ⟨L, hn2, hlog, -, -, hL9, hnL, -⟩ := MultiplierError.me_setup hS
  have hlm' : k + 2 ≤ 10 := by omega
  have hlogP : P.logn = L + 1 := by
    have h1 := hP.logn.1
    rw [hnL] at h1
    exact Nat.pow_right_injective (le_refl 2) h1
  have hd : 2 ^ (k + 2) = n / 2 ^ d := by
    rw [hnL, Nat.pow_div (by omega) (by norm_num)]; congr 1; omega
  have h4 : 4 ≤ 2 ^ (k + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨hk0, hk1, hrm, hrp, hsig⟩ := params_signs S t f g F G P hP
  have hτ := tauR_nonneg
  have hω : ∀ lm, 0 ≤ P.omega lm := hP.small.2.2.2.2.2
  have hσ : 0 ≤ P.sigma := le_trans (slot_sigma hS P hP 0 (by rw [hnL]; positivity)).1.le
    (slot_sigma hS P hP 0 (by rw [hnL]; positivity)).2
  obtain ⟨hWr, hWe, hWc⟩ := symState_WF P hσ (gain_nonneg P hP) (retGain_nonneg P hP) hω (ell_nonneg P hP) k
  have hPω := hP.omega (k + 2) (by omega) (by omega)
  -- the runs
  obtain ⟨stA, hstA⟩ : ∃ s, s = fxSplit S (2 ^ (k + 2)) tin := ⟨_, rfl⟩
  obtain ⟨RA, hRA⟩ : ∃ R, R = walkTree (fxArith S t) n tree res zl k (d + 1) (2 * p + 1) stA.2 := ⟨_, rfl⟩
  obtain ⟨ps, hps⟩ : ∃ q, q = if tree then 2 ^ d - 1 - p else p := ⟨_, rfl⟩
  have hpsl : ps < 2 ^ d := by rw [hps]; split_ifs <;> omega
  obtain ⟨corrA, hcA⟩ : ∃ c, c = fxCorrect S t (2 ^ (k + 2)) d ps RA.ret := ⟨_, rfl⟩
  obtain ⟨tLA, htLA⟩ : ∃ f' : WalkPoly ℤ,
      f' = fun i => if tree then stA.1 i - corrA i else stA.1 i + corrA i := ⟨_, rfl⟩
  obtain ⟨LA, hLA⟩ : ∃ L', L' = walkTree (fxArith S t) n tree res zl k (d + 1) (2 * p) tLA := ⟨_, rfl⟩
  obtain ⟨rLA, hrLA⟩ : ∃ f' : WalkPoly ℤ,
      f' = fun i => if tree then LA.ret i + corrA i else LA.ret i - corrA i := ⟨_, rfl⟩
  have hAv : (walkTree (fxArith S t) n tree res zl (k + 1) d p tin).visits = RA.visits ++ LA.visits := by
    subst hstA hRA hps hcA htLA hLA; rfl
  have hAr : (walkTree (fxArith S t) n tree res zl (k + 1) d p tin).ret = fxMerge S (2 ^ (k + 2)) rLA RA.ret := by
    subst hstA hRA hps hcA htLA hLA hrLA; rfl
  obtain ⟨β, hβ⟩ : ∃ b, b = exSplit (2 ^ (k + 2)) (toR tin) := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ R, R = walkTree (storedArith S t) n tree res zl k (d + 1) (2 * p + 1) β.2 := ⟨_, rfl⟩
  obtain ⟨corrB, hcB⟩ : ∃ c, c = storedCorrect S t (2 ^ (k + 2)) d ps RB.ret := ⟨_, rfl⟩
  obtain ⟨tLB, htLB⟩ : ∃ f' : WalkPoly ℝ,
      f' = fun i => if tree then β.1 i - corrB i else β.1 i + corrB i := ⟨_, rfl⟩
  obtain ⟨LB, hLB⟩ : ∃ L', L' = walkTree (storedArith S t) n tree res zl k (d + 1) (2 * p) tLB := ⟨_, rfl⟩
  obtain ⟨rLB, hrLB⟩ : ∃ f' : WalkPoly ℝ,
      f' = fun i => if tree then LB.ret i + corrB i else LB.ret i - corrB i := ⟨_, rfl⟩
  have hBv : (walkTree (storedArith S t) n tree res zl (k + 1) d p (toR tin)).visits = RB.visits ++ LB.visits := by
    subst hβ hRB hps hcB htLB hLB; rfl
  have hBr : (walkTree (storedArith S t) n tree res zl (k + 1) d p (toR tin)).ret = exMerge (2 ^ (k + 2)) rLB RB.ret := by
    subst hβ hRB hps hcB htLB hLB hrLB; rfl
  obtain ⟨RB', hRB'⟩ : ∃ R, R = walkTree (storedArith S t) n tree res zl k (d + 1) (2 * p + 1) (toR stA.2) := ⟨_, rfl⟩
  obtain ⟨LB', hLB'⟩ : ∃ R, R = walkTree (storedArith S t) n tree res zl k (d + 1) (2 * p) (toR tLA) := ⟨_, rfl⟩
  -- lengths, slots, return cancellation
  have lRA : RA.visits.length = 2 ^ (k + 1) := by rw [hRA, Math.Walk.walkTree_len]
  have lLA : LA.visits.length = 2 ^ (k + 1) := by rw [hLA, Math.Walk.walkTree_len]
  have lRB : RB.visits.length = 2 ^ (k + 1) := by rw [hRB, Math.Walk.walkTree_len]
  have lRB' : RB'.visits.length = 2 ^ (k + 1) := by rw [hRB', Math.Walk.walkTree_len]
  have lLB : LB.visits.length = 2 ^ (k + 1) := by rw [hLB, Math.Walk.walkTree_len]
  have lLB' : LB'.visits.length = 2 ^ (k + 1) := by rw [hLB', Math.Walk.walkTree_len]
  have slR : ∀ j < 2 ^ (k + 1), (RA.visits.getD j ⟨0, 0, 0⟩).slot = (RB'.visits.getD j ⟨0, 0, 0⟩).slot := by
    intro j hj
    rw [hRA, hRB', (Math.Walk.walkTree_visit_coord _ _ _ _ _ _ _ _ _ _ j hj).2,
      (Math.Walk.walkTree_visit_coord _ _ _ _ _ _ _ _ _ _ j hj).2]
  have slL : ∀ j < 2 ^ (k + 1), (LA.visits.getD j ⟨0, 0, 0⟩).slot = (LB'.visits.getD j ⟨0, 0, 0⟩).slot := by
    intro j hj
    rw [hLA, hLB', (Math.Walk.walkTree_visit_coord _ _ _ _ _ _ _ _ _ _ j hj).2,
      (Math.Walk.walkTree_visit_coord _ _ _ _ _ _ _ _ _ _ j hj).2]
  have canR : ∀ i < 2 ^ (k + 1), RB'.ret i - RB.ret i = toR stA.2 i - β.2 i := by
    intro i hi
    rw [hRB', hRB, storedArith_eq, Math.Walk.walk_return_cancellation _ _ _ _ _ _ _ _ _ _ i hi,
      Math.Walk.walk_return_cancellation _ _ _ _ _ _ _ _ _ _ i hi]
    ring
  have canL : ∀ i < 2 ^ (k + 1), LB'.ret i - LB.ret i = toR tLA i - tLB i := by
    intro i hi
    rw [hLB', hLB, storedArith_eq, Math.Walk.walk_return_cancellation _ _ _ _ _ _ _ _ _ _ i hi,
      Math.Walk.walk_return_cancellation _ _ _ _ _ _ _ _ _ _ i hi]
    ring
  -- induction hypotheses
  obtain ⟨iUR, iVR, iρR⟩ := ihR res stA.2 zl
  rw [← hRA] at iUR iVR iρR
  rw [← hRB'] at iVR iρR
  obtain ⟨iUL, iVL, iρL⟩ := ihL res tLA zl
  rw [← hLA] at iUL iVL iρL
  rw [← hLB'] at iVL iρL
  -- parent coordinates
  set x := subCoords t n tree zl (walkTree (fxArith S t) n tree res zl (k + 1) d p tin) (2 ^ (k + 1 + 1)) with hx
  have hx0 : x 0 = 1 := rfl
  have xR : (fun i => x (embR k i)) = subCoords t n tree zl RA (2 ^ (k + 1)) :=
    coords_embR t n tree zl _ RA LA k hAv lRA
  have xL : (fun i => x (embL k i)) = subCoords t n tree zl LA (2 ^ (k + 1)) :=
    coords_embL t n tree zl _ RA LA k hAv lRA
  -- real quantities
  obtain ⟨T, hT⟩ : ∃ T, T = wnorm (2 ^ (k + 2)) tin := ⟨_, rfl⟩
  have eT : wnorm (2 ^ (k + 1 + 1)) tin = T := hT.symm
  rw [eT]
  have hT0 : 0 ≤ T := by rw [hT]; exact wnormR_nonneg _ _
  obtain ⟨cR, hcR⟩ : ∃ c, c = (symState P k).emapS (embR k) := ⟨_, rfl⟩
  obtain ⟨cL, hcL⟩ : ∃ c, c = (symState P k).emapS (embL k) := ⟨_, rfl⟩
  have hsym : symState P (k + 1) = sLevel P (k + 2) (2 ^ (k + 1 + 1)) cR cL := by rw [hcR, hcL]; rfl
  rw [hsym]
  have hℓ : 0 ≤ P.ell (2 ^ (k + 2)) := ell_nonneg P hP _
  have hω0 : 0 ≤ P.omega (k + 2) := hω _
  have hg0 : 0 ≤ P.gain (2 ^ (k + 1)) := gain_nonneg P hP _
  have hR0 : 0 ≤ P.retGain (2 ^ (k + 2)) := retGain_nonneg P hP _
  have hpm0 : 0 ≤ (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else Cert.Online.tauR * (1 + P.ell (2 ^ (k + 2)))) := by
    split_ifs <;> [exact hτ; exact mul_nonneg hτ (by linarith)]
  have bR : ∀ e : Expr (2 ^ (k + 1)), (emap (embR k) e).eval x = e.eval (subCoords t n tree zl RA (2 ^ (k + 1))) := by
    intro e; rw [emap_eval, xR]
  have bL : ∀ e : Expr (2 ^ (k + 1)), (emap (embL k) e).eval x = e.eval (subCoords t n tree zl LA (2 ^ (k + 1))) := by
    intro e; rw [emap_eval, xL]
  -- evaluated components
  have evSr := ev_cSr P (k + 2) (2 ^ (k + 1 + 1)) T x hx0
  have evOdd : (cOdd P (k + 2) (2 ^ (k + 1 + 1))).ev T x = T + (P.omega (k + 2) * T + 2 * Cert.Online.tauR) := by
    simp only [cOdd, SAff.ev_add, ev_T, evSr]
  have evPm : (cPm P (k + 2) (2 ^ (k + 1 + 1))).ev T x =
      (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else Cert.Online.tauR * (1 + P.ell (2 ^ (k + 2)))) := by
    simp only [cPm]; rw [SAff.ev_cst _ _ _ hx0]
  have evUo : (cUo P (k + 2) (2 ^ (k + 1 + 1)) cR).ev T x =
      (symState P k).ret.slope * (T + (P.omega (k + 2) * T + 2 * Cert.Online.tauR)) +
        (symState P k).ret.base.eval (subCoords t n tree zl RA (2 ^ (k + 1))) := by
    rw [hcR]; simp only [cUo, SAff.ev_compose, evOdd, SState.emapS, SAff.emapA, bR]
  have evVo : (cVo P (k + 2) (2 ^ (k + 1 + 1)) cR).ev T x =
      (symState P k).err.slope * (T + (P.omega (k + 2) * T + 2 * Cert.Online.tauR)) +
        (symState P k).err.base.eval (subCoords t n tree zl RA (2 ^ (k + 1))) := by
    rw [hcR]; simp only [cVo, SAff.ev_compose, evOdd, SState.emapS, SAff.emapA, bR]
  have evProd : (cProd P (k + 2) (2 ^ (k + 1 + 1)) cR).ev T x =
      P.ell (2 ^ (k + 2)) * ((symState P k).ret.slope * (T + (P.omega (k + 2) * T + 2 * Cert.Online.tauR)) +
        (symState P k).ret.base.eval (subCoords t n tree zl RA (2 ^ (k + 1)))) +
      (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else Cert.Online.tauR * (1 + P.ell (2 ^ (k + 2)))) := by
    simp only [cProd, SAff.ev_add, SAff.ev_scale, evUo, evPm]
  have evX : (cX P (k + 2) (2 ^ (k + 1 + 1)) cR).ev T x =
      Cert.Online.tauR + P.ell (2 ^ (k + 2)) * ((P.omega (k + 2) * T + 2 * Cert.Online.tauR) +
        ((symState P k).err.slope * (T + (P.omega (k + 2) * T + 2 * Cert.Online.tauR)) +
          (symState P k).err.base.eval (subCoords t n tree zl RA (2 ^ (k + 1))))) +
      (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else Cert.Online.tauR * (1 + P.ell (2 ^ (k + 2)))) := by
    simp only [cX, SAff.ev_add, SAff.ev_scale, evSr, evVo, evPm]; rw [SAff.ev_cst _ _ _ hx0]
  have evMg : (cMg P (k + 2) (2 ^ (k + 1 + 1)) cR).ev T x =
      P.omega (k + 2) * ((symState P k).ret.slope * (T + (P.omega (k + 2) * T + 2 * Cert.Online.tauR)) +
        (symState P k).ret.base.eval (subCoords t n tree zl RA (2 ^ (k + 1)))) +
      (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else 2 * Cert.Online.tauR) := by
    simp only [cMg, SAff.ev_add, SAff.ev_scale, evUo]; rw [SAff.ev_cst _ _ _ hx0]
  have evK : (cK P (k + 2) (2 ^ (k + 1 + 1)) cR).ev T x = T + (SAff.bracket (cSr P (k + 2) (2 ^ (k + 1 + 1)))
      (SAff.add (SAff.cst Cert.Online.tauR) (cProd P (k + 2) (2 ^ (k + 1 + 1)) cR))).ev T x := by
    simp only [cK, SAff.ev_add, ev_T]
  have hB1 := SAff.hyp_le_bracket (cSr P (k + 2) (2 ^ (k + 1 + 1)))
      (SAff.add (SAff.cst Cert.Online.tauR) (cProd P (k + 2) (2 ^ (k + 1 + 1)) cR)) T hT0 x
  rw [evSr, SAff.ev_add, SAff.ev_cst _ _ _ hx0, evProd] at hB1
  have hB2 := SAff.hyp_le_bracket (SAff.cst Cert.Online.tauR) (cSr P (k + 2) (2 ^ (k + 1 + 1))) T hT0 x
  rw [evSr, SAff.ev_cst _ _ _ hx0] at hB2
  have hB3 := SAff.hyp_le_bracket (cSr P (k + 2) (2 ^ (k + 1 + 1))) (cX P (k + 2) (2 ^ (k + 1 + 1)) cR) T hT0 x
  rw [evSr, evX] at hB3
  -- primitives
  obtain ⟨hsL, hsR⟩ := fxSplit_error S P (k + 2) (by omega) hlm' hPω tin
  rw [← hstA, ← hβ, pow_half'] at hsL hsR
  rw [← hT] at hsR
  obtain ⟨hiso, -⟩ := exSplit_isometry (2 ^ (k + 2)) h4 ⟨k + 2, rfl⟩ (toR tin)
  rw [← hβ, pow_half'] at hiso
  have hiso' : Real.sqrt (wnormR (2 ^ (k + 1)) β.2 ^ 2 + wnormR (2 ^ (k + 1)) β.1 ^ 2) = T := by
    rw [add_comm, hiso, hT]; exact Real.sqrt_sq (wnormR_nonneg _ _)
  have hc := fxCorrect_error hS P hP (k + 2) d ps (by omega) hd hpsl RA.ret (toR RA.ret)
  rw [pow_half', ← hcA] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hpmv' : Cert.Online.tauR * (1 + if k + 2 = 2 then 0 else P.ell (2 ^ (k + 2))) =
      (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else Cert.Online.tauR * (1 + P.ell (2 ^ (k + 2)))) := by
    by_cases hk2 : k = 0
    · subst hk2; norm_num
    · rw [if_neg (by omega), if_neg]
      intro h4'
      have : 2 ^ 3 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  rw [hpmv'] at hc1
  have hm := fxMerge_error S P (k + 2) (by omega) hlm' hPω rLA RA.ret
  rw [pow_half'] at hm
  have hmgv' : (if k + 2 = 2 then Cert.Online.tauR else 2 * Cert.Online.tauR) =
      (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else 2 * Cert.Online.tauR) := by
    by_cases hk2 : k = 0
    · subst hk2; norm_num
    · rw [if_neg (by omega), if_neg]
      intro h4'
      have : 2 ^ 3 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  rw [hmgv'] at hm
  -- norms of the pieces
  have hTR : wnorm (2 ^ (k + 1)) stA.2 ≤ wnormR (2 ^ (k + 1)) β.2 + wdist (2 ^ (k + 1)) stA.2 β.2 :=
    wR_sub_le _ _ _
  have hst1 : wnorm (2 ^ (k + 1)) stA.1 ≤ wnormR (2 ^ (k + 1)) β.1 + wdist (2 ^ (k + 1)) stA.1 β.1 :=
    wR_sub_le _ _ _
  have hcorr : wnorm (2 ^ (k + 1)) corrA ≤ P.ell (2 ^ (k + 2)) * wnorm (2 ^ (k + 1)) RA.ret +
      (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else Cert.Online.tauR * (1 + P.ell (2 ^ (k + 2)))) := by
    have := wR_sub_le (2 ^ (k + 1)) (toR corrA) (storedCorrect S t (2 ^ (k + 2)) d ps (toR RA.ret))
    unfold wnorm wdist at *
    linarith
  obtain ⟨sg, hsg⟩ : ∃ s : ℝ, s = if tree then -1 else 1 := ⟨_, rfl⟩
  have hsg1 : sg = 1 ∨ sg = -1 := by rw [hsg]; split_ifs <;> simp
  have htL : ∀ i, toR tLA i = toR stA.1 i + sg * toR corrA i := by
    intro i; rw [htLA, hsg]; cases tree <;> simp [toR] <;> ring
  have hTL : wnorm (2 ^ (k + 1)) tLA ≤ wnormR (2 ^ (k + 1)) β.1 + wdist (2 ^ (k + 1)) stA.1 β.1 +
      (P.ell (2 ^ (k + 2)) * wnorm (2 ^ (k + 1)) RA.ret +
        (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else Cert.Online.tauR * (1 + P.ell (2 ^ (k + 2))))) := by
    have e := wR_congr (2 ^ (k + 1)) (toR tLA) (fun i => toR stA.1 i + sg * toR corrA i) (fun i _ => htL i)
    have a := wR_add_le (2 ^ (k + 1)) (toR stA.1) (fun i => sg * toR corrA i)
    rw [wR_sign _ sg hsg1] at a
    show wnormR _ (toR tLA) ≤ _
    rw [e]
    simp only [wnorm, wdist] at hst1 hcorr ⊢
    linarith
  have hD1 : wnormR (2 ^ (k + 1)) (fun i => toR RA.ret i - RB.ret i) ≤
      wdist (2 ^ (k + 1)) RA.ret RB'.ret + wdist (2 ^ (k + 1)) stA.2 β.2 := by
    have e := wR_congr (2 ^ (k + 1)) (fun i => toR RA.ret i - RB.ret i)
      (fun i => (toR RA.ret i - RB'.ret i) + (toR stA.2 i - β.2 i)) (fun i hi => by
        have := canR i hi; linarith)
    rw [e]; exact wR_add_le _ _ _
  have hΔL : wnormR (2 ^ (k + 1)) (fun i => toR tLA i - tLB i) ≤
      Cert.Online.tauR + (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else Cert.Online.tauR * (1 + P.ell (2 ^ (k + 2)))) +
        P.ell (2 ^ (k + 2)) * (wdist (2 ^ (k + 1)) RA.ret RB'.ret + wdist (2 ^ (k + 1)) stA.2 β.2) := by
    have e := wR_congr (2 ^ (k + 1)) (fun i => toR tLA i - tLB i)
      (fun i => (toR stA.1 i - β.1 i) + sg * ((toR corrA i - storedCorrect S t (2 ^ (k + 2)) d ps (toR RA.ret) i) +
        storedCorrect S t (2 ^ (k + 2)) d ps (fun j => toR RA.ret j - RB.ret j) i)) (fun i _ => by
        rw [← storedCorrect_sub, htL, htLB, hcB, hsg]; cases tree <;> simp <;> ring)
    rw [e]
    have a1 := wR_add_le (2 ^ (k + 1)) (fun i => toR stA.1 i - β.1 i)
      (fun i => sg * ((toR corrA i - storedCorrect S t (2 ^ (k + 2)) d ps (toR RA.ret) i) +
        storedCorrect S t (2 ^ (k + 2)) d ps (fun j => toR RA.ret j - RB.ret j) i))
    rw [wR_sign _ sg hsg1] at a1
    have a2 := wR_add_le (2 ^ (k + 1)) (fun i => toR corrA i - storedCorrect S t (2 ^ (k + 2)) d ps (toR RA.ret) i)
      (fun i => storedCorrect S t (2 ^ (k + 2)) d ps (fun j => toR RA.ret j - RB.ret j) i)
    have a3 := (fxCorrect_error hS P hP (k + 2) d ps (by omega) hd hpsl RA.ret
      (fun j => toR RA.ret j - RB.ret j)).2
    rw [pow_half'] at a3
    have a4 := mul_le_mul_of_nonneg_left hD1 hℓ
    unfold wdist at hc1 hsL
    linarith
  -- center errors
  have hce := subCenterErr_append t (walkTree (fxArith S t) n tree res zl (k + 1) d p tin) RA LA
    (walkTree (storedArith S t) n tree res zl (k + 1) d p (toR tin)) RB LB hAv hBv (by rw [lRA, lRB])
  have hcrR := subCenterErr_tri t RA RB' RB _ lRA lRB' lRB slR
  have hcrL := subCenterErr_tri t LA LB' LB _ lLA lLB' lLB slL
  have hp1 : 2 * p + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
  have hp0 : 2 * p < 2 ^ (d + 1) := by rw [pow_succ]; omega
  have hgR := Math.StoredTreeGain.stored_gain hS P hG res tree k (d + 1) (2 * p + 1) (by omega) hp1 zl
    (toR stA.2) β.2
  rw [← hRB', ← hRB, wR_stg] at hgR
  have hgL := Math.StoredTreeGain.stored_gain hS P hG res tree k (d + 1) (2 * p) (by omega) hp0 zl
    (toR tLA) tLB
  rw [← hLB', ← hLB, wR_stg] at hgL
  have hρ : subCenterErr t (walkTree (fxArith S t) n tree res zl (k + 1) d p tin)
      (walkTree (storedArith S t) n tree res zl (k + 1) d p (toR tin)) ≤
      Real.sqrt ((subCenterErr t RA RB' + Math.StoredTreeGain.centerDiff t RB' RB) ^ 2 +
        (subCenterErr t LA LB' + Math.StoredTreeGain.centerDiff t LB' LB) ^ 2) := by
    rw [hce]; exact hyp_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hcrR hcrL
  -- return error
  have herr0 : wdist (2 ^ (k + 1 + 1)) (walkTree (fxArith S t) n tree res zl (k + 1) d p tin).ret
      (walkTree (storedArith S t) n tree res zl (k + 1) d p (toR tin)).ret ≤
      wdist (2 ^ (k + 2)) (fxMerge S (2 ^ (k + 2)) rLA RA.ret) (exMerge (2 ^ (k + 2)) (toR rLA) (toR RA.ret)) +
        Real.sqrt (wnormR (2 ^ (k + 1)) (fun i => toR rLA i - rLB i) ^ 2 +
          wnormR (2 ^ (k + 1)) (fun i => toR RA.ret i - RB.ret i) ^ 2) := by
    rw [hAr, hBr]
    unfold wdist
    show wnormR (2 ^ (k + 2)) _ ≤ _
    have e := wR_congr (2 ^ (k + 2)) (fun i => toR (fxMerge S (2 ^ (k + 2)) rLA RA.ret) i - exMerge (2 ^ (k + 2)) rLB RB.ret i)
      (fun i => (toR (fxMerge S (2 ^ (k + 2)) rLA RA.ret) i - exMerge (2 ^ (k + 2)) (toR rLA) (toR RA.ret) i) +
        exMerge (2 ^ (k + 2)) (fun j => toR rLA j - rLB j) (fun j => toR RA.ret j - RB.ret j) i)
      (fun i _ => by rw [← exMerge_sub]; ring)
    rw [e]
    refine le_trans (wR_add_le _ _ _) (add_le_add le_rfl (le_of_eq ?_))
    have hmi := exMerge_isometry (2 ^ (k + 2)) h4 ⟨k + 2, rfl⟩ (fun j => toR rLA j - rLB j)
      (fun j => toR RA.ret j - RB.ret j)
    rw [pow_half'] at hmi
    rw [← hmi, Real.sqrt_sq (wnormR_nonneg _ _)]
  have hD0 : wnormR (2 ^ (k + 1)) (fun i => toR rLA i - rLB i) ≤
      wdist (2 ^ (k + 1)) LA.ret LB'.ret + wdist (2 ^ (k + 1)) stA.1 β.1 := by
    have e := wR_congr (2 ^ (k + 1)) (fun i => toR rLA i - rLB i)
      (fun i => (toR LA.ret i - LB'.ret i) + (toR stA.1 i - β.1 i)) (fun i hi => by
        have c := canL i hi
        rw [htLB, htLA] at c
        rw [hrLA, hrLB]
        cases tree <;> simp [toR] at c ⊢ <;> linarith)
    rw [e]; exact wR_add_le _ _ _
  -- return norm
  have hret : wnorm (2 ^ (k + 1 + 1)) (walkTree (fxArith S t) n tree res zl (k + 1) d p tin).ret ≤
      P.retGain (2 ^ (k + 2)) * ((Expr.energy (List.finRange (2 ^ (k + 1 + 1)))).eval x +
        subCenterErr t (walkTree (fxArith S t) n tree res zl (k + 1) d p tin)
          (walkTree (storedArith S t) n tree res zl (k + 1) d p (toR tin))) +
      wdist (2 ^ (k + 1 + 1)) (walkTree (fxArith S t) n tree res zl (k + 1) d p tin).ret
        (walkTree (storedArith S t) n tree res zl (k + 1) d p (toR tin)).ret := by
    have h1 := wR_sub_le (2 ^ (k + 1 + 1)) (toR (walkTree (fxArith S t) n tree res zl (k + 1) d p tin).ret)
      (walkTree (storedArith S t) n tree res zl (k + 1) d p (toR tin)).ret
    have h2 := Math.StoredTreeGain.stored_return_gain hS P hG res tree (k + 1) d p hk hp zl (toR tin)
    rw [wR_stg] at h2
    have h3 := residNorm_le t n tree zl (walkTree (fxArith S t) n tree res zl (k + 1) d p tin)
      (walkTree (storedArith S t) n tree res zl (k + 1) d p (toR tin)) (2 ^ (k + 1 + 1))
      (Math.Walk.walkTree_len _ _ _ _ _ _ _ _ _) (Math.Walk.walkTree_len _ _ _ _ _ _ _ _ _)
      (fun j hj => by
        rw [(Math.Walk.walkTree_visit_coord _ _ _ _ _ _ _ _ _ _ j hj).2,
          (Math.Walk.walkTree_visit_coord _ _ _ _ _ _ _ _ _ _ j hj).2])
    have hRg : P.retGain (2 ^ (k + 1 + 1)) = P.retGain (2 ^ (k + 2)) := rfl
    rw [hRg] at h2
    have h4' := mul_le_mul_of_nonneg_left h3 hR0
    unfold wnorm wdist
    linarith
  -- assemble
  have hslope : ∀ (f : SAff (2 ^ (k + 1))), (f.emapA (embR k)).slope = f.slope := fun f => rfl
  have cRs : cR.ret.slope = (symState P k).ret.slope ∧ cR.err.slope = (symState P k).err.slope ∧
      cR.center.slope = (symState P k).center.slope := by rw [hcR]; exact ⟨rfl, rfl, rfl⟩
  have cRb : cR.err.base.eval x = (symState P k).err.base.eval (subCoords t n tree zl RA (2 ^ (k + 1))) ∧
      cR.center.base.eval x = (symState P k).center.base.eval (subCoords t n tree zl RA (2 ^ (k + 1))) := by
    rw [hcR]; exact ⟨bR _, bR _⟩
  have cLb : cL.err.base.eval x = (symState P k).err.base.eval (subCoords t n tree zl LA (2 ^ (k + 1))) ∧
      cL.center.base.eval x = (symState P k).center.base.eval (subCoords t n tree zl LA (2 ^ (k + 1))) := by
    rw [hcL]; exact ⟨bL _, bL _⟩
  have evC : (sLevel P (k + 2) (2 ^ (k + 1 + 1)) cR cL).center.ev T x =
      (symState P k).center.slope * (T + (SAff.bracket (cSr P (k + 2) (2 ^ (k + 1 + 1)))
        (SAff.add (SAff.cst Cert.Online.tauR) (cProd P (k + 2) (2 ^ (k + 1 + 1)) cR))).ev T x) +
      Real.sqrt ((symState P k).center.base.eval (subCoords t n tree zl LA (2 ^ (k + 1))) ^ 2 +
        (symState P k).center.base.eval (subCoords t n tree zl RA (2 ^ (k + 1))) ^ 2) +
      P.gain (2 ^ (k + 1)) * (SAff.bracket (cSr P (k + 2) (2 ^ (k + 1 + 1))) (cX P (k + 2) (2 ^ (k + 1 + 1)) cR)).ev T x := by
    rw [sLevel_center]
    simp only [SAff.ev_add, SAff.ev_scale, SAff.ev_fixedE, Expr.eval, evK, cRs.2.2, cRb.2, cLb.2, pow_half']
  have evE : (sLevel P (k + 2) (2 ^ (k + 1 + 1)) cR cL).err.ev T x =
      (SAff.bracket (SAff.cst Cert.Online.tauR) (cSr P (k + 2) (2 ^ (k + 1 + 1)))).ev T x +
      (symState P k).err.slope * (T + (SAff.bracket (cSr P (k + 2) (2 ^ (k + 1 + 1)))
        (SAff.add (SAff.cst Cert.Online.tauR) (cProd P (k + 2) (2 ^ (k + 1 + 1)) cR))).ev T x) +
      Real.sqrt ((symState P k).err.base.eval (subCoords t n tree zl LA (2 ^ (k + 1))) ^ 2 +
        (symState P k).err.base.eval (subCoords t n tree zl RA (2 ^ (k + 1))) ^ 2) +
      (P.omega (k + 2) * ((symState P k).ret.slope * (T + (P.omega (k + 2) * T + 2 * Cert.Online.tauR)) +
        (symState P k).ret.base.eval (subCoords t n tree zl RA (2 ^ (k + 1)))) +
      (if 2 ^ (k + 2) = 4 then Cert.Online.tauR else 2 * Cert.Online.tauR)) := by
    rw [sLevel_err]
    simp only [SAff.ev_add, SAff.ev_scale, SAff.ev_fixedE, Expr.eval, evK, evMg, cRs.2.1, cRb.1, cLb.1]
  have evR : (sLevel P (k + 2) (2 ^ (k + 1 + 1)) cR cL).ret.ev T x =
      P.retGain (2 ^ (k + 2)) * ((Expr.energy (List.finRange (2 ^ (k + 1 + 1)))).eval x +
        (sLevel P (k + 2) (2 ^ (k + 1 + 1)) cR cL).center.ev T x) +
      (sLevel P (k + 2) (2 ^ (k + 1 + 1)) cR cL).err.ev T x := by
    rw [sLevel_ret]
    simp only [SAff.ev_add, SAff.ev_scale, SAff.ev_fixedE]
  simp only [SAff.ev] at iUR iVR iρR iUL iVL iρL
  obtain ⟨c1, c2, c3⟩ := step_real (T := T) (τ := Cert.Online.tauR) (ω := P.omega (k + 2))
    (ℓ := P.ell (2 ^ (k + 2)))
    (pmv := if 2 ^ (k + 2) = 4 then Cert.Online.tauR else Cert.Online.tauR * (1 + P.ell (2 ^ (k + 2))))
    (mgv := if 2 ^ (k + 2) = 4 then Cert.Online.tauR else 2 * Cert.Online.tauR)
    (g := P.gain (2 ^ (k + 1))) (Rg := P.retGain (2 ^ (k + 2)))
    (aU := (symState P k).ret.slope) (aV := (symState P k).err.slope) (aρ := (symState P k).center.slope)
    (bUR := (symState P k).ret.base.eval (subCoords t n tree zl RA (2 ^ (k + 1))))
    (bVR := (symState P k).err.base.eval (subCoords t n tree zl RA (2 ^ (k + 1))))
    (bVL := (symState P k).err.base.eval (subCoords t n tree zl LA (2 ^ (k + 1))))
    (bρR := (symState P k).center.base.eval (subCoords t n tree zl RA (2 ^ (k + 1))))
    (bρL := (symState P k).center.base.eval (subCoords t n tree zl LA (2 ^ (k + 1))))
    (nb1 := wnormR (2 ^ (k + 1)) β.1) (nb2 := wnormR (2 ^ (k + 1)) β.2)
    (sR := wdist (2 ^ (k + 1)) stA.2 β.2) (sL := wdist (2 ^ (k + 1)) stA.1 β.1)
    (TR := wnorm (2 ^ (k + 1)) stA.2) (TL := wnorm (2 ^ (k + 1)) tLA) (UR := wnorm (2 ^ (k + 1)) RA.ret)
    (VR := wdist (2 ^ (k + 1)) RA.ret RB'.ret) (VL := wdist (2 ^ (k + 1)) LA.ret LB'.ret)
    (ρR' := subCenterErr t RA RB') (ρL' := subCenterErr t LA LB')
    (cdR := Math.StoredTreeGain.centerDiff t RB' RB) (cdL := Math.StoredTreeGain.centerDiff t LB' LB)
    (DL := wnormR (2 ^ (k + 1)) (fun i => toR tLA i - tLB i))
    (D0 := wnormR (2 ^ (k + 1)) (fun i => toR rLA i - rLB i))
    (D1 := wnormR (2 ^ (k + 1)) (fun i => toR RA.ret i - RB.ret i))
    (mE := wdist (2 ^ (k + 2)) (fxMerge S (2 ^ (k + 2)) rLA RA.ret) (exMerge (2 ^ (k + 2)) (toR rLA) (toR RA.ret)))
    (E := (Expr.energy (List.finRange (2 ^ (k + 1 + 1)))).eval x)
    (ρ := subCenterErr t (walkTree (fxArith S t) n tree res zl (k + 1) d p tin)
      (walkTree (storedArith S t) n tree res zl (k + 1) d p (toR tin)))
    (errv := wdist (2 ^ (k + 1 + 1)) (walkTree (fxArith S t) n tree res zl (k + 1) d p tin).ret
      (walkTree (storedArith S t) n tree res zl (k + 1) d p (toR tin)).ret)
    (Bret := wnorm (2 ^ (k + 1 + 1)) (walkTree (fxArith S t) n tree res zl (k + 1) d p tin).ret)
    (B1 := (SAff.bracket (cSr P (k + 2) (2 ^ (k + 1 + 1)))
        (SAff.add (SAff.cst Cert.Online.tauR) (cProd P (k + 2) (2 ^ (k + 1 + 1)) cR))).ev T x)
    (B2 := (SAff.bracket (SAff.cst Cert.Online.tauR) (cSr P (k + 2) (2 ^ (k + 1 + 1)))).ev T x)
    (B3 := (SAff.bracket (cSr P (k + 2) (2 ^ (k + 1 + 1))) (cX P (k + 2) (2 ^ (k + 1 + 1)) cR)).ev T x)
    hT0 hτ hω0 hℓ hpm0 hg0 hR0 hWr.1 hWe.1 hWc.1
    (Math.ErrorCircuit.eval_nonneg _ hWc.2 _) (Math.ErrorCircuit.eval_nonneg _ hWc.2 _)
    (Math.ErrorCircuit.eval_nonneg _ hWe.2 _) (Math.ErrorCircuit.eval_nonneg _ hWe.2 _)
    (wnormR_nonneg _ _) (wnormR_nonneg _ _) (wnormR_nonneg _ _) (wnormR_nonneg _ _)
    (wnormR_nonneg _ _) (wnormR_nonneg _ _) (wnormR_nonneg _ _) (wnormR_nonneg _ _) (wnormR_nonneg _ _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (wnormR_nonneg _ _) (wnormR_nonneg _ _) (wnormR_nonneg _ _)
    hiso' hsR hsL hTR hTL iUR iVR iVL iρR iρL hΔL hgR hgL hρ hD0 hD1 hm herr0 hret hB1 hB2 hB3
  refine ⟨?_, ?_, ?_⟩
  · rw [evR, evC, evE]; exact c3
  · rw [evE]; exact c2
  · rw [evC]; exact c1
/-- eq. `eq:on-rec` at every subtree position (induction over the height). -/
theorem bnd_all {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (P : Cert.Online.Params)
    (hP : ParamsValid S t f g F G P) (hG : Math.StoredTreeGain.GainParams S t f g F G P) (tree : Bool) :
    ∀ k d p, k + 1 + d = Nat.log2 n → p < 2 ^ d → Bnd S t n tree k d p (symState P k) := by
  intro k
  induction k with
  | zero =>
    intro d p hk hp res tin zl
    exact leaf_bound hS P hP hG tree d p hk hp res tin zl
  | succ k ih =>
    intro d p hk hp
    have hp1 : 2 * p + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
    have hp0 : 2 * p < 2 ^ (d + 1) := by rw [pow_succ]; omega
    exact step_bound hS P hP hG tree k d p hk hp (ih (d + 1) (2 * p + 1) (by omega) hp1)
      (ih (d + 1) (2 * p) (by omega) hp0)

/-- `subtree_bounds` under the gain hypotheses of `Math.StoredTreeGain`. -/
theorem subtree_bounds_of_gain {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (P : Cert.Online.Params)
    (hP : ParamsValid S t f g F G P) (hG : Math.StoredTreeGain.GainParams S t f g F G P)
    (tree : Bool) (k d p : ℕ)
    (hk : k + 1 + d = Nat.log2 n) (hp : p < 2 ^ d) :
    ∃ eU eV eρ : Expr (2 ^ (k + 1)), eU.WF ∧ eV.WF ∧ eρ.WF ∧
      eU.pair.1 ≤ (Cert.Online.subtree P (k + 1)).ret.base.1 ∧
      eU.pair.2 ≤ (Cert.Online.subtree P (k + 1)).ret.base.2 ∧
      eV.pair.1 ≤ (Cert.Online.subtree P (k + 1)).err.base.1 ∧
      eV.pair.2 ≤ (Cert.Online.subtree P (k + 1)).err.base.2 ∧
      eρ.pair.1 ≤ (Cert.Online.subtree P (k + 1)).center.base.1 ∧
      eρ.pair.2 ≤ (Cert.Online.subtree P (k + 1)).center.base.2 ∧
      ∀ (res : ℕ → ℤ) (tin : WalkPoly ℤ) (zl : Walk.History),
        let A := walkTree (fxArith S t) n tree res zl k d p tin
        let B := walkTree (storedArith S t) n tree res zl k d p (toR tin)
        let T := wnorm (2 ^ (k + 1)) tin
        let x := subCoords t n tree zl A (2 ^ (k + 1))
        wnorm (2 ^ (k + 1)) A.ret ≤ (Cert.Online.subtree P (k + 1)).ret.slope * T + eU.eval x ∧
        wdist (2 ^ (k + 1)) A.ret B.ret ≤ (Cert.Online.subtree P (k + 1)).err.slope * T + eV.eval x ∧
        subCenterErr t A B ≤ (Cert.Online.subtree P (k + 1)).center.slope * T + eρ.eval x := by
  have hσ : 0 ≤ P.sigma := by
    obtain ⟨-, hn⟩ := key_n hS
    exact le_trans (slot_sigma hS P hP 0 (by rcases hn with rfl | rfl <;> norm_num)).1.le
      (slot_sigma hS P hP 0 (by rcases hn with rfl | rfl <;> norm_num)).2
  obtain ⟨hWr, hWe, hWc⟩ := symState_WF P hσ (gain_nonneg P hP) (retGain_nonneg P hP)
    hP.small.2.2.2.2.2 (ell_nonneg P hP) k
  have hst := symState_toState P k
  have hr : (symState P k).ret.toAff = (Cert.Online.subtree P (k + 1)).ret := by rw [← hst]; rfl
  have he : (symState P k).err.toAff = (Cert.Online.subtree P (k + 1)).err := by rw [← hst]; rfl
  have hc : (symState P k).center.toAff = (Cert.Online.subtree P (k + 1)).center := by rw [← hst]; rfl
  have hr1 := congrArg Cert.Online.Aff.slope hr
  have hr2 := congrArg Cert.Online.Aff.base hr
  have he1 := congrArg Cert.Online.Aff.slope he
  have he2 := congrArg Cert.Online.Aff.base he
  have hc1 := congrArg Cert.Online.Aff.slope hc
  have hc2 := congrArg Cert.Online.Aff.base hc
  simp only [SAff.toAff] at hr1 hr2 he1 he2 hc1 hc2
  refine ⟨(symState P k).ret.base, (symState P k).err.base, (symState P k).center.base, hWr.2, hWe.2, hWc.2,
    by rw [hr2], by rw [hr2], by rw [he2], by rw [he2], by rw [hc2], by rw [hc2], ?_⟩
  intro res tin zl
  obtain ⟨a, b, c⟩ := bnd_all hS P hP hG tree k d p hk hp res tin zl
  simp only [SAff.ev] at a b c
  rw [← hr1, ← he1, ← hc1]
  exact ⟨a, b, c⟩

/-- eq. `eq:on-rec`: for a subtree of degree `m = 2^(k+1)` (`k` levels above the leaves) at depth `d`,
position `p`, of either polynomial (residues `res`, local history `zl`), with Q64 input `tin` (`T = ‖tin‖_m`), the virtual fixed-point
traversal `A` and the stored-tree exact traversal `B` from the same input satisfy
`𝓤 = ‖A.ret‖ ≤ a_U T + e_U`, `𝓥 = ‖A.ret − B.ret‖ ≤ a_V T + e_V`, `ρ = subCenterErr ≤ a_ρ T + e_ρ`,
where `(a, base)` are the affine bounds `Cert.Online.subtree P (k+1)` and `e_*` are circuit
expressions in the subtree's own standardized residuals (`subCoords`) whose pairs are at most the
bases (chosen before the history). -/
theorem subtree_bounds {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (P : Cert.Online.Params)
    (hP : ParamsValid S t f g F G P) (tree : Bool) (k d p : ℕ)
    (hk : k + 1 + d = Nat.log2 n) (hp : p < 2 ^ d) :
    ∃ eU eV eρ : Expr (2 ^ (k + 1)), eU.WF ∧ eV.WF ∧ eρ.WF ∧
      eU.pair.1 ≤ (Cert.Online.subtree P (k + 1)).ret.base.1 ∧
      eU.pair.2 ≤ (Cert.Online.subtree P (k + 1)).ret.base.2 ∧
      eV.pair.1 ≤ (Cert.Online.subtree P (k + 1)).err.base.1 ∧
      eV.pair.2 ≤ (Cert.Online.subtree P (k + 1)).err.base.2 ∧
      eρ.pair.1 ≤ (Cert.Online.subtree P (k + 1)).center.base.1 ∧
      eρ.pair.2 ≤ (Cert.Online.subtree P (k + 1)).center.base.2 ∧
      ∀ (res : ℕ → ℤ) (tin : WalkPoly ℤ) (zl : Walk.History),
        let A := walkTree (fxArith S t) n tree res zl k d p tin
        let B := walkTree (storedArith S t) n tree res zl k d p (toR tin)
        let T := wnorm (2 ^ (k + 1)) tin
        let x := subCoords t n tree zl A (2 ^ (k + 1))
        wnorm (2 ^ (k + 1)) A.ret ≤ (Cert.Online.subtree P (k + 1)).ret.slope * T + eU.eval x ∧
        wdist (2 ^ (k + 1)) A.ret B.ret ≤ (Cert.Online.subtree P (k + 1)).err.slope * T + eV.eval x ∧
        subCenterErr t A B ≤ (Cert.Online.subtree P (k + 1)).center.slope * T + eρ.eval x := by
  exact subtree_bounds_of_gain hS P hP hP.gain tree k d p hk hp

/-- The left-input pair `T_L` of eq. `eq:on-top` (the `TL` of `Cert.Online.total`). -/
noncomputable def topLeftPair (P : Cert.Online.Params) : Pair :=
  let n := 2 ^ P.logn
  let st := Cert.Online.subtree P P.logn
  let c := P.sqrtC
  let d0 := Real.sqrt 2 * P.e0
  let L0 := c * Real.sqrt (Cert.Online.topU n / 12289) + d0
  let chi1 := (1 + P.k) * P.rp * P.sig * c / 12289
  Pair.add (Pair.add (Pair.add (Pair.scale chi1 (Pair.add (Pair.energy n) st.center.base))
      (Pair.scale d0 (Pair.add st.ret.base st.err.base))) (Pair.scale L0 st.err.base)) (2 * Cert.Online.uR, 0)

/-- Rational targets for the weight of `T_L` at the certificate parameters:
`17900` (n = 512), `51600` (n = 1024); the circuit values are 17865.14 / 51338.72. -/
def tlTarget : ℕ → ℕ × ℕ
  | 512 => (17900, 1)
  | _ => (51600, 1)

/-- Box evaluation of `topLeftPair` (the `TL` of `Cert.Online.BoxCircuit.total`). -/
noncomputable def tlBox (R : Cert.Online.RatParams) : Cert.Online.BPair :=
  let n := 2 ^ R.logn
  let st := Cert.Online.BoxCircuit.subtree R R.logn
  let c := Cert.Online.Box.ofFr R.sqrtC
  let d0 := Cert.Online.Box.mul (Cert.Online.Box.sqrt (Cert.Online.Box.frac 2 1)) (Cert.Online.Box.ofFr R.e0)
  let L0 := Cert.Online.Box.add (Cert.Online.Box.mul c (Cert.Online.Box.sqrt
    (Cert.Online.Box.div (Cert.Online.BoxCircuit.top n) (Cert.Online.Box.frac 12289 1)))) d0
  let chi1 := Cert.Online.Box.div (Cert.Online.Box.mul (Cert.Online.Box.mul (Cert.Online.Box.mul
    (Cert.Online.Box.add Cert.Online.Box.one (Cert.Online.BoxCircuit.k R)) (Cert.Online.BoxCircuit.rp R))
    (Cert.Online.BoxCircuit.sig R)) c) (Cert.Online.Box.frac 12289 1)
  Cert.Online.BPair.add (Cert.Online.BPair.add (Cert.Online.BPair.add
    (Cert.Online.BPair.scale chi1 (Cert.Online.BPair.add (Cert.Online.BPair.energy n) st.center.base))
    (Cert.Online.BPair.scale d0 (Cert.Online.BPair.add st.ret.base st.err.base)))
    (Cert.Online.BPair.scale L0 st.err.base))
    (Cert.Online.Box.mul (Cert.Online.Box.frac 2 1) Cert.Online.BoxCircuit.u, Cert.Online.Box.zero)

open Cert.Online in
theorem tlBox_val (R : RatParams) (hlog : 2 ≤ R.logn) (hδ : fr R.delta ≤ 1)
    (hJ : Real.sqrt R.toParams.J ≤ 1 / 2) : BPair.val (tlBox R) = topLeftPair R.toParams := by
  have hn : 2 ≤ 2 ^ R.logn := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hlog)
  have hst := boxSubtree_val R hδ hJ R.logn
  have hs1 : (BoxCircuit.subtree R R.logn).center.val = (subtree R.toParams R.toParams.logn).center := by
    show _ = (subtree R.toParams R.logn).center
    rw [← hst]; rfl
  have hs2 : (BoxCircuit.subtree R R.logn).err.val = (subtree R.toParams R.toParams.logn).err := by
    show _ = (subtree R.toParams R.logn).err
    rw [← hst]; rfl
  have hs3 : (BoxCircuit.subtree R R.logn).ret.val = (subtree R.toParams R.toParams.logn).ret := by
    show _ = (subtree R.toParams R.logn).ret
    rw [← hst]; rfl
  simp only [tlBox, topLeftPair, BPair.add_val, BPair.scale_val, BPair.energy_val,
    BPair.mk_val, Box.zero_val, Box.mul_val, Box.add_val, Box.div_val, Box.sqrt_val, Box.frac_val,
    Box.one_val, Box.ofFr_val, BoxCircuit.u_val, BoxCircuit.k_val R (by linarith), BoxCircuit.rp_val,
    BoxCircuit.sig_val, BoxCircuit.top_val _ hn, ← BAff.base_val, hs1, hs2, hs3]
  simp only [RatParams.toParams]
  norm_num [div_eq_mul_inv]

theorem tl_check_512 :
    Cert.Online.boxLe (Cert.Online.BPair.weight (tlBox (Cert.Online.certParams 512))) (tlTarget 512) = true := by
  decide +kernel

theorem tl_check_1024 :
    Cert.Online.boxLe (Cert.Online.BPair.weight (tlBox (Cert.Online.certParams 1024))) (tlTarget 1024) = true := by
  decide +kernel

/-- `√J ≤ 1/2` at the certificate parameters (from the checker's `J` target). -/
theorem certParams_sqrtJ (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    Real.sqrt (Cert.Online.certParams n).toParams.J ≤ 1 / 2 := by
  have hc : Cert.Online.check (Cert.Online.certParams n) (Cert.Online.targets n).1
      (Cert.Online.targets n).2.1 (Cert.Online.targets n).2.2 = true := by
    rcases hn with rfl | rfl
    · exact Cert.Online.check_concrete_512
    · exact Cert.Online.check_concrete_1024
  obtain ⟨-, -, hJ, -, -, -, -, -⟩ := Cert.Online.check_sound _ _ _ _ hc
  have ht : Cert.Online.fr (Cert.Online.targets n).2.2 ≤ 1 / 4 := by
    rcases hn with rfl | rfl <;> norm_num [Cert.Online.targets, Cert.Online.fr]
  rw [Real.sqrt_le_left (by norm_num)]
  linarith

/-- The weight of the left-input pair `T_L` at the certificate
parameters is below `tlTarget n` (Box evaluation, concrete run by `decide +kernel`). -/
theorem topLeft_weight_le (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    Pair.weight (topLeftPair (Cert.Online.certParams n).toParams) ≤ Cert.Online.fr (tlTarget n) := by
  have key : ∀ R : Cert.Online.RatParams, 2 ≤ R.logn → Cert.Online.fr R.delta ≤ 1 →
      Real.sqrt R.toParams.J ≤ 1 / 2 → ∀ q : ℕ × ℕ,
      Cert.Online.boxLe (Cert.Online.BPair.weight (tlBox R)) q = true →
      Pair.weight (topLeftPair R.toParams) ≤ Cert.Online.fr q := by
    intro R h1 h2 h3 q h4
    rw [← tlBox_val R h1 h2 h3]
    exact Cert.Online.boxLe_sound h4
  have hJ := certParams_sqrtJ n hn
  rcases hn with rfl | rfl
  · exact key _ (by decide) (by norm_num [Cert.Online.certParams, Cert.Online.fr]) hJ _ tl_check_512
  · exact key _ (by decide) (by norm_num [Cert.Online.certParams, Cert.Online.fr]) hJ _ tl_check_1024

theorem storedRoot_sub (t : ExpandedKey) (a b : WalkPoly ℝ) (i : ℕ) :
    storedRoot t a i - storedRoot t b i = storedRoot t (fun j => a j - b j) i := by
  simp only [storedRoot, slotMul, cmul]; split_ifs <;> ring

/-- `top_left_input` under the gain hypotheses of `Math.StoredTreeGain`. -/
theorem top_left_input_of_gain {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (P : Cert.Online.Params)
    (hP : ParamsValid S t f g F G P) (hG : Math.StoredTreeGain.GainParams S t f g F G P) :
    ∃ eT : Expr n, eT.WF ∧ eT.pair.1 ≤ (topLeftPair P).1 ∧ eT.pair.2 ≤ (topLeftPair P).2 ∧
      ∀ (tg : Walk.Target) (z : Walk.History), wnorm n (walk (fxArith S t) n tg z).leftIn ≤
        eT.eval (subCoords t n true z (walk (fxArith S t) n tg z).right n) := by
  obtain ⟨L, -, -, -, -, -, hnL, -⟩ := MultiplierError.me_setup hS
  have hlogP : P.logn = L + 1 := by
    have h1 := hP.logn.1
    rw [hnL] at h1
    exact Nat.pow_right_injective (le_refl 2) h1
  have hσ : 0 ≤ P.sigma := by
    obtain ⟨-, hn⟩ := key_n hS
    exact le_trans (slot_sigma hS P hP 0 (by rcases hn with rfl | rfl <;> norm_num)).1.le
      (slot_sigma hS P hP 0 (by rcases hn with rfl | rfl <;> norm_num)).2
  obtain ⟨hWr, hWe, hWc⟩ := symState_WF P hσ (gain_nonneg P hP) (retGain_nonneg P hP)
    hP.small.2.2.2.2.2 (ell_nonneg P hP) L
  obtain ⟨hk0, -, -, hrp, hsig⟩ := params_signs S t f g F G P hP
  obtain ⟨-, -, -, he0, -, -⟩ := hP.small
  have hsC : 0 ≤ P.sqrtC := by
    have h1 := hP.sqrtC
    obtain ⟨-, hn⟩ := key_n hS
    have : 0 < Real.sin (Real.pi / (2 * n)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · rcases hn with rfl | rfl <;> positivity
      · rcases hn with rfl | rfl <;> (rw [div_lt_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_pos])
    have : 0 ≤ Real.sqrt 2 * 127 / Real.sin (Real.pi / (2 * n)) := by positivity
    linarith
  have hχ : 0 ≤ Math.StoredTreeGain.chi1 P := by
    unfold Math.StoredTreeGain.chi1; exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hrp) hsig) hsC) (by norm_num)
  have hd0 : 0 ≤ Math.StoredTreeGain.d0 P := by unfold Math.StoredTreeGain.d0; positivity
  have hL0 : 0 ≤ Math.StoredTreeGain.L0 P := by
    unfold Math.StoredTreeGain.L0; exact add_nonneg (mul_nonneg hsC (Real.sqrt_nonneg _)) hd0
  have hst := symState_toState P L
  have hr : (symState P L).ret.toAff = (Cert.Online.subtree P (L + 1)).ret := by rw [← hst]; rfl
  have he : (symState P L).err.toAff = (Cert.Online.subtree P (L + 1)).err := by rw [← hst]; rfl
  have hc : (symState P L).center.toAff = (Cert.Online.subtree P (L + 1)).center := by rw [← hst]; rfl
  have hr2 := congrArg Cert.Online.Aff.base hr
  have he2 := congrArg Cert.Online.Aff.base he
  have hc2 := congrArg Cert.Online.Aff.base hc
  simp only [SAff.toAff] at hr2 he2 hc2
  have hr1 := congrArg Cert.Online.Aff.slope hr
  simp only [SAff.toAff] at hr1
  subst hnL
  have hLL : leafLevel (2 ^ (L + 1)) = L := (Math.Walk.mw_leafLevel L _ rfl).1
  set eU := (symState P L).ret.base
  set eV := (symState P L).err.base
  set eρ := (symState P L).center.base
  refine ⟨Expr.add (Expr.add (Expr.add
      (Expr.scale (Math.StoredTreeGain.chi1 P) (Expr.add (Expr.energy (List.finRange (2 ^ (L + 1)))) eρ))
      (Expr.scale (Math.StoredTreeGain.d0 P) (Expr.add eU eV))) (Expr.scale (Math.StoredTreeGain.L0 P) eV))
      (Expr.scale (2 * Cert.Online.uR) (Expr.coord 0)), ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨⟨⟨hχ, Math.ErrorCircuit.energy_WF _, hWc.2⟩, hd0, hWr.2, hWe.2⟩, hL0, hWe.2⟩,
      by unfold Cert.Online.uR; positivity, trivial⟩
  · apply le_of_eq
    have hen := Math.ErrorCircuit.energy_pair (List.finRange (2 ^ (L + 1)))
    rw [List.length_finRange] at hen
    simp only [topLeftPair, hlogP, Expr.pair, hen, hr2, he2, hc2, Math.StoredTreeGain.chi1,
      Math.StoredTreeGain.d0, Math.StoredTreeGain.L0, Pair.add, Pair.scale, Pair.absolute, if_pos rfl,
      ↓reduceIte]
    ring
  · apply le_of_eq
    have hen := Math.ErrorCircuit.energy_pair (List.finRange (2 ^ (L + 1)))
    rw [List.length_finRange] at hen
    simp only [topLeftPair, hlogP, Expr.pair, hen, hr2, he2, hc2, Math.StoredTreeGain.chi1,
      Math.StoredTreeGain.d0, Math.StoredTreeGain.L0, Pair.add, Pair.scale, Pair.absolute, if_pos rfl,
      ↓reduceIte]
    ring
  intro tg z
  have hR : (walk (fxArith S t) (2 ^ (L + 1)) tg z).right =
      walkTree (fxArith S t) (2 ^ (L + 1)) true tg.a1 z L 0 0 (fun _ => 0) := by
    simp only [walk]; rw [hLL]; rfl
  have hLin : (walk (fxArith S t) (2 ^ (L + 1)) tg z).leftIn =
      fxRootMul t (walkTree (fxArith S t) (2 ^ (L + 1)) true tg.a1 z L 0 0 (fun _ => 0)).ret := by
    simp only [walk]; rw [hLL]; rfl
  rw [hR, hLin]
  obtain ⟨R, hRdef⟩ : ∃ R, R = walkTree (fxArith S t) (2 ^ (L + 1)) true tg.a1 z L 0 0 (fun _ => 0) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = walkTree (storedArith S t) (2 ^ (L + 1)) true tg.a1 z L 0 0
      (toR (fun _ => 0)) := ⟨_, rfl⟩
  rw [← hRdef]
  have hb := bnd_all hS P hP hG true L 0 0 (by rw [Nat.log2_two_pow]) (by norm_num) tg.a1 (fun _ => 0) z
  rw [← hRdef, ← hBdef] at hb
  obtain ⟨bU, bV, bρ⟩ := hb
  have hT : wnorm (2 ^ (L + 1)) (fun _ => (0 : ℤ)) = 0 := by
    unfold wnorm wnormR toR; simp
  rw [hT] at bU bV bρ
  simp only [SAff.ev, mul_zero, zero_add] at bU bV bρ
  set x := subCoords t (2 ^ (L + 1)) true z R (2 ^ (L + 1))
  have hx0 : x 0 = 1 := rfl
  -- the root products
  have h1 := fxRootMul_error hS R.ret
  have h2 := Math.StoredTreeGain.idealRoot_right_return hS P hG tg.a1 z (toR (fun _ => 0))
  rw [hLL, ← hBdef, wR_stg] at h2
  have h3 := Math.StoredTreeGain.storedRoot_sub_le hS P hG B.ret
  rw [wR_stg, wR_stg] at h3
  have h4 := Math.StoredTreeGain.storedRoot_le hS P hG (fun j => toR R.ret j - B.ret j)
  rw [wR_stg, wR_stg] at h4
  have h5 := residNorm_le t (2 ^ (L + 1)) true z R B (2 ^ (L + 1))
    (by rw [hRdef, Math.Walk.walkTree_len]) (by rw [hBdef, Math.Walk.walkTree_len])
    (fun j hj => by
      rw [hRdef, hBdef, (Math.Walk.walkTree_visit_coord _ _ _ _ _ _ _ _ _ _ j hj).2,
        (Math.Walk.walkTree_visit_coord _ _ _ _ _ _ _ _ _ _ j hj).2])
  have hBn : wnormR (2 ^ (L + 1)) B.ret ≤ wnorm (2 ^ (L + 1)) R.ret + wdist (2 ^ (L + 1)) R.ret B.ret := by
    have := wR_sub_le (2 ^ (L + 1)) B.ret (toR R.ret)
    have e := wR_neg (2 ^ (L + 1)) (fun i => toR R.ret i - B.ret i)
    have e2 : wnormR (2 ^ (L + 1)) (fun i => B.ret i - toR R.ret i) =
        wnormR (2 ^ (L + 1)) (fun i => -(toR R.ret i - B.ret i)) := by congr 1; funext i; ring
    unfold wnorm wdist
    rw [e2, e] at this
    exact this
  have hsplit : wnormR (2 ^ (L + 1)) (storedRoot t (toR R.ret)) ≤
      wnormR (2 ^ (L + 1)) (idealRoot (Math.Walk.idealTreeOf f g F G) (2 ^ (L + 1)) B.ret) +
      wnormR (2 ^ (L + 1)) (fun i => storedRoot t B.ret i - idealRoot (Math.Walk.idealTreeOf f g F G) (2 ^ (L + 1)) B.ret i) +
      wnormR (2 ^ (L + 1)) (storedRoot t (fun j => toR R.ret j - B.ret j)) := by
    have e := wR_congr (2 ^ (L + 1)) (storedRoot t (toR R.ret))
      (fun i => (idealRoot (Math.Walk.idealTreeOf f g F G) (2 ^ (L + 1)) B.ret i +
        (storedRoot t B.ret i - idealRoot (Math.Walk.idealTreeOf f g F G) (2 ^ (L + 1)) B.ret i)) +
        storedRoot t (fun j => toR R.ret j - B.ret j) i) (fun i _ => by rw [← storedRoot_sub]; ring)
    rw [e]
    refine le_trans (wR_add_le _ _ _) ?_
    have := wR_add_le (2 ^ (L + 1)) (idealRoot (Math.Walk.idealTreeOf f g F G) (2 ^ (L + 1)) B.ret)
      (fun i => storedRoot t B.ret i - idealRoot (Math.Walk.idealTreeOf f g F G) (2 ^ (L + 1)) B.ret i)
    linarith
  have hfin : wnorm (2 ^ (L + 1)) (fxRootMul t R.ret) ≤ 2 * Cert.Online.uR +
      wnormR (2 ^ (L + 1)) (storedRoot t (toR R.ret)) := by
    have := wR_sub_le (2 ^ (L + 1)) (toR (fxRootMul t R.ret)) (storedRoot t (toR R.ret))
    unfold wdist at h1
    unfold wnorm
    linarith
  simp only [Expr.eval, hx0, abs_one, mul_one]
  rw [Math.ErrorCircuit.energy_eval] at h5
  rw [Math.ErrorCircuit.energy_eval]
  have k1 := mul_le_mul_of_nonneg_left (le_trans h5 (add_le_add le_rfl bρ)) hχ
  have k2 := mul_le_mul_of_nonneg_left (le_trans hBn (add_le_add bU bV)) hd0
  have k3 := mul_le_mul_of_nonneg_left bV hL0
  have k3' : Math.StoredTreeGain.L0 P * wnormR (2 ^ (L + 1)) (fun j => toR R.ret j - B.ret j) ≤
      Math.StoredTreeGain.L0 P * eV.eval x := k3
  linarith
/-- eq. `eq:on-top`, left input: the normalized norm of the left polynomial's input (the root product
of the completed right return) is at most a circuit expression whose pair is at most `T_L`. -/
theorem top_left_input {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (P : Cert.Online.Params)
    (hP : ParamsValid S t f g F G P) :
    ∃ eT : Expr n, eT.WF ∧ eT.pair.1 ≤ (topLeftPair P).1 ∧ eT.pair.2 ≤ (topLeftPair P).2 ∧
      ∀ (tg : Walk.Target) (z : Walk.History), wnorm n (walk (fxArith S t) n tg z).leftIn ≤
        eT.eval (subCoords t n true z (walk (fxArith S t) n tg z).right n) := by
  exact top_left_input_of_gain hS P hP hP.gain

/-! #### Helpers for `certParams_valid` -/

/-- `2^(-k/100) ≤ a/b` from an integer inequality. -/
theorem two_rpow_le_of_nat (a b k : ℕ) (hb : 0 < b) (h : b ^ 100 ≤ a ^ 100 * 2 ^ k) :
    (2 : ℝ) ^ (-(k : ℝ) / 100) ≤ (a : ℝ) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (100 : ℕ) ≠ 0),
    Cert.ExpPoly.two_rpow_pow100, div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul]
  exact_mod_cast h

theorem stepSlot_lt (n i : ℕ) (hn : 2 ≤ n) (hi : i < 2 * n) : Walk.stepSlot n i < n := by
  simp only [Walk.stepSlot, Walk.stepPos]
  split_ifs <;> omega

/-- The certificate parameters are valid for every key of `SignerSetup` (Theorem `thm:online-majorant`'s instance). -/
theorem certParams_valid {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) :
    ParamsValid S t f g F G (Cert.Online.certParams n).toParams := by
  have hn : n = 512 ∨ n = 1024 := hS.key.deg
  obtain ⟨htn, -⟩ := key_n hS
  have hG := hS.guarantee
  have hn2 : 2 ≤ n := by rcases hn with rfl | rfl <;> norm_num
  have hc : Cert.Online.check (Cert.Online.certParams n) (Cert.Online.targets n).1
      (Cert.Online.targets n).2.1 (Cert.Online.targets n).2.2 = true := by
    rcases hn with rfl | rfl
    · exact Cert.Online.check_concrete_512
    · exact Cert.Online.check_concrete_1024
  obtain ⟨-, -, hJ, -, -, -, -, -⟩ := Cert.Online.check_sound _ _ _ _ hc
  have hlogn : (Cert.Online.certParams n).toParams.logn = Nat.log2 n := by
    rcases hn with rfl | rfl
    · show 9 = Nat.log2 512; rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]
    · show 10 = Nat.log2 1024; rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log2_two_pow]
  have hsigma : ∀ i < 2 * n, 0 < Math.idealLeafSigma (Math.Spectrum.slotDiag f g) n (Walk.stepSlot n i) ∧
      |Walk.storedSigma t i / Math.idealLeafSigma (Math.Spectrum.slotDiag f g) n (Walk.stepSlot n i) - 1| ≤
        Math.sigmaCanonBound n := by
    intro i hi
    have hs := stepSlot_lt n i hn2 hi
    have hc := hG.sigma_canon _ hs
    have hr := hG.sigma_range _ hs
    unfold Walk.storedSigma
    rw [htn]
    set σ := (2 : ℝ) ^ 64 / (t.leaves.getD (Walk.stepSlot n i) 0 : ℝ)
    set w := Math.idealLeafSigma (Math.Spectrum.slotDiag f g) n (Walk.stepSlot n i)
    have hcb : 0 ≤ Math.sigmaCanonBound n := by unfold Math.sigmaCanonBound; split_ifs <;> positivity
    have hw : 0 < w := by
      by_contra hw
      push Not at hw
      have := abs_le.1 (le_trans hc (mul_nonpos_of_nonneg_of_nonpos hcb hw))
      linarith [hr.1]
    refine ⟨hw, ?_⟩
    rw [show σ / w - 1 = (σ - w) / w by field_simp, abs_div, abs_of_pos hw, div_le_iff₀ hw]
    exact hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Math.StoredTreeGain.certParams_gainParams hS⟩
  · refine ⟨?_, ?_⟩
    · rcases hn with rfl | rfl <;> rfl
    · rw [hS.logn_eq, hlogn]; rfl
  · intro lm h2 hl p hp
    have hl10 : lm ≤ 10 := by rw [hlogn] at hl; rcases hn with rfl | rfl <;> simp at hl <;> omega
    have := hS.rotation lm h2 hl10 p hp
    refine le_trans this (le_of_eq ?_)
    rcases hn with rfl | rfl
    · rw [hlogn] at hl
      have hl9 : lm ≤ 9 := by simpa using hl
      interval_cases lm <;> rfl
    · rfl
  · intro d p i hd hp hi
    refine le_trans (MultiplierError.stored_mult_complex_error hS d p i hd hp hi) ?_
    unfold Math.nodeErrBound
    rcases hn with rfl | rfl
    · rw [if_pos rfl]
      exact_mod_cast two_rpow_le_of_nat 17111126791899 79228162514264337593543950336 5204 (by norm_num)
        (by decide +kernel)
    · rw [if_neg (by norm_num)]
      exact_mod_cast two_rpow_le_of_nat 19118041882512 39614081257132168796771975168 5088 (by norm_num)
        (by decide +kernel)
  · intro i hi
    have hs := stepSlot_lt n i hn2 hi
    have hr := hG.sigma_range _ hs
    unfold Walk.storedSigma
    rw [htn]
    refine le_trans hr.2 (le_of_eq ?_)
    rcases hn with rfl | rfl <;> norm_num [Cert.Online.certParams, Cert.Online.RatParams.toParams,
      Cert.Online.Params.sigma, Cert.Online.fr]
  · intro i hi
    refine le_trans (hsigma i hi).2 ?_
    unfold Math.sigmaCanonBound
    rcases hn with rfl | rfl
    · rw [if_pos rfl]
      exact_mod_cast two_rpow_le_of_nat 4367666984761 39614081257132168796771975168 5301 (by norm_num)
        (by decide +kernel)
    · rw [if_neg (by norm_num)]
      exact_mod_cast two_rpow_le_of_nat 4846229950449 19807040628566084398385987584 5186 (by norm_num)
        (by decide +kernel)
  · show 0 ≤ Cert.Online.fr _
    unfold Cert.Online.fr; positivity
  · intro j hj
    obtain ⟨h1, h2⟩ := hG.root_error j hj
    have hb : Math.Theorem1.rootErrBound n ≤ (Cert.Online.certParams n).toParams.e0 := by
      unfold Math.Theorem1.rootErrBound
      rcases hn with rfl | rfl
      · rw [if_pos rfl]
        exact_mod_cast two_rpow_le_of_nat 170198979518122351 79228162514264337593543950336 3876 (by norm_num)
          (by decide +kernel)
      · rw [if_neg (by norm_num)]
        exact_mod_cast two_rpow_le_of_nat 1083195981636179815 79228162514264337593543950336 3609 (by norm_num)
          (by decide +kernel)
    exact ⟨le_trans h1 hb, le_trans h2 hb⟩
  · have ht : t.roots = (Math.Spectrum.keySpectrum tabs.twiddle f g F G).roots := by
      rw [hS.prepare_eq_t1Rec]; rfl
    rw [ht]
    refine le_trans (Math.Spectrum.root_weighted_error tabs.twiddle hS.twiddle hS.key) ?_
    rcases hn with rfl | rfl
    · refine le_trans Math.Spectrum.n512_JBound ?_
      norm_num [Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr]
    · refine le_trans Math.Spectrum.n1024_JBound ?_
      norm_num [Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr]
  · show MultiplierError.innerJ S t f g F G ≤ _
    refine le_trans (MultiplierError.inner_J_le hS) (le_of_eq ?_)
    rcases hn with rfl | rfl
    · rw [if_pos rfl]; norm_num [Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr]
    · rw [if_neg (by norm_num)]; norm_num [Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr]
  · exact Cert.Online.sqrtC_bound n hn
  · rcases hn with rfl | rfl <;> norm_num [Cert.Online.certParams, Cert.Online.RatParams.toParams,
      Cert.Online.fr, Spec.Tree.isigmaScale, Spec.Tree.treeDegree]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine lt_of_le_of_lt hJ ?_
      rcases hn with rfl | rfl <;> norm_num [Cert.Online.targets, Cert.Online.fr]
    · show 0 ≤ Cert.Online.fr _; unfold Cert.Online.fr; positivity
    · rcases hn with rfl | rfl <;> norm_num [Cert.Online.certParams, Cert.Online.RatParams.toParams,
        Cert.Online.fr]
    · show 0 ≤ Cert.Online.fr _; unfold Cert.Online.fr; positivity
    · show 0 ≤ Cert.Online.fr _; unfold Cert.Online.fr; positivity
    · intro lm; show 0 ≤ Cert.Online.fr _; unfold Cert.Online.fr; positivity

end FalconQ64.Math.WalkError
