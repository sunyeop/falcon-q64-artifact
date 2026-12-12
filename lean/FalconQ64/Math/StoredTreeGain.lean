/-
The gain theory of the stored tree in exact arithmetic, used by `Math/WalkError.lean`
(`subtree_bounds`, `top_left_input`) and `Math/CenterErrorProof.lean`
(`center_error_circuit`).

Paper: `online.tex`
* §`sec:online-multiplier`: `J_v = 2 Σ_j |ℓ_j − ℓ̃_j|² A_j/H_j`, the eigenvalue bound
  `U_h = t_h + √(t_h² − 1)`, `2 t_h = h(s − 1/s) + 2/s`, the perturbation `K = Ũ⁻¹U − I`,
  `d ≤ (1 + d)√J`, `μ ≤ J/(1 − √J)²`;
* §"Local rounding errors in splits, products and merges" eq. `eq:on-return` (a stored subtree
  returns `t + F_v(b_v − z_v)`); the root bounds `‖Σ_R U_R⁻¹ M_ℓ‖ ≤ σ̂ √c_*/q`,
  `‖M_ℓ U_L Σ_L⁻¹‖ ≤ √c_*/σ̂`, `a|ℓ|² ≤ c ≤ c_*`;
* §"Propagating rounding errors through a subtree": the gains
  `g_m ≤ r_- √(q U_{m/2}) / (σ̂ (1 − √M))`, `𝓡_m ≤ (1 + √M) r_+ σ̂ √(U_{m/2}/q)`;
* §`sec:online-root` eq. `eq:on-top`: `d₀ = √2 e₀`,
  `L₀ = √(c_* U_{n/2}/q) + d₀`, `χ₁ = (1+√M) r_+ σ̂ √c_*/q`, `χ₂ = r_- √c_*/(σ̂ (1 − √M))`.
* center_error.tex §"Ideal and fixed-point centers for the same history":
  `z − c̃ = (z − b)Ũ`, `Σ = σ̂ D^{-1/2}`, `|σ̃_i/σ_{0,i} − 1| ≤ δ`.
Python: `checks/kernels/transfer.py` (`gain`, `retGain`, root constants),
transcribed in `Cert/Online.lean` (`Params.gain`, `Params.retGain`, `total`).

Objects: `Spec/Walk.lean` (`walkTree`, `storedArith` = stored tree in exact
arithmetic, `idealArith`, `storedRoot`, `idealRoot`), `Math.Walk.idealTreeOf`.

Normalizations. A subtree of degree `m = 2^(k+1)` (`k` levels above the leaves) has `m` input
coordinates (Fourier slots, real parts then imaginary parts) and `m` visits. Input norms are the
normalized norm `wnormR m` (same body as `Math.WalkError.wnormR`; Parseval: equal to the
coefficient norm). Center differences and residuals are measured in units of the stored standard deviations
`σ̃ = 2^64/V` of the visit's slot (`centerDiff`, `residNorm`; same bodies as `Math.WalkError`'s
`subCenterErr`/`subResid` for real centers).

Proof route (differs from the paper): no matrices.
(1) Ideal energy identity by induction on the tree: the ideal center shift of a subtree for an
input change `Δ`, measured in ideal standard deviations, has energy `Q_v(Δ)/σ_sig²`,
`Q_v(Δ) = (2/m) Σ_j λ_j (Δ_j² + Δ_{m/2+j}²)` with the subtree spectrum `λ` (`subSpec`).
(2) `λ ∈ [q/U_{m/2}, q U_{m/2}]` (`twoSided_extremes`).
(3) Perturbation by induction: the stored shift `Sh` and the ideal shift `Id` satisfy
`‖Sh Δ − Id Δ‖ ≤ κ ‖Sh Δ‖`, `κ = √J_t/(1 − √J_t)`, `J_t = J_inner/4` (one tree, no conjugate
factor; the 2×2 block step uses Cauchy–Schwarz). Hence `‖Sh Δ‖ ≤ ‖Id Δ‖/(1−κ)` and
`‖Id Δ‖ ≤ (1+κ)‖Sh Δ‖`.
(4) Standard deviations: `σ̃ ∈ [(1−δ)σ₀, (1+δ)σ₀]` (`r_-`, `r_+`), and `σ̂ = 2^64/w_s` against `σ_sig` by
TreeError's public `scale_ratio` (`|σ̂/σ_sig − 1| ≤ scaleTol`, 2^-59.27 / 2^-58.15). The
certificate's `√M` (`Params.k`, which contains `J_root` and `(1+ρ_w)^4`) exceeds `κ + 2 scaleTol`
(hypothesis `GainParams.slack`, proved for `certParams` below), which absorbs the scale mismatch:
the certified constants `Params.gain`, `Params.retGain`, `χ₁`, `χ₂` are used unchanged.
(5) Return gain from (3): the input `t − ret` puts every stored center on the history, so
`z − c̃` is the stored shift of `−ret`.

All statements are proved without `sorry`; their axioms are propext, Classical.choice and
Quot.sound. Helper declarations are prefixed `sg_` (Part A: linear shift `shiftF`/`slotF` and the
visit bridge; B: node means and `twoSided_extremes`; C: the energy identity; D: the perturbation
induction `sg_perturb`; E: subtree defects = `J_inner/4`; F/G: standard deviations, zero return, constants;
H: slot products and the root; I: certificate numerics). Uses `MultiplierError.me_setup`,
`MultiplierError.innerJ`, `MultiplierError.inner_J_le`.
-/
import FalconQ64.Spec.Walk
import FalconQ64.Math.Walk
import FalconQ64.Math.SignerSetup
import FalconQ64.Math.MultiplierError
import FalconQ64.Math.SpectralInvariant
import FalconQ64.Math.TreeError
import FalconQ64.Cert.Online
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

namespace FalconQ64.Math.StoredTreeGain

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.Storage
open FalconQ64.Spec.KeyDomain (Poly)

/-! ### Norms -/

/-- Normalized norm of a real polynomial with `m` coordinates: `((2/m) Σ_{i<m} x_i²)^{1/2}`
(same body as `Math.WalkError.wnormR`). -/
noncomputable def wnormR (m : ℕ) (x : WalkPoly ℝ) : ℝ :=
  Real.sqrt (2 / m * ∑ i ∈ Finset.range m, x i ^ 2)

/-- Stored standard deviation `σ̃ = 2^64/V` of leaf slot `slot`. -/
noncomputable def leafSigma (t : ExpandedKey) (slot : ℕ) : ℝ :=
  (2 : ℝ) ^ 64 / (t.leaves.getD slot 0 : ℝ)

/-- Distance of the centers of two runs, each visit measured in the standard deviation `σ slot` of its slot:
`(Σ_j ((c_j^A − c_j^B)/σ_j)²)^{1/2}`. -/
noncomputable def centerDiffBy (σ : ℕ → ℝ) (A B : SubOut ℝ) : ℝ :=
  Real.sqrt (((A.visits.zip B.visits).map fun vw =>
    ((vw.1.center - vw.2.center) / σ vw.1.slot) ^ 2).sum)

/-- Center distance in stored standard deviations. -/
noncomputable def centerDiff (t : ExpandedKey) (A B : SubOut ℝ) : ℝ :=
  centerDiffBy (leafSigma t) A B

/-- Standardized residual of visit `j` of a (real) subtree run `B` on the local history `zl`
(local step `2(n/2 − 1 − pos) + (j mod 2)` of the visit's leaf, as `Math.WalkError.subResid`). -/
noncomputable def storedResid (t : ExpandedKey) (n : ℕ) (tree : Bool) (zl : History) (B : SubOut ℝ)
    (j : ℕ) : ℝ :=
  let v := B.visits.getD j ⟨0, 0, 0⟩
  let pos := if tree then v.slot - n / 2 else v.slot
  ((zl (2 * (n / 2 - 1 - pos) + j % 2) : ℝ) - v.center) / leafSigma t v.slot

/-- Norm of the standardized residuals of the first `m` visits of `B`. -/
noncomputable def residNorm (t : ExpandedKey) (n : ℕ) (tree : Bool) (zl : History) (B : SubOut ℝ)
    (m : ℕ) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range m, storedResid t n tree zl B j ^ 2)

/-- Distance between the center shift of the stored runs `(A₁, A₂)` and of the ideal runs
`(B₁, B₂)`, in the standard deviations `σ`. -/
noncomputable def shiftDist (σ : ℕ → ℝ) (A₁ A₂ B₁ B₂ : SubOut ℝ) : ℝ :=
  Real.sqrt ((((A₁.visits.zip A₂.visits).zip (B₁.visits.zip B₂.visits)).map fun vw =>
    (((vw.1.1.center - vw.1.2.center) - (vw.2.1.center - vw.2.2.center)) / σ vw.1.1.slot) ^ 2).sum)

/-! ### The subtree spectrum and its quadratic form -/

/-- Spectrum of the ideal subtree at depth `d`, walk position `p`, entry `j < n/2^(d+1)`: the
`a`-tree (`tree = false`) uses node `p` of `idealLevel (slotDiag f g) (n/2) d`; the `q²/a`
tree (`tree = true`) uses `q²/·` of the mirror node `2^d − 1 − p`. -/
noncomputable def subSpec {n : ℕ} (f g : Poly n) (tree : Bool) (d p j : ℕ) : ℝ :=
  let w := n / 2 ^ (d + 1)
  if tree then 12289 ^ 2 / Math.idealLevel (Math.Spectrum.slotDiag f g) (n / 2) d ((2 ^ d - 1 - p) * w + j)
  else Math.idealLevel (Math.Spectrum.slotDiag f g) (n / 2) d (p * w + j)

/-- The subtree quadratic form `Q_v(Δ) = (2/m) Σ_{j<m/2} λ_j (Δ_j² + Δ_{m/2+j}²)`,
`m = n/2^d`. -/
noncomputable def quadForm {n : ℕ} (f g : Poly n) (tree : Bool) (d p : ℕ) (Δ : WalkPoly ℝ) : ℝ :=
  let m := n / 2 ^ d
  2 / m * ∑ j ∈ Finset.range (m / 2), subSpec f g tree d p j * (Δ j ^ 2 + Δ (m / 2 + j) ^ 2)

/-- Ideal standard deviation of a leaf slot (`idealLeafSigma`, `σ_sig`-based). -/
noncomputable def idealSigma {n : ℕ} (f g : Poly n) (slot : ℕ) : ℝ :=
  Math.idealLeafSigma (Math.Spectrum.slotDiag f g) n slot

/-! ### Parameters -/

/-- `κ = √J_t/(1 − √J_t)` with `J_t = J_inner/4` (one polynomial tree, without the conjugate
factor). -/
noncomputable def kInner (P : Cert.Online.Params) : ℝ :=
  Real.sqrt (P.jInner / 4) / (1 - Real.sqrt (P.jInner / 4))

/-- What the gain theory needs from a parameter record `P` (a sub-bundle of `Math.WalkError`'s
`ParamsValid`, plus the numeric side condition `slack`). For Theorem `thm:online-majorant`: `certParams_gainParams`. -/
structure GainParams (S : Walk.Tables) (t : ExpandedKey) {n : ℕ} (f g F G : Poly n)
    (P : Cert.Online.Params) : Prop where
  logn : 2 ^ P.logn = n
  delta : ∀ i < n, |leafSigma t i / idealSigma f g i - 1| ≤ P.delta
  delta_lt : 0 ≤ P.delta ∧ P.delta < 1
  ws : P.ws = (Spec.Tree.isigmaScale (Spec.Tree.treeDegree n) : ℝ)
  jInner : MultiplierError.innerJ S t f g F G ≤ P.jInner
  jInner_lt : 0 ≤ P.jInner ∧ P.jInner < 1
  slack : kInner P + 2 * Math.scaleTol n ≤ P.k
  k_lt : P.k < 1
  sqrtC : Real.sqrt 2 * 127 / Real.sin (Real.pi / (2 * n)) ≤ P.sqrtC
  e0 : ∀ j < n / 2,
    |(t.roots.getD j 0 : ℝ) / 2 ^ 64 - (Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).re| ≤ P.e0 ∧
      |(t.roots.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64 -
        (Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).im| ≤ P.e0

/-- `d₀ = √2 e₀` (eq. `eq:on-top`). -/
noncomputable def d0 (P : Cert.Online.Params) : ℝ := Real.sqrt 2 * P.e0

/-- `L₀ = √(c_* U_{n/2}/q) + d₀` (eq. `eq:on-top`; the `L0` of `Cert.Online.total`). -/
noncomputable def L0 (P : Cert.Online.Params) : ℝ :=
  P.sqrtC * Real.sqrt (Cert.Online.topU (2 ^ P.logn) / 12289) + d0 P

/-- `χ₁ = (1+√M) r_+ σ̂ √c_*/q` (the `chi1` of `Cert.Online.total`). -/
noncomputable def chi1 (P : Cert.Online.Params) : ℝ := (1 + P.k) * P.rp * P.sig * P.sqrtC / 12289

/-- `χ₂ = r_- √c_*/(σ̂ (1 − √M))` (the `chi2` of `Cert.Online.total`). -/
noncomputable def chi2 (P : Cert.Online.Params) : ℝ := P.rm * P.sqrtC / (P.sig * (1 - P.k))

/-! ### A. Lists, the linear center shift and the visit slots -/

theorem sg_sum_zip {α β : Type} (F : α → β → ℝ) (d1 : α) (d2 : β) (l1 : List α) :
    ∀ (l2 : List β) (N : ℕ), l1.length = N → l2.length = N →
      ((l1.zip l2).map fun x => F x.1 x.2).sum = ∑ j ∈ Finset.range N, F (l1.getD j d1) (l2.getD j d2) := by
  induction l1 with
  | nil =>
    intro l2 N h1 h2
    simp only [List.length_nil] at h1
    subst h1
    simp
  | cons a l1 ih =>
    intro l2 N h1 h2
    cases l2 with
    | nil => simp only [List.length_cons, List.length_nil] at h1 h2; omega
    | cons b l2 =>
      cases N with
      | zero => simp at h1
      | succ N =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
        rw [Finset.sum_range_succ', List.zip_cons_cons, List.map_cons, List.sum_cons, ih l2 N h1 h2]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        ring

/-- Linearity and locality of a correction (`m/2` coordinates). -/
def CorLin (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) : Prop :=
  ∀ m d p (r₁ r₂ r : WalkPoly ℝ), m % 4 = 0 → (∀ i < m / 2, r₁ i - r₂ i = r i) →
    ∀ i < m / 2, cor m d p r₁ i - cor m d p r₂ i = cor m d p r i

theorem slotMul_corLin (w : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ) :
    CorLin (fun m d p r => slotMul m (w m d p) r) := by
  intro m d p r₁ r₂ r hm h i hi
  simp only [slotMul, cmul]
  split_ifs with h1
  · rw [← h i (by omega), ← h (m / 4 + i) (by omega)]; ring
  · rw [← h (i - m / 4) (by omega), ← h i (by omega)]; ring

theorem sg_pow_half (k : ℕ) : 2 ^ (k + 2) / 2 = 2 ^ (k + 1) := by
  rw [pow_succ]; omega

theorem sg_pow_mod4 (k : ℕ) : 2 ^ (k + 2) % 4 = 0 := by
  rw [show 2 ^ (k + 2) = 4 * 2 ^ k by ring]; simp

theorem sg_pow_quarter (k : ℕ) : 2 ^ (k + 2) / 4 = 2 ^ k := by
  rw [show 2 ^ (k + 2) = 4 * 2 ^ k by ring]; omega

/-- Local linearity of the exact split. -/
theorem sg_split_lin (m : ℕ) (hm : m % 4 = 0) (t₁ t₂ Δ : WalkPoly ℝ) (h : ∀ i < m, t₁ i - t₂ i = Δ i) :
    ∀ i < m / 2, (exSplit m t₁).1 i - (exSplit m t₂).1 i = (exSplit m Δ).1 i ∧
      (exSplit m t₁).2 i - (exSplit m t₂).2 i = (exSplit m Δ).2 i := by
  intro i hi
  simp only [exSplit, exSplitSlot]
  split_ifs with h1
  · rw [← h (2 * i) (by omega), ← h (2 * i + 1) (by omega), ← h (m / 2 + 2 * i) (by omega),
      ← h (m / 2 + 2 * i + 1) (by omega)]
    constructor <;> ring
  · rw [← h (2 * (i - m / 4)) (by omega), ← h (2 * (i - m / 4) + 1) (by omega),
      ← h (m / 2 + 2 * (i - m / 4)) (by omega), ← h (m / 2 + 2 * (i - m / 4) + 1) (by omega)]
    constructor <;> ring

/-- The linear center shift of a subtree (exact arithmetic with correction `cor`): the centers of
the input `t₁` minus those of `t₂` are `shiftF … (t₁ − t₂)`, visit by visit. -/
noncomputable def shiftF (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (tree : Bool) :
    ℕ → ℕ → ℕ → WalkPoly ℝ → ℕ → ℝ
  | 0, _, _, Δ => fun j => if j = 0 then Δ 0 else Δ 1
  | k + 1, d, p, Δ => fun j =>
    if j < 2 ^ (k + 1) then shiftF cor tree k (d + 1) (2 * p + 1) (exSplit (2 ^ (k + 2)) Δ).2 j
    else shiftF cor tree k (d + 1) (2 * p)
      (fun i => if tree then
          (exSplit (2 ^ (k + 2)) Δ).1 i -
            cor (2 ^ (k + 2)) d (2 ^ d - 1 - p) (exSplit (2 ^ (k + 2)) Δ).2 i
        else (exSplit (2 ^ (k + 2)) Δ).1 i +
            cor (2 ^ (k + 2)) d p (exSplit (2 ^ (k + 2)) Δ).2 i) (j - 2 ^ (k + 1))

/-- The leaf slot of visit `j` of a subtree. -/
def slotF (n : ℕ) (tree : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, p, _ => if tree then n / 2 + p else p
  | k + 1, p, j => if j < 2 ^ (k + 1) then slotF n tree k (2 * p + 1) j
    else slotF n tree k (2 * p) (j - 2 ^ (k + 1))

/-- The (signed) even-child input of the shift recursion. -/
noncomputable def evenIn (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (tree : Bool) (k d p : ℕ)
    (Δ : WalkPoly ℝ) : WalkPoly ℝ := fun i =>
  if tree then (exSplit (2 ^ (k + 2)) Δ).1 i - cor (2 ^ (k + 2)) d (2 ^ d - 1 - p) (exSplit (2 ^ (k + 2)) Δ).2 i
  else (exSplit (2 ^ (k + 2)) Δ).1 i + cor (2 ^ (k + 2)) d p (exSplit (2 ^ (k + 2)) Δ).2 i

theorem shiftF_succ (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (tree : Bool) (k d p : ℕ)
    (Δ : WalkPoly ℝ) (j : ℕ) :
    shiftF cor tree (k + 1) d p Δ j =
      if j < 2 ^ (k + 1) then shiftF cor tree k (d + 1) (2 * p + 1) (exSplit (2 ^ (k + 2)) Δ).2 j
      else shiftF cor tree k (d + 1) (2 * p) (evenIn cor tree k d p Δ) (j - 2 ^ (k + 1)) := by
  rfl

theorem sg_wt_visits (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (rm : WalkPoly ℝ → WalkPoly ℝ)
    (n : ℕ) (tree : Bool) (res : ℕ → ℤ) (z : History) (k d p : ℕ) (t : WalkPoly ℝ) :
    (walkTree (exactArith cor rm) n tree res z (k + 1) d p t).visits =
      (walkTree (exactArith cor rm) n tree res z k (d + 1) (2 * p + 1) (exSplit (2 ^ (k + 2)) t).2).visits ++
      (walkTree (exactArith cor rm) n tree res z k (d + 1) (2 * p) (fun i => if tree then
          (exSplit (2 ^ (k + 2)) t).1 i - cor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p)
            (walkTree (exactArith cor rm) n tree res z k (d + 1) (2 * p + 1) (exSplit (2 ^ (k + 2)) t).2).ret i
        else (exSplit (2 ^ (k + 2)) t).1 i + cor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p)
            (walkTree (exactArith cor rm) n tree res z k (d + 1) (2 * p + 1) (exSplit (2 ^ (k + 2)) t).2).ret i)).visits := by
  rfl

/-- Visit structure: slots and center differences of two exact runs. -/
theorem sg_visits (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (rm : WalkPoly ℝ → WalkPoly ℝ)
    (hcor : CorLin cor) (n : ℕ) (tree : Bool) (res : ℕ → ℤ) (z : History) (k : ℕ) :
    ∀ (d p : ℕ) (t₁ t₂ Δ : WalkPoly ℝ), (∀ i < 2 ^ (k + 1), t₁ i - t₂ i = Δ i) →
      ∀ j < 2 ^ (k + 1),
        ((walkTree (exactArith cor rm) n tree res z k d p t₁).visits.getD j ⟨0, 0, 0⟩).center -
          ((walkTree (exactArith cor rm) n tree res z k d p t₂).visits.getD j ⟨0, 0, 0⟩).center =
            shiftF cor tree k d p Δ j ∧
        ((walkTree (exactArith cor rm) n tree res z k d p t₁).visits.getD j ⟨0, 0, 0⟩).slot =
          slotF n tree k p j := by
  induction k with
  | zero =>
    intro d p t₁ t₂ Δ h j hj
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    interval_cases j
    · simp only [walkTree, exactArith, List.getD_cons_zero, shiftF, slotF, if_true]
      exact ⟨by rw [← h0]; ring, trivial⟩
    · simp only [walkTree, exactArith, List.getD_cons_succ, List.getD_cons_zero, shiftF, slotF,
        one_ne_zero, if_false]
      exact ⟨by rw [← h1]; ring, trivial⟩
  | succ k ih =>
    intro d p t₁ t₂ Δ h j hj
    have hm4 := sg_pow_mod4 k
    have hm2 := sg_pow_half k
    have hsp := sg_split_lin (2 ^ (k + 2)) hm4 t₁ t₂ Δ (fun i hi => h i (by
      rw [show k + 1 + 1 = k + 2 by ring]; exact hi))
    rw [hm2] at hsp
    rw [sg_wt_visits, sg_wt_visits, shiftF_succ]
    simp only [slotF]
    have hlenR := Math.Walk.walkTree_len (exactArith cor rm) n tree res z k (d + 1) (2 * p + 1)
    by_cases hj1 : j < 2 ^ (k + 1)
    · rw [List.getD_append _ _ _ _ (by rw [hlenR]; exact hj1),
        List.getD_append _ _ _ _ (by rw [hlenR]; exact hj1)]
      simp only [hj1, if_true]
      exact ih (d + 1) (2 * p + 1) _ _ _ (fun i hi => (hsp i hi).2) j hj1
    · rw [List.getD_append_right _ _ _ _ (by rw [hlenR]; omega),
        List.getD_append_right _ _ _ _ (by rw [hlenR]; omega), hlenR, hlenR]
      simp only [hj1, if_false]
      apply ih (d + 1) (2 * p) _ _ _ _ (j - 2 ^ (k + 1)) (by rw [pow_succ] at hj; omega)
      intro i hi
      have hr : ∀ i' < 2 ^ (k + 2) / 2,
          (walkTree (exactArith cor rm) n tree res z k (d + 1) (2 * p + 1) (exSplit (2 ^ (k + 2)) t₁).2).ret i' -
            (walkTree (exactArith cor rm) n tree res z k (d + 1) (2 * p + 1) (exSplit (2 ^ (k + 2)) t₂).2).ret i' =
          (exSplit (2 ^ (k + 2)) Δ).2 i' := by
        intro i' hi'
        rw [hm2] at hi'
        rw [Math.Walk.walk_return_cancellation cor rm n tree res z k (d + 1) (2 * p + 1) _ i' hi',
          Math.Walk.walk_return_cancellation cor rm n tree res z k (d + 1) (2 * p + 1) _ i' hi',
          ← (hsp i' hi').2]
        ring
      have hc := hcor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) _ _ _ hm4 hr i (by rw [hm2]; exact hi)
      have hs1 := (hsp i hi).1
      simp only [evenIn]
      cases tree
      · simp only [Bool.false_eq_true, if_false] at hc ⊢
        rw [← hs1, ← hc]; ring
      · simp only [if_true] at hc ⊢
        rw [← hs1, ← hc]; ring

/-- Local linearity of the shift. -/
theorem sg_shift_lin (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (hcor : CorLin cor) (tree : Bool)
    (k : ℕ) : ∀ (d p : ℕ) (Δ₁ Δ₂ Δ : WalkPoly ℝ), (∀ i < 2 ^ (k + 1), Δ₁ i - Δ₂ i = Δ i) →
      ∀ j < 2 ^ (k + 1), shiftF cor tree k d p Δ₁ j - shiftF cor tree k d p Δ₂ j = shiftF cor tree k d p Δ j := by
  induction k with
  | zero =>
    intro d p Δ₁ Δ₂ Δ h j hj
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    interval_cases j
    · simp only [shiftF, if_true]; exact h0
    · simp only [shiftF, one_ne_zero, if_false]; exact h1
  | succ k ih =>
    intro d p Δ₁ Δ₂ Δ h j hj
    have hm4 := sg_pow_mod4 k
    have hm2 := sg_pow_half k
    have hsp := sg_split_lin (2 ^ (k + 2)) hm4 Δ₁ Δ₂ Δ (fun i hi => h i (by
      rw [show k + 1 + 1 = k + 2 by ring]; exact hi))
    rw [hm2] at hsp
    rw [shiftF_succ, shiftF_succ, shiftF_succ]
    by_cases hj1 : j < 2 ^ (k + 1)
    · simp only [hj1, if_true]
      exact ih (d + 1) (2 * p + 1) _ _ _ (fun i hi => (hsp i hi).2) j hj1
    · simp only [hj1, if_false]
      apply ih (d + 1) (2 * p) _ _ _ _ (j - 2 ^ (k + 1)) (by rw [pow_succ] at hj; omega)
      intro i hi
      have hc := hcor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) _ _ _ hm4
        (fun i' hi' => (hsp i' (by rw [hm2] at hi'; exact hi')).2) i (by rw [hm2]; exact hi)
      have hs1 := (hsp i hi).1
      unfold evenIn
      cases tree
      · simp only [Bool.false_eq_true, if_false] at hc ⊢
        rw [← hs1, ← hc]; ring
      · simp only [if_true] at hc ⊢
        rw [← hs1, ← hc]; ring

/-- Energy of a shift in the standard deviations `σ`. -/
noncomputable def shiftEn (σ : ℕ → ℝ) (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (n : ℕ)
    (tree : Bool) (k d p : ℕ) (Δ : WalkPoly ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (k + 1)), (shiftF cor tree k d p Δ j / σ (slotF n tree k p j)) ^ 2

/-- `centerDiffBy` of two exact runs is the root of the shift energy. -/
theorem sg_centerDiff_eq (σ : ℕ → ℝ) (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ)
    (rm : WalkPoly ℝ → WalkPoly ℝ) (hcor : CorLin cor) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (z : History) (k d p : ℕ) (t₁ t₂ : WalkPoly ℝ) :
    centerDiffBy σ (walkTree (exactArith cor rm) n tree res z k d p t₁)
        (walkTree (exactArith cor rm) n tree res z k d p t₂) =
      Real.sqrt (shiftEn σ cor n tree k d p (fun i => t₁ i - t₂ i)) := by
  unfold centerDiffBy shiftEn
  congr 1
  rw [sg_sum_zip (fun (v w : Visit ℝ) => ((v.center - w.center) / σ v.slot) ^ 2) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ _ _
    (2 ^ (k + 1)) (Math.Walk.walkTree_len _ _ _ _ _ _ _ _ _) (Math.Walk.walkTree_len _ _ _ _ _ _ _ _ _)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  obtain ⟨h1, h2⟩ := sg_visits cor rm hcor n tree res z k d p t₁ t₂ _ (fun i _ => rfl) j hj
  rw [h1, h2]

/-! ### B. The spectrum of the ideal nodes -/

/-- The entries of a node lie in `[q/U_w, q U_w]`, `w` the node width (both the `a`-tree and the
mirrored `q²/a` tree). -/
theorem sg_entry_bounds (a : ℕ → ℝ) (L : ℕ) (hR : Sensitivity.RootMeans a L) (d : ℕ) (hd : d ≤ L)
    (p : ℕ) (hp : p < 2 ^ d) (j : ℕ) (hj : j < 2 ^ (L - d)) :
    0 < Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + j) ∧
    12289 / Math.uTop (2 ^ (L - d)) ≤ Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + j) ∧
      Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + j) ≤ 12289 * Math.uTop (2 ^ (L - d)) ∧
      12289 / Math.uTop (2 ^ (L - d)) ≤ (12289 : ℝ) ^ 2 / Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + j) ∧
      (12289 : ℝ) ^ 2 / Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + j) ≤ 12289 * Math.uTop (2 ^ (L - d)) := by
  obtain ⟨hpos, hsum, hrec⟩ := sg_node_means a L hR d hd p hp
  set W := 2 ^ (L - d) with hWdef
  set e : Fin W → ℝ := fun j => Math.idealLevel a (2 ^ L) d (p * W + j)
  have hWR : ((W : ℕ) : ℝ) = (2 : ℝ) ^ (L - d) := by simp [W]
  have hT : Math.TwoSided 12289 16823 16823 e := by
    refine ⟨fun j => hpos j j.2, ?_, ?_⟩
    · rw [hWR, Finset.sum_fin_eq_sum_range]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) hsum
      rw [dif_pos (Finset.mem_range.1 hi)]
    · rw [hWR, Finset.sum_fin_eq_sum_range]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) hrec
      rw [dif_pos (Finset.mem_range.1 hi)]
  have hT' : Math.TwoSided 12289 16823 16823 (fun j => (12289 : ℝ) ^ 2 / e j) := by
    refine ⟨fun j => by have := hpos j j.2; positivity, ?_, ?_⟩
    · exact hT.recip_sum_le
    · have : ∀ j, (12289 : ℝ) ^ 2 / ((12289 : ℝ) ^ 2 / e j) = e j := by
        intro j; have := hpos j j.2; field_simp
      simp only [this]; exact hT.sum_le
  have h1 := Math.twoSided_extremes e hT ⟨j, hj⟩
  have h2 := Math.twoSided_extremes _ hT' ⟨j, hj⟩
  exact ⟨hpos j hj, h1.1, h1.2, h2.1, h2.2⟩

/-! ### C. The ideal energy identity -/

/-- The quadratic form with an explicit number of coordinates `m`. -/
noncomputable def qm (lam : ℕ → ℝ) (m : ℕ) (Δ : WalkPoly ℝ) : ℝ :=
  2 / m * ∑ j ∈ Finset.range (m / 2), lam j * (Δ j ^ 2 + Δ (m / 2 + j) ^ 2)

theorem sg_rot_re (c s xr yr xi yi ρ : ℝ) (hcs : s ^ 2 + c ^ 2 = 1) :
    ((xr - yr) * c + (xi - yi) * s) / 2 * (ρ * c) - ((xi - yi) * c - (xr - yr) * s) / 2 * (ρ * s) =
      ρ * (xr - yr) / 2 := by
  linear_combination (ρ * (xr - yr) / 2) * hcs

theorem sg_rot_im (c s xr yr xi yi ρ : ℝ) (hcs : s ^ 2 + c ^ 2 = 1) :
    ((xr - yr) * c + (xi - yi) * s) / 2 * (ρ * s) + ((xi - yi) * c - (xr - yr) * s) / 2 * (ρ * c) =
      ρ * (xi - yi) / 2 := by
  linear_combination (ρ * (xi - yi) / 2) * hcs

theorem sg_rot_norm (c s xr yr xi yi : ℝ) (hcs : s ^ 2 + c ^ 2 = 1) :
    (((xr - yr) * c + (xi - yi) * s) / 2) ^ 2 + (((xi - yi) * c - (xr - yr) * s) / 2) ^ 2 =
      ((xr - yr) ^ 2 + (xi - yi) ^ 2) / 4 := by
  linear_combination (((xr - yr) ^ 2 + (xi - yi) ^ 2) / 4) * hcs

/-- One slot pair: `X|u|² + Y|w|² = 2(H |s₂|² + A |s₁ + rζ s₂|²)`. -/
theorem sg_slot_identity (X Y c s xr yr xi yi : ℝ) (hX : 0 < X) (hY : 0 < Y) (hcs : s ^ 2 + c ^ 2 = 1) :
    X * (xr ^ 2 + xi ^ 2) + Y * (yr ^ 2 + yi ^ 2) =
      2 * (Sensitivity.harm X Y * ((((xr - yr) * c + (xi - yi) * s) / 2) ^ 2 +
            (((xi - yi) * c - (xr - yr) * s) / 2) ^ 2) +
        Sensitivity.arith X Y *
          (((xr + yr) / 2 + (((xr - yr) * c + (xi - yi) * s) / 2 * ((X - Y) / (X + Y) * c) -
              ((xi - yi) * c - (xr - yr) * s) / 2 * ((X - Y) / (X + Y) * s))) ^ 2 +
            ((xi + yi) / 2 + (((xr - yr) * c + (xi - yi) * s) / 2 * ((X - Y) / (X + Y) * s) +
              ((xi - yi) * c - (xr - yr) * s) / 2 * ((X - Y) / (X + Y) * c))) ^ 2)) := by
  rw [sg_rot_norm c s xr yr xi yi hcs, sg_rot_re c s xr yr xi yi _ hcs, sg_rot_im c s xr yr xi yi _ hcs]
  unfold Sensitivity.harm Sensitivity.arith
  have hXY : 0 < X + Y := by linarith
  field_simp
  ring

/-- One level of the quadratic form: the parent form is the odd child's form of `s₂` plus the
even child's form of `s₁ + ℓ s₂`, `ℓ = r(X, Y) ζ` (harmonic odd child, arithmetic even child). -/
theorem sg_qm_step (k : ℕ) (lam lo le : ℕ → ℝ) (w : ℕ → ℝ × ℝ) (Δ : WalkPoly ℝ)
    (hpos : ∀ i < 2 ^ k, 0 < lam (2 * i) ∧ 0 < lam (2 * i + 1))
    (ho : ∀ i < 2 ^ k, lo i = Sensitivity.harm (lam (2 * i)) (lam (2 * i + 1)))
    (he : ∀ i < 2 ^ k, le i = Sensitivity.arith (lam (2 * i)) (lam (2 * i + 1)))
    (hw : ∀ i < 2 ^ k, w i =
      ((lam (2 * i) - lam (2 * i + 1)) / (lam (2 * i) + lam (2 * i + 1)) * Real.cos (theta (2 ^ k + i)),
       (lam (2 * i) - lam (2 * i + 1)) / (lam (2 * i) + lam (2 * i + 1)) * Real.sin (theta (2 ^ k + i)))) :
    qm lam (2 ^ (k + 2)) Δ =
      qm lo (2 ^ (k + 1)) (exSplit (2 ^ (k + 2)) Δ).2 +
        qm le (2 ^ (k + 1)) (fun i => (exSplit (2 ^ (k + 2)) Δ).1 i + slotMul (2 ^ (k + 2)) w (exSplit (2 ^ (k + 2)) Δ).2 i) := by
  unfold qm
  have h1 : 2 ^ (k + 2) / 2 = 2 * 2 ^ k := by rw [sg_pow_half, pow_succ]; ring
  have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
  have hq : 2 ^ (k + 2) / 4 = 2 ^ k := sg_pow_quarter k
  rw [h1, h2, Sensitivity.sum_pairs]
  have hterm : ∀ i ∈ Finset.range (2 ^ k),
      lam (2 * i) * (Δ (2 * i) ^ 2 + Δ (2 * 2 ^ k + 2 * i) ^ 2) +
        lam (2 * i + 1) * (Δ (2 * i + 1) ^ 2 + Δ (2 * 2 ^ k + (2 * i + 1)) ^ 2) =
      2 * (lo i * ((exSplit (2 ^ (k + 2)) Δ).2 i ^ 2 + (exSplit (2 ^ (k + 2)) Δ).2 (2 ^ k + i) ^ 2) +
        le i * (((exSplit (2 ^ (k + 2)) Δ).1 i + slotMul (2 ^ (k + 2)) w (exSplit (2 ^ (k + 2)) Δ).2 i) ^ 2 +
          ((exSplit (2 ^ (k + 2)) Δ).1 (2 ^ k + i) +
            slotMul (2 ^ (k + 2)) w (exSplit (2 ^ (k + 2)) Δ).2 (2 ^ k + i)) ^ 2)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨hX, hY⟩ := hpos i hi
    have hw' := hw i hi
    have hn1 : ¬ (2 ^ k + i < 2 ^ k) := by omega
    have hn2 : 2 ^ k + i - 2 ^ k = i := by omega
    rw [ho i hi, he i hi]
    simp only [exSplit, exSplitSlot, slotMul, cmul, hq, h1, hi, hn1, hn2, if_true, if_false, hw']
    rw [show 2 * 2 ^ k + (2 * i + 1) = 2 * 2 ^ k + 2 * i + 1 by ring]
    linear_combination sg_slot_identity (lam (2 * i)) (lam (2 * i + 1)) (Real.cos (theta (2 ^ k + i)))
      (Real.sin (theta (2 ^ k + i))) (Δ (2 * i)) (Δ (2 * i + 1)) (Δ (2 * 2 ^ k + 2 * i))
      (Δ (2 * 2 ^ k + 2 * i + 1)) hX hY (Real.sin_sq_add_cos_sq _)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp

/-! ### C2. Spectrum of the walk's subtrees and the ideal energy identity -/

-- `σ_sig > 0`
theorem sg_sigmaSig_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Math.sigmaSig n := by
  unfold Math.sigmaSig
  have h4 : (1 : ℝ) < 4 * (n : ℝ) * (1 + Real.sqrt ((n : ℝ) / 4 * 2 ^ 64)) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := Real.sqrt_nonneg ((n : ℝ) / 4 * 2 ^ 64)
    nlinarith
  have := Real.log_pos h4
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 12289 by norm_num)
  have := Real.sqrt_pos.2 (show 0 < Real.log (4 * (n : ℝ) * (1 + Real.sqrt ((n : ℝ) / 4 * 2 ^ 64))) /
    (2 * Real.pi ^ 2) by positivity)
  positivity

theorem sg_nw (n L d : ℕ) (hn : n = 2 ^ (L + 1)) (hd : d ≤ L) : n / 2 ^ (d + 1) = 2 ^ (L - d) := by
  rw [hn, Nat.pow_div (by omega) (by norm_num)]; congr 1; omega

theorem sg_n2 (n L : ℕ) (hn : n = 2 ^ (L + 1)) : n / 2 = 2 ^ L := by
  rw [hn, pow_succ]; omega

theorem sg_subSpec_eq {n : ℕ} (f g : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1)) (tree : Bool) (d p j : ℕ)
    (hd : d ≤ L) :
    subSpec f g tree d p j =
      if tree then (12289 : ℝ) ^ 2 /
          Math.idealLevel (Math.Spectrum.slotDiag f g) (2 ^ L) d ((2 ^ d - 1 - p) * 2 ^ (L - d) + j)
      else Math.idealLevel (Math.Spectrum.slotDiag f g) (2 ^ L) d (p * 2 ^ (L - d) + j) := by
  unfold subSpec
  rw [sg_nw n L d hn hd, sg_n2 n L hn]

theorem sg_subSpec_bounds {n : ℕ} (f g : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1))
    (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (tree : Bool) (d p j : ℕ)
    (hd : d ≤ L) (hp : p < 2 ^ d) (hj : j < 2 ^ (L - d)) :
    0 < subSpec f g tree d p j ∧ 12289 / Math.uTop (2 ^ (L - d)) ≤ subSpec f g tree d p j ∧
      subSpec f g tree d p j ≤ 12289 * Math.uTop (2 ^ (L - d)) := by
  rw [sg_subSpec_eq f g L hn tree d p j hd]
  cases tree
  · obtain ⟨h0, h1, h2, -, -⟩ := sg_entry_bounds _ L hR d hd p hp j hj
    exact ⟨h0, h1, h2⟩
  · obtain ⟨h0, -, -, h3, h4⟩ := sg_entry_bounds _ L hR d hd (2 ^ d - 1 - p) (by omega) j hj
    exact ⟨by simp only [if_true]; positivity, h3, h4⟩

theorem sg_recip_arith (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (12289 : ℝ) ^ 2 / Sensitivity.arith x y =
      Sensitivity.harm ((12289 : ℝ) ^ 2 / x) ((12289 : ℝ) ^ 2 / y) := by
  unfold Sensitivity.arith Sensitivity.harm; field_simp; ring

theorem sg_recip_harm (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (12289 : ℝ) ^ 2 / Sensitivity.harm x y =
      Sensitivity.arith ((12289 : ℝ) ^ 2 / x) ((12289 : ℝ) ^ 2 / y) := by
  unfold Sensitivity.arith Sensitivity.harm; field_simp; ring

/-- Children of a walk node: the odd child (visited first) carries the harmonic spectrum, the even
child the arithmetic one (both trees). -/
theorem sg_subSpec_child {n : ℕ} (f g : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1))
    (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (tree : Bool) (d p j : ℕ)
    (hd : d < L) (hp : p < 2 ^ d) (hj : j < 2 ^ (L - (d + 1))) :
    subSpec f g tree (d + 1) (2 * p + 1) j =
        Sensitivity.harm (subSpec f g tree d p (2 * j)) (subSpec f g tree d p (2 * j + 1)) ∧
      subSpec f g tree (d + 1) (2 * p) j =
        Sensitivity.arith (subSpec f g tree d p (2 * j)) (subSpec f g tree d p (2 * j + 1)) := by
  have hj2 : 2 * j + 1 < 2 ^ (L - d) := by
    have : 2 ^ (L - d) = 2 * 2 ^ (L - (d + 1)) := by rw [← pow_succ']; congr 1; omega
    omega
  rw [sg_subSpec_eq f g L hn tree (d + 1) _ j hd, sg_subSpec_eq f g L hn tree (d + 1) _ j hd,
    sg_subSpec_eq f g L hn tree d p _ hd.le, sg_subSpec_eq f g L hn tree d p _ hd.le]
  cases tree
  · simp only [Bool.false_eq_true, if_false]
    have e1 := sg_child_eq (Math.Spectrum.slotDiag f g) L d p 1 j hd (by norm_num) hj
    have e0 := sg_child_eq (Math.Spectrum.slotDiag f g) L d p 0 j hd (by norm_num) hj
    simp only [one_ne_zero, if_false, if_true, add_zero] at e1 e0
    rw [show p * 2 ^ (L - d) + (2 * j + 1) = p * 2 ^ (L - d) + 2 * j + 1 by ring]
    exact ⟨e1, e0⟩
  · simp only [if_true]
    set ps := 2 ^ d - 1 - p
    have hps : ps < 2 ^ d := by omega
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have i1 : 2 ^ (d + 1) - 1 - (2 * p + 1) = 2 * ps + 0 := by omega
    have i0 : 2 ^ (d + 1) - 1 - 2 * p = 2 * ps + 1 := by omega
    rw [i1, i0, sg_child_eq _ L d ps 0 j hd (by norm_num) hj, sg_child_eq _ L d ps 1 j hd (by norm_num) hj]
    simp only [one_ne_zero, if_false, if_true]
    obtain ⟨hx, -⟩ := sg_entry_bounds _ L hR d hd.le ps hps (2 * j) (by omega)
    obtain ⟨hy, -⟩ := sg_entry_bounds _ L hR d hd.le ps hps (2 * j + 1) hj2
    rw [show ps * 2 ^ (L - d) + 2 * j + 1 = ps * 2 ^ (L - d) + (2 * j + 1) by ring]
    exact ⟨sg_recip_arith _ _ hx hy, sg_recip_harm _ _ hx hy⟩

/-- The ideal standard deviations at the leaves: `σ₀ = σ_sig/√λ`. -/
theorem sg_idealSigma_leaf {n : ℕ} (f g : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1))
    (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (tree : Bool) (p : ℕ) (hp : p < 2 ^ L) :
    idealSigma f g (slotF n tree 0 p 0) = Math.sigmaSig n / Real.sqrt (subSpec f g tree L p 0) := by
  have hn2 := sg_n2 n L hn
  have hlog : Nat.log2 (n / 2) = L := by rw [hn2, Nat.log2_two_pow]
  rw [sg_subSpec_eq f g L hn tree L p 0 le_rfl]
  simp only [Nat.sub_self, pow_zero, mul_one, add_zero]
  unfold idealSigma Math.idealLeafSigma Math.idealLeaf
  cases tree
  · simp only [slotF, Bool.false_eq_true, if_false, hn2, hp, if_true, Nat.log2_two_pow]
  · simp only [slotF, if_true, hn2, Nat.log2_two_pow]
    have hnot : ¬ (2 ^ L + p < 2 ^ L) := by omega
    have hidx : n - 1 - (2 ^ L + p) = 2 ^ L - 1 - p := by rw [hn, pow_succ]; omega
    rw [if_neg hnot, hidx]
    obtain ⟨hx, -⟩ := sg_entry_bounds _ L hR L le_rfl (2 ^ L - 1 - p) (by omega) 0
      (by simp)
    simp only [Nat.sub_self, pow_zero, mul_one, add_zero] at hx
    rw [Real.sqrt_div' _ hx.le, Real.sqrt_sq (by norm_num)]
    field_simp

theorem sg_idealCorrect_lin (T : IdealTree) : CorLin (idealCorrect T) :=
  slotMul_corLin (fun m d p i => idealMult T m d p i)

/-- The ideal energy identity, induction over the subtree. -/
theorem sg_ideal_energy {n : ℕ} (f g F G : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1))
    (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (tree : Bool) (k : ℕ) :
    ∀ d p, k + d = L → p < 2 ^ d → ∀ Δ : WalkPoly ℝ,
      shiftEn (idealSigma f g) (idealCorrect (Math.Walk.idealTreeOf f g F G)) n tree k d p Δ =
        qm (subSpec f g tree d p) (2 ^ (k + 1)) Δ / Math.sigmaSig n ^ 2 := by
  have hσ := sg_sigmaSig_pos n (by rw [hn]; exact Nat.one_le_two_pow)
  induction k with
  | zero =>
    intro d p hkd hp Δ
    simp only [zero_add] at hkd
    subst hkd
    obtain ⟨hl, -, -⟩ := sg_subSpec_bounds f g d hn hR tree d p 0 le_rfl hp (by simp)
    unfold shiftEn qm
    simp only [zero_add, pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.reduceDiv, shiftF, slotF, if_true, one_ne_zero, if_false]
    have e := sg_idealSigma_leaf f g d hn hR tree p hp
    simp only [slotF] at e
    rw [e, div_div_eq_mul_div, div_div_eq_mul_div, div_pow, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hl.le]
    push_cast
    field_simp
  | succ k ih =>
    intro d p hkd hp Δ
    have hdL : d < L := by omega
    have hsum : ∀ (F' : ℕ → ℝ), ∑ j ∈ Finset.range (2 ^ (k + 1 + 1)), F' j =
        ∑ j ∈ Finset.range (2 ^ (k + 1)), F' j + ∑ j ∈ Finset.range (2 ^ (k + 1)), F' (2 ^ (k + 1) + j) := by
      intro F'
      rw [show 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) by ring, Finset.sum_range_add]
    unfold shiftEn
    rw [hsum]
    have hR1 : ∀ j ∈ Finset.range (2 ^ (k + 1)),
        (shiftF (idealCorrect (Math.Walk.idealTreeOf f g F G)) tree (k + 1) d p Δ j /
          idealSigma f g (slotF n tree (k + 1) p j)) ^ 2 =
        (shiftF (idealCorrect (Math.Walk.idealTreeOf f g F G)) tree k (d + 1) (2 * p + 1)
            (exSplit (2 ^ (k + 2)) Δ).2 j / idealSigma f g (slotF n tree k (2 * p + 1) j)) ^ 2 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [shiftF_succ]; simp only [slotF, hj, if_true]
    have hL1 : ∀ j ∈ Finset.range (2 ^ (k + 1)),
        (shiftF (idealCorrect (Math.Walk.idealTreeOf f g F G)) tree (k + 1) d p Δ (2 ^ (k + 1) + j) /
          idealSigma f g (slotF n tree (k + 1) p (2 ^ (k + 1) + j))) ^ 2 =
        (shiftF (idealCorrect (Math.Walk.idealTreeOf f g F G)) tree k (d + 1) (2 * p)
            (evenIn (idealCorrect (Math.Walk.idealTreeOf f g F G)) tree k d p Δ) j /
          idealSigma f g (slotF n tree k (2 * p) j)) ^ 2 := by
      intro j hj
      have hn1 : ¬ (2 ^ (k + 1) + j < 2 ^ (k + 1)) := by omega
      rw [shiftF_succ]; simp only [slotF, hn1, if_false, Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl hR1, Finset.sum_congr rfl hL1]
    have eo := ih (d + 1) (2 * p + 1) (by omega) (by rw [pow_succ]; omega) (exSplit (2 ^ (k + 2)) Δ).2
    have ee := ih (d + 1) (2 * p) (by omega) (by rw [pow_succ]; omega)
      (evenIn (idealCorrect (Math.Walk.idealTreeOf f g F G)) tree k d p Δ)
    unfold shiftEn at eo ee
    rw [eo, ee, ← add_div]
    congr 1
    -- the quadratic form step
    have hLk : L - d = k + 1 := by omega
    have hLk1 : L - (d + 1) = k := by omega
    have hchild := fun j (hj : j < 2 ^ k) =>
      sg_subSpec_child f g L hn hR tree d p j hdL hp (by rw [hLk1]; exact hj)
    have hposl : ∀ i < 2 ^ k, 0 < subSpec f g tree d p (2 * i) ∧ 0 < subSpec f g tree d p (2 * i + 1) := by
      intro i hi
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      exact ⟨(sg_subSpec_bounds f g L hn hR tree d p (2 * i) hdL.le hp (by rw [hLk]; omega)).1,
        (sg_subSpec_bounds f g L hn hR tree d p (2 * i + 1) hdL.le hp (by rw [hLk]; omega)).1⟩
    -- the effective multiplier
    set w : ℕ → ℝ × ℝ := fun i => if tree then
        (-(idealMult (Math.Walk.idealTreeOf f g F G) (2 ^ (k + 2)) d (2 ^ d - 1 - p) i).1,
          -(idealMult (Math.Walk.idealTreeOf f g F G) (2 ^ (k + 2)) d (2 ^ d - 1 - p) i).2)
      else idealMult (Math.Walk.idealTreeOf f g F G) (2 ^ (k + 2)) d p i with hwdef
    have hev : evenIn (idealCorrect (Math.Walk.idealTreeOf f g F G)) tree k d p Δ =
        fun i => (exSplit (2 ^ (k + 2)) Δ).1 i + slotMul (2 ^ (k + 2)) w (exSplit (2 ^ (k + 2)) Δ).2 i := by
      funext i
      unfold evenIn idealCorrect
      cases tree
      · simp only [Bool.false_eq_true, if_false, hwdef]
      · simp only [if_true, hwdef, slotMul, cmul]
        split_ifs <;> ring
    rw [hev, show k + 1 + 1 = k + 2 by ring]
    symm
    apply sg_qm_step k _ _ _ w Δ hposl (fun i hi => (hchild i hi).1) (fun i hi => (hchild i hi).2)
    intro i hi
    have hq : 2 ^ (k + 2) / 4 = 2 ^ k := sg_pow_quarter k
    have hw2 : 2 * (2 ^ d - 1 - p) * 2 ^ k + 2 * i = (2 ^ d - 1 - p) * 2 ^ (L - d) + 2 * i := by
      rw [hLk, pow_succ]; ring
    have hw2' : 2 * p * 2 ^ k + 2 * i = p * 2 ^ (L - d) + 2 * i := by rw [hLk, pow_succ]; ring
    rw [sg_subSpec_eq f g L hn tree d p _ hdL.le, sg_subSpec_eq f g L hn tree d p _ hdL.le]
    simp only [hwdef, idealMult, Math.Walk.idealTreeOf, hq, sg_n2 n L hn]
    cases tree
    · simp only [Bool.false_eq_true, if_false]
      rw [hw2', show p * 2 ^ (L - d) + 2 * i + 1 = p * 2 ^ (L - d) + (2 * i + 1) by ring]
    · simp only [if_true]
      rw [hw2, show (2 ^ d - 1 - p) * 2 ^ (L - d) + 2 * i + 1 = (2 ^ d - 1 - p) * 2 ^ (L - d) + (2 * i + 1) by ring]
      obtain ⟨hx, -⟩ := sg_entry_bounds _ L hR d hdL.le (2 ^ d - 1 - p) (by omega) (2 * i) (by rw [hLk]; omega)
      obtain ⟨hy, -⟩ := sg_entry_bounds _ L hR d hdL.le (2 ^ d - 1 - p) (by omega) (2 * i + 1)
        (by rw [hLk]; omega)
      set x := Math.idealLevel (Math.Spectrum.slotDiag f g) (2 ^ L) d ((2 ^ d - 1 - p) * 2 ^ (L - d) + 2 * i)
      set y := Math.idealLevel (Math.Spectrum.slotDiag f g) (2 ^ L) d ((2 ^ d - 1 - p) * 2 ^ (L - d) + (2 * i + 1))
      have hr : (12289 ^ 2 / x - 12289 ^ 2 / y) / (12289 ^ 2 / x + 12289 ^ 2 / y) = -((x - y) / (x + y)) := by
        field_simp; ring
      rw [hr, Prod.mk.injEq]
      constructor <;> ring

/-! ### D. The stored tree against the ideal tree (perturbation) -/

/-- Minkowski for `√Σ (f/σ)²`. -/
theorem sg_mink (N : ℕ) (σ f g : ℕ → ℝ) :
    Real.sqrt (∑ j ∈ Finset.range N, ((f j + g j) / σ j) ^ 2) ≤
      Real.sqrt (∑ j ∈ Finset.range N, (f j / σ j) ^ 2) + Real.sqrt (∑ j ∈ Finset.range N, (g j / σ j) ^ 2) := by
  have h := Sensitivity.mink (Finset.range N) (fun _ => (1 : ℝ)) (fun j => f j / σ j) (fun j => g j / σ j)
    (fun _ _ => zero_le_one)
  simp only [mul_one] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply Finset.sum_congr rfl; intro j _; rw [add_div]

/-- Effective (signed) multiplier of walk node `(d, p)` for a multiplier family `M`. -/
noncomputable def effW (M : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ) (tree : Bool) (k d p : ℕ) (i : ℕ) : ℝ × ℝ :=
  if tree then (-(M (2 ^ (k + 2)) d (2 ^ d - 1 - p) i).1, -(M (2 ^ (k + 2)) d (2 ^ d - 1 - p) i).2)
  else M (2 ^ (k + 2)) d p i

theorem sg_evenIn_eq (M : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ) (tree : Bool) (k d p : ℕ) (Δ : WalkPoly ℝ) :
    evenIn (fun m d p r => slotMul m (M m d p) r) tree k d p Δ =
      fun i => (exSplit (2 ^ (k + 2)) Δ).1 i + slotMul (2 ^ (k + 2)) (effW M tree k d p) (exSplit (2 ^ (k + 2)) Δ).2 i := by
  funext i
  unfold evenIn effW
  cases tree
  · simp only [Bool.false_eq_true, if_false]
  · simp only [if_true, slotMul, cmul]
    split_ifs <;> ring

theorem sg_shiftEn_succ (σ : ℕ → ℝ) (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (n : ℕ) (tree : Bool)
    (k d p : ℕ) (Δ : WalkPoly ℝ) :
    shiftEn σ cor n tree (k + 1) d p Δ =
      shiftEn σ cor n tree k (d + 1) (2 * p + 1) (exSplit (2 ^ (k + 2)) Δ).2 +
        shiftEn σ cor n tree k (d + 1) (2 * p) (evenIn cor tree k d p Δ) := by
  unfold shiftEn
  rw [show Finset.range (2 ^ (k + 1 + 1)) = Finset.range (2 ^ (k + 1) + 2 ^ (k + 1)) by
    congr 1; ring, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl; intro j hj
    rw [Finset.mem_range] at hj
    rw [shiftF_succ]; simp only [slotF, hj, if_true]
  · apply Finset.sum_congr rfl; intro j hj
    have hn1 : ¬ (2 ^ (k + 1) + j < 2 ^ (k + 1)) := by omega
    rw [shiftF_succ]; simp only [slotF, hn1, if_false, Nat.add_sub_cancel_left]

/-- Energy of the difference of two shifts. -/
noncomputable def diffEn (σ : ℕ → ℝ) (c₁ c₂ : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (n : ℕ)
    (tree : Bool) (k d p : ℕ) (Δ : WalkPoly ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (k + 1)),
    ((shiftF c₁ tree k d p Δ j - shiftF c₂ tree k d p Δ j) / σ (slotF n tree k p j)) ^ 2

theorem sg_diffEn_succ (σ : ℕ → ℝ) (c₁ c₂ : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (n : ℕ)
    (tree : Bool) (k d p : ℕ) (Δ : WalkPoly ℝ) :
    diffEn σ c₁ c₂ n tree (k + 1) d p Δ =
      diffEn σ c₁ c₂ n tree k (d + 1) (2 * p + 1) (exSplit (2 ^ (k + 2)) Δ).2 +
        ∑ j ∈ Finset.range (2 ^ (k + 1)),
          ((shiftF c₁ tree k (d + 1) (2 * p) (evenIn c₁ tree k d p Δ) j -
            shiftF c₂ tree k (d + 1) (2 * p) (evenIn c₂ tree k d p Δ) j) / σ (slotF n tree k (2 * p) j)) ^ 2 := by
  unfold diffEn
  rw [show Finset.range (2 ^ (k + 1 + 1)) = Finset.range (2 ^ (k + 1) + 2 ^ (k + 1)) by
    congr 1; ring, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl; intro j hj
    rw [Finset.mem_range] at hj
    rw [shiftF_succ, shiftF_succ]; simp only [slotF, hj, if_true]
  · apply Finset.sum_congr rfl; intro j hj
    have hn1 : ¬ (2 ^ (k + 1) + j < 2 ^ (k + 1)) := by omega
    rw [shiftF_succ, shiftF_succ]; simp only [slotF, hn1, if_false, Nat.add_sub_cancel_left]

/-- `|ℓ x|² = |ℓ|²|x|²` slot by slot, summed with weights: the form of a slot product. -/
theorem sg_qm_slotMul (k : ℕ) (lo le : ℕ → ℝ) (δ : ℕ → ℝ × ℝ) (x : WalkPoly ℝ) (E : ℝ)
    (hlo : ∀ i < 2 ^ k, 0 ≤ lo i)
    (hE : ∀ i < 2 ^ k, le i * ((δ i).1 ^ 2 + (δ i).2 ^ 2) ≤ E * lo i) :
    qm le (2 ^ (k + 1)) (slotMul (2 ^ (k + 2)) δ x) ≤ E * qm lo (2 ^ (k + 1)) x := by
  unfold qm
  have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
  have hq : 2 ^ (k + 2) / 4 = 2 ^ k := sg_pow_quarter k
  rw [h2, mul_left_comm E]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  have hn1 : ¬ (2 ^ k + i < 2 ^ k) := by omega
  have hn2 : 2 ^ k + i - 2 ^ k = i := by omega
  simp only [slotMul, cmul, hq, hi, hn1, hn2, if_true, if_false]
  have e : ((x i * (δ i).1 - x (2 ^ k + i) * (δ i).2) ^ 2 + (x i * (δ i).2 + x (2 ^ k + i) * (δ i).1) ^ 2) =
      ((δ i).1 ^ 2 + (δ i).2 ^ 2) * (x i ^ 2 + x (2 ^ k + i) ^ 2) := by ring
  rw [e]
  have hX : 0 ≤ x i ^ 2 + x (2 ^ k + i) ^ 2 := by positivity
  calc le i * (((δ i).1 ^ 2 + (δ i).2 ^ 2) * (x i ^ 2 + x (2 ^ k + i) ^ 2))
      = (le i * ((δ i).1 ^ 2 + (δ i).2 ^ 2)) * (x i ^ 2 + x (2 ^ k + i) ^ 2) := by ring
    _ ≤ (E * lo i) * (x i ^ 2 + x (2 ^ k + i) ^ 2) := mul_le_mul_of_nonneg_right (hE i hi) hX
    _ = E * (lo i * (x i ^ 2 + x (2 ^ k + i) ^ 2)) := by ring

/-- Defect of walk node `(d, p)` (`m = 2^(k+2)` coordinates): `Σ_i (A_i/H_i) |ℓ̃_i − ℓ_i|²`. -/
noncomputable def nodeDefect {n : ℕ} (f g : Poly n) (Ms Mi : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ) (tree : Bool)
    (k d p : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ k),
    Sensitivity.ratioAH (subSpec f g tree d p (2 * i)) (subSpec f g tree d p (2 * i + 1)) *
      (((effW Ms tree k d p i).1 - (effW Mi tree k d p i).1) ^ 2 +
        ((effW Ms tree k d p i).2 - (effW Mi tree k d p i).2) ^ 2)

/-- Sum of the node defects of a subtree. -/
noncomputable def subDefect {n : ℕ} (f g : Poly n) (Ms Mi : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ) (tree : Bool) :
    ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | k + 1, d, p => nodeDefect f g Ms Mi tree k d p + subDefect f g Ms Mi tree k (d + 1) (2 * p + 1) +
      subDefect f g Ms Mi tree k (d + 1) (2 * p)

theorem sg_ratio_nonneg (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 ≤ Sensitivity.ratioAH x y := by
  unfold Sensitivity.ratioAH
  exact div_nonneg (sg_arith_pos x y hx hy).le (sg_harm_pos x y hx hy).le

theorem sg_nodeDefect_nonneg {n : ℕ} (f g : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1))
    (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (Ms Mi : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ)
    (tree : Bool) (k d p : ℕ) (hkd : k + 1 + d = L) (hp : p < 2 ^ d) :
    0 ≤ nodeDefect f g Ms Mi tree k d p := by
  apply Finset.sum_nonneg; intro i hi
  rw [Finset.mem_range] at hi
  have hLk : L - d = k + 1 := by omega
  apply mul_nonneg _ (by positivity)
  exact sg_ratio_nonneg _ _ (sg_subSpec_bounds f g L hn hR tree d p (2 * i) (by omega) hp
    (by rw [hLk, pow_succ]; omega)).1
    (sg_subSpec_bounds f g L hn hR tree d p (2 * i + 1) (by omega) hp (by rw [hLk, pow_succ]; omega)).1

theorem sg_subDefect_nonneg {n : ℕ} (f g : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1))
    (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (Ms Mi : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ)
    (tree : Bool) (k : ℕ) : ∀ d p, k + d = L → p < 2 ^ d → 0 ≤ subDefect f g Ms Mi tree k d p := by
  induction k with
  | zero => intro d p _ _; simp [subDefect]
  | succ k ih =>
    intro d p hkd hp
    simp only [subDefect]
    have := sg_nodeDefect_nonneg f g L hn hR Ms Mi tree k d p (by omega) hp
    have := ih (d + 1) (2 * p + 1) (by omega) (by rw [pow_succ]; omega)
    have := ih (d + 1) (2 * p) (by omega) (by rw [pow_succ]; omega)
    linarith

theorem sg_cs2 (Ko Ke e a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Ko ^ 2 * a ^ 2 + (Ke * b + e * a) ^ 2 ≤ (Ko ^ 2 + Ke ^ 2 + e ^ 2) * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (Ke * a - e * b), sq_nonneg (Ko * b)]

/-- (3) The perturbation induction: with `κ = √J_t/(1 − √J_t)`, every subtree whose defect is at
most `J_t` has `‖Sh Δ − Id Δ‖² ≤ (1+κ)² J_sub ‖Sh Δ‖²` (ideal standard deviations). -/
theorem sg_perturb {n : ℕ} (f g F G : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1))
    (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (Ms : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ)
    (tree : Bool) (Jt : ℝ) (hJt : 0 ≤ Jt) (hJ1 : Real.sqrt Jt < 1) (k : ℕ) :
    ∀ d p, k + d = L → p < 2 ^ d → subDefect f g Ms (idealMult (Math.Walk.idealTreeOf f g F G)) tree k d p ≤ Jt →
      ∀ Δ : WalkPoly ℝ,
        diffEn (idealSigma f g) (fun m d p r => slotMul m (Ms m d p) r)
            (idealCorrect (Math.Walk.idealTreeOf f g F G)) n tree k d p Δ ≤
          (1 + Real.sqrt Jt / (1 - Real.sqrt Jt)) ^ 2 *
            subDefect f g Ms (idealMult (Math.Walk.idealTreeOf f g F G)) tree k d p *
            shiftEn (idealSigma f g) (fun m d p r => slotMul m (Ms m d p) r) n tree k d p Δ := by
  set T := Math.Walk.idealTreeOf f g F G
  set Mi := idealMult T
  set cs : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ := fun m d p r => slotMul m (Ms m d p) r with hcs
  set κ := Real.sqrt Jt / (1 - Real.sqrt Jt) with hκ
  have hsJ := Real.sqrt_nonneg Jt
  have hκ0 : 0 ≤ κ := div_nonneg hsJ (by linarith)
  have hκfix : (1 + κ) * Real.sqrt Jt = κ := by
    rw [hκ]; field_simp; ring
  have hcsl : CorLin cs := slotMul_corLin Ms
  have hcil : CorLin (idealCorrect T) := sg_idealCorrect_lin T
  have hσ := sg_sigmaSig_pos n (by rw [hn]; exact Nat.one_le_two_pow)
  induction k with
  | zero =>
    intro d p _ _ _ Δ
    simp only [diffEn, subDefect, shiftF, mul_zero, zero_mul]
    simp
  | succ k ih =>
    intro d p hkd hp hJ Δ
    have hdL : d < L := by omega
    have hLk : L - d = k + 1 := by omega
    have hLk1 : L - (d + 1) = k := by omega
    set s := exSplit (2 ^ (k + 2)) Δ
    set Xs := evenIn cs tree k d p Δ
    set Xi := evenIn (idealCorrect T) tree k d p Δ
    set Jo := subDefect f g Ms Mi tree k (d + 1) (2 * p + 1)
    set Je := subDefect f g Ms Mi tree k (d + 1) (2 * p)
    set e2 := nodeDefect f g Ms Mi tree k d p
    have hJo0 := sg_subDefect_nonneg f g L hn hR Ms Mi tree k (d + 1) (2 * p + 1) (by omega)
      (by rw [pow_succ]; omega)
    have hJe0 := sg_subDefect_nonneg f g L hn hR Ms Mi tree k (d + 1) (2 * p) (by omega)
      (by rw [pow_succ]; omega)
    have he0 := sg_nodeDefect_nonneg f g L hn hR Ms Mi tree k d p (by omega) hp
    have hJsum : subDefect f g Ms Mi tree (k + 1) d p = e2 + Jo + Je := rfl
    rw [hJsum] at hJ ⊢
    -- children
    have IHo := ih (d + 1) (2 * p + 1) (by omega) (by rw [pow_succ]; omega) (by linarith) s.2
    have IHe := ih (d + 1) (2 * p) (by omega) (by rw [pow_succ]; omega) (by linarith) Xs
    -- energies
    set a2 := shiftEn (idealSigma f g) cs n tree k (d + 1) (2 * p + 1) s.2
    set b2 := shiftEn (idealSigma f g) cs n tree k (d + 1) (2 * p) Xs
    have ha0 : 0 ≤ a2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb0 : 0 ≤ b2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set Ko := (1 + κ) * Real.sqrt Jo
    set Ke := (1 + κ) * Real.sqrt Je
    have hKo : Ko ≤ κ := by
      rw [← hκfix]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by linarith)
    have hKo0 : 0 ≤ Ko := by positivity
    have hKe0 : 0 ≤ Ke := by positivity
    -- odd child difference
    have hDo : Real.sqrt (diffEn (idealSigma f g) cs (idealCorrect T) n tree k (d + 1) (2 * p + 1) s.2) ≤
        Ko * Real.sqrt a2 := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt hJo0, Real.sq_sqrt ha0]
      calc _ ≤ _ := IHo
        _ = _ := by ring
    -- even child: own difference
    have hDe : Real.sqrt (diffEn (idealSigma f g) cs (idealCorrect T) n tree k (d + 1) (2 * p) Xs) ≤
        Ke * Real.sqrt b2 := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt hJe0, Real.sq_sqrt hb0]
      calc _ ≤ _ := IHe
        _ = _ := by ring
    -- the ideal odd energy
    set io := shiftEn (idealSigma f g) (idealCorrect T) n tree k (d + 1) (2 * p + 1) s.2
    have hio : Real.sqrt io ≤ (1 + Ko) * Real.sqrt a2 := by
      have hm := sg_mink (2 ^ (k + 1)) (fun j => idealSigma f g (slotF n tree k (2 * p + 1) j))
        (fun j => shiftF cs tree k (d + 1) (2 * p + 1) s.2 j)
        (fun j => shiftF (idealCorrect T) tree k (d + 1) (2 * p + 1) s.2 j -
          shiftF cs tree k (d + 1) (2 * p + 1) s.2 j)
      simp only [add_sub_cancel] at hm
      have hsym : ∑ j ∈ Finset.range (2 ^ (k + 1)),
          ((shiftF (idealCorrect T) tree k (d + 1) (2 * p + 1) s.2 j -
            shiftF cs tree k (d + 1) (2 * p + 1) s.2 j) / idealSigma f g (slotF n tree k (2 * p + 1) j)) ^ 2 =
          diffEn (idealSigma f g) cs (idealCorrect T) n tree k (d + 1) (2 * p + 1) s.2 := by
        unfold diffEn; apply Finset.sum_congr rfl; intro j _; ring
      rw [hsym] at hm
      have hm' : Real.sqrt io ≤ Real.sqrt a2 +
          Real.sqrt (diffEn (idealSigma f g) cs (idealCorrect T) n tree k (d + 1) (2 * p + 1) s.2) := hm
      calc Real.sqrt io ≤ _ := hm'
        _ ≤ Real.sqrt a2 + Ko * Real.sqrt a2 := by linarith
        _ = _ := by ring
    -- the multiplier difference on the even child
    set Y : WalkPoly ℝ := slotMul (2 ^ (k + 2))
      (fun i => ((effW Ms tree k d p i).1 - (effW Mi tree k d p i).1,
        (effW Ms tree k d p i).2 - (effW Mi tree k d p i).2)) s.2
    have hXY : ∀ i < 2 ^ (k + 1), Xs i - Xi i = Y i := by
      intro i hi
      have e1 := congrFun (sg_evenIn_eq Ms tree k d p Δ) i
      have e2' := congrFun (sg_evenIn_eq Mi tree k d p Δ) i
      rw [show Xs i = evenIn (fun m d p r => slotMul m (Ms m d p) r) tree k d p Δ i from rfl, e1,
        show Xi i = evenIn (fun m d p r => slotMul m (Mi m d p) r) tree k d p Δ i from rfl, e2']
      simp only [Y, slotMul, cmul]
      split_ifs <;> ring
    have hYen : shiftEn (idealSigma f g) (idealCorrect T) n tree k (d + 1) (2 * p) Y ≤ e2 * io := by
      have hioe : io = qm (subSpec f g tree (d + 1) (2 * p + 1)) (2 ^ (k + 1)) s.2 / Math.sigmaSig n ^ 2 :=
        sg_ideal_energy f g F G L hn hR tree k (d + 1) (2 * p + 1) (by omega) (by rw [pow_succ]; omega) s.2
      rw [sg_ideal_energy f g F G L hn hR tree k (d + 1) (2 * p) (by omega) (by rw [pow_succ]; omega) Y,
        hioe, mul_div_assoc']
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sg_qm_slotMul k _ _ _ s.2 e2
      · intro i hi
        exact (sg_subSpec_bounds f g L hn hR tree (d + 1) (2 * p + 1) i (by omega)
          (by rw [pow_succ]; omega) (by rw [hLk1]; exact hi)).1.le
      · intro i hi
        obtain ⟨ho, he⟩ := sg_subSpec_child f g L hn hR tree d p i hdL hp (by rw [hLk1]; exact hi)
        rw [ho, he]
        have hx := (sg_subSpec_bounds f g L hn hR tree d p (2 * i) hdL.le hp (by rw [hLk, pow_succ]; omega)).1
        have hy := (sg_subSpec_bounds f g L hn hR tree d p (2 * i + 1) hdL.le hp
          (by rw [hLk, pow_succ]; omega)).1
        have hH := sg_harm_pos _ _ hx hy
        have hterm : Sensitivity.ratioAH (subSpec f g tree d p (2 * i)) (subSpec f g tree d p (2 * i + 1)) *
            (((effW Ms tree k d p i).1 - (effW Mi tree k d p i).1) ^ 2 +
              ((effW Ms tree k d p i).2 - (effW Mi tree k d p i).2) ^ 2) ≤ e2 := by
          have := Finset.single_le_sum (f := fun i => Sensitivity.ratioAH (subSpec f g tree d p (2 * i))
              (subSpec f g tree d p (2 * i + 1)) *
            (((effW Ms tree k d p i).1 - (effW Mi tree k d p i).1) ^ 2 +
              ((effW Ms tree k d p i).2 - (effW Mi tree k d p i).2) ^ 2))
            (fun j hj => by
              rw [Finset.mem_range] at hj
              exact mul_nonneg (sg_ratio_nonneg _ _
                (sg_subSpec_bounds f g L hn hR tree d p (2 * j) hdL.le hp (by rw [hLk, pow_succ]; omega)).1
                (sg_subSpec_bounds f g L hn hR tree d p (2 * j + 1) hdL.le hp
                  (by rw [hLk, pow_succ]; omega)).1) (by positivity))
            (Finset.mem_range.2 hi)
          exact this
        unfold Sensitivity.ratioAH at hterm
        simp only
        rw [div_mul_eq_mul_div, div_le_iff₀ hH] at hterm
        linarith
    have hYn : Real.sqrt (shiftEn (idealSigma f g) (idealCorrect T) n tree k (d + 1) (2 * p) Y) ≤
        Real.sqrt e2 * ((1 + Ko) * Real.sqrt a2) := by
      calc _ ≤ Real.sqrt (e2 * io) := Real.sqrt_le_sqrt hYen
        _ = Real.sqrt e2 * Real.sqrt io := Real.sqrt_mul he0 _
        _ ≤ _ := mul_le_mul_of_nonneg_left hio (Real.sqrt_nonneg _)
    -- the even part of the difference
    have hEven : Real.sqrt (∑ j ∈ Finset.range (2 ^ (k + 1)),
        ((shiftF cs tree k (d + 1) (2 * p) Xs j - shiftF (idealCorrect T) tree k (d + 1) (2 * p) Xi j) /
          idealSigma f g (slotF n tree k (2 * p) j)) ^ 2) ≤
        Ke * Real.sqrt b2 + Real.sqrt e2 * ((1 + Ko) * Real.sqrt a2) := by
      have hsplit : ∀ j < 2 ^ (k + 1),
          shiftF cs tree k (d + 1) (2 * p) Xs j - shiftF (idealCorrect T) tree k (d + 1) (2 * p) Xi j =
            (shiftF cs tree k (d + 1) (2 * p) Xs j - shiftF (idealCorrect T) tree k (d + 1) (2 * p) Xs j) +
              shiftF (idealCorrect T) tree k (d + 1) (2 * p) Y j := by
        intro j hj
        rw [← sg_shift_lin (idealCorrect T) hcil tree k (d + 1) (2 * p) Xs Xi Y hXY j hj]; ring
      rw [Finset.sum_congr rfl (fun j hj => by rw [hsplit j (Finset.mem_range.1 hj)])]
      refine le_trans (sg_mink _ _ _ _) (add_le_add hDe hYn)
    -- assemble
    rw [sg_diffEn_succ, sg_shiftEn_succ]
    set D2 := ∑ j ∈ Finset.range (2 ^ (k + 1)),
        ((shiftF cs tree k (d + 1) (2 * p) Xs j - shiftF (idealCorrect T) tree k (d + 1) (2 * p) Xi j) /
          idealSigma f g (slotF n tree k (2 * p) j)) ^ 2
    set D1 := diffEn (idealSigma f g) cs (idealCorrect T) n tree k (d + 1) (2 * p + 1) s.2
    have hD1 : D1 ≤ Ko ^ 2 * a2 := by
      have h0 : 0 ≤ D1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have := (Real.sqrt_le_left (by positivity)).1 hDo
      rw [mul_pow, Real.sq_sqrt ha0] at this; exact this
    have hD2 : D2 ≤ (Ke * Real.sqrt b2 + Real.sqrt e2 * (1 + Ko) * Real.sqrt a2) ^ 2 := by
      have h0 : 0 ≤ D2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have := (Real.sqrt_le_left (by positivity)).1 hEven
      calc D2 ≤ _ := this
        _ = _ := by ring
    have hcs2 := sg_cs2 Ko Ke (Real.sqrt e2 * (1 + Ko)) (Real.sqrt a2) (Real.sqrt b2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have q3 : (Real.sqrt e2 * (1 + Ko)) ^ 2 = e2 * (1 + Ko) ^ 2 := by rw [mul_pow, Real.sq_sqrt he0]
    rw [q3, Real.sq_sqrt ha0, Real.sq_sqrt hb0] at hcs2
    have hK1 : (1 + Ko) ^ 2 ≤ (1 + κ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hfin : Ko ^ 2 + Ke ^ 2 + e2 * (1 + Ko) ^ 2 ≤ (1 + κ) ^ 2 * (e2 + Jo + Je) := by
      have h1 : Ko ^ 2 = (1 + κ) ^ 2 * Jo := by rw [mul_pow, Real.sq_sqrt hJo0]
      have h2 : Ke ^ 2 = (1 + κ) ^ 2 * Je := by rw [mul_pow, Real.sq_sqrt hJe0]
      have h3 : e2 * (1 + Ko) ^ 2 ≤ e2 * (1 + κ) ^ 2 := mul_le_mul_of_nonneg_left hK1 he0
      rw [h1, h2]
      linarith
    calc D1 + D2 ≤ Ko ^ 2 * a2 + (Ke * Real.sqrt b2 + Real.sqrt e2 * (1 + Ko) * Real.sqrt a2) ^ 2 :=
          add_le_add hD1 hD2
      _ ≤ (Ko ^ 2 + Ke ^ 2 + e2 * (1 + Ko) ^ 2) * (a2 + b2) := by
          rw [show Ke * Real.sqrt b2 + Real.sqrt e2 * (1 + Ko) * Real.sqrt a2 =
            Ke * Real.sqrt b2 + Real.sqrt e2 * (1 + Ko) * Real.sqrt a2 from rfl]
          linarith [hcs2]
      _ ≤ (1 + κ) ^ 2 * (e2 + Jo + Je) * (a2 + b2) :=
          mul_le_mul_of_nonneg_right hfin (by linarith)

/-! ### E. The subtree defects against `J_inner` -/

theorem sg_subDefect_up {n : ℕ} (f g : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1))
    (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (Ms Mi : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ)
    (tree : Bool) (d : ℕ) : ∀ k p, k + d = L → p < 2 ^ d →
      subDefect f g Ms Mi tree k d p ≤ subDefect f g Ms Mi tree L 0 0 := by
  induction d with
  | zero =>
    intro k p hkd hp
    have : p = 0 := by simpa using hp
    subst this; simp only [add_zero] at hkd; subst hkd; exact le_rfl
  | succ d ih =>
    intro k p hkd hp
    have hb : p / 2 < 2 ^ d := by rw [pow_succ] at hp; omega
    refine le_trans ?_ (ih (k + 1) (p / 2) (by omega) hb)
    simp only [subDefect]
    have h1 := sg_nodeDefect_nonneg f g L hn hR Ms Mi tree k d (p / 2) (by omega) hb
    have h2 := sg_subDefect_nonneg f g L hn hR Ms Mi tree k (d + 1) (2 * (p / 2) + 1) (by omega)
      (by rw [pow_succ]; omega)
    have h3 := sg_subDefect_nonneg f g L hn hR Ms Mi tree k (d + 1) (2 * (p / 2)) (by omega)
      (by rw [pow_succ]; omega)
    rcases Nat.even_or_odd p with ⟨r, hr⟩ | ⟨r, hr⟩
    · have : 2 * (p / 2) = p := by omega
      rw [this] at h2 h3 ⊢; linarith
    · have : 2 * (p / 2) + 1 = p := by omega
      rw [this] at h2 ⊢; linarith

/-- Unrolled subtree defect. -/
theorem sg_subDefect_sum {n : ℕ} (f g : Poly n) (Ms Mi : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ) (tree : Bool) (k : ℕ) :
    ∀ d p, subDefect f g Ms Mi tree k d p =
      ∑ j ∈ Finset.range k, ∑ q ∈ Finset.range (2 ^ j), nodeDefect f g Ms Mi tree (k - 1 - j) (d + j) (p * 2 ^ j + q) := by
  induction k with
  | zero => intro d p; simp [subDefect]
  | succ k ih =>
    intro d p
    simp only [subDefect]
    rw [ih, ih, Finset.sum_range_succ']
    simp only [pow_zero, Finset.sum_range_one, mul_one, add_zero, Nat.sub_zero, Nat.add_sub_cancel]
    have hsplit : ∀ j ∈ Finset.range k,
        ∑ q ∈ Finset.range (2 ^ (j + 1)), nodeDefect f g Ms Mi tree (k - (j + 1)) (d + (j + 1)) (p * 2 ^ (j + 1) + q) =
          ∑ q ∈ Finset.range (2 ^ j), nodeDefect f g Ms Mi tree (k - 1 - j) (d + 1 + j) ((2 * p + 1) * 2 ^ j + q) +
          ∑ q ∈ Finset.range (2 ^ j), nodeDefect f g Ms Mi tree (k - 1 - j) (d + 1 + j) (2 * p * 2 ^ j + q) := by
      intro j _
      rw [pow_succ, mul_two, Finset.sum_range_add, add_comm]
      have e1 : k - (j + 1) = k - 1 - j := by omega
      have e2 : d + (j + 1) = d + 1 + j := by omega
      rw [e1, e2]
      congr 1
      · apply Finset.sum_congr rfl; intro q _; congr 1; ring
      · apply Finset.sum_congr rfl; intro q _; congr 1; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    ring

theorem sg_effW_sq (M₁ M₂ : ℕ → ℕ → ℕ → ℕ → ℝ × ℝ) (tree : Bool) (k d p i : ℕ) :
    ((effW M₁ tree k d p i).1 - (effW M₂ tree k d p i).1) ^ 2 +
        ((effW M₁ tree k d p i).2 - (effW M₂ tree k d p i).2) ^ 2 =
      ((M₁ (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) i).1 -
          (M₂ (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) i).1) ^ 2 +
        ((M₁ (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) i).2 -
          (M₂ (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) i).2) ^ 2 := by
  unfold effW; cases tree <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ring

/-- The defect of the whole tree is `J_inner/4` (either polynomial). -/
theorem sg_subDefect_innerJ {n : ℕ} (S : Walk.Tables) (t : ExpandedKey) (f g F G : Poly n) (L : ℕ)
    (hn : n = 2 ^ (L + 1)) (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (tree : Bool) :
    subDefect f g (storedMult S t) (idealMult (Math.Walk.idealTreeOf f g F G)) tree L 0 0 =
      MultiplierError.innerJ S t f g F G / 4 := by
  rw [sg_subDefect_sum]
  unfold MultiplierError.innerJ
  have hll : leafLevel n = L := by
    unfold leafLevel; rw [hn, Nat.log2_two_pow]; omega
  rw [hll, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hm : 2 ^ (L - 1 - j + 2) = n / 2 ^ j := by
    rw [hn, Nat.pow_div (by omega) (by norm_num)]; congr 1; omega
  have hi4 : n / 2 ^ j / 4 = 2 ^ (L - 1 - j) := by
    rw [← hm, show L - 1 - j + 2 = L - 1 - j + 2 by rfl, pow_add]; norm_num
  have hw : n / 2 ^ (j + 2) = 2 ^ (L - 1 - j) := by
    rw [hn, Nat.pow_div (by omega) (by norm_num)]; congr 1; omega
  have hLj : L - j = L - 1 - j + 1 := by omega
  -- each node term
  have hnode : ∀ p < 2 ^ j, nodeDefect f g (storedMult S t) (idealMult (Math.Walk.idealTreeOf f g F G)) tree
      (L - 1 - j) j p =
      ∑ i ∈ Finset.range (n / 2 ^ j / 4),
        (((storedMult S t (n / 2 ^ j) j (if tree then 2 ^ j - 1 - p else p) i).1 -
            (idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ j) j (if tree then 2 ^ j - 1 - p else p) i).1) ^ 2 +
          ((storedMult S t (n / 2 ^ j) j (if tree then 2 ^ j - 1 - p else p) i).2 -
            (idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ j) j (if tree then 2 ^ j - 1 - p else p) i).2) ^ 2) *
        Sensitivity.ratioAH
          (Math.idealLevel (Math.Spectrum.slotDiag f g) (n / 2) j
            (2 * (if tree then 2 ^ j - 1 - p else p) * (n / 2 ^ (j + 2)) + 2 * i))
          (Math.idealLevel (Math.Spectrum.slotDiag f g) (n / 2) j
            (2 * (if tree then 2 ^ j - 1 - p else p) * (n / 2 ^ (j + 2)) + 2 * i + 1)) := by
    intro p hp
    unfold nodeDefect
    rw [hi4]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [sg_effW_sq, hm, mul_comm]
    congr 1
    rw [sg_subSpec_eq f g L hn tree j p _ hj.le, sg_subSpec_eq f g L hn tree j p _ hj.le, hw, sg_n2 n L hn]
    have e1 : ∀ r, 2 * r * 2 ^ (L - 1 - j) + 2 * i = r * 2 ^ (L - j) + 2 * i := by
      intro r; rw [hLj, pow_succ]; ring
    have e2 : ∀ r, r * 2 ^ (L - j) + 2 * i + 1 = r * 2 ^ (L - j) + (2 * i + 1) := by
      intro r; ring
    cases tree
    · simp only [Bool.false_eq_true, if_false, e1, e2]
    · simp only [if_true, e1, e2]
      obtain ⟨hx, -⟩ := sg_entry_bounds _ L hR j hj.le (2 ^ j - 1 - p) (by omega) (2 * i) (by rw [hLj, pow_succ]; omega)
      obtain ⟨hy, -⟩ := sg_entry_bounds _ L hR j hj.le (2 ^ j - 1 - p) (by omega) (2 * i + 1)
        (by rw [hLj, pow_succ]; omega)
      exact Sensitivity.ratioAH_recip hx hy (by norm_num)
  rw [Finset.sum_congr rfl (fun p hp => by
    simp only [zero_mul, zero_add]; exact hnode p (Finset.mem_range.1 hp))]
  cases tree
  · simp only [Bool.false_eq_true, if_false]
  · simp only [if_true]
    exact Finset.sum_range_reflect (fun p => ∑ i ∈ Finset.range (n / 2 ^ j / 4),
        (((storedMult S t (n / 2 ^ j) j p i).1 - (idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ j) j p i).1) ^ 2 +
          ((storedMult S t (n / 2 ^ j) j p i).2 - (idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ j) j p i).2) ^ 2) *
        Sensitivity.ratioAH
          (Math.idealLevel (Math.Spectrum.slotDiag f g) (n / 2) j (2 * p * (n / 2 ^ (j + 2)) + 2 * i))
          (Math.idealLevel (Math.Spectrum.slotDiag f g) (n / 2) j (2 * p * (n / 2 ^ (j + 2)) + 2 * i + 1)))
      (2 ^ j)

/-! ### F. Norms, standard deviations and the two-sided bounds of the stored shift -/

theorem sg_wnorm_sq (k : ℕ) (Δ : WalkPoly ℝ) :
    wnormR (2 ^ (k + 1)) Δ ^ 2 = 2 / ((2 ^ (k + 1) : ℕ) : ℝ) *
      ∑ j ∈ Finset.range (2 ^ k), (Δ j ^ 2 + Δ (2 ^ k + j) ^ 2) := by
  unfold wnormR
  rw [Real.sq_sqrt (by positivity)]
  congr 1
  rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, Finset.sum_range_add, ← Finset.sum_add_distrib]

theorem sg_qm_upper (k : ℕ) (lam : ℕ → ℝ) (B : ℝ) (h : ∀ j < 2 ^ k, lam j ≤ B) (Δ : WalkPoly ℝ) :
    qm lam (2 ^ (k + 1)) Δ ≤ B * wnormR (2 ^ (k + 1)) Δ ^ 2 := by
  have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
  calc qm lam (2 ^ (k + 1)) Δ = 2 / ((2 ^ (k + 1) : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (2 ^ k), lam j * (Δ j ^ 2 + Δ (2 ^ k + j) ^ 2) := by unfold qm; rw [h2]
    _ ≤ 2 / ((2 ^ (k + 1) : ℕ) : ℝ) * ∑ j ∈ Finset.range (2 ^ k), B * (Δ j ^ 2 + Δ (2 ^ k + j) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_right (h j (Finset.mem_range.1 hj)) (by positivity)
    _ = B * wnormR (2 ^ (k + 1)) Δ ^ 2 := by rw [sg_wnorm_sq, ← Finset.mul_sum]; ring

theorem sg_qm_lower (k : ℕ) (lam : ℕ → ℝ) (b : ℝ) (h : ∀ j < 2 ^ k, b ≤ lam j) (Δ : WalkPoly ℝ) :
    b * wnormR (2 ^ (k + 1)) Δ ^ 2 ≤ qm lam (2 ^ (k + 1)) Δ := by
  have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
  calc b * wnormR (2 ^ (k + 1)) Δ ^ 2 =
        2 / ((2 ^ (k + 1) : ℕ) : ℝ) * ∑ j ∈ Finset.range (2 ^ k), b * (Δ j ^ 2 + Δ (2 ^ k + j) ^ 2) := by
        rw [sg_wnorm_sq, ← Finset.mul_sum]; ring
    _ ≤ 2 / ((2 ^ (k + 1) : ℕ) : ℝ) * ∑ j ∈ Finset.range (2 ^ k), lam j * (Δ j ^ 2 + Δ (2 ^ k + j) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_right (h j (Finset.mem_range.1 hj)) (by positivity)
    _ = qm lam (2 ^ (k + 1)) Δ := by unfold qm; rw [h2]

theorem sg_topU (k : ℕ) : Cert.Online.topU (2 ^ (k + 1)) = Math.uTop (2 ^ k) := by
  unfold Cert.Online.topU Math.uTop Math.tTop Cert.Online.sR Math.sRatio
  have : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
  rw [this]

/-- Slots of a subtree: `base + q`, `q ∈ [p 2^k, (p+1) 2^k)`. -/
theorem sg_slotF_range (n : ℕ) (tree : Bool) (k : ℕ) :
    ∀ p j, j < 2 ^ (k + 1) →
      (if tree then n / 2 else 0) + p * 2 ^ k ≤ slotF n tree k p j ∧
        slotF n tree k p j < (if tree then n / 2 else 0) + (p + 1) * 2 ^ k := by
  induction k with
  | zero =>
    intro p j _
    simp only [slotF, pow_zero, mul_one]
    cases tree <;> simp
  | succ k ih =>
    intro p j hj
    have hX : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    by_cases h1 : j < 2 ^ (k + 1)
    · have e : slotF n tree (k + 1) p j = slotF n tree k (2 * p + 1) j := by simp only [slotF, if_pos h1]
      rw [e]
      obtain ⟨a, b⟩ := ih (2 * p + 1) j h1
      generalize (if tree = true then n / 2 else 0) = B at a b ⊢
      generalize 2 ^ k = X at a b hX ⊢
      rw [hX]
      constructor <;> nlinarith
    · have e : slotF n tree (k + 1) p j = slotF n tree k (2 * p) (j - 2 ^ (k + 1)) := by
        simp only [slotF, if_neg h1]
      rw [e]
      obtain ⟨a, b⟩ := ih (2 * p) (j - 2 ^ (k + 1)) (by rw [pow_succ] at hj ⊢; omega)
      generalize slotF n tree k (2 * p) (j - 2 ^ (k + 1)) = sl at a b ⊢
      generalize (if tree = true then n / 2 else 0) = B at a b ⊢
      generalize 2 ^ k = X at a b hX ⊢
      rw [hX]
      constructor <;> nlinarith

theorem sg_slot_lt (n L : ℕ) (hn : n = 2 ^ (L + 1)) (tree : Bool) (k d p j : ℕ) (hkd : k + d = L)
    (hp : p < 2 ^ d) (hj : j < 2 ^ (k + 1)) : slotF n tree k p j < n := by
  have h := (sg_slotF_range n tree k p j hj).2
  have hn2 := sg_n2 n L hn
  have : (p + 1) * 2 ^ k ≤ 2 ^ L := by
    rw [← hkd, pow_add, mul_comm (2 ^ k)]; exact Nat.mul_le_mul_right _ hp
  have hnn : n = 2 ^ L + 2 ^ L := by rw [hn, pow_succ]; ring
  cases tree <;> simp only [Bool.false_eq_true, if_false, if_true] at h <;> omega

theorem sg_idealSigma_pos {n : ℕ} (f g : Poly n) (L : ℕ) (hn : n = 2 ^ (L + 1))
    (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (s : ℕ) (hs : s < n) :
    0 < idealSigma f g s := by
  have hσ := sg_sigmaSig_pos n (by rw [hn]; exact Nat.one_le_two_pow)
  have hn2 := sg_n2 n L hn
  have hpos : ∀ i < 2 ^ L, 0 < Math.idealLevel (Math.Spectrum.slotDiag f g) (2 ^ L) L i := by
    intro i hi
    have := (sg_entry_bounds _ L hR L le_rfl i hi 0 (by simp)).1
    simpa using this
  unfold idealSigma Math.idealLeafSigma Math.idealLeaf
  rw [hn2, Nat.log2_two_pow]
  split_ifs with h
  · have := hpos s h; positivity
  · have := hpos (n - 1 - s) (by rw [hn] at hs ⊢; rw [pow_succ] at hs ⊢; omega); positivity

/-- Stored standard deviations against ideal standard deviations in the energies. -/
theorem sg_sigma_le {n : ℕ} (S : Walk.Tables) (t : ExpandedKey) (f g : Poly n) (L : ℕ)
    (hn : n = 2 ^ (L + 1)) (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (δ : ℝ)
    (hδ : 0 ≤ δ ∧ δ < 1) (hd : ∀ i < n, |leafSigma t i / idealSigma f g i - 1| ≤ δ)
    (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (tree : Bool) (k d p : ℕ) (hkd : k + d = L)
    (hp : p < 2 ^ d) (Δ : WalkPoly ℝ) :
    (1 - δ) ^ 2 * shiftEn (leafSigma t) cor n tree k d p Δ ≤ shiftEn (idealSigma f g) cor n tree k d p Δ ∧
      shiftEn (idealSigma f g) cor n tree k d p Δ ≤ (1 + δ) ^ 2 * shiftEn (leafSigma t) cor n tree k d p Δ := by
  unfold shiftEn
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  all_goals
    apply Finset.sum_le_sum; intro j hj
    have hs := sg_slot_lt n L hn tree k d p j hkd hp (Finset.mem_range.1 hj)
    have h0 := sg_idealSigma_pos f g L hn hR _ hs
    have hr := hd _ hs
    rw [abs_le] at hr
    obtain ⟨hr1, hr2⟩ := hr
    set σ0 := idealSigma f g (slotF n tree k p j)
    set σ1 := leafSigma t (slotF n tree k p j)
    set x := shiftF cor tree k d p Δ j
    have hlo : (1 - δ) * σ0 ≤ σ1 := by
      have : 1 - δ ≤ σ1 / σ0 := by linarith
      rwa [le_div_iff₀ h0] at this
    have hhi : σ1 ≤ (1 + δ) * σ0 := by
      have : σ1 / σ0 ≤ 1 + δ := by linarith
      rwa [div_le_iff₀ h0] at this
    have hσ1 : 0 < σ1 := lt_of_lt_of_le (by nlinarith) hlo
  · rw [div_pow, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((1 - δ) * σ0) ^ 2 ≤ σ1 ^ 2 := pow_le_pow_left₀ (by nlinarith) hlo 2
    nlinarith [sq_nonneg x]
  · rw [div_pow, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have : σ1 ^ 2 ≤ ((1 + δ) * σ0) ^ 2 := pow_le_pow_left₀ hσ1.le hhi 2
    nlinarith [sq_nonneg x]

/-- (3) consequences: `(1 − κ)‖Sh‖ ≤ ‖Id‖ ≤ (1 + κ)‖Sh‖` (ideal standard deviations). -/
theorem sg_stored_vs_ideal {n : ℕ} (S : Walk.Tables) (t : ExpandedKey) (f g F G : Poly n) (L : ℕ)
    (hn : n = 2 ^ (L + 1)) (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (Jt : ℝ)
    (hJt : MultiplierError.innerJ S t f g F G / 4 ≤ Jt) (hJ1 : Real.sqrt Jt < 1) (tree : Bool) (k d p : ℕ)
    (hkd : k + d = L) (hp : p < 2 ^ d) (Δ : WalkPoly ℝ) :
    (1 - Real.sqrt Jt / (1 - Real.sqrt Jt)) *
        Real.sqrt (shiftEn (idealSigma f g) (storedCorrect S t) n tree k d p Δ) ≤
      Real.sqrt (shiftEn (idealSigma f g) (idealCorrect (Math.Walk.idealTreeOf f g F G)) n tree k d p Δ) ∧
    Real.sqrt (shiftEn (idealSigma f g) (idealCorrect (Math.Walk.idealTreeOf f g F G)) n tree k d p Δ) ≤
      (1 + Real.sqrt Jt / (1 - Real.sqrt Jt)) *
        Real.sqrt (shiftEn (idealSigma f g) (storedCorrect S t) n tree k d p Δ) := by
  set κ := Real.sqrt Jt / (1 - Real.sqrt Jt) with hκ
  have hsJ := Real.sqrt_nonneg Jt
  have hJt0 : 0 ≤ Jt := le_trans (by
    have := sg_subDefect_nonneg f g L hn hR (storedMult S t) (idealMult (Math.Walk.idealTreeOf f g F G)) tree L
      0 0 (by omega) (by norm_num)
    rw [sg_subDefect_innerJ S t f g F G L hn hR tree] at this; exact this) hJt
  have hκ0 : 0 ≤ κ := div_nonneg hsJ (by linarith)
  have hκfix : (1 + κ) * Real.sqrt Jt = κ := by rw [hκ]; field_simp; ring
  have hsub : subDefect f g (storedMult S t) (idealMult (Math.Walk.idealTreeOf f g F G)) tree k d p ≤ Jt := by
    refine le_trans (sg_subDefect_up f g L hn hR _ _ tree d k p hkd hp) ?_
    rw [sg_subDefect_innerJ S t f g F G L hn hR tree]; exact hJt
  have hP := sg_perturb f g F G L hn hR (storedMult S t) tree Jt hJt0 hJ1 k d p hkd hp hsub Δ
  set Es := shiftEn (idealSigma f g) (storedCorrect S t) n tree k d p Δ
  set Ei := shiftEn (idealSigma f g) (idealCorrect (Math.Walk.idealTreeOf f g F G)) n tree k d p Δ
  set D := diffEn (idealSigma f g) (storedCorrect S t) (idealCorrect (Math.Walk.idealTreeOf f g F G)) n tree k d p Δ
  have hEs0 : 0 ≤ Es := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDle : D ≤ κ ^ 2 * Es := by
    have h1 : (1 + κ) ^ 2 * subDefect f g (storedMult S t) (idealMult (Math.Walk.idealTreeOf f g F G)) tree k d p ≤
        κ ^ 2 := by
      have hk2 : κ ^ 2 = (1 + κ) ^ 2 * Jt := by
        conv_lhs => rw [← hκfix]
        rw [mul_pow, Real.sq_sqrt hJt0]
      rw [hk2]
      exact mul_le_mul_of_nonneg_left hsub (by positivity)
    exact le_trans hP (mul_le_mul_of_nonneg_right h1 hEs0)
  have hsD : Real.sqrt D ≤ κ * Real.sqrt Es := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hEs0]; exact hDle
  -- Minkowski both ways
  have m1 := sg_mink (2 ^ (k + 1)) (fun j => idealSigma f g (slotF n tree k p j))
    (fun j => shiftF (idealCorrect (Math.Walk.idealTreeOf f g F G)) tree k d p Δ j)
    (fun j => shiftF (storedCorrect S t) tree k d p Δ j - shiftF (idealCorrect (Math.Walk.idealTreeOf f g F G)) tree k d p Δ j)
  have m2 := sg_mink (2 ^ (k + 1)) (fun j => idealSigma f g (slotF n tree k p j))
    (fun j => shiftF (storedCorrect S t) tree k d p Δ j)
    (fun j => shiftF (idealCorrect (Math.Walk.idealTreeOf f g F G)) tree k d p Δ j - shiftF (storedCorrect S t) tree k d p Δ j)
  simp only [add_sub_cancel] at m1 m2
  have hD' : ∑ j ∈ Finset.range (2 ^ (k + 1)),
      ((shiftF (idealCorrect (Math.Walk.idealTreeOf f g F G)) tree k d p Δ j - shiftF (storedCorrect S t) tree k d p Δ j) /
        idealSigma f g (slotF n tree k p j)) ^ 2 = D := by
    unfold D diffEn; apply Finset.sum_congr rfl; intro j _; ring
  rw [hD'] at m2
  have m1' : Real.sqrt Es ≤ Real.sqrt Ei + Real.sqrt D := m1
  have m2' : Real.sqrt Ei ≤ Real.sqrt Es + Real.sqrt D := m2
  constructor
  · nlinarith
  · nlinarith

/-! ### G. Zero return, residuals, list bridges and the constants -/

theorem sg_storedCorrect_lin (S : Walk.Tables) (t : ExpandedKey) : CorLin (storedCorrect S t) :=
  slotMul_corLin (fun m d p i => storedMult S t m d p i)

theorem sg_cor_zero (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (hcor : CorLin cor) (m d p : ℕ)
    (hm : m % 4 = 0) (r : WalkPoly ℝ) (hr : ∀ i < m / 2, r i = 0) : ∀ i < m / 2, cor m d p r i = 0 := by
  intro i hi
  have := hcor m d p r r r hm (fun j hj => by rw [hr j hj]; ring) i hi
  linarith

/-- The exact merge vanishes only on vanishing children. -/
theorem sg_merge_zero (m : ℕ) (hm4 : m % 4 = 0) (f0 f1 : WalkPoly ℝ) (h : ∀ i < m, exMerge m f0 f1 i = 0) :
    ∀ j < m / 2, f0 j = 0 ∧ f1 j = 0 := by
  have key : ∀ k < m / 4, f0 k = 0 ∧ f0 (m / 4 + k) = 0 ∧ f1 k = 0 ∧ f1 (m / 4 + k) = 0 := by
    intro k hk
    have e0 := h (2 * k) (by omega)
    have e1 := h (2 * k + 1) (by omega)
    have e2 := h (m / 2 + 2 * k) (by omega)
    have e3 := h (m / 2 + 2 * k + 1) (by omega)
    have a0 : 2 * k < m / 2 := by omega
    have a1 : 2 * k + 1 < m / 2 := by omega
    have a2 : ¬ (m / 2 + 2 * k < m / 2) := by omega
    have a3 : ¬ (m / 2 + 2 * k + 1 < m / 2) := by omega
    simp only [exMerge, exMergeSlot, a0, a1, a2, a3, if_true, if_false] at e0 e1 e2 e3
    have b0 : 2 * k / 2 = k := by omega
    have b1 : (2 * k + 1) / 2 = k := by omega
    have b2 : (m / 2 + 2 * k - m / 2) / 2 = k := by omega
    have b3 : (m / 2 + 2 * k + 1 - m / 2) / 2 = k := by omega
    have c0 : 2 * k % 2 = 0 := by omega
    have c1 : ¬ ((2 * k + 1) % 2 = 0) := by omega
    have c2 : (m / 2 + 2 * k - m / 2) % 2 = 0 := by omega
    have c3 : ¬ ((m / 2 + 2 * k + 1 - m / 2) % 2 = 0) := by omega
    simp only [b0, b1, b2, b3, c0, c1, c2, c3, if_true, if_false] at e0 e1 e2 e3
    have hcs := Real.sin_sq_add_cos_sq (theta (m / 4 + k))
    set c := Real.cos (theta (m / 4 + k))
    set s := Real.sin (theta (m / 4 + k))
    have hwr : f1 k * c - f1 (m / 4 + k) * s = 0 := by linarith
    have hwi : f1 k * s + f1 (m / 4 + k) * c = 0 := by linarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have : f1 k = (f1 k * c - f1 (m / 4 + k) * s) * c + (f1 k * s + f1 (m / 4 + k) * c) * s := by
        linear_combination (-(f1 k)) * hcs
      rw [this, hwr, hwi]; ring
    · have : f1 (m / 4 + k) = (f1 k * s + f1 (m / 4 + k) * c) * c - (f1 k * c - f1 (m / 4 + k) * s) * s := by
        linear_combination (-(f1 (m / 4 + k))) * hcs
      rw [this, hwr, hwi]; ring
  intro j hj
  by_cases hj4 : j < m / 4
  · exact ⟨(key j hj4).1, (key j hj4).2.2.1⟩
  · have := key (j - m / 4) (by omega)
    rw [show m / 4 + (j - m / 4) = j by omega] at this
    exact ⟨this.2.1, this.2.2.2⟩

/-- A subtree in exact arithmetic whose return vanishes puts every center on the history. -/
theorem sg_zero_ret (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (rm : WalkPoly ℝ → WalkPoly ℝ)
    (hcor : CorLin cor) (n : ℕ) (tree : Bool) (res : ℕ → ℤ) (z : History) (k : ℕ) :
    ∀ d p (t : WalkPoly ℝ), (∀ i < 2 ^ (k + 1), (walkTree (exactArith cor rm) n tree res z k d p t).ret i = 0) →
      ∀ j < 2 ^ (k + 1),
        ((walkTree (exactArith cor rm) n tree res z k d p t).visits.getD j ⟨0, 0, 0⟩).center =
          (z (2 * (n / 2 - 1 - (if tree then ((walkTree (exactArith cor rm) n tree res z k d p t).visits.getD j
            ⟨0, 0, 0⟩).slot - n / 2 else ((walkTree (exactArith cor rm) n tree res z k d p t).visits.getD j
            ⟨0, 0, 0⟩).slot)) + j % 2) : ℝ) := by
  induction k with
  | zero =>
    intro d p t h j hj
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    simp only [walkTree, exactArith, if_true, one_ne_zero, if_false] at h0 h1
    interval_cases j
    · simp only [walkTree, exactArith, List.getD_cons_zero]
      cases tree <;> simp <;> linarith
    · simp only [walkTree, exactArith, List.getD_cons_succ, List.getD_cons_zero]
      cases tree <;> simp <;> linarith
  | succ k ih =>
    intro d p t h j hj
    have hm4 := sg_pow_mod4 k
    have hm2 := sg_pow_half k
    set R := walkTree (exactArith cor rm) n tree res z k (d + 1) (2 * p + 1) (exSplit (2 ^ (k + 2)) t).2
    have hret : ∀ i < 2 ^ (k + 2), exMerge (2 ^ (k + 2))
        (fun i => if tree then
          (walkTree (exactArith cor rm) n tree res z k (d + 1) (2 * p) (fun i => if tree then
            (exSplit (2 ^ (k + 2)) t).1 i - cor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) R.ret i
          else (exSplit (2 ^ (k + 2)) t).1 i + cor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) R.ret i)).ret i +
            cor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) R.ret i
          else (walkTree (exactArith cor rm) n tree res z k (d + 1) (2 * p) (fun i => if tree then
            (exSplit (2 ^ (k + 2)) t).1 i - cor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) R.ret i
          else (exSplit (2 ^ (k + 2)) t).1 i + cor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) R.ret i)).ret i -
            cor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) R.ret i) R.ret i = 0 := h
    have hz := sg_merge_zero (2 ^ (k + 2)) hm4 _ _ hret
    rw [hm2] at hz
    have hRz : ∀ i < 2 ^ (k + 1), R.ret i = 0 := fun i hi => (hz i hi).2
    have hcz := sg_cor_zero cor hcor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) hm4 R.ret
      (fun i hi => hRz i (by rw [hm2] at hi; exact hi))
    rw [hm2] at hcz
    have hLz : ∀ i < 2 ^ (k + 1), (walkTree (exactArith cor rm) n tree res z k (d + 1) (2 * p) (fun i => if tree then
            (exSplit (2 ^ (k + 2)) t).1 i - cor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) R.ret i
          else (exSplit (2 ^ (k + 2)) t).1 i + cor (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) R.ret i)).ret i = 0 := by
      intro i hi
      have := (hz i hi).1
      rw [hcz i hi] at this
      simpa using this
    rw [sg_wt_visits]
    have hlenR := Math.Walk.walkTree_len (exactArith cor rm) n tree res z k (d + 1) (2 * p + 1)
      (exSplit (2 ^ (k + 2)) t).2
    by_cases hj1 : j < 2 ^ (k + 1)
    · rw [List.getD_append _ _ _ _ (by rw [hlenR]; exact hj1)]
      exact ih (d + 1) (2 * p + 1) _ hRz j hj1
    · rw [List.getD_append_right _ _ _ _ (by rw [hlenR]; omega), hlenR]
      have := ih (d + 1) (2 * p) _ hLz (j - 2 ^ (k + 1)) (by rw [pow_succ] at hj; omega)
      rw [this]
      congr 3
      have : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; simp
      omega

theorem sg_getD_zip {α β : Type} (d1 : α) (d2 : β) :
    ∀ (l1 : List α) (l2 : List β) (j : ℕ), j < l1.length → j < l2.length →
      (l1.zip l2).getD j (d1, d2) = (l1.getD j d1, l2.getD j d2)
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l1, b :: l2, 0, _, _ => by simp
  | a :: l1, b :: l2, j + 1, h1, h2 => by
    simp only [List.zip_cons_cons, List.getD_cons_succ]
    exact sg_getD_zip d1 d2 l1 l2 j (by simpa using h1) (by simpa using h2)

/-- `shiftDist` of four exact runs is the root of the difference energy. -/
theorem sg_shiftDist_eq (σ : ℕ → ℝ) (c₁ c₂ : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ)
    (r₁ r₂ : WalkPoly ℝ → WalkPoly ℝ) (h₁ : CorLin c₁) (h₂ : CorLin c₂) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (z : History) (k d p : ℕ) (t₁ t₂ : WalkPoly ℝ) :
    shiftDist σ (walkTree (exactArith c₁ r₁) n tree res z k d p t₁) (walkTree (exactArith c₁ r₁) n tree res z k d p t₂)
        (walkTree (exactArith c₂ r₂) n tree res z k d p t₁) (walkTree (exactArith c₂ r₂) n tree res z k d p t₂) =
      Real.sqrt (diffEn σ c₁ c₂ n tree k d p (fun i => t₁ i - t₂ i)) := by
  unfold shiftDist diffEn
  congr 1
  have hl := fun (A : Arith ℝ) (t' : WalkPoly ℝ) => Math.Walk.walkTree_len A n tree res z k d p t'
  rw [sg_sum_zip (fun (v w : Visit ℝ × Visit ℝ) =>
      (((v.1.center - v.2.center) - (w.1.center - w.2.center)) / σ v.1.slot) ^ 2)
    (⟨0, 0, 0⟩, ⟨0, 0, 0⟩) (⟨0, 0, 0⟩, ⟨0, 0, 0⟩) _ _ (2 ^ (k + 1))
    (by rw [List.length_zip, hl, hl, min_self]) (by rw [List.length_zip, hl, hl, min_self])]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [sg_getD_zip _ _ _ _ j (by rw [hl]; exact hj) (by rw [hl]; exact hj),
    sg_getD_zip _ _ _ _ j (by rw [hl]; exact hj) (by rw [hl]; exact hj)]
  obtain ⟨a1, a2⟩ := sg_visits c₁ r₁ h₁ n tree res z k d p t₁ t₂ _ (fun i _ => rfl) j hj
  obtain ⟨b1, -⟩ := sg_visits c₂ r₂ h₂ n tree res z k d p t₁ t₂ _ (fun i _ => rfl) j hj
  simp only
  rw [a1, b1, a2]

/-- The constant comparisons of the gain and return gain. -/
theorem sg_const_gain (σ σh κ k ε : ℝ) (hσ : 0 < σ) (hσh : 0 < σh) (hsc : |σh / σ - 1| ≤ ε)
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hsl : κ + 2 * ε ≤ k) (hk1 : k < 1) :
    σh * (1 - k) ≤ σ * (1 - κ) := by
  have h1 : σh ≤ (1 + ε) * σ := by
    have := (abs_le.1 hsc).2
    have : σh / σ ≤ 1 + ε := by linarith
    rwa [div_le_iff₀ hσ] at this
  have hk0 : 0 ≤ k := by linarith
  have h2 : (1 + ε) * (1 - k) ≤ 1 - κ := by nlinarith [mul_nonneg hε hk0]
  calc σh * (1 - k) ≤ (1 + ε) * σ * (1 - k) := mul_le_mul_of_nonneg_right h1 (by linarith)
    _ = σ * ((1 + ε) * (1 - k)) := by ring
    _ ≤ σ * (1 - κ) := mul_le_mul_of_nonneg_left h2 hσ.le

theorem sg_const_ret (σ σh κ k ε : ℝ) (hσ : 0 < σ) (hσh : 0 < σh) (hsc : |σh / σ - 1| ≤ ε)
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hsl : κ + 2 * ε ≤ k) (hk1 : k < 1) :
    σ * (1 + κ) ≤ σh * (1 + k) := by
  have h1 : (1 - ε) * σ ≤ σh := by
    have := (abs_le.1 hsc).1
    have : 1 - ε ≤ σh / σ := by linarith
    rwa [le_div_iff₀ hσ] at this
  have hk0 : 0 ≤ k := by linarith
  have h2 : 1 + κ ≤ (1 - ε) * (1 + k) := by nlinarith [mul_le_mul_of_nonneg_left hk1.le hε]
  calc σ * (1 + κ) ≤ σ * ((1 - ε) * (1 + k)) := mul_le_mul_of_nonneg_left h2 hσ.le
    _ = (1 - ε) * σ * (1 + k) := by ring
    _ ≤ σh * (1 + k) := mul_le_mul_of_nonneg_right h1 (by linarith)

/-! ### G2. The stored shift in stored standard deviations: two-sided bounds -/

theorem sg_diff_le {n : ℕ} (S : Walk.Tables) (t : ExpandedKey) (f g F G : Poly n) (L : ℕ)
    (hn : n = 2 ^ (L + 1)) (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (Jt : ℝ)
    (hJt : MultiplierError.innerJ S t f g F G / 4 ≤ Jt) (hJ1 : Real.sqrt Jt < 1) (tree : Bool) (k d p : ℕ)
    (hkd : k + d = L) (hp : p < 2 ^ d) (Δ : WalkPoly ℝ) :
    Real.sqrt (diffEn (idealSigma f g) (storedCorrect S t) (idealCorrect (Math.Walk.idealTreeOf f g F G)) n tree k d p Δ) ≤
      Real.sqrt Jt / (1 - Real.sqrt Jt) * Real.sqrt (shiftEn (idealSigma f g) (storedCorrect S t) n tree k d p Δ) := by
  set κ := Real.sqrt Jt / (1 - Real.sqrt Jt) with hκ
  have hsJ := Real.sqrt_nonneg Jt
  have hJt0 : 0 ≤ Jt := le_trans (by
    have := sg_subDefect_nonneg f g L hn hR (storedMult S t) (idealMult (Math.Walk.idealTreeOf f g F G)) tree L
      0 0 (by omega) (by norm_num)
    rw [sg_subDefect_innerJ S t f g F G L hn hR tree] at this; exact this) hJt
  have hκ0 : 0 ≤ κ := div_nonneg hsJ (by linarith)
  have hκfix : (1 + κ) * Real.sqrt Jt = κ := by rw [hκ]; field_simp; ring
  have hsub : subDefect f g (storedMult S t) (idealMult (Math.Walk.idealTreeOf f g F G)) tree k d p ≤ Jt := by
    refine le_trans (sg_subDefect_up f g L hn hR _ _ tree d k p hkd hp) ?_
    rw [sg_subDefect_innerJ S t f g F G L hn hR tree]; exact hJt
  have hP := sg_perturb f g F G L hn hR (storedMult S t) tree Jt hJt0 hJ1 k d p hkd hp hsub Δ
  have hEs0 : 0 ≤ shiftEn (idealSigma f g) (storedCorrect S t) n tree k d p Δ :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (1 + κ) ^ 2 * subDefect f g (storedMult S t) (idealMult (Math.Walk.idealTreeOf f g F G)) tree k d p ≤
      κ ^ 2 := by
    have hk2 : κ ^ 2 = (1 + κ) ^ 2 * Jt := by
      conv_lhs => rw [← hκfix]
      rw [mul_pow, Real.sq_sqrt hJt0]
    rw [hk2]
    exact mul_le_mul_of_nonneg_left hsub (by positivity)
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hEs0]
  exact le_trans hP (mul_le_mul_of_nonneg_right h1 hEs0)

/-- The facts of a key and a parameter record used by the gain theorems. -/
theorem sg_setup {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (P : Cert.Online.Params) (hP : GainParams S t f g F G P) :
    ∃ L, n = 2 ^ (L + 1) ∧ Nat.log2 n = L + 1 ∧ Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L ∧
      MultiplierError.innerJ S t f g F G / 4 ≤ P.jInner / 4 ∧ Real.sqrt (P.jInner / 4) < 1 ∧
      0 ≤ kInner P ∧ 0 < Math.sigmaSig n ∧ 0 < P.sig ∧ |P.sig / Math.sigmaSig n - 1| ≤ Math.scaleTol n ∧
      0 ≤ Math.scaleTol n := by
  obtain ⟨L, -, hlog, -, -, -, hnL, -, -, hR, -, -, -⟩ := MultiplierError.me_setup hS
  have hn := hS.key.deg
  have hJ0 := hP.jInner_lt.1
  have hsq : Real.sqrt (P.jInner / 4) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [hP.jInner_lt.2]
  have hws : (0 : ℝ) < Spec.Tree.isigmaScale (Spec.Tree.treeDegree n) := by
    rcases hn with rfl | rfl <;> norm_num [Spec.Tree.treeDegree, Spec.Tree.isigmaScale]
  refine ⟨L, hnL, hlog, hR, by linarith [hP.jInner], hsq, ?_, sg_sigmaSig_pos n (by rw [hnL]; exact Nat.one_le_two_pow),
    ?_, ?_, ?_⟩
  · unfold kInner; exact div_nonneg (Real.sqrt_nonneg _) (by linarith)
  · unfold Cert.Online.Params.sig; rw [hP.ws]; positivity
  · unfold Cert.Online.Params.sig; rw [hP.ws]; exact Math.scale_ratio n hn
  · unfold Math.scaleTol; split_ifs <;> norm_num

/-- Upper bound of the stored shift (stored standard deviations) by the subtree form. -/
theorem sg_upper {n : ℕ} (S : Walk.Tables) (t : ExpandedKey) (f g F G : Poly n) (L : ℕ)
    (hn : n = 2 ^ (L + 1)) (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (Jt δ : ℝ)
    (hJt : MultiplierError.innerJ S t f g F G / 4 ≤ Jt) (hJ1 : Real.sqrt Jt < 1)
    (hκ1 : Real.sqrt Jt / (1 - Real.sqrt Jt) ≤ 1)
    (hδ : 0 ≤ δ ∧ δ < 1) (hd : ∀ i < n, |leafSigma t i / idealSigma f g i - 1| ≤ δ)
    (tree : Bool) (k d p : ℕ) (hkd : k + d = L) (hp : p < 2 ^ d) (Δ : WalkPoly ℝ) :
    (1 - δ) * (1 - Real.sqrt Jt / (1 - Real.sqrt Jt)) * Math.sigmaSig n *
        Real.sqrt (shiftEn (leafSigma t) (storedCorrect S t) n tree k d p Δ) ≤
      Real.sqrt (qm (subSpec f g tree d p) (2 ^ (k + 1)) Δ) := by
  set κ := Real.sqrt Jt / (1 - Real.sqrt Jt)
  have hσ := sg_sigmaSig_pos n (by rw [hn]; exact Nat.one_le_two_pow)
  obtain ⟨W1, -⟩ := sg_sigma_le S t f g L hn hR δ hδ hd (storedCorrect S t) tree k d p hkd hp Δ
  obtain ⟨V1, -⟩ := sg_stored_vs_ideal S t f g F G L hn hR Jt hJt hJ1 tree k d p hkd hp Δ
  have E := sg_ideal_energy f g F G L hn hR tree k d p hkd hp Δ
  set Es := shiftEn (idealSigma f g) (storedCorrect S t) n tree k d p Δ
  set Et := shiftEn (leafSigma t) (storedCorrect S t) n tree k d p Δ
  have hEt0 : 0 ≤ Et := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (1 - δ) * Real.sqrt Et ≤ Real.sqrt Es := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - δ), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt W1
  rw [E, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hσ.le] at V1
  rw [le_div_iff₀ hσ] at V1
  have hk0 : 0 ≤ 1 - κ := by linarith
  calc (1 - δ) * (1 - κ) * Math.sigmaSig n * Real.sqrt Et
      = (1 - κ) * ((1 - δ) * Real.sqrt Et) * Math.sigmaSig n := by ring
    _ ≤ (1 - κ) * Real.sqrt Es * Math.sigmaSig n := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hk0) hσ.le
    _ ≤ _ := V1

/-- Lower bound of the stored shift (stored standard deviations) by the subtree form. -/
theorem sg_lower {n : ℕ} (S : Walk.Tables) (t : ExpandedKey) (f g F G : Poly n) (L : ℕ)
    (hn : n = 2 ^ (L + 1)) (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (Jt δ : ℝ)
    (hJt : MultiplierError.innerJ S t f g F G / 4 ≤ Jt) (hJ1 : Real.sqrt Jt < 1)
    (hδ : 0 ≤ δ ∧ δ < 1) (hd : ∀ i < n, |leafSigma t i / idealSigma f g i - 1| ≤ δ)
    (tree : Bool) (k d p : ℕ) (hkd : k + d = L) (hp : p < 2 ^ d) (Δ : WalkPoly ℝ) :
    Real.sqrt (qm (subSpec f g tree d p) (2 ^ (k + 1)) Δ) ≤
      Math.sigmaSig n * (1 + Real.sqrt Jt / (1 - Real.sqrt Jt)) * (1 + δ) *
        Real.sqrt (shiftEn (leafSigma t) (storedCorrect S t) n tree k d p Δ) := by
  set κ := Real.sqrt Jt / (1 - Real.sqrt Jt)
  have hσ := sg_sigmaSig_pos n (by rw [hn]; exact Nat.one_le_two_pow)
  obtain ⟨-, W2⟩ := sg_sigma_le S t f g L hn hR δ hδ hd (storedCorrect S t) tree k d p hkd hp Δ
  obtain ⟨-, V2⟩ := sg_stored_vs_ideal S t f g F G L hn hR Jt hJt hJ1 tree k d p hkd hp Δ
  have E := sg_ideal_energy f g F G L hn hR tree k d p hkd hp Δ
  set Es := shiftEn (idealSigma f g) (storedCorrect S t) n tree k d p Δ
  set Et := shiftEn (leafSigma t) (storedCorrect S t) n tree k d p Δ
  have hEt0 : 0 ≤ Et := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : Real.sqrt Es ≤ (1 + δ) * Real.sqrt Et := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + δ), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt W2
  rw [E, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hσ.le, div_le_iff₀ hσ] at V2
  have hk0 : 0 ≤ 1 + κ := by
    have : 0 ≤ κ := div_nonneg (Real.sqrt_nonneg _) (by linarith)
    linarith
  calc Real.sqrt (qm (subSpec f g tree d p) (2 ^ (k + 1)) Δ) ≤ (1 + κ) * Real.sqrt Es * Math.sigmaSig n := V2
    _ ≤ (1 + κ) * ((1 + δ) * Real.sqrt Et) * Math.sigmaSig n := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hk0) hσ.le
    _ = _ := by ring

/-! ### H. Slot products, residual identity and the root -/

theorem sg_wnorm_nonneg (m : ℕ) (x : WalkPoly ℝ) : 0 ≤ wnormR m x := Real.sqrt_nonneg _

theorem sg_qm_one (k : ℕ) (Δ : WalkPoly ℝ) :
    qm (fun _ => (1 : ℝ)) (2 ^ (k + 1)) Δ = wnormR (2 ^ (k + 1)) Δ ^ 2 := by
  apply le_antisymm
  · simpa using sg_qm_upper k (fun _ => (1 : ℝ)) 1 (fun _ _ => le_rfl) Δ
  · simpa using sg_qm_lower k (fun _ => (1 : ℝ)) 1 (fun _ _ => le_rfl) Δ

/-- A slot product with `|w_j| ≤ B` shrinks the normalized norm by `B`. -/
theorem sg_slotMul_le (k : ℕ) (w : ℕ → ℝ × ℝ) (x : WalkPoly ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ j < 2 ^ k, (w j).1 ^ 2 + (w j).2 ^ 2 ≤ B ^ 2) :
    wnormR (2 ^ (k + 1)) (slotMul (2 ^ (k + 2)) w x) ≤ B * wnormR (2 ^ (k + 1)) x := by
  have h := sg_qm_slotMul k (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) w x (B ^ 2) (fun _ _ => zero_le_one)
    (fun j hj => by simpa using hB j hj)
  rw [sg_qm_one, sg_qm_one] at h
  have h0 : 0 ≤ wnormR (2 ^ (k + 1)) (slotMul (2 ^ (k + 2)) w x) := Real.sqrt_nonneg _
  have h1 : 0 ≤ B * wnormR (2 ^ (k + 1)) x := mul_nonneg hB0 (Real.sqrt_nonneg _)
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq h0, ← mul_pow, Real.sqrt_sq h1] at this

theorem sg_wnorm_add (m : ℕ) (x y : WalkPoly ℝ) :
    wnormR m (fun i => x i + y i) ≤ wnormR m x + wnormR m y := by
  unfold wnormR
  have h := Sensitivity.mink (Finset.range m) (fun _ => 2 / (m : ℝ)) x y (fun _ _ => by positivity)
  simp only [← Finset.sum_mul] at h
  rw [mul_comm (2 / (m : ℝ)), mul_comm (2 / (m : ℝ)), mul_comm (2 / (m : ℝ))]
  exact h

theorem sg_slotMul_sub (m : ℕ) (w₁ w₂ : ℕ → ℝ × ℝ) (x : WalkPoly ℝ) (i : ℕ) :
    slotMul m w₁ x i - slotMul m w₂ x i = slotMul m (fun j => ((w₁ j).1 - (w₂ j).1, (w₁ j).2 - (w₂ j).2)) x i := by
  simp only [slotMul, cmul]; split_ifs <;> ring

/-- The standardized residuals of a stored subtree are its stored shift of `−ret`. -/
theorem sg_resid_eq (S : Walk.Tables) (t : ExpandedKey) (n : ℕ) (tree : Bool) (res : ℕ → ℤ) (zl : History)
    (k d p : ℕ) (tin : WalkPoly ℝ) :
    residNorm t n tree zl (walkTree (storedArith S t) n tree res zl k d p tin) (2 ^ (k + 1)) =
      Real.sqrt (shiftEn (leafSigma t) (storedCorrect S t) n tree k d p
        (fun i => -(walkTree (storedArith S t) n tree res zl k d p tin).ret i)) := by
  unfold storedArith
  set B := walkTree (exactArith (storedCorrect S t) (storedRoot t)) n tree res zl k d p tin
  set t0 : WalkPoly ℝ := fun i => tin i - B.ret i
  set B0 := walkTree (exactArith (storedCorrect S t) (storedRoot t)) n tree res zl k d p t0
  have hΔ : (fun i => -B.ret i) = fun i => t0 i - tin i := by funext i; simp only [t0]; ring
  rw [hΔ]
  have hcan := Math.Walk.walk_return_cancellation (storedCorrect S t) (storedRoot t) n tree res zl k d p
  have hB0 : ∀ i < 2 ^ (k + 1), B0.ret i = 0 := by
    intro i hi
    rw [hcan t0 i hi]
    rw [show t0 i = tin i - B.ret i from rfl,
      show B.ret i = tin i + Walk.fourierReturn n res zl k p i from hcan tin i hi]
    ring
  unfold residNorm shiftEn
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hz := sg_zero_ret (storedCorrect S t) (storedRoot t) (sg_storedCorrect_lin S t) n tree res zl k d p t0
    hB0 j hj
  obtain ⟨hc, hs0⟩ := sg_visits (storedCorrect S t) (storedRoot t) (sg_storedCorrect_lin S t) n tree res zl k d p
    t0 tin (fun i => t0 i - tin i) (fun i _ => rfl) j hj
  obtain ⟨-, hs1⟩ := sg_visits (storedCorrect S t) (storedRoot t) (sg_storedCorrect_lin S t) n tree res zl k d p
    tin t0 (fun i => tin i - t0 i) (fun i _ => rfl) j hj
  unfold storedResid
  simp only
  rw [hs0] at hz
  rw [hs1, ← hz, ← hc]

theorem sg_qm_neg (lam : ℕ → ℝ) (m : ℕ) (Δ : WalkPoly ℝ) : qm lam m (fun i => -Δ i) = qm lam m Δ := by
  unfold qm; congr 1; apply Finset.sum_congr rfl; intro j _; ring

/-- Root facts: `a_j |ℓ_j|² ≤ c_* ≤ √c_*²`. -/
theorem sg_root_mult {n : ℕ} {f g F G : Poly n} (hK : KeyDomain.KeyCond n f g F G) (L : ℕ)
    (hR : Sensitivity.RootMeans (Math.Spectrum.slotDiag f g) L) (hn2 : n / 2 = 2 ^ L) (sc : ℝ)
    (hsc : Real.sqrt 2 * 127 / Real.sin (Real.pi / (2 * n)) ≤ sc) (j : ℕ) (hj : j < n / 2) :
    Math.Spectrum.slotDiag f g j *
      (((Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).re) ^ 2 +
        ((Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).im) ^ 2) ≤ sc ^ 2 := by
  have ha : 0 < Math.Spectrum.slotDiag f g j := hR.pos j (by rw [← hn2]; exact hj)
  have hc := Math.Spectrum.cross_norm_sq_le hK j hj
  have hl := Math.Spectrum.slot_long_le hK j hj
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hsin : 0 < Real.sin (Real.pi / (2 * n)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]
  have hcs : Math.Spectrum.cStar n ≤ sc ^ 2 := by
    have h0 : 0 ≤ Real.sqrt 2 * 127 / Real.sin (Real.pi / (2 * n)) := by positivity
    have := pow_le_pow_left₀ h0 hsc 2
    unfold Math.Spectrum.cStar
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)] at this
    linarith
  have e : ((Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).re) ^ 2 +
      ((Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).im) ^ 2 =
      ‖KeyDomain.eval (KeyDomain.crossPoly f g F G) (Math.Spectrum.slotRoot n j)‖ ^ 2 /
        Math.Spectrum.slotDiag f g j ^ 2 := by
    unfold Math.Spectrum.slotMult
    rw [← Complex.normSq_eq_norm_sq, show ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = Complex.normSq z from
      fun z => by rw [Complex.normSq_apply]; ring, Complex.normSq_div, Complex.normSq_ofReal]
    ring
  rw [e]
  calc Math.Spectrum.slotDiag f g j *
        (‖KeyDomain.eval (KeyDomain.crossPoly f g F G) (Math.Spectrum.slotRoot n j)‖ ^ 2 /
          Math.Spectrum.slotDiag f g j ^ 2)
      = ‖KeyDomain.eval (KeyDomain.crossPoly f g F G) (Math.Spectrum.slotRoot n j)‖ ^ 2 /
          Math.Spectrum.slotDiag f g j := by field_simp
    _ ≤ Math.Spectrum.slotDiag F G j := by
        rw [div_le_iff₀ ha]; linarith
    _ ≤ sc ^ 2 := le_trans hl hcs

/-! ### I. Numerics of the certificate parameters -/

/-- `2^{-k/100} ≤ a/b` from the natural-number inequality `b^100 ≤ a^100 2^k`. -/
theorem sg_two_rpow_le_of_nat (a b k : ℕ) (ha : 0 < a) (hb : 0 < b) (h : b ^ 100 ≤ a ^ 100 * 2 ^ k) :
    (2 : ℝ) ^ (-(k : ℝ) / 100) ≤ (a : ℝ) / b := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by positivity) (by norm_num : (100 : ℕ) ≠ 0),
    Cert.ExpPoly.two_rpow_pow100, div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-- The `slack` and `k < 1` conditions from rational witnesses. -/
theorem sg_slack_num (jI jR ρ ε r r' : ℝ) (hjI : 0 ≤ jI) (hjR : r' ^ 2 ≤ jR) (hρ : 0 ≤ ρ) (hr' : 0 ≤ r')
    (hr : jI / 4 ≤ r ^ 2) (hr0 : 0 ≤ r) (hr1 : r < 1) (hJs : (1 + ρ) ^ 4 * (jR + jI) ≤ 1 / 16)
    (hfin : r / (1 - r) + 2 * ε ≤ r') :
    Real.sqrt (jI / 4) / (1 - Real.sqrt (jI / 4)) + 2 * ε ≤
        Real.sqrt ((1 + ρ) ^ 4 * (jR + jI)) / (1 - Real.sqrt ((1 + ρ) ^ 4 * (jR + jI))) ∧
      Real.sqrt ((1 + ρ) ^ 4 * (jR + jI)) / (1 - Real.sqrt ((1 + ρ) ^ 4 * (jR + jI))) < 1 := by
  set J := (1 + ρ) ^ 4 * (jR + jI)
  have hs : Real.sqrt (jI / 4) ≤ r := by
    rw [Real.sqrt_le_left hr0]; exact hr
  have hs0 := Real.sqrt_nonneg (jI / 4)
  have h1 : (1 : ℝ) ≤ (1 + ρ) ^ 4 := one_le_pow₀ (by linarith)
  have hJ : jR ≤ J := by
    have : 0 ≤ jR := le_trans (sq_nonneg _) hjR
    nlinarith
  have hsJ : r' ≤ Real.sqrt J := Real.le_sqrt_of_sq_le (le_trans hjR hJ)
  have hsJ4 : Real.sqrt J ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hsJ0 := Real.sqrt_nonneg J
  have hk : Real.sqrt J ≤ Real.sqrt J / (1 - Real.sqrt J) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hq : Real.sqrt (jI / 4) / (1 - Real.sqrt (jI / 4)) ≤ r / (1 - r) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  constructor
  · linarith
  · rw [div_lt_one (by linarith)]; linarith

/-- The certificate parameters satisfy the numeric gain hypotheses. -/
theorem sg_cert_numeric (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    2 ^ (Cert.Online.certParams n).toParams.logn = n ∧
    Math.sigmaCanonBound n ≤ (Cert.Online.certParams n).toParams.delta ∧
    (0 ≤ (Cert.Online.certParams n).toParams.delta ∧ (Cert.Online.certParams n).toParams.delta < 1) ∧
    (Cert.Online.certParams n).toParams.ws = (Spec.Tree.isigmaScale (Spec.Tree.treeDegree n) : ℝ) ∧
    (if n = 512 then (2 : ℝ) ^ (-(99 : ℤ)) else (2 : ℝ) ^ (-(96 : ℤ))) ≤ (Cert.Online.certParams n).toParams.jInner ∧
    (0 ≤ (Cert.Online.certParams n).toParams.jInner ∧ (Cert.Online.certParams n).toParams.jInner < 1) ∧
    kInner (Cert.Online.certParams n).toParams + 2 * Math.scaleTol n ≤ (Cert.Online.certParams n).toParams.k ∧
    (Cert.Online.certParams n).toParams.k < 1 ∧
    Theorem1.rootErrBound n ≤ (Cert.Online.certParams n).toParams.e0 := by
  rcases hn with rfl | rfl
  · set P := (Cert.Online.certParams 512).toParams with hPdef
    have hw := sg_two_rpow_le_of_nat 4367666984761 39614081257132168796771975168 5301 (by norm_num) (by norm_num)
      (by decide +kernel)
    have he := sg_two_rpow_le_of_nat 170198979518122351 79228162514264337593543950336 3876 (by norm_num)
      (by norm_num) (by decide +kernel)
    have hsl := sg_slack_num P.jInner P.jRoot P.rhoW (Math.scaleTol 512) (1 / 2 ^ 50) (13 / 10 ^ 15)
      (by norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr])
      (by norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr])
      (by norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr])
      (by norm_num)
      (by norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr])
      (by norm_num) (by norm_num)
      (by norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr])
      (by norm_num [Math.scaleTol])
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, hsl.1, hsl.2, ?_⟩
    · unfold Math.sigmaCanonBound; simp only [if_true]
      rw [show (-(5301:ℝ) / 100) = -((5301:ℕ):ℝ) / 100 by norm_num]; exact hw
    · constructor <;> norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr]
    · norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr,
        Spec.Tree.isigmaScale, Spec.Tree.treeDegree]
    · norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr]
    · constructor <;> norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr]
    · unfold Theorem1.rootErrBound; simp only [if_true]
      rw [show (-(3876:ℝ) / 100) = -((3876:ℕ):ℝ) / 100 by norm_num]; exact he
  · set P := (Cert.Online.certParams 1024).toParams with hPdef
    have hw := sg_two_rpow_le_of_nat 4846229950449 19807040628566084398385987584 5186 (by norm_num) (by norm_num)
      (by decide +kernel)
    have he := sg_two_rpow_le_of_nat 1083195981636179815 79228162514264337593543950336 3609 (by norm_num)
      (by norm_num) (by decide +kernel)
    have hsl := sg_slack_num P.jInner P.jRoot P.rhoW (Math.scaleTol 1024) (1 / 2 ^ 49) (43 / 10 ^ 15)
      (by norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr])
      (by norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr])
      (by norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr])
      (by norm_num)
      (by norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr])
      (by norm_num) (by norm_num)
      (by norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr])
      (by norm_num [Math.scaleTol])
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, hsl.1, hsl.2, ?_⟩
    · unfold Math.sigmaCanonBound; simp only [show (1024 : ℕ) ≠ 512 by norm_num, if_false]
      rw [show (-(5186:ℝ) / 100) = -((5186:ℕ):ℝ) / 100 by norm_num]; exact hw
    · constructor <;> norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr]
    · norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr,
        Spec.Tree.isigmaScale, Spec.Tree.treeDegree]
    · norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr]
    · constructor <;> norm_num [hPdef, Cert.Online.certParams, Cert.Online.RatParams.toParams, Cert.Online.fr]
    · unfold Theorem1.rootErrBound; simp only [show (1024 : ℕ) ≠ 512 by norm_num, if_false]
      rw [show (-(3609:ℝ) / 100) = -((3609:ℕ):ℝ) / 100 by norm_num]; exact he

/-! ### Building blocks (helper statements of the proof route) -/

section Blocks

variable {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}

/-- (1) Ideal energy identity: with the ideal multipliers, the center shift of a subtree for the
input change `t₁ − t₂`, measured in ideal standard deviations, is `√Q_v(t₁ − t₂)/σ_sig`. -/
theorem ideal_energy (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (res : ℕ → ℤ) (tree : Bool) (k d p : ℕ) (hk : k + 1 + d = Nat.log2 n) (hp : p < 2 ^ d)
    (zl : History) (t₁ t₂ : WalkPoly ℝ) :
    centerDiffBy (idealSigma f g)
        (walkTree (idealArith (Math.Walk.idealTreeOf f g F G) n) n tree res zl k d p t₁)
        (walkTree (idealArith (Math.Walk.idealTreeOf f g F G) n) n tree res zl k d p t₂) =
      Real.sqrt (quadForm f g tree d p (fun i => t₁ i - t₂ i)) / Math.sigmaSig n := by
  obtain ⟨L, -, hlog, -, -, -, hnL, -, -, hR, -, -, -⟩ := MultiplierError.me_setup hS
  have hkd : k + d = L := by omega
  have hσ := sg_sigmaSig_pos n (by rw [hnL]; exact Nat.one_le_two_pow)
  unfold idealArith
  rw [sg_centerDiff_eq (idealSigma f g) (idealCorrect (Math.Walk.idealTreeOf f g F G)) _
    (sg_idealCorrect_lin _), sg_ideal_energy f g F G L hnL hR tree k d p hkd hp,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hσ.le]
  have hm : n / 2 ^ d = 2 ^ (k + 1) := by
    rw [hnL, Nat.pow_div (by omega) (by norm_num)]; congr 1; omega
  unfold quadForm
  simp only [hm]
  rfl

/-- (3) Perturbation (`‖Σ K Σ⁻¹‖ ≤ √M`, `online.tex` §`sec:online-multiplier`, in the route above): the stored
center shift differs from the ideal one by at most `κ` times the stored shift (ideal standard deviations). -/
theorem stored_shift_close (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (P : Cert.Online.Params) (hP : GainParams S t f g F G P)
    (res : ℕ → ℤ) (tree : Bool) (k d p : ℕ) (hk : k + 1 + d = Nat.log2 n) (hp : p < 2 ^ d)
    (zl : History) (t₁ t₂ : WalkPoly ℝ) :
    shiftDist (idealSigma f g)
        (walkTree (storedArith S t) n tree res zl k d p t₁)
        (walkTree (storedArith S t) n tree res zl k d p t₂)
        (walkTree (idealArith (Math.Walk.idealTreeOf f g F G) n) n tree res zl k d p t₁)
        (walkTree (idealArith (Math.Walk.idealTreeOf f g F G) n) n tree res zl k d p t₂) ≤
      kInner P * centerDiffBy (idealSigma f g)
        (walkTree (storedArith S t) n tree res zl k d p t₁)
        (walkTree (storedArith S t) n tree res zl k d p t₂) := by
  obtain ⟨L, hnL, hlog, hR, hJt, hJ1, -, -, -, -, -⟩ := sg_setup hS P hP
  have hkd : k + d = L := by omega
  unfold storedArith idealArith
  rw [sg_shiftDist_eq (idealSigma f g) (storedCorrect S t) (idealCorrect (Math.Walk.idealTreeOf f g F G)) _ _
    (sg_storedCorrect_lin S t) (sg_idealCorrect_lin _),
    sg_centerDiff_eq (idealSigma f g) (storedCorrect S t) _ (sg_storedCorrect_lin S t)]
  exact sg_diff_le S t f g F G L hnL hR (P.jInner / 4) hJt hJ1 tree k d p hkd hp _

end Blocks

/-! ### (a) Gain, (b) return gain -/

section Gains

variable {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Walk.Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : ExpandedKey}

/-- (a) Gain `g_m` (`online.tex`, §"Propagating rounding errors through a subtree"): for the stored tree in exact arithmetic, two inputs of a
subtree of degree `m = 2^(k+1)` (same history, same residues) give centers whose distance in stored
standard deviations is at most `g_m ‖t₁ − t₂‖_m`, `g_m = Cert.Online.Params.gain P m`. -/
theorem stored_gain (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (P : Cert.Online.Params) (hP : GainParams S t f g F G P)
    (res : ℕ → ℤ) (tree : Bool) (k d p : ℕ) (hk : k + 1 + d = Nat.log2 n) (hp : p < 2 ^ d)
    (zl : History) (t₁ t₂ : WalkPoly ℝ) :
    centerDiff t (walkTree (storedArith S t) n tree res zl k d p t₁)
        (walkTree (storedArith S t) n tree res zl k d p t₂) ≤
      P.gain (2 ^ (k + 1)) * wnormR (2 ^ (k + 1)) (fun i => t₁ i - t₂ i) := by
  obtain ⟨L, hnL, hlog, hR, hJt, hJ1, hκ0, hσ, hsig, hsc, hε⟩ := sg_setup hS P hP
  have hkd : k + d = L := by omega
  have hLd : L - d = k := by omega
  have hsl := hP.slack
  have hk1 := hP.k_lt
  have hκ1 : kInner P ≤ 1 := by linarith
  have hδ := hP.delta_lt
  unfold centerDiff storedArith
  rw [sg_centerDiff_eq (leafSigma t) (storedCorrect S t) (storedRoot t) (sg_storedCorrect_lin S t)]
  set Δ : WalkPoly ℝ := fun i => t₁ i - t₂ i
  have hU := sg_upper S t f g F G L hnL hR (P.jInner / 4) P.delta hJt hJ1 hκ1 hδ hP.delta tree k d p hkd hp Δ
  have hQ : qm (subSpec f g tree d p) (2 ^ (k + 1)) Δ ≤ 12289 * Math.uTop (2 ^ k) * wnormR (2 ^ (k + 1)) Δ ^ 2 :=
    sg_qm_upper k _ _ (fun j hj => by
      have := (sg_subSpec_bounds f g L hnL hR tree d p j (by omega) hp (by rw [hLd]; exact hj)).2.2
      rwa [hLd] at this) Δ
  have hU0 : 0 < Math.uTop (2 ^ k) := Math.uTop_pos _
  have hw0 : 0 ≤ wnormR (2 ^ (k + 1)) Δ := Real.sqrt_nonneg _
  have hsQ : Real.sqrt (qm (subSpec f g tree d p) (2 ^ (k + 1)) Δ) ≤
      Real.sqrt (12289 * Math.uTop (2 ^ k)) * wnormR (2 ^ (k + 1)) Δ := by
    rw [← Real.sqrt_sq hw0, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hQ
  have hc := sg_const_gain (Math.sigmaSig n) P.sig (kInner P) P.k (Math.scaleTol n) hσ hsig hsc hκ0 hε hsl hk1
  set X := Real.sqrt (shiftEn (leafSigma t) (storedCorrect S t) n tree k d p Δ)
  set A := Real.sqrt (12289 * Math.uTop (2 ^ k)) * wnormR (2 ^ (k + 1)) Δ
  have hA0 : 0 ≤ A := by positivity
  have h1 : (1 - P.delta) * (P.sig * (1 - P.k)) * X ≤ A := by
    have hX0 : 0 ≤ X := Real.sqrt_nonneg _
    calc (1 - P.delta) * (P.sig * (1 - P.k)) * X ≤ (1 - P.delta) * (Math.sigmaSig n * (1 - kInner P)) * X := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith)) hX0
      _ = (1 - P.delta) * (1 - kInner P) * Math.sigmaSig n * X := by ring
      _ ≤ _ := le_trans hU hsQ
  have hpos : 0 < (1 - P.delta) * (P.sig * (1 - P.k)) := by
    have : 0 < 1 - P.k := by linarith
    have : 0 < 1 - P.delta := by linarith
    positivity
  rw [← le_div_iff₀' hpos] at h1
  refine le_trans h1 (le_of_eq ?_)
  unfold Cert.Online.Params.gain Cert.Online.Params.rm
  rw [sg_topU]
  have : 1 - P.delta ≠ 0 := by linarith
  have : 1 - P.k ≠ 0 := by linarith
  field_simp
  rfl

/-- (b) Return gain `𝓡_m` (`online.tex`, §"Propagating rounding errors through a subtree"): the return of a stored subtree of degree
`m = 2^(k+1)` has normalized norm at most `𝓡_m` times the norm of its standardized residuals
`(z − c̃)/σ̃`, `𝓡_m = Cert.Online.Params.retGain P m`. -/
theorem stored_return_gain (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (P : Cert.Online.Params) (hP : GainParams S t f g F G P)
    (res : ℕ → ℤ) (tree : Bool) (k d p : ℕ) (hk : k + 1 + d = Nat.log2 n) (hp : p < 2 ^ d)
    (zl : History) (tin : WalkPoly ℝ) :
    wnormR (2 ^ (k + 1)) (walkTree (storedArith S t) n tree res zl k d p tin).ret ≤
      P.retGain (2 ^ (k + 1)) *
        residNorm t n tree zl (walkTree (storedArith S t) n tree res zl k d p tin) (2 ^ (k + 1)) := by
  obtain ⟨L, hnL, hlog, hR, hJt, hJ1, hκ0, hσ, hsig, hsc, hε⟩ := sg_setup hS P hP
  have hkd : k + d = L := by omega
  have hLd : L - d = k := by omega
  have hsl := hP.slack
  have hk1 := hP.k_lt
  have hδ := hP.delta_lt
  unfold storedArith
  set B := walkTree (exactArith (storedCorrect S t) (storedRoot t)) n tree res zl k d p tin
  set t0 : WalkPoly ℝ := fun i => tin i - B.ret i
  set B0 := walkTree (exactArith (storedCorrect S t) (storedRoot t)) n tree res zl k d p t0
  set Δ0 : WalkPoly ℝ := fun i => t0 i - tin i
  have hcan := Math.Walk.walk_return_cancellation (storedCorrect S t) (storedRoot t) n tree res zl k d p
  have hB0 : ∀ i < 2 ^ (k + 1), B0.ret i = 0 := by
    intro i hi
    rw [hcan t0 i hi]
    rw [show t0 i = tin i - B.ret i from rfl,
      show B.ret i = tin i + Walk.fourierReturn n res zl k p i from hcan tin i hi]
    ring
  -- residuals = stored shift of Δ0
  have hres : residNorm t n tree zl B (2 ^ (k + 1)) =
      Real.sqrt (shiftEn (leafSigma t) (storedCorrect S t) n tree k d p Δ0) := by
    unfold residNorm shiftEn
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hz := sg_zero_ret (storedCorrect S t) (storedRoot t) (sg_storedCorrect_lin S t) n tree res zl k d p t0
      hB0 j hj
    obtain ⟨hc, hs0⟩ := sg_visits (storedCorrect S t) (storedRoot t) (sg_storedCorrect_lin S t) n tree res zl k d p
      t0 tin Δ0 (fun i _ => rfl) j hj
    obtain ⟨-, hs1⟩ := sg_visits (storedCorrect S t) (storedRoot t) (sg_storedCorrect_lin S t) n tree res zl k d p
      tin t0 (fun i => tin i - t0 i) (fun i _ => rfl) j hj
    unfold storedResid
    simp only
    rw [hs0] at hz
    rw [hs1, ← hz, ← hc]
  rw [hres]
  have hL := sg_lower S t f g F G L hnL hR (P.jInner / 4) P.delta hJt hJ1 hδ hP.delta tree k d p hkd hp Δ0
  have hQ : 12289 / Math.uTop (2 ^ k) * wnormR (2 ^ (k + 1)) Δ0 ^ 2 ≤ qm (subSpec f g tree d p) (2 ^ (k + 1)) Δ0 :=
    sg_qm_lower k _ _ (fun j hj => by
      have := (sg_subSpec_bounds f g L hnL hR tree d p j (by omega) hp (by rw [hLd]; exact hj)).2.1
      rwa [hLd] at this) Δ0
  have hU0 : 0 < Math.uTop (2 ^ k) := Math.uTop_pos _
  have hwr : wnormR (2 ^ (k + 1)) B.ret = wnormR (2 ^ (k + 1)) Δ0 := by
    unfold wnormR; congr 1; congr 1
    apply Finset.sum_congr rfl; intro i _; simp only [Δ0, t0]; ring
  rw [hwr]
  have hw0 : 0 ≤ wnormR (2 ^ (k + 1)) Δ0 := Real.sqrt_nonneg _
  have hq0 : 0 ≤ qm (subSpec f g tree d p) (2 ^ (k + 1)) Δ0 := le_trans (by positivity) hQ
  have hw : wnormR (2 ^ (k + 1)) Δ0 ≤ Real.sqrt (Math.uTop (2 ^ k) / 12289) *
      Real.sqrt (qm (subSpec f g tree d p) (2 ^ (k + 1)) Δ0) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hw0]
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ Math.uTop (2 ^ k) / 12289)
    calc wnormR (2 ^ (k + 1)) Δ0 ^ 2 = Math.uTop (2 ^ k) / 12289 *
        (12289 / Math.uTop (2 ^ k) * wnormR (2 ^ (k + 1)) Δ0 ^ 2) := by field_simp
      _ ≤ _ := this
  have hc := sg_const_ret (Math.sigmaSig n) P.sig (kInner P) P.k (Math.scaleTol n) hσ hsig hsc hκ0 hε hsl hk1
  set X := Real.sqrt (shiftEn (leafSigma t) (storedCorrect S t) n tree k d p Δ0)
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hsU : 0 ≤ Real.sqrt (Math.uTop (2 ^ k) / 12289) := Real.sqrt_nonneg _
  unfold Cert.Online.Params.retGain Cert.Online.Params.rp
  rw [sg_topU]
  calc wnormR (2 ^ (k + 1)) Δ0 ≤ Real.sqrt (Math.uTop (2 ^ k) / 12289) *
        (Math.sigmaSig n * (1 + kInner P) * (1 + P.delta) * X) := le_trans hw (mul_le_mul_of_nonneg_left hL hsU)
    _ = Real.sqrt (Math.uTop (2 ^ k) / 12289) * (1 + P.delta) * X * (Math.sigmaSig n * (1 + kInner P)) := by ring
    _ ≤ Real.sqrt (Math.uTop (2 ^ k) / 12289) * (1 + P.delta) * X * (P.sig * (1 + P.k)) := by
        apply mul_le_mul_of_nonneg_left hc
        have : 0 ≤ 1 + P.delta := by linarith
        positivity
    _ = _ := by ring

/-! ### (c) Root bounds (eq. `eq:on-top`) -/

/-- The ideal root multiplier is bounded by `√(c_* U_{n/2}/q)` (`|ℓ|² ≤ c/a`, `c ≤ c_*`,
`a ≥ q/U_{n/2}`). -/
theorem idealRoot_le (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (P : Cert.Online.Params) (hP : GainParams S t f g F G P) (x : WalkPoly ℝ) :
    wnormR n (idealRoot (Math.Walk.idealTreeOf f g F G) n x) ≤
      P.sqrtC * Real.sqrt (Cert.Online.topU n / 12289) * wnormR n x := by
  obtain ⟨L, hnL, hlog, hR, hJt, hJ1, hκ0, hσ, hsig, hsc, hε⟩ := sg_setup hS P hP
  have hK := hS.key
  have hsl := hP.slack
  have hk1 := hP.k_lt
  have hδ := hP.delta_lt
  have hsqC := hP.sqrtC
  have he0 := hP.e0
  have hlogn := hP.logn
  have hdel := hP.delta
  have htn : t.n = n := by
    unfold ExpandedKey.n; rw [hS.logn_eq]; unfold KeyDomain.logn; rw [hlog, ← hnL]
  have hll : leafLevel n = L := by unfold leafLevel; rw [hlog]; omega
  have hspec : ∀ j, subSpec f g false 0 0 j = Math.Spectrum.slotDiag f g j ∧
      subSpec f g true 0 0 j = (12289 : ℝ) ^ 2 / Math.Spectrum.slotDiag f g j := by
    intro j
    rw [sg_subSpec_eq f g L hnL false 0 0 j (Nat.zero_le _), sg_subSpec_eq f g L hnL true 0 0 j (Nat.zero_le _)]
    simp [Math.idealLevel]
  have hroot := fun j (hj : j < 2 ^ L) => sg_root_mult hK L hR (sg_n2 n L hnL) P.sqrtC hsqC j
    (by rw [sg_n2 n L hnL]; exact hj)
  have hapos : ∀ j < 2 ^ L, 0 < Math.Spectrum.slotDiag f g j := fun j hj => hR.pos j hj
  have hsC0 : 0 ≤ P.sqrtC := le_trans (by
    have : 0 < n := by rw [hnL]; positivity
    have : (0 : ℝ) < n := by exact_mod_cast this
    have hs : 0 ≤ Real.sin (Real.pi / (2 * n)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ n := by
        have : 1 ≤ n := by omega
        exact_mod_cast this
      nlinarith [Real.pi_pos]
    positivity) hsqC
  subst hnL
  unfold idealRoot
  rw [show 2 * 2 ^ (L + 1) = 2 ^ (L + 1 + 1) by ring, sg_topU]
  have hU0 : 0 < Math.uTop (2 ^ L) := Math.uTop_pos _
  apply sg_slotMul_le L _ x _ (by positivity)
  intro j hj
  simp only [Math.Walk.idealTreeOf]
  have hr := hroot j hj
  have ha := hapos j hj
  have hlo := (sg_subSpec_bounds f g L rfl hR false 0 0 j (Nat.zero_le _) (by norm_num) (by simpa using hj)).2.1
  rw [(hspec j).1] at hlo
  simp only [Nat.sub_zero] at hlo
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  set ℓ2 := ((Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).re) ^ 2 +
    ((Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G) j).im) ^ 2
  have hl0 : 0 ≤ ℓ2 := by positivity
  rw [div_le_iff₀ hU0] at hlo
  have key : ℓ2 * 12289 ≤ P.sqrtC ^ 2 * Math.uTop (2 ^ L) := by
    nlinarith [mul_le_mul_of_nonneg_left hlo hl0, mul_le_mul_of_nonneg_right hr hU0.le]
  rw [mul_div_assoc', le_div_iff₀ (by norm_num : (0:ℝ) < 12289)]
  linarith

/-- The stored root multiplier differs from the ideal one by at most `d₀ = √2 e₀`. -/
theorem storedRoot_sub_le (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (P : Cert.Online.Params) (hP : GainParams S t f g F G P) (x : WalkPoly ℝ) :
    wnormR n (fun i => storedRoot t x i - idealRoot (Math.Walk.idealTreeOf f g F G) n x i) ≤
      d0 P * wnormR n x := by
  obtain ⟨L, hnL, hlog, hR, hJt, hJ1, hκ0, hσ, hsig, hsc, hε⟩ := sg_setup hS P hP
  have hK := hS.key
  have hsl := hP.slack
  have hk1 := hP.k_lt
  have hδ := hP.delta_lt
  have hsqC := hP.sqrtC
  have he0 := hP.e0
  have hlogn := hP.logn
  have hdel := hP.delta
  have htn : t.n = n := by
    unfold ExpandedKey.n; rw [hS.logn_eq]; unfold KeyDomain.logn; rw [hlog, ← hnL]
  have hll : leafLevel n = L := by unfold leafLevel; rw [hlog]; omega
  have hspec : ∀ j, subSpec f g false 0 0 j = Math.Spectrum.slotDiag f g j ∧
      subSpec f g true 0 0 j = (12289 : ℝ) ^ 2 / Math.Spectrum.slotDiag f g j := by
    intro j
    rw [sg_subSpec_eq f g L hnL false 0 0 j (Nat.zero_le _), sg_subSpec_eq f g L hnL true 0 0 j (Nat.zero_le _)]
    simp [Math.idealLevel]
  have hroot := fun j (hj : j < 2 ^ L) => sg_root_mult hK L hR (sg_n2 n L hnL) P.sqrtC hsqC j
    (by rw [sg_n2 n L hnL]; exact hj)
  have hapos : ∀ j < 2 ^ L, 0 < Math.Spectrum.slotDiag f g j := fun j hj => hR.pos j hj
  have hsC0 : 0 ≤ P.sqrtC := le_trans (by
    have : 0 < n := by rw [hnL]; positivity
    have : (0 : ℝ) < n := by exact_mod_cast this
    have hs : 0 ≤ Real.sin (Real.pi / (2 * n)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ n := by
        have : 1 ≤ n := by omega
        exact_mod_cast this
      nlinarith [Real.pi_pos]
    positivity) hsqC
  subst hnL
  unfold storedRoot idealRoot
  rw [htn, show 2 * 2 ^ (L + 1) = 2 ^ (L + 1 + 1) by ring]
  have hfun : (fun i => slotMul (2 ^ (L + 1 + 1))
      (fun i => ((rootWord t i : ℝ) / 2 ^ 64, (rootWord t (2 ^ (L + 1) / 2 + i) : ℝ) / 2 ^ 64)) x i -
      slotMul (2 ^ (L + 1 + 1)) (fun i => (((Math.Walk.idealTreeOf f g F G).root i).re,
        ((Math.Walk.idealTreeOf f g F G).root i).im)) x i) =
      slotMul (2 ^ (L + 1 + 1)) (fun j =>
        ((rootWord t j : ℝ) / 2 ^ 64 - ((Math.Walk.idealTreeOf f g F G).root j).re,
         (rootWord t (2 ^ (L + 1) / 2 + j) : ℝ) / 2 ^ 64 - ((Math.Walk.idealTreeOf f g F G).root j).im)) x := by
    funext i; exact sg_slotMul_sub _ _ _ x i
  rw [hfun]
  have he00 : 0 ≤ P.e0 := le_trans (abs_nonneg _) (he0 0 (by rw [sg_n2 _ L rfl]; positivity)).1
  unfold d0
  apply sg_slotMul_le L _ x _ (by positivity)
  intro j hj
  obtain ⟨h1, h2⟩ := he0 j (by rw [sg_n2 _ L rfl]; exact hj)
  simp only [Math.Walk.idealTreeOf, rootWord]
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have e1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have e2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  linarith

/-- The stored root multiplier is bounded by `L₀`. -/
theorem storedRoot_le (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (P : Cert.Online.Params) (hP : GainParams S t f g F G P) (x : WalkPoly ℝ) :
    wnormR n (storedRoot t x) ≤ L0 P * wnormR n x := by
  have h1 := idealRoot_le hS P hP x
  have h2 := storedRoot_sub_le hS P hP x
  have hsum : storedRoot t x = fun i => idealRoot (Math.Walk.idealTreeOf f g F G) n x i +
      (storedRoot t x i - idealRoot (Math.Walk.idealTreeOf f g F G) n x i) := by funext i; ring
  rw [hsum]
  refine le_trans (sg_wnorm_add n _ _) ?_
  unfold L0
  rw [hP.logn]
  linarith

/-- `χ₁`: the ideal root multiplier applied to the return of the stored right polynomial (any
input) has norm at most `χ₁` times the right polynomial's standardized residual norm
(`‖Σ_R U_R⁻¹ M_ℓ‖ ≤ σ̂ √c_*/q` with `(1+√M) r_+`). -/
theorem idealRoot_right_return (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (P : Cert.Online.Params) (hP : GainParams S t f g F G P)
    (res : ℕ → ℤ) (zl : History) (tin : WalkPoly ℝ) :
    wnormR n (idealRoot (Math.Walk.idealTreeOf f g F G) n
        (walkTree (storedArith S t) n true res zl (leafLevel n) 0 0 tin).ret) ≤
      chi1 P * residNorm t n true zl (walkTree (storedArith S t) n true res zl (leafLevel n) 0 0 tin) n := by
  obtain ⟨L, hnL, hlog, hR, hJt, hJ1, hκ0, hσ, hsig, hsc, hε⟩ := sg_setup hS P hP
  have hK := hS.key
  have hsl := hP.slack
  have hk1 := hP.k_lt
  have hδ := hP.delta_lt
  have hsqC := hP.sqrtC
  have he0 := hP.e0
  have hlogn := hP.logn
  have hdel := hP.delta
  have htn : t.n = n := by
    unfold ExpandedKey.n; rw [hS.logn_eq]; unfold KeyDomain.logn; rw [hlog, ← hnL]
  have hll : leafLevel n = L := by unfold leafLevel; rw [hlog]; omega
  have hspec : ∀ j, subSpec f g false 0 0 j = Math.Spectrum.slotDiag f g j ∧
      subSpec f g true 0 0 j = (12289 : ℝ) ^ 2 / Math.Spectrum.slotDiag f g j := by
    intro j
    rw [sg_subSpec_eq f g L hnL false 0 0 j (Nat.zero_le _), sg_subSpec_eq f g L hnL true 0 0 j (Nat.zero_le _)]
    simp [Math.idealLevel]
  have hroot := fun j (hj : j < 2 ^ L) => sg_root_mult hK L hR (sg_n2 n L hnL) P.sqrtC hsqC j
    (by rw [sg_n2 n L hnL]; exact hj)
  have hapos : ∀ j < 2 ^ L, 0 < Math.Spectrum.slotDiag f g j := fun j hj => hR.pos j hj
  have hsC0 : 0 ≤ P.sqrtC := le_trans (by
    have : 0 < n := by rw [hnL]; positivity
    have : (0 : ℝ) < n := by exact_mod_cast this
    have hs : 0 ≤ Real.sin (Real.pi / (2 * n)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ n := by
        have : 1 ≤ n := by omega
        exact_mod_cast this
      nlinarith [Real.pi_pos]
    positivity) hsqC
  subst hnL
  rw [hll, sg_resid_eq S t (2 ^ (L + 1)) true res zl L 0 0 tin]
  set B := walkTree (storedArith S t) (2 ^ (L + 1)) true res zl L 0 0 tin
  have hlow := sg_lower S t f g F G L rfl hR (P.jInner / 4) P.delta hJt hJ1 hδ hdel true L 0 0 (by omega)
    (by norm_num) (fun i => -B.ret i)
  rw [sg_qm_neg] at hlow
  have hq := sg_qm_slotMul L (subSpec f g true 0 0) (fun _ => (1 : ℝ))
    (fun i => (((Math.Walk.idealTreeOf f g F G).root i).re, ((Math.Walk.idealTreeOf f g F G).root i).im))
    B.ret ((P.sqrtC / 12289) ^ 2)
    (fun j hj => by rw [(hspec j).2]; have := hapos j hj; positivity)
    (fun j hj => by
      rw [(hspec j).2]
      simp only [Math.Walk.idealTreeOf, one_mul]
      have hr := hroot j hj
      have ha := hapos j hj
      rw [div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith)
  unfold idealRoot
  rw [show 2 * 2 ^ (L + 1) = 2 ^ (L + 1 + 1) by ring]
  rw [sg_qm_one] at hq
  have h0 : 0 ≤ qm (subSpec f g true 0 0) (2 ^ (L + 1)) B.ret := by
    unfold qm; apply mul_nonneg (by positivity); apply Finset.sum_nonneg; intro j hj
    rw [Finset.mem_range] at hj
    have : j < 2 ^ L := by rw [pow_succ] at hj; omega
    rw [(hspec j).2]; have := hapos j this; positivity
  have hw := Real.sqrt_le_sqrt hq
  rw [Real.sqrt_sq (sg_wnorm_nonneg _ _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (div_nonneg hsC0 (by norm_num))] at hw
  have hc := sg_const_ret (Math.sigmaSig (2 ^ (L + 1))) P.sig (kInner P) P.k (Math.scaleTol (2 ^ (L + 1))) hσ hsig
    hsc hκ0 hε hsl hk1
  set X := Real.sqrt (shiftEn (leafSigma t) (storedCorrect S t) (2 ^ (L + 1)) true L 0 0 fun i => -B.ret i)
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  unfold chi1 Cert.Online.Params.rp
  calc _ ≤ P.sqrtC / 12289 * Real.sqrt (qm (subSpec f g true 0 0) (2 ^ (L + 1)) B.ret) := hw
    _ ≤ P.sqrtC / 12289 * (Math.sigmaSig (2 ^ (L + 1)) * (1 + kInner P) * (1 + P.delta) * X) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = P.sqrtC / 12289 * (1 + P.delta) * X * (Math.sigmaSig (2 ^ (L + 1)) * (1 + kInner P)) := by ring
    _ ≤ P.sqrtC / 12289 * (1 + P.delta) * X * (P.sig * (1 + P.k)) := by
        apply mul_le_mul_of_nonneg_left hc
        have : 0 ≤ 1 + P.delta := by linarith
        positivity
    _ = _ := by ring

/-- `χ₂`: an input change of the stored left polynomial of the form `M_ℓ Δ` (ideal root
multiplier) moves its centers by at most `χ₂ ‖Δ‖` in stored standard deviations
(`‖M_ℓ U_L Σ_L⁻¹‖ ≤ √c_*/σ̂` with `r₋/(1−√M)`). -/
theorem left_gain_idealRoot (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (P : Cert.Online.Params) (hP : GainParams S t f g F G P)
    (res : ℕ → ℤ) (zl : History) (t₂ Δ : WalkPoly ℝ) :
    centerDiff t
        (walkTree (storedArith S t) n false res zl (leafLevel n) 0 0
          (fun i => t₂ i + idealRoot (Math.Walk.idealTreeOf f g F G) n Δ i))
        (walkTree (storedArith S t) n false res zl (leafLevel n) 0 0 t₂) ≤
      chi2 P * wnormR n Δ := by
  obtain ⟨L, hnL, hlog, hR, hJt, hJ1, hκ0, hσ, hsig, hsc, hε⟩ := sg_setup hS P hP
  have hK := hS.key
  have hsl := hP.slack
  have hk1 := hP.k_lt
  have hδ := hP.delta_lt
  have hsqC := hP.sqrtC
  have he0 := hP.e0
  have hlogn := hP.logn
  have hdel := hP.delta
  have htn : t.n = n := by
    unfold ExpandedKey.n; rw [hS.logn_eq]; unfold KeyDomain.logn; rw [hlog, ← hnL]
  have hll : leafLevel n = L := by unfold leafLevel; rw [hlog]; omega
  have hspec : ∀ j, subSpec f g false 0 0 j = Math.Spectrum.slotDiag f g j ∧
      subSpec f g true 0 0 j = (12289 : ℝ) ^ 2 / Math.Spectrum.slotDiag f g j := by
    intro j
    rw [sg_subSpec_eq f g L hnL false 0 0 j (Nat.zero_le _), sg_subSpec_eq f g L hnL true 0 0 j (Nat.zero_le _)]
    simp [Math.idealLevel]
  have hroot := fun j (hj : j < 2 ^ L) => sg_root_mult hK L hR (sg_n2 n L hnL) P.sqrtC hsqC j
    (by rw [sg_n2 n L hnL]; exact hj)
  have hapos : ∀ j < 2 ^ L, 0 < Math.Spectrum.slotDiag f g j := fun j hj => hR.pos j hj
  have hsC0 : 0 ≤ P.sqrtC := le_trans (by
    have : 0 < n := by rw [hnL]; positivity
    have : (0 : ℝ) < n := by exact_mod_cast this
    have hs : 0 ≤ Real.sin (Real.pi / (2 * n)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ n := by
        have : 1 ≤ n := by omega
        exact_mod_cast this
      nlinarith [Real.pi_pos]
    positivity) hsqC
  subst hnL
  rw [hll]
  unfold centerDiff storedArith
  rw [sg_centerDiff_eq (leafSigma t) (storedCorrect S t) (storedRoot t) (sg_storedCorrect_lin S t)]
  have hfun : (fun i => t₂ i + idealRoot (Math.Walk.idealTreeOf f g F G) (2 ^ (L + 1)) Δ i - t₂ i) =
      idealRoot (Math.Walk.idealTreeOf f g F G) (2 ^ (L + 1)) Δ := by funext i; ring
  rw [hfun]
  have hκ1 : kInner P ≤ 1 := by linarith
  have hup := sg_upper S t f g F G L rfl hR (P.jInner / 4) P.delta hJt hJ1 hκ1 hδ hdel false L 0 0 (by omega)
    (by norm_num) (idealRoot (Math.Walk.idealTreeOf f g F G) (2 ^ (L + 1)) Δ)
  unfold idealRoot at hup ⊢
  rw [show 2 * 2 ^ (L + 1) = 2 ^ (L + 1 + 1) by ring] at hup ⊢
  have hq := sg_qm_slotMul L (fun _ => (1 : ℝ)) (subSpec f g false 0 0)
    (fun i => (((Math.Walk.idealTreeOf f g F G).root i).re, ((Math.Walk.idealTreeOf f g F G).root i).im))
    Δ (P.sqrtC ^ 2) (fun _ _ => zero_le_one)
    (fun j hj => by
      rw [(hspec j).1, mul_one]
      simp only [Math.Walk.idealTreeOf]
      exact hroot j hj)
  rw [sg_qm_one] at hq
  have hsq : Real.sqrt (qm (subSpec f g false 0 0) (2 ^ (L + 1))
      (slotMul (2 ^ (L + 1 + 1)) (fun i => (((Math.Walk.idealTreeOf f g F G).root i).re,
        ((Math.Walk.idealTreeOf f g F G).root i).im)) Δ)) ≤ P.sqrtC * wnormR (2 ^ (L + 1)) Δ := by
    have := Real.sqrt_le_sqrt hq
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hsC0, Real.sqrt_sq (sg_wnorm_nonneg _ _)] at this
  have hc := sg_const_gain (Math.sigmaSig (2 ^ (L + 1))) P.sig (kInner P) P.k (Math.scaleTol (2 ^ (L + 1))) hσ hsig
    hsc hκ0 hε hsl hk1
  set X := Real.sqrt (shiftEn (leafSigma t) (storedCorrect S t) (2 ^ (L + 1)) false L 0 0
    (slotMul (2 ^ (L + 1 + 1)) (fun i => (((Math.Walk.idealTreeOf f g F G).root i).re,
        ((Math.Walk.idealTreeOf f g F G).root i).im)) Δ))
  set A := P.sqrtC * wnormR (2 ^ (L + 1)) Δ
  have hA0 : 0 ≤ A := mul_nonneg hsC0 (Real.sqrt_nonneg _)
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have h1 : (1 - P.delta) * (P.sig * (1 - P.k)) * X ≤ A := by
    calc (1 - P.delta) * (P.sig * (1 - P.k)) * X ≤
          (1 - P.delta) * (Math.sigmaSig (2 ^ (L + 1)) * (1 - kInner P)) * X := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith)) hX0
      _ = (1 - P.delta) * (1 - kInner P) * Math.sigmaSig (2 ^ (L + 1)) * X := by ring
      _ ≤ _ := le_trans hup hsq
  have hpos : 0 < (1 - P.delta) * (P.sig * (1 - P.k)) := by
    have : 0 < 1 - P.k := by linarith
    have : 0 < 1 - P.delta := by linarith
    positivity
  rw [← le_div_iff₀' hpos] at h1
  refine le_trans h1 (le_of_eq ?_)
  unfold chi2 Cert.Online.Params.rm
  have : 1 - P.delta ≠ 0 := by linarith
  have : 1 - P.k ≠ 0 := by linarith
  field_simp
  rfl

/-- The certificate parameters satisfy `GainParams` for every key of `SignerSetup` (uses
Theorem `thm:admission`'s `sigma_canon`, `root_error`, `MultiplierError.inner_J_le`, `Cert.Online.sqrtC_bound`;
`slack` and `k_lt` are numeric). -/
theorem certParams_gainParams (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) :
    GainParams S t f g F G (Cert.Online.certParams n).toParams := by
  have hn := hS.key.deg
  obtain ⟨L, -, hlog, -, -, -, hnL, -, -, hR, -, -, -⟩ := MultiplierError.me_setup hS
  have hG := hS.guarantee
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := sg_cert_numeric n hn
  have hJ := MultiplierError.inner_J_le hS
  refine ⟨h1, ?_, h3, h4, le_trans hJ h5, h6, h7, h8, Cert.Online.sqrtC_bound n hn, ?_⟩
  · intro i hi
    have hw := hG.sigma_canon i hi
    have h0 := sg_idealSigma_pos f g L hnL hR i hi
    unfold leafSigma
    unfold idealSigma at h0 ⊢
    rw [div_sub_one h0.ne', abs_div, abs_of_pos h0, div_le_iff₀ h0]
    exact le_trans hw (mul_le_mul_of_nonneg_right h2 h0.le)
  · intro j hj
    obtain ⟨a, b⟩ := hG.root_error j hj
    exact ⟨le_trans a h9, le_trans b h9⟩

end Gains

end FalconQ64.Math.StoredTreeGain
