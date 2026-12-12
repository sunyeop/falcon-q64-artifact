/-
The ideal path distribution `P` of a candidate for a returned key and a target, Theorem `thm:adaptive-moment`'s prefix data
`adaptiveData` for the tree comparison of the SamplerZAC signer, and the discharge of Theorem `thm:adaptive-moment`'s
hypotheses from Theorems 1 and 3.

Paper:
* `distribution.tex` §`sec:direct-transfer` (the ideal distribution `P` and the comparison distribution with
  forty supported offsets at the computed center);
* `composition.tex` (constants: `ε = 2δ+δ²`, `ℓ = −log(1−e)`, `|x_i| ≤ 20/t_min` on supported
  paths, `|Δ_i| ≤ √(b + (20/t_min)²A)`, `η`, `v_* = (1−δ)V₋/2^64`, the omitted mass `τ`, standard deviations
  `≥ 5/4`);
* `main_gaussian_transfer.tex` (Theorem `thm:adaptive-moment`, `Math.Adaptive.bounded_adaptive_moment_common_tail`).
Python: exact checks of Theorem `thm:adaptive-moment`'s hypotheses with the key-expansion and center-error constants.

Model.
* `pLeaf` = `discreteGaussian` at the ideal center with the ideal standard deviation `idealLeafSigma`; `distP` is
  the `seqDist` of `walkKernel` (`Spec/WalkDist.lean`) with the ideal centers `c⁰` (`idealArith`
  of `idealTreeOf f g F G`), a distribution on histories `List ℤ` of length `2n`.
* Theorem `thm:adaptive-moment`'s prefix data `adaptiveData`: `S_h = ⌊c_h⌋ + offsets`, `t_h = σ̃` (stored standard deviation of the
  slot), `c_h = c^fx/2^64` (virtual fixed-point center, `fxArith`), `s_h` the ideal standard deviation, `c⁰_h`
  the ideal center, and unit weights `w = 1`, so `V`'s kernel is the Gaussian at the computed
  center and stored standard deviation conditioned on the forty offsets (`Spec.DirectSigner.distV1`,
  `Math.DirectTree.distV1_dens`).
-/
import FalconQ64.Math.StreamWalk
import FalconQ64.Math.AdaptiveComparison
import FalconQ64.Math.GaussianTail
import FalconQ64.Math.CenterError
import FalconQ64.Spec.Degree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import FalconQ64.Cert.ExpPoly
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Group.Nat.Even
import FalconQ64.Math.Ln2
import FalconQ64.Spec.Stream
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

set_option autoImplicit false

namespace FalconQ64.Math.CandidateDist

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.WalkDist FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Math.StreamWalk FalconQ64.Math.Adaptive
open FalconQ64.Math.CenterError (bTable aTable)
open FalconQ64.Math.Spectrum (slotDiag)
open Filter
open scoped ENNReal Topology

/-! ### PMF helpers -/

/-- `PMF.normalize` when the total mass is positive and finite, a point mass otherwise. -/
noncomputable def normalizeOr {α : Type} (f : α → ℝ≥0∞) (d : α) : PMF α :=
  open Classical in
  if h : tsum f ≠ 0 ∧ tsum f ≠ ⊤ then PMF.normalize f h.1 h.2 else PMF.pure d

/-- `discreteGaussian c v` as a `PMF` on `ℤ` (no new Gaussian: a wrapper). -/
noncomputable def gaussPMF (c v : ℝ) : PMF ℤ :=
  normalizeOr (fun z => ENNReal.ofReal (discreteGaussian c v z)) 0

theorem gaussPMF_dens (c v : ℝ) (hv : v ≠ 0) (z : ℤ) :
    dens (gaussPMF c v) z = discreteGaussian c v z := by
  have hs := discreteGaussian_summable (c := c) hv
  have hnn : ∀ y, 0 ≤ discreteGaussian c v y := fun y => (discreteGaussian_pos hv y).le
  have htot : ∑' y, ENNReal.ofReal (discreteGaussian c v y) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs, discreteGaussian_tsum hv, ENNReal.ofReal_one]
  unfold gaussPMF normalizeOr dens
  rw [dif_pos ⟨by rw [htot]; simp, by rw [htot]; simp⟩, PMF.normalize_apply, htot, inv_one,
    mul_one, ENNReal.toReal_ofReal (hnn z)]

/-! ### Helpers -/

open Classical in
/-- The `ℝ≥0∞` density of a sequential distribution as a product over the path. -/
theorem k3_seqDist_prod {β : Type} (κ : Kernel β) (d : β) : ∀ (m : ℕ) (pre p : List β),
    seqDist κ m pre p =
      if p.length = m then ∏ i ∈ Finset.range m, κ (pre ++ p.take i) (p.getD i d) else 0
  | 0, pre, p => by
    rw [seqDist_zero_apply]
    cases p <;> simp
  | m + 1, pre, [] => by rw [seqDist_nil]; simp
  | m + 1, pre, z :: zs => by
    rw [seqDist_apply, k3_seqDist_prod κ d m (pre ++ [z]) zs, Finset.prod_range_succ']
    simp only [List.length_cons, add_left_inj, List.take_succ_cons, List.getD_cons_succ,
      List.take_zero, List.append_nil, List.getD_cons_zero, List.append_assoc,
      List.singleton_append]
    split_ifs <;> simp [mul_comm]

/-! ### End of helpers -/

/-- `P`'s leaf distribution: `G_{s,c⁰}` on all of `ℤ`, `s` the ideal standard deviation of the slot (Algorithm `alg:expand`
`ln:leaf`, `Math.idealLeafSigma` of the ideal diagonal `a`). -/
noncomputable def pLeaf (a : ℕ → ℝ) (n slot : ℕ) (c : ℝ) : PMF ℤ :=
  gaussPMF c (1 / idealLeafSigma a n slot)

/-! ### The three path distributions of one candidate -/

/-- `P`: the ideal path distribution (Gaussian transitions on `ℤ` with the ideal tree's centers `c⁰` and
the ideal standard deviations). -/
noncomputable def distP {n : ℕ} (f g F G : Poly n) (tg : Target) : PMF (List ℤ) :=
  seqDist (walkKernel (idealArith (Math.Walk.idealTreeOf f g F G) n) n tg (pLeaf (slotDiag f g) n))
    (2 * n) []

/-! ### Theorem `thm:adaptive-moment`'s prefix data for a key and a target -/

section Data

variable (S : Tables) (t : Storage.ExpandedKey) {n : ℕ} (f g F G : Poly n) (tg : Target)

/-- The fixed-point center (Q64) of the step after the prefix `h`. -/
noncomputable def fxCenter (h : List ℤ) : ℤ :=
  ((walk (fxArith S t) t.n tg (fun j => h.getD j 0)).centers t.n).getD h.length 0

/-- The ideal center of the step after the prefix `h`. -/
noncomputable def idealCenter (h : List ℤ) : ℝ :=
  ((walk (idealArith (Math.Walk.idealTreeOf f g F G) n) n tg (fun j => h.getD j 0)).centers n).getD
    h.length 0

/-- Integer part `⌊c/2^64⌋` of the center after `h`. -/
noncomputable def baseInt (h : List ℤ) : ℤ := fxCenter S t tg h / 2 ^ 64

/-- Theorem `thm:adaptive-moment`'s prefix data of the candidate (see the header). -/
noncomputable def adaptiveData : PrefixData where
  S h := offsets.image (fun x => baseInt S t tg h + x)
  w _ _ := 1
  t h := storedSigma t h.length
  c h := (fxCenter S t tg h : ℝ) / 2 ^ 64
  s h := idealLeafSigma (slotDiag f g) n (stepSlot n h.length)
  c0 h := idealCenter f g F G tg h

end Data

/-! ### Constants of the evaluation (`composition.tex`) -/

/-- The weight allowance `e = 2^-49.93` of the certified Theorem-4 evaluation (`ℓ = −log(1−e)`
bounds the log span of the weights; the unit weights of `adaptiveData` satisfy it for every
`e ∈ [0, 1)`). -/
noncomputable def scalarE : ℝ := (2 : ℝ) ^ (-(4993 : ℝ) / 100)

/-- `t_min = 2^64/V₊`, the smallest stored standard deviation (`Spec.isigmaBounds`). -/
noncomputable def tMin (deg : Degree) : ℝ := (2 : ℝ) ^ 64 / ((isigmaBounds deg).2 : ℝ)

/-- `t_max = 2^64/V₋`. -/
noncomputable def tMax (deg : Degree) : ℝ := (2 : ℝ) ^ 64 / ((isigmaBounds deg).1 : ℝ)

/-- `v_* = (1−δ)V₋/2^64`: lower bound of the ideal reciprocal standard deviations. -/
noncomputable def vStar (n : ℕ) (deg : Degree) : ℝ :=
  (1 - sigmaCanonBound n) * ((isigmaBounds deg).1 : ℝ) / 2 ^ 64

/-- `v_max = (1+δ)V₊/2^64`: upper bound of the ideal reciprocal standard deviations (`≤ 4/5`). -/
noncomputable def vMax (n : ℕ) (deg : Degree) : ℝ :=
  (1 + sigmaCanonBound n) * ((isigmaBounds deg).2 : ℝ) / 2 ^ 64

/-- Bound on the standardized center displacement on supported prefixes,
`√(b + (20/t_min)² A)` with the printed `b, A` (`composition.tex`). -/
noncomputable def dispBound (n : ℕ) (deg : Degree) : ℝ :=
  Real.sqrt (bTable n + (20 / tMin deg) ^ 2 * aTable n)

/-- The degree of a key of size `n`. -/
def degOf (n : ℕ) : Degree := Storage.degreeOf (KeyDomain.logn n)

/-- Mass omitted beyond the forty shifted offsets for every allowed center and reciprocal standard deviation. -/
def OmittedAtMost (η w T : ℝ) : Prop := ∀ (I : ℤ) (v c : ℝ), w ≤ v → v ≤ 4/5 →
  (I:ℝ)-η ≤ c → c ≤ I+1+η → 1 - ∑ z ∈ offsets, discreteGaussian c v (I+z) ≤ T

/-- Standard deviation, center, tail and weight conditions used at supported Falcon prefixes.
The witnesses in integer units control the omitted mass for the ideal and tilted Gaussians. -/
structure AdaptiveGeometry (n : ℕ) (k : Consts) : Prop where
  gamma_gt : 1 < k.γ
  eps_ge : 2 * sigmaCanonBound n + sigmaCanonBound n ^ 2 ≤ k.ε
  width_ok : (5 / 4 : ℝ) ^ 2 * (1 + max 1 (k.γ - 1) * k.ε) ≤ tMin (degOf n) ^ 2
  ell_ge : -Real.log (1 - scalarE) ≤ k.ℓ
  b_ge : bTable n ≤ k.b
  A_ge : aTable n ≤ k.A
  D_pos : 0 < k.D
  tau_nonneg : 0 ≤ k.τ
  tau_lt : k.τ < 1
  K_ge : Real.exp (k.γ * k.ℓ) / (1 - k.τ) ≤ k.K
  eta : ∃ η w : ℝ, 0 ≤ η ∧ η < 1 / 2 ∧
    tMax (degOf n) * dispBound n (degOf n) ≤ η ∧
    max 1 (k.γ - 1) * (1 + k.ε) / k.D * (tMax (degOf n) * dispBound n (degOf n)) ≤ η ∧
    w ≤ ((isigmaBounds (degOf n)).1 : ℝ) / 2 ^ 64 * Real.sqrt k.D ∧ OmittedAtMost η w k.τ

/-! ### Densities -/

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- The degree of the record is the key's. -/
theorem degOf_eq (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) :
    degOf n = Storage.degreeOf t.logn := by
  rw [hS.logn_eq]; rfl

/-! ### Standard-deviation facts at a step (helpers) -/

theorem tn_eq (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) : t.n = n := by
  unfold Storage.ExpandedKey.n
  rw [hS.logn_eq]
  rcases hS.key.deg with rfl | rfl
  · show 2 ^ Nat.log2 512 = 512
    rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]
  · show 2 ^ Nat.log2 1024 = 1024
    rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log2_two_pow]

theorem stepSlot_lt' (n i : ℕ) (hn : 2 ≤ n) (hi : i < 2 * n) : stepSlot n i < n := by
  unfold stepSlot stepPos
  split_ifs <;> simp only [] <;> omega

theorem step_sigma (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (i : ℕ)
    (hi : i < 2 * n) :
    (127 : ℝ) / 100 ≤ storedSigma t i ∧
    |storedSigma t i - idealLeafSigma (slotDiag f g) n (stepSlot n i)| ≤
      sigmaCanonBound n * idealLeafSigma (slotDiag f g) n (stepSlot n i) ∧
    tMin (degOf n) ≤ storedSigma t i := by
  have htn := tn_eq hS
  have hn2 : 2 ≤ n := by rcases hS.key.deg with rfl | rfl <;> norm_num
  have hsl := stepSlot_lt' n i hn2 hi
  have hG := hS.guarantee
  unfold storedSigma
  rw [htn]
  refine ⟨(hG.sigma_range _ hsl).1, hG.sigma_canon _ hsl, ?_⟩
  have hin := hG.in_range
  have hb := Math.StreamWalk.inRange_leaf t hin (stepSlot n i) (by rw [htn]; exact hsl)
  rw [← degOf_eq hS] at hb
  have hlo : (0 : ℝ) < ((isigmaBounds (degOf n)).1 : ℝ) := by
    unfold degOf; cases Storage.degreeOf (KeyDomain.logn n) <;> norm_num [isigmaBounds]
  have hV : ((isigmaBounds (degOf n)).1 : ℝ) ≤ (t.leaves.getD (stepSlot n i) 0 : ℝ) := by
    exact_mod_cast hb.1
  have hV2 : (t.leaves.getD (stepSlot n i) 0 : ℝ) ≤ ((isigmaBounds (degOf n)).2 : ℝ) := by
    exact_mod_cast hb.2
  unfold tMin
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) hV2

theorem sigmaCanonBound_nonneg (n : ℕ) : 0 ≤ sigmaCanonBound n := by
  unfold sigmaCanonBound; split_ifs <;> positivity

/-! ### Helpers -/

theorem k_sum_S (S : Tables) (t : Storage.ExpandedKey) {n : ℕ} (f g F G : Poly n) (tg : Target)
    (p : List ℤ) (Φ : ℤ → ℝ) :
    ∑ z ∈ (adaptiveData S t f g F G tg).S p, Φ z = ∑ x ∈ offsets, Φ (baseInt S t tg p + x) := by
  show ∑ z ∈ offsets.image (fun x => baseInt S t tg p + x), Φ z = _
  rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]

theorem k_sigma (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (i : ℕ)
    (hi : i < 2 * n) : ∃ V : ℝ, storedSigma t i = 2 ^ 64 / V ∧
      ((isigmaBounds (degOf n)).1 : ℝ) ≤ V ∧ V ≤ ((isigmaBounds (degOf n)).2 : ℝ) ∧
      (0 : ℝ) < ((isigmaBounds (degOf n)).1 : ℝ) := by
  have htn := tn_eq hS
  have hn2 : 2 ≤ n := by rcases hS.key.deg with rfl | rfl <;> norm_num
  have hsl := stepSlot_lt' n i hn2 hi
  have hb := Math.StreamWalk.inRange_leaf t hS.guarantee.in_range (stepSlot n i) (by rw [htn]; exact hsl)
  rw [← degOf_eq hS] at hb
  refine ⟨(t.leaves.getD (stepSlot n i) 0 : ℝ), by unfold storedSigma; rw [htn],
    by exact_mod_cast hb.1, by exact_mod_cast hb.2, ?_⟩
  unfold degOf; cases Storage.degreeOf (KeyDomain.logn n) <;> norm_num [isigmaBounds]

theorem k_sigma_le (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (i : ℕ)
    (hi : i < 2 * n) : 0 < storedSigma t i ∧ storedSigma t i ≤ tMax (degOf n) ∧
      ((isigmaBounds (degOf n)).1 : ℝ) / 2 ^ 64 ≤ 1 / storedSigma t i := by
  obtain ⟨V, hV, h1, -, h0⟩ := k_sigma hS i hi
  have hVp : 0 < V := lt_of_lt_of_le h0 h1
  rw [hV]
  refine ⟨by positivity, div_le_div_of_nonneg_left (by positivity) h0 h1, ?_⟩
  rw [one_div_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem k_wcb_small (n : ℕ) : sigmaCanonBound n ≤ 1 / 1024 := by
  unfold sigmaCanonBound
  have h10 : (2 : ℝ) ^ (-(10 : ℝ)) = 1 / 1024 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  split_ifs
  · rw [← h10]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  · rw [← h10]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

theorem k_floor_div (C : ℤ) :
    ((C / 2 ^ 64 : ℤ) : ℝ) ≤ (C : ℝ) / 2 ^ 64 ∧ (C : ℝ) / 2 ^ 64 < ((C / 2 ^ 64 : ℤ) : ℝ) + 1 := by
  have h := Int.ediv_mul_add_emod C (2 ^ 64)
  have h1 := Int.emod_nonneg C (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
  have h2 := Int.emod_lt_of_pos C (by norm_num : (0 : ℤ) < 2 ^ 64)
  have hc : (C : ℝ) = ((C / 2 ^ 64 : ℤ) : ℝ) * 2 ^ 64 + ((C % 2 ^ 64 : ℤ) : ℝ) := by
    have := congrArg (fun v : ℤ => (v : ℝ)) h; push_cast at this ⊢; linarith
  have r1 : (0 : ℝ) ≤ ((C % 2 ^ 64 : ℤ) : ℝ) := by exact_mod_cast h1
  have r2 : ((C % 2 ^ 64 : ℤ) : ℝ) < 2 ^ 64 := by exact_mod_cast h2
  rw [hc]
  constructor
  · rw [le_div_iff₀ (by positivity)]; exact le_add_of_nonneg_right r1
  · rw [div_lt_iff₀ (by positivity), add_mul, one_mul]; exact (add_lt_add_iff_left _).2 r2

theorem k_getD_take (p : List ℤ) (i j : ℕ) (hj : j < i) : (p.take i).getD j 0 = p.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]

theorem k_center_prefix {α : Type} (A : Arith α) (L n : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target)
    (p : List ℤ) (i : ℕ) (hi : i < 2 * n) :
    ((walk A n tg (fun j => (p.take i).getD j 0)).centers n).getD i A.zero =
      ((walk A n tg (fun j => p.getD j 0)).centers n).getD i A.zero := by
  unfold WalkOut.centers
  have hd : A.zero = (⟨0, 0, A.zero⟩ : Visit α).center := rfl
  rw [hd, List.getD_map, List.getD_map,
    Math.Walk.walk_center_prefix A L n hn tg _ _ i hi (fun j hj => k_getD_take p i j hj)]

theorem k_n_pow (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) :
    ∃ L, n = 2 ^ (L + 1) := by
  rcases hS.key.deg with rfl | rfl
  · exact ⟨8, by norm_num⟩
  · exact ⟨9, by norm_num⟩

theorem k_terms (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (p : List ℤ) (i : ℕ) (hi : i < 2 * n) (hip : i ≤ p.length) :
    (adaptiveData S t f g F G tg).Δ (p.take i) ^ 2 =
        (((cFx S t tg (fun j => p.getD j 0)).getD i 0 : ℝ) / 2 ^ 64 -
          (cIdeal (Math.Walk.idealTreeOf f g F G) n tg (fun j => p.getD j 0)).getD i 0) ^ 2 /
          storedSigma t i ^ 2 ∧
      (adaptiveData S t f g F G tg).x (p.take i) (p.getD i 0) =
        stdResidual S t tg (fun j => p.getD j 0) i := by
  obtain ⟨L, hn⟩ := k_n_pow hS
  have htn := tn_eq hS
  have hlen : (p.take i).length = i := by simp [List.length_take]; omega
  have hfx : fxCenter S t tg (p.take i) = (cFx S t tg (fun j => p.getD j 0)).getD i 0 := by
    unfold fxCenter cFx
    rw [hlen]
    exact k_center_prefix (fxArith S t) L t.n (by rw [htn]; exact hn) tg p i (by rw [htn]; exact hi)
  have hid : idealCenter f g F G tg (p.take i) =
      (cIdeal (Math.Walk.idealTreeOf f g F G) n tg (fun j => p.getD j 0)).getD i 0 := by
    unfold idealCenter cIdeal
    rw [hlen]
    exact k_center_prefix (idealArith (Math.Walk.idealTreeOf f g F G) n) L n hn tg p i hi
  constructor
  · show (((fxCenter S t tg (p.take i) : ℝ) / 2 ^ 64 - idealCenter f g F G tg (p.take i)) /
      storedSigma t (p.take i).length) ^ 2 = _
    rw [hfx, hid, hlen, div_pow]
  · show ((p.getD i 0 : ℝ) - (fxCenter S t tg (p.take i) : ℝ) / 2 ^ 64) /
      storedSigma t (p.take i).length = _
    unfold stdResidual
    rw [hfx, hlen]

theorem k_supp_append (X : PrefixData) (hh : List ℤ) (z : ℤ) (hsupp : Supported X.supp [] hh)
    (hz : z ∈ X.S hh) : Supported X.supp [] (hh ++ [z]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  simp only [List.nil_append] at hsupp ⊢
  by_cases hil : i < hh.length
  · rw [List.getElem_append_left hil, List.take_append_of_le_length hil.le]
    simpa using hsupp i hil
  · have hi' : i = hh.length := by omega
    subst hi'
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
      List.take_left']
    exact hz

theorem k_extend (S : Tables) (t : Storage.ExpandedKey) {n : ℕ} (f g F G : Poly n) (tg : Target)
    (p : List ℤ) (hsupp : Supported (adaptiveData S t f g F G tg).supp [] p) :
    ∀ m, ∃ q : List ℤ, q.take p.length = p ∧ q.length = p.length + m ∧
      Supported (adaptiveData S t f g F G tg).supp [] q := by
  intro m
  induction m with
  | zero => exact ⟨p, List.take_length, by simp, hsupp⟩
  | succ m ih =>
    obtain ⟨q, hq1, hq2, hq3⟩ := ih
    refine ⟨q ++ [baseInt S t tg q + 0], ?_, by simp [hq2]; omega, k_supp_append _ _ _ hq3 ?_⟩
    · rw [List.take_append_of_le_length (by omega), hq1]
    · show baseInt S t tg q + 0 ∈ offsets.image (fun x => baseInt S t tg q + x)
      exact Finset.mem_image_of_mem _ (by simp [offsets])

theorem k_x_bound (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (q : List ℤ) (hqs : Supported (adaptiveData S t f g F G tg).supp [] q) (i : ℕ) (hi : i < q.length)
    (hin : i < 2 * n) :
    (adaptiveData S t f g F G tg).x (q.take i) (q.getD i 0) ^ 2 ≤ (20 / tMin (degOf n)) ^ 2 := by
  have hlen : (q.take i).length = i := by simp [List.length_take]; omega
  have hm := hqs i hi
  simp only [List.nil_append] at hm
  have hm' : q[i] ∈ offsets.image (fun x => baseInt S t tg (q.take i) + x) := hm
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hm'
  have hg : q.getD i 0 = q[i] := by rw [List.getD_eq_getElem]
  obtain ⟨hf1, hf2⟩ := k_floor_div (fxCenter S t tg (q.take i))
  obtain ⟨h1, -, ht⟩ := step_sigma hS i hin
  have hσ : 0 < storedSigma t i := by linarith
  have htm : 0 < tMin (degOf n) := by
    unfold tMin; unfold degOf
    cases Storage.degreeOf (KeyDomain.logn n) <;> norm_num [isigmaBounds]
  simp only [offsets, Finset.mem_Icc] at hx
  have hz : |((q.getD i 0 : ℤ) : ℝ) - (fxCenter S t tg (q.take i) : ℝ) / 2 ^ 64| ≤ 20 := by
    rw [hg, ← hxe]
    have hb : (baseInt S t tg (q.take i) : ℝ) = ((fxCenter S t tg (q.take i) / 2 ^ 64 : ℤ) : ℝ) := rfl
    have e1 : (-19 : ℝ) ≤ x := by exact_mod_cast hx.1
    have e2 : (x : ℝ) ≤ 20 := by exact_mod_cast hx.2
    push_cast
    rw [abs_le]; constructor <;> linarith
  have hxv : |(adaptiveData S t f g F G tg).x (q.take i) (q.getD i 0)| ≤ 20 / tMin (degOf n) := by
    show |(((q.getD i 0 : ℤ) : ℝ) - (fxCenter S t tg (q.take i) : ℝ) / 2 ^ 64) /
      storedSigma t (q.take i).length| ≤ _
    rw [hlen, abs_div, abs_of_pos hσ]
    calc _ ≤ 20 / storedSigma t i := div_le_div_of_nonneg_right hz hσ.le
      _ ≤ 20 / tMin (degOf n) := div_le_div_of_nonneg_left (by norm_num) htm ht
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hxv 2

/-! ### End of helpers -/

/-- `seqDens` only reads the kernels at prefixes shorter than `|pre| + m`. -/
theorem seqDens_congr (k k' : List ℤ → ℤ → ℝ) :
    ∀ (m : ℕ) (pre p : List ℤ), (∀ hh : List ℤ, hh.length < pre.length + m → k hh = k' hh) →
      seqDens k m pre p = seqDens k' m pre p
  | 0, _, p, _ => by cases p <;> rfl
  | m + 1, pre, p, hk => by
    cases p with
    | nil => rfl
    | cons z zs =>
      rw [seqDens_succ_cons, seqDens_succ_cons, hk pre (by omega),
        seqDens_congr k k' m (pre ++ [z]) zs (fun hh hl => hk hh (by simp at hl; omega))]

/-! ### Theorem `thm:adaptive-moment`'s hypotheses -/

/-- Hypothesis `hs` of Theorem `thm:adaptive-moment`: the ideal standard deviations are positive. -/
theorem adaptive_s_pos (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (p : List ℤ) (hp : p.length < 2 * n) : 0 < (adaptiveData S t f g F G tg).s p := by
  obtain ⟨h1, h2, -⟩ := step_sigma hS p.length hp
  have hδ := sigmaCanonBound_nonneg n
  show 0 < idealLeafSigma (slotDiag f g) n (stepSlot n p.length)
  by_contra hc
  push Not at hc
  have h3 := (abs_le.1 h2).2
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hδ hc]

/-- `|R_i − 1| ≤ 2δ + δ²` from Theorem `thm:admission`'s canonical standard-deviation error (`Guarantee.sigma_canon`). -/
theorem adaptive_R0 (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (p : List ℤ) (hp : p.length < 2 * n) :
    |(adaptiveData S t f g F G tg).R p - 1| ≤ 2 * sigmaCanonBound n + sigmaCanonBound n ^ 2 := by
  have hs := adaptive_s_pos hS tg p hp
  obtain ⟨-, h2, -⟩ := step_sigma hS p.length hp
  have hδ := sigmaCanonBound_nonneg n
  show |storedSigma t p.length ^ 2 / idealLeafSigma (slotDiag f g) n (stepSlot n p.length) ^ 2 - 1| ≤ _
  have hs' : 0 < idealLeafSigma (slotDiag f g) n (stepSlot n p.length) := hs
  set σ := storedSigma t p.length
  set w := idealLeafSigma (slotDiag f g) n (stepSlot n p.length)
  have hu : |σ / w - 1| ≤ sigmaCanonBound n := by
    rw [div_sub_one hs'.ne', abs_div, abs_of_pos hs', div_le_iff₀ hs']; exact h2
  have e : σ ^ 2 / w ^ 2 - 1 = (σ / w - 1) * (σ / w - 1 + 2) := by field_simp; ring
  rw [e, abs_mul]
  have h3 : |σ / w - 1 + 2| ≤ sigmaCanonBound n + 2 :=
    (abs_add_le _ _).trans (by rw [abs_two]; linarith)
  calc |σ / w - 1| * |σ / w - 1 + 2| ≤ sigmaCanonBound n * (sigmaCanonBound n + 2) :=
        mul_le_mul hu h3 (abs_nonneg _) hδ
    _ = 2 * sigmaCanonBound n + sigmaCanonBound n ^ 2 := by ring

/-- Hypothesis `hR` of Theorem `thm:adaptive-moment`: `|R − 1| ≤ ε`. -/
theorem adaptive_R (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (k : Consts) (hk : AdaptiveGeometry n k) (p : List ℤ) (hp : p.length < 2 * n) :
    |(adaptiveData S t f g F G tg).R p - 1| ≤ k.ε :=
  (adaptive_R0 hS tg p hp).trans hk.eps_ge

/-- The pathwise center bound from Theorem `thm:online-majorant` (`center_error_every_history`) in Theorem `thm:adaptive-moment`'s
coordinates: `W ≤ b + Σ a_i x_i²` on every path, `Σ a_i ≤ A`, chosen before the target. -/
theorem adaptive_W (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) :
    ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i ∈ Finset.range (2 * n), a i ≤ aTable n ∧
      ∀ (tg : Target) (p : List ℤ), p.length = 2 * n →
        (adaptiveData S t f g F G tg).W p ≤ bTable n + (adaptiveData S t f g F G tg).quad a p := by
  obtain ⟨b, a, -, ha, hb, hA, hT3⟩ := CenterError.center_error_every_history hS
  refine ⟨a, ha, hA, fun tg p hp => ?_⟩
  have h3 := hT3 tg (fun j => p.getD j 0)
  have hW : (adaptiveData S t f g F G tg).W p =
      CenterError.centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg (fun j => p.getD j 0) := by
    unfold PrefixData.W CenterError.centerDisp
    rw [hp]
    exact Finset.sum_congr rfl fun i hi =>
      (k_terms hS tg p i (Finset.mem_range.1 hi) (by have := Finset.mem_range.1 hi; omega)).1
  have hQ : (adaptiveData S t f g F G tg).quad a p = ∑ i ∈ Finset.range (2 * n),
      a i * stdResidual S t tg (fun j => p.getD j 0) i ^ 2 := by
    unfold PrefixData.quad
    rw [hp]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(k_terms hS tg p i (Finset.mem_range.1 hi) (by have := Finset.mem_range.1 hi; omega)).2]
  rw [hW, hQ]
  linarith

/-- On a supported prefix the standardized displacement is at most `√(b + (20/t_min)² A)`
(extend by a supported continuation; `|x_i| ≤ 20/t_min` on supported paths). -/
theorem adaptive_disp (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (p : List ℤ) (hp : p.length < 2 * n) (hsupp : Supported (adaptiveData S t f g F G tg).supp [] p) :
    |(adaptiveData S t f g F G tg).Δ p| ≤ dispBound n (degOf n) := by
  obtain ⟨a, ha, hA, hW⟩ := adaptive_W hS
  obtain ⟨q, hqp, hql, hqs⟩ := k_extend S t f g F G tg p hsupp (2 * n - p.length)
  have hql' : q.length = 2 * n := by omega
  have hWq := hW tg q hql'
  have hterm : (adaptiveData S t f g F G tg).Δ p ^ 2 ≤ (adaptiveData S t f g F G tg).W q := by
    unfold PrefixData.W
    have e : (adaptiveData S t f g F G tg).Δ p ^ 2 =
        (adaptiveData S t f g F G tg).Δ (q.take p.length) ^ 2 := by rw [hqp]
    rw [e]
    exact Finset.single_le_sum (f := fun i => (adaptiveData S t f g F G tg).Δ (q.take i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
  have hq : (adaptiveData S t f g F G tg).quad a q ≤ (20 / tMin (degOf n)) ^ 2 * aTable n := by
    unfold PrefixData.quad
    rw [hql']
    calc ∑ i ∈ Finset.range (2 * n), a i * (adaptiveData S t f g F G tg).x (q.take i) (q.getD i 0) ^ 2
        ≤ ∑ i ∈ Finset.range (2 * n), a i * (20 / tMin (degOf n)) ^ 2 :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (k_x_bound hS tg q hqs i (by have := Finset.mem_range.1 hi; omega)
              (Finset.mem_range.1 hi)) (ha i)
      _ = (∑ i ∈ Finset.range (2 * n), a i) * (20 / tMin (degOf n)) ^ 2 := by rw [Finset.sum_mul]
      _ ≤ aTable n * (20 / tMin (degOf n)) ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
      _ = _ := mul_comm _ _
  have hsq : (adaptiveData S t f g F G tg).Δ p ^ 2 ≤ bTable n + (20 / tMin (degOf n)) ^ 2 * aTable n := by
    linarith
  unfold dispBound
  exact Real.abs_le_sqrt hsq

/-- Hypothesis `hsigma` of Theorem `thm:adaptive-moment`: standard deviations of the interpolated Gaussians are at least `5/4`. -/
theorem adaptive_sigma (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (k : Consts) (hk : AdaptiveGeometry n k) (p : List ℤ) (hp : p.length < 2 * n) (v : ℝ)
    (hv0 : 0 ≤ v) (hv : v ≤ k.γ) :
    5 / 4 ≤ (adaptiveData S t f g F G tg).t p /
      Real.sqrt (mixD ((adaptiveData S t f g F G tg).t p) ((adaptiveData S t f g F G tg).s p) v) := by
  have hR := adaptive_R hS tg k hk p hp
  obtain ⟨hm1, hm2⟩ := mixD_bounds ((adaptiveData S t f g F G tg).t p) ((adaptiveData S t f g F G tg).s p)
    v k.γ k.ε hR hv0 hv
  obtain ⟨h1, -, ht⟩ := step_sigma hS p.length hp
  have hD := hk.D_pos
  unfold Consts.D at hD
  have hpos : 0 < mixD ((adaptiveData S t f g F G tg).t p) ((adaptiveData S t f g F G tg).s p) v := by
    linarith
  have hw := hk.width_ok
  have htm : 0 ≤ tMin (degOf n) := by unfold tMin; positivity
  have htt : (adaptiveData S t f g F G tg).t p = storedSigma t p.length := rfl
  rw [htt] at hm1 hm2 hpos ⊢
  have hsq2 : tMin (degOf n) ^ 2 ≤ storedSigma t p.length ^ 2 := pow_le_pow_left₀ htm ht 2
  have hle : mixD (storedSigma t p.length) ((adaptiveData S t f g F G tg).s p) v ≤
      (4 / 5 * storedSigma t p.length) ^ 2 := by nlinarith
  have hsq : Real.sqrt (mixD (storedSigma t p.length) ((adaptiveData S t f g F G tg).s p) v) ≤
      4 / 5 * storedSigma t p.length :=
    (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by linarith))
  rw [le_div_iff₀ (Real.sqrt_pos.2 hpos)]
  linarith

/-! ### Helpers -/

/-- `G_{t,c}(⌊c⌋ + x) = G_{t, frac c}(x)` for a Q64 center `c` (translation invariance). -/
theorem k5_gauss_shift (c : ℤ) (v : ℝ) (x : ℤ) :
    discreteGaussian ((c : ℝ) / 2 ^ 64) v (c / 2 ^ 64 + x) =
      discreteGaussian (((c % 2 ^ 64).toNat : ℝ) / H) v x := by
  have hc : (c : ℝ) / 2 ^ 64 = ((c % 2 ^ 64).toNat : ℝ) / H + ((c / 2 ^ 64 : ℤ) : ℝ) := by
    have h := Int.ediv_mul_add_emod c (2 ^ 64)
    have h1 := Int.emod_nonneg c (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
    have e1 : (((c % 2 ^ 64).toNat : ℕ) : ℝ) = ((c % 2 ^ 64 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have hH : ((H : ℕ) : ℝ) = 2 ^ 64 := by norm_num [H]
    rw [e1, hH]
    have h2 : ((c / 2 ^ 64 : ℤ) : ℝ) * 2 ^ 64 + ((c % 2 ^ 64 : ℤ) : ℝ) = (c : ℝ) := by
      exact_mod_cast h
    rw [← h2]
    field_simp
    ring
  rw [hc, add_comm (c / 2 ^ 64) x, discreteGaussian_translate]

/-! ### End of helpers -/

/-- At a supported prefix the leaf base is
`I = ⌊c^fx/2^64⌋` (the support is `I + offsets`), the fixed-point center lies in `[I, I+1)`, the
ideal center in `[I − η, I + 1 + η]` for every `η ≥ t_max √(b + (20/t_min)² A)`, and the ideal
reciprocal standard deviation in `[v_*, v_max] ⊆ (0, 4/5]` with `v_* = (1−δ)V₋/2^64`, `v_max = (1+δ)V₊/2^64`
(from `Guarantee.sigma_canon` and `InRange`). -/
theorem adaptive_leaf_geometry (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (η : ℝ) (hη : tMax (degOf n) * dispBound n (degOf n) ≤ η)
    (p : List ℤ) (hp : p.length < 2 * n) (hsupp : Supported (adaptiveData S t f g F G tg).supp [] p) :
    (adaptiveData S t f g F G tg).S p = offsets.image (fun x => baseInt S t tg p + x) ∧
    (baseInt S t tg p : ℝ) ≤ (adaptiveData S t f g F G tg).c p ∧
    (adaptiveData S t f g F G tg).c p < baseInt S t tg p + 1 ∧
    (baseInt S t tg p : ℝ) - η ≤ (adaptiveData S t f g F G tg).c0 p ∧
    (adaptiveData S t f g F G tg).c0 p ≤ baseInt S t tg p + 1 + η ∧
    0 < vStar n (degOf n) ∧ vStar n (degOf n) ≤ 1 / (adaptiveData S t f g F G tg).s p ∧
    1 / (adaptiveData S t f g F G tg).s p ≤ vMax n (degOf n) ∧ vMax n (degOf n) ≤ 4 / 5 := by
  set X := adaptiveData S t f g F G tg
  have hdisp := adaptive_disp hS tg p hp hsupp
  obtain ⟨σpos, σle, hlo⟩ := k_sigma_le hS p.length hp
  obtain ⟨V, hV, hV1, hV2, hlo0⟩ := k_sigma hS p.length hp
  obtain ⟨-, h2, -⟩ := step_sigma hS p.length hp
  have hspos := adaptive_s_pos hS tg p hp
  have hδ0 := sigmaCanonBound_nonneg n
  have hδ1 := k_wcb_small n
  have htt : X.t p = storedSigma t p.length := rfl
  have hss : X.s p = idealLeafSigma (slotDiag f g) n (stepSlot n p.length) := rfl
  obtain ⟨hf1, hf2⟩ := k_floor_div (fxCenter S t tg p)
  have hcI : X.c p = (fxCenter S t tg p : ℝ) / 2 ^ 64 := rfl
  have hbI : (baseInt S t tg p : ℝ) = ((fxCenter S t tg p / 2 ^ 64 : ℤ) : ℝ) := rfl
  have hcc : |X.c p - X.c0 p| ≤ η := by
    have e : X.c p - X.c0 p = X.Δ p * X.t p := by
      unfold PrefixData.Δ; rw [htt]; field_simp
    rw [e, abs_mul, htt, abs_of_pos σpos]
    calc |X.Δ p| * storedSigma t p.length ≤ dispBound n (degOf n) * tMax (degOf n) :=
          mul_le_mul hdisp σle σpos.le (le_trans (abs_nonneg _) hdisp)
      _ = _ := mul_comm _ _
      _ ≤ η := hη
  have hab := abs_le.1 hcc
  have hVp : 0 < V := lt_of_lt_of_le hlo0 hV1
  have hw := abs_le.1 h2
  rw [← hss] at hw
  rw [hV] at hw
  have hsig : storedSigma t p.length = 2 ^ 64 / V := hV
  refine ⟨rfl, by rw [hbI]; linarith, by rw [hbI]; linarith, by rw [hbI]; linarith,
    by rw [hbI]; linarith, ?_, ?_, ?_, ?_⟩
  · unfold vStar; apply div_pos (mul_pos (by linarith) hlo0) (by positivity)
  · -- s (1 - δ) ≤ σ̃ = 2^64 / V
    have hA : X.s p * (1 - sigmaCanonBound n) ≤ 2 ^ 64 / V := by linarith
    unfold vStar
    rw [div_le_iff₀ (by positivity), one_div, ← div_eq_inv_mul, le_div_iff₀ hspos]
    have hB : X.s p * (1 - sigmaCanonBound n) * V ≤ 2 ^ 64 := by
      have := mul_le_mul_of_nonneg_right hA hVp.le
      rwa [div_mul_cancel₀ _ hVp.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left hV1 (mul_nonneg hspos.le (by linarith : (0:ℝ) ≤ 1 - sigmaCanonBound n))]
  · -- 2^64 / V ≤ (1 + δ) s
    have hA : 2 ^ 64 / V ≤ X.s p * (1 + sigmaCanonBound n) := by linarith
    unfold vMax
    rw [one_div, inv_eq_one_div, div_le_div_iff₀ hspos (by positivity), one_mul]
    have hB : 2 ^ 64 ≤ X.s p * (1 + sigmaCanonBound n) * V := by
      have := mul_le_mul_of_nonneg_right hA hVp.le
      rwa [div_mul_cancel₀ _ hVp.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left hV2 (mul_nonneg hspos.le (by linarith : (0:ℝ) ≤ 1 + sigmaCanonBound n))]
  · unfold vMax
    generalize degOf n = dg
    have h1 : (1 + sigmaCanonBound n) ≤ 1 + 1 / 1024 := by linarith
    cases dg
    · rw [div_le_iff₀ (by positivity)]
      calc (1 + sigmaCanonBound n) * ((isigmaBounds .n512).2 : ℝ)
          ≤ (1 + 1 / 1024) * ((isigmaBounds .n512).2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ 4 / 5 * 2 ^ 64 := by norm_num [isigmaBounds]
    · rw [div_le_iff₀ (by positivity)]
      calc (1 + sigmaCanonBound n) * ((isigmaBounds .n1024).2 : ℝ)
          ≤ (1 + 1 / 1024) * ((isigmaBounds .n1024).2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ 4 / 5 * 2 ^ 64 := by norm_num [isigmaBounds]

/-- Hypothesis `htilt` of Theorem `thm:adaptive-moment` (from the omitted-mass field of `AdaptiveGeometry` and
`mixCenter_displacement`):
`G_{i,v}(S_i) ≥ 1 − τ` for `0 ≤ v ≤ γ`. -/
theorem adaptive_tilt (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (k : Consts) (hk : AdaptiveGeometry n k) (p : List ℤ) (hp : p.length < 2 * n)
    (hsupp : Supported (adaptiveData S t f g F G tg).supp [] p) (v : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ k.γ) :
    1 - k.τ ≤ ∑ z ∈ (adaptiveData S t f g F G tg).S p, (adaptiveData S t f g F G tg).mixGauss p v z := by
  obtain ⟨η, v₁, _, _, hη, hηF, hv₁D, hmass⟩ := hk.eta
  obtain ⟨-, hcl, hcu, -, -, -, -, -, -⟩ := adaptive_leaf_geometry hS tg η hη p hp hsupp
  have hR := adaptive_R hS tg k hk p hp
  have hD := hk.D_pos
  unfold Consts.D at hD hηF
  have hdisp := adaptive_disp hS tg p hp hsupp
  obtain ⟨σpos, σle, hlo⟩ := k_sigma_le hS p.length hp
  set X := adaptiveData S t f g F G tg
  have htt : X.t p = storedSigma t p.length := rfl
  have hmc := mixCenter_displacement (X.c p) (X.c0 p) (X.t p) (X.s p) v k.γ k.ε hR hv0 hv hD
  have hε0 : 0 ≤ k.ε := le_trans (by have := sigmaCanonBound_nonneg n; positivity) hk.eps_ge
  have hF0 : 0 ≤ max 1 (k.γ - 1) * (1 + k.ε) / (1 - max 1 (k.γ - 1) * k.ε) := by
    apply div_nonneg _ hD.le
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by linarith)
  have hcc : |X.c p - X.c0 p| ≤ tMax (degOf n) * dispBound n (degOf n) := by
    have e : X.c p - X.c0 p = X.Δ p * X.t p := by
      unfold PrefixData.Δ; rw [htt]; field_simp
    rw [e, abs_mul, htt, abs_of_pos σpos, mul_comm]
    exact mul_le_mul σle hdisp (abs_nonneg _) (le_trans σpos.le σle)
  have hcv : |mixCenter (X.c p) (X.c0 p) (X.t p) (X.s p) v - X.c p| ≤ η :=
    hmc.trans ((mul_le_mul_of_nonneg_left hcc hF0).trans hηF)
  have hm1 := (mixD_bounds (X.t p) (X.s p) v k.γ k.ε hR hv0 hv).1
  have hmpos : 0 < mixD (X.t p) (X.s p) v := by linarith
  have hw := adaptive_sigma hS tg k hk p hp v hv0 hv
  have hsq : 0 < Real.sqrt (mixD (X.t p) (X.s p) v) := Real.sqrt_pos.2 hmpos
  have htp : 0 < X.t p := by rw [htt]; exact σpos
  have hv_le : mixIsigma (X.t p) (X.s p) v ≤ 4 / 5 := by
    unfold mixIsigma
    rw [le_div_iff₀ hsq] at hw
    rw [div_le_iff₀ htp]; linarith
  have hv_ge : v₁ ≤ mixIsigma (X.t p) (X.s p) v := by
    unfold mixIsigma
    have h1 : Real.sqrt k.D ≤ Real.sqrt (mixD (X.t p) (X.s p) v) :=
      Real.sqrt_le_sqrt (by unfold Consts.D; linarith)
    have h2 : ((isigmaBounds (degOf n)).1 : ℝ) / 2 ^ 64 * Real.sqrt k.D ≤
        1 / X.t p * Real.sqrt (mixD (X.t p) (X.s p) v) := by
      rw [htt]
      exact mul_le_mul hlo h1 (Real.sqrt_nonneg _) (by positivity)
    calc v₁ ≤ _ := hv₁D
      _ ≤ _ := h2
      _ = _ := by ring
  have hom := hmass (baseInt S t tg p) (mixIsigma (X.t p) (X.s p) v)
    (mixCenter (X.c p) (X.c0 p) (X.t p) (X.s p) v) hv_ge hv_le
    (by have := (abs_le.1 hcv).1; linarith) (by have := (abs_le.1 hcv).2; linarith)
  rw [k_sum_S]
  show 1 - k.τ ≤ ∑ x ∈ offsets, discreteGaussian (mixCenter (X.c p) (X.c0 p) (X.t p) (X.s p) v)
    (mixIsigma (X.t p) (X.s p) v) (baseInt S t tg p + x)
  linarith

/-- `P`'s path density is Theorem `thm:adaptive-moment`'s `seqDens` of the ideal Gaussian kernel. -/
theorem distP_dens (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target) :
    dens (distP f g F G tg) = seqDens (adaptiveData S t f g F G tg).pKernel (2 * n) [] := by
  funext p
  unfold distP
  rw [seqDist_toReal]
  refine seqDens_congr _ _ _ _ _ fun hh hl => ?_
  funext z
  have hs := adaptive_s_pos hS tg hh (by simpa using hl)
  simp only [walkKernel, pLeaf]
  have hs' : idealLeafSigma (slotDiag f g) n (stepSlot n hh.length) ≠ 0 := hs.ne'
  rw [gaussPMF_dens _ _ (one_div_ne_zero hs')]
  rfl

/-! ### Helpers -/

theorem k4_summable_of_finite {ι : Type} (Q P : PMF ι) (hQ : Q.support.Finite) {α : ℝ}
    (hα : 0 < α) : Summable (fun i => dens Q i ^ α * dens P i ^ (1 - α)) := by
  refine summable_of_ne_finset_zero (s := hQ.toFinset) fun i hi => ?_
  have : Q i = 0 := by
    rw [Set.Finite.mem_toFinset] at hi
    exact (PMF.apply_eq_zero_iff Q i).2 hi
  simp [dens, this, Real.zero_rpow hα.ne']

theorem k4_seqDist_finite {α : Type} (κ : Kernel α) (hκ : ∀ h, (κ h).support.Finite) :
    ∀ (m : ℕ) (pre : List α), (seqDist κ m pre).support.Finite
  | 0, pre => by
    simp only [seqDist, PMF.support_pure]
    exact Set.finite_singleton _
  | m + 1, pre => by
    simp only [seqDist]
    rw [PMF.support_bind]
    refine (hκ pre).biUnion fun z _ => ?_
    rw [PMF.support_map]
    exact (k4_seqDist_finite κ hκ m (pre ++ [z])).image _

theorem k4_seqDist_support_mono {α : Type} (κ κ' : Kernel α) :
    ∀ (m : ℕ) (pre : List α),
      (∀ h : List α, h.length < pre.length + m → (κ h).support ⊆ (κ' h).support) →
      (seqDist κ m pre).support ⊆ (seqDist κ' m pre).support
  | 0, pre, _ => by
    intro p hp
    rw [PMF.mem_support_iff, seqDist_zero_apply] at hp ⊢
    exact hp
  | m + 1, pre, hk => by
    intro p hp
    cases p with
    | nil => exact absurd (seqDist_nil κ m pre) ((PMF.mem_support_iff _ _).1 hp)
    | cons z zs =>
      rw [PMF.mem_support_iff, seqDist_apply] at hp ⊢
      have h1 : κ pre z ≠ 0 := left_ne_zero_of_mul hp
      have h2 : seqDist κ m (pre ++ [z]) zs ≠ 0 := right_ne_zero_of_mul hp
      have h1' : κ' pre z ≠ 0 :=
        (PMF.mem_support_iff _ _).1 (hk pre (by omega) ((PMF.mem_support_iff _ _).2 h1))
      have h2' := k4_seqDist_support_mono κ κ' m (pre ++ [z])
        (fun h hl => hk h (by simp at hl; omega)) ((PMF.mem_support_iff _ _).2 h2)
      exact mul_ne_zero h1' ((PMF.mem_support_iff _ _).1 h2')

theorem k4_gaussPMF_support (c v : ℝ) (hv : v ≠ 0) (z : ℤ) : z ∈ (gaussPMF c v).support := by
  rw [← dens_ne_zero_iff, gaussPMF_dens c v hv]
  exact (discreteGaussian_pos hv z).ne'

end FalconQ64.Math.CandidateDist
