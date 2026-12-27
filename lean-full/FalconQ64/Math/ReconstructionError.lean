/-
A separate bound for the sampled coordinates alone. Keep the exact
2n·127²/q² functional norm until after the Gaussian tail estimate.
This concerns |z| ≥ 18433. It does not bound the larger union with
|X| ≥ 6145 used in the integer-output coupling.
-/
import FalconQ64.Math.FullTransferRegular

set_option autoImplicit false

namespace FalconQ64.Math.ReconstructionError

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Spec.Output (degreeN)
open FalconQ64.Spec.DirectSigner (NoReconException directGamma AttemptCtx saltLen)
open FalconQ64.Math.CandidateDist (degOf degOf_512 degOf_1024 distP tn_eq)
open FalconQ64.Math.GateEvents (signTargetOf signTargetOf_tg targetOf)
open FalconQ64.Math.GateNumbers (sigmaSig_range sigmaSig_bounds sHi cPlusHi cPlus_le one_le_cPlus)
open FalconQ64.Math.IntegerReference (zFunctionalNorm cA_irregular_subset cA_sq_u0 cA_sq_u1
  cA_prob_iUnion)
open FalconQ64.Math.IdealDensity (mgfFactor)
open FalconQ64.Math.FullLeaf (betaN)
open FalconQ64.Math.FullRegular

variable {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- Exponents are rounded down throughout. -/
noncomputable def idealExponent (n : ℕ) : ℝ :=
  if n = 512 then 8157239/100 else 3950495/100

private noncomputable def treeExponent (n : ℕ) : ℝ :=
  if n = 512 then 8155645/100 else 3948120/100

noncomputable def exponent (n : ℕ) : ℝ :=
  if n = 512 then 81526 else 39470

private noncomputable def height (n : ℕ) : ℝ :=
  (36865/2 : ℝ)^2 / (2 * sigmaSig n ^ 2 * zFunctionalNorm n)

private noncomputable def scale (d : Degree) : ℝ := if d = .n512 then 11 else 12

private theorem height_lower (d : Degree) :
    (idealExponent (degreeN d) + scale d) * Real.log 2 + 1/1024 ≤ height (degreeN d) := by
  have hs := (sigmaSig_bounds d).2
  have hs0 : 0 < sigmaSig (degreeN d) := lt_of_lt_of_le (by norm_num) (sigmaSig_range d).1
  have hr : 0 < zFunctionalNorm (degreeN d) := by cases d <;> norm_num [zFunctionalNorm, degreeN]
  have low : (36865/2 : ℝ)^2 / (2 * (sHi d : ℝ)^2 * zFunctionalNorm (degreeN d)) ≤
      height (degreeN d) := by
    unfold height
    gcongr
  refine le_trans ?_ low
  cases d <;> norm_num [idealExponent, scale, degreeN, sHi, zFunctionalNorm] <;>
    linarith only [Real.log_two_lt_d9]

private theorem tail_number (d : Degree) :
    let n := degreeN d
    (n : ℝ) * (4 * mgfFactor n * Real.exp (-height n)) ≤ (2 : ℝ)^(-idealExponent n) := by
  intro n
  have hs : 4 * (n : ℝ) = Real.exp (scale d * Real.log 2) := by
    rw [mul_comm _ (Real.log 2), ← Real.rpow_def_of_pos (by norm_num)]
    cases d <;> norm_num [n, degreeN, scale]
  have hm : mgfFactor n ≤ Real.exp (1/1024) :=
    (cPlus_le d).trans ((by norm_num [cPlusHi] : (cPlusHi : ℝ) ≤ 1/1024 + 1).trans
      (Real.add_one_le_exp _))
  calc
    _ = 4 * n * mgfFactor n * Real.exp (-height n) := by ring
    _ ≤ Real.exp (scale d * Real.log 2) * Real.exp (1/1024) * Real.exp (-height n) := by
      rw [← hs]
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
      unfold n
      linarith only [height_lower d]

theorem ideal_coordinate_le (hkey : KeyCond n f g F G) (c : Fin n → Fin 12289) :
    prob (distP f g F G (targetOf f F c)) {zs | ¬ NoReconException n zs} ≤
      (2 : ℝ)^(-idealExponent n) := by
  obtain ⟨d, rfl⟩ : ∃ d, degreeN d = n := by
    rcases hkey.deg with rfl | rfl
    · exact ⟨.n512, rfl⟩
    · exact ⟨.n1024, rfl⟩
  let n := degreeN d
  have hs : 0 < sigmaSig n := lt_of_lt_of_le (by norm_num) (sigmaSig_range d).1
  have hm : 0 ≤ mgfFactor n := zero_le_one.trans (one_le_cPlus n)
  have ht (u : IdealGeometry.Vec2 n) (hu : 0 < IdealGeometry.sq2 u)
      (hur : IdealGeometry.sq2 u ≤ zFunctionalNorm n) :
      prob (distP f g F G (targetOf f F c))
        {zs | (36865/2 : ℝ) ≤ |IdealGeometry.dot2 u
          (IdealDensity.xOf f g F G (targetOf f F c) zs)|} ≤
      2 * mgfFactor n * Real.exp (-height n) := by
    refine (IdealDensity.distP_tail hkey (targetOf f F c) u hu _ (by norm_num)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hur (by positivity))
  simp only [NoReconException, not_forall, not_and_or, not_lt]
  refine (TargetCoset.a6_prob_mono _ (cA_irregular_subset hkey c)).trans
    ((cA_prob_iUnion _ _).trans ?_)
  calc
    _ ≤ ∑ _ : Fin n, 4 * mgfFactor n * Real.exp (-height n) := by
      apply Finset.sum_le_sum
      intro i _
      refine (TargetCoset.a6_prob_union _ _ _).trans ?_
      have h0 := ht _ (cA_sq_u0 hkey i).1 (cA_sq_u0 hkey i).2
      have h1 := ht _ (cA_sq_u1 hkey i).1 (cA_sq_u1 hkey i).2
      linarith only [h0,h1]
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact tail_number d

theorem transfer_limit (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    FullRetry.eventLimit n ((2 : ℝ)^(-idealExponent n)) ≤ (2 : ℝ)^(-exponent n) := by
  refine FullRetry.eventLimit_le n hn (lam := idealExponent n) (a := treeExponent n)
    (by positivity) le_rfl ?_ ?_ <;>
    rcases hn with rfl | rfl <;>
    norm_num [treeExponent, idealExponent, exponent, degOf_512, degOf_1024, directGamma, betaN]

/-- Both feature-specific samplers, with the same ideal integer path law. -/
theorem target_limit_of_comparison {v : Variant} (hQ : PathComparison v n S t)
    (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (law v S t (signTargetOf t salt c).tg) {zs | ¬ NoReconException t.n zs} ≤
      (2 : ℝ)^(-exponent n) := by
  let tg := (signTargetOf t salt c).tg
  refine (FullRetry.eventLimit_of_comparisons n (hQ tg)
    (FullTransfer.candidate_V_P hS tg) _ ?_).trans (transfer_limit n hS.key.deg)
  unfold tg
  rw [signTargetOf_tg hS salt c, tn_eq hS]
  exact ideal_coordinate_le hS.key c

theorem target_limit (v : Variant)
    (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (law v S t (signTargetOf t salt c).tg) {zs | ¬ NoReconException t.n zs} ≤
      (2 : ℝ)^(-exponent n) :=
  target_limit_of_comparison (v := v) (law_V v hS) hS salt c

/-- Exact number of bytes used by a candidate, with a fixed salt. -/
theorem stream_limit_of_comparison {v : Variant} (hQ : PathComparison v n S t)
    (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (streamDist (bytes v t.n))
      {z | ¬ regular v S t (signTargetOf t salt c) z} ≤ (2 : ℝ)^(-exponent n) :=
  (sampler_stream_irregular_eq v hS salt c 0).trans_le (target_limit_of_comparison hQ hS salt c)

theorem stream_limit (v : Variant)
    (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (streamDist (bytes v t.n))
      {z | ¬ regular v S t (signTargetOf t salt c) z} ≤ (2 : ℝ)^(-exponent n) :=
  stream_limit_of_comparison (v := v) (law_V v hS) hS salt c

/-- Fresh salt and sampler bytes. The target may depend on that salt. -/
theorem attempt_limit_of_comparison {v : Variant} (hQ : PathComparison v n S t)
    (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (ctx : AttemptCtx)
    (htarget : ∀ salt st, ctx salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c) :
    prob (streamDist (saltLen + bytes v t.n)) {z | AttemptIrregular v S t ctx z} ≤
      (2 : ℝ)^(-exponent n) :=
  attempt_irregular_of_stream v S ctx 0 htarget (by positivity)
    (fun salt c => stream_limit_of_comparison hQ hS salt c)

theorem attempt_limit (v : Variant)
    (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (ctx : AttemptCtx)
    (htarget : ∀ salt st, ctx salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c) :
    prob (streamDist (saltLen + bytes v t.n)) {z | AttemptIrregular v S t ctx z} ≤
      (2 : ℝ)^(-exponent n) :=
  attempt_limit_of_comparison (v := v) (law_V v hS) hS ctx htarget

end FalconQ64.Math.ReconstructionError
