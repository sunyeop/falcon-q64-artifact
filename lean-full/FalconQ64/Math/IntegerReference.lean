/-
Appendix F.1 of the full paper b4413e1. The ideal candidate uses all
integer histories. The two thresholds are |zᵢ| < 18433 and |Xⱼ| < 6145.
The local `X` is the negative of the paper's candidate.
These thresholds ensure that the range check succeeds and that modular reconstruction
and the integer reference agree. The proof of the quantitative comparison
charges the union of the two exceptional events.

Items.
* (a) `distP_bad_le`: `P_c(bad) ≤ ε_n` for every key and every target `c`. Route: the sequential
  MGF of linear functionals of `X` under `distP` (`IdealDensity.distP_mgf`,
  tails `distP_tail`, `distP_coord_tail`; prefactor `mgfFactor n = ((1+δ_θ)/(1−δ_θ))^{2n}`), then a
  union bound over the `4n` coordinate events (`distP_bad_le_expr`, `epsExpr` below
  `2^-980.63` or `2^-948.64`) and the numbers (`epsExpr_le`, `FullGaussian.exception_rounding`). The `z` coordinates are
  linear in `X` (`IdealGeometry.sigPointR_inverse`), each functional of squared norm
  `≤ 2n·127²/q²` (`zFunctionalNorm`), `|b| ≤ 1/2`.
* (b) `rangeFails_false_of_good`: on EVERY history of length `2n` outside `bad`, the traversal's
  integer-part check never fails, supported or not. Route: `IdealGeometry.residual_bound` (`|z_j − c⁰_j| ≤ ‖X‖σ_j/s`, worst case
  ≤ 3400 on |X_j| ≤ 6144), |z_j| ≤ 18432 and the all-history center majorant.
  Appendix F.1 gives √W < 2^-21 via sqrtW_step_of_good and sqrtW_of_good.
* (c) `attP_attInt_tv`: the implemented and the integer output maps under `P` are within `ε_n`.
  `attInt` is the integer reference attempt; on a request that is not a signing target of the key
  (not of the form `signTargetOf t salt c`) it is defined as the implemented attempt, so
  `hatt` of `integer_reference_coupling` holds for every request.
-/
import FalconQ64.Math.TargetCoset
import FalconQ64.Math.ForgeryBound
import FalconQ64.Math.IdealDensity
import FalconQ64.Math.FullExceptionBounds

set_option autoImplicit false

namespace FalconQ64.Math.IntegerReference

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly KeyCond Matching)
open FalconQ64.Spec.Output (CandidateOutcome integerOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap rangeFails)
open FalconQ64.Math.GateEvents FalconQ64.Math.CandidateDist FalconQ64.Math.Theorem5
open FalconQ64.Math.ForgeryBound

variable {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-! ### (a) The bad event under `P` -/

/-! ### Helpers -/

/-- Finite union bound for `prob` over `Fin m` (from `a6_prob_union` by `Finset` induction). -/
theorem cA_prob_iUnion {α : Type} (μ : PMF α) {m : ℕ} (A : Fin m → Set α) :
    prob μ (⋃ k, A k) ≤ ∑ k, prob μ (A k) := by
  classical
  have key : ∀ s : Finset (Fin m), prob μ (⋃ k ∈ s, A k) ≤ ∑ k ∈ s, prob μ (A k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      refine le_of_eq (TargetCoset.a6_prob_null μ _ ?_)
      intro a ha; simp at ha
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (TargetCoset.a6_prob_union μ _ _).trans (by linarith)
  have h := key Finset.univ
  simpa using h

/-- Row `k` of the negacyclic matrix of `b`: `(a ⋆ b)_k = Σ_i a_i · row_k(i)`. -/
noncomputable def cA_row {m : ℕ} (b : Fin m → ℝ) (k i : Fin m) : ℝ :=
  ∑ j : Fin m, if i.val + j.val = k.val then b j else if i.val + j.val = k.val + m then -b j else 0

theorem cA_negMul_eq {m : ℕ} (a b : Fin m → ℝ) (k : Fin m) :
    KeyDomain.negMul a b k = ∑ i : Fin m, a i * cA_row b k i := by
  unfold KeyDomain.negMul cA_row
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
  split_ifs <;> ring

/-- The column hit by row `k` at position `i` (`k − i` or `k + m − i`). -/
def cA_tau {m : ℕ} (k i : Fin m) : Fin m :=
  if h : i.val ≤ k.val then ⟨k.val - i.val, by omega⟩ else ⟨k.val + m - i.val, by omega⟩

theorem cA_row_eq {m : ℕ} (b : Fin m → ℝ) (k i : Fin m) :
    cA_row b k i = if i.val ≤ k.val then b (cA_tau k i) else -b (cA_tau k i) := by
  unfold cA_row
  rw [Finset.sum_eq_single (cA_tau k i)]
  · by_cases hik : i.val ≤ k.val
    · have e : (cA_tau k i).val = k.val - i.val := by simp [cA_tau, hik]
      rw [ite_eq_left (by omega), ite_eq_left hik]
    · have e : (cA_tau k i).val = k.val + m - i.val := by simp [cA_tau, hik]
      have hk := k.isLt
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right hik]
  · intro j _ hj
    have hj' : j.val ≠ (cA_tau k i).val := fun h => hj (Fin.ext h)
    have hjl := j.isLt
    have hil := i.isLt
    by_cases hik : i.val ≤ k.val
    · have e : (cA_tau k i).val = k.val - i.val := by simp [cA_tau, hik]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · have e : (cA_tau k i).val = k.val + m - i.val := by simp [cA_tau, hik]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cA_tau_injective {m : ℕ} (k : Fin m) : Function.Injective (cA_tau k) := by
  intro i i' h
  have hv := congrArg Fin.val h
  have hk := k.isLt
  have hi := i.isLt
  have hi' := i'.isLt
  apply Fin.ext
  by_cases h1 : i.val ≤ k.val <;> by_cases h2 : i'.val ≤ k.val <;>
    simp [cA_tau, h1, h2] at hv <;> omega

/-- A negacyclic row is a signed permutation of the coefficients: `Σ_i row_k(i)² = ‖b‖²`. -/
theorem cA_row_sq {m : ℕ} (b : Fin m → ℝ) (k : Fin m) :
    ∑ i, cA_row b k i ^ 2 = ∑ j, b j ^ 2 := by
  have hb : Function.Bijective (cA_tau k) := Finite.injective_iff_bijective.1 (cA_tau_injective k)
  calc ∑ i, cA_row b k i ^ 2 = ∑ i, b (cA_tau k i) ^ 2 := by
        apply Finset.sum_congr rfl; intro i _; rw [cA_row_eq]; split_ifs <;> ring
    _ = ∑ j, b j ^ 2 := Fintype.sum_bijective _ hb _ _ (fun i => rfl)

/-- The functional `X ↦ z_k − a0_k/q` (first block). -/
noncomputable def cA_u0 {m : ℕ} (F G : Poly m) (k : Fin m) : IdealGeometry.Vec2 m :=
  (fun i => -cA_row (IdealGeometry.polyR F) k i / 12289, fun i => -cA_row (IdealGeometry.polyR G) k i / 12289)

/-- The functional `X ↦ z_{n+k} − a1_k/q` (second block). -/
noncomputable def cA_u1 {m : ℕ} (f g : Poly m) (k : Fin m) : IdealGeometry.Vec2 m :=
  (fun i => cA_row (IdealGeometry.polyR f) k i / 12289, fun i => cA_row (IdealGeometry.polyR g) k i / 12289)

theorem cA_dot_u0 {m : ℕ} (F G : Poly m) (k : Fin m) (X : IdealGeometry.Vec2 m) :
    IdealGeometry.dot2 (cA_u0 F G k) X =
      -(KeyDomain.negMul X.1 (IdealGeometry.polyR F) + KeyDomain.negMul X.2 (IdealGeometry.polyR G)) k /
        12289 := by
  unfold IdealGeometry.dot2 cA_u0
  rw [Pi.add_apply, cA_negMul_eq, cA_negMul_eq, neg_div, add_div, neg_add, Finset.sum_div,
    Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)

theorem cA_dot_u1 {m : ℕ} (f g : Poly m) (k : Fin m) (X : IdealGeometry.Vec2 m) :
    IdealGeometry.dot2 (cA_u1 f g k) X =
      (KeyDomain.negMul X.1 (IdealGeometry.polyR f) + KeyDomain.negMul X.2 (IdealGeometry.polyR g)) k /
        12289 := by
  unfold IdealGeometry.dot2 cA_u1
  rw [Pi.add_apply, cA_negMul_eq, cA_negMul_eq, add_div, Finset.sum_div, Finset.sum_div]
  congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)

theorem cA_sq2_pair {m : ℕ} (a b : Fin m → ℝ) (k : Fin m) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    IdealGeometry.sq2 ((fun i => σ * cA_row a k i / 12289, fun i => σ * cA_row b k i / 12289) :
        IdealGeometry.Vec2 m) = ((∑ j, a j ^ 2) + ∑ j, b j ^ 2) / 12289 ^ 2 := by
  unfold IdealGeometry.sq2 IdealGeometry.dot2
  rw [← cA_row_sq a k, ← cA_row_sq b k, add_div, Finset.sum_div, Finset.sum_div]
  congr 1 <;> (apply Finset.sum_congr rfl; intro i _; field_simp; simp [hσ])

/-- The key polynomials do not vanish together (NTRU equation at index 0). -/
theorem cA_pair_pos {m : ℕ} {f g F G : Poly m} (hK : KeyCond m f g F G) (a b : Poly m)
    (hab : (a = F ∧ b = G) ∨ (a = f ∧ b = g)) :
    0 < (∑ j, (IdealGeometry.polyR a j) ^ 2) + ∑ j, (IdealGeometry.polyR b j) ^ 2 := by
  have hm : 0 < m := by rcases hK.deg with h | h <;> omega
  by_contra hneg
  have h0 : (∑ j, (IdealGeometry.polyR a j) ^ 2) + ∑ j, (IdealGeometry.polyR b j) ^ 2 = 0 :=
    le_antisymm (not_lt.1 hneg) (by positivity)
  have ha : ∀ j, a j = 0 := by
    intro j
    have h1 : (IdealGeometry.polyR a j) ^ 2 ≤ ∑ j, (IdealGeometry.polyR a j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (IdealGeometry.polyR a j) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ j, (IdealGeometry.polyR b j) ^ 2 := by positivity
    have h3 : (IdealGeometry.polyR a j) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have : (a j : ℝ) = 0 := by simpa [IdealGeometry.polyR] using h3
    exact_mod_cast this
  have hb : ∀ j, b j = 0 := by
    intro j
    have h1 : (IdealGeometry.polyR b j) ^ 2 ≤ ∑ j, (IdealGeometry.polyR b j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (IdealGeometry.polyR b j) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ j, (IdealGeometry.polyR a j) ^ 2 := by positivity
    have h3 : (IdealGeometry.polyR b j) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have : (b j : ℝ) = 0 := by simpa [IdealGeometry.polyR] using h3
    exact_mod_cast this
  have hn := congrFun hK.ntru ⟨0, hm⟩
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [KeyDomain.negMul, KeyDomain.qConst, KeyDomain.q, ha, hb] at hn
  · simp [KeyDomain.negMul, KeyDomain.qConst, KeyDomain.q, ha, hb] at hn

theorem cA_sq_u0 {m : ℕ} {f g F G : Poly m} (hK : KeyCond m f g F G) (k : Fin m) :
    0 < IdealGeometry.sq2 (cA_u0 F G k) ∧ IdealGeometry.sq2 (cA_u0 F G k) ≤ zFunctionalNorm m := by
  have e : cA_u0 F G k = ((fun i => (-1) * cA_row (IdealGeometry.polyR F) k i / 12289,
      fun i => (-1) * cA_row (IdealGeometry.polyR G) k i / 12289) : IdealGeometry.Vec2 m) := by
    unfold cA_u0; congr 1 <;> (funext i; ring)
  rw [e, cA_sq2_pair _ _ k (-1) (by norm_num)]
  have hpos := cA_pair_pos hK F G (Or.inl ⟨rfl, rfl⟩)
  refine ⟨by positivity, ?_⟩
  have hF : ∀ j, (IdealGeometry.polyR F j) ^ 2 ≤ 127 ^ 2 := by
    intro j
    have h := hK.F_small j
    have h' : |(F j : ℝ)| ≤ 127 := by exact_mod_cast h
    have := sq_abs (F j : ℝ)
    unfold IdealGeometry.polyR; nlinarith [abs_nonneg (F j : ℝ)]
  have hG : ∀ j, (IdealGeometry.polyR G j) ^ 2 ≤ 127 ^ 2 := by
    intro j
    have h := hK.G_small j
    have h' : |(G j : ℝ)| ≤ 127 := by exact_mod_cast h
    have := sq_abs (G j : ℝ)
    unfold IdealGeometry.polyR; nlinarith [abs_nonneg (G j : ℝ)]
  have s1 : (∑ j, (IdealGeometry.polyR F j) ^ 2) ≤ m * 127 ^ 2 := by
    calc _ ≤ ∑ _j : Fin m, (127 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => hF j
      _ = m * 127 ^ 2 := by simp
  have s2 : (∑ j, (IdealGeometry.polyR G j) ^ 2) ≤ m * 127 ^ 2 := by
    calc _ ≤ ∑ _j : Fin m, (127 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => hG j
      _ = m * 127 ^ 2 := by simp
  unfold zFunctionalNorm
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  linarith

theorem cA_sq_u1 {m : ℕ} {f g F G : Poly m} (hK : KeyCond m f g F G) (k : Fin m) :
    0 < IdealGeometry.sq2 (cA_u1 f g k) ∧ IdealGeometry.sq2 (cA_u1 f g k) ≤ zFunctionalNorm m := by
  have e : cA_u1 f g k = ((fun i => 1 * cA_row (IdealGeometry.polyR f) k i / 12289,
      fun i => 1 * cA_row (IdealGeometry.polyR g) k i / 12289) : IdealGeometry.Vec2 m) := by
    unfold cA_u1; congr 1 <;> (funext i; ring)
  rw [e, cA_sq2_pair _ _ k 1 (by norm_num)]
  have hpos := cA_pair_pos hK f g (Or.inr ⟨rfl, rfl⟩)
  refine ⟨by positivity, ?_⟩
  have hn := hK.norm_le
  simp only [KeyDomain.Sstar, KeyDomain.sqNorm] at hn
  have hn' : (∑ j, (IdealGeometry.polyR f j) ^ 2) + ∑ j, (IdealGeometry.polyR g j) ^ 2 ≤ 16822 := by
    unfold IdealGeometry.polyR; exact_mod_cast hn
  have hm : (512 : ℝ) ≤ m := by rcases hK.deg with h | h <;> subst h <;> norm_num
  unfold zFunctionalNorm
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  nlinarith

theorem cA_getD_ofFn {m : ℕ} (v : Fin m → ℤ) (k : Fin m) : (List.ofFn v).getD k.val 0 = v k := by
  simp

/-- The traversal residues of `targetOf` are `a0Of`, `a1Of` (coefficient form). -/
theorem cA_target_a {m : ℕ} (f F : Poly m) (c : Fin m → Fin 12289) :
    (fun i : Fin m => (targetOf f F c).a0 i.val) = a0Of F c ∧
      (fun i : Fin m => (targetOf f F c).a1 i.val) = a1Of f c := by
  constructor <;> funext i <;> exact cA_getD_ofFn _ i

/-- `xOf` at a signing target is the integer signature point (`sigPointR_eq_signaturePoint`; the
divisions are exact by `exact_div_core`). -/
theorem cA_xOf_eq {m : ℕ} {f g F G : Poly m} (hK : KeyCond m f g F G) (c : Fin m → Fin 12289)
    (zs : List ℤ) (k : Fin m) :
    (IdealDensity.xOf f g F G (targetOf f F c) zs).1 k =
        ((Spec.Output.signaturePoint f g F G (a0Of F c) (a1Of f c) (histVec m zs).1
          (histVec m zs).2).1 k : ℝ) ∧
      (IdealDensity.xOf f g F G (targetOf f F c) zs).2 k =
        ((Spec.Output.signaturePoint f g F G (a0Of F c) (a1Of f c) (histVec m zs).1
          (histVec m zs).2).2 k : ℝ) := by
  obtain ⟨hA0, hA1⟩ := cA_target_a f F c
  have hd := Output.Aux.exact_div_core m f g F G hK.ntru (cPoly c) (a0Of F c) (a1Of f c)
    (TargetCoset.a6_a0_cong F c) (TargetCoset.a6_a1_cong f c)
  have h := IdealGeometry.sigPointR_eq_signaturePoint (f := f) (g := g) (F := F) (G := G)
    (targetOf f F c) zs (by rw [hA0, hA1]; exact hd.1) (by rw [hA0, hA1]; exact hd.2)
  rw [hA0, hA1] at h
  unfold IdealDensity.xOf IdealDensity.histFn
  rw [h]
  exact ⟨rfl, rfl⟩

theorem cA_cent_le {m : ℕ} (f F : Poly m) (c : Fin m → Fin 12289) (k : Fin m) :
    |((targetOf f F c).a0 k.val : ℝ)| ≤ 6144 ∧ |((targetOf f F c).a1 k.val : ℝ)| ≤ 6144 := by
  obtain ⟨hA0, hA1⟩ := cA_target_a f F c
  have e0 : (targetOf f F c).a0 k.val = a0Of F c k := congrFun hA0 k
  have e1 : (targetOf f F c).a1 k.val = a1Of f c k := congrFun hA1 k
  have b0 := TargetCoset.a6_cent_bound (-KeyDomain.negMul (cPoly c) F k)
  have b1 := TargetCoset.a6_cent_bound (KeyDomain.negMul (cPoly c) f k)
  rw [e0, e1]
  unfold a0Of a1Of
  exact ⟨abs_le.2 ⟨by exact_mod_cast b0.1, by exact_mod_cast b0.2⟩,
    abs_le.2 ⟨by exact_mod_cast b1.1, by exact_mod_cast b1.2⟩⟩

theorem cA_irregular_subset {m : ℕ} {f g F G : Poly m} (hK : KeyCond m f g F G)
    (c : Fin m → Fin 12289) :
    {zs | ∃ k, 18433 ≤ |(histVec m zs).1 k| ∨ 18433 ≤ |(histVec m zs).2 k|} ⊆ ⋃ k : Fin m,
      ({zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 (cA_u0 F G k)
          (IdealDensity.xOf f g F G (targetOf f F c) zs)|} ∪
        {zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 (cA_u1 f g k)
          (IdealDensity.xOf f g F G (targetOf f F c) zs)|}) := by
  intro zs hzs
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
  rcases hzs with ⟨k, hk | hk⟩
  · refine ⟨k, Or.inl ?_⟩
    have hinv := (IdealGeometry.sigPointR_inverse hK (targetOf f F c) (IdealDensity.histFn zs) k).1
    have hc := (cA_cent_le f F c k).1
    rw [cA_dot_u0]
    change _ ≤ |-(KeyDomain.negMul (IdealDensity.xOf f g F G (targetOf f F c) zs).1 (IdealGeometry.polyR F) +
      KeyDomain.negMul (IdealDensity.xOf f g F G (targetOf f F c) zs).2 (IdealGeometry.polyR G)) k / 12289|
    unfold IdealDensity.xOf
    rw [← hinv]
    have hz : (18433 : ℝ) ≤ |((histVec m zs).1 k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast hk
    have hz' : ((histVec m zs).1 k : ℝ) = (IdealDensity.histFn zs (coordStep m k) : ℝ) := rfl
    rw [hz'] at hz
    have ha : |((targetOf f F c).a0 k.val : ℝ) / 12289| ≤ 6144 / 12289 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12289)]
      exact div_le_div_of_nonneg_right hc (by norm_num)
    have := abs_sub_abs_le_abs_sub (IdealDensity.histFn zs (coordStep m k) : ℝ)
      ((targetOf f F c).a0 k.val / 12289)
    linarith
  · refine ⟨k, Or.inr ?_⟩
    have hinv := (IdealGeometry.sigPointR_inverse hK (targetOf f F c) (IdealDensity.histFn zs) k).2
    have hc := (cA_cent_le f F c k).2
    rw [cA_dot_u1]
    unfold IdealDensity.xOf
    rw [← hinv]
    have hz : (18433 : ℝ) ≤ |((histVec m zs).2 k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast hk
    have hz' : ((histVec m zs).2 k : ℝ) = (IdealDensity.histFn zs (coordStep m (m + k.val)) : ℝ) := rfl
    rw [hz'] at hz
    have ha : |((targetOf f F c).a1 k.val : ℝ) / 12289| ≤ 6144 / 12289 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12289)]
      exact div_le_div_of_nonneg_right hc (by norm_num)
    have := abs_sub_abs_le_abs_sub (IdealDensity.histFn zs (coordStep m (m + k.val)) : ℝ)
      ((targetOf f F c).a1 k.val / 12289)
    linarith

/-- `bad` is covered by the `4n` coordinate events (`|b| ≤ 1/2`, `18433 − 6144/q ≥ 36865/2`). -/
theorem cA_bad_subset {m : ℕ} {f g F G : Poly m} (hK : KeyCond m f g F G) (c : Fin m → Fin 12289) :
    bad f g F G c ⊆ ⋃ k : Fin m,
      ({zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 (cA_u0 F G k)
          (IdealDensity.xOf f g F G (targetOf f F c) zs)|} ∪
        {zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 (cA_u1 f g k)
          (IdealDensity.xOf f g F G (targetOf f F c) zs)|} ∪
        {zs | (6145 : ℝ) ≤ |(IdealDensity.xOf f g F G (targetOf f F c) zs).1 k|} ∪
        {zs | (6145 : ℝ) ≤ |(IdealDensity.xOf f g F G (targetOf f F c) zs).2 k|}) := by
  intro zs hzs
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
  rcases hzs with hz | ⟨y, hy, hy6⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (cA_irregular_subset hK c hz)
    exact ⟨k, Or.inl (Or.inl hk)⟩
  · unfold xList at hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
      refine ⟨k, Or.inl (Or.inr ?_)⟩
      rw [(cA_xOf_eq hK c zs k).1, ← Int.cast_abs]; exact_mod_cast hy6
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
      refine ⟨k, Or.inr ?_⟩
      rw [(cA_xOf_eq hK c zs k).2, ← Int.cast_abs]; exact_mod_cast hy6

/-! ### End of helpers -/

private theorem cA_tailZ (f g F G : Poly n) (hkey : KeyCond n f g F G)
    (c : Fin n → Fin 12289) (u : IdealGeometry.Vec2 n) (hu : 0 < IdealGeometry.sq2 u)
    (hur : IdealGeometry.sq2 u ≤ zFunctionalNorm n) (hs : 0 < sigmaSig n) :
      prob (distP f g F G (targetOf f F c))
          {zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 u (IdealDensity.xOf f g F G (targetOf f F c) zs)|} ≤
        2 * IdealDensity.mgfFactor n *
          Real.exp (-((36865 / 2 : ℝ) ^ 2) / (2 * sigmaSig n ^ 2 * zFunctionalNorm n)) := by
  have hρ : 0 ≤ IdealDensity.mgfFactor n := zero_le_one.trans (GateNumbers.one_le_cPlus n)
  have hr0 := hu.trans_le hur
  refine (IdealDensity.distP_tail hkey (targetOf f F c) u hu _ (by norm_num)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hur (by positivity))

/-- **Bad event, analytic part** (KeyCond only): `P_c(bad) ≤ epsExpr n σ_sig` at every target `c`
(union bound over `distP_tail`/`distP_coord_tail`, `sigPointR_eq_signaturePoint`,
`sigPointR_inverse`). Bounds proved in FullGaussianException are `2^-980.63` and `2^-948.64`. -/
theorem distP_bad_le_expr (f g F G : Poly n) (hkey : KeyCond n f g F G) (c : Fin n → Fin 12289) :
    prob (distP f g F G (targetOf f F c)) (bad f g F G c) ≤ epsExpr n (sigmaSig n) := by
  have hs : 0 < sigmaSig n := by
    rcases hkey.deg with rfl | rfl
    · exact lt_of_lt_of_le (by norm_num) (GateNumbers.sigmaSig_range .n512).1
    · exact lt_of_lt_of_le (by norm_num) (GateNumbers.sigmaSig_range .n1024).1
  have hρ : 0 ≤ IdealDensity.mgfFactor n := le_trans zero_le_one (GateNumbers.one_le_cPlus n)
  have hr0 : 0 < zFunctionalNorm n := by
    have : (0 : ℝ) < n := by rcases hkey.deg with h | h <;> subst h <;> norm_num
    unfold zFunctionalNorm; positivity
  have hsum : ∀ k : Fin n,
      prob (distP f g F G (targetOf f F c))
        ({zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 (cA_u0 F G k)
            (IdealDensity.xOf f g F G (targetOf f F c) zs)|} ∪
          {zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 (cA_u1 f g k)
            (IdealDensity.xOf f g F G (targetOf f F c) zs)|} ∪
          {zs | (6145 : ℝ) ≤ |(IdealDensity.xOf f g F G (targetOf f F c) zs).1 k|} ∪
          {zs | (6145 : ℝ) ≤ |(IdealDensity.xOf f g F G (targetOf f F c) zs).2 k|}) ≤
        2 * (2 * IdealDensity.mgfFactor n *
            Real.exp (-((36865 / 2 : ℝ) ^ 2) / (2 * sigmaSig n ^ 2 * zFunctionalNorm n))) +
          2 * (2 * IdealDensity.mgfFactor n * Real.exp (-((6145 : ℝ) ^ 2) / (2 * sigmaSig n ^ 2))) := by
    intro k
    have z0 := cA_tailZ f g F G hkey c _ (cA_sq_u0 hkey k).1 (cA_sq_u0 hkey k).2 hs
    have z1 := cA_tailZ f g F G hkey c _ (cA_sq_u1 hkey k).1 (cA_sq_u1 hkey k).2 hs
    have x01 := IdealDensity.distP_coord_tail hkey (targetOf f F c) k 6145 (by norm_num)
    have u1 := TargetCoset.a6_prob_union (distP f g F G (targetOf f F c))
      ({zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 (cA_u0 F G k)
            (IdealDensity.xOf f g F G (targetOf f F c) zs)|} ∪
          {zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 (cA_u1 f g k)
            (IdealDensity.xOf f g F G (targetOf f F c) zs)|} ∪
          {zs | (6145 : ℝ) ≤ |(IdealDensity.xOf f g F G (targetOf f F c) zs).1 k|})
      {zs | (6145 : ℝ) ≤ |(IdealDensity.xOf f g F G (targetOf f F c) zs).2 k|}
    have u2 := TargetCoset.a6_prob_union (distP f g F G (targetOf f F c))
      ({zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 (cA_u0 F G k)
            (IdealDensity.xOf f g F G (targetOf f F c) zs)|} ∪
          {zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 (cA_u1 f g k)
            (IdealDensity.xOf f g F G (targetOf f F c) zs)|})
      {zs | (6145 : ℝ) ≤ |(IdealDensity.xOf f g F G (targetOf f F c) zs).1 k|}
    have u3 := TargetCoset.a6_prob_union (distP f g F G (targetOf f F c))
      {zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 (cA_u0 F G k)
            (IdealDensity.xOf f g F G (targetOf f F c) zs)|}
      {zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 (cA_u1 f g k)
            (IdealDensity.xOf f g F G (targetOf f F c) zs)|}
    linarith [x01.1, x01.2]
  calc prob (distP f g F G (targetOf f F c)) (bad f g F G c)
      ≤ prob (distP f g F G (targetOf f F c)) _ :=
        TargetCoset.a6_prob_mono _ (cA_bad_subset hkey c)
    _ ≤ _ := cA_prob_iUnion _ _
    _ ≤ ∑ _k : Fin n, (2 * (2 * IdealDensity.mgfFactor n *
            Real.exp (-((36865 / 2 : ℝ) ^ 2) / (2 * sigmaSig n ^ 2 * zFunctionalNorm n))) +
          2 * (2 * IdealDensity.mgfFactor n * Real.exp (-((6145 : ℝ) ^ 2) / (2 * sigmaSig n ^ 2)))) :=
        Finset.sum_le_sum fun k _ => hsum k
    _ = epsExpr n (sigmaSig n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold epsExpr; ring

private theorem cA_exp_z_le (n : ℕ) (hs : 0 < sigmaSig n) (hs2 : sigmaSig n ^ 2 < 169 ^ 2)
    (hn0 : (0 : ℝ) < n) (hn1 : (n : ℝ) ≤ 1024) :
    Real.exp (-((36865 / 2 : ℝ) ^ 2) / (2 * sigmaSig n ^ 2 * zFunctionalNorm n)) ≤
    Real.exp (-1900) := by
  have hr0 : 0 < zFunctionalNorm n := by unfold zFunctionalNorm; positivity
  apply Real.exp_le_exp.2
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  unfold zFunctionalNorm
  have h1 : sigmaSig n ^ 2 * (2 * n * 127 ^ 2 / 12289 ^ 2) ≤ 169 ^ 2 * (2 * 1024 * 127 ^ 2 / 12289 ^ 2) := by
    apply mul_le_mul hs2.le _ (by positivity) (by norm_num)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    nlinarith
  nlinarith

/-- **Bad event, numbers**: `epsExpr n σ_sig ≤ ε_n` (`s²r ≤ 169²·2n·127²/q² < 65536`,
`6145²/(2s²) > 650`, then `GateNumbers.eps_union`). -/
theorem epsExpr_le_coarse (n : ℕ) (hn : n = 512 ∨ n = 1024) : epsExpr n (sigmaSig n) ≤ epsTable n := by
  have core : ∀ (d : Spec.Degree), Spec.Output.degreeN d = n →
      epsExpr n (sigmaSig n) ≤ epsTable n := by
    intro d hd
    have hu := GateNumbers.eps_union d
    have hr := GateNumbers.sigmaSig_range d
    rw [hd] at hu hr
    have hs : 0 < sigmaSig n := lt_of_lt_of_le (by norm_num) hr.1
    have hs2 : sigmaSig n ^ 2 < 169 ^ 2 := by nlinarith [hr.2]
    have hn1 : (n : ℝ) ≤ 1024 := by
      rw [← hd]; cases d <;> norm_num [Spec.Output.degreeN]
    have hn0 : (0 : ℝ) < n := by rw [← hd]; cases d <;> norm_num [Spec.Output.degreeN]
    have hρ : 0 ≤ IdealDensity.mgfFactor n := le_trans zero_le_one (GateNumbers.one_le_cPlus n)
    have hr0 : 0 < zFunctionalNorm n := by unfold zFunctionalNorm; positivity
    have eZ := cA_exp_z_le n hs hs2 hn0 hn1
    have eX : Real.exp (-((6145 : ℝ) ^ 2) / (2 * sigmaSig n ^ 2)) ≤ Real.exp (-650) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      nlinarith
    have key : epsExpr n (sigmaSig n) ≤
        4 * (n : ℝ) * (GateNumbers.cPlus n * Real.exp (-1900) + GateNumbers.cPlus n * Real.exp (-650)) := by
      unfold epsExpr
      have e : IdealDensity.mgfFactor n = GateNumbers.cPlus n := rfl
      rw [e] at hρ ⊢
      nlinarith [mul_le_mul_of_nonneg_left eZ hρ, mul_le_mul_of_nonneg_left eX hρ]
    exact key.trans hu
  rcases hn with rfl | rfl
  · exact core .n512 rfl
  · exact core .n1024 rfl

/-- Appendix F.1 uses the bound with the two terms exp(-H) and exp(-25H).
Both reported decimal exponents are strictly stronger than the allowances
used for the adaptive comparison. -/
theorem epsExpr_le (n : ℕ) (hn : n = 512 ∨ n = 1024) : epsExpr n (sigmaSig n) ≤ epsTable n := by
  obtain ⟨_, hu, h₁, h₂⟩ := FullGaussian.exception_rounding n hn
  exact hu.trans (h₁.trans h₂).le

/-- The coordinate exception alone has ideal probability at most `2^-1788` per target. -/
theorem distP_irregular_le (hkey : KeyCond n f g F G) (c : Fin n → Fin 12289) :
    prob (distP f g F G (targetOf f F c))
      {zs | ∃ k, 18433 ≤ |(histVec n zs).1 k| ∨ 18433 ≤ |(histVec n zs).2 k|} ≤
      (2 : ℝ) ^ (-(1788 : ℝ)) := by
  obtain ⟨d, hd⟩ : ∃ d : Spec.Degree, Spec.Output.degreeN d = n := by
    rcases hkey.deg with rfl | rfl
    · exact ⟨.n512, rfl⟩
    · exact ⟨.n1024, rfl⟩
  have hr := GateNumbers.sigmaSig_range d
  have hz := GateNumbers.bridge_tail_z d
  rw [hd] at hr hz
  have hs : 0 < sigmaSig n := lt_of_lt_of_le (by norm_num) hr.1
  have hs2 : sigmaSig n ^ 2 < 169 ^ 2 := by nlinarith [hr.2]
  have hn0 : (0 : ℝ) < n := by rw [← hd]; cases d <;> norm_num [Spec.Output.degreeN]
  have hn1 : (n : ℝ) ≤ 1024 := by rw [← hd]; cases d <;> norm_num [Spec.Output.degreeN]
  have eZ := cA_exp_z_le n hs hs2 hn0 hn1
  have hZ : ∀ u : IdealGeometry.Vec2 n, 0 < IdealGeometry.sq2 u →
      IdealGeometry.sq2 u ≤ zFunctionalNorm n →
      prob (distP f g F G (targetOf f F c))
        {zs | (36865 / 2 : ℝ) ≤ |IdealGeometry.dot2 u
          (IdealDensity.xOf f g F G (targetOf f F c) zs)|} ≤ 2 * (2 : ℝ) ^ (-(1800 : ℝ)) := by
    intro u hu hur
    refine (cA_tailZ f g F G hkey c u hu hur hs).trans ?_
    change 2 * GateNumbers.cPlus n * _ ≤ _
    have hm := mul_le_mul_of_nonneg_left eZ
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans (GateNumbers.one_le_cPlus n)))
    linarith
  calc
    _ ≤ prob (distP f g F G (targetOf f F c)) _ :=
      TargetCoset.a6_prob_mono _ (cA_irregular_subset hkey c)
    _ ≤ _ := cA_prob_iUnion _ _
    _ ≤ ∑ _k : Fin n, 4 * (2 : ℝ) ^ (-(1800 : ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      refine (TargetCoset.a6_prob_union _ _ _).trans ?_
      have h0 := hZ _ (cA_sq_u0 hkey k).1 (cA_sq_u0 hkey k).2
      have h1 := hZ _ (cA_sq_u1 hkey k).1 (cA_sq_u1 hkey k).2
      linarith
    _ ≤ (2 : ℝ) ^ (-(1788 : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpow : (2 : ℝ) ^ (-(1788 : ℝ)) = 4096 * (2 : ℝ) ^ (-(1800 : ℝ)) := by
        rw [show -(1788 : ℝ) = 12 + (-1800) by norm_num, Real.rpow_add (by norm_num)]
        norm_num
      rw [hpow]
      nlinarith [mul_nonneg (sub_nonneg.mpr hn1)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1800 : ℝ)))]

/-- **Bad event**: for every returned key and every target, `P_c(bad) ≤ ε_n = 2^-871 / 2^-870`. -/
theorem distP_bad_le (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (c : Fin n → Fin 12289) :
    prob (distP f g F G (targetOf f F c)) (bad f g F G c) ≤ epsTable n := by
  exact (distP_bad_le_expr f g F G hS.key c).trans (epsExpr_le n hS.key.deg)

/-! ### Helpers for (b) and (c) -/

theorem a6_div_floor (x : ℤ) :
    (((x / 2 ^ 64 : ℤ) : ℝ) ≤ (x : ℝ) / 2 ^ 64) ∧ ((x : ℝ) / 2 ^ 64 < ((x / 2 ^ 64 : ℤ) : ℝ) + 1) := by
  obtain ⟨q, r, hxr, hr0, hr1, hq⟩ : ∃ q r : ℤ, x = 2 ^ 64 * q + r ∧ 0 ≤ r ∧ r < 2 ^ 64 ∧
      x / 2 ^ 64 = q :=
    ⟨x / 2 ^ 64, x % 2 ^ 64, (Int.mul_ediv_add_emod x _).symm, Int.emod_nonneg _ (by norm_num),
      Int.emod_lt_of_pos _ (by norm_num), rfl⟩
  rw [hq]
  have hx : (x : ℝ) = 2 ^ 64 * (q : ℝ) + (r : ℝ) := by rw [hxr]; push_cast; ring
  have h0 : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have h1 : (r : ℝ) < 2 ^ 64 := by exact_mod_cast hr1
  rw [hx]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem a6_range_of_bounds (c0 cf zr : ℝ) (I : ℤ) (hI1 : (I : ℝ) ≤ cf) (hI2 : cf < I + 1)
    (hz : |zr| ≤ 18432) (hR : |zr - c0| ≤ 3400) (hD : |cf - c0| < 1) : intRangeOk I := by
  have a1 := abs_le.1 hz
  have a2 := abs_le.1 hR
  have a3 := abs_lt.1 hD
  have h1 : (-21834 : ℝ) < I := by linarith
  have h2 : (I : ℝ) < 21834 := by linarith
  have h1' : (-21834 : ℤ) < I := by exact_mod_cast h1
  have h2' : I < 21834 := by exact_mod_cast h2
  unfold intRangeOk; omega

theorem a6_sigma_tilde (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (i : ℕ)
    (hi : i < 2 * n) : 1 ≤ storedSigma t i ∧ storedSigma t i ≤ 2 := by
  obtain ⟨V, hV, h1, h2, h0⟩ := k_sigma hS i hi
  have hVp : 0 < V := lt_of_lt_of_le h0 h1
  have hlo : (2 : ℝ) ^ 63 ≤ ((isigmaBounds (degOf n)).1 : ℝ) := by
    cases degOf n <;> norm_num [isigmaBounds]
  have hhi : ((isigmaBounds (degOf n)).2 : ℝ) ≤ 2 ^ 64 := by
    cases degOf n <;> norm_num [isigmaBounds]
  rw [hV]
  constructor
  · rw [le_div_iff₀ hVp]; linarith
  · rw [div_le_iff₀ hVp]; nlinarith

theorem a6_tables_small (n : ℕ) :
    CenterError.bTable n ≤ 1 / 10 ^ 20 ∧ CenterError.aTable n ≤ 1 / 10 ^ 20 := by
  have key : ∀ x : ℝ, x ≤ -67 → (2 : ℝ) ^ x ≤ 1 / 10 ^ 20 := by
    intro x hx
    calc (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (-((67 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = 1 / 2 ^ 67 := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      _ ≤ 1 / 10 ^ 20 := by norm_num
  unfold CenterError.bTable CenterError.aTable
  constructor <;> split_ifs <;> apply key <;> norm_num

theorem a6_getD_ofFn {n : ℕ} (g : Fin n → ℤ) (i : Fin n) : (List.ofFn g).getD i.val 0 = g i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- Every traversal step `i < 2n` reads a coordinate of `histVec`. -/
theorem a6_hist_coord (hn : n = 512 ∨ n = 1024) (zs : List ℤ) (i : ℕ) (hi : i < 2 * n) :
    ∃ k : Fin n, zs.getD i 0 = (histVec n zs).1 k ∨ zs.getD i 0 = (histVec n zs).2 k := by
  obtain ⟨d, rfl, hd1, hd⟩ := Math.Output.pow_of_hn n hn
  have hL : 2 ^ d = 2 ^ (d - 1 + 1) := by congr 1; omega
  have hk : stepCoord (2 ^ d) i < 2 * 2 ^ d :=
    List.mem_range.1 ((Math.Walk.stepCoord_perm (d - 1) (2 ^ d) hL).subset
      (List.mem_map_of_mem (List.mem_range.2 hi)))
  have hck : coordStep (2 ^ d) (stepCoord (2 ^ d) i) = i :=
    Math.Walk.coordStep_stepCoord (d - 1) (2 ^ d) hL i hi
  by_cases hkn : stepCoord (2 ^ d) i < 2 ^ d
  · refine ⟨⟨stepCoord (2 ^ d) i, hkn⟩, Or.inl ?_⟩
    simp only [histVec, hck]
  · refine ⟨⟨stepCoord (2 ^ d) i - 2 ^ d, by omega⟩, Or.inr ?_⟩
    simp only [histVec]
    rw [show 2 ^ d + (stepCoord (2 ^ d) i - 2 ^ d) = stepCoord (2 ^ d) i by omega, hck]

/-- On the good event the real point has energy `≤ 2n·6144²`. -/
theorem a6_sq2_le (hK : KeyCond n f g F G) (c : Fin n → Fin 12289) (zs : List ℤ)
    (hgood : zs ∉ bad f g F G c) :
    IdealGeometry.sq2 (IdealGeometry.sigPointR f g F G (targetOf f F c) (fun i => zs.getD i 0)) ≤
      2 * n * 6144 ^ 2 := by
  have ha0 : (fun i : Fin n => (targetOf f F c).a0 i.val) = a0Of F c :=
    funext fun i => a6_getD_ofFn _ i
  have ha1 : (fun i : Fin n => (targetOf f F c).a1 i.val) = a1Of f c :=
    funext fun i => a6_getD_ofFn _ i
  obtain ⟨dB, dA⟩ := Math.Output.Aux.exact_div_core n f g F G hK.ntru (cPoly c) (a0Of F c)
    (a1Of f c) (TargetCoset.a6_a0_cong F c) (TargetCoset.a6_a1_cong f c)
  have e := IdealGeometry.sigPointR_eq_signaturePoint (f := f) (g := g) (F := F) (G := G)
    (targetOf f F c) zs (by rw [ha0, ha1]; exact dB) (by rw [ha0, ha1]; exact dA)
  rw [e, ha0, ha1]
  set X := Spec.Output.signaturePoint f g F G (a0Of F c) (a1Of f c) (histVec n zs).1
    (histVec n zs).2 with hX
  have hall : ∀ y ∈ xList f g F G c zs, |y| < 6145 := by
    intro y hy
    by_contra hc
    exact hgood (Or.inr ⟨y, hy, by push Not at hc; exact hc⟩)
  have hb0 : ∀ k, ((X.1 k : ℤ) : ℝ) ^ 2 ≤ 6144 ^ 2 := by
    intro k
    have := hall (X.1 k) (List.mem_append_left _ (List.mem_ofFn' _ _ |>.2 ⟨k, rfl⟩))
    have h2 : (X.1 k) ^ 2 ≤ 6144 ^ 2 := by
      have := abs_lt.1 this; nlinarith
    exact_mod_cast h2
  have hb1 : ∀ k, ((X.2 k : ℤ) : ℝ) ^ 2 ≤ 6144 ^ 2 := by
    intro k
    have := hall (X.2 k) (List.mem_append_right _ (List.mem_ofFn' _ _ |>.2 ⟨k, rfl⟩))
    have h2 : (X.2 k) ^ 2 ≤ 6144 ^ 2 := by
      have := abs_lt.1 this; nlinarith
    exact_mod_cast h2
  unfold IdealGeometry.sq2 IdealGeometry.dot2 IdealGeometry.polyR
  have s0 : ∑ k : Fin n, ((X.1 k : ℤ) : ℝ) * ((X.1 k : ℤ) : ℝ) ≤ ∑ _k : Fin n, (6144 : ℝ) ^ 2 :=
    Finset.sum_le_sum fun k _ => by rw [← sq]; exact hb0 k
  have s1 : ∑ k : Fin n, ((X.2 k : ℤ) : ℝ) * ((X.2 k : ℤ) : ℝ) ≤ ∑ _k : Fin n, (6144 : ℝ) ^ 2 :=
    Finset.sum_le_sum fun k _ => by rw [← sq]; exact hb1 k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s0 s1
  linarith

/-- Core of (b): `|z_j − c⁰_j| ≤ 3400` on the good event (`IdealGeometry.residual_bound`, `σ_j ≤ 2`,
`σ_sig ≥ 165`). -/
theorem a6_resid_le (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (c : Fin n → Fin 12289) (zs : List ℤ) (hgood : zs ∉ bad f g F G c) (j : ℕ) (hj : j < 2 * n) :
    |IdealGeometry.resid f g F G (targetOf f F c) (fun i => zs.getD i 0) j| ≤ 3400 := by
  have hK := hS.key
  have hn := hK.deg
  have hrb := IdealGeometry.residual_bound hK (targetOf f F c) (fun i => zs.getD i 0) j hj
  have hw := IdealGeometry.stepSigma_le hK j hj
  have hw0 : 0 ≤ IdealGeometry.stepSigma f g j :=
    le_trans (by norm_num) (IdealGeometry.stepSigma_ge hK j hj)
  have hs : (165 : ℝ) ≤ sigmaSig n := by
    have := (GateNumbers.sigmaSig_bounds (degOf n)).1
    rw [degreeN_degOf n hn] at this
    refine le_trans ?_ this
    cases degOf n <;> norm_num [GateNumbers.sLo]
  have hsq := a6_sq2_le hK c zs hgood
  have hn1 : (n : ℝ) ≤ 1024 := by rcases hn with rfl | rfl <;> norm_num
  have hroot : Real.sqrt (IdealGeometry.sq2 (IdealGeometry.sigPointR f g F G (targetOf f F c)
      (fun i => zs.getD i 0))) ≤ 278100 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  calc |IdealGeometry.resid f g F G (targetOf f F c) (fun i => zs.getD i 0) j|
      ≤ Real.sqrt (IdealGeometry.sq2 (IdealGeometry.sigPointR f g F G (targetOf f F c)
          (fun i => zs.getD i 0))) * IdealGeometry.stepSigma f g j / sigmaSig n := hrb
    _ ≤ 278100 * 2 / 165 := by gcongr
    _ ≤ 3400 := by norm_num

-- the statements of `Math.WordRange.walkTree_visits_length` and `leaf_level_eq`, restated so that
-- this file does not import WordRange
theorem a6_walkTree_visits_length {α : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (z : History) : ∀ k d p tin, (walkTree A n tree res z k d p tin).visits.length = 2 ^ (k + 1) := by
  intro k
  induction k with
  | zero => intro d p tin; simp [walkTree]
  | succ k ih => intro d p tin; simp only [walkTree, List.length_append, ih]; ring

theorem a6_leaf_level_eq (L n : ℕ) (hn : n = 2 ^ (L + 1)) : leafLevel n = L := by
  unfold leafLevel; rw [hn, Nat.log2_two_pow]; omega

/-- The visits of the traversal are the `2n` steps, with centers `c^fx`. -/
theorem a6_visit_center (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (z : History) (v : Visit ℤ) (hv : v ∈ (walk (fxArith S t) t.n tg z).visits t.n) :
    ∃ i < 2 * n, v.center = (cFx S t tg z).getD i 0 := by
  have htn := tn_eq hS
  obtain ⟨d, hnd, hd1, hd⟩ := Math.Output.pow_of_hn n hS.key.deg
  have hL : t.n = 2 ^ (d - 1 + 1) := by rw [htn, hnd]; congr 1; omega
  have hlen : ((walk (fxArith S t) t.n tg z).visits t.n).length = 2 * n := by
    unfold WalkOut.visits walk
    simp only [List.length_append, List.length_map, a6_walkTree_visits_length,
      a6_leaf_level_eq (d - 1) t.n hL]
    rw [show d - 1 + 1 = d by omega, hnd]; ring
  obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hv
  refine ⟨i, by rw [hlen] at hi; exact hi, ?_⟩
  unfold cFx WalkOut.centers
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, hvi]

/-- The good event in the form of `output_map_agree_on_good_event`. -/
theorem a6_good_bounds (f g F G : Poly n) (c : Fin n → Fin 12289) (zs : List ℤ)
    (hgood : zs ∉ bad f g F G c) :
    (∀ k, |(histVec n zs).1 k| < 18433 ∧ |(histVec n zs).2 k| < 18433) ∧
      (∀ k, 2 * |(Spec.Output.signaturePoint f g F G (a0Of F c) (a1Of f c) (histVec n zs).1
          (histVec n zs).2).1 k| < 12289 ∧
        2 * |(Spec.Output.signaturePoint f g F G (a0Of F c) (a1Of f c) (histVec n zs).1
          (histVec n zs).2).2 k| < 12289) := by
  constructor
  · intro k
    by_contra hc
    apply hgood
    refine Or.inl ⟨k, ?_⟩
    rw [not_and_or] at hc
    rcases hc with hc | hc
    · exact Or.inl (by push Not at hc; exact hc)
    · exact Or.inr (by push Not at hc; exact hc)
  · have hall : ∀ y ∈ xList f g F G c zs, |y| < 6145 := by
      intro y hy
      by_contra hc
      exact hgood (Or.inr ⟨y, hy, by push Not at hc; exact hc⟩)
    intro k
    constructor
    · have := hall _ (List.mem_append_left _ (List.mem_ofFn' _ _ |>.2 ⟨k, rfl⟩)); omega
    · have := hall _ (List.mem_append_right _ (List.mem_ofFn' _ _ |>.2 ⟨k, rfl⟩)); omega

theorem a6_logn (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) :
    (t.logn = 9 ∧ n = 512) ∨ (t.logn = 10 ∧ n = 1024) := by
  rw [hS.logn_eq]
  rcases hS.key.deg with rfl | rfl
  · left; refine ⟨?_, rfl⟩
    show Nat.log2 512 = 9
    rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.log2_two_pow]
  · right; refine ⟨?_, rfl⟩
    show Nat.log2 1024 = 10
    rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log2_two_pow]

/-- A single standardized change of center is bounded by the square
root of the total displacement, independently of the sampled history. -/
private theorem center_term_le (S : Tables) (t : Storage.ExpandedKey) (T : IdealTree)
    (n : ℕ) (tg : Target) (z : History) (i : ℕ) (hi : i < 2 * n) :
    |(((cFx S t tg z).getD i 0 : ℝ) / 2 ^ 64 - (cIdeal T n tg z).getD i 0) /
      storedSigma t i| ≤ Real.sqrt (CenterError.centerDisp S t T n tg z) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [div_pow]
  exact Finset.single_le_sum (f := fun j => (((cFx S t tg z).getD j 0 : ℝ) / 2 ^ 64 -
    (cIdeal T n tg z).getD j 0) ^ 2 / storedSigma t j ^ 2)
    (fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_range.2 hi)

/-- Appendix F.1. The coordinate estimate |xᵢ| ≤ 3400 + √W is sufficient
because the nonnegative coefficients in the all-history majorant have
total mass at most A. This gives the same inequality as the norm bound. -/
theorem sqrtW_step_of_good (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (c : Fin n → Fin 12289) (zs : List ℤ) (hgood : zs ∉ bad f g F G c) :
    let W := CenterError.centerDisp S t (Math.Walk.idealTreeOf f g F G) n
      (targetOf f F c) (fun i => zs.getD i 0)
    Real.sqrt W ≤ 1 / 2 ^ 33 * (3401 + Real.sqrt W) := by
  let z : History := fun i => zs.getD i 0
  let tg := targetOf f F c
  let T := Math.Walk.idealTreeOf f g F G
  let W := CenterError.centerDisp S t T n tg z
  obtain ⟨b, a, _, ha0, hb, ha, hmajor⟩ := FullExpansion.Level.setup_centers hS
  obtain ⟨hbs, has⟩ := a6_tables_small n
  have hb' : b ≤ 1 / 2 ^ 66 := hb.trans (hbs.trans (by norm_num))
  have ha' : ∑ i ∈ Finset.range (2 * n), a i ≤ 1 / 2 ^ 66 :=
    ha.trans (has.trans (by norm_num))
  have hx (i : ℕ) (hi : i < 2 * n) : |stdResidual S t tg z i| ≤ 3400 + Real.sqrt W := by
    let R := (z i : ℝ) - (cIdeal T n tg z).getD i 0
    let D := ((cFx S t tg z).getD i 0 : ℝ) / 2 ^ 64 - (cIdeal T n tg z).getD i 0
    have hs := (a6_sigma_tilde hS i hi).1
    have hr : |R| ≤ 3400 := a6_resid_le hS c zs hgood i hi
    have hr' : |R / storedSigma t i| ≤ 3400 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < storedSigma t i)]
      exact (div_le_self (abs_nonneg _) hs).trans hr
    have he : stdResidual S t tg z i = R / storedSigma t i - D / storedSigma t i := by
      unfold stdResidual R D
      rw [← sub_div]
      ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add hr' (center_term_le S t T n tg z i hi))
  have hsum : ∑ i ∈ Finset.range (2 * n), a i * stdResidual S t tg z i ^ 2 ≤
      (∑ i ∈ Finset.range (2 * n), a i) * (3400 + Real.sqrt W) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ha0 i)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i (Finset.mem_range.mp hi)) _
  have hw : W ≤ 1 / 2 ^ 66 + 1 / 2 ^ 66 * (3400 + Real.sqrt W) ^ 2 :=
    (hmajor tg z).trans (add_le_add hb' (hsum.trans
      (mul_le_mul_of_nonneg_right ha' (sq_nonneg _))))
  change Real.sqrt W ≤ 1 / 2 ^ 33 * (3401 + Real.sqrt W)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hw.trans ?_⟩
  linarith only [Real.sqrt_nonneg W]

/-- Appendix F.1. Solving the inequality for √W gives 3401/(2^33−1)
and hence the published strict bound, on every nonexceptional path. -/
theorem sqrtW_of_good (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (c : Fin n → Fin 12289) (zs : List ℤ) (hgood : zs ∉ bad f g F G c) :
    Real.sqrt (CenterError.centerDisp S t (Math.Walk.idealTreeOf f g F G) n
      (targetOf f F c) (fun i => zs.getD i 0)) < 1 / 2 ^ 21 := by
  have hw := sqrtW_step_of_good hS c zs hgood
  refine lt_of_le_of_lt (b := (3401 : ℝ) / (2 ^ 33 - 1)) ?_ (by norm_num)
  linarith only [hw]

/-- **Range check**: on every history of length `2n` outside `bad` (all `|z| < 18433`, all
`|X| ≤ 6144`), no visited leaf fails the integer-part range check `[−32748, 32746]` of the virtual fixed-point
traversal (supported or not). -/
theorem rangeFails_false_of_good (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (c : Fin n → Fin 12289) (zs : List ℤ) (_hl : zs.length = 2 * n)
    (hgood : zs ∉ bad f g F G c) :
    rangeFails ((walk (fxArith S t) t.n (targetOf f F c) (fun i => zs.getD i 0)).visits t.n) =
      false := by
  classical
  have hK := hS.key
  set z : History := fun i => zs.getD i 0 with hz
  set tg := targetOf f F c with htg
  set T := Math.Walk.idealTreeOf f g F G with hT
  let W := CenterError.centerDisp S t T n tg z
  have hWs : Real.sqrt W < 1 / 2 ^ 21 := sqrtW_of_good hS c zs hgood
  -- Every visit passes the range check.
  unfold rangeFails
  rw [List.any_eq_false]
  intro v hv
  obtain ⟨i, hi, hvc⟩ := a6_visit_center hS tg z v hv
  have key : intRangeOk (v.center / 2 ^ 64) := by
    rw [hvc]
    obtain ⟨hs1, hs2⟩ := a6_sigma_tilde hS i hi
    have hD : |((cFx S t tg z).getD i 0 : ℝ) / 2 ^ 64 - (cIdeal T n tg z).getD i 0| < 1 := by
      have ht := center_term_le S t T n tg z i hi
      have hs : 0 < storedSigma t i := by linarith
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs] at ht
      exact ht.trans_lt ((mul_le_mul hWs.le hs2 hs.le (by positivity)).trans_lt (by norm_num))
    have hRi : |(z i : ℝ) - (cIdeal T n tg z).getD i 0| ≤ 3400 :=
      a6_resid_le hS c zs hgood i hi
    obtain ⟨k, hk⟩ := a6_hist_coord hK.deg zs i hi
    have hzk : |(z i : ℝ)| ≤ 18432 := by
      have hzb : ∀ k, |(histVec n zs).1 k| < 18433 ∧ |(histVec n zs).2 k| < 18433 := by
        intro k
        by_contra hc
        apply hgood
        refine Or.inl ⟨k, ?_⟩
        rw [not_and_or] at hc
        rcases hc with hc | hc
        · exact Or.inl (by push Not at hc; exact hc)
        · exact Or.inr (by push Not at hc; exact hc)
      have hzi : |z i| ≤ 18432 := by
        show |zs.getD i 0| ≤ 18432
        rcases hk with hk | hk <;> rw [hk]
        · have := (hzb k).1; omega
        · have := (hzb k).2; omega
      exact_mod_cast hzi
    obtain ⟨hf1, hf2⟩ := a6_div_floor ((cFx S t tg z).getD i 0)
    exact a6_range_of_bounds _ _ _ _ hf1 hf2 hzk hRi hD
  simpa using key

/-! ### (c) The integer reference attempt -/

/-- The integer output map at target `c` (`integerOutcome` on `histVec`). -/
def intMap (t : Storage.ExpandedKey) (f g F G : Poly n) (salt : List ℕ) (c : Fin n → Fin 12289)
    (zs : List ℤ) : CandidateOutcome :=
  integerOutcome (Storage.degreeOf t.logn) t.logn salt f g F G (a0Of F c) (a1Of f c)
    (histVec n zs).1 (histVec n zs).2

/-- The integer reference attempt (ideal path distribution, integer reconstruction). Requests that are
not signing targets of the key keep the implemented attempt. -/
noncomputable def attInt (S : Tables) (t : Storage.ExpandedKey) (f g F G : Poly n)
    (st : SignTarget) : PMF CandidateOutcome :=
  open Classical in
  if hc : ∃ c : Fin n → Fin 12289, st = signTargetOf t st.salt c then
    (distP f g F G (targetOf f F hc.choose)).map (intMap t f g F G st.salt hc.choose)
  else attP S t f g F G st

/-- Off `bad`, the implemented output map equals the integer one ((b) and
`output_map_agree_on_good_event`). -/
theorem candidateMap_eq_intMap (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) (zs : List ℤ) (hl : zs.length = 2 * n)
    (hgood : zs ∉ bad f g F G c) :
    candidateMap S t (signTargetOf t salt c) zs = intMap t f g F G salt c zs := by
  classical
  have hK := hS.key
  have hG := hS.guarantee
  have htn := tn_eq hS
  obtain ⟨hT, hcf, hncf⟩ := signTargetOf_spec hS salt c
  have htg := signTargetOf_tg hS salt c
  have hrf := rangeFails_false_of_good hS c zs hl hgood
  obtain ⟨-, -, hf8, -⟩ := Theorem1.t1_encoded_facts xof hS.seed hS.encoded
  have hf : ∀ k, -128 ≤ f k ∧ f k < 128 := fun k => ⟨(hf8 k).1, by have := (hf8 k).2; omega⟩
  have hF : ∀ k, -128 ≤ F k ∧ F k < 128 := fun k => by
    have := abs_le.1 (hK.F_small k); constructor <;> linarith
  have hc : ∀ k, 0 ≤ cPoly c k ∧ cPoly c k < 12289 := fun k => by
    simp only [cPoly]; exact ⟨by positivity, by exact_mod_cast (c k).isLt⟩
  obtain ⟨hz, hX⟩ := a6_good_bounds f g F G c zs hgood
  have hagree := Math.Output.output_map_agree_on_good_event n t.logn (a6_logn hS) f g F G h
    hK.ntru hS.matching hf hF t rfl hG.h_eq hG.f_eq hG.bigF_eq (cPoly c) hc (a0Of F c) (a1Of f c)
    (fun k => rfl) (fun k => rfl) (histVec n zs).1 (histVec n zs).2 hz hX salt
  have e0 : ∀ m (hm : m = n), (List.ofFn (histVec m zs).1, List.ofFn (histVec m zs).2) =
      (List.ofFn (histVec n zs).1, List.ofFn (histVec n zs).2) := by
    rintro m rfl; rfl
  unfold candidateMap intMap
  rw [htg, hrf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hT, hcf, hncf, e0 t.n htn]
  exact hagree

/-- **Integer reference coupling**: `TV(attP, attInt) ≤ ε_n` for every request (discharges `hatt` of
`Math.integer_reference_coupling` / `Math.forgery_transfer_integer`). -/
theorem attP_attInt_tv (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) : tvPMF (attP S t f g F G st) (attInt S t f g F G st) ≤ epsTable n := by
  classical
  unfold attInt
  split_ifs with hc
  · set c := hc.choose with hcdef
    have hcs : st = signTargetOf t st.salt c := hc.choose_spec
    have htg : st.tg = targetOf f F c := by
      have := signTargetOf_tg hS st.salt c
      rwa [← hcs] at this
    unfold attP
    rw [htg]
    set μ := distP f g F G (targetOf f F c) with hμ
    have hagree : ∀ zs ∈ (bad f g F G c ∪ {zs : List ℤ | zs.length ≠ 2 * n})ᶜ,
        candidateMap S t st zs = intMap t f g F G st.salt c zs := by
      intro zs hzs
      simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hzs
      have := candidateMap_eq_intMap hS st.salt c zs hzs.2 hzs.1
      rwa [← hcs] at this
    unfold tvPMF
    rw [dens_map, dens_map]
    refine (tvDist_pushR_disagree _ _ (dens μ) (dens_isProb μ) _ hagree).trans ?_
    rw [compl_compl, ← prob_eq_massOn]
    have hnull : prob μ {zs : List ℤ | zs.length ≠ 2 * n} = 0 :=
      TargetCoset.a6_prob_null μ _ fun zs hz => by
        by_contra h0
        exact hz (TargetCoset.a6_distP_length f g F G _ zs ((PMF.mem_support_iff _ _).2 h0))
    calc prob μ (bad f g F G c ∪ {zs : List ℤ | zs.length ≠ 2 * n})
        ≤ prob μ (bad f g F G c) + prob μ {zs : List ℤ | zs.length ≠ 2 * n} :=
          TargetCoset.a6_prob_union _ _ _
      _ ≤ epsTable n := by rw [hnull, add_zero]; exact distP_bad_le hS c
  · have h0 : tvPMF (attP S t f g F G st) (attP S t f g F G st) = 0 := by
      unfold tvPMF tvDist; simp
    rw [h0]
    unfold epsTable; split_ifs <;> positivity

end FalconQ64.Math.IntegerReference
