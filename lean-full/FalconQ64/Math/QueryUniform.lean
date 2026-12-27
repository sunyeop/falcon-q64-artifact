/-
Uniform-target retry probability for the ideal integer reference.
Coset averaging reduces the three rejection tests to the product-distribution
bounds in QueryCap and QueryNorm. The salt affects only successful output.
-/
import FalconQ64.Math.QueryCap
import FalconQ64.Math.QueryNorm

set_option autoImplicit false

namespace FalconQ64.Math.ProductReference

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly KeyCond Matching)
open FalconQ64.Math.GateEvents FalconQ64.Math.CandidateDist

variable {n : ℕ}

/-- `ϑ_s = Z_s(0)/(√(2π) s)` (`Z_s(0) = Σ_{k∈ℤ} e^{−k²/2s²}`). -/
noncomputable def thetaRatio (s : ℝ) : ℝ := gaussNorm 0 (1 / s) / (Real.sqrt (2 * Real.pi) * s)

/-- `(ϑ_s / (1 − δ_θ))^{2n}`: exactly the left side of `GateNumbers.ratio_le_cPlus` (`≤ c₊`). -/
noncomputable def cPlusExact (n : ℕ) (s : ℝ) : ℝ := (thetaRatio s / (1 - deltaTheta)) ^ (2 * n)

theorem sigmaSig_ge (hn : n = 512 ∨ n = 1024) : 5 / 4 ≤ sigmaSig n := by
  rcases hn with rfl | rfl
  · exact (GateNumbers.sigmaSig_range Degree.n512).1
  · exact (GateNumbers.sigmaSig_range Degree.n1024).1

/-- The exact coset constant is below `c₊ = ((1+δ_θ)/(1−δ_θ))^{2n}`
(`GateNumbers.ratio_le_cPlus` with `σ_sig ≥ 5/4`, `GateNumbers.sigmaSig_range`). -/
theorem cPlusExact_le (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    cPlusExact n (sigmaSig n) ≤ GateNumbers.cPlus n := by
  exact GateNumbers.ratio_le_cPlus n _ (sigmaSig_ge hn)

theorem cPlusExact_nonneg (n : ℕ) (s : ℝ) : 0 ≤ cPlusExact n s :=
  (even_two_mul n).pow_nonneg _

theorem one_sub_deltaTheta_pos : 0 < 1 - deltaTheta := by
  unfold deltaTheta poissonQ0; norm_num

theorem targetOf_a0 (f F : Poly n) (c : Fin n → Fin 12289) :
    (fun i : Fin n => (targetOf f F c).a0 i.val) = a0Of F c := by
  funext i; simp [targetOf]

theorem targetOf_a1 (f F : Poly n) (c : Fin n → Fin 12289) :
    (fun i : Fin n => (targetOf f F c).a1 i.val) = a1Of f c := by
  funext i; simp [targetOf]

theorem cent_modEq (x : ℤ) : Spec.Output.cent 12289 x ≡ x [ZMOD 12289] := by
  have h := Math.Output.Aux.cent_cast 12289 x
  have h' := (ZMod.intCast_eq_intCast_iff (a := Spec.Output.cent 12289 x) (b := x) (c := 12289)).1 h
  simpa using h'

theorem target_divisibility (f g F G : Poly n) (hkey : KeyCond n f g F G) (c : Fin n → Fin 12289) :
    (∀ k, (12289 : ℤ) ∣ (KeyDomain.negMul (a0Of F c) g + KeyDomain.negMul (a1Of f c) G) k) ∧
      (∀ k, (12289 : ℤ) ∣ (KeyDomain.negMul (a0Of F c) f + KeyDomain.negMul (a1Of f c) F) k) :=
  Math.Output.Aux.exact_div_core n f g F G hkey.ntru (cPoly c) (a0Of F c) (a1Of f c)
    (fun _ => cent_modEq _) (fun _ => cent_modEq _)

theorem sq2_xOf (f g F G : Poly n) (hkey : KeyCond n f g F G) (c : Fin n → Fin 12289)
    (zs : List ℤ) :
    IdealGeometry.sq2 (IdealDensity.xOf f g F G (targetOf f F c) zs) =
      ((xList f g F G c zs).map fun y : ℤ => (y : ℝ) ^ 2).sum := by
  have hd := target_divisibility f g F G hkey c
  have h0 : ∀ k, (12289 : ℤ) ∣ (KeyDomain.negMul (fun i : Fin n => (targetOf f F c).a0 i.val) g +
      KeyDomain.negMul (fun i : Fin n => (targetOf f F c).a1 i.val) G) k := by
    rw [targetOf_a0, targetOf_a1]; exact hd.1
  have h1 : ∀ k, (12289 : ℤ) ∣ (KeyDomain.negMul (fun i : Fin n => (targetOf f F c).a0 i.val) f +
      KeyDomain.negMul (fun i : Fin n => (targetOf f F c).a1 i.val) F) k := by
    rw [targetOf_a0, targetOf_a1]; exact hd.2
  unfold IdealDensity.xOf IdealDensity.histFn
  rw [IdealGeometry.sigPointR_eq_signaturePoint (f := f) (g := g) (F := F) (G := G)
    (targetOf f F c) zs h0 h1, targetOf_a0, targetOf_a1]
  unfold xList IdealGeometry.sq2 IdealGeometry.dot2 IdealGeometry.polyR
  simp [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, sq]

theorem prod_gauss (s : ℝ) (hs : 0 < s) (x : List ℤ) :
    (x.map (discreteGaussian 0 (1 / s))).prod =
      Real.exp (-((x.map fun y : ℤ => (y : ℝ) ^ 2).sum) / (2 * s ^ 2)) /
        gaussNorm 0 (1 / s) ^ x.length := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, List.length_cons,
      pow_succ (gaussNorm 0 (1 / s)) x.length]
    unfold discreteGaussian gaussWeight
    have hZ := gaussNorm_pos (c := 0) (v := 1 / s) (one_div_ne_zero hs.ne')
    have e : -((a : ℝ) ^ 2 + (x.map fun y : ℤ => (y : ℝ) ^ 2).sum) / (2 * s ^ 2) =
        -((1 / s) ^ 2 * ((a : ℝ) - 0) ^ 2) / 2 +
          -((x.map fun y : ℤ => (y : ℝ) ^ 2).sum) / (2 * s ^ 2) := by
      field_simp; ring
    rw [e, Real.exp_add]
    field_simp

theorem prod_density_identity (s : ℝ) (hs : 0 < s) (x : List ℤ) (hx : x.length = 2 * n) :
    (12289 : ℝ) ^ n * cPlusExact n s * (x.map (discreteGaussian 0 (1 / s))).prod =
      (12289 : ℝ) ^ n * Real.exp (-((x.map fun y : ℤ => (y : ℝ) ^ 2).sum) / (2 * s ^ 2)) /
        (Real.sqrt (2 * Real.pi) * s) ^ (2 * n) / (1 - deltaTheta) ^ (2 * n) := by
  rw [prod_gauss s hs x, hx]
  unfold cPlusExact thetaRatio
  have hZ := gaussNorm_pos (c := 0) (v := 1 / s) (one_div_ne_zero hs.ne')
  have hd := one_sub_deltaTheta_pos
  have hr : 0 < Real.sqrt (2 * Real.pi) * s := by positivity
  rw [div_pow, div_pow]
  field_simp

theorem summable_reference (f g F G : Poly n) (h : Fin n → ℕ) (hkey : KeyCond n f g F G)
    (hmatch : Matching n f g h) (c : Fin n → Fin 12289) (Φ : List ℤ → ℝ) (hΦs : Summable Φ) :
    Summable (fun zs : List ℤ => if zs.length = 2 * n then Φ (xList f g F G c zs) else 0) := by
  have hinj : Function.Injective
      (fun z : {zs : List ℤ // zs.length = 2 * n} => xList f g F G c z.1) := by
    intro a b hab
    exact Subtype.ext (TargetCoset.xList_injective f g F G h hkey hmatch c c a.1 b.1 a.2 b.2 hab).2
  have h1 := hΦs.comp_injective hinj
  have h2 := (Subtype.val_injective (p := fun zs : List ℤ => zs.length = 2 * n)).summable_iff
    (f := fun zs : List ℤ => if zs.length = 2 * n then Φ (xList f g F G c zs) else 0)
    (fun x hx => by
      rw [ite_eq_right]
      intro hl
      exact hx ⟨⟨x, hl⟩, rfl⟩)
  refine h2.1 (h1.congr fun z => ?_)
  simp [z.2]

/-- Upper half of the density bound, on the integer point list at a signing target (from
`distP_dens_bounds` with `sigPointR_eq_signaturePoint`; `targetOf` makes both divisions exact):
`P_c(zs) ≤ (1−δ_θ)^{-2n} q^n e^{−‖X‖²/2s²}/(√(2π)s)^{2n}`, `s = σ_sig`. -/
theorem dens_upper (f g F G : Poly n) (hkey : KeyCond n f g F G) (c : Fin n → Fin 12289)
    (zs : List ℤ) (hl : zs.length = 2 * n) :
    dens (distP f g F G (targetOf f F c)) zs ≤
      (12289 : ℝ) ^ n *
          Real.exp (-(((xList f g F G c zs).map fun y : ℤ => (y : ℝ) ^ 2).sum) /
            (2 * sigmaSig n ^ 2)) /
          (Real.sqrt (2 * Real.pi) * sigmaSig n) ^ (2 * n) / (1 - deltaTheta) ^ (2 * n) := by
  have hb := (IdealDensity.distP_dens_bounds hkey (targetOf f F c) zs hl).2
  unfold IdealDensity.refDens at hb
  rw [sq2_xOf f g F G hkey c zs] at hb
  exact hb

/-- **Coset average**: for every event `E` on point lists,
`avg_c P_c(X ∈ E) ≤ (ϑ_s/(1−δ_θ))^{2n} · Prod_s(E)`, `s = σ_sig` (`dens_upper`,
`TargetCoset.coset_sum_le`, `NormTail.prodDist_dens`). -/
theorem avg_le_prod (f g F G : Poly n) (h : Fin n → ℕ) (hkey : KeyCond n f g F G)
    (hmatch : Matching n f g h) (E : Set (List ℤ)) :
    (∑ c : Fin n → Fin 12289,
        prob (distP f g F G (targetOf f F c)) {zs | xList f g F G c zs ∈ E}) / (12289 : ℝ) ^ n ≤
      cPlusExact n (sigmaSig n) * prob (prodDist n (sigmaSig n)) E := by
  classical
  have hs : 0 < sigmaSig n := by linarith [sigmaSig_ge (n := n) hkey.deg]
  have hK0 := cPlusExact_nonneg n (sigmaSig n)
  have hQ := dens_isProb (prodDist n (sigmaSig n))
  set Φ : List ℤ → ℝ := fun x =>
    (12289 : ℝ) ^ n * cPlusExact n (sigmaSig n) * E.indicator (dens (prodDist n (sigmaSig n))) x
    with hΦ
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => by
    rw [hΦ]
    exact mul_nonneg (mul_nonneg (by positivity) hK0)
      (Set.indicator_nonneg (fun y _ => hQ.nonneg y) x)
  have hΦs : Summable Φ := (hQ.summable.indicator E).mul_left _
  have key := TargetCoset.coset_sum_le f g F G h hkey hmatch Φ hΦ0 hΦs
  have per : ∀ c : Fin n → Fin 12289,
      prob (distP f g F G (targetOf f F c)) {zs | xList f g F G c zs ∈ E} ≤
        ∑' zs : List ℤ, (if zs.length = 2 * n then Φ (xList f g F G c zs) else 0) := by
    intro c
    rw [prob_eq_massOn]
    unfold massOn
    refine ((dens_isProb (distP f g F G (targetOf f F c))).summable.indicator _).tsum_le_tsum
      (fun zs => ?_) (summable_reference f g F G h hkey hmatch c Φ hΦs)
    by_cases hl : zs.length = 2 * n
    · rw [ite_eq_left hl]
      by_cases hE : xList f g F G c zs ∈ E
      · rw [Set.indicator_of_mem (show zs ∈ {zs | xList f g F G c zs ∈ E} from hE), hΦ]
        simp only
        rw [Set.indicator_of_mem hE, NormTail.prodDist_dens n _ hs,
          ite_eq_left (TargetCoset.xList_length f g F G c zs),
          prod_density_identity _ hs _ (TargetCoset.xList_length f g F G c zs)]
        exact dens_upper f g F G hkey c zs hl
      · rw [Set.indicator_of_notMem (show zs ∉ {zs | xList f g F G c zs ∈ E} from hE)]
        exact hΦ0 _
    · rw [ite_eq_right hl]
      have h0 : distP f g F G (targetOf f F c) zs = 0 :=
        (PMF.apply_eq_zero_iff _ _).2 fun hm => hl (TargetCoset.a6_distP_length f g F G _ zs hm)
      have : dens (distP f g F G (targetOf f F c)) zs = 0 := by simp [dens, h0]
      rw [Set.indicator_apply]
      split_ifs <;> simp [this]
  have total : ∑' x, Φ x =
      (12289 : ℝ) ^ n * cPlusExact n (sigmaSig n) * prob (prodDist n (sigmaSig n)) E := by
    rw [prob_eq_massOn]
    unfold massOn
    rw [hΦ, tsum_mul_left]
  have hq : 0 < (12289 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hq]
  calc (∑ c : Fin n → Fin 12289,
        prob (distP f g F G (targetOf f F c)) {zs | xList f g F G c zs ∈ E})
      ≤ ∑ c : Fin n → Fin 12289,
          ∑' zs : List ℤ, (if zs.length = 2 * n then Φ (xList f g F G c zs) else 0) :=
        Finset.sum_le_sum fun c _ => per c
    _ ≤ ∑' x, Φ x := key
    _ = _ := by rw [total]; ring

/-- A union bound separates cap failure, encoding overflow under the cap, and norm failure. -/
theorem avg_gateFail_le (f g F G : Poly n) (h : Fin n → ℕ) (hkey : KeyCond n f g F G)
    (hmatch : Matching n f g h) (deg : Degree) (hdeg : Spec.Output.degreeN deg = n) :
    (∑ c : Fin n → Fin 12289,
        prob (distP f g F G (targetOf f F c)) {zs | xList f g F G c zs ∈ gateFail n deg}) /
        (12289 : ℝ) ^ n ≤
      cPlusExact n (sigmaSig n) *
        (prob (prodDist n (sigmaSig n)) capFail +
          prob (prodDist n (sigmaSig n)) (overflowCapPass n deg) +
          prob (prodDist n (sigmaSig n)) (normFail deg)) := by
  have hsub : ∀ c : Fin n → Fin 12289, {zs | xList f g F G c zs ∈ gateFail n deg} ⊆
      ({zs | xList f g F G c zs ∈ capFail} ∪ {zs | xList f g F G c zs ∈ overflowCapPass n deg}) ∪
        {zs | xList f g F G c zs ∈ normFail deg} := by
    intro c zs hz
    rcases (gateFail_eq n deg hdeg _ (TargetCoset.xList_length f g F G c zs)).1 hz with
      h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2
    · exact Or.inl (Or.inr h3)
  have per : ∀ c : Fin n → Fin 12289,
      prob (distP f g F G (targetOf f F c)) {zs | xList f g F G c zs ∈ gateFail n deg} ≤
        prob (distP f g F G (targetOf f F c)) {zs | xList f g F G c zs ∈ capFail} +
        prob (distP f g F G (targetOf f F c)) {zs | xList f g F G c zs ∈ overflowCapPass n deg} +
        prob (distP f g F G (targetOf f F c)) {zs | xList f g F G c zs ∈ normFail deg} := by
    intro c
    refine (TargetCoset.a6_prob_mono _ (hsub c)).trans ?_
    refine (TargetCoset.a6_prob_union _ _ _).trans ?_
    exact add_le_add (TargetCoset.a6_prob_union _ _ _) le_rfl
  have h1 := avg_le_prod f g F G h hkey hmatch capFail
  have h2 := avg_le_prod f g F G h hkey hmatch (overflowCapPass n deg)
  have h3 := avg_le_prod f g F G h hkey hmatch (normFail deg)
  have hq : 0 < (12289 : ℝ) ^ n := by positivity
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => per c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hq.le
  rw [add_div, add_div] at hdiv
  linarith [hdiv, h1, h2, h3]

end FalconQ64.Math.ProductReference

namespace FalconQ64.Math.QueryUniform

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly KeyCond Matching)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Math.GateEvents FalconQ64.Math.CandidateDist FalconQ64.Math.Theorem5
open FalconQ64.Math.ProductReference FalconQ64.Math.IntegerReference FalconQ64.Math.TargetCoset
open FalconQ64.Spec.Output (paperGates integerOutcome)

variable {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- The two blocks of the point list are the integer reconstruction `(X0, −X1)`. -/
theorem blocks_eq_reconstructInteger {n : ℕ} (f g F G : Poly n) (c : Fin n → Fin 12289) (zs : List ℤ) :
    sBlock0 n (xList f g F G c zs) = List.ofFn (Spec.Output.reconstructInteger f g F G (a0Of F c)
      (a1Of f c) (histVec n zs).1 (histVec n zs).2).1 ∧
    sBlock1 n (xList f g F G c zs) = List.ofFn (Spec.Output.reconstructInteger f g F G (a0Of F c)
      (a1Of f c) (histVec n zs).1 (histVec n zs).2).2 := by
  constructor
  · simp [sBlock0, xList, Spec.Output.reconstructInteger]
  · simp [sBlock1, xList, Spec.Output.reconstructInteger, List.map_ofFn]; rfl

/-- The integer reference at a signing point uses the same point to reconstruct its result. -/
theorem attInt_at (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    attInt S t f g F G (signTargetOf t salt c) =
      (distP f g F G (targetOf f F c)).map (intMap t f g F G salt c) := by
  classical
  have hc : ∃ d : Fin n → Fin 12289, signTargetOf t salt c =
      signTargetOf t (signTargetOf t salt c).salt d := ⟨c, rfl⟩
  have he : c = hc.choose := by
    have hcf := congrArg SignTarget.cf hc.choose_spec
    rw [(signTargetOf_spec hS salt c).2.1,
        (signTargetOf_spec hS (signTargetOf t salt c).salt hc.choose).2.1] at hcf
    exact target_eq_of_a1Of_eq f g F G h hS.key hS.matching c hc.choose
      (congrFun (List.ofFn_injective hcf))
  unfold attInt
  rw [dite_eq_left hc, ← he]
  rfl

/-- The retry event is determined by the paper gates, independently of the salt. -/
theorem retry_eq_gate (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (attInt S t f g F G (signTargetOf t salt c)) {.retry} =
      prob (distP f g F G (targetOf f F c)) {zs | xList f g F G c zs ∈ gateFail n (degOf n)} := by
  rw [attInt_at hS salt c, prob_map_preimage]
  congr 1
  ext zs
  change intMap t f g F G salt c zs = .retry ↔
    paperGates (degOf n) (sBlock0 n (xList f g F G c zs)) (sBlock1 n (xList f g F G c zs)) = false
  obtain ⟨h0, h1⟩ := blocks_eq_reconstructInteger f g F G c zs
  rw [h0, h1, degOf_eq hS]
  simp [intMap, integerOutcome]

open FalconQ64.Cert.ProductGrid (overflowHi capFailHi capFailNum capFailDen overflowHiNum overflowHiDen)
open FalconQ64.Math.GateNumbers (normHi cPlusHi)

private theorem add_nonneg_bound (d : Degree) :
    0 ≤ (capFailHi d : ℝ) + (overflowHi d : ℝ) + (normHi d : ℝ) := by
  cases d <;> norm_num [capFailHi, overflowHi, capFailNum, capFailDen, overflowHiNum, overflowHiDen, normHi]

private theorem add_bound (d : Degree) :
    (cPlusHi : ℝ) * ((capFailHi d : ℝ) + (overflowHi d : ℝ) + (normHi d : ℝ)) <
      (if Spec.Output.degreeN d = 512 then 454 / 1000000 else 2173 / 1000000) := by
  cases d <;> norm_num [Spec.Output.degreeN, capFailHi, overflowHi, capFailNum, capFailDen,
    overflowHiNum, overflowHiDen, normHi, cPlusHi]

/-- Mean probability of retry for the ideal integer attempt under a uniform target. -/
theorem uniform_retry_by_degree (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) :
    (∑ c : Fin n → Fin 12289, prob (attInt S t f g F G (signTargetOf t salt c)) {.retry}) /
        (12289 : ℝ) ^ n < (if n = 512 then 454 / 1000000 else 2173 / 1000000) := by
  have hn := hS.key.deg
  have hdeg := degreeN_degOf n hn
  have hc0 := cPlusExact_nonneg n (sigmaSig n)
  have hcp := cPlusExact_le n hn
  have hc := GateNumbers.cPlus_le (degOf n)
  have hp := GateNumbers.capFail_le (degOf n)
  have hpb := GateNumbers.overflowCapPass_le (degOf n)
  have hpn := GateNumbers.normFail_le (degOf n)
  have hlast := add_bound (degOf n)
  rw [hdeg] at hc hp hpb hpn hlast
  simp_rw [retry_eq_gate hS salt]
  refine (avg_gateFail_le f g F G h hS.key hS.matching (degOf n) hdeg).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp hpb) hpn) hc0).trans_lt ?_
  exact (mul_le_mul_of_nonneg_right (hcp.trans hc) (add_nonneg_bound _)).trans_lt hlast

/-- Common bound for both degrees in the uniform-input hash test. -/
theorem uniform_retry (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) :
    (∑ c : Fin n → Fin 12289, prob (attInt S t f g F G (signTargetOf t salt c)) {.retry}) /
        (12289 : ℝ) ^ n ≤ 2173 / 1000000 := by
  refine (uniform_retry_by_degree hS salt).le.trans ?_
  split <;> norm_num

end FalconQ64.Math.QueryUniform
