/-
Application of Theorem 4 to the fixed-point Falcon traversal of b4413e1.
Both V and P are sequential discrete Gaussians on all integer histories.
The two sampler features share this comparison and the same output map.
-/
import FalconQ64.Math.FullGaussianLaw
import FalconQ64.Math.FullGaussianModel
import FalconQ64.Math.CandidateNumbers
import FalconQ64.Spec.DirectModel

set_option autoImplicit false

namespace FalconQ64.Math.FullGaussian

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.WalkDist FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (degreeN)
open FalconQ64.Spec.DirectSigner (directGamma)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Math.CenterError (bTable aTable)
open FalconQ64.Math.CandidateDist
open FalconQ64.Cert.Budget (bNumOf aNumOf dNumOf)

/-- Exact dyadic enclosures of the paper's inputs, at each of the two orders.
The integer witnesses for rounding b, A, δσ upwards are checked in Cert.Budget. -/
theorem tree_certificate (dg : Degree) :
    let γ : ℝ := directGamma dg
    1 < γ ∧ γ * certEps dg ≤ 1 / 2 ^ 20 ∧
      (γ-1) * k γ * C * certA dg ≤ u₀ ∧
      bound (2*degreeN dg) γ (certEps dg) (certB dg) (certA dg) ≤ xHat dg := by
  cases dg <;> norm_num [bound, C, u₀, k, directGamma, degreeN, xHat, xNum, certEps,
    certB, certA, certDelta, bNumOf, aNumOf, dNumOf]

theorem order_gt (dg : Degree) : (1:ℝ) < directGamma dg := (tree_certificate dg).1

theorem xHat_pos (dg : Degree) : 0 < xHat dg := by
  cases dg <;> norm_num [xHat, xNum]

/-- Conversion from the exact relative-width bound to the variance ratio used
in the moment estimate. The published δσ enters through sigmaCanonBound. -/
theorem tree_inputs (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    bTable n ≤ certB (degOf n) ∧ aTable n ≤ certA (degOf n) ∧
    2 * sigmaCanonBound n + sigmaCanonBound n ^ 2 ≤ certEps (degOf n) := by
  have hb := Cert.Budget.bTable_le (degOf n)
  have ha := Cert.Budget.aTable_le (degOf n)
  have hd := Cert.Budget.sigmaCanonBound_le (degOf n)
  rw [degreeN_degOf n hn] at hb ha hd
  refine ⟨hb,ha,?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
    (pow_le_pow_left₀ (sigmaCanonBound_nonneg n) hd 2)

/-- The smallness hypotheses at the published real parameters, before
any rounding of the divergence bound. -/
theorem tree_conditions (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    let γ : ℝ := directGamma (degOf n)
    let ε := 2 * sigmaCanonBound n + sigmaCanonBound n ^ 2
    1 < γ ∧ γ * ε ≤ 1 / 2 ^ 20 ∧ (γ-1) * k γ * C * aTable n ≤ u₀ := by
  intro γ ε
  obtain ⟨_, ha, he⟩ := tree_inputs n hn
  obtain ⟨hg, hγe, hsmall, _⟩ := tree_certificate (degOf n)
  have hg₀ : 0 < γ := zero_lt_one.trans hg
  have hg₁ : 0 < γ-1 := sub_pos.mpr hg
  have hc := C_pos
  have hk : 0 ≤ (γ-1) * k γ * C := by unfold k; positivity
  exact ⟨hg, (mul_le_mul_of_nonneg_left he hg₀.le).trans hγe,
    (mul_le_mul_of_nonneg_left ha hk).trans hsmall⟩

/-- A lower witness one unit below the outward dyadic enclosure. -/
private noncomputable def lower (x : ℕ) : ℝ := ((x-1 : ℕ) : ℝ) / 2 ^ 256

private theorem lower_inputs (dg : Degree) :
    lower (bNumOf dg) ≤ bTable (degreeN dg) ∧
    lower (aNumOf dg) ≤ aTable (degreeN dg) ∧
    lower (dNumOf dg) ≤ sigmaCanonBound (degreeN dg) := by
  have h (x r : ℕ) (h : (x-1)^100 * 2^r ≤ (2^256 : ℕ)^100) :
      lower x ≤ (2:ℝ)^(-(r:ℝ)/100) := by
    simpa only [lower, Nat.cast_pow, Nat.cast_ofNat] using
      Cert.ExpPoly.le_two_rpow_of_nat (x-1) (2^256) r (by positivity) h
  cases dg
  · simp only [bTable, aTable, sigmaCanonBound, degreeN, ↓reduceIte]
    exact ⟨h (bNumOf .n512) 8922 (by decide +kernel),
      h (aNumOf .n512) 8130 (by decide +kernel),
      h (dNumOf .n512) 5301 (by decide +kernel)⟩
  · simp only [bTable, aTable, sigmaCanonBound, degreeN]
    exact ⟨h (bNumOf .n1024) 8554 (by decide +kernel),
      h (aNumOf .n1024) 7691 (by decide +kernel),
      h (dNumOf .n1024) 5186 (by decide +kernel)⟩

private theorem bound_mono (m : ℕ) (γ : ℝ) (hg : 0 ≤ γ)
    {ε ε' b b' A A' : ℝ} (he0 : 0 ≤ ε) (he : ε ≤ ε') (hb : b ≤ b') (ha : A ≤ A') :
    bound m γ ε b A ≤ bound m γ ε' b' A' := by
  have hc := C_pos
  unfold bound
  gcongr

/-- Upward rounding of the analytic expression `2^86 Xγ` to six places,
as printed by `check80.py`. The lower endpoint is for the expression,
not for the divergence of a particular key. -/
def scaledUpper : Degree → ℕ
  | .n512 => 67354490337
  | .n1024 => 458393889317

/-- Enclose the expression at the published values of `b`, `A` and the
degree-wide upper bound for `δσ`. -/
theorem table_six_places (dg : Degree) :
    let n := degreeN dg
    let ε := 2 * sigmaCanonBound n + sigmaCanonBound n ^ 2
    let X := bound (2*n) (directGamma dg) ε (bTable n) (aTable n)
    ((scaledUpper dg : ℝ) - 1) / (10 ^ 6 * 2 ^ 86) < X ∧
      X < (scaledUpper dg : ℝ) / (10 ^ 6 * 2 ^ 86) := by
  intro n ε X
  have hg : 0 ≤ (directGamma dg : ℝ) := Nat.cast_nonneg _
  obtain ⟨hb,ha,hd⟩ := lower_inputs dg
  have hd0 : 0 ≤ lower (dNumOf dg) := by unfold lower; positivity
  have hσ0 : 0 ≤ sigmaCanonBound n := sigmaCanonBound_nonneg _
  have hδ := Cert.Budget.sigmaCanonBound_le dg
  have he : 2 * lower (dNumOf dg) + lower (dNumOf dg)^2 ≤ ε :=
    add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) (pow_le_pow_left₀ hd0 hd 2)
  have he' : ε ≤ certEps dg := add_le_add (mul_le_mul_of_nonneg_left hδ (by norm_num))
    (pow_le_pow_left₀ hσ0 hδ 2)
  constructor
  · refine lt_of_lt_of_le ?_ (bound_mono (2*n) _ hg (by positivity) he hb ha)
    dsimp only [n]
    cases dg <;> norm_num [bound, directGamma, degreeN, C, lower, bNumOf, aNumOf, dNumOf, scaledUpper]
  · refine lt_of_le_of_lt (bound_mono (2*n) _ hg (by unfold ε; positivity) he'
      (Cert.Budget.bTable_le dg) (Cert.Budget.aTable_le dg)) ?_
    dsimp only [n]
    cases dg <;> norm_num [bound, C, directGamma, degreeN, certEps,
      certB, certA, certDelta, bNumOf, aNumOf, dNumOf, scaledUpper]

/-- With the published inputs b, A and δσ, the printed X̂ is the least
multiple of 2⁻⁸⁶ above the analytic expression. This claim concerns the
table evaluation, not the optimality of any divergence upper bound. -/
theorem table_rounding (dg : Degree) :
    let n := degreeN dg
    let ε := 2 * sigmaCanonBound n + sigmaCanonBound n ^ 2
    let X := bound (2*n) (directGamma dg) ε (bTable n) (aTable n)
    ((xNum dg : ℝ)-1) / 2 ^ 86 < X ∧ X ≤ xHat dg := by
  intro n ε X
  obtain ⟨hlo, hhi⟩ := table_six_places dg
  have h1 : ((xNum dg : ℝ) - 1) / 2 ^ 86 ≤
      ((scaledUpper dg : ℝ) - 1) / (10 ^ 6 * 2 ^ 86) := by
    cases dg <;> norm_num [scaledUpper, xNum]
  have h2 : (scaledUpper dg : ℝ) / (10 ^ 6 * 2 ^ 86) ≤ xHat dg := by
    cases dg <;> norm_num [scaledUpper, xHat, xNum]
  exact ⟨h1.trans_lt hlo, hhi.le.trans h2⟩

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ}
  {S : Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
  {h : Fin n → ℕ} {t : Storage.ExpandedKey}

/-- Full Gaussian transition law written in reciprocal fixed-point units.
This is the interface to the two sampler comparisons. -/
theorem vKernel_eq (S : Tables) (t : Storage.ExpandedKey) (tg : Target) (p : List ℤ) :
    vKernel S t tg p = gaussPMF ((fxCenter S t tg p : ℝ) / 2 ^ 64)
      ((t.leaves.getD (stepSlot t.n p.length) 0 : ℝ) / 2 ^ 64) := by
  unfold vKernel storedSigma
  rw [one_div_div]

/-- Exact density of V under the computed parameters. -/
theorem distV_dens (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target) :
    dens (distV S t tg) = seqDens (fullKernel (adaptiveData S t f g F G tg)) (2*n) [] := by
  funext p
  unfold distV
  rw [seqDist_toReal, tn_eq hS]
  refine seqDens_congr _ _ _ _ _ (fun hh hl => ?_)
  funext z
  have hwidth := (k_sigma_le hS hh.length (by simpa using hl)).1
  exact gaussPMF_dens _ _ (one_div_ne_zero hwidth.ne') z

/-- Every integer can occur at a prefix of the correct length in V. -/
theorem vKernel_support (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (p : List ℤ) (hp : p.length < 2*n) (z : ℤ) :
    z ∈ (vKernel S t tg p).support :=
  k4_gaussPMF_support _ _ (one_div_ne_zero (k_sigma_le hS p.length hp).1.ne') z

/-- V is absolutely continuous with respect to the ideal law P. -/
theorem distV_support (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target) :
    (distV S t tg).support ⊆ (distP f g F G tg).support := by
  unfold distV distP
  rw [tn_eq hS]
  refine k4_seqDist_support_mono _ _ _ _ (fun hh hl => ?_)
  intro z _
  simp only [walkKernel, pLeaf]
  have hs := adaptive_s_pos hS tg hh (by simpa using hl)
  exact k4_gaussPMF_support _ _ (one_div_ne_zero hs.ne') z

/-- The two laws have the same support, including arbitrarily large residuals. -/
theorem distV_support_eq (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) : (distV S t tg).support = (distP f g F G tg).support := by
  refine Set.Subset.antisymm (distV_support hS tg) ?_
  unfold distV distP
  rw [tn_eq hS]
  exact k4_seqDist_support_mono _ _ _ _ fun hh hl z _ =>
    vKernel_support hS tg hh (by simpa using hl) z

/-- Every integer path of length 2n occurs in both experiments. -/
theorem all_integer_paths (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) :
    (distV S t tg).support = {z | z.length = 2*n} ∧
      (distP f g F G tg).support = {z | z.length = 2*n} := by
  rw [← distV_support_eq hS tg, and_self]
  unfold distV
  rw [tn_eq hS]
  apply support_of_positive
  intro p hp z
  exact lt_of_le_of_ne ENNReal.toReal_nonneg
    (Ne.symm ((dens_ne_zero_iff _ _).2 (vKernel_support hS tg p hp z)))

/-- Apply the full-support comparison to every target of an admitted key.
The coefficients of the center bound were selected before the target. -/
theorem candidate_tree_analytic (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) :
    let γ : ℝ := directGamma (degOf n)
    let ε := 2 * sigmaCanonBound n + sigmaCanonBound n ^ 2
    Summable (fun z => dens (distV S t tg) z ^ γ * dens (distP f g F G tg) z ^ (1-γ)) ∧
      renyiNatPMF γ (distV S t tg) (distP f g F G tg) ≤
        bound (2*n) γ ε (bTable n) (aTable n) := by
  intro γ ε
  obtain ⟨a,ha,hA,hW⟩ := adaptive_W hS
  obtain ⟨hg,he,hsmall⟩ := tree_conditions n hS.key.deg
  have hb : 0 ≤ bTable n := by unfold bTable; split_ifs <;> positivity
  unfold renyiNatPMF
  rw [distV_dens hS tg, distP_dens hS tg]
  exact sequential_gaussians (adaptiveData S t f g F G tg) (2*n) γ ε
    (bTable n) (aTable n) a hg hb (fun i _ => ha i) hA
    (fun p hp => (step_sigma hS p.length hp).1) (adaptive_s_pos hS tg)
    (adaptive_R0 hS tg) (hW tg) he hsmall

/-- Pass from the analytic bound to the certified table entry in nats. -/
theorem candidate_tree_comparison (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) :
    let γ : ℝ := directGamma (degOf n)
    Summable (fun z => dens (distV S t tg) z ^ γ * dens (distP f g F G tg) z ^ (1-γ)) ∧
      renyiNatPMF γ (distV S t tg) (distP f g F G tg) ≤ xHat (degOf n) := by
  obtain ⟨hsum, hbound⟩ := candidate_tree_analytic hS tg
  have hround := (table_rounding (degOf n)).2
  rw [degreeN_degOf n hS.key.deg] at hround
  exact ⟨hsum, hbound.trans hround⟩

/-- The candidate likelihood moment sums over ℤ^(2n), including tails
outside every finite set of sampler offsets. -/
theorem candidate_tree_summable (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) :
    Summable (fun z => dens (distV S t tg) z ^ (directGamma (degOf n) : ℝ) *
      dens (distP f g F G tg) z ^ (1 - (directGamma (degOf n) : ℝ))) :=
  (candidate_tree_comparison hS tg).1

/-- Dγ(V ∥ P) ≤ X̂γ in nats for a complete candidate, either feature. -/
theorem candidate_tree_renyi (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) :
    renyiNatPMF (directGamma (degOf n)) (distV S t tg) (distP f g F G tg) ≤ xHat (degOf n) :=
  (candidate_tree_comparison hS tg).2

/-- The same comparison after applying the common candidate map. The map
may return rejection, arithmetic failure or a signature. -/
theorem candidate_output_renyi (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) :
    renyiNatPMF (directGamma (degOf n)) (attV S t st) (Theorem5.attP S t f g F G st) ≤
      xHat (degOf n) :=
  (renyiNatPMF_map_le (order_gt (degOf n)) (SignAttempt.candidateMap S t st) _ _
    (distV_support hS st.tg) (candidate_tree_summable hS st.tg)).trans
    (candidate_tree_renyi hS st.tg)

end FalconQ64.Math.FullGaussian
