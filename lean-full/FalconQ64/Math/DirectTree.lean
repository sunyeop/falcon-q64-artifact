/-
Finite-support comparison for the earlier analysis. The full paper
uses `Math/FullGaussianTree.lean` on all integer histories.

The unit-weight tree theorem of the direct signer. `V1` (`Spec.DirectSigner.distV1`) is the Gaussian at the computed
fixed-point center and the stored standard deviation conditioned on the forty offsets `⌊c⌋ + [-19, 20]`, i.e.
the `vKernel` of the finite-support comparison with all weights equal to one
(`Spec.DirectSigner.directTreeData`). The proof applies
`Math.Adaptive.bounded_adaptive_moment_common_tail` with the weight hypothesis `exp(-ℓ) ≤ w ≤ 1`
discharged by `exp(-ℓ) ≤ 1 = w` (`ℓ ≥ 0`); every other hypothesis (centers, standard deviations, tails,
`W ≤ b + Σ aᵢxᵢ²`, the residual bound 16) only reads the fields `S, t, c, s, c0`, which are those of
`adaptiveData`, and is discharged by the lemmas of `Math.CandidateDist` (`adaptive_W`, `adaptive_R`,
`adaptive_sigma`, `adaptive_tilt`, `adaptive_residual16`, `adaptive_s_pos`). The numbers at the order
`γ = directGamma` (5120 / 1664) are `Cert.DirectTreeBound.tree_certificate` (common tail at the
order `γ`).

Main statements:
* `distV1_dens`: the path density of `distV1` is `seqDens (directTreeData …).vKernel (2n) []`.
* `candidate_tree_renyi_unit`: `D_γ(V1‖P) ≤ boundedBound (2n) 16` (nats) for a candidate.
* `direct_transcript_V1P`: the transcript bound of `theorem5_direct_rust` (3), second half, at the
  certified `γ = directGamma`, `X̂_γ = directXNum / 2^180`:
  `D_γ(V1^N‖P^N) ≤ directT n N = N X̂_γ / ln 2` bits for salted attempts (`saltAtt`: a fresh
  uniform salt per attempt, then the candidate at the salt's target, on both sides), any request
  rule with call contexts and any padding.
Rust: none (mathematical comparison).
-/
import FalconQ64.Spec.DirectModel
import FalconQ64.Math.DirectRetry
import FalconQ64.Cert.DirectTreeBound

set_option autoImplicit false

namespace FalconQ64.Math.DirectTree

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.WalkDist FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Math.CandidateDist FalconQ64.Math.Adaptive
open FalconQ64.Math.CenterError (bTable aTable)
open FalconQ64.Spec.DirectSigner (directTreeData v1Kernel distV1 attV1 directT directGamma directXNum
  saltAtt AttemptCtx)
open scoped ENNReal

/-! ### `normalizeOr` of a finitely supported real weight -/

/-- Density of the normalisation of a nonnegative real weight vanishing off a finite set `s`
with positive total mass on `s`. -/
theorem dens_normalizeOr_finset {α : Type} (w : α → ℝ) (s : Finset α) (d : α)
    (hw0 : ∀ z, 0 ≤ w z) (hws : ∀ z, z ∉ s → w z = 0) (hpos : 0 < ∑ y ∈ s, w y) (z : α) :
    dens (normalizeOr (fun y => ENNReal.ofReal (w y)) d) z = w z / ∑ y ∈ s, w y := by
  have htot : ∑' y, ENNReal.ofReal (w y) = ENNReal.ofReal (∑ y ∈ s, w y) := by
    rw [tsum_eq_sum (s := s) (fun b hb => by rw [hws b hb, ENNReal.ofReal_zero]),
      ENNReal.ofReal_sum_of_nonneg (fun y _ => hw0 y)]
  unfold normalizeOr dens
  rw [dite_eq_left ⟨by rw [htot]; exact (ENNReal.ofReal_pos.2 hpos).ne', by rw [htot]; simp⟩,
    PMF.normalize_apply, htot, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hw0 z),
    ENNReal.toReal_ofReal hpos.le, div_eq_mul_inv]

/-- The support of such a normalisation lies in `s` (or is the default point). -/
theorem normalizeOr_support_finite {α : Type} (f : α → ℝ≥0∞) (d : α) (s : Finset α)
    (hs : ∀ z, z ∉ s → f z = 0) : (normalizeOr f d).support.Finite := by
  classical
  unfold normalizeOr
  split_ifs with h
  · refine (s.finite_toSet).subset fun z hz => ?_
    rw [PMF.support_normalize] at hz
    by_contra hzs
    exact hz (hs z hzs)
  · rw [PMF.support_pure]; exact Set.finite_singleton _

/-! ### `V1`'s density -/

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- The unit-weight data has the fields `S, t, c, s, c0` of `adaptiveData`. -/
theorem directTreeData_S (S : Tables) (t : Storage.ExpandedKey) (f g F G : Poly n) (tg : Target) :
    (directTreeData S t f g F G tg).S = (adaptiveData S t f g F G tg).S := rfl

/-- `V1`'s weight at a prefix of length `< 2n`: positive exactly on the forty integers. -/
theorem vWeight_unit (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (hh : List ℤ) (hl : hh.length < 2 * n) :
    (∀ z, 0 ≤ (directTreeData S t f g F G tg).vWeight hh z) ∧
    (∀ z, z ∉ (directTreeData S t f g F G tg).S hh →
      (directTreeData S t f g F G tg).vWeight hh z = 0) ∧
    (∀ z, z ∈ (directTreeData S t f g F G tg).S hh →
      (directTreeData S t f g F G tg).vWeight hh z =
        discreteGaussian ((fxCenter S t tg hh : ℝ) / 2 ^ 64) (1 / storedSigma t hh.length) z ∧
      0 < (directTreeData S t f g F G tg).vWeight hh z) ∧
    0 < ∑ y ∈ (directTreeData S t f g F G tg).S hh, (directTreeData S t f g F G tg).vWeight hh y := by
  have hσ := (k_sigma_le hS hh.length hl).1
  have hG : ∀ y, 0 < discreteGaussian ((fxCenter S t tg hh : ℝ) / 2 ^ 64)
      (1 / storedSigma t hh.length) y :=
    fun y => discreteGaussian_pos (one_div_pos.2 hσ).ne' y
  have hin : ∀ z, z ∈ (directTreeData S t f g F G tg).S hh →
      (directTreeData S t f g F G tg).vWeight hh z =
        discreteGaussian ((fxCenter S t tg hh : ℝ) / 2 ^ 64) (1 / storedSigma t hh.length) z := by
    intro z hz
    unfold PrefixData.vWeight
    rw [ite_eq_left hz]
    show 1 * _ = _
    rw [one_mul]; rfl
  have hout : ∀ z, z ∉ (directTreeData S t f g F G tg).S hh →
      (directTreeData S t f g F G tg).vWeight hh z = 0 := by
    intro z hz
    unfold PrefixData.vWeight
    rw [ite_eq_right hz]
  refine ⟨fun z => ?_, hout, fun z hz => ⟨hin z hz, by rw [hin z hz]; exact hG z⟩, ?_⟩
  · by_cases hz : z ∈ (directTreeData S t f g F G tg).S hh
    · rw [hin z hz]; exact (hG z).le
    · rw [hout z hz]
  · rw [directTreeData_S, k_sum_S]
    refine Finset.sum_pos (fun x hx => ?_) ⟨0, by simp [offsets]⟩
    have hm : baseInt S t tg hh + x ∈ (directTreeData S t f g F G tg).S hh := by
      show baseInt S t tg hh + x ∈ offsets.image (fun x => baseInt S t tg hh + x)
      exact Finset.mem_image_of_mem _ hx
    rw [hin _ hm]; exact hG _

/-- **`V1`'s path density** is `seqDens` of the unit-weight kernel. -/
theorem distV1_dens (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target) :
    dens (distV1 S t f g F G tg) = seqDens (directTreeData S t f g F G tg).vKernel (2 * n) [] := by
  funext p
  unfold distV1
  rw [seqDist_toReal, tn_eq hS]
  refine seqDens_congr _ _ _ _ _ fun hh hl => ?_
  funext z
  have hl' : hh.length < 2 * n := by simpa using hl
  obtain ⟨h0, hout, -, hpos⟩ := vWeight_unit hS tg hh hl'
  exact dens_normalizeOr_finset _ _ 0 h0 hout hpos z

/-- `V1`'s kernel has finite support (the forty integers). -/
theorem v1Kernel_finite (S : Tables) (t : Storage.ExpandedKey) (f g F G : Poly n) (tg : Target)
    (hh : List ℤ) : (v1Kernel S t f g F G tg hh).support.Finite := by
  refine normalizeOr_support_finite _ 0 ((directTreeData S t f g F G tg).S hh) fun z hz => ?_
  unfold PrefixData.vWeight
  rw [ite_eq_right hz, ENNReal.ofReal_zero]

theorem distV1_finite (S : Tables) (t : Storage.ExpandedKey) (f g F G : Poly n) (tg : Target) :
    (distV1 S t f g F G tg).support.Finite :=
  k4_seqDist_finite _ (v1Kernel_finite S t f g F G tg) _ _

/-- `V1 ≪ P` (the ideal distribution has full support on paths of length `2n`). -/
theorem distV1_support (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target) :
    (distV1 S t f g F G tg).support ⊆ (distP f g F G tg).support := by
  unfold distV1 distP
  rw [tn_eq hS]
  refine k4_seqDist_support_mono _ _ _ _ fun hh hl => ?_
  intro z _
  simp only [walkKernel, pLeaf]
  have hs := adaptive_s_pos hS tg hh (by simpa using hl)
  exact k4_gaussPMF_support _ _ (one_div_ne_zero hs.ne') z

/-! ### The unit-weight tree theorem -/

/-- **Unit-weight tree theorem** (finite support, `w = 1` and bounded residuals): for constants
satisfying `AdaptiveGeometry` and the common-tail and smallness conditions,
`D_γ(V1‖P) ≤ boundedBound (2n) 16` nats for a candidate. -/
theorem candidate_tree_renyi_unit (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (k : Consts) (hk : AdaptiveGeometry n k) (hcommon : k.τ / (1 - k.τ) ≤ k.tStar)
    (hsmall : k.γ * (k.γ - 1) / 2 * k.boundedY (2 * n) (k.boundedU 16) < 1) :
    renyiNatPMF k.γ (distV1 S t f g F G tg) (distP f g F G tg) ≤ k.boundedBound (2 * n) 16 := by
  obtain ⟨a, ha, hA, hW⟩ := adaptive_W hS
  have hb0 : 0 ≤ bTable n := by unfold bTable; split_ifs <;> positivity
  have he0 : 0 ≤ scalarE := by unfold scalarE; positivity
  have he : scalarE < 1 := by
    unfold scalarE
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hl0 : 0 ≤ k.ℓ := by
    have h1 : Real.log (1 - scalarE) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    linarith [hk.ell_ge]
  have hexp : Real.exp (-k.ℓ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set X := directTreeData S t f g F G tg with hX
  have hm := bounded_adaptive_moment_common_tail k X (2 * n) a 16
    hk.gamma_gt hk.tau_nonneg hk.tau_lt hk.K_ge (le_trans hb0 hk.b_ge) ha (le_trans hA hk.A_ge)
    hk.D_pos (by norm_num) hsmall
    ((neg_log_one_sub_le_div hk.tau_nonneg le_rfl hk.tau_lt).trans hcommon)
    (fun p _ _ z _ => ⟨hexp, le_rfl⟩)
    (fun p hp _ => adaptive_s_pos hS tg p hp)
    (fun p hp _ => adaptive_R hS tg k hk p hp)
    (fun p hp _ v hv0 hv => adaptive_sigma hS tg k hk p hp v hv0 hv)
    (fun p hp hsupp v hv0 hv => adaptive_tilt hS tg k hk p hp hsupp v hv0 hv)
    (fun p hp _ => le_trans (hW tg p hp)
      (by show _ ≤ k.b + (adaptiveData S t f g F G tg).quad a p; linarith [hk.b_ge]))
    (adaptive_residual16 hS tg)
  unfold renyiNatPMF
  rw [distV1_dens hS tg, distP_dens hS tg]
  exact hm

/-! ### Candidate distributions -/

theorem attV1_finite (S : Tables) (t : Storage.ExpandedKey) (f g F G : Poly n) (st : SignTarget) :
    (attV1 S t f g F G st).support.Finite := by
  unfold attV1; rw [PMF.support_map]; exact (distV1_finite S t f g F G st.tg).image _

theorem attV1_support (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (st : SignTarget) :
    (attV1 S t f g F G st).support ⊆ (Theorem5.attP S t f g F G st).support := by
  unfold attV1 Theorem5.attP
  rw [PMF.support_map, PMF.support_map]
  exact Set.image_mono (distV1_support hS st.tg)

/-! ### Transcript (`theorem5_direct_rust` (3), second bound) -/

/-- **`D_γ(V1^N‖P^N) ≤ T = N X̂_γ / ln 2` bits** (`γ = directGamma`) on the observed transcript of
salted attempts (`saltAtt`, the same fresh-salt rule on both sides), for every request rule with
call contexts, padding and number `N` of attempts. -/
theorem direct_transcript_V1P (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome) (N : ℕ) :
    renyiBitPMF (directGamma (degOf n)) (transcriptDist req (saltAtt (attV1 S t f g F G)) pad N)
        (transcriptDist req (saltAtt (Theorem5.attP S t f g F G)) pad N) ≤ directT n N := by
  let k := Cert.DirectTreeBound.consts (degOf n)
  obtain ⟨hsmall, hX0, hupper⟩ := Cert.DirectTreeBound.tree_certificate n hS.key.deg
  have hk := Cert.DirectTreeBound.geometry n hS.key.deg
  have hγ : (1 : ℝ) < k.γ := hk.gamma_gt
  have hb : ∀ st, renyiNatPMF k.γ (attV1 S t f g F G st) (Theorem5.attP S t f g F G st) ≤
      k.boundedBound (2 * n) 16 := fun st => by
    unfold attV1 Theorem5.attP
    exact (renyiNatPMF_map_le hγ _ _ _ (distV1_support hS st.tg)
      (k4_summable_of_finite _ _ (distV1_finite S t f g F G st.tg) (by linarith))).trans
      (candidate_tree_renyi_unit hS st.tg k hk le_rfl hsmall)
  have h1 := DirectRetry.transcript_saltAtt_renyiBit_le (attV1 S t f g F G)
    (Theorem5.attP S t f g F G) hγ hX0 (attV1_support hS) (attV1_finite S t f g F G) hb req pad N
  change renyiBitPMF (directGamma (degOf n)) _ _ ≤ (N : ℝ) * k.boundedBound (2 * n) 16 / Real.log 2
    at h1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine h1.trans ?_
  show (N : ℝ) * k.boundedBound (2 * n) 16 / Real.log 2 ≤
    N * ((directXNum (degOf n) : ℝ) / 2 ^ 180) / Real.log 2
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg N)) hlog.le

end FalconQ64.Math.DirectTree
