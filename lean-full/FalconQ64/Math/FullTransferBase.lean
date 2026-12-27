/-
Full paper b4413e1, § "Comparing transcripts for a fixed number of attempts".
The intermediate experiment has Gaussian support on all of ℤ. Summability
of the likelihood moment must survive projection, a fresh salt and any
adaptively selected sequence of requests.
-/
import FalconQ64.Math.DirectRetry

set_option autoImplicit false

namespace FalconQ64.Math.FullTransfer

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (saltAtt saltLen AttemptCtx)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.Output (CandidateOutcome)

/-- An order-`α` comparison in nats, with both side conditions required for
the likelihood moment. Neither law is required to have finite support. -/
structure Comparison {ι : Type} (α X : ℝ) (Q P : PMF ι) : Prop where
  support : Q.support ⊆ P.support
  summable : Summable fun z => dens Q z ^ α * dens P z ^ (1 - α)
  renyi : renyiNatPMF α Q P ≤ X

namespace Comparison

variable {ι κ : Type} {α X : ℝ} {Q P : PMF ι}

theorem bits (c : Comparison α X Q P) :
    renyiBitPMF α Q P ≤ X / Real.log 2 :=
  div_le_div_of_nonneg_right c.renyi (Real.log_nonneg (by norm_num))

theorem moment (c : Comparison α X Q P) (hα : 1 < α) :
    likMoment α (dens Q) (dens P) ≤ Real.exp ((α - 1) * X) :=
  moment_le_of_renyiNatT hα _ _ (likMoment_pos hα _ _ (dens_isProb Q)
    (dens_isProb P).nonneg (absCont_of_support Q P c.support) c.summable) c.renyi

theorem mono {Y : ℝ} (c : Comparison α X Q P) (h : X ≤ Y) :
    Comparison α Y Q P := ⟨c.support, c.summable, c.renyi.trans h⟩

/-- A common output map, including candidates whose range check fails. -/
theorem map (c : Comparison α X Q P) (hα : 1 < α) (f : ι → κ) :
    Comparison α X (Q.map f) (P.map f) where
  support := by rw [PMF.support_map, PMF.support_map]; exact Set.image_mono c.support
  summable := DirectRetry.map_moment_summable hα f Q P c.support c.summable
  renyi := (renyiNatPMF_map_le hα f Q P c.support c.summable).trans c.renyi

theorem refl (hα : 1 < α) (hX : 0 ≤ X) (μ : PMF ι) : Comparison α X μ μ := by
  obtain ⟨hs, he⟩ := DirectRetry.likMoment_self (by linarith : α ≠ 0) μ
  refine ⟨Set.Subset.rfl, hs, ?_⟩
  unfold renyiNatPMF renyiNatT
  rwa [he, Real.log_one, zero_div]

/-- A common preliminary draw followed by conditional comparisons. The
joint bound on the two-step law also proves summability after projection. -/
theorem bind (hα : 1 < α) (hX : 0 ≤ X) (μ : PMF ι) (q p : ι → PMF κ)
    (c : ∀ i, Comparison α X (q i) (p i)) :
    Comparison α X (μ.bind q) (μ.bind p) := by
  have hac := fun i => (c i).support
  have hs := fun i => (c i).summable
  have hb := fun i (_ : i ∈ μ.support) => (c i).renyi
  refine ⟨DirectRetry.bind_support_mono μ q p (fun i _ => hac i), ?_,
    DirectRetry.renyiNatPMF_bind_le μ q p hα hX hac hs hb⟩
  obtain ⟨i, _⟩ := μ.support_nonempty
  obtain ⟨o, _⟩ := (q i).support_nonempty
  rw [← DirectRetry.mixKernel_map μ q o, ← DirectRetry.mixKernel_map μ p o]
  exact DirectRetry.map_moment_summable hα _ _ _
    (DirectRetry.seqDist_support_mono _ _ (DirectRetry.mixKernel_support_mono μ q p hac) 2 [])
    (DirectRetry.mix_joint_summable μ q p hα hac hs hb)

/-- Compare joint laws, retaining the key and coins along with the transcript. -/
theorem joint (hα : 1 < α) (hX : 0 ≤ X) (μ : PMF ι) (q p : ι → PMF (List κ))
    (c : ∀ i, Comparison α X (q i) (p i)) :
    Comparison α X (experiment μ q) (experiment μ p) :=
  bind hα hX μ _ _ fun i => (c i).map hα (Prod.mk i)

/-- Sequential composition with hypotheses on reachable prefixes. Summability
is derived by bounding every finite partial sum, including for countable laws. -/
theorem seq_on (hα : 1 < α) (hX : 0 ≤ X) (q p : Kernel ι) (m : ℕ) (pre : List ι)
    (hac : ∀ h, (q h).support ⊆ (p h).support)
    (hs : ∀ h, Summable fun z => dens (q h) z ^ α * dens (p h) z ^ (1 - α))
    (hc : ∀ h : List ι, h.length < m → Supported (fun g => (q g).support) pre h →
      Comparison α X (q (pre ++ h)) (p (pre ++ h))) :
    Comparison α (m * X) (seqDist q m pre) (seqDist p m pre) := by
  have hstep := fun h hl hp => (hc h hl hp).moment hα
  refine ⟨DirectRetry.seqDist_support_mono q p hac m pre, ?_,
    renyiNatPMF_seqDist_le hα hX q p m pre hs hstep⟩
  rw [seqDist_dens_eq, seqDist_dens_eq]
  refine summable_of_sum_le
    (c := ∏ _i ∈ Finset.range m, Real.exp ((α - 1) * X))
    (fun z => mul_nonneg
      (Real.rpow_nonneg (seqDens_nonneg _ (fun _ _ => ENNReal.toReal_nonneg) m pre z) _)
      (Real.rpow_nonneg (seqDens_nonneg _ (fun _ _ => ENNReal.toReal_nonneg) m pre z) _)) ?_
  exact partial_moment_le α (by linarith) (fun h => dens (q h)) (fun h => dens (p h))
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg)
    hs m pre (fun _ => Real.exp ((α - 1) * X)) (fun _ => (Real.exp_pos _).le)
    (by rw [dens_support_eq]; exact hstep)

/-- Uniform conditional comparisons imply the joint path comparison. -/
theorem seq (hα : 1 < α) (hX : 0 ≤ X) (q p : Kernel ι) (m : ℕ) (pre : List ι)
    (hc : ∀ h, Comparison α X (q h) (p h)) :
    Comparison α (m * X) (seqDist q m pre) (seqDist p m pre) :=
  seq_on hα hX q p m pre (fun h => (hc h).support) (fun h => (hc h).summable)
    (fun h _ _ => hc (pre ++ h))

end Comparison

variable {α X : ℝ} {attQ attP : SignTarget → PMF CandidateOutcome}

/-- Uniform, fresh 40-byte salts, retaining the same deterministic rejection
on both sides when a context supplies no target. -/
theorem salted (hα : 1 < α) (hX : 0 ≤ X) (hc : ∀ st, Comparison α X (attQ st) (attP st))
    (ctx : AttemptCtx) : Comparison α X (saltAtt attQ ctx) (saltAtt attP ctx) := by
  rw [DirectRetry.saltAtt_eq, DirectRetry.saltAtt_eq]
  refine Comparison.bind hα hX _ _ _ fun salt => ?_
  unfold DirectRetry.saltKernel
  split
  · exact hc _
  · exact Comparison.refl hα hX _

/-- `N` is the number of candidate attempts. The request may depend on the
entire earlier attempt history. After stopping, the same value pads each law. -/
theorem transcript (hα : 1 < α) (hX : 0 ≤ X)
    (hc : ∀ st, Comparison α X (attQ st) (attP st))
    (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome) (N : ℕ) :
    Comparison α (N * X) (transcriptDist req (saltAtt attQ) pad N)
      (transcriptDist req (saltAtt attP) pad N) := by
  unfold transcriptDist
  refine Comparison.seq hα hX _ _ N [] fun h => ?_
  cases e : req h with
  | none =>
    rw [attemptKernel_stop _ _ _ h e, attemptKernel_stop _ _ _ h e]
    exact Comparison.refl hα hX _
  | some ctx =>
    rw [attemptKernel_some _ _ _ h ctx e, attemptKernel_some _ _ _ h ctx e]
    exact salted hα hX hc ctx

end FalconQ64.Math.FullTransfer
