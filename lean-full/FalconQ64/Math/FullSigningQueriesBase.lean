/-
Full paper b4413e1, probability preservation and signing-query comparison.
The only per-target inputs are the two moment comparisons. They concern
paths on ℤ, including the intermediate Gaussian with infinite support.
-/
import FalconQ64.Cert.FullQueryLoss
import FalconQ64.Math.FullProbability
import FalconQ64.Math.FullQueryTail
import FalconQ64.Math.FullRetryBase
import FalconQ64.Math.QueryBudget

set_option autoImplicit false

namespace FalconQ64.Math.FullSigningQueries

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Math.CandidateDist (degOf)
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open FalconQ64.Math.FullTransfer (Comparison beta_gt gamma_gt xHat_nonneg)
open FalconQ64.Math.SigningQueries
open FalconQ64.Cert.QueryLoss (attemptLimit)
open FalconQ64.Cert.FullQueryLoss

variable {Ω : Type} {n : ℕ}

abbrev PathLaw := Walk.Target → PMF (List ℤ)

/-- A sampler gives a path distribution at each target. This predicate is
discharged separately for the shared and independent samplers. -/
def CandidateBound (k : ReturnedKey n) (Q : PathLaw) : Prop :=
  ∀ tg, Comparison (FullLeaf.betaN (degOf n)) (leafBudget n) (Q tg)
    (FullGaussian.distV k.S k.t tg)

/-- The intermediate sampler draws from exact Gaussians using the stored
widths and computed centers, retaining the full integer support. -/
def TreeBound (k : ReturnedKey n) : Prop :=
  ∀ st, Comparison (directGamma (degOf n)) (FullGaussian.xHat (degOf n))
    (FullGaussian.attV k.S k.t st) (Theorem5.attP k.S k.t k.f k.g k.F k.G st)

noncomputable def sampler (k : ReturnedKey n) (Q : PathLaw) : AttemptCtx → PMF CandidateOutcome :=
  saltAtt (FullRetry.attempt k Q)

noncomputable def intermediate (k : ReturnedKey n) : AttemptCtx → PMF CandidateOutcome :=
  saltAtt (FullGaussian.attV k.S k.t)

noncomputable def modular (k : ReturnedKey n) : AttemptCtx → PMF CandidateOutcome :=
  saltAtt (Theorem5.attP k.S k.t k.f k.g k.F k.G)

theorem attemptLimit_eq_window : attemptLimit = window := rfl

/-- The two conditional comparisons lift to joint experiments that retain
the key and adversary coins. N counts attempts, including retries. -/
theorem joint_bounds (μ : PMF Ω) (key : Ω → ReturnedKey n) (Q : Ω → PathLaw)
    (hQ : ∀ ω, CandidateBound (key ω) (Q ω)) (hV : ∀ ω, TreeBound (key ω))
    (req : Ω → List CandidateOutcome → AttemptCtx) (N : ℕ) :
    Comparison (directGamma (degOf n)) (N * FullGaussian.xHat (degOf n))
      (attemptExperiment μ req (fun ω => intermediate (key ω)) N)
      (attemptExperiment μ req (fun ω => modular (key ω)) N) ∧
    Comparison (FullLeaf.betaN (degOf n)) (N * leafBudget n)
      (attemptExperiment μ req (fun ω => sampler (key ω) (Q ω)) N)
      (attemptExperiment μ req (fun ω => intermediate (key ω)) N) := by
  have hγ := gamma_gt (degOf n)
  have hβ := beta_gt (degOf n)
  constructor
  · refine Comparison.joint hγ (mul_nonneg (Nat.cast_nonneg _) (xHat_nonneg _)) μ _ _ ?_
    intro ω
    exact FullTransfer.transcript hγ (xHat_nonneg _) (hV ω)
      (some ∘ req ω) .arithmeticFailure N
  · refine Comparison.joint hβ (mul_nonneg (Nat.cast_nonneg _) (leafBudget_nonneg n)) μ _ _ ?_
    intro ω
    have ha (st : SignTarget) : Comparison (FullLeaf.betaN (degOf n)) (leafBudget n)
        (FullRetry.attempt (key ω) (Q ω) st) (FullGaussian.attV (key ω).S (key ω).t st) :=
      (hQ ω st.tg).map hβ (candidateMap (key ω).S (key ω).t st)
    exact FullTransfer.transcript hβ (leafBudget_nonneg n) ha
      (some ∘ req ω) .arithmeticFailure N

/-- Lemma 1 with an arbitrary extra ideal probability mass. The event may
depend on the key and coins as well as on the transcript. -/
theorem probability_preservation {ι : Type} {γ β X Y p : ℝ}
    {Q V P : PMF ι} (hγ : 1 < γ) (hβ : 1 < β)
    (hVP : Comparison γ X V P) (hQV : Comparison β Y Q V)
    (F : Set ι) (hP : prob P F ≤ p) :
    prob Q F ≤ (2 : ℝ)^((1 - 1 / β) * (Y / Real.log 2) +
        (1 - 1 / β) * (1 - 1 / γ) * (X / Real.log 2)) *
      p^((1 - 1 / γ) * (1 - 1 / β)) := by
  exact probability_preservation_bits hγ hβ hVP.support hQV.support hVP.summable hQV.summable
    hVP.bits hQV.bits F hP

/-- Reconcile the integer ideal oracle with the modular output map of the
three compared laws, for arbitrary numbers of attempts. -/
theorem reconstruction_coupling (μ : PMF Ω) (key : Ω → ReturnedKey n)
    (req : Ω → List CandidateOutcome → AttemptCtx) (N : ℕ)
    (E : Set (Ω × List CandidateOutcome)) :
    prob (attemptExperiment μ req (fun ω => modular (key ω)) N) E ≤
      prob (attemptExperiment μ req (fun ω => idealAttempt (key ω)) N) E + N * directEps n := by
  apply integer_reference_coupling μ (fun ω => some ∘ req ω)
    (fun ω => modular (key ω)) (fun ω => idealAttempt (key ω))
    .arithmeticFailure N E (eps_nonneg n)
  intro ω ctx
  exact DirectRetry.saltAtt_tv_le _ _ (eps_nonneg n)
    (fun st => IntegerReference.attP_attInt_tv (key ω).setup st) ctx

/-- A bound on the ideal event including the retry tail, followed by the
integer-reconstruction correction and the two comparisons. -/
theorem event_bound (μ : PMF Ω) (key : Ω → ReturnedKey n) (Q : Ω → PathLaw)
    (hQ : ∀ ω, CandidateBound (key ω) (Q ω)) (hV : ∀ ω, TreeBound (key ω))
    (req : Ω → List CandidateOutcome → AttemptCtx) (E : Set (Ω × List CandidateOutcome))
    (lam : ℝ)
    (hideal : prob (attemptExperiment μ req (fun ω => idealAttempt (key ω)) window) E ≤
      (2 : ℝ)^(-lam) + (2 : ℝ)^(-(512 : ℝ))) :
    prob (attemptExperiment μ req (fun ω => sampler (key ω) (Q ω)) window) E ≤
      (2 : ℝ)^(-(lam - queryLoss n lam)) := by
  have hP := (reconstruction_coupling μ key req window E).trans
    (add_le_add hideal le_rfl)
  rw [add_assoc] at hP
  obtain ⟨hVP, hQV⟩ := joint_bounds μ key Q hQ hV req window
  have hγ := gamma_gt (degOf n)
  have hβ := beta_gt (degOf n)
  exact (probability_preservation hγ hβ hVP hQV E hP).trans
    (exponent_bound hγ hβ (eps_nonneg n))

/-- Adaptive comparison. The query count includes completed failures.
The finite comparison is stopped at N attempts or at possible counter
exhaustion. The extra length L is arbitrary, and a stopped prefix is
always charged to the implementation. -/
theorem query_forgery_bound_of_comparisons (μ : PMF Ω) (key : Ω → ReturnedKey n)
    (Q : Ω → PathLaw) (hQ : ∀ ω, CandidateBound (key ω) (Q ω))
    (hV : ∀ ω, TreeBound (key ω)) (req : Ω → List CandidateOutcome → AttemptCtx)
    (hretry : ∀ ω hist, prob (idealAttempt (key ω) (req ω hist)) {.retry} ≤ 11/5000)
    (L : ℕ) (F : Set (Ω × List CandidateOutcome)) (lam : ℝ)
    (hideal : prob (attemptExperiment μ req (fun ω => idealAttempt (key ω)) attemptLimit)
      (timelyEvent F) ≤ (2 : ℝ)^(-lam)) :
    prob (attemptExperiment μ req (fun ω => sampler (key ω) (Q ω)) (attemptLimit + L))
      (withLimitEvents F) ≤ (2 : ℝ)^(-(lam - queryLoss n lam)) := by
  have hb : prob (attemptExperiment μ req (fun ω => idealAttempt (key ω)) attemptLimit)
      excessRetries ≤ (2 : ℝ)^(-(512 : ℝ)) := (retry_tail_lt μ (fun ω => some ∘ req ω)
      (fun ω => idealAttempt (key ω)) (by
    intro ω hist ctx he
    cases Option.some.inj he
    exact hretry ω hist)).le
  have hu := (TargetCoset.a6_prob_union _ (timelyEvent F) excessRetries).trans
    (add_le_add hideal hb)
  exact (QueryPrefix.experiment_prefix_cover μ (fun ω => some ∘ req ω)
    (fun ω => sampler (key ω) (Q ω)) .arithmeticFailure attemptLimit L
    (withLimitEvents F) (timelyEvent F) excessRetries (limit_event_cover F)).trans
      (event_bound μ key Q hQ hV req (timelyEvent F ∪ excessRetries) lam hu)

end FalconQ64.Math.FullSigningQueries
