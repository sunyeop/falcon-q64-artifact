/-
The signing-query comparison uses the first 2^64 completed calls.
The environment contains the signing key and the adversary's coins.
A caller that stops early can ignore all subsequent replies. The ideal
experiment pays for exceeding the attempt limit or reaching the last
counter value within a call.
-/
import FalconQ64.Cert.QueryLoss
import FalconQ64.Math.DirectBlockClosed
import FalconQ64.Math.QueryPrefix
import FalconQ64.Math.QueryUniformHash
import FalconQ64.Math.QueryArithmetic
import FalconQ64.Math.QueryTail

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace FalconQ64.Math.SigningQueries

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Cert.QueryLoss

/-- Maximum number of signing queries, including calls that return failure. -/
def queryLimit : ℕ := 2^64

/-- Exponential Markov bound at 11/10. Use logarithms to avoid evaluating
powers with an exponent larger than 2^64. -/
theorem retry_moment_bound :
    (1 + 11 / 50000 : ℝ)^attemptLimit ≤
    (2 : ℝ)^(-(512 : ℝ)) * (11 / 10 : ℝ)^(attemptLimit - queryLimit) := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_pow, Real.log_pow]
  have hu : Real.log (1 + 11 / 50000) ≤ 11 / 50000 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 11 / 50000 by norm_num)]
  have hl : 1 / 11 ≤ Real.log (11 / 10) := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (11 / 10 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [attemptLimit_eq, queryLimit]
  norm_num
  linarith

/-- Take the prefix through q completed calls, or the entire list if fewer calls finish. -/
def throughCalls : ℕ → List CandidateOutcome → List CandidateOutcome
  | 0, _ => []
  | _+1, [] => []
  | q+1, o :: xs => o :: throughCalls (if o = .retry then q+1 else q) xs

theorem throughCalls_append (q : ℕ) (xs ys : List CandidateOutcome)
    (h : q + xs.count .retry ≤ xs.length) :
    throughCalls q (xs ++ ys) = throughCalls q xs := by
  induction xs generalizing q with
  | nil =>
    have : q = 0 := by simpa using h
    simp [this, throughCalls]
  | cons x xs ih =>
    cases q with
    | zero => rfl
    | succ q =>
      simp only [List.cons_append, throughCalls]
      congr 1
      apply ih
      by_cases hx : x = .retry <;> simp [hx] at h ⊢ <;> omega

theorem throughCalls_retries_le (q : ℕ) (xs : List CandidateOutcome) :
    (throughCalls q xs).count .retry ≤ xs.count .retry := by
  induction xs generalizing q with
  | nil => cases q <;> simp [throughCalls]
  | cons x xs ih =>
    cases q with
    | zero => simp [throughCalls]
    | succ q =>
      simp only [throughCalls, List.count_cons]
      exact Nat.add_le_add_right (ih _) _

variable {Ω : Type}

/-- Either too few calls have finished or the prefix contains enough retries
to reach the final counter value within one call. Summing across calls gives
a conservative test for the latter event. -/
def limitReached (xs : List CandidateOutcome) : Prop :=
  xs.length < queryLimit + xs.count .retry ∨
    queryLimit - 1 ≤ (throughCalls queryLimit xs).count .retry

/-- Timely ideal outcomes in the event F. -/
def timelyEvent (F : Set (Ω × List CandidateOutcome)) : Set (Ω × List CandidateOutcome) :=
  {x | ¬limitReached x.2 ∧ (x.1, throughCalls queryLimit x.2) ∈ F}

/-- A conservative event for the implementation counts all runs that reach a limit. -/
def withLimitEvents (F : Set (Ω × List CandidateOutcome)) : Set (Ω × List CandidateOutcome) :=
  {x | limitReached x.2 ∨ (x.1, throughCalls queryLimit x.2) ∈ F}

def excessRetries : Set (Ω × List CandidateOutcome) :=
  {x | attemptLimit - queryLimit ≤ x.2.count .retry}

theorem limitReached_implies_excess (ω : Ω) (xs : List CandidateOutcome)
    (hlen : xs.length = attemptLimit) (hlate : limitReached xs) : (ω,xs) ∈ excessRetries := by
  change attemptLimit - queryLimit ≤ xs.count .retry
  have hsmall : attemptLimit - queryLimit ≤ queryLimit - 1 := by
    rw [attemptLimit_eq, queryLimit]; norm_num
  rcases hlate with h | h
  · omega
  · exact hsmall.trans (h.trans (throughCalls_retries_le _ _))

theorem limit_event_cover (F : Set (Ω × List CandidateOutcome)) (ω : Ω)
    (xs ys : List CandidateOutcome) (hlen : xs.length = attemptLimit)
    (h : (ω, xs ++ ys) ∈ withLimitEvents F) :
    (ω, xs) ∈ timelyEvent F ∪ excessRetries := by
  by_cases hl : limitReached xs
  · exact Or.inr (limitReached_implies_excess ω xs hlen hl)
  unfold limitReached at hl
  push Not at hl
  have he := throughCalls_append queryLimit xs ys hl.1
  change limitReached (xs ++ ys) ∨ (ω, throughCalls queryLimit (xs ++ ys)) ∈ F at h
  have hg : ¬limitReached (xs ++ ys) := by
    unfold limitReached
    rw [he, List.count_append, List.length_append]
    have := List.count_le_length (a := CandidateOutcome.retry) (l := ys)
    omega
  have hf := h.resolve_left hg
  rw [he] at hf
  exact Or.inl ⟨show ¬limitReached xs from by unfold limitReached; omega, hf⟩

noncomputable def idealAttempt {n : ℕ} (k : ForgeryBound.ReturnedKey n) :=
  saltAtt (IntegerReference.attInt k.S k.t k.f k.g k.F k.G)

noncomputable def fixedAttempt {n : ℕ} (k : ForgeryBound.ReturnedKey n) :=
  saltAtt (attQd k.S k.t)

noncomputable def attemptExperiment (μ : PMF Ω) (req : Ω → List CandidateOutcome → AttemptCtx)
    (att : Ω → AttemptCtx → PMF CandidateOutcome) (N : ℕ) :=
  experiment μ fun ω => transcriptDist (some ∘ req ω) (att ω) .arithmeticFailure N

/-- Average the conditional estimate over keys and adversary coins. -/
theorem excessRetries_le (μ : PMF Ω) (req : Ω → List CandidateOutcome → AttemptCtx)
    (att : Ω → AttemptCtx → PMF CandidateOutcome)
    (hatt : ∀ ω hist ctx, (some ∘ req ω) hist = some ctx → prob (att ω ctx) {.retry} ≤ 11/5000) :
    prob (attemptExperiment μ req att attemptLimit) excessRetries ≤ (2:ℝ)^(-(512:ℝ)) := by
  unfold attemptExperiment
  rw [prob_experiment]
  have hp := dens_isProb μ
  have ht (ω : Ω) := QueryTail.transcript_retry_tail (some ∘ req ω) (att ω)
    .arithmeticFailure attemptLimit (attemptLimit - queryLimit) (by decide)
    (hatt ω) retry_moment_bound
  have hs := hp.summable.mul_right ((2:ℝ)^(-(512:ℝ)))
  have hm (ω : Ω) := mul_le_mul_of_nonneg_left (ht ω) (hp.nonneg ω)
  have he := Summable.of_nonneg_of_le (fun ω => mul_nonneg (hp.nonneg ω)
    (prob_nonneg _ _)) hm hs
  exact (he.tsum_le_tsum hm hs).trans_eq (by rw [tsum_mul_right, hp.tsum_one, one_mul])

/-- Query-level event comparison. The hypothesis on the ideal signer need only
cover the forgeries already obtained on timely prefixes. On the fixed-point
side we count all late histories as successes for the adversary. This covers
all continuations after the comparison stops, including the final counter check.
The continuation length L is arbitrary. -/
theorem query_forgery_bound_with_margin (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (μ : PMF Ω) (key : Ω → ForgeryBound.ReturnedKey n)
    (req : Ω → List CandidateOutcome → AttemptCtx)
    (hctx : ∀ ω hist ctx, (some ∘ req ω) hist = some ctx →
      QueryRetry.RetryComparison n (prob (idealAttempt (key ω) ctx) {.retry})
        (prob (fixedAttempt (key ω) ctx) {.retry}))
    (L : ℕ) (F : Set (Ω × List CandidateOutcome))
    (lam : ℝ) (hlam : lam ≤ ForgeryBound.lamTable n)
    (hideal : prob (attemptExperiment μ req (fun ω => idealAttempt (key ω)) attemptLimit)
      (timelyEvent F) ≤ (2:ℝ)^(-lam)) :
    prob (attemptExperiment μ req (fun ω => fixedAttempt (key ω)) (attemptLimit + L))
      (withLimitEvents F) ≤ (2:ℝ)^(-(lam - (directLossLimit n - 1/8192))) := by
  have hb := excessRetries_le μ req (fun ω => idealAttempt (key ω))
    (fun ω hist ctx he => (QueryRetry.retry_le (by omega) (hctx ω hist ctx he)).1)
  have hu := (TargetCoset.a6_prob_union _ (timelyEvent F) excessRetries).trans (add_le_add hideal hb)
  have h256 : lam ≤ 256 := hlam.trans (by unfold ForgeryBound.lamTable; split <;> norm_num)
  have hI := hu.trans (ideal_with_tail lam h256)
  have hQ := DirectTransfer.direct_forgery_transfer n μ key (fun ω => some ∘ req ω)
    .arithmeticFailure attemptLimit (timelyEvent F ∪ excessRetries)
    (DirectBlockClosed.block_moment_target_holds _) (lam - 1/2^200) hI
  refine (QueryPrefix.experiment_prefix_cover μ (fun ω => some ∘ req ω)
    (fun ω => fixedAttempt (key ω)) .arithmeticFailure attemptLimit L
    (withLimitEvents F) (timelyEvent F) excessRetries (limit_event_cover F)).trans (hQ.trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  have hl := query_loss_le n hn (lam - 1/2^200) (by linarith)
  unfold directLossLimit
  linarith

/-- Conditional retry bounds from the single, bounded hash-output test. -/
theorem retry_comparison {n : ℕ} (k : ForgeryBound.ReturnedKey n) (X : List ℕ → ℕ → ℕ)
    (M : List ℕ) (ht : QueryHash.Terminates k X M) (hp : QueryHash.OneQueryBound k X M) :
    QueryRetry.RetryComparison n (prob (idealAttempt k (QueryHash.context k X M)) {.retry})
      (prob (fixedAttempt k (QueryHash.context k X M)) {.retry}) :=
  QueryHash.comparison_of_uniform_bound k X M (QueryUniformHash.uniform_bound k) ht hp

/-- A fixed request has fresh and independent attempts. The geometric tails
bound the number of attempts up to the first non-retry. The checked counter
can only shorten the call and is included in the failure bound. -/
theorem signing_success {n : ℕ} (k : ForgeryBound.ReturnedKey n) (X : List ℕ → ℕ → ℕ)
    (I : SignLoop.SignInput) (ht : QueryHash.Terminates k X (I.mu X))
    (hp : QueryHash.OneQueryBound k X (I.mu X)) :
    let ctx := QueryHash.context k X (I.mu X)
    QueryRetry.CallTail (fun j => prob (idealAttempt k ctx) {.retry} ^ j) ∧
    QueryRetry.CallTail (fun j => prob (fixedAttempt k ctx) {.retry} ^ j) ∧
    prob (QueryArithmetic.checkedCall (fixedAttempt k ctx) (2^64-1)) {.arithmeticFailure} < 1/2^868 := by
  have h := retry_comparison k X (I.mu X) ht hp
  have hn := k.setup.key.deg
  have hr := QueryRetry.retry_le (by omega) h
  refine ⟨QueryArithmetic.geometric_call_tail _ hr.1, QueryArithmetic.geometric_call_tail _ hr.2,
    QueryArithmetic.checkedCall_failure_of_comparison k _ ?_ h⟩
  intro salt st hs
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨K, hK⟩ := SignLoop.hashToPointUnbounded_some_iff.mp hc
  apply QueryArithmetic.valid_attemptTarget k X K I salt
  simp [attemptTarget, hK]

/-- Query bound for a request rule that supplies the message representative.
The one-query hypothesis applies afresh for every possible representative. -/
theorem query_forgery_bound (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (μ : PMF Ω) (key : Ω → ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List CandidateOutcome → List ℕ)
    (ht : ∀ ω hist, QueryHash.Terminates (key ω) X (M ω hist))
    (hp : ∀ ω hist, QueryHash.OneQueryBound (key ω) X (M ω hist))
    (L : ℕ) (F : Set (Ω × List CandidateOutcome))
    (lam : ℝ) (hlam : lam ≤ ForgeryBound.lamTable n) :
    let req ω hist := QueryHash.context (key ω) X (M ω hist)
    prob (attemptExperiment μ req (fun ω => idealAttempt (key ω)) attemptLimit) (timelyEvent F) ≤ (2:ℝ)^(-lam) →
    prob (attemptExperiment μ req (fun ω => fixedAttempt (key ω)) (attemptLimit + L))
      (withLimitEvents F) ≤ (2:ℝ)^(-(lam - directLossLimit n)) := by
  intro req hideal
  have h := query_forgery_bound_with_margin n hn μ key req (by
    intro ω hist ctx he
    cases Option.some.inj he
    exact retry_comparison (key ω) X _ (ht ω hist) (hp ω hist)) L F lam hlam hideal
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

end FalconQ64.Math.SigningQueries
