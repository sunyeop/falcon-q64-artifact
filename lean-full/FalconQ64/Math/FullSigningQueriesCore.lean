/-
Full paper Theorem 5. Adaptive requests are made from completed replies.
Both the unrestricted ideal calls and the counter-checked fixed-point calls
are genuine PMFs of q replies. The attempt prefix is an intermediate
comparison, with an explicit reserve for Rust traversal exceptions.
-/
import FalconQ64.Math.FullSigningQueriesBase
import FalconQ64.Math.FullQueryProcess
import FalconQ64.Math.FullTransferTree
import FalconQ64.Math.FullRetry

set_option autoImplicit false

namespace FalconQ64.Math.FullSigningQueries

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.CandidateDist (degOf)
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open FalconQ64.Math.SigningQueries
open FalconQ64.Math.FullQueryProcess
open FalconQ64.Refine.RustQueries (Reply replies)
open FalconQ64.Cert.QueryLoss (attemptLimit)
open FalconQ64.Cert.FullQueryLoss

variable {Ω : Type} {n : ℕ}

theorem tree_bound (k : ReturnedKey n) : TreeBound k :=
  FullTransfer.attV_P k.setup

/-- This prefix form is used to compare the translated Rust attempts,
including any incomplete or counter-exhausted history as a forgery. -/
theorem query_forgery_bound_with_margin (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (μ : PMF Ω) (key : Ω → ReturnedKey n) (Q : Ω → PathLaw)
    (hQ : ∀ ω, CandidateBound (key ω) (Q ω))
    (req : Ω → List CandidateOutcome → AttemptCtx)
    (hctx : ∀ ω hist ctx, (some ∘ req ω) hist = some ctx →
      QueryRetry.RetryComparison n (prob (idealAttempt (key ω) ctx) {.retry})
        (prob (sampler (key ω) (Q ω) ctx) {.retry}))
    (L : ℕ) (F : Set (Ω × List CandidateOutcome))
    (lam : ℝ) (hlam : lam ≤ lamTable n)
    (hideal : prob (attemptExperiment μ req (fun ω => idealAttempt (key ω)) attemptLimit)
      (timelyEvent F) ≤ (2 : ℝ)^(-lam)) :
    prob (attemptExperiment μ req (fun ω => sampler (key ω) (Q ω)) (attemptLimit + L))
      (withLimitEvents F) ≤ (2 : ℝ)^(-(lam - (lossLimit n - 1/8192))) := by
  have hr := fun ω hist => (QueryRetry.retry_le (by omega : 512 ≤ n)
    (hctx ω hist (req ω hist) rfl)).1
  refine (query_forgery_bound_of_comparisons μ key Q hQ (fun ω => tree_bound (key ω))
    req hr L F lam hideal).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith [query_loss_le n hn lam hlam])

/-- The ideal attempt distribution depends only on the publicly observed
replies, the current message representative and the common key. -/
noncomputable def idealLaw (k : ReturnedKey n) (X : List ℕ → ℕ → ℕ)
    (M : List Reply → List ℕ) : Requests :=
  fun obs => idealAttempt k (QueryHash.context k X (M obs))

noncomputable def fixedLaw (k : ReturnedKey n) (Q : PathLaw) (X : List ℕ → ℕ → ℕ)
    (M : List Reply → List ℕ) : Requests :=
  fun obs => sampler k Q (QueryHash.context k X (M obs))

theorem ideal_retry_lt (k : ReturnedKey n) (Q : PathLaw) (hQ : CandidateBound k Q)
    (X : List ℕ → ℕ → ℕ) (M : List Reply → List ℕ)
    (ht : ∀ obs, QueryHash.Terminates k X (M obs))
    (hp : ∀ obs, FullRetry.OneQueryBound k Q X (M obs)) (obs : List Reply) :
    prob (idealLaw k X M obs) {.retry} < 1 := by
  have hn := k.setup.key.deg
  exact (QueryRetry.retry_le (by omega)
    (FullRetry.retry_comparison k Q hQ X _ (ht obs) (hp obs))).1.trans_lt (by norm_num)

/-- The ideal experiment is independent of the implementation. The proof of
termination is a proof argument and the PMF has no cutoff on the retry count. -/
noncomputable def idealCalls (μ : PMF Ω) (key : Ω → ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (hr : ∀ ω obs, prob (idealLaw (key ω) X (M ω) obs) {.retry} < 1) (q : ℕ) :
    PMF (Ω × List Reply) :=
  calls μ (fun ω => ideal (idealLaw (key ω) X (M ω)) (hr ω)) q

/-- The fixed-point experiment has a fresh counter for each call, detects
range failures and reports the retry count on every completed call. -/
noncomputable def fixedCalls (μ : PMF Ω) (key : Ω → ReturnedKey n) (Q : Ω → PathLaw)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ) (q : ℕ) :
    PMF (Ω × List Reply) :=
  calls μ (fun ω => checked (fixedLaw (key ω) (Q ω) X (M ω))) q

/-- Convert an assumption about the true unbounded ideal oracle to the
weaker premise on a finite attempt prefix, e.g. for the Rust refinement. -/
theorem ideal_prefix_le (μ : PMF Ω) (key : Ω → ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (hr : ∀ ω obs, prob (idealLaw (key ω) X (M ω) obs) {.retry} < 1)
    (N q : ℕ) (hq : q ≤ queryLimit) (F : Set (Ω × List Reply)) :
    prob (attemptExperiment μ (fun ω hist => QueryHash.context (key ω) X (M ω (replies hist)))
      (fun ω => idealAttempt (key ω)) N) (timelyEvent (firstReplies q F)) ≤
    prob (idealCalls μ key X M hr q) F :=
  timely_le_calls μ (fun ω => idealLaw (key ω) X (M ω))
    (fun ω => ideal (idealLaw (key ω) X (M ω)) (hr ω))
    (fun ω => ideal_advances _ (hr ω)) N q hq F

/-- The prefix estimate common to fixed-point, stateful and stream-fed
implementations. A late path is charged even when no forgery is visible. -/
theorem prefix_bound_of_ideal_calls (n : ℕ) (hn : n = 512 ∨ n = 1024) (μ : PMF Ω)
    (key : Ω → ReturnedKey n) (Q : Ω → PathLaw) (hQ : ∀ ω, CandidateBound (key ω) (Q ω))
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (Q ω) X (M ω obs))
    (q : ℕ) (hq : q ≤ queryLimit) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam : lam ≤ lamTable n)
    (hideal : prob (idealCalls μ key X M
      (fun ω => ideal_retry_lt (key ω) (Q ω) (hQ ω) X (M ω) (ht ω) (hp ω)) q) F ≤ (2 : ℝ)^(-lam)) :
    prob (experiment μ fun ω =>
        seqDist (fixedLaw (key ω) (Q ω) X (M ω) ∘ replies) attemptLimit [])
      (withLimitEvents (firstReplies q F)) ≤ (2 : ℝ)^(-(lam - (lossLimit n - 1/8192))) := by
  let req := fun ω hist => QueryHash.context (key ω) X (M ω (replies hist))
  have hi := (ideal_prefix_le μ key X M
    (fun ω => ideal_retry_lt (key ω) (Q ω) (hQ ω) X (M ω) (ht ω) (hp ω)) attemptLimit q hq F).trans
    hideal
  exact query_forgery_bound_with_margin n hn μ key Q hQ req (by
    intro ω hist ctx he
    cases Option.some.inj he
    exact FullRetry.retry_comparison (key ω) (Q ω) (hQ ω) X _ (ht ω _) (hp ω _))
    0 (firstReplies q F) lam hlam hi

/-- Transfer on the actual q completed calls. Here the observed request
rule needs no assumption that the attempt horizon suffices. -/
theorem completed_query_bound (n : ℕ) (hn : n = 512 ∨ n = 1024) (μ : PMF Ω)
    (key : Ω → ReturnedKey n) (Q : Ω → PathLaw) (hQ : ∀ ω, CandidateBound (key ω) (Q ω))
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (Q ω) X (M ω obs))
    (q : ℕ) (hq : q ≤ queryLimit) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam : lam ≤ lamTable n)
    (hideal : prob (idealCalls μ key X M
      (fun ω => ideal_retry_lt (key ω) (Q ω) (hQ ω) X (M ω) (ht ω) (hp ω)) q) F ≤ (2 : ℝ)^(-lam)) :
    prob (fixedCalls μ key Q X M q) F ≤ (2 : ℝ)^(-(lam - (lossLimit n - 1/8192))) := by
  have hprefix := prefix_bound_of_ideal_calls n hn μ key Q hQ X M ht hp q hq F lam hlam hideal
  exact (calls_le_with_limits μ (fun ω => fixedLaw (key ω) (Q ω) X (M ω))
    (fun ω => checked (fixedLaw (key ω) (Q ω) X (M ω)))
    (fun ω => checked_advances _) attemptLimit q hq F).trans hprefix

end FalconQ64.Math.FullSigningQueries
