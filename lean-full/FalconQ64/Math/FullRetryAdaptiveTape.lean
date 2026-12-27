/-
An operational version of the per-query failure guarantee for both tape
layouts. The program may retain private information across attempts and
queries and only needs to agree with the traversal on regular tapes.
-/
import FalconQ64.Math.FullRetryAdaptive
import FalconQ64.Math.FullRetryTape

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Refine
open FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.FullRegular
  (Variant law AttemptIrregular attemptOut attempt_tv_of_agrees)
open FalconQ64.Math.QueryHash (context Terminates)

variable {n : ℕ} {σ Ω : Type}

/-- Each completed query costs at most 2^(-868) probability of failure.
The joint event of any failure over at most 2^64 adaptive queries costs
at most 2^(-804), with an arbitrary earlier stopping rule. -/
theorem execution_failure_of_agrees (v : Variant) (μ : PMF Ω)
    (key : Ω → ForgeryBound.ReturnedKey n) (X : List ℕ → ℕ → ℕ)
    (M : Ω → List RustQueries.Reply → List ℕ)
    (ht : ∀ ω obs, Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, OneQueryBound (key ω) (law v (key ω).S (key ω).t) X (M ω obs))
    (r : Ω → ℕ) (observe : Ω → Observe σ (List ℕ)) (next : Ω → Update σ (List ℕ))
    (start : Ω → σ) (stop : Ω → Stop)
    (hagrees : ∀ ω obs i, i < lastCounter → ∀ s z,
      z ∈ (attemptTape v (key ω) (r ω)).support →
      ¬ AttemptIrregular v (key ω).S (key ω).t (context (key ω) X (M ω obs)) z →
      observe ω obs i s z =
        attemptOut v (key ω).S (key ω).t (context (key ω) X (M ω obs)) z)
    (q : ℕ) (hq : q ≤ SigningQueries.queryLimit) :
    let p := prob (execution μ (fun ω => attemptTape v (key ω) (r ω))
      observe next start stop q) {x | failedHistory x.2}
    p ≤ q * (1 / 2^868) ∧ p ≤ 1 / 2^804 := by
  have hu := execution_failure_of_tv μ key (fun ω => law v (key ω).S (key ω).t)
    (fun ω => sampler_comparison v (key ω)) X M ht hp
    (fun ω => attemptTape v (key ω) (r ω)) observe next start stop
    (fun ω obs i hi s => by
      rw [queryStep, tapeStep_marginal]
      exact attempt_tv_of_agrees v (key ω).setup _ (r ω) (valid_context (key ω) X (M ω obs))
        _ (hagrees ω obs i hi s)) q
  exact ⟨hu, hu.trans (query_failure_limit q hq)⟩

end FalconQ64.Math.FullRetry
