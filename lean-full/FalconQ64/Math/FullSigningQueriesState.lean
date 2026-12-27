/-
Theorem 5 with an observed, stateful implementation. The local estimate
is on the observable output of one ordinary attempt only. The same
private state can persist on retries and across successive queries.
-/
import FalconQ64.Math.FullSigningQueriesCore
import FalconQ64.Math.FullQueryCharge
import FalconQ64.Math.FullQueryExecution
import FalconQ64.Math.FullQueryStateStop
import FalconQ64.Math.FullTransferStream

set_option autoImplicit false

namespace FalconQ64.Math.FullSigningQueries

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open FalconQ64.Math.SigningQueries FalconQ64.Math.FullQueryProcess
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Cert.QueryLoss (attemptLimit)
open FalconQ64.Cert.FullQueryLoss

variable {Ω σ : Type}

/-- Transfer for q completed queries. The bound includes failure and
allows the implementation to depend on the current u64 retry index. -/
theorem stateful_completed_bound (n : ℕ) (hn : n = 512 ∨ n = 1024) (μ : PMF Ω)
    (key : Ω → ReturnedKey n) (Q : Ω → PathLaw) (hQ : ∀ ω, CandidateBound (key ω) (Q ω))
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (Q ω) X (M ω obs))
    (b : Ω → Stateful σ) (start : Ω → σ)
    (htv : ∀ ω, ConditionalTV (fixedLaw (key ω) (Q ω) X (M ω)) (b ω) ((2 : ℝ)^(-(1783 : ℝ))))
    (q : ℕ) (hq : q ≤ queryLimit) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam : lam ≤ lamTable n)
    (hideal : prob (idealCalls μ key X M
      (fun ω => ideal_retry_lt (key ω) (Q ω) (hQ ω) X (M ω) (ht ω) (hp ω)) q) F ≤ (2 : ℝ)^(-lam)) :
    prob (callsWithState μ b start q) F ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  have hlevel : lam ≤ 256 := hlam.trans (by unfold lamTable; split <;> norm_num)
  have hpref := prefix_bound_of_ideal_calls n hn μ key Q hQ X M ht hp q hq F lam hlam hideal
  apply absorb_irregular n lam _ hlevel
  refine (stateful_charged_prefix μ (fun ω => fixedLaw (key ω) (Q ω) X (M ω)) b start
    (δ := (2 : ℝ)^(-(1783 : ℝ))) (by positivity) htv attemptLimit q hq F).trans ?_
  exact add_le_add hpref FullRegular.irregular_le

/-- The stopping rule is evaluated on the empty history and on every
subsequent completed history. No private implementation state is exposed. -/
theorem stateful_stopped_bound (n : ℕ) (hn : n = 512 ∨ n = 1024) (μ : PMF Ω)
    (key : Ω → ReturnedKey n) (Q : Ω → PathLaw) (hQ : ∀ ω, CandidateBound (key ω) (Q ω))
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (Q ω) X (M ω obs))
    (b : Ω → Stateful σ) (start : Ω → σ)
    (htv : ∀ ω, ConditionalTV (fixedLaw (key ω) (Q ω) X (M ω)) (b ω) ((2 : ℝ)^(-(1783 : ℝ))))
    (stop : Ω → Stop) (q : ℕ) (hq : q ≤ queryLimit) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam : lam ≤ lamTable n) :
    let I := fun ω => ideal (idealLaw (key ω) X (M ω))
      (ideal_retry_lt (key ω) (Q ω) (hQ ω) X (M ω) (ht ω) (hp ω))
    prob (stoppedCalls μ I stop q) F ≤ (2 : ℝ)^(-lam) →
      prob (stoppedCallsWithState μ b start stop q) F ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  intro I hi
  exact stoppedCallsWithState_transfer μ I b start stop q F
    (fun E => stateful_completed_bound n hn μ key Q hQ X M ht hp b start htv q hq E lam hlam) hi

/-- Deterministic full execution given independent attempt tapes. The
initial distribution can include the common key and adversary coins. -/
theorem execution_bound {α : Type} (n : ℕ) (hn : n = 512 ∨ n = 1024) (μ : PMF Ω)
    (key : Ω → ReturnedKey n) (Q : Ω → PathLaw) (hQ : ∀ ω, CandidateBound (key ω) (Q ω))
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (Q ω) X (M ω obs))
    (tape : Ω → PMF α) (observe : Ω → Observe σ α) (next : Ω → Update σ α) (start : Ω → σ)
    (htv : ∀ ω obs r, r < lastCounter → ∀ s,
      tvPMF ((tape ω).map (observe ω obs r s)) (fixedLaw (key ω) (Q ω) X (M ω) obs) ≤
        (2 : ℝ)^(-(1783 : ℝ)))
    (stop : Ω → Stop) (q : ℕ) (hq : q ≤ queryLimit) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam : lam ≤ lamTable n) :
    let I := fun ω => ideal (idealLaw (key ω) X (M ω))
      (ideal_retry_lt (key ω) (Q ω) (hQ ω) X (M ω) (ht ω) (hp ω))
    prob (stoppedCalls μ I stop q) F ≤ (2 : ℝ)^(-lam) →
      prob (execution μ tape observe next start stop q) F ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  intro I hi
  rw [execution_eq]
  refine stateful_stopped_bound n hn μ key Q hQ X M ht hp _ start ?_ stop q hq F lam hlam hi
  intro ω obs r hr s
  rw [queryStep, FullRetry.tapeStep_marginal]
  exact htv ω obs r hr s

end FalconQ64.Math.FullSigningQueries
