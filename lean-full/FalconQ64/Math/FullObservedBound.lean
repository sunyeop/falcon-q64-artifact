/-
Theorem 5 under a per-attempt total variation estimate for an observed
implementation. The implementation is charged for a fixed number of
attempts, even though its conclusion describes the completed calls.
-/
import FalconQ64.Math.FullSigningQueriesCore
import FalconQ64.Math.FullObservation
import FalconQ64.Math.FullTransferStream
import FalconQ64.Math.FullQueryStopping

set_option autoImplicit false

namespace FalconQ64.Math.FullSigningQueries

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open FalconQ64.Math.SigningQueries FalconQ64.Math.FullQueryProcess
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Cert.QueryLoss (attemptLimit)
open FalconQ64.Cert.FullQueryLoss

/-- The implementation can depend on all completed replies. In the
application the PMF R is obtained by evaluating the extracted Rust code
on one new uniform stream. -/
theorem observed_completed_bound {Ω : Type} (n : ℕ) (hn : n = 512 ∨ n = 1024) (μ : PMF Ω)
    (key : Ω → ReturnedKey n) (Q : Ω → PathLaw) (hQ : ∀ ω, CandidateBound (key ω) (Q ω))
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (Q ω) X (M ω obs))
    (R : Ω → Requests)
    (htv : ∀ ω obs, tvPMF (R ω obs) (fixedLaw (key ω) (Q ω) X (M ω) obs) ≤
      (2 : ℝ)^(-(1783 : ℝ)))
    (q : ℕ) (hq : q ≤ queryLimit) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam : lam ≤ lamTable n)
    (hideal : prob (idealCalls μ key X M
      (fun ω => ideal_retry_lt (key ω) (Q ω) (hQ ω) X (M ω) (ht ω) (hp ω)) q) F ≤ (2 : ℝ)^(-lam)) :
    prob (calls μ (fun ω => checked (R ω)) q) F ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  have hlevel : lam ≤ 256 := hlam.trans (by unfold lamTable; split <;> norm_num)
  have hs := prefix_bound_of_ideal_calls n hn μ key Q hQ X M ht hp q hq F lam hlam hideal
  apply absorb_irregular n lam _ hlevel
  refine (charged_prefix μ R (fun ω => fixedLaw (key ω) (Q ω) X (M ω))
    htv attemptLimit q hq F).trans ?_
  exact add_le_add hs FullRegular.irregular_le

end FalconQ64.Math.FullSigningQueries
