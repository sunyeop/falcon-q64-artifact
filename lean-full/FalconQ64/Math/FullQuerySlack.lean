/-
The full-paper rounding margin covers both the ordinary-attempt
coupling and an additional exceptional event at the public entry point.
-/
import FalconQ64.Math.FullSigningQueriesState

set_option autoImplicit false

namespace FalconQ64.Math.FullSigningQueries

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open FalconQ64.Math.SigningQueries FalconQ64.Math.FullQueryProcess
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Cert.QueryLoss (attemptLimit)
open FalconQ64.Cert.FullQueryLoss

variable {Ω σ : Type}

private theorem two_charges_le :
    (2 : ℝ)^(-(1718 : ℝ)) + (2 : ℝ)^(-(1718 : ℝ)) ≤ (2 : ℝ)^(-(270 : ℝ)) := by
  calc
    _ = (2 : ℝ)^(1 : ℝ) * (2 : ℝ)^(-(1718 : ℝ)) := by rw [Real.rpow_one, two_mul]
    _ = (2 : ℝ)^((1 : ℝ) + (-(1718 : ℝ))) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- The extra probability allowance remains available after the transfer
to the actual stateful calls, including failures and adaptive stopping.
An application must still bound its own additional exceptional event. -/
theorem stateful_stopped_with_slack (n : ℕ) (hn : n = 512 ∨ n = 1024) (μ : PMF Ω)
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
      prob (stoppedCallsWithState μ b start stop q) F + (2 : ℝ)^(-(1718 : ℝ)) ≤
        (2 : ℝ)^(-(lam - lossLimit n)) := by
  intro I hi
  have hlevel : lam ≤ 256 := hlam.trans (by unfold lamTable; split <;> norm_num)
  refine le_sub_iff_add_le.mp (stoppedCallsWithState_transfer μ I b start stop q F ?_ hi)
  intro E hE
  have hpref := prefix_bound_of_ideal_calls n hn μ key Q hQ X M ht hp q hq E lam hlam hE
  have hcall := (stateful_charged_prefix μ (fun ω => fixedLaw (key ω) (Q ω) X (M ω)) b start
    (δ := (2 : ℝ)^(-(1783 : ℝ))) (by positivity) htv attemptLimit q hq E).trans
      (add_le_add hpref FullRegular.irregular_le)
  apply le_sub_iff_add_le.mpr
  apply absorb n lam _ hlevel
  refine (add_le_add hcall le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl two_charges_le

end FalconQ64.Math.FullSigningQueries
