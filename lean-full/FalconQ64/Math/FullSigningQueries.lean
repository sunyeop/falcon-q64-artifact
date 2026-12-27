/-
Full paper b4413e1, Theorem 5. The two instantiations have the same
conditional guarantee but use distinct attempt laws and PRF tests.
Both experiments are on completed replies, including failure and the
number of retries per completed call.
-/
import FalconQ64.Math.FullSigningQueriesCore
import FalconQ64.Math.FullQueryStopping
import FalconQ64.Math.FullTransferMode
import FalconQ64.Math.FullTransferShared
import FalconQ64.Math.FullTransferIndependent

set_option autoImplicit false

namespace FalconQ64.Math.FullSigningQueries

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open FalconQ64.Math.SigningQueries (queryLimit)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Cert.FullQueryLoss (lossLimit)

variable {Ω : Type} {n : ℕ}

abbrev Variant := FullRegular.Variant

/-- Both path laws use the computed centers and the same output map. -/
noncomputable def path (v : Variant) (k : ReturnedKey n) : PathLaw :=
  FullRegular.law v k.S k.t

theorem path_comparison (v : Variant) (k : ReturnedKey n) : CandidateBound k (path v k) := by
  cases v with
  | shared => exact FullTransfer.candidate_shared_V k.setup
  | independent80 => exact FullTransfer.candidate_independent_V k.setup

/-- Theorem 5. The key and the adversary's coins use the common law μ.
The adversary chooses the next message representative from the completed
replies. Both hypotheses on the hash are required for every such choice.
The security of the integer-reconstruction ideal signer is a premise. -/
theorem theorem5 (v : Variant) (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (μ : PMF Ω) (key : Ω → ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (path v (key ω)) X (M ω obs))
    (q : ℕ) (hq : q ≤ queryLimit) (F : Set (Ω × List Reply))
    (lam : ℝ) (_hlam0 : 0 ≤ lam) (hlam : lam ≤ lamTable n)
    (hideal : prob (idealCalls μ key X M (fun ω => ideal_retry_lt (key ω)
      (path v (key ω)) (path_comparison v (key ω)) X (M ω) (ht ω) (hp ω)) q) F ≤ (2 : ℝ)^(-lam)) :
    prob (fixedCalls μ key (fun ω => path v (key ω)) X M q) F ≤
      (2 : ℝ)^(-(lam - lossLimit n)) := by
  have h := completed_query_bound n hn μ key (fun ω => path v (key ω))
    (fun ω => path_comparison v (key ω)) X M ht hp q hq F lam hlam hideal
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

/-- Both instantiations yield the printed degree-specific conditional loss. -/
theorem theorem5_512 (v : Variant) (μ : PMF Ω) (key : Ω → ReturnedKey 512)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (path v (key ω)) X (M ω obs))
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 128)
    (hideal : prob (idealCalls μ key X M (fun ω => ideal_retry_lt (key ω)
      (path v (key ω)) (path_comparison v (key ω)) X (M ω) (ht ω) (hp ω)) q) F ≤ (2 : ℝ)^(-lam)) :
    prob (fixedCalls μ key (fun ω => path v (key ω)) X M q) F ≤
      (2 : ℝ)^(-(lam - 0.198)) := by
  simpa only [show lossLimit 512 = 0.198 by norm_num [lossLimit]] using
    theorem5 v 512 (Or.inl rfl) μ key X M ht hp q hq F lam hlam0 hlam hideal

theorem theorem5_1024 (v : Variant) (μ : PMF Ω) (key : Ω → ReturnedKey 1024)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (path v (key ω)) X (M ω obs))
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 256)
    (hideal : prob (idealCalls μ key X M (fun ω => ideal_retry_lt (key ω)
      (path v (key ω)) (path_comparison v (key ω)) X (M ω) (ht ω) (hp ω)) q) F ≤ (2 : ℝ)^(-lam)) :
    prob (fixedCalls μ key (fun ω => path v (key ω)) X M q) F ≤
      (2 : ℝ)^(-(lam - 0.560)) := by
  simpa only [show lossLimit 1024 = 0.560 by norm_num [lossLimit]] using
    theorem5 v 1024 (Or.inr rfl) μ key X M ht hp q hq F lam hlam0 hlam hideal

/-- Theorem 5 with an explicit decision to stop before any query,
including the first. No calls are generated after the stop. The stopping
rule sees exactly the replies visible to the next-message rule. -/
theorem theorem5_stopped (v : Variant) (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (μ : PMF Ω) (key : Ω → ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (path v (key ω)) X (M ω obs))
    (stop : Ω → FullQueryProcess.Stop) (q : ℕ) (hq : q ≤ queryLimit)
    (F : Set (Ω × List Reply)) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ lamTable n) :
    let I := fun ω => FullQueryProcess.ideal (idealLaw (key ω) X (M ω))
      (ideal_retry_lt (key ω) (path v (key ω)) (path_comparison v (key ω)) X
        (M ω) (ht ω) (hp ω))
    let Q := fun ω => FullQueryProcess.checked (fixedLaw (key ω) (path v (key ω)) X (M ω))
    prob (FullQueryProcess.stoppedCalls μ I stop q) F ≤ (2 : ℝ)^(-lam) →
      prob (FullQueryProcess.stoppedCalls μ Q stop q) F ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  intro I Q hi
  exact FullQueryProcess.stoppedCalls_transfer μ I Q stop q F
    (fun E => theorem5 v n hn μ key X M ht hp q hq E lam hlam0 hlam) hi

end FalconQ64.Math.FullSigningQueries
