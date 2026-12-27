/-
Full paper, Proposition 3 and Theorem 5 for deterministic execution
given independent tapes. The external one-query hypothesis is stated
on the rejection bit of the specified 4n-byte test. A refinement need
only agree on ordinary attempts outside the exceptional event.
-/
import FalconQ64.Math.FullSigningQueries
import FalconQ64.Math.FullSigningQueriesState
import FalconQ64.Math.FullRetryTape

set_option autoImplicit false

namespace FalconQ64.Math.FullSigningQueries

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (saltLen)
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.FullRetry (attemptTape testOnTapes PublicSuccess executeWithExit)
open FalconQ64.Math.FullRegular (AttemptIrregular attemptOut)
open FalconQ64.Math.QueryHash (context challenge Terminates)
open FalconQ64.Math.SigningQueries (queryLimit)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Cert.FullQueryLoss (lossLimit)

variable {Ω σ : Type} {n : ℕ}

/-- Probability difference in the single public test of the paper. -/
def TestBound (v : Variant) (k : ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) : Prop :=
  |prob (testOnTapes v k ((streamDist saltLen).map (challenge n X M))) {true} -
   prob (testOnTapes v k (streamDist (4*n))) {true}| ≤ 1 / 2^16

theorem TestBound.oneQuery {v : Variant} {k : ReturnedKey n}
    {X : List ℕ → ℕ → ℕ} {M : List ℕ} (h : TestBound v k X M) :
    FullRetry.OneQueryBound k (path v k) X M :=
  (FullRetry.oneQueryBound_iff v k X M).mpr h

/-- All replies, including checked failures, arise by executing one
deterministic program. The displayed test remains a separate hypothesis
for each key and requested message representative. -/
theorem queries_of_agrees (v : Variant) (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (μ : PMF Ω) (key : Ω → ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, TestBound v (key ω) X (M ω obs))
    (extra : Ω → ℕ) (observe : Ω → Observe σ (List ℕ)) (next : Ω → Update σ (List ℕ))
    (ha : ∀ ω obs i, i < lastCounter → ∀ s z,
      z ∈ (attemptTape v (key ω) (extra ω)).support →
      ¬ AttemptIrregular v (key ω).S (key ω).t (context (key ω) X (M ω obs)) z →
      observe ω obs i s z =
        attemptOut v (key ω).S (key ω).t (context (key ω) X (M ω obs)) z)
    (start : Ω → σ) (stop : Ω → Stop) (q : ℕ) (hq : q ≤ queryLimit)
    (F : Set (Ω × List Reply)) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n)) :
    let tape := fun ω => attemptTape v (key ω) (extra ω)
    let I := fun ω => ideal (idealLaw (key ω) X (M ω))
      (ideal_retry_lt (key ω) (path v (key ω)) (path_comparison v (key ω)) X
        (M ω) (ht ω) (fun obs => (hp ω obs).oneQuery))
    (∀ ω obs s, PublicSuccess (((seqDist (fun _ => tape ω) (lastCounter+1) []).map
      (executeWithExit (observe ω obs) (next ω obs) 0 lastCounter s)).map Prod.fst)) ∧
    (prob (stoppedCalls μ I stop q) F ≤ (2 : ℝ)^(-lam) →
      prob (execution μ tape observe next start stop q) F ≤ (2 : ℝ)^(-(lam - lossLimit n))) := by
  intro tape I
  constructor
  · intro ω obs s
    exact FullRetry.executeWithExit_success_of_agrees v (key ω) X (M ω obs) (ht ω obs)
      (hp ω obs).oneQuery (extra ω) (observe ω obs) (next ω obs) (ha ω obs) s
  · refine execution_bound n hn μ key (fun ω => path v (key ω))
      (fun ω => path_comparison v (key ω)) X M ht (fun ω obs => (hp ω obs).oneQuery)
      tape observe next start ?_ stop q hq F lam hlam.2
    intro ω obs i hi s
    exact FullRegular.attempt_tv_of_agrees v (key ω).setup _ (extra ω)
      (FullRetry.valid_context (key ω) X (M ω obs)) _ (ha ω obs i hi s)

/-- The byte sampler itself. This statement uses neither a per-attempt
comparison premise nor a premise about program agreement. -/
theorem queries_on_bytes (v : Variant) (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (μ : PMF Ω) (key : Ω → ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, TestBound v (key ω) X (M ω obs))
    (stop : Ω → Stop) (q : ℕ) (hq : q ≤ queryLimit)
    (F : Set (Ω × List Reply)) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n)) :
    let tape := fun ω => attemptTape v (key ω) 0
    let observe : Ω → Observe Unit (List ℕ) := fun ω obs _ _ =>
      attemptOut v (key ω).S (key ω).t (context (key ω) X (M ω obs))
    let next : Ω → Update Unit (List ℕ) := fun _ _ _ _ _ => ()
    let I := fun ω => ideal (idealLaw (key ω) X (M ω))
      (ideal_retry_lt (key ω) (path v (key ω)) (path_comparison v (key ω)) X
        (M ω) (ht ω) (fun obs => (hp ω obs).oneQuery))
    (∀ ω obs, PublicSuccess (((seqDist (fun _ => tape ω) (lastCounter+1) []).map
      (executeWithExit (observe ω obs) (next ω obs) 0 lastCounter ())).map Prod.fst)) ∧
    (prob (stoppedCalls μ I stop q) F ≤ (2 : ℝ)^(-lam) →
      prob (execution μ tape observe next (fun _ => ()) stop q) F ≤
        (2 : ℝ)^(-(lam - lossLimit n))) := by
  intro tape observe next I
  have h := queries_of_agrees v n hn μ key X M ht hp (fun _ => 0) observe next
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ => ()) stop q hq F lam hlam
  exact ⟨fun ω obs => h.1 ω obs (), h.2⟩

end FalconQ64.Math.FullSigningQueries
