/-
Proposition 3 specialized to deterministic attempts on uniform tapes.
The program refinement discharges the pointwise agreement condition.
Failure on an exceptional coordinate is included in the final bound.
-/
import FalconQ64.Math.FullRetryShared
import FalconQ64.Math.FullRetryIndependent
import FalconQ64.Math.FullRetryTest
import FalconQ64.Math.FullTransferRegular

set_option autoImplicit false

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (saltLen saltAtt)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.QueryHash (context Terminates)
open FalconQ64.Math.IntegerReference (attInt)
open FalconQ64.Math.FullQueryProcess (lastCounter)
open FalconQ64.Math.FullRegular
  (Variant law bytes AttemptIrregular attemptOut attempt_tv_of_agrees)

variable {n : ℕ}

theorem sampler_comparison (v : Variant) (k : ForgeryBound.ReturnedKey n) :
    SamplerComparison k (law v k.S k.t) :=
  FullRegular.law_V v k.setup

/-- The public test applied to a uniform 4n-byte oracle response. -/
theorem uniform_test_rejection (v : Variant) (k : ForgeryBound.ReturnedKey n) :
    prob (testOnTapes v k (streamDist (4*n))) {true} <
      (if n = 512 then 454 / 1000000 else 2173 / 1000000) + 1 / 2^33 + 1 / 2^(2*n) := by
  rw [testOnTapes_prob]
  exact uniform_test_bound k _ (sampler_comparison v k) (tree_comparison k)

/-- An attempt tape consists of a salt, the sampler input, and any suffix
left over by the implementation. -/
noncomputable def attemptTape (v : Variant) (k : ForgeryBound.ReturnedKey n) (r : ℕ) :
    PMF (List ℕ) := streamDist (saltLen + bytes v k.t.n + r)

/-- The actual byte traversal in the mathematical model, with the PRF
condition stated directly on the bit returned by the public test. -/
theorem attemptOut_signing_success (v : Variant) (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M)
    (hp : |prob (testOnTapes v k ((streamDist saltLen).map (QueryHash.challenge n X M))) {true} -
      prob (testOnTapes v k (streamDist (4*n))) {true}| ≤ 1 / 2^16) (r : ℕ) :
    SigningSuccess n (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (context k X M))
      ((attemptTape v k r).map (attemptOut v k.S k.t (context k X M))) := by
  rw [attemptTape, FullRegular.attemptOut_dist v k.setup _ r]
  exact signing_success k _ (sampler_comparison v k) X M ht ((oneQueryBound_iff v k X M).mpr hp)

/-- The program can retain a private state that varies with all previous
attempts. Only agreement on regular tapes is required at each such state. -/
theorem checked_success_of_agrees {σ : Type} (v : Variant) (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M)
    (hp : OneQueryBound k (law v k.S k.t) X M) (r : ℕ)
    (observe : σ → List ℕ → CandidateOutcome) (next : σ → List ℕ → σ)
    (hagrees : ∀ s z, z ∈ (attemptTape v k r).support →
      ¬ AttemptIrregular v k.S k.t (context k X M) z →
      observe s z = attemptOut v k.S k.t (context k X M) z) (s : σ) :
    CheckedSuccess n (tapeStep (attemptTape v k r) observe next) s :=
  checked_success_of_tv k _ (sampler_comparison v k) X M ht hp _ observe next
    (fun t => attempt_tv_of_agrees v k.setup _ r (valid_context k X M) (observe t) (hagrees t)) s

/-- The list of all potential attempt tapes can be drawn before calling
the deterministic checked loop. The PMF below records the public retry
count and the final outcome, including the possibility of counter failure. -/
theorem executeChecked_success_of_agrees {σ : Type} (v : Variant)
    (k : ForgeryBound.ReturnedKey n) (X : List ℕ → ℕ → ℕ) (M : List ℕ)
    (ht : Terminates k X M) (hp : OneQueryBound k (law v k.S k.t) X M) (r : ℕ)
    (observe : σ → List ℕ → CandidateOutcome) (next : σ → List ℕ → σ)
    (hagrees : ∀ s z, z ∈ (attemptTape v k r).support →
      ¬ AttemptIrregular v k.S k.t (context k X M) z →
      observe s z = attemptOut v k.S k.t (context k X M) z) (s : σ) :
    let ν := (seqDist (fun _ => attemptTape v k r) (2^64) []).map
      (executeChecked observe next (2^64-1) s)
    CallBound ν ∧ prob ν {x | x.2 = .arithmeticFailure} < 1 / 2^868 := by
  have h := checked_success_of_agrees v k X M ht hp r observe next hagrees s
  dsimp only
  rw [executeChecked_dist observe next (attemptTape v k r) (2^64-1) (2^64) s [] (by norm_num)]
  exact ⟨h.call, h.failure⟩

/-- Index-dependent readers with the actual exit state forwarded to the
next query. Only the reply component is disclosed as this call's output. -/
theorem executeWithExit_success_of_agrees {σ : Type} (v : Variant)
    (k : ForgeryBound.ReturnedKey n) (X : List ℕ → ℕ → ℕ) (M : List ℕ)
    (ht : Terminates k X M) (hp : OneQueryBound k (law v k.S k.t) X M) (r : ℕ)
    (observe : ℕ → σ → List ℕ → CandidateOutcome) (next : ℕ → σ → List ℕ → σ)
    (hagrees : ∀ i, i < lastCounter → ∀ s z, z ∈ (attemptTape v k r).support →
      ¬ AttemptIrregular v k.S k.t (context k X M) z →
      observe i s z = attemptOut v k.S k.t (context k X M) z) (s : σ) :
    PublicSuccess (((seqDist (fun _ => attemptTape v k r) (lastCounter+1) []).map
      (executeWithExit observe next 0 lastCounter s)).map Prod.fst) := by
  rw [executeWithExit_dist]
  refine public_success_of_tv k _ (sampler_comparison v k) X M ht hp
    (fun i => tapeStep (attemptTape v k r) (observe i) (next i)) ?_ s
  intro i hi t
  rw [tapeStep_marginal]
  exact attempt_tv_of_agrees v k.setup _ r (valid_context k X M) _ (hagrees i hi t)

/-- The fresh-attempt case gives both the ideal and the implemented
completed-call laws, including the public retry count. -/
theorem signing_success_of_agrees (v : Variant) (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M)
    (hp : OneQueryBound k (law v k.S k.t) X M) (r : ℕ)
    (observe : List ℕ → CandidateOutcome)
    (hagrees : ∀ z ∈ (attemptTape v k r).support,
      ¬ AttemptIrregular v k.S k.t (context k X M) z →
      observe z = attemptOut v k.S k.t (context k X M) z) :
    SigningSuccess n
      (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (context k X M))
      ((attemptTape v k r).map observe) :=
  signing_success_of_tv k _ (sampler_comparison v k) X M ht hp _
    (attempt_tv_of_agrees v k.setup _ r (valid_context k X M) observe hagrees)

end FalconQ64.Math.FullRetry
