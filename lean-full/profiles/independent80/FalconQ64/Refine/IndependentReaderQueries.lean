/-
Theorem 5 with the reader-facing independent80 leaf sampler.

For each target, the external source supplies a fresh uniform tape to the
actual calls of LeafGroup.draw. It may retain an arbitrary unread suffix.
No default outcome is assigned to a failing or diverging computation.
The policy and the remainder of the signing algorithm are mathematical.
-/
import FalconQ64.Refine.IndependentQueries

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentReaderQueries

open Aeneas Aeneas.Std Result
open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.Walk (Target)
open FalconQ64.Spec.DirectSigner (saltAtt)
open FalconQ64.Spec.IndependentSigner (distQd)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Math
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open FalconQ64.Math.IndependentCandidate (candPath candPath_dist)
open FalconQ64.Math.FullSigningQueries (PathLaw CandidateBound idealCalls fixedCalls
  ideal_retry_lt completed_query_bound)
open FalconQ64.Math.IntegerReference (attInt)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.IndependentPath (Source readPath readPath_eq readCandidate readCandidate_dist)

variable {Ω A : Type} {n : ℕ}

theorem readPath_total (k : ReturnedKey n) (tg : Target) (src : Source A k.t)
    (a : A) (ha : a ∈ src.law.support) :
    ∃ zs, readPath k.setup tg (src.group a) (src.reader a) = Result.ok zs :=
  ⟨_, readPath_eq k.setup tg _ _ _ _ (src.logn a ha) (src.length a ha) (src.delivers a ha)⟩

/-- Draw actual reader states only in their support and project the
unique list returned by all 512 or 1024 pair calls. -/
noncomputable def path (k : ReturnedKey n) (src : Target → Source A k.t) : PathLaw :=
  fun tg => (src tg).law.bindOnSupport fun a ha =>
    PMF.pure (readPath_total k tg (src tg) a ha).choose

theorem path_eq (k : ReturnedKey n) (src : Target → Source A k.t) :
    path k src = distQd k.S k.t := by
  funext tg
  rw [path, ← candPath_dist k.setup tg, ← (src tg).uniform, PMF.map_comp,
    PMF.map, ← PMF.bindOnSupport_eq_bind]
  apply congrArg (fun f => (src tg).law.bindOnSupport f)
  funext a ha
  apply congrArg PMF.pure
  exact Result.ok_injective ((readPath_total k tg (src tg) a ha).choose_spec.symm.trans
    (readPath_eq k.setup tg _ _ _ _ ((src tg).logn a ha) ((src tg).length a ha)
      ((src tg).delivers a ha)))

/-- This is the exact tagged outcome law of the reader-based candidate. -/
theorem attempt_eq (k : ReturnedKey n) (src : Target → Source A k.t) (st : SignTarget) :
    (src st.tg).law.map (fun a => readCandidate k.setup st
      ((src st.tg).group a) ((src st.tg).reader a)) =
      (FullRetry.attempt k (path k src) st).map Result.ok := by
  rw [path_eq]
  exact readCandidate_dist k.setup st (src st.tg)

theorem comparison (k : ReturnedKey n) (src : Target → Source A k.t) :
    CandidateBound k (path k src) := by
  rw [path_eq]
  exact FullTransfer.candidate_independent_V k.setup

theorem signing_success (k : ReturnedKey n) (src : Target → Source A k.t)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : QueryHash.Terminates k X M)
    (hp : FullRetry.OneQueryBound k (path k src) X M) :
    FullRetry.SigningSuccess n
      (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (QueryHash.context k X M))
      (saltAtt (FullRetry.attempt k (path k src)) (QueryHash.context k X M)) :=
  FullRetry.signing_success k _ (comparison k src) X M ht hp

/-- The first attempt includes retries and arithmetic failure. The last
line accounts for all retries and the final checked counter. -/
theorem failure (k : ReturnedKey n) (src : Target → Source A k.t)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : QueryHash.Terminates k X M)
    (hp : FullRetry.OneQueryBound k (path k src) X M) :
    let Q := saltAtt (FullRetry.attempt k (path k src)) (QueryHash.context k X M)
    prob Q QueryRetry.noSignature < (if n = 512 then 47/100000 else 219/100000) ∧
    prob Q {.arithmeticFailure} ≤ 1 / 2^869 ∧
    prob (FullRetry.checkedTrace Q (2^64-1)) {x | x.2 = .arithmeticFailure} < 1 / 2^868 := by
  have h := signing_success k src X M ht hp
  exact ⟨h.first_fixed, h.range_failure, h.fixed_failure⟩

/-- Adaptive signing queries with each completed call's retry count public.
Only the reader and leaf operations are provided by the extraction here. -/
theorem theorem5 (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (μ : PMF Ω) (key : Ω → ReturnedKey n) (src : ∀ ω, Target → Source A (key ω).t)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (path (key ω) (src ω)) X (M ω obs))
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply))
    (lam : ℝ) (_hlam0 : 0 ≤ lam) (hlam : lam ≤ lamTable n)
    (hideal : prob (idealCalls μ key X M (fun ω => ideal_retry_lt (key ω)
      (path (key ω) (src ω)) (comparison (key ω) (src ω)) X (M ω) (ht ω) (hp ω)) q) F ≤
        (2 : ℝ)^(-lam)) :
    prob (fixedCalls μ key (fun ω => path (key ω) (src ω)) X M q) F ≤
      (2 : ℝ)^(-(lam - (if n = 512 then 0.198 else 0.560))) := by
  have h := completed_query_bound n hn μ key (fun ω => path (key ω) (src ω))
    (fun ω => comparison (key ω) (src ω)) X M ht hp q hq F lam hlam hideal
  have he : lossLimit n = if n = 512 then 0.198 else 0.560 := by
    unfold lossLimit
    split <;> norm_num
  rw [← he]
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

end FalconQ64.Refine.IndependentReaderQueries
