/-
Theorem 5 with the independent80 leaf sampler supplied by the extraction.

Sampling uses the extracted decode_block and draw_pair calls on concrete
uniform byte arrays. The traversal policy, output gates, salt generation
and checked retry process in this theorem are the mathematical ones. The
full Rust signing refinements separately implement these operations.
-/
import FalconQ64.Refine.IndependentArrayPath
import FalconQ64.Math.FullSigningQueriesCore
import FalconQ64.Math.FullTransferIndependent

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentQueries

open Aeneas Aeneas.Std Result
open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.Walk (Target)
open FalconQ64.Spec.DirectSigner (saltAtt)
open FalconQ64.Spec.IndependentSigner (directStreamLen distQd)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Math
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open FalconQ64.Math.IndependentCandidate (candBlocks candPath_dist)
open FalconQ64.Math.FullSigningQueries (PathLaw CandidateBound idealCalls fixedCalls
  ideal_retry_lt completed_query_bound)
open FalconQ64.Math.SigningQueries (queryLimit)
open FalconQ64.Math.IntegerReference (attInt)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.IndependentLaw (Cells)
open FalconQ64.Refine.IndependentArrayPath (Bytes arrayBlocks arrayBlock_eq uniformArrays
  split_uniform arrayBlocks_eq arrayCandidate arrayCandidate_dist)

variable {Ω : Type} {n : ℕ}

/-- The caller may choose the initial cell contents from the target and
all earlier sample coordinates. These values are overwritten by decoding. -/
abbrev Initial := Target → List ℤ → Cells

theorem arrayBlocks_total (k : ReturnedKey n) (init : Initial) (tg : Target) :
    ∀ (H : List ℤ) (a : List Bytes),
    ∃ z, arrayBlocks k.setup tg (init tg) H a = ok z
  | H, [] => ⟨H, rfl⟩
  | H, a :: rest => by
    rw [arrayBlocks, arrayBlock_eq, bind_ok]
    exact arrayBlocks_total k init tg _ rest

/-- Only an already proved successful output is projected to the integer path. -/
noncomputable def values (k : ReturnedKey n) (init : Initial) (tg : Target)
    (a : List Bytes) : List ℤ :=
  (arrayBlocks_total k init tg [] a).choose

theorem values_spec (k : ReturnedKey n) (init : Initial) (tg : Target) (a : List Bytes) :
    arrayBlocks k.setup tg (init tg) [] a = ok (values k init tg a) :=
  (arrayBlocks_total k init tg [] a).choose_spec

/-- This is the path law used below for the real side of the comparison. -/
noncomputable def path (k : ReturnedKey n) (init : Initial) : PathLaw := fun tg =>
  (uniformArrays (candBlocks k.t.n)).map (values k init tg)

theorem path_eq (k : ReturnedKey n) (init : Initial) :
    path k init = distQd k.S k.t := by
  funext tg
  rw [path, ← split_uniform, PMF.map_comp, ← candPath_dist k.setup tg]
  apply congrArg (fun f => (streamDist (directStreamLen k.t.n)).map f)
  funext u
  exact Result.ok_injective ((values_spec k init tg _).symm.trans
    (arrayBlocks_eq k.setup tg (init tg) (candBlocks k.t.n) [] u))

/-- Applying the retry test to this path law preserves the exact distribution
of the tagged candidate, including range and reconstruction outcomes. -/
theorem attempt_eq (k : ReturnedKey n) (init : Initial) (st : SignTarget) :
    (uniformArrays (candBlocks k.t.n)).map (arrayCandidate k.setup st (init st.tg)) =
      (FullRetry.attempt k (path k init) st).map Result.ok := by
  rw [path_eq]
  exact arrayCandidate_dist k.setup st (init st.tg)

theorem comparison (k : ReturnedKey n) (init : Initial) : CandidateBound k (path k init) := by
  rw [path_eq]
  exact Math.FullTransfer.candidate_independent_V k.setup

/-- Proposition 3 for the independent80 array sampler. The hash hypothesis
is the single 4n-byte public test for this actual sampling law. -/
theorem signing_success (k : ReturnedKey n) (init : Initial) (X : List ℕ → ℕ → ℕ)
    (M : List ℕ) (ht : QueryHash.Terminates k X M)
    (hp : FullRetry.OneQueryBound k (path k init) X M) :
    FullRetry.SigningSuccess n
      (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (QueryHash.context k X M))
      (saltAtt (FullRetry.attempt k (path k init)) (QueryHash.context k X M)) :=
  FullRetry.signing_success k _ (comparison k init) X M ht hp

/-- The first attempt includes retries and arithmetic failure. The last
line accounts for all retries and the final checked counter. -/
theorem failure (k : ReturnedKey n) (init : Initial)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : QueryHash.Terminates k X M)
    (hp : FullRetry.OneQueryBound k (path k init) X M) :
    let Q := saltAtt (FullRetry.attempt k (path k init)) (QueryHash.context k X M)
    prob Q QueryRetry.noSignature < (if n = 512 then 47/100000 else 219/100000) ∧
    prob Q {.arithmeticFailure} ≤ 1 / 2^869 ∧
    prob (FullRetry.checkedTrace Q (2^64-1)) {x | x.2 = .arithmeticFailure} < 1 / 2^868 := by
  have h := signing_success k init X M ht hp
  exact ⟨h.first_fixed, h.range_failure, h.fixed_failure⟩

/-- The number q counts completed calls. Their replies include the retry
count, and each requested representative may depend on all earlier replies.
The hypothesis hideal is the security of the ideal integer signer. -/
theorem theorem5 (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (μ : PMF Ω) (key : Ω → ReturnedKey n) (init : Ω → Initial)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (path (key ω) (init ω)) X (M ω obs))
    (q : ℕ) (hq : q ≤ queryLimit) (F : Set (Ω × List Reply))
    (lam : ℝ) (_hlam0 : 0 ≤ lam) (hlam : lam ≤ lamTable n)
    (hideal : prob (idealCalls μ key X M (fun ω => ideal_retry_lt (key ω)
      (path (key ω) (init ω)) (comparison (key ω) (init ω)) X (M ω) (ht ω) (hp ω)) q) F ≤
        (2 : ℝ)^(-lam)) :
    prob (fixedCalls μ key (fun ω => path (key ω) (init ω)) X M q) F ≤
      (2 : ℝ)^(-(lam - lossLimit n)) := by
  have h := completed_query_bound n hn μ key (fun ω => path (key ω) (init ω))
    (fun ω => comparison (key ω) (init ω)) X M ht hp q hq F lam hlam hideal
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

theorem theorem5_512 (μ : PMF Ω) (key : Ω → ReturnedKey 512) (init : Ω → Initial)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (path (key ω) (init ω)) X (M ω obs))
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 128)
    (hideal : prob (idealCalls μ key X M (fun ω => ideal_retry_lt (key ω)
      (path (key ω) (init ω)) (comparison (key ω) (init ω)) X (M ω) (ht ω) (hp ω)) q) F ≤
        (2 : ℝ)^(-lam)) :
    prob (fixedCalls μ key (fun ω => path (key ω) (init ω)) X M q) F ≤
      (2 : ℝ)^(-(lam - 0.198)) := by
  simpa only [show lossLimit 512 = 0.198 by norm_num [lossLimit]] using
    theorem5 512 (Or.inl rfl) μ key init X M ht hp q hq F lam hlam0 hlam hideal

theorem theorem5_1024 (μ : PMF Ω) (key : Ω → ReturnedKey 1024) (init : Ω → Initial)
    (X : List ℕ → ℕ → ℕ) (M : Ω → List Reply → List ℕ)
    (ht : ∀ ω obs, QueryHash.Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, FullRetry.OneQueryBound (key ω) (path (key ω) (init ω)) X (M ω obs))
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 256)
    (hideal : prob (idealCalls μ key X M (fun ω => ideal_retry_lt (key ω)
      (path (key ω) (init ω)) (comparison (key ω) (init ω)) X (M ω) (ht ω) (hp ω)) q) F ≤
        (2 : ℝ)^(-lam)) :
    prob (fixedCalls μ key (fun ω => path (key ω) (init ω)) X M q) F ≤
      (2 : ℝ)^(-(lam - 0.560)) := by
  simpa only [show lossLimit 1024 = 0.560 by norm_num [lossLimit]] using
    theorem5 1024 (Or.inr rfl) μ key init X M ht hp q hq F lam hlam0 hlam hideal

end FalconQ64.Refine.IndependentQueries
