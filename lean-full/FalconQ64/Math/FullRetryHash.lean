/-
Full paper b4413e1, Proposition 3 and the single-attempt appendix.
Fix the key and the message representative after any previous replies.
The only hash advantage used here is for a test taking the first 4n bytes.
-/
import FalconQ64.Math.FullRetryComparison
import FalconQ64.Math.QueryUniformHash

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.QueryRetry
open FalconQ64.Math.QueryHash (context challenge Terminates testTarget)
open FalconQ64.Math.IntegerReference (attInt)

variable {n : ℕ}

/-- A successful unbounded target decoder always produces a genuine target. -/
theorem valid_context (k : ForgeryBound.ReturnedKey n) (X : List ℕ → ℕ → ℕ) (M : List ℕ) :
    QueryArithmetic.ValidContext k (context k X M) := by
  intro salt st hs
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨K, hK⟩ := SignLoop.hashToPointUnbounded_some_iff.mp hcs
  obtain ⟨hl, hr⟩ := SignLoop.hashToPoint_range _ _ _ _ hK
  obtain ⟨c, rfl⟩ := Decoder.range_ofTarget n cs ⟨hl.trans (CandidateDist.tn_eq k.setup), hr⟩
  exact ⟨c, rfl⟩

/-- The ideal attempt uses integer reconstruction and cannot fail a range check. -/
theorem ideal_no_failure (k : ForgeryBound.ReturnedKey n) (ctx : AttemptCtx)
    (hv : QueryArithmetic.ValidContext k ctx) :
    prob (saltAtt (attInt k.S k.t k.f k.g k.F k.G) ctx) {.arithmeticFailure} = 0 :=
  le_antisymm (QueryArithmetic.salted_arithmetic_le k ctx hv _ le_rfl
    (fun salt c => (QueryArithmetic.integer_no_failure k salt c).le)) (prob_nonneg _ _)

/-- Uniform in the message representative, subject to the one-query test
for that representative. The original, unbounded hash is used by both attempts. -/
theorem retry_comparison_of_comparisons (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M) :
    RetryComparison n
      (prob (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (context k X M)) {.retry})
      (prob (saltAtt (attempt k Q) (context k X M)) {.retry}) :=
  comparison_of_hash _ _ _ (challenge n X M) (testTarget k)
    (fun st => (tv_at_target_of_comparisons k Q hQ hT st).trans (tvLimit_lt n k.setup.key.deg).le)
    (QueryUniformHash.uniform_bound k) (QueryHash.prefix_agreement_of_map k Q X M ht) hp

/-- Appendix bound with the actual ideal average and the full distance d_n.
Both arithmetic failure and retry count as non-signatures in the test. -/
theorem uniform_test_with_tv_limit (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k) :
    testProb (attempt k Q) (Decoder.fromBytes n (testTarget k)) (streamDist (4*n)) ≤
      prob ((Decoder.targets n (testTarget k)).bind
        (attInt k.S k.t k.f k.g k.F k.G)) noSignature + tvLimit n + 1 / 2^(2*n) := by
  let U := Decoder.targets n (testTarget k)
  let I := attInt k.S k.t k.f k.g k.F k.G
  have htv := DirectRetry.tvPMF_bind_le U (attempt k Q) I (tvLimit_nonneg n)
    (fun st _ => tv_at_target_of_comparisons k Q hQ hT st)
  have hno := event_of_tv noSignature htv
  rw [Decoder.uniform_test]
  obtain ⟨hs, hs'⟩ := shortage_le n
  have hp := prob_nonneg (U.bind (attempt k Q)) noSignature
  change shortage n + (1 - shortage n) * prob (U.bind (attempt k Q)) noSignature ≤
    prob (U.bind I) noSignature + tvLimit n + 1 / 2^(2*n)
  linarith only [hno, hs', mul_nonneg hs hp]

/-- Degree-specific numerical bound for the public 4n-byte test. -/
theorem uniform_test_bound (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k) :
    testProb (attempt k Q) (Decoder.fromBytes n (testTarget k)) (streamDist (4*n)) <
      (if n = 512 then 454 / 1000000 else 2173 / 1000000) + 1 / 2^33 + 1 / 2^(2*n) :=
  (uniform_test_with_tv_limit k Q hQ hT).trans_lt
    (add_lt_add_of_lt_of_le (add_lt_add (QueryUniformHash.uniform_bound_by_degree k)
      (tvLimit_lt n k.setup.key.deg)) le_rfl)

/-- Proposition 3 before the degree-specific estimates. Here pbar is the
ideal rejection probability at a uniform hashed point. The test already
covers nonacceptance by the fixed-point signer, so its second TV allowance
remains available for the comparison with an observed attempt. -/
theorem first_attempt_symbolic (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (εprf : ℝ)
    (hp : let test := testProb (attempt k Q) (Decoder.fromBytes n (testTarget k))
          |test ((streamDist saltLen).map (challenge n X M)) - test (streamDist (4*n))| ≤ εprf) :
    let pbar := prob ((Decoder.targets n (testTarget k)).bind
      (attInt k.S k.t k.f k.g k.F k.G)) noSignature
    let bound := pbar + εprf + 1 / 2^(2*n) + 1 / 2^32
    prob (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (context k X M)) noSignature ≤ bound ∧
    prob (saltAtt (attempt k Q) (context k X M)) noSignature + 1 / 2^33 ≤ bound := by
  intro pbar bound
  let I := attInt k.S k.t k.f k.g k.F k.G
  let U := testProb (attempt k Q) (Decoder.fromBytes n (testTarget k))
  have htest : prob (saltAtt (attempt k Q) (context k X M)) noSignature ≤
      U (streamDist (4*n)) + εprf :=
    (test_dominates_noSignature (attempt k Q) _ _ _
      (QueryHash.prefix_agreement_of_map k Q X M ht)).trans (sub_le_iff_le_add'.mp (abs_le.mp hp).2)
  have hd := (tvLimit_lt n k.setup.key.deg).le
  have hu : U (streamDist (4*n)) ≤ pbar + 1 / 2^33 + 1 / 2^(2*n) :=
    (uniform_test_with_tv_limit k Q hQ hT).trans (add_le_add (add_le_add le_rfl hd) le_rfl)
  have hf : prob (saltAtt (attempt k Q) (context k X M)) noSignature + 1 / 2^33 ≤ bound := by
    refine (add_le_add (htest.trans (add_le_add hu le_rfl)) le_rfl).trans_eq ?_
    unfold bound
    ring
  have hrev (st : SignAttempt.SignTarget) : tvPMF (I st) (attempt k Q st) ≤ tvLimit n := by
    refine le_trans (le_of_eq ?_) (tv_at_target_of_comparisons k Q hQ hT st)
    unfold tvPMF tvDist
    congr 1
    exact tsum_congr (fun _ => abs_sub_comm _ _)
  have htv := DirectRetry.saltAtt_tv_le I (attempt k Q) (tvLimit_nonneg n) hrev (context k X M)
  exact ⟨(event_tv _ _ noSignature (htv.trans hd)).trans hf, hf⟩

/-- After any history, even a failure before the counter check counts against
the bound for the first fixed-point attempt. -/
theorem first_attempt_with_margin (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M) :
    prob (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (context k X M)) {.retry} < firstLimit n ∧
    prob (saltAtt (attempt k Q) (context k X M)) noSignature + 1 / 2^33 < firstLimit n := by
  obtain ⟨hi, hf⟩ := first_attempt_symbolic k Q hQ hT X M ht (1 / 2^16) hp
  have hb : prob ((Decoder.targets n (testTarget k)).bind
      (attInt k.S k.t k.f k.g k.F k.G)) noSignature + 1 / 2^16 + 1 / 2^(2*n) + 1 / 2^32 <
      firstLimit n := by
    linarith only [QueryUniformHash.uniform_bound_by_degree k, first_margin n k.setup.key.deg]
  exact ⟨((retry_le_noSignature _).trans hi).trans_lt hb, hf.trans_lt hb⟩

theorem first_attempt_of_comparisons (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M) :
    prob (saltAtt (attInt k.S k.t k.f k.g k.F k.G) (context k X M)) {.retry} < firstLimit n ∧
    prob (saltAtt (attempt k Q) (context k X M)) noSignature < firstLimit n := by
  obtain ⟨hi, hq⟩ := first_attempt_with_margin k Q hQ hT X M ht hp
  exact ⟨hi, by linarith only [hq]⟩

/-- Arithmetic and checked-counter failures for the complete fixed-point call. -/
theorem checked_failure_of_comparisons (k : ForgeryBound.ReturnedKey n)
    (Q : Target → PMF (List ℤ)) (hQ : SamplerComparison k Q) (hT : TreeComparison k)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M) :
    prob (QueryArithmetic.checkedCall (saltAtt (attempt k Q) (context k X M)) (2^64-1))
      {.arithmeticFailure} < 1/2^868 := by
  have hn := k.setup.key.deg
  have hr := retry_le (by omega) (retry_comparison_of_comparisons k Q hQ hT X M ht hp)
  exact QueryArithmetic.checkedCall_failure_of_arithmetic _
    (QueryArithmetic.salted_arithmetic_of_target k _ (valid_context k X M) (attempt k Q)
      (fun salt c => (arithmetic_at_target_of_comparisons k Q hQ hT salt c).le)) hr.2

end FalconQ64.Math.FullRetry
