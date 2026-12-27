/-
The one-query assumption as a bit returned by an executable byte test.
The test sees the challenge bytes and an independent sampler tape. It
receives neither the random salt nor any bytes past the hash prefix.
-/
import FalconQ64.Math.FullRetryBase
import FalconQ64.Math.FullTransferTape

set_option autoImplicit false

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (saltLen)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.FullRegular (Variant law bytes run)
open FalconQ64.Math.QueryHash (challenge testTarget)
open FalconQ64.Math.QueryRetry (noSignature testProb)

variable {n : ℕ}

/-- The distinguished output 1 of D_K. -/
def rejectionBit : CandidateOutcome → Bool
  | .accept _ => false
  | _ => true

/-- A shortage reports a non-signature immediately. On a decoded point
run the chosen sampler with the public dummy salt in the encoding field. -/
def testOutcome (v : Variant) (k : ForgeryBound.ReturnedKey n)
    (input : List ℕ) : List ℕ → CandidateOutcome :=
  match QueryRetry.Decoder.fromBytes n (testTarget k) input with
  | none => fun _ => .retry
  | some st => DirectCandidate.attemptOutcome ∘ run v k.S k.t st

noncomputable def testOnTapes (v : Variant) (k : ForgeryBound.ReturnedKey n)
    (U : PMF (List ℕ)) : PMF Bool :=
  (U.bind fun input =>
    (streamDist (bytes v k.t.n)).map (testOutcome v k input)).map rejectionBit

theorem testOutcome_dist (v : Variant) (k : ForgeryBound.ReturnedKey n) (input : List ℕ) :
    (streamDist (bytes v k.t.n)).map (testOutcome v k input) =
      DirectRetry.saltKernel (attempt k (law v k.S k.t))
        (QueryRetry.Decoder.fromBytes n (testTarget k)) input := by
  unfold testOutcome DirectRetry.saltKernel
  cases h : QueryRetry.Decoder.fromBytes n (testTarget k) input with
  | none => exact PMF.map_const _ _
  | some st => exact FullRegular.run_outcome_dist v k.setup st 0

theorem testOnTapes_prob (v : Variant) (k : ForgeryBound.ReturnedKey n)
    (U : PMF (List ℕ)) :
    prob (testOnTapes v k U) {true} =
      testProb (attempt k (law v k.S k.t)) (QueryRetry.Decoder.fromBytes n (testTarget k)) U := by
  have he : rejectionBit ⁻¹' {true} = noSignature := by
    ext o
    cases o <;> simp [rejectionBit, noSignature]
  unfold testOnTapes testProb
  simp_rw [testOutcome_dist]
  rw [prob, PMF.toOuterMeasure_map_apply, he]
  rfl

/-- The probability assumption used in the proof is exactly the test on
the hashed 4n-byte prefix compared to that on 4n uniform bytes. -/
theorem oneQueryBound_iff (v : Variant) (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) :
    OneQueryBound k (law v k.S k.t) X M ↔
      |prob (testOnTapes v k ((streamDist saltLen).map (challenge n X M))) {true} -
       prob (testOnTapes v k (streamDist (4*n))) {true}| ≤ 1 / 2^16 := by
  rw [testOnTapes_prob, testOnTapes_prob]
  rfl

end FalconQ64.Math.FullRetry
