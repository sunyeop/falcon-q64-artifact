/-
The two public hash premises of Proposition 3. The test accepts only a
prefix and separate sampler bytes. It is not told the salt. The real
decoder still reads the entire stream until n coefficients are ready.
No reader, Rust key or postulated comparison of signer laws occurs here.
-/
import FalconQ64.Math.FullQueryTapes
import FalconQ64.Math.FullIdeal

set_option autoImplicit false

namespace FalconQ64.Math.FullPublicTest

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.SignLoop
open FalconQ64.Spec.DirectSigner (saltLen signTargetAt prepXof)
open FalconQ64.Math.FullRegular (Variant run bytes)
open FalconQ64.Math.FullIdeal (Xof)
open FalconQ64.Math.FullRetry (rejectionBit)
open FalconQ64.Math.ForgeryBound (ReturnedKey)

def terminates (n : ℕ) (X : Xof) (M : List ℕ) : Prop :=
  ∀ r ∈ (streamDist saltLen).support, HashTerminates n (X (r ++ M))

/-- The dummy salt can only affect the bytes in an accepted signature. -/
def test (v : Variant) (n : ℕ) (S : Walk.Tables) (t : Storage.ExpandedKey)
    (input tape : List ℕ) : Bool :=
  match QueryRetry.Decoder.fromBytes n (signTargetAt t (List.replicate saltLen 0)) input with
  | none => true
  | some st => rejectionBit (DirectCandidate.attemptOutcome (run v S t st tape))

noncomputable def law (v : Variant) (n : ℕ) (S : Walk.Tables) (t : Storage.ExpandedKey)
    (U : PMF (List ℕ)) : PMF Bool :=
  U.bind fun input => (streamDist (bytes v n)).map (test v n S t input)

/-- A single challenge r produces exactly 4n bytes. The comparison
distribution produces the same number of fresh uniform bytes. -/
noncomputable def advantage (v : Variant) (n : ℕ) (S : Walk.Tables) (t : Storage.ExpandedKey)
    (X : Xof) (M : List ℕ) : ℝ :=
  |prob (law v n S t ((streamDist saltLen).map
      (fun r => prefixBytes (X (r ++ M)) (4*n)))) {true} -
    prob (law v n S t (streamDist (4*n))) {true}|

/-- Applied only to the specified mathematical expansion. Its success
is proved separately from validity of the encoded private key. -/
structure Requirements (v : Variant) (n : ℕ) (S : Walk.Tables) (tabs : Expand.Tables)
    (X : Xof) (raw M : List ℕ) : Prop where
  termination : terminates n X M
  prf : ∀ t, Expand.prepare (prepXof X) tabs true raw = some t →
    advantage v n S t X M ≤ 1 / 2^16

variable {n : ℕ} (v : Variant) (k : ReturnedKey n)

theorem test_eq (input tape : List ℕ) :
    test v n k.S k.t input tape = rejectionBit (FullRetry.testOutcome v k input tape) := by
  unfold test FullRetry.testOutcome QueryHash.testTarget
  cases QueryRetry.Decoder.fromBytes n (signTargetAt k.t (List.replicate saltLen 0)) input <;> rfl

theorem law_eq (U : PMF (List ℕ)) :
    law v n k.S k.t U = FullRetry.testOnTapes v k U := by
  rw [law, FullRetry.testOnTapes, CandidateDist.tn_eq k.setup, PMF.map_bind]
  congr 1
  funext input
  rw [PMF.map_comp]
  exact congrArg (fun f => (streamDist (bytes v n)).map f) (funext (test_eq v k input))

theorem termination_iff (X : Xof) (M : List ℕ) :
    terminates n X M ↔ QueryHash.Terminates k X M := by
  rw [QueryHash.Terminates, CandidateDist.tn_eq k.setup]
  rfl

theorem advantage_iff (X : Xof) (M : List ℕ) :
    advantage v n k.S k.t X M ≤ 1 / 2^16 ↔ FullSigningQueries.TestBound v k X M := by
  rw [advantage, law_eq, law_eq]
  rfl

end FalconQ64.Math.FullPublicTest
