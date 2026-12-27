/-
The test for failure to return a signature at a fixed message representative. The full signing
context reads the public hash until enough coefficients have been obtained.
The finite test sees just the first 4n bytes, never the salt.
-/
import FalconQ64.Math.QueryRetry
import FalconQ64.Math.QueryTV
import FalconQ64.Spec.UnboundedHash

set_option autoImplicit false

namespace FalconQ64.Math.QueryHash

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.SignLoop FalconQ64.Spec.SignAttempt
open FalconQ64.Spec.Output (CandidateOutcome candidateOutcome)
open FalconQ64.Math.QueryRetry

variable {n : ℕ}

/-- The same salt-to-target rule as the unbounded signing specification. -/
noncomputable def context (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) : AttemptCtx :=
  fun r => (hashToPointUnbounded k.t.n (X (r ++ M))).map (signTargetAt k.t r)

/-- Successful decoding is required for every supported salt. No fixed read
limit is imposed on the actual signing context. -/
def Terminates (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) : Prop :=
  ∀ r ∈ (streamDist saltLen).support, HashTerminates k.t.n (X (r ++ M))

/-- The decoder can place a dummy salt in the signature field. -/
def testTarget (k : ForgeryBound.ReturnedKey n) : List ℕ → SignTarget :=
  signTargetAt k.t (List.replicate saltLen 0)

/-- This is the ideal uniform-target bound before the one-query comparison. -/
def UniformBound (k : ForgeryBound.ReturnedKey n) : Prop :=
  prob ((Decoder.targets n (testTarget k)).bind
    (IntegerReference.attInt k.S k.t k.f k.g k.F k.G)) noSignature ≤ 2173 / 1000000

def challenge (n : ℕ) (X : List ℕ → ℕ → ℕ) (M r : List ℕ) : List ℕ :=
  prefixBytes (X (r ++ M)) (4*n)

/-- Only the non-success test on the truncated output enters this hypothesis.
The secret signing key and the message representative are fixed before the
challenge salt is sampled. -/
def OneQueryBound (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) : Prop :=
  let test := testProb (attQd k.S k.t) (Decoder.fromBytes n (testTarget k))
  |test ((streamDist saltLen).map (challenge n X M)) -
     test (streamDist (4*n))| ≤ 1 / 2^16

private theorem candidate_noSignature (t : Storage.ExpandedKey)
    (r r' : List ℕ) (tg cf ncf : List ℤ) (w : Option (List ℤ × List ℤ)) :
    candidateOutcome t r tg cf ncf w ∈ noSignature ↔
    candidateOutcome t r' tg cf ncf w ∈ noSignature := by
  cases w with
  | none => rfl
  | some p =>
    rcases p with ⟨z0, z1⟩
    simp only [candidateOutcome]
    split
    · split <;> simp [noSignature]
    · rfl

/-- Changing the salt in an already derived target changes only the bytes
of a successful signature. In particular the finite test does not need it. -/
theorem salt_independent_of_map (k : ForgeryBound.ReturnedKey n)
    (Q : Walk.Target → PMF (List ℤ)) (r r' c : List ℕ) :
    prob ((Q (signTargetAt k.t r c).tg).map (candidateMap k.S k.t (signTargetAt k.t r c))) noSignature =
    prob ((Q (signTargetAt k.t r' c).tg).map (candidateMap k.S k.t (signTargetAt k.t r' c))) noSignature := by
  unfold prob
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  have he : (candidateMap k.S k.t (signTargetAt k.t r c)) ⁻¹' noSignature =
      (candidateMap k.S k.t (signTargetAt k.t r' c)) ⁻¹' noSignature := by
    ext zs
    simp only [Set.mem_preimage, candidateMap, signTargetAt, SignTarget.tg]
    exact candidate_noSignature _ _ _ _ _ _ _
  rw [he]
  rfl

theorem salt_independent (k : ForgeryBound.ReturnedKey n) (r r' c : List ℕ) :
    prob (attQd k.S k.t (signTargetAt k.t r c)) noSignature =
    prob (attQd k.S k.t (signTargetAt k.t r' c)) noSignature :=
  salt_independent_of_map k (distQd k.S k.t) r r' c

/-- Agreement whenever the finite test finds all n coefficients. The
unbounded context may use more bytes when the test reports a shortage. -/
theorem prefix_agreement_of_map (k : ForgeryBound.ReturnedKey n)
    (Q : Walk.Target → PMF (List ℤ))
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) :
    PrefixAgreement (fun st => (Q st.tg).map (candidateMap k.S k.t st))
      (context k X M) (challenge n X M)
      (Decoder.fromBytes n (testTarget k)) := by
  intro r hr st' h
  obtain ⟨l, cs, hl⟩ := ht r hr
  have he := hashToPointUnbounded_eq_of_some hl
  have hn := CandidateDist.tn_eq k.setup
  rw [hn] at he
  rw [Decoder.fromBytes, challenge, show 4*n = 2*(2*n) by omega, ← Decoder.hashToPoint_prefix] at h
  cases hdec : hashToPoint n (2*n) (X (r ++ M)) with
  | none => simp [hdec] at h
  | some c =>
    have hc := hashToPointUnbounded_eq_of_some hdec
    rw [he] at hc
    cases Option.some.inj hc
    simp only [hdec, Option.map_some, Option.some.injEq] at h
    subst st'
    refine ⟨signTargetAt k.t r cs, ?_,
      salt_independent_of_map k Q r (List.replicate saltLen 0) cs⟩
    rw [context, hn, he]
    rfl

theorem prefix_agreement (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) :
    PrefixAgreement (attQd k.S k.t) (context k X M) (challenge n X M)
      (Decoder.fromBytes n (testTarget k)) :=
  prefix_agreement_of_map k (distQd k.S k.t) X M ht

/-- Combine the one-query test with the per-target comparison. The uniform-input
bound is proved separately in QueryUniformHash.uniform_bound. -/
theorem comparison_of_uniform_bound (k : ForgeryBound.ReturnedKey n)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (hu : UniformBound k)
    (ht : Terminates k X M) (hp : OneQueryBound k X M) :
    RetryComparison n
      (prob (saltAtt (IntegerReference.attInt k.S k.t k.f k.g k.F k.G) (context k X M)) {.retry})
      (prob (saltAtt (attQd k.S k.t) (context k X M)) {.retry}) :=
  comparison_of_hash _ _ _ (challenge n X M) (testTarget k)
    (QueryTV.attQd_attInt_tv k) hu (prefix_agreement k X M ht) hp

end FalconQ64.Math.QueryHash
