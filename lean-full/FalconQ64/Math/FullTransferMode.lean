/-
Select the mathematical signer corresponding to an extracted Rust feature.
This is the single choice used by both the fresh-byte experiments and the
completed-query security statement.
-/
import FalconQ64.Spec.IndependentModel

set_option autoImplicit false

namespace FalconQ64.Math.FullRegular

open FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (AttemptCtx)

inductive Variant where
  | shared
  | independent80
  deriving DecidableEq

def bytes : Variant → ℕ → ℕ
  | .shared => DirectSigner.directStreamLen
  | .independent80 => IndependentSigner.directStreamLen

/-- Sampler bytes only. The 40-byte salt is charged separately. -/
theorem bytes_eq (v : Variant) (n : ℕ) :
    bytes v n = match v with
      | .shared => 376 * (2 * n / 128)
      | .independent80 => 640 * (2 * n / 64) := by
  cases v <;> rfl

theorem candidate_sizes :
    bytes .shared 512 = 3008 ∧ bytes .shared 1024 = 6016 ∧
    bytes .independent80 512 = 10240 ∧ bytes .independent80 1024 = 20480 :=
  ⟨rfl, rfl, rfl, rfl⟩

noncomputable def law : Variant → Tables → Storage.ExpandedKey → Target → PMF (List ℤ)
  | .shared => DirectSigner.distQd
  | .independent80 => IndependentSigner.distQd

noncomputable def attQd (v : Variant) (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget) :
    PMF CandidateOutcome :=
  (law v S t st.tg).map (candidateMap S t st)

def regular : Variant → Tables → Storage.ExpandedKey → SignTarget → List ℕ → Prop
  | .shared => DirectSigner.directStreamRegular
  | .independent80 => IndependentSigner.directStreamRegular

def run : Variant → Tables → Storage.ExpandedKey → SignTarget → List ℕ → SignLoop.Attempt (List ℕ)
  | .shared => DirectSigner.directStreamAttempt
  | .independent80 => IndependentSigner.directStreamAttempt

def trace : Variant → Tables → Storage.ExpandedKey → (List CandidateOutcome → Option AttemptCtx) →
    CandidateOutcome → Option CandidateOutcome → ℕ → List CandidateOutcome →
    List (List ℕ) → Option (List CandidateOutcome)
  | .shared => DirectSigner.directAttemptTranscript
  | .independent80 => IndependentSigner.directAttemptTranscript

end FalconQ64.Math.FullRegular
