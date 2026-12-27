/-
The termination premise for every full-paper hash-to-point request.
No independence between distinct public inputs is needed for this
specific almost-sure statement. The one-query rejection test remains
a separate probability hypothesis.
-/
import FalconQ64.Math.HashTermination
import FalconQ64.Math.QueryHash

set_option autoImplicit false

namespace FalconQ64.Math.HashTermination

open MeasureTheory ProbabilityTheory
open FalconQ64.Math.ForgeryBound (ReturnedKey)
open FalconQ64.Math.QueryHash (Terminates)

/-- A pointwise property that can be used after the key and message
have been selected, including selections dependent on the oracle. -/
def AllRequests (X : List ℕ → ℕ → ℕ) : Prop :=
  ∀ {n : ℕ} (k : ReturnedKey n) (M : List ℕ), Terminates k X M

theorem allRequests_of_terminates {X : List ℕ → ℕ → ℕ}
    (h : ∀ input n, Spec.SignLoop.HashTerminates n (X input)) : AllRequests X := by
  intro n k M r _
  exact h (r ++ M) k.t.n

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem ae_allRequests (X : Ω → List ℕ → ℕ → ℕ)
    (hX : ∀ input, HasLaw (fun ω => X ω input) iidByteStream μ) :
    ∀ᵐ ω ∂μ, AllRequests (X ω) :=
  (ae_hashTerminates_all_inputs X hX).mono fun _ h => allRequests_of_terminates h

theorem ae_allRequests_iidByteOracle :
    ∀ᵐ X ∂iidByteOracle, AllRequests X :=
  ae_hashTerminates_iidByteOracle.mono fun _ h => allRequests_of_terminates h

end FalconQ64.Math.HashTermination
