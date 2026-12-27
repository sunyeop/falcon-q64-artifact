/-
For a fixed public XOF, termination at all requests suffices to
discharge the local termination clauses. The simultaneous event has
probability one for an ideal byte oracle. This implication makes no
claim about the rejection test on 4n bytes.
-/
import FalconQ64.Math.FullQueryHashTermination
import FalconQ64.Refine.FullExternal

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Math.HashTermination (AllRequests)
open FalconQ64.Math.FullSigningQueries (TestBound)

theorem hashCalls_of_allRequests {Ω : Type} {n : ℕ} (p : Public Ω n) (q : ℕ)
    (ht : AllRequests p.X)
    (h : ∀ ω obs, p.ByteLive q ω obs →
      TestBound active (p.experiment.returned ω) p.X (p.experiment.M ω obs)) :
    p.HashCalls q :=
  ⟨fun ω obs _ => ht (p.experiment.returned ω) (p.experiment.M ω obs), h⟩

end FalconQ64.Refine.FullRust.Public
