/-
Bridge between the exact polynomial oracle and the intermediate
integer experiment used in the two divergence comparisons. In
particular the auxiliary non-target case of attInt is never used.
-/
import FalconQ64.Math.FullIdeal
import FalconQ64.Math.FullSigningQueriesCore

set_option autoImplicit false

namespace FalconQ64.Math.FullIdeal

open FalconQ64.Spec FalconQ64.Spec.SignLoop
open FalconQ64.Spec.DirectSigner (saltAtt signTargetAt)
open FalconQ64.Math.ForgeryBound (ReturnedKey)
open FalconQ64.Math.SigningQueries (idealAttempt)
open FalconQ64.Math.QueryRetry.Decoder (range_ofTarget)
open FalconQ64.Math.IntegerReference (attInt intMap)
open FalconQ64.Math.GateEvents (signTargetOf)

variable {n : ℕ} (k : ReturnedKey n)

def basisOf : Basis n := ⟨k.f, k.g, k.F, k.G⟩

theorem point_exact (r : List ℕ) (c : Fin n → Fin 12289) :
    attInt k.S k.t k.f k.g k.F k.G (signTargetOf k.t r c) =
      (basisOf k).atPoint r c := by
  rw [QueryUniform.attInt_at k.setup]
  have he : intMap k.t k.f k.g k.F k.G r c = (basisOf k).finish r c := by
    funext zs
    rw [intMap, k.setup.logn_eq]
    rfl
  rw [he]
  rfl

/-- The underlying attempts use the same unbounded hash. No termination
or rejection probability hypothesis is needed for the identity. -/
theorem attempt_exact (X : Xof) (M : List ℕ) :
    idealAttempt k (QueryHash.context k X M) = (basisOf k).attempt X M := by
  unfold idealAttempt saltAtt QueryHash.context Basis.attempt
  rw [CandidateDist.tn_eq k.setup]
  congr 1
  funext r
  cases h : hashToPointUnbounded n (X (r ++ M)) with
  | none => rfl
  | some xs =>
    obtain ⟨j, hj⟩ := hashToPointUnbounded_some_iff.mp h
    obtain ⟨c, rfl⟩ := range_ofTarget n xs (hashToPoint_range _ _ _ _ hj)
    simp only [Option.map_some, point_ofTarget]
    exact point_exact k r c

end FalconQ64.Math.FullIdeal
