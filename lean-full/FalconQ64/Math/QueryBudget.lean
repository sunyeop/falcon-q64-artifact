/-
Common deterministic cover of late paths. Only the number of attempts
and the ideal integer-reconstruction experiment are shared. The choice
of fixed-point sampler and its comparison constants enter elsewhere.
-/
import FalconQ64.Cert.QueryLoss
import FalconQ64.Math.QueryPrefix
import FalconQ64.Math.QueryWindow

set_option autoImplicit false

namespace FalconQ64.Math.SigningQueries

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Cert.QueryLoss

variable {Ω : Type}

def excessRetries : Set (Ω × List CandidateOutcome) :=
  {x | attemptLimit - queryLimit ≤ x.2.count .retry}

theorem limitReached_implies_excess (ω : Ω) (xs : List CandidateOutcome)
    (hlen : xs.length = attemptLimit) (hlate : limitReached xs) : (ω,xs) ∈ excessRetries := by
  change attemptLimit - queryLimit ≤ xs.count .retry
  have hsmall : attemptLimit - queryLimit ≤ queryLimit - 1 := by
    rw [attemptLimit_eq, queryLimit]; norm_num
  rcases hlate with h | h
  · omega
  · exact hsmall.trans (h.trans (throughCalls_retries_le _ _))

theorem limit_event_cover (F : Set (Ω × List CandidateOutcome)) (ω : Ω)
    (xs ys : List CandidateOutcome) (hlen : xs.length = attemptLimit)
    (h : (ω, xs ++ ys) ∈ withLimitEvents F) :
    (ω, xs) ∈ timelyEvent F ∪ excessRetries := by
  by_cases hl : limitReached xs
  · exact Or.inr (limitReached_implies_excess ω xs hlen hl)
  unfold limitReached at hl
  push Not at hl
  have he := throughCalls_append queryLimit xs ys hl.1
  change limitReached (xs ++ ys) ∨ (ω, throughCalls queryLimit (xs ++ ys)) ∈ F at h
  have hg : ¬limitReached (xs ++ ys) := by
    unfold limitReached
    rw [he, List.count_append, List.length_append]
    have := List.count_le_length (a := CandidateOutcome.retry) (l := ys)
    omega
  have hf := h.resolve_left hg
  rw [he] at hf
  exact Or.inl ⟨show ¬limitReached xs from by unfold limitReached; omega, hf⟩

noncomputable def idealAttempt {n : ℕ} (k : ForgeryBound.ReturnedKey n) :=
  saltAtt (IntegerReference.attInt k.S k.t k.f k.g k.F k.G)

noncomputable def attemptExperiment (μ : PMF Ω) (req : Ω → List CandidateOutcome → AttemptCtx)
    (att : Ω → AttemptCtx → PMF CandidateOutcome) (N : ℕ) :=
  experiment μ fun ω => transcriptDist (some ∘ req ω) (att ω) .arithmeticFailure N

end FalconQ64.Math.SigningQueries
