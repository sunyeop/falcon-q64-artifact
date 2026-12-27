/-
The decoder's uniform-target experiment uses a probability mass function and
counts both arithmetic failures and retries. On its support the integer reference
cannot fail arithmetically, so the test reduces to the mean in FullUniform.
-/
import FalconQ64.Math.QueryHash
import FalconQ64.Math.FullUniform

set_option autoImplicit false

namespace FalconQ64.Math.QueryUniformHash

open scoped ENNReal
open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Spec.DirectSigner (saltLen)
open FalconQ64.Spec.Output (integerOutcome)
open FalconQ64.Math.GateEvents (signTargetOf)
open FalconQ64.Math.IntegerReference (attInt intMap)
open FalconQ64.Math.QueryRetry (noSignature)
open FalconQ64.Math.QueryHash (testTarget UniformBound)

variable {n : ℕ}

private theorem noSignature_eq_retry (k : ForgeryBound.ReturnedKey n)
    (r : List ℕ) (c : Fin n → Fin 12289) :
    prob (attInt k.S k.t k.f k.g k.F k.G (signTargetOf k.t r c)) noSignature =
    prob (attInt k.S k.t k.f k.g k.F k.G (signTargetOf k.t r c)) {.retry} := by
  rw [QueryUniform.attInt_at k.setup, TargetCoset.prob_map_preimage, TargetCoset.prob_map_preimage]
  congr 1
  ext zs
  simp only [Set.mem_preimage, intMap, integerOutcome]
  split <;> simp [noSignature]

/-- The degree-specific bound on ideal failure to produce a signature, before
applying the one-query test to the salted hash. -/
theorem uniform_bound_by_degree (k : ForgeryBound.ReturnedKey n) :
    prob ((QueryRetry.Decoder.targets n (testTarget k)).bind
      (attInt k.S k.t k.f k.g k.F k.G)) noSignature <
      (if n = 512 then 454 / 1000000 else 2173 / 1000000) := by
  let r := List.replicate saltLen 0
  let I := attInt k.S k.t k.f k.g k.F k.G
  have e : ((QueryRetry.Decoder.targets n (testTarget k)).bind I).toOuterMeasure noSignature =
      ((12289 : ℝ≥0∞) ^ n)⁻¹ * ∑ c : Fin n → Fin 12289,
        (I (signTargetOf k.t r c)).toOuterMeasure noSignature := by
    unfold QueryRetry.Decoder.targets
    rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype, Finset.mul_sum]
    rfl
  have hf : ∀ c : Fin n → Fin 12289, (I (signTargetOf k.t r c)).toOuterMeasure noSignature ≠ ∞ := by
    intro c
    rw [PMF.toOuterMeasure_apply]
    exact PMF.tsum_coe_indicator_ne_top _ _
  rw [prob, e, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_sum (fun c _ => hf c), mul_comm, ← div_eq_mul_inv]
  change (∑ c : Fin n → Fin 12289,
    prob (attInt k.S k.t k.f k.g k.F k.G (signTargetOf k.t r c)) noSignature) / _ < _
  simp_rw [noSignature_eq_retry k r]
  exact FullUniform.uniform_retry_by_degree k.setup r

/-- Every returned key satisfies the uniform-target bound used by the hash test. -/
theorem uniform_bound (k : ForgeryBound.ReturnedKey n) : UniformBound k := by
  refine (uniform_bound_by_degree k).le.trans ?_
  split <;> norm_num

end FalconQ64.Math.QueryUniformHash
