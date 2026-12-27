/-
Independent checks for the two full-paper comparisons, the reconstruction
exception and the failure terms. This file consumes the proofs. It is not
a dependency of the signer or of the bounds being checked.
-/
import FalconQ64.Math.FullGaussianAudit
import FalconQ64.Math.FullGaussianReached

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace FalconQ64.Math.FullGaussianAudit

open FalconQ64.Spec.DirectSigner (directGamma directEps)
open FalconQ64.Math.CandidateDist (degOf degOf_512 degOf_1024)
open FalconQ64.Math.FullLeaf (betaN delta)
open FalconQ64.Math.FullGaussian (xHat xNum)
open FalconQ64.Math.GateEvents (epsTable)

/-- Per-candidate comparison orders and budgets, before conversion to bits. -/
theorem candidate_units (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    betaN (degOf n) = (if n = 512 then 2680 else 3840) ∧
    directGamma (degOf n) = (if n = 512 then 5120 else 1664) ∧
    2 * (n:ℝ) * delta (degOf n) = (if n = 512 then 9 / 2^71 else 1 / 2^67) ∧
    xHat (degOf n) = (if n = 512 then 67355 / 2^86 else 458394 / 2^86) := by
  rcases hn with rfl | rfl <;>
    norm_num [degOf_512, degOf_1024, betaN, directGamma, delta, xHat, xNum]

/-- After two applications of the path-TV estimate, the square roots and
the additive probability of disagreement are all in probability units. -/
theorem variation_units :
    FullRetry.tvLimit 512 =
      3 / 2^36 + Real.sqrt (67355 / 2^87) + 1 / 2^871 ∧
    FullRetry.tvLimit 1024 =
      1 / 2^34 + Real.sqrt (458394 / 2^87) + 1 / 2^870 := by
  have h₅ : Real.sqrt (512 * delta .n512) = 3 / 2^36 := by
    rw [show 512 * delta .n512 = ((3:ℝ) / 2^36)^2 by norm_num [delta],
      Real.sqrt_sq (by positivity)]
  have h₁ : Real.sqrt (1024 * delta .n1024) = 1 / 2^34 := by
    rw [show 1024 * delta .n1024 = ((1:ℝ) / 2^34)^2 by norm_num [delta],
      Real.sqrt_sq (by positivity)]
  simp only [FullRetry.tvLimit, degOf_512, degOf_1024, Nat.cast_ofNat, h₅, h₁]
  norm_num [xHat, xNum, epsTable]

/-- Verify the conversion of both nats budgets into bits, and the order
of the two probability-preservation exponents, directly at each degree. -/
theorem event_units (n : ℕ) (hn : n = 512 ∨ n = 1024) (p : ℝ) :
    let β : ℝ := if n = 512 then 2680 else 3840
    let γ : ℝ := if n = 512 then 5120 else 1664
    let T := (if n = 512 then 67355 / 2^86 else 458394 / 2^86) / Real.log 2
    let B := (if n = 512 then 9 / 2^71 else 1 / 2^67) / Real.log 2
    let ωB := 1 - 1/β
    let ωT := (1 - 1/γ) * ωB
    FullRetry.eventLimit n p = (2:ℝ)^(ωT*T + ωB*B) * p^ωT ∧
      epsTable n = directEps n ∧
      epsTable n = (if n = 512 then 1 / 2^871 else 1 / 2^870) := by
  obtain ⟨hb,hg,hd,hx⟩ := candidate_units n hn
  dsimp only [FullRetry.eventLimit, Cert.FullQueryLoss.omegaT, Cert.FullQueryLoss.omegaB]
  rw [hb,hg,hd,hx]
  rcases hn with rfl | rfl <;> norm_num [epsTable,directEps]

open Lean

/-- The candidate-level conclusions use neither an ideal forgery premise
nor a target PRF assumption nor the number of permitted signing queries. -/
private def laterAssumptions : List Name :=
  [`FalconQ64.Math.FullRetry.OneQueryBound,
   `FalconQ64.Math.QueryHash.Terminates,
   `FalconQ64.Cert.FullQueryLoss.queryLoss,
   `FalconQ64.Cert.FullQueryLoss.window,
   `FalconQ64.Math.ForgeryBound.lamTable]

run_cmd do
  checkLevelProof ``IntegerReference.sqrtW_step_of_good
  checkLevelProof ``FullTransfer.candidate_V_P
  let full := [``FullGaussian.fullKernel, ``FullGaussian.single_draw,
    ``FullGaussian.candidate_tree_summable, ``FullGaussian.candidate_tree_renyi,
    ``FullGaussian.distV, ``CandidateDist.distP]
  checkGaussianProof ``FullTransfer.candidate_V_P full false laterAssumptions
  checkGaussianProof ``FullTransfer.transcript_V_P
    (full ++ [``FullTransfer.salted, ``FullTransfer.Comparison.bits]) false laterAssumptions
  checkGaussianProof ``FullRetry.tv_at_target_of_comparisons
    [``FullVariation.tv_of_renyi, ``FullVariation.jensen, ``FullVariation.cauchy_schwarz,
      ``QueryTV.tv_triangle, ``IntegerReference.attP_attInt_tv,
      ``FullRetry.tvLimit, ``FullLeaf.delta, ``FullGaussian.xHat]
    false (``QueryTV.tv_of_summable :: laterAssumptions)
  checkGaussianProof ``FullRetry.arithmetic_formula
    [``IntegerReference.attP_attInt_tv, ``QueryArithmetic.integer_no_failure,
      ``FullRetry.eventLimit_of_comparisons, ``FullSigningQueries.probability_preservation_bits]
    false laterAssumptions
  checkGaussianProof ``FullRetry.irregular_at_target_of_comparisons
    [``IntegerReference.distP_irregular_le, ``FullRetry.irregular_limit,
      ``Spec.DirectSigner.NoReconException]
    false (``FullRetry.arithmetic_formula :: laterAssumptions)
  let sampled := [``FullTransfer.candidate_shared_V, ``FullTransfer.candidate_independent_V,
    ``FullLeaf.betaN, ``FullLeaf.delta, ``FullBlock.block_divergence, ``FullLeafIndependent.divergence]
  checkGaussianProof ``FullRegular.run_V
    (sampled ++ [``FullRegular.run_dist, ``FullRegular.att_V, ``FullTransfer.Comparison.bind])
    true laterAssumptions
  checkGaussianProof ``FullRegular.attemptOut_V
    (sampled ++ [``FullRegular.attemptOut_dist, ``FullRegular.att_V, ``FullTransfer.salted])
    true laterAssumptions
  checkGaussianProof ``FullRegular.trace_V
    (sampled ++ [``FullRegular.trace_dist, ``FullRegular.att_V, ``FullTransfer.transcript_Q_V])
    true laterAssumptions
  checkGaussianProof ``FullGaussian.byte_attempt_bounds
    (full ++ sampled ++ [``FullRegular.path_V, ``FullRegular.run_outcome_dist,
      ``FullRetry.tv_at_target_of_comparisons, ``FullRetry.irregular_at_target_of_comparisons,
      ``FullGaussian.ideal_arithmetic_failure, ``FullGaussian.ideal_exception]) true laterAssumptions
  checkGaussianProof ``FullGaussian.joint_event
    (full ++ sampled ++ [``FullRegular.trace_V, ``FullRegular.trace_strict_map,
      ``FullTransfer.Comparison.joint, ``FullTransfer.Comparison.bits,
      ``FullGaussian.adaptive_reconstruction, ``FullSigningQueries.probability_preservation_bits])
    true laterAssumptions
  let unsupported := ``FullRegular.TargetsDefined :: laterAssumptions
  checkGaussianProof ``FullGaussian.reached_hash_iff
    [``FullGaussian.ReachedTargets, ``QueryHash.context, ``Spec.SignLoop.HashTerminates,
      ``Spec.SignLoop.hashToPointUnbounded_some_iff,
      ``Spec.SignLoop.hashToPointUnbounded_eq_of_some] false unsupported
  checkGaussianProof ``FullGaussian.joint_event_reached
    (full ++ sampled ++ [``FullGaussian.ReachedTargets, ``FullGaussian.strict_trace_on_reached,
      ``FullGaussian.strict_law_reached, ``FullRegular.trace_dist, ``FullTransfer.transcript_Q_V,
      ``FullTransfer.Comparison.joint, ``FullTransfer.Comparison.bits,
      ``FullGaussian.adaptive_reconstruction, ``FullSigningQueries.probability_preservation_bits])
    true unsupported

end FalconQ64.Math.FullGaussianAudit
