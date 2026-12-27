/-
Full paper, dependency audit for Appendix C.5, Theorem 4, and the adaptive
attempt comparison. This test is a consumer of the proofs. It contributes
no mathematical premises to the statements being checked.
-/
import FalconQ64.Math.FullTransferRegular
import FalconQ64.Math.FullTransferOperational
import Lean

set_option autoImplicit false

namespace FalconQ64.Math.FullTransferAudit

open FalconQ64.Spec.DirectSigner (directGamma)

/-- Regression check against the displayed full-paper parameters. In
particular the common 2⁻⁸¹ denominator used internally at n = 1024
must agree with the paper's 2⁻⁷⁸ in the leaf proposition. -/
theorem parameters :
    directGamma .n512 = 5120 ∧ directGamma .n1024 = 1664 ∧
    FullLeaf.betaN .n512 = 2680 ∧ FullLeaf.betaN .n1024 = 3840 ∧
    FullLeaf.delta .n512 = 9 / 2 ^ 81 ∧ FullLeaf.delta .n1024 = 1 / 2 ^ 78 ∧
    FullGaussian.xHat .n512 = 67355 / 2 ^ 86 ∧
    FullGaussian.xHat .n1024 = 458394 / 2 ^ 86 := by
  norm_num [directGamma, FullLeaf.betaN, FullLeaf.delta, FullGaussian.xHat, FullGaussian.xNum]

open Lean

/-- Follow both types and proof terms, including private project declarations. -/
private def projectDeps (root : Name) (includeTypes : Bool := true) : Lean.Elab.Command.CommandElabM NameSet := do
  let env ← getEnv
  let kernel := env.checked.get
  let mut seen : NameSet := {}
  let mut pending := [root]
  while !pending.isEmpty do
    let declName := pending.head!
    pending := pending.tail!
    if seen.contains declName then continue
    let some moduleIx := env.getModuleIdxFor? declName | continue
    if !(`FalconQ64).isPrefixOf env.header.moduleNames[moduleIx.toNat]! then
      -- Save direct references to library lemmas for body-only checks.
      if !includeTypes then seen := seen.insert declName
      continue
    seen := seen.insert declName
    let some info := kernel.find? declName | throwError "Missing constant {declName}"
    if includeTypes then pending := info.type.getUsedConstants.toList ++ pending
    if let some proof := info.value? (allowOpaque := true) then
      pending := proof.getUsedConstants.toList ++ pending
  return seen

/-- Restrict the search to elaborated bodies. A declaration appearing
only in the type of an intermediate result is insufficient here. -/
def verifyArgument (root : Name) (required : List Name) (blocked : List Name := []) :
    Lean.Elab.Command.CommandElabM Unit := do
  let seen ← projectDeps root false
  for dep in blocked do
    if seen.contains dep then throwError "{root} has an unexpected argument using {dep}"
  for dep in required do
    unless seen.contains dep do throwError "{root} does not use {dep} in its proof"
  logInfo m!"Checked proof bodies for {root} ({seen.toList.length} declarations)"

/-- The old bounded-support comparison and the previous numerical
parameters are not part of the full-paper transfer. The tree orders
5120 and 1664 are unchanged. -/
private def previousPaper : List Name :=
  [`FalconQ64.Spec.DirectSigner.distV1,
   `FalconQ64.Spec.DirectSigner.attV1,
   `FalconQ64.Spec.DirectSigner.v1Kernel,
   `FalconQ64.Spec.DirectSigner.directTreeData,
   `FalconQ64.Spec.DirectSigner.directBeta,
   `FalconQ64.Spec.DirectSigner.directDelta,
   `FalconQ64.Spec.DirectSigner.directXNum,
   `FalconQ64.Spec.DirectSigner.directT,
   `FalconQ64.Spec.DirectSigner.directB,
   `FalconQ64.Spec.DirectSigner.directLoss,
   `FalconQ64.Spec.DirectSigner.directLossAt,
   `FalconQ64.Spec.DirectSigner.directLossLimit,
   `FalconQ64.Cert.DirectReserve.reserve_bound_512_of_le,
   `FalconQ64.Cert.DirectReserve.reserve_bound_1024_of_le,
   `FalconQ64.Math.DirectBlockTarget.directBetaN,
   `FalconQ64.Math.DirectBlockClosed.block_moment_target_holds,
   `FalconQ64.Math.DirectTransfer.candidate_direct_renyi,
   `FalconQ64.Math.DirectTransfer.direct_transcript_QdV1,
   `FalconQ64.Math.Adaptive.bounded_adaptive_moment,
   `FalconQ64.Math.Adaptive.bounded_adaptive_moment_common_tail]

/-- Check a full-paper proof against the dependency list and old constants. -/
def verifyTransfer (root : Name) (required : List Name) (extra : List Name := []) :
    Lean.Elab.Command.CommandElabM Unit := do
  let seen ← projectDeps root
  for dep in previousPaper ++ extra do
    if seen.contains dep then throwError "{root} unexpectedly uses {dep}"
  for dep in required do
    if !seen.contains dep then throwError "{root} does not reference {dep}"
  logInfo m!"Checked {seen.toList.length} project declarations for {root}"

/-- Both grid sizes use the Taylor and Laurent estimate with a separate
last floor, followed by the centered moment on the Appendix C.4 boxes. -/
def paperEndpoint : List Name :=
  [``FalconQ64.Cert.FullWeight.coeff_sum,
    ``FalconQ64.Cert.FullWeight.taylor_small,
    ``FalconQ64.Math.FullWeight.laurent_bound,
    ``FalconQ64.Math.FullWeight.taylor_bound,
    ``FalconQ64.Math.FullWeight.combined_lt,
    ``FalconQ64.Math.FullWeight.polynomial_relative,
    ``FalconQ64.Math.FullWeight.polynomial_abs,
    ``FalconQ64.Math.FullWeight.square_error,
    ``FalconQ64.Math.FullWeight.scale_error,
    ``FalconQ64.Math.FullWeight.exponent_error,
    ``FalconQ64.Math.FullWeight.assemble,
    ``FalconQ64.Math.FullWeight.mass_error,
    ``FalconQ64.Math.FullWeight.final_product,
    ``FalconQ64.Math.DirectEndpoint.exponent_paper,
    ``FalconQ64.Math.FullWeight.chi_error,
    ``FalconQ64.Math.FullWeight.square_product,
    ``FalconQ64.Math.FullWeight.Circuit.estimate,
    ``FalconQ64.Math.DirectEndpoint.circuit_spec,
    ``FalconQ64.Math.DirectEndpoint.distance_le,
    ``FalconQ64.Math.DirectEndpoint.polynomial_circuit,
    ``FalconQ64.Math.DirectEndpoint.squares_paper,
    ``FalconQ64.Math.DirectEndpoint.mass_paper,
    ``FalconQ64.Math.DirectEndpoint.estimate_paper,
    ``FalconQ64.Math.DirectEndpoint.relative_before_floor,
    ``FalconQ64.Math.DirectEndpoint.grid_floor,
    ``FalconQ64.Math.DirectEndpoint.paper_endpoint]

def paperLeaf : List Name :=
  [``FalconQ64.Math.FullLeaf.Window.fourier_tail_cube,
    ``FalconQ64.Math.FullLeaf.Window.gaussNorm_bounds_cube,
    ``FalconQ64.Math.FullLeaf.Window.ratio,
    ``FalconQ64.Math.FullLeaf.Window.tail_le,
    ``FalconQ64.Math.FullLeaf.rem_binomial,
    ``FalconQ64.Math.FullLeaf.rem_symmetric,
    ``FalconQ64.Math.FullLeaf.rem_convex,
    ``FalconQ64.Math.FullLeaf.rem_downward,
    ``FalconQ64.Math.FullLeaf.floor_max,
    ``FalconQ64.Math.FullLeaf.center_secant,
    ``FalconQ64.Math.FullLeaf.centered_sum,
    ``FalconQ64.Math.FullLeaf.local_moment,
    ``FalconQ64.Cert.FullMoment.Circuit.epsilonB,
    ``FalconQ64.Cert.FullMoment.Circuit.rem_val,
    ``FalconQ64.Cert.FullMoment.Circuit.total_val,
    ``FalconQ64.Cert.FullMoment.check_sound,
    ``FalconQ64.Cert.FullMoment.Display.upper_check,
    ``FalconQ64.Cert.FullMoment.Display.root_of_display,
    ``FalconQ64.Cert.FullMoment.root_sound]

/-- The two groups of neighbors and the relative excess recurrence
are used only with a shared reserve. -/
def paperBlock : List Name :=
  [``FalconQ64.Math.ReserveMixture.fibre_jensen,
    ``FalconQ64.Math.ReserveMixture.observed_moment_le,
    ``FalconQ64.Math.DirectBlockMoment.step_sum_le,
    ``FalconQ64.Math.DirectBlockMoment.request_sum_le,
    ``FalconQ64.Math.FullBlock.F_empty,
    ``FalconQ64.Math.FullBlock.active_sum,
    ``FalconQ64.Math.FullBlock.F_induction,
    ``FalconQ64.Math.FullBlock.F_expectation,
    ``FalconQ64.Math.FullReserveBinomial.moment_of_moved,
    ``FalconQ64.Cert.FullMomentShared.center_ratio,
    ``FalconQ64.Cert.FullMomentShared.exhausted22,
    ``FalconQ64.Cert.FullMomentFar.moved,
    ``FalconQ64.Cert.FullMomentFar.cap_sum_split,
    ``FalconQ64.Math.FullReserveBinomial.center_gain,
    ``FalconQ64.Math.FullLeafShared.bounds_strict,
    ``FalconQ64.Cert.FullMomentShared.power_checks,
    ``FalconQ64.Cert.FullMomentShared.boundary,
    ``FalconQ64.Cert.FullMomentFar.far_gaussian,
    ``FalconQ64.Cert.FullMomentFar.far_neighbor,
    ``FalconQ64.Cert.FullMomentFar.moved_split,
    ``FalconQ64.Cert.FullMomentShared.rectangle_bounds,
    ``FalconQ64.Cert.FullMomentFar.far_threshold]

def earlierBounds : List Name :=
  [`FalconQ64.Cert.DirectWeight.weightPoly_exp,
    `FalconQ64.Math.DirectEndpoint.endpoint_core,
    `FalconQ64.Math.DirectEndpoint.sqIter_rel,
    `FalconQ64.Math.DirectEndpoint.poly_bounds,
    `FalconQ64.Math.DirectEndpoint.poly_real,
    `FalconQ64.Math.FullBlock.F_potential,
    `FalconQ64.Math.FullBlock.reserve_potential,
    `FalconQ64.Math.DirectBlockMoment.step_bound,
    `FalconQ64.Math.DirectLeafMoment.exhausted_le,
    `FalconQ64.Math.DirectLeafMoment.moved_le,
    `FalconQ64.Math.DirectLeafMoment.centre_gain,
    `FalconQ64.Math.DirectLeafMoment.moment_le_of_cert_abs,
    `FalconQ64.Cert.DirectMoment.check_sound,
    `FalconQ64.Cert.DirectMoment.toCert]

run_cmd do
  let jensen := [``FalconQ64.Math.ReserveMixture.fibre_jensen,
    ``FalconQ64.Math.ReserveMixture.observed_moment_le, ``ConvexOn.map_sum_le, ``convexOn_rpow]
  let previousMix := [``FalconQ64.Math.holder_massOn, ``FalconQ64.Math.fiber_moment_le,
    ``FalconQ64.Math.likMoment_pushR_le]
  verifyArgument ``FalconQ64.Math.ReserveMixture.conditional_moment_le jensen previousMix
  verifyArgument ``FalconQ64.Math.FullBlock.F_mixture jensen previousMix
  verifyTransfer ``FalconQ64.Math.DirectEndpoint.cell_core
    (``FalconQ64.Math.DirectEndpoint.cell_dist_strict :: paperEndpoint) earlierBounds
  verifyTransfer ``FalconQ64.Math.FullBlock.block_divergence
    (paperEndpoint ++ paperLeaf ++ paperBlock) earlierBounds
  let candidate := paperEndpoint ++ paperLeaf ++ [``FalconQ64.Math.FullLeaf.betaN,
    ``FalconQ64.Math.FullLeaf.delta,
    ``FalconQ64.Math.FullGaussian.distV,
    ``FalconQ64.Math.FullTransfer.Comparison.seq_on]
  let transcript := [``FalconQ64.Math.FullTransfer.salted,
    ``FalconQ64.Math.FullTransfer.transcript]
  let shared := paperBlock ++ [``FalconQ64.Math.FullBlock.block_divergence,
    ``FalconQ64.Math.FullBlock.F_bound,
    ``FalconQ64.Math.FullBlock.F_mixture,
    ``FalconQ64.Math.ReserveMixture.conditional_moment_le,
    ``FalconQ64.Cert.FullReserve.E_bound,
    ``FalconQ64.Cert.FullMoment.tree_84_512_display,
    ``FalconQ64.Cert.FullMoment.tree_84_1024_display,
    ``FalconQ64.Cert.FullMoment.tree_84_512_ok,
    ``FalconQ64.Cert.FullMoment.tree_84_1024_ok,
    ``FalconQ64.Math.FullLeafShared.bounds,
    ``FalconQ64.Math.FullTransfer.liftZ_injective,
    ``FalconQ64.Math.FullTransfer.shared_block_renyi_eq,
    ``FalconQ64.Math.FullTransfer.shared_block_of_strict_bound,
    ``FalconQ64.Math.FullTransfer.shared_block_divergence,
    ``FalconQ64.Math.FullTransfer.candidate_shared_of_integer_blocks,
    ``FalconQ64.Math.FullTransfer.candidate_shared_seven,
    ``FalconQ64.Spec.DirectSigner.distQd]
  let independent := [``FalconQ64.Math.FullLeafIndependent.divergence,
    ``FalconQ64.Math.IndependentCellApprox.distribution,
    ``FalconQ64.Cert.FullMoment.tree_80_512_display,
    ``FalconQ64.Cert.FullMoment.tree_80_1024_display,
    ``FalconQ64.Cert.FullMoment.tree_80_512_ok,
    ``FalconQ64.Cert.FullMoment.tree_80_1024_ok,
    ``FalconQ64.Math.FullTransfer.shifted_gauss,
    ``FalconQ64.Math.FullTransfer.candidate_independent_of_steps,
    ``FalconQ64.Spec.IndependentSigner.distQd]
  let tree := [``FalconQ64.Math.FullGaussian.candidate_tree_renyi,
    ``FalconQ64.Math.FullGaussian.candidate_tree_summable,
    ``FalconQ64.Math.FullGaussian.distV,
    ``FalconQ64.Math.CandidateDist.distP]
  verifyTransfer ``FalconQ64.Math.FullTransfer.transcript_shared_V
    (candidate ++ transcript ++ shared) (independent ++ earlierBounds)
  verifyTransfer ``FalconQ64.Math.FullTransfer.transcript_independent_V
    (candidate ++ transcript ++ independent) (shared ++ earlierBounds)
  verifyTransfer ``FalconQ64.Math.FullTransfer.transcript_V_P
    (transcript ++ tree) [``FalconQ64.Math.CandidateDist.k4_summable_of_finite]
  verifyTransfer ``FalconQ64.Math.FullRegular.attempt_composition
    (candidate ++ transcript ++ shared ++ independent ++ tree)
  verifyTransfer ``FalconQ64.Math.FullRegular.unbounded_composition
    (candidate ++ transcript ++ shared ++ independent ++ tree ++
      [``FalconQ64.Math.FullRegular.strict_composition,
       ``FalconQ64.Math.FullRegular.trace_strict_on_support,
       ``FalconQ64.Math.FullRegular.targetsDefined_contexts,
       ``FalconQ64.Math.QueryHash.context,
       ``FalconQ64.Spec.SignLoop.hashToPointUnbounded,
       ``FalconQ64.Math.DirectCandidate.attempt_transcript_dist,
       ``FalconQ64.Math.IndependentCandidate.attempt_transcript_dist,
       ``FalconQ64.Math.DirectBlockDist.uniform_block_dist_holds,
       ``FalconQ64.Math.IndependentBlockDist.uniform_block_dist_holds])
  verifyTransfer ``FalconQ64.Math.FullRegular.trace_V
    (candidate ++ transcript ++ shared ++ independent ++
      [``FalconQ64.Math.DirectCandidate.transcript_clause2,
       ``FalconQ64.Math.IndependentCandidate.transcript_clause2,
       ``FalconQ64.Math.DirectBlockDist.uniform_block_dist_holds,
       ``FalconQ64.Math.IndependentBlockDist.uniform_block_dist_holds])
  verifyTransfer ``FalconQ64.Math.FullRegular.run_V
    (candidate ++ shared ++ independent ++
      [``FalconQ64.Math.FullRegular.run_dist,
       ``FalconQ64.Math.DirectCandidate.directStreamAttempt_splits,
       ``FalconQ64.Math.IndependentCandidate.directStreamAttempt_splits,
       ``FalconQ64.Math.DirectBlockDist.bind_map_comm])
  let irregular := candidate ++ tree ++ shared ++ independent ++
    [``FalconQ64.Math.IntegerReference.distP_irregular_le,
     ``FalconQ64.Math.FullRetry.irregular_at_target_of_comparisons]
  verifyTransfer ``FalconQ64.Math.FullRegular.regularExecution_window
    (irregular ++ [``FalconQ64.Math.FullRegular.trace_strict_returns,
      ``FalconQ64.Math.FullRegular.attemptsRegular_of_not_irregular,
      ``FalconQ64.Math.FullRetry.valid_context,
      ``FalconQ64.Math.FullRegular.irregularStreams_le_window,
      ``FalconQ64.Cert.FullQueryLoss.window])
  let exceptional := irregular ++ [``FalconQ64.Math.FullRegular.tv_of_agrees]
  verifyTransfer ``FalconQ64.Math.FullRegular.attempt_tv_of_agrees exceptional
  verifyTransfer ``FalconQ64.Math.FullRegular.transcript_tv_of_agrees_window
    (exceptional ++ [``FalconQ64.Math.FullRegular.anyHit_le,
      ``FalconQ64.Math.FullRegular.irregular_le,
      ``FalconQ64.Cert.FullQueryLoss.window])

end FalconQ64.Math.FullTransferAudit

#print axioms FalconQ64.Math.FullTransferAudit.parameters
#print axioms FalconQ64.Math.FullTransfer.transcript_shared_V
#print axioms FalconQ64.Math.FullTransfer.transcript_independent_V
#print axioms FalconQ64.Math.FullTransfer.transcript_V_P
#print axioms FalconQ64.Math.FullRegular.candidate_sizes
#print axioms FalconQ64.Math.FullRegular.candidate_comparisons
#print axioms FalconQ64.Math.FullRegular.attempt_composition
#print axioms FalconQ64.Math.FullRegular.trace_strict_returns
#print axioms FalconQ64.Math.FullRegular.strict_composition
#print axioms FalconQ64.Math.FullRegular.unbounded_composition
#print axioms FalconQ64.Math.FullRegular.regularExecution_window
#print axioms FalconQ64.Math.FullRegular.path_V
#print axioms FalconQ64.Math.FullRegular.run_V
#print axioms FalconQ64.Math.FullRegular.attemptOut_V
#print axioms FalconQ64.Math.FullRegular.trace_V
#print axioms FalconQ64.Math.FullRegular.attempt_tv_of_agrees
#print axioms FalconQ64.Math.FullRegular.transcript_tv_of_agrees_window
