/-
Proof dependencies sensitive to the choice of argument in the full paper.
Search types and opaque proof terms separately for intermediate conclusions.
A conjunction at the final API alone could conceal an unused proof.
-/
import FalconQ64.Refine.FullStatement
import FalconQ64.Refine.FullRustFinal
import FalconQ64.Math.FullTransferAudit
import FalconQ64.Math.FullExpansionRun
import FalconQ64.Refine.FullExpansionRun
import FalconQ64.Math.FullRetryHash
import FalconQ64.Refine.FullExpansionRepresentatives
import FalconQ64.Refine.FullPartition
import FalconQ64.Math.FullExpansionLevelDisplay
import FalconQ64.Math.FullExpansionRootDisplay
import FalconQ64.Math.IndependentCellFormula
import FalconQ64.Math.IndependentLeafGrid
import FalconQ64.Cert.FullQueryDisplay

set_option autoImplicit false

namespace FalconQ64.Math.PaperProofAudit
open Lean
open FalconQ64.Math.FullTransferAudit (verifyTransfer verifyArgument)

run_cmd do
  let reciprocal := [``pair_ratio_eq_zero, ``pair_rounding_bound, ``pair_eta_upper]
  verifyArgument ``pair_ratio_lt (``pair_ratio_gap :: reciprocal)
  let children := [``pair_mT_le, ``pair_harmonic_step] ++ reciprocal
  verifyArgument ``pair_preserves_range children
  verifyArgument ``pair_children_admitted (``pair_preserves_range :: children)
  verifyArgument ``FullExpansion.theorem1 (``pair_preserves_range :: children)
  verifyArgument ``FalconQ64.Refine.FullExpansion.rounded_pair_refines
    (``falcon_scalar.preparation.strict_tree.rounded_pair :: ``pair_preserves_range :: children)
  verifyArgument ``FalconQ64.Refine.FullExpansion.theorem123
    (``FullExpansion.theorem1 :: ``pair_preserves_range :: children)

run_cmd do
  let gramLimits := [``Gram.lifted_accumulator_limit, ``Gram.lifted_dot_lt]
  verifyArgument ``FalconQ64.Refine.Gram.cross_coefficients_loop0_triple gramLimits
  verifyArgument ``FalconQ64.Refine.Gram.gram_coefficients_loop0_triple gramLimits
  let det := [``Gram.lifted_offset_lt, ``Gram.lifted_subtrahend_le]
  verifyArgument ``FalconQ64.Refine.Gram.bind_lifted_loop3_triple det
  verifyArgument ``FalconQ64.Refine.FullExpansion.ExternalPrefix.byte_equality (gramLimits ++ det)
  let newton := [``NewtonRoot.comp_real_dBound, ``NewtonRoot.newton_prepare_dBound,
    ``NewtonRoot.dBound_five_lt, ``FullExpansion.Root.word_dBound, ``FullExpansion.Root.dBound_coefficients]
  verifyArgument ``FalconQ64.Refine.NewtonRoot.root_reciprocal_triple
    [``NewtonRoot.iterate_ranges, ``NewtonRoot.dBound_guard, ``NewtonRoot.dBound_five_lt]
  let weighted := newton ++ [``FullExpansion.Root.quotient, ``FullExpansion.Root.spectrum_weighted,
    ``FullExpansion.Root.R_bound, ``FullExpansion.Root.UR_bound, ``FullExpansion.Root.UR_scaled,
    ``FullExpansion.Root.unweighted, ``FullExpansion.Root.magnitude_from_error,
    ``FullExpansion.Root.magnitude_limit, ``FullExpansion.Root.signed_from_weighted]
  let absolute := [``FullExpansion.Root.spectrum, ``FullExpansion.Root.absolute,
    ``FullExpansion.Root.magnitude]
  verifyArgument ``FullExpansion.Root.estimate weighted absolute
  verifyArgument ``FullExpansion.Admission.root_estimate weighted absolute
  verifyArgument ``FalconQ64.Refine.FullExpansion.CodeSuccess.roots weighted absolute
  let stageEnergy := [``FullExpansion.Root.Prefix.stage_parseval,
    ``FullExpansion.Root.Prefix.perturbation, ``FullExpansion.Root.Prefix.rounding,
    ``FullExpansion.Root.Prefix.exact_le, ``FullExpansion.Root.Prefix.all_stages]
  let cross := stageEnergy ++ [``FullExpansion.Root.Prefix.valid_coefficients,
    ``FullExpansion.Root.Prefix.last_computed, ``FullExpansion.Root.Prefix.last_exact,
    ``FalconQ64.Refine.FullExpansion.CrossFFT.call_spec,
    ``FalconQ64.Refine.FullExpansion.CrossFFT.stage_spec,
    ``FalconQ64.Refine.FullExpansion.CrossFFT.Stage.join_result,
    ``FalconQ64.Refine.FullExpansion.CrossFFT.Input.transform,
    ``FalconQ64.Refine.FullExpansion.CrossFFT.Transform.top,
    ``FalconQ64.Refine.FullExpansion.CrossFFT.Transform.join,
    ``FalconQ64.Refine.FullExpansion.CrossFFT.Transform.words,
    ``FalconQ64.Refine.FullExpansion.CrossFFT.Transform.root_values]
  verifyArgument ``FalconQ64.Refine.FullExpansion.CrossFFT.valid_key cross
  verifyArgument ``FalconQ64.Refine.FullExpansion.ExternalPrefix.preparation
    (``FalconQ64.Refine.FullExpansion.CrossFFT.valid_key :: cross)
  verifyTransfer ``FalconQ64.Refine.FullExpansion.CrossFFT.valid_key
    [``falcon_scalar.preparation.strict_spectrum.four_coefficients,
      ``falcon_scalar.preparation.strict_spectrum.eight_coefficients,
      ``falcon_scalar.preparation.strict_spectrum.fft_to,
      ``falcon_scalar.preparation.strict_spectrum.join_layer]
  let signedPermutation := [``Gram.negaMul_abs_le_sq, ``Gram.sum_sq_partner,
    ``Gram.sum_sq_adj, ``Gram.gramA_coeff_le, ``Spectrum.gramInput_le_Sstar]
  verifyArgument ``Spectrum.gramInput_sqrt2_range signedPermutation
  let diagonal := signedPermutation ++ [``Spectrum.gramInput_split_range,
    ``Spectrum.gramInput_sqrt2_range, ``Spectrum.gramInput_merge_range, ``Spectrum.gramWords_error,
    ``FalconQ64.Refine.FullExpansion.DiagonalFFT.ranges, ``FalconQ64.Refine.FullExpansion.DiagonalFFT.recover,
    ``FalconQ64.Refine.FullExpansion.DiagonalFFT.transform, ``FalconQ64.Refine.FullExpansion.DiagonalFFT.evaluate,
    ``FalconQ64.Refine.FullExpansion.DiagonalFFT.certified, ``FalconQ64.Refine.FullExpansion.DiagonalFFT.Certificate.execute,
    ``FalconQ64.Refine.Gram.gram_coefficients_spec, ``FalconQ64.Refine.Gram.cross_coefficients_spec,
    ``FalconQ64.Refine.SelfAdjoint.selfadj_fft_triple, ``FalconQ64.Refine.Spectrum.evaluate_spec]
  verifyArgument ``FalconQ64.Refine.FullExpansion.CrossFFT.valid_key diagonal
  verifyArgument ``FalconQ64.Refine.FullExpansion.ExternalPrefix.preparation diagonal
  verifyTransfer ``FalconQ64.Refine.FullExpansion.CrossFFT.valid_key
    [``falcon_scalar.preparation.gram_ntt.gram_coefficients,
      ``falcon_scalar.preparation.gram_ntt.cross_coefficients,
      ``falcon_scalar.preparation.strict_spectrum.selfadj_fft,
      ``falcon_scalar.preparation.strict_spectrum.evaluate]
  let childMeans := [``FullExpansion.Precision.mean_rounding,
    ``FullExpansion.Precision.mean_increment, ``FullExpansion.Precision.eta_by_depth]
  verifyArgument ``FullExpansion.Precision.every_level childMeans [``te_etaLevel_le, ``te_eta_term_le]
  verifyArgument ``FullExpansion.Admission.factors
    (``FullExpansion.Precision.every_level :: childMeans)
  let ratios := [``FullExpansion.Factor.WidthRatios.near, ``FullExpansion.Factor.leaf_ratios, ``FullExpansion.Factor.paired_ratios,
    ``FullExpansion.Factor.width_ratios_of_word, ``FullExpansion.Factor.rhoW_lt, ``FullExpansion.Precision.reciprocal_factor,
    ``FullExpansion.Node.represented_layout, ``FalconQ64.Math.isigma_error]
  let oldNear := [``FullExpansion.Factor.rounded_near]
  verifyTransfer ``FullExpansion.Admission.factors ratios oldNear
  verifyTransfer ``FullExpansion.Level.setup_factors (``FullExpansion.Precision.leaf_layout :: ratios) oldNear
  verifyTransfer ``FullExpansion.Level.setup_centers ratios oldNear
  let masks := [``FullExpansion.Level.root_q16, ``FullExpansion.Level.Machine.root_temps, ``FullExpansion.Level.Machine.drive]
  let legacy := [``FalconQ64.Math.WordRange.setup_root, ``FullExpansion.Factor.rounded_near]
  verifyTransfer ``FalconQ64.Refine.DirectWalk.direct_drive_levels (masks ++ ratios) legacy
  verifyTransfer ``FullExpansion.Level.admission_machine (``FullExpansion.Level.root_q16 :: ratios) legacy
  verifyTransfer ``FullExpansion.Level.Machine.extra [``FullExpansion.Level.intermediate_error, ``FullExpansion.Level.intermediate_tight,
    ``FullExpansion.Level.intermediate_bound, ``FullExpansion.Level.packedIntermediate_eq, ``FullExpansion.Level.Machine.root_temps] legacy
  verifyTransfer ``FullExpansion.Level.Machine.both [``FullExpansion.Level.intermediate_error, ``FullExpansion.Level.intermediate_tight,
    ``FullExpansion.Level.Machine.extra_drive, ``FullExpansion.Level.shared_draw, ``FullExpansion.Level.independent_draw] legacy

  verifyTransfer ``Spectrum.root_diagonal
    [``Spectrum.diagClose_gramWords_strict, ``SelfAdjoint.fftSelfAdj_close_diagonal,
      ``SelfAdjoint.stage_err_diagonal, ``SelfAdjoint.product_range_of_error,
      ``SelfAdjoint.wordLimit_checks, ``SelfAdjoint.nu_lt,
      ``SelfAdjoint.gain_512, ``SelfAdjoint.gain_1024]
  let stageSum := [``FullExpansion.FFTSeries.discounts_lt, ``FullExpansion.FFTSeries.forward]
  let q32 := stageSum ++ [``FullExpansion.Q32.ForwardStep.bound_dim,
    ``FullExpansion.Q32.forward_geometric, ``FullExpansion.Q32.forward_error,
    ``FullExpansion.Q32.inverse_geometric, ``FullExpansion.Q32.inverse_relative_lt,
    ``FullExpansion.Q32.inverse_gain, ``FullExpansion.Q32.Trace.measured_bounds]
  let binary := stageSum ++ [``FullExpansion.Binary64.forward_geometric,
    ``FullExpansion.Binary64.forward_paper, ``FullExpansion.Binary64.Trace.initial_norm,
    ``FullExpansion.Binary64.Trace.error_paper, ``FullExpansion.Binary64.forward_limit,
    ``FullExpansion.Binary64.DualStep.lower, ``FullExpansion.Binary64.reciprocal,
    ``FullExpansion.Binary64.Twice.error, ``FullExpansion.Binary64.Trace.norm_lower]
  let oldBudget := [``FullExpansion.Q32.forward_budget, ``FullExpansion.Q32.inverse_budget,
    ``FullExpansion.Binary64.forward_budget]
  verifyTransfer ``FullExpansion.Binary64.Trace.measured_lower binary oldBudget
  verifyTransfer ``FullExpansion.Q32.forward_error
    (stageSum ++ [``FullExpansion.Q32.forward_geometric, ``FullExpansion.Q32.ForwardStep.bound_dim])
    oldBudget
  verifyTransfer ``FullExpansion.Q32.Trace.inverse_prefix
    [``FullExpansion.Q32.inverse_geometric, ``FullExpansion.Q32.inverse_relative_lt] oldBudget
  verifyTransfer ``FullExpansion.FFT.FixedRun.fndsa q32 oldBudget
  verifyTransfer ``FullExpansion.FFT.FixedRun.ntrugen q32 oldBudget
  verifyTransfer ``FullExpansion.FFT.FloatRun.reference binary oldBudget
  verifyTransfer ``FalconQ64.Refine.FullExpansion.ExternalPrefix.ntrugen q32 oldBudget
  verifyTransfer ``FalconQ64.Refine.FullExpansion.ExternalPrefix.reference binary oldBudget
  verifyTransfer ``FalconQ64.Refine.FullExpansion.ExternalPrefix.fixed_generator q32 oldBudget

  verifyTransfer ``quotient_digit_lower
    [``seed_relative_error_signed, ``seedE_argument, ``seed_floors_strict]
  verifyTransfer ``leaf_allowance_full
    [``invSqrt_relErr_full, ``one_step_signed, ``newton_floor_identity, ``leaf_normalization_tests]
  verifyTransfer ``FullGaussian.sequential_gaussians
    [``FullGaussian.tilt_three_point, ``FullGaussian.single_draw,
      ``FullGaussian.square_exp_moment]
  let projections := [``FullGaussian.projection_threshold, ``FullGaussian.projected_exception,
    ``FullGaussian.exception_rounding, ``IntegerReference.epsExpr_le, ``IntegerReference.cA_sq_u0,
    ``IntegerReference.cA_sq_u1, ``IntegerReference.distP_bad_le_expr, ``IntegerReference.distP_bad_le,
    ``IdealDensity.distP_mgf, ``IdealDensity.distP_tail, ``IdealDensity.distP_coord_tail]
  let exceptionProof := projections ++ [``IntegerReference.sqrtW_step_of_good,
    ``IntegerReference.sqrtW_of_good, ``IntegerReference.rangeFails_false_of_good,
    ``IntegerReference.candidateMap_eq_intMap, ``IntegerReference.attP_attInt_tv]
  let coarse := [``IntegerReference.epsExpr_le_coarse, ``GateNumbers.eps_union]
  verifyTransfer ``IntegerReference.distP_bad_le projections coarse
  verifyTransfer ``IntegerReference.attP_attInt_tv exceptionProof coarse
  verifyTransfer ``FullRetry.arithmetic_formula exceptionProof coarse
  verifyTransfer ``FullRetry.tv_at_target_of_comparisons exceptionProof coarse
  verifyTransfer ``FullSigningQueries.reconstruction_coupling exceptionProof coarse
  let byPowers := [``FullUniform.passNum_floor, ``FullUniform.passNum_eq,
    ``FullUniform.A_lower, ``FullUniform.passSum_lower]
  let byCoefficients := [``FullUniform.P_derivative, ``FullUniform.P_power_balance,
    ``FullUniform.P_power_step, ``FullUniform.byDerivative_eq,
    ``FullUniform.byDerivativeMass_eq, ``FullUniform.byDerivativeMass_lower,
    ``FullUniform.derivativeCount_floor, ``FullUniform.derivativeCount_passSum,
    ``FullUniform.lower_prefix, ``FullUniform.prefixReversed_correct,
    ``FullUniform.numerator_exact, ``FullUniform.natural_balance]
  verifyArgument ``FullUniform.numerical_bound byPowers byCoefficients
  verifyArgument ``FullUniform.numerical_recurrence byCoefficients
    (``FullUniform.derivativeCount_eq :: byPowers)
  verifyArgument ``FullUniform.numerical_agreement
    [``FullUniform.derivativeCount_eq, ``FullUniform.byDerivativeMass_eq,
      ``FullUniform.byDerivative_eq, ``FullUniform.P_power_step, ``FullUniform.P_derivative]
  let display := [``FullUniform.Display.rejection_interval, ``FullUniform.Display.mass_bounds,
    ``FullUniform.Display.count_bounds, ``FullUniform.Display.upperCount_eq,
    ``FullUniform.Display.buckets_eq, ``FullUniform.Display.atom_upper,
    ``FullUniform.Display.tail_bounds, ``FullUniform.Display.tilt_bounds,
    ``FullUniform.Display.exp_bounds, ``FullUniform.Display.tail_powers,
    ``FullUniform.prefixReversed_correct, ``FullUniform.derivativeCount_passSum]
  verifyArgument ``FullUniform.Display.derivative_interval
    (``FullUniform.numerical_agreement :: display)
  verifyArgument ``FullUniform.uniform_retry_rounded
    (``FullUniform.uniform_rejection :: display)

run_cmd do
  let position := [``QueryRetry.Decoder.retained_word, ``QueryRetry.Decoder.sum_range_mod,
    ``QueryRetry.Decoder.word_step, ``QueryRetry.Decoder.retained_uniform]
  verifyArgument ``QueryRetry.Decoder.conditional_uniform (``QueryRetry.Decoder.fixed_positions :: position)
  let vectors := [``QueryRetry.Decoder.retained_count,
    ``QueryRetry.Decoder.retained_success] ++ position
  verifyArgument ``QueryRetry.Decoder.hashLaw_some vectors
  verifyArgument ``QueryRetry.Decoder.uniform_test (``QueryRetry.Decoder.hashLaw_some :: vectors)
  let hashPrefixes := [``QueryRetry.Decoder.uniform_test, ``QueryRetry.Decoder.hashLaw_some,
    ``FullRetry.uniform_test_with_tv_limit] ++ vectors
  verifyArgument ``FullRetry.uniform_test_bound
    (``QueryUniformHash.uniform_bound_by_degree :: hashPrefixes)
  verifyArgument ``FullRetry.first_attempt_symbolic
    ([``DirectRetry.saltAtt_tv_le, ``QueryRetry.test_dominates_noSignature,
      ``FullRetry.tvLimit_lt] ++ hashPrefixes)
    [``FullRetry.uniform_test_bound, ``QueryUniformHash.uniform_bound_by_degree]
  verifyArgument ``FullRetry.first_attempt_with_margin
    ([``FullRetry.first_attempt_symbolic, ``QueryUniformHash.uniform_bound_by_degree] ++ hashPrefixes)
    [``FullRetry.uniform_test_bound]
  verifyTransfer ``FullRetry.first_attempt_of_comparisons
    [
      ``FullUniform.histVec_surjective,
      ``FullUniform.signaturePoint_surjective,
      ``FullUniform.xList_surjective,
      ``FullUniform.coset_sum_eq,
      ``FullUniform.dens_lower,
      ``IdealDensity.distP_dens_bounds,
      ``FullUniform.mass_le_average,
      ``FullUniform.passNum_floor,
      ``FullUniform.passNum_eq,
      ``FullUniform.A_eq_passSum,
      ``FullUniform.A_lower,
      ``FullUniform.weight_ratio,
      ``FullUniform.mass_norm_le,
      ``FullUniform.A_eq_mass,
      ``FullUniform.acceptance_lower,
      ``FullUniform.uniform_acceptance_lower,
      ``FullUniform.uniform_rejection,
      ``FullUniform.numerical_bound,
      ``FullUniform.uniform_retry_by_degree,
      ``QueryUniformHash.uniform_bound_by_degree,
      ``FullRetry.uniform_test_with_tv_limit,
      ``FullRetry.first_attempt_symbolic,
      ``QueryRetry.Decoder.retained_uniform]
    [
      ``QueryUniform.uniform_retry_by_degree,
      ``ProductReference.avg_le_prod,
      ``ProductReference.dens_upper,
      ``ProductReference.avg_gateFail_le,
      ``TargetCoset.coset_sum_le,
      ``GateNumbers.capFail_le,
      ``GateNumbers.normFail_le,
      ``GateNumbers.overflowCapPass_le]

run_cmd do
  let reindex := [``FullExpansion.Representatives.IsSystem.reindex,
    ``FullExpansion.Representatives.IsSystem.sum_eq, ``Spectrum.eval_conj]
  verifyArgument ``FullExpansion.Representatives.IsSystem.parseval (``KeyCondition.parseval :: reindex)
  verifyArgument ``FullExpansion.Representatives.slot_means
    ([``FullExpansion.Representatives.slot_system,
      ``FullExpansion.Representatives.IsSystem.means_eq_slots,
      ``FullExpansion.Representatives.IsSystem.S_sqNorm] ++ reindex)
  verifyArgument ``FullExpansion.admission_of_representatives
    ([``FullExpansion.Representatives.IsSystem.S_eq, ``FullExpansion.Representatives.IsSystem.T_eq,
      ``FullExpansion.admission_of_means] ++ reindex)
  verifyArgument ``Storage.visit_slot_layout [``Storage.nodeSlotEquiv]
  verifyArgument ``FalconQ64.Refine.FullExpansion.ExternalPrefix.slot_layout
    [``Storage.visit_slot_layout, ``Storage.encode_compact_layout,
     ``FalconQ64.Refine.FullExpansion.ExternalPrefix.accepted]
  verifyArgument ``FalconQ64.Refine.FullExpansion.ExternalPrefix.admission_of_representatives
    ([``FullExpansion.Representatives.IsSystem.keyCond_iff, ``Storage.encode_compact_layout,
      ``FalconQ64.Refine.FullExpansion.CodeSuccess.reader_layout,
      ``FalconQ64.Refine.FullExpansion.theorem123] ++ reindex)

run_cmd do
  let clip := [``FalconQ64.Math.FullExpansion.Precision.endpoints,
    ``FalconQ64.Math.FullExpansion.Precision.endpoint_margin,
    ``FalconQ64.Math.FullExpansion.Precision.ideal_word_margin,
    ``FalconQ64.Math.te_clip_leaf_word, ``FalconQ64.Math.te_clamp_dist]
  verifyArgument ``FalconQ64.Math.isigma_error clip
  let widths := ``FalconQ64.Math.isigma_error :: clip
  verifyArgument ``FalconQ64.Math.FullExpansion.Precision.paired_widths widths
  verifyArgument ``FalconQ64.Math.FullExpansion.Factor.paired_ratios widths
  verifyArgument ``FalconQ64.Math.FullExpansion.Admission.factors widths
  let admission := [``FalconQ64.Math.Theorem1.tree_admitted,
    ``FalconQ64.Math.buildLayout_admitted, ``FalconQ64.Math.pair_node_fits,
    ``FalconQ64.Math.tn_node_P_le, ``FalconQ64.Math.tn_mag_bound,
    ``FalconQ64.Math.pair_ratio_lt, ``FalconQ64.Math.tree_leaf_sigma_strict]
  verifyArgument ``FalconQ64.Math.FullExpansion.theorem1 (admission ++ widths)
  let geo := [``FalconQ64.Math.FullProjection.At.magnitude,
    ``FalconQ64.Math.FullProjection.cosine_gap, ``FalconQ64.Math.FullProjection.coordinate,
    ``FalconQ64.Math.FullProjection.projection_bound, ``FalconQ64.Math.FullProjection.certify,
    ``FalconQ64.Refine.Tree.projection_witness,
    ``FalconQ64.Refine.Tree.phase_projection, ``FalconQ64.Refine.Tree.phase_slot_bounded,
    ``FalconQ64.Refine.FullProjection.code_row, ``FalconQ64.Refine.FullProjection.code_rotation]
  let old := [``FalconQ64.Refine.Tree.phaseOk_all, ``FalconQ64.Refine.Tree.phaseRowsOk_get,
    ``FalconQ64.Refine.Tree.phase_rows_ok_0, ``FalconQ64.Refine.Tree.phase_rows_ok_1,
    ``FalconQ64.Refine.Tree.phase_rows_ok_2, ``FalconQ64.Refine.Tree.phase_rows_ok_3,
    ``FalconQ64.Refine.Tree.phase_rows_ok_4, ``FalconQ64.Refine.Tree.phase_rows_ok_5,
    ``FalconQ64.Refine.Tree.phase_rows_ok_6, ``FalconQ64.Refine.Tree.phase_rows_ok_7]
  verifyArgument ``FalconQ64.Refine.Tree.phaseTable_bounded geo old
  let phase := ``FalconQ64.Refine.Tree.phaseTable_bounded :: geo
  verifyArgument ``FalconQ64.Refine.FullExpansion.code_certified phase old
  verifyArgument ``FalconQ64.Refine.Tree.PHASE_spec phase old
  let tree := [``FalconQ64.Refine.Tree.PHASE_spec, ``FalconQ64.Refine.Tree.descend_loop_body,
    ``FalconQ64.Refine.TreeNode.rounded_pair_triple, ``FalconQ64.Refine.InvSqrt.rounded_leaf_isigmas_triple]
  verifyArgument ``FalconQ64.Refine.Tree.descend_spec (tree ++ phase) old
  verifyArgument ``FalconQ64.Refine.Tree.build_spec (tree ++ phase) old
  let checked := [``FalconQ64.Refine.Tree.descend_spec, ``FalconQ64.Refine.Tree.build_spec] ++
    tree ++ phase ++ admission ++ widths
  verifyArgument ``FalconQ64.Refine.FullExpansion.theorem2_valid checked old
  verifyArgument ``FalconQ64.Refine.FullExpansion.ExternalPrefix.preparation checked old

run_cmd do
  let ceil := [``FalconQ64.Cert.FullPartition.basic_eq,
    ``FalconQ64.Cert.FullPartition.bracket_envelope,
    ``FalconQ64.Cert.FullPartition.checks,
    ``FalconQ64.Cert.DirectDecoder.eps_le]
  let table := [``FalconQ64.Cert.FullPartition.cellCount_eq,
    ``FalconQ64.Cert.FullPartition.total_eq,
    ``FalconQ64.Cert.FullPartition.spare_eq] ++ ceil
  let capacity := [``FalconQ64.Cert.DirectDecoder.capacity,
    ``FalconQ64.Cert.DirectDecoder.cap_checks,
    ``FalconQ64.Cert.FullPartition.capacity_check] ++ table
  verifyArgument ``FalconQ64.Cert.FullPartition.basic_lengths ceil
  verifyArgument ``FalconQ64.Cert.FullPartition.allocated_total table
  verifyArgument ``FalconQ64.Cert.FullPartition.check_partition
    ([``FalconQ64.Cert.FullPartition.basic_lengths, ``FalconQ64.Cert.FullPartition.starts_list,
      ``FalconQ64.Cert.FullPartition.allocated_total, ``FalconQ64.Cert.FullPartition.ceiling_strict] ++ table)
  verifyArgument ``FalconQ64.Cert.DirectDecoder.capacity capacity
  verifyArgument ``FalconQ64.Refine.FullPartition.extracted_starts
    ([``FalconQ64.Cert.FullPartition.cumulative, ``FalconQ64.Refine.DirectGroup.startsArray_val] ++ table)
  verifyArgument ``FalconQ64.Refine.FullPartition.extracted_descriptor
    ([``FalconQ64.Cert.FullPartition.prefix_index, ``FalconQ64.Cert.FullPartition.starts_eq,
      ``FalconQ64.Refine.DirectGroup.descriptorAt_triple, ``falcon_scalar.direct_group.descriptor] ++ table)
  verifyArgument ``FalconQ64.Math.DirectEndpoint.endpointFits_of_admitted capacity
  verifyArgument ``FalconQ64.Math.IndependentLeafAlgorithm.weights_fit capacity
  verifyArgument ``FalconQ64.Math.FullTransfer.transcript_shared_V capacity
  verifyArgument ``FalconQ64.Math.FullTransfer.transcript_independent_V capacity
  verifyArgument ``FalconQ64.Refine.FullRust.leaf_profile capacity

run_cmd do
  let d5ExactNorm := [``FullExpansion.Factor.weightedGram_pair, ``FullExpansion.Factor.weightedGram_energy,
    ``FullExpansion.Factor.weightedGram_cauchy, ``FullExpansion.Factor.weightedGram_op_le,
    ``FullExpansion.Factor.weightedGram_norm_sq, ``FullExpansion.Factor.unit_gain_finite, ``FullExpansion.Factor.unit_gain_norm,
    ``FullExpansion.Factor.gram_fourier, ``FullExpansion.Factor.gram_op_le, ``FullExpansion.Factor.ideal_op_sq, ``FullExpansion.Factor.ideal_op_le,
    ``FalconQ64.Math.StoredTreeGain.sg_qm_upper]
  verifyArgument ``FullExpansion.Factor.ideal_shift d5ExactNorm
  let d5Shift := ``FullExpansion.Factor.Estimate.shift_gain :: ``FullExpansion.Factor.ideal_shift :: d5ExactNorm
  verifyArgument ``FullExpansion.Factor.Estimate.shift_op d5Shift
  verifyArgument ``FullExpansion.Level.Context.gain d5Shift
  verifyArgument ``FullExpansion.Level.setup_centers d5Shift
  verifyArgument ``FullExpansion.theorem3 d5Shift
  verifyArgument ``FalconQ64.Refine.WalkTotal.sample_pair_centers d5Shift
  verifyArgument ``FalconQ64.Refine.DirectWalk.direct_drive_levels d5Shift

run_cmd do
  let logs := [``FullGaussian.log_remainder, ``Real.hasSum_pow_div_log_of_abs_lt_one]
  let strict := [``FullGaussian.unitSquareBound_lt, ``FullGaussian.unit_square,
    ``FullGaussian.unit_square_strict] ++ logs
  verifyArgument ``FullGaussian.centered_square strict
  verifyArgument ``FullGaussian.quadratic_variance strict
  verifyArgument ``FullGaussian.sequential_gaussians_pmf (``FullGaussian.single_draw :: strict)
  verifyArgument ``FullGaussian.candidate_tree_analytic
    ([``FullGaussian.single_draw, ``CandidateDist.adaptive_R0] ++ strict)
  verifyArgument ``FullGaussian.candidate_output_renyi
    ([``FullGaussian.table_six_places, ``FullGaussian.table_rounding,
      ``FullGaussian.candidate_tree_analytic, ``CandidateDist.adaptive_R0] ++ strict)

/- The reported enclosures are checked on the quantities before outward
rounding. Decimal places that are informational in the paper are not
hypotheses of the argument below. -/
run_cmd do
  let coeff := [``FalconQ64.Cert.FullWeight.coeff_display, ``log_two_enclosure]
  verifyArgument ``FalconQ64.Cert.FullWeight.coeff_sum coeff
  verifyArgument ``DirectEndpoint.paper_endpoint
    (``FalconQ64.Cert.FullWeight.coeff_sum :: ``FullWeight.laurent_bound :: coeff)
  let tv := [``FullRetry.tvLimit_display, ``FullRetry.tv_scaled,
    ``ExpEnclosure.scaled_interval, ``ExpEnclosure.enclosure]
  verifyArgument ``FullRetry.tvLimit_lt tv
  verifyArgument ``FullRetry.first_attempt_of_comparisons tv
  let arith := [``FullRetry.arithmetic_limit_display, ``FullRetry.failure_exponent_interval,
    ``FullRetry.eventLimit_exponent]
  verifyArgument ``FullRetry.arithmetic_limit arith
  verifyArgument ``FullRetry.arithmetic_at_target_of_comparisons arith
  verifyArgument ``FullRetry.signing_success (tv ++ arith)
  verifyArgument ``FullExpansion.Level.Bounds.Display.affine
    [``FullExpansion.Level.Bounds.bBox_val, ``FullExpansion.Level.Bounds.aBox_val,
      ``FullExpansion.Level.Bounds.slope_val, ``FullExpansion.Level.Bounds.Display.logarithmic_sound,
      ``ExpEnclosure.scaled_interval, ``FullExpansion.Level.Bounds.Display.affine512,
      ``FullExpansion.Level.Bounds.Display.affine1024]
  verifyArgument ``FullExpansion.Level.Bounds.Display.ranges
    [``FullExpansion.Level.Bounds.Display.pair_max, ``FullExpansion.Level.pass_mono,
      ``FullExpansion.Level.Bounds.Display.range512, ``FullExpansion.Level.Bounds.Display.range1024,
      ``FalconQ64.Cert.BoxDisplay.decimal_sound]
  verifyArgument ``FalconQ64.Cert.FullQueryLoss.queryLoss_ceil
    [``FalconQ64.Cert.FullQueryLoss.queryLoss_display, ``FalconQ64.Cert.FullQueryLoss.Printed.ceil,
      ``FalconQ64.Cert.FullQueryLoss.rounded_512, ``FalconQ64.Cert.FullQueryLoss.rounded_1024,
      ``FalconQ64.Cert.FullQueryLoss.row_512, ``FalconQ64.Cert.FullQueryLoss.row_1024]
  verifyArgument ``FullExpansion.RootDisplay.upward
    [``FullExpansion.RootDisplay.rel_units, ``FullExpansion.RootDisplay.R_units,
      ``FullExpansion.RootDisplay.total_units, ``FalconQ64.Cert.BoxDisplay.decimal_sound]
  verifyArgument ``FullExpansion.RootDisplay.total_budget
    [``FullExpansion.RootDisplay.total_units, ``FalconQ64.Cert.BoxDisplay.scaled]
  verifyArgument ``IndependentLeafAlgorithm.PaperExample.outputs
    [``IndependentLeafAlgorithm.PaperExample.boundary, ``IndependentLeafAlgorithm.PaperExample.prefix_range,
      ``IndependentLeafAlgorithm.PaperExample.check_prefix_example, ``IndependentLeafAlgorithm.weight16_paper]
  let draw := ``FalconQ64.Spec.WalkSampler.directDraw
  if draw == `FalconQ64.Spec.DirectSigner.directDraw then
    verifyArgument `FalconQ64.Refine.DirectGroupBlock.execute_divergence
      [`FalconQ64.Refine.DirectGroupBlock.execute_renyi_eq, `FalconQ64.Refine.DirectGroupBlock.execute_uniform,
        `falcon_scalar.direct_group.draw_pair, `falcon_scalar.direct_group.reserve,
        `FalconQ64.Math.FullBlock.F_mixture, `FalconQ64.Math.FullBlock.F_bound,
        `FalconQ64.Cert.FullReserve.E_bound, `FalconQ64.Math.ReserveMixture.fibre_jensen]
  else if draw == `FalconQ64.Spec.IndependentSigner.directDraw then
    let position := [`FalconQ64.Refine.IndependentPosition.rustPosition_eq,
      `falcon_scalar.direct_group.draw_pair, `falcon_scalar.direct_group.low_word]
    verifyArgument `FalconQ64.Refine.IndependentPosition.rustPosition_read
      (`FalconQ64.Refine.IndependentWords.readWord_eq :: position)
    verifyArgument `FalconQ64.Refine.IndependentPosition.rustPosition_example
      (`FalconQ64.Math.IndependentLeafAlgorithm.PaperExample.boundary :: position)
  else throwError "Unknown sampler {draw}"

end FalconQ64.Math.PaperProofAudit

namespace FalconQ64.Refine.PaperProofAudit

open Lean
open FalconQ64.Math.FullTransferAudit (verifyTransfer)
open FalconQ64.Math.FullExpansion.Level

run_cmd do
  let draw := ``FalconQ64.Spec.WalkSampler.directDraw
  let (selected, other) ←
    if draw == `FalconQ64.Spec.DirectSigner.directDraw then
      pure (``shared_draw, ``independent_draw)
    else if draw == `FalconQ64.Spec.IndependentSigner.directDraw then
      pure (``independent_draw, ``shared_draw)
    else throwError "Unexpected mathematical sampler {draw}"
  let signedBlock := [``FalconQ64.Math.FullTransfer.candidate_shared_seven,
    ``FalconQ64.Math.FullTransfer.shared_block_divergence,
    ``FalconQ64.Math.FullTransfer.shared_block_renyi_eq,
    ``FalconQ64.Math.ReserveMixture.fibre_jensen]
  if draw == `FalconQ64.Spec.DirectSigner.directDraw then
    verifyTransfer ``WalkComparison.selectedPath signedBlock
      [``FalconQ64.Math.FullTransfer.candidate_shared_of_blocks]
  else
    verifyTransfer ``WalkComparison.selectedPath [``FalconQ64.Math.FullTransfer.candidate_independent_of_steps]
      signedBlock
  let blocked := [``FalconQ64.Math.WordRange.supported_walk_no_overflow]
  let d7 := [draw, selected, ``setup_context, ``FullExpansion.setup_machine,
    ``FullExpansion.active_draw_bound, ``Machine.drive, ``Context.range, ``Context.residual_lt,
    ``Bounds.ranges_sound, ``Machine.subtree, ``Machine.root_temps, ``Context.rawMax_real,
    ``Machine.raw_intermediate, ``Machine.words_safe, ``Machine.agreement, ``Within.agreement,
    ``FalconQ64.Math.WordRange.setup_slope, ``FalconQ64.Math.WordRange.setup_node,
    ``root_q16,
    ``FalconQ64.Math.Walk.fixed_drive_full_eq_virtual, ``DirectWalk.direct_drive_levels]
  verifyTransfer ``DirectWalk.direct_drive_machine d7 (other :: blocked)
  let rust := [``DirectWalk.direct_drive_machine, ``DirectWalkInst.direct_walk_refines_supported_holds,
    ``falcon_scalar.signing.SigningKey.walk, ``falcon_scalar.signing.sample_pair] ++ d7
  verifyTransfer ``WalkTotal.sample_pair_levels rust (other :: blocked)
  verifyTransfer ``FullRust.sample_attempt_correct rust (other :: blocked)
  verifyTransfer ``FullRust.rawTrial_correct rust (other :: blocked)
  let publicResult := [``WalkTotal.sample_pair_total, ``WalkTotal.sample_pair_levels,
    ``FullExpansion.CodeSuccess.levels, ``falcon_scalar.signing.sign_prepared] ++ rust
  verifyTransfer ``FullRust.Forgery.Inputs.theorem5_public publicResult blocked
  verifyTransfer ``FullRust.Forgery.Oracle.theorem5_public publicResult blocked
  logInfo m!"D.7 passed with {selected}"

end FalconQ64.Refine.PaperProofAudit
