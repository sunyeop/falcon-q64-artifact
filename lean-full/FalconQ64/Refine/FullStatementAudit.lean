/-
Proof and statement regression checks for the final polynomial-key
formulation. In particular the ideal forgery event must remain free
of any reference to preparation, the feature, or bounded support.
-/
import FalconQ64.Refine.FullStatement
import FalconQ64.Refine.FullPaperAudit

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.StatementAudit

open Lean
open FalconQ64.Math.FullTransferAudit (verifyTransfer verifyArgument)
open FalconQ64.Math.FullQueryAudit (common previousQueries)

private def paperSteps : List Name :=
  [``Math.pair_preserves_range, ``Math.pair_harmonic_step, ``Math.pair_eta_upper, ``Math.pair_ratio_gap,
    ``FalconQ64.Cert.FullWeight.coeff_display, ``Math.log_two_enclosure,
    ``Math.FullRetry.tvLimit_display, ``Math.FullRetry.tv_scaled, ``Math.ExpEnclosure.scaled_interval,
    ``Math.ExpEnclosure.enclosure, ``Math.FullRetry.arithmetic_limit_display,
    ``Math.FullRetry.failure_exponent_interval, ``Math.FullRetry.eventLimit_exponent,
    ``Math.FullRetry.first_attempt_symbolic, ``Math.FullRetry.uniform_test_with_tv_limit,
    ``Math.QueryRetry.Decoder.uniform_test, ``Math.QueryRetry.Decoder.retained_uniform,
    ``Math.QueryRetry.Decoder.retained_word, ``Math.QueryRetry.Decoder.retained_count,
    ``FalconQ64.Cert.FullPartition.capacity_check, ``FalconQ64.Cert.FullPartition.bracket_envelope,
    ``Math.FullGaussian.unit_square_strict, ``Math.FullGaussian.table_six_places, ``Math.FullExpansion.Factor.ideal_op_sq,
    ``Math.FullExpansion.Precision.endpoint_margin, ``Math.te_clip_leaf_word,
    ``FalconQ64.Refine.Tree.phase_slot_bounded, ``Math.FullProjection.At.magnitude]

run_cmd do
  let draw := ``FalconQ64.Spec.WalkSampler.directDraw
  let (leaf, other) ←
    if draw == `FalconQ64.Spec.DirectSigner.directDraw then
      pure (`falcon_scalar.direct_group.reserve, `falcon_scalar.direct_group.low_word)
    else if draw == `FalconQ64.Spec.IndependentSigner.directDraw then
      pure (`falcon_scalar.direct_group.low_word, `falcon_scalar.direct_group.reserve)
    else throwError "Unexpected mathematical sampler {draw}"
  let blocked := other :: previousQueries ++ Math.FullTransferAudit.earlierBounds ++
    [``Math.GateNumbers.eps_union, ``Math.IntegerReference.epsExpr_le_coarse,
     ``Experiment.Reader, ``Public.Reader, ``Delivers, ``WithSource.fromRow, ``Public.queries,
     ``Public.OnCalls, ``Public.full_guarantee, ``CheckedOutput.SafeQueries,
     ``CheckedOutput.Reached, ``CheckedOutput.BadCall, ``Clause1.theorem5_direct_rust_clause1_holds]
  let ideal := [``Math.FullIdeal.Basis.atPoint, ``Math.FullIdeal.Basis.finish,
    ``Math.FullIdeal.Basis.representative, ``Math.FullIdeal.Basis.attempt, ``Math.FullIdeal.replyMass,
    ``Math.FullIdeal.weight, ``Math.FullIdeal.Policy.wins, ``Math.FullIdeal.Game.conditional,
    ``Math.CandidateDist.distP, ``Math.CandidateDist.gaussPMF, ``Math.CandidateDist.pLeaf,
    ``Math.Walk.idealTreeOf, ``Spec.Output.integerOutcome, ``Spec.SignLoop.hashToPointUnbounded]
  verifyTransfer ``Math.FullIdeal.Game.success ideal (blocked ++
    [leaf, draw, ``Math.ForgeryBound.ReturnedKey, ``Spec.Storage.ExpandedKey, ``Spec.Expand.prepare,
     ``Math.IntegerReference.attInt, ``Spec.SignAttempt.candidateMap, ``Public.reference,
     ``Math.FullRegular.run, ``Math.FullQueryProcess.lastCounter, ``falcon_scalar.signing.sign_prepared])
  verifyTransfer ``Math.FullPublicSignature.verify
    [``Math.FullPublicSignature.decodeKey, ``Math.Gram.invIter, ``Spec.KeyDomain.field,
     ``Math.FullSignature.decode, ``Math.FullIdeal.recover, ``Spec.Output.paperGates,
     ``Spec.SignLoop.hashToPointUnbounded, ``Spec.Output.encodePaper]
    (blocked ++ [leaf, draw, ``Math.FullIdeal.Basis, ``KeyInput, ``Spec.KeyDomain.publicKey,
      ``Spec.Storage.ExpandedKey, ``Spec.Expand.prepare, ``falcon_scalar.signing.sign_prepared])
  verifyTransfer ``KeyInput.verify_prepared
    [``Math.FullPublicSignature.verify, ``Accepted.termination, ``Accepted.agreement,
     ``falcon_scalar.preparation.prepare_key_q64, ``falcon_scalar.signing.sign_prepared]
    (blocked ++ [``KeyInput.HashFor, ``Math.FullPublicTest.advantage, ``Public.freshBytes,
      ``Math.FullIdeal.Game.success])
  let links := common ++ ideal ++ Math.FullTransferAudit.paperEndpoint ++
    Math.FullTransferAudit.paperLeaf ++ paperSteps ++ [leaf, draw,
    ``falcon_scalar.direct_group.endpoint, ``DirectGroup.endpointAt_spec,
    ``DirectGroup.endpoint_proof, ``DirectGroup.endpoint_cell, ``DirectGroup.endpoint_paper,
    ``FullExpansion.ExternalPrefix.preparation, ``FullExpansion.ExternalPrefix.read_ntru,
    ``FullExpansion.DiagonalFFT.certified, ``FullExpansion.DiagonalFFT.Certificate.execute,
    ``FullExpansion.DiagonalFFT.evaluate, ``FullExpansion.DiagonalFFT.transform,
    ``Math.Spectrum.gramInput_le_Sstar, ``Math.Spectrum.gramInput_sqrt2_range,
    ``Math.Spectrum.gramInput_merge_range, ``Math.Spectrum.gramWords_error,
    ``Math.FullExpansion.Precision.mean_rounding, ``Math.FullExpansion.Precision.mean_increment,
    ``Math.FullExpansion.Precision.eta_by_depth, ``Math.FullExpansion.Precision.every_level,
    ``falcon_scalar.preparation.gram_ntt.gram_coefficients,
    ``falcon_scalar.preparation.gram_ntt.cross_coefficients,
    ``falcon_scalar.preparation.strict_spectrum.selfadj_fft,
    ``falcon_scalar.preparation.strict_spectrum.evaluate,
    ``FullExpansion.CrossFFT.valid_key, ``FullExpansion.CrossFFT.Transform.join,
    ``FullExpansion.CrossFFT.Transform.words, ``FullExpansion.CrossFFT.Transform.top,
    ``Math.FullExpansion.Root.Prefix.stage_parseval, ``Math.FullExpansion.Root.Prefix.all_stages,
    ``Math.FullExpansion.Root.signed_from_weighted, ``Math.FullExpansion.Root.UR_scaled,
    ``Math.NewtonRoot.dBound_five_lt, ``Math.Gram.lifted_dot_lt,
    ``Math.FullExpansion.Factor.width_ratios_of_word,
    ``Math.FullExpansion.Level.root_q16, ``Math.FullExpansion.Level.intermediate_tight,
    ``falcon_scalar.preparation.strict_spectrum.join_layer,
    ``falcon_scalar.preparation.strict_spectrum.fft_to,
    ``FullExpansion.appendix_b3, ``InvSqrt.loop_for_diagonal_full, ``Math.one_step_signed,
    ``Math.seed_relative_error_signed, ``Math.FullVariation.tv_of_renyi,
    ``Math.FullGaussian.projection_threshold, ``Math.FullGaussian.projected_exception,
    ``Math.FullGaussian.exception_rounding, ``Math.IntegerReference.epsExpr_le,
    ``Math.IntegerReference.distP_bad_le, ``Math.IntegerReference.attP_attInt_tv,
    ``Math.FullExpansion.Level.setup_context, ``Math.FullExpansion.Level.Context.theorem3,
    ``FullExpansion.ExternalPrefix.install_levels, ``FullExpansion.CodeSuccess.levels,
    ``Math.FullExpansion.Admission.levels, ``Math.FullExpansion.Level.Machine.drive,
    ``Math.FullExpansion.Level.Machine.attempt, ``Math.FullExpansion.Level.Machine.extra_drive,
    ``Math.FullExpansion.Level.Context.root_round, ``Math.FullExpansion.Level.Machine.traces,
    ``WalkTotal.sample_pair_total, ``FullExpansion.active_draw_bound,
    ``Math.FullIdeal.Models.stopped_mass, ``Math.FullIdeal.Models.total,
    ``Math.FullIdeal.prob_stopped, ``Math.FullIdeal.attempt_exact, ``Math.FullIdeal.point_exact,
    ``Math.QueryUniform.attInt_at, ``Math.FullIdeal.Basis.public_equations,
    ``Math.FullIdeal.Basis.coset, ``Math.FullReconstruction.integerOutcome_eq,
    ``Math.FullReconstruction.verifier_centered, ``Math.FullPublicTest.termination_iff,
    ``Math.FullPublicTest.advantage_iff, ``Math.FullPublicTest.law_eq,
    ``Math.FullAccepted.recover_words, ``Math.FullAccepted.candidate_encodes,
    ``Math.FullAccepted.ideal, ``Math.FullAccepted.fixed, ``Math.FullAccepted.ideal_history,
    ``Math.FullAccepted.feedback_segment, ``Math.FullAccepted.weight_segment,
    ``Math.FullSignature.unpack_pack, ``Math.FullSignature.decode_roundtrip,
    ``Math.FullSignature.public_reads, ``Math.FullAttemptLabel.parse_label,
    ``Math.FullAttemptLabel.stream_input, ``Math.FullAttemptLabel.message_input,
    ``Labels.hedged, ``Labels.label_bytes, ``Labels.after_salt, ``Labels.formatting,
    ``falcon_scalar.signing.pseudorandom_stream, ``falcon_scalar.signing.attempt_label,
    ``Accepted.Agreement.decodable, ``Accepted.trial_at, ``Accepted.response_valid, ``Accepted.observe_accepted,
    ``Accepted.agreement, ``Accepted.fixed_history, ``Forgery.Game.public_replies,
    ``Math.FullPublicSignature.verify, ``Math.FullPublicSignature.registered,
    ``Math.FullPublicSignature.inverse_slots, ``Math.FullPublicSignature.key_eq,
    ``Math.FullExpansion.Public.decode, ``Math.FullPublicSignature.verify_iff,
    ``KeyInput.verify_prepared, ``Accepted.termination, ``Forgery.Game.PublicReplies.verifies,
    ``Forgery.Game.verified_signatures,
    ``Public.singleRequest, ``Public.at_request, ``Forgery.Game.proposition3,
    ``KeyInput.HashFor, ``Forgery.Game.ReachedTests, ``Forgery.Game.hash_calls_iff,
    ``Forgery.Game.hash_for_iff,
    ``Forgery.Game.integer_message, ``Forgery.Game.integer_reference, ``Forgery.Game.integer_history,
    ``Forgery.Inputs.implementation, ``Forgery.Inputs.reference_eq,
    ``falcon_scalar.preparation.prepare_key_q64, ``falcon_scalar.signing.SigningKey.walk,
    ``falcon_scalar.signing.sample_pair, ``falcon_scalar.signing.sample_attempt,
    ``falcon_scalar.signing.sign_prepared, ``Public.deployed_byteLaw, ``Public.freshBytes,
    ``Public.deployed, ``Public.byteMeasurement_original, ``leaf_profile]
  let pmf := links ++ [``Forgery.Inputs.paper, ``Forgery.Inputs.integer, ``Public.verified,
    ``Public.byteAdvantage_le_sum, ``Public.freshBytes_fault_window]
  let tape := links ++ [``Forgery.Oracle.paper, ``Forgery.Oracle.integer,
    ``Forgery.Oracle.ideal_eq_conditional, ``Forgery.Game.average_charged,
    ``Forgery.Game.MeasurableSecrets.events, ``Math.FullMixture.PairTransfer.average,
    ``Public.freshBytes_fault_window]
  let onlyReached := ``KeyInput.AllQueries :: ``Forgery.Game.hash_calls :: blocked
  verifyTransfer ``Forgery.Inputs.theorem5_public pmf onlyReached
  verifyTransfer ``Forgery.Oracle.theorem5_public tape onlyReached
  verifyTransfer ``Forgery.Inputs.theorem5_reached_512 pmf onlyReached
  verifyTransfer ``Forgery.Inputs.theorem5_reached_1024 pmf onlyReached
  verifyTransfer ``Forgery.Oracle.theorem5_reached_512 tape onlyReached
  verifyTransfer ``Forgery.Oracle.theorem5_reached_1024 tape onlyReached
  verifyTransfer ``Forgery.Inputs.theorem5_512 (``Forgery.Game.hash_calls :: pmf) blocked
  verifyTransfer ``Forgery.Inputs.theorem5_1024 (``Forgery.Game.hash_calls :: pmf) blocked
  verifyTransfer ``Forgery.Oracle.theorem5_512 (``Forgery.Game.hash_calls :: tape) blocked
  verifyTransfer ``Forgery.Oracle.theorem5_1024 (``Forgery.Game.hash_calls :: tape) blocked

/- Check the profile-specific terms used to charge irregular attempts.
Following only bodies makes a common statement type insufficient here. -/
run_cmd do
  let draw := ``FalconQ64.Spec.WalkSampler.directDraw
  let (picked, other, code) ←
    if draw == `FalconQ64.Spec.DirectSigner.directDraw then
      pure ([``Math.FullTransfer.candidate_shared_V, ``Math.FullBlock.F_bound,
        ``Math.FullBlock.F_mixture, ``FalconQ64.Cert.FullReserve.E_bound],
        [``Math.FullTransfer.candidate_independent_V, `falcon_scalar.direct_group.low_word],
        [`falcon_scalar.direct_group.reserve, `FalconQ64.Refine.DirectGroupBlock.invoke_divergence,
         `FalconQ64.Refine.DirectGroupBlock.execute_potential,
         `FalconQ64.Refine.FullLeafRequests.decoded_eighth,
         `FalconQ64.Refine.FullLeafRequests.decoded_failure_zero])
    else if draw == `FalconQ64.Spec.IndependentSigner.directDraw then
      pure ([``Math.FullTransfer.candidate_independent_V, ``Math.IndependentCellApprox.distribution],
        [``Math.FullTransfer.candidate_shared_V, ``Math.FullBlock.F_bound, ``FalconQ64.Cert.FullReserve.E_bound,
         `falcon_scalar.direct_group.reserve],
        [`falcon_scalar.direct_group.low_word, `FalconQ64.Refine.IndependentWords.readWords_product,
         `FalconQ64.Refine.IndependentWords.readWord_eq,
         `FalconQ64.Refine.IndependentPosition.rustPosition_divergence,
         `FalconQ64.Refine.IndependentBound.extractedBlock_divergence_lt,
         `FalconQ64.Refine.IndependentAdaptiveBound.extracted_signed_divergence])
    else throwError "Unexpected mathematical sampler {draw}"
  let forbidden := ``Math.FullRegular.law_V :: other
  let target := [``sampler_comparison, ``WalkComparison.selectedComparison] ++ picked
  verifyArgument ``selected_code_comparison target forbidden
  let streams := [``Math.FullRegular.sampler_stream_irregular_eq,
    ``Math.FullRegular.attempt_irregular_of_stream, ``selected_code_comparison] ++ target
  let overflow := [``Math.ReconstructionError.target_limit_of_comparison,
    ``Math.ReconstructionError.stream_limit_of_comparison,
    ``Math.ReconstructionError.attempt_limit_of_comparison] ++ streams
  verifyArgument ``FalconQ64.Refine.ReconstructionError.overflow_le overflow forbidden
  let attempt := [``Math.FullRegular.PathComparison.irregular_at_target,
    ``Math.FullRegular.PathComparison.sampler_stream_irregular_le,
    ``Math.FullRegular.PathComparison.attempt_irregular_le,
    ``Math.FullRetry.irregular_at_target_of_comparisons] ++ streams
  verifyArgument ``rawTrial_uniform_error_le attempt forbidden
  let tv := ``Math.FullRegular.PathComparison.attempt_tv_of_agrees :: attempt
  verifyArgument ``rustAttempt_tv tv forbidden
  verifyArgument ``byteTrial_tv tv forbidden
  let coupling := [``byteTrial_tv, ``Public.byte_tv, ``Public.byteTrace_law, ``leaf_profile,
    ``falcon_scalar.preparation.prepare_key_q64, ``falcon_scalar.preparation.strict_tree.descend,
    ``falcon_scalar.preparation.strict_spectrum.fft_to, ``falcon_scalar.signing.SigningKey.walk,
    ``falcon_scalar.direct_group.draw_one, ``falcon_scalar.direct_group.draw_pair,
    ``falcon_scalar.mq.ntt_stage, ``falcon_scalar.mq2.ntt_stage, ``falcon_scalar.signing.sample_pair,
    ``falcon_scalar.signing.sample_attempt, ``falcon_scalar.signing.sign_prepared,
    ``Math.FullExpansion.theorem1, ``FullExpansion.theorem2, ``Math.FullExpansion.theorem3,
    ``Math.FullGaussian.sequential_gaussians, ``Math.FullGaussian.candidate_tree_renyi,
    ``Math.FullRetry.first_attempt_of_comparisons, ``Math.FullRetry.signing_success,
    ``Math.FullSigningQueries.reconstruction_coupling, ``Math.FullSigningQueries.retry_tail_lt,
    ``Math.FullSigningQueries.probability_preservation_bits, ``FalconQ64.Cert.FullQueryLoss.query_loss_le] ++
    paperSteps ++ tv ++ overflow ++ code
  -- The same private padding is used in the coupling. Only the general law
  -- needs the step from two-point mixtures to a measurable random tape.
  let mix := [``Math.FullMixture.PairTransfer.slope, ``Math.FullMixture.PairTransfer.affine,
    ``Math.FullMixture.PairTransfer.average, ``Public.pair_transfer, ``Public.average_fresh]
  let padding := [``Public.byteQueries_complete, ``Public.byte_reference_complete, ``Public.byteQueries_vacuous,
    ``Public.byte_completed_assumptions, ``Public.byte_live_initial, ``Public.owner_self]
  verifyArgument ``Public.freshBytes_bound_on_calls padding
  verifyArgument ``Public.average_original (mix ++ padding)
  verifyArgument ``Forgery.Inputs.theorem5_public (padding ++ coupling) forbidden
  verifyArgument ``Forgery.Oracle.theorem5_public (mix ++ padding ++ coupling) forbidden

end FalconQ64.Refine.FullRust.StatementAudit
