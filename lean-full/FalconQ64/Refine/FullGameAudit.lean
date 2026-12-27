/-
Trace the actual proof terms of the two final forgery bounds.
In particular the direct statement about sign_prepared must not need
a SHAKE reader that can realize every independent tape.
-/
import FalconQ64.Refine.FullExternal
import FalconQ64.Math.FullQueryAudit

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.GameAudit

open Lean
open FalconQ64.Math.FullTransferAudit (verifyTransfer)
open FalconQ64.Math.FullQueryAudit (common previousQueries)
open FalconQ64.Math

run_cmd do
  let draw := ``FalconQ64.Spec.WalkSampler.directDraw
  let path := ``FalconQ64.Spec.WalkSampler.distQd
  let (leaf, other, selected, unused) ←
    if draw == `FalconQ64.Spec.DirectSigner.directDraw then
      pure (`falcon_scalar.direct_group.reserve, `falcon_scalar.direct_group.low_word,
        [``FullBlock.F_bound, ``FullBlock.F_mixture, ``ReserveMixture.conditional_moment_le,
          ``Cert.FullReserve.E_bound], [``FullTransfer.candidate_independent_V])
    else if draw == `FalconQ64.Spec.IndependentSigner.directDraw then
      pure (`falcon_scalar.direct_group.low_word, `falcon_scalar.direct_group.reserve,
        [``FullLeafIndependent.divergence, ``IndependentCellApprox.distribution],
        [``FullTransfer.candidate_shared_V, ``FullBlock.block_divergence])
    else throwError "Unexpected mathematical sampler {draw}"
  let blocked := other :: previousQueries ++
    [``DirectOutput.direct_code_transcript, ``DirectOutput.attempt_loop_spec,
     ``CheckedOutput.SafeQueries, ``CheckedOutput.Reached, ``CheckedOutput.BadCall,
     ``Clause1.theorem5_direct_rust_clause1_holds]
  verifyTransfer ``WalkComparison.selectedPath (path :: selected) (blocked ++ unused)
  verifyTransfer ``sampler_comparison (path :: ``WalkComparison.selectedComparison :: selected)
    (blocked ++ unused)
  let key := [``falcon_scalar.preparation.prepare_key_q64,
    ``falcon_scalar.signing.SigningKey.from_prepared, ``falcon_scalar.preparation.strict_tree.descend,
    ``falcon_scalar.preparation.strict_spectrum.fft_to, ``Refine.FullExpansion.theorem123,
    ``Refine.FullExpansion.code_certified, ``install_exists, ``Public.key_guarantee, ``KeyGuarantee,
    ``Refine.FullExpansion.CodeSuccess.executable, ``Refine.FullExpansion.CodeSuccess.roots,
    ``Refine.FullExpansion.CodeSuccess.nodes, ``Refine.FullExpansion.CodeSuccess.widths,
    ``candidate_guarantee, ``FullGaussian.all_integer_paths, ``WalkComparison.selectedPath]
  let body := [``falcon_scalar.signing.sample_candidate, ``falcon_scalar.signing.SigningKey.walk,
    ``falcon_scalar.signing.sample_pair, ``falcon_scalar.signing.LeafGroup.draw,
    ``falcon_scalar.direct_group.draw_pair, ``falcon_scalar.direct_group.draw_one, leaf,
    ``falcon_scalar.mq.ntt_stage, ``falcon_scalar.mq2.ntt_stage, ``CheckedOutput.execute,
    ``falcon_scalar.signing.pseudorandom_stream, ``falcon_scalar.signing.sign_prepared,
    ``falcon_scalar.signing.sample_attempt, ``CheckedExact.original, ``CheckedExact.interpret,
    ``ReconstructionError.sample_attempt_status, ``WithSource.Measured]
  let transfer := common ++ selected ++ key ++ body ++
    [draw, ``WalkComparison.selectedComparison, ``FullQueryProcess.stateful_charged_prefix,
     ``FullQueryProcess.stoppedCallsWithState_transfer, ``FullSigningQueries.stateful_stopped_with_slack,
     ``Cert.FullQueryLoss.absorb, ``FullRegular.irregular_le, ``FullGaussian.candidate_tree_renyi,
     ``FullGaussian.candidate_tree_summable, ``FullTransfer.Comparison.seq_on,
     ``DirectWalkInst.direct_walk_refines_supported_holds, ``byteTrial_tv,
     ``Public.deployed, ``Public.byteAdvantage, ``Public.freshBytes, ``Public.byteMeasurement_original,
     ``Public.deployed_byteLaw, ``Public.deployed_byteDelta, ``Public.byteTrace_law,
     ``Public.freshBytes_bound_on_calls, ``Public.byteQueries_complete, ``Public.byte_reference_complete,
     ``Public.freshBytes_fault_window, ``Public.byteRun_error, ``Public.verified]
  let independentReader := [``Experiment.Reader, ``Public.Reader, ``Delivers, ``WithSource.fromRow,
    ``Public.queries, ``Public.OnCalls, ``Public.full_guarantee]
  let event := [``Forgery.Game.forges, ``Forgery.Game.completed, ``Forgery.Game.byteTest,
    ``Forgery.Game.full]
  verifyTransfer ``Forgery.Game.full_512 (transfer ++ event) (blocked ++ independentReader)
  verifyTransfer ``Forgery.Game.full_1024 (transfer ++ event) (blocked ++ independentReader)
  let boundary := transfer ++ event ++
    [``Forgery.Inputs.full, ``Forgery.Game.source_probabilities, ``Public.hashCalls_iff,
      ``Refine.FullExpansion.ExternalPrefix.refines, ``FullSigningQueries.TestBound,
      ``FullRetry.oneQueryBound_iff, ``FullRetry.testOnTapes, ``QueryHash.challenge]
  verifyTransfer ``Forgery.Inputs.full_512 boundary (blocked ++ independentReader)
  verifyTransfer ``Forgery.Inputs.full_1024 boundary (blocked ++ independentReader)
  verifyTransfer ``Forgery.Game.with_source
    (transfer ++ [``Public.freshBytes_eq, ``Public.queries, ``Experiment.Reader, ``Public.OnCalls,
      ``WithSource.fromRow, ``Public.proposition3_on_calls, ``Public.verified_with_source]) blocked

end FalconQ64.Refine.FullRust.GameAudit
