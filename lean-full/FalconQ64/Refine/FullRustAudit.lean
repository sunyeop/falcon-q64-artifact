/-
The public end-to-end proof must actually use the selected executable
definitions, the unrestricted comparison, and the full query budget.
These checks are consumers. No proof of a security statement imports them.
-/
import FalconQ64.Refine.FullRustFinal
import FalconQ64.Refine.FullForgeryLocal
import FalconQ64.Math.FullQueryAudit

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Audit

open Lean
open FalconQ64.Math.FullTransferAudit (verifyTransfer)
open FalconQ64.Math.FullQueryAudit (common previousQueries)
open FalconQ64.Math

run_cmd do
  let draw := ``FalconQ64.Spec.WalkSampler.directDraw
  let (leaf, other, selected) ←
    if draw == `FalconQ64.Spec.DirectSigner.directDraw then
      pure (`falcon_scalar.direct_group.reserve, `falcon_scalar.direct_group.low_word,
        [``FullBlock.F_bound, ``FullBlock.F_mixture,
          ``ReserveMixture.conditional_moment_le, ``Cert.FullReserve.E_bound])
    else if draw == `FalconQ64.Spec.IndependentSigner.directDraw then
      pure (`falcon_scalar.direct_group.low_word, `falcon_scalar.direct_group.reserve,
        [``FullLeafIndependent.divergence, ``IndependentCellApprox.distribution])
    else throwError "Unexpected mathematical sampler {draw}"
  let blocked := other :: previousQueries ++
    [``DirectOutput.direct_code_transcript, ``DirectOutput.attempt_loop_spec,
     ``Clause1.theorem5_direct_rust_clause1_holds]
  -- The actual finite-byte law Q has finite support, while the two
  -- Gaussian laws V and P on integer histories both require summability.
  let avoidFinite := [``CandidateDist.k4_summable_of_finite, ``CandidateDist.k4_seqDist_finite]
  verifyTransfer ``FullTransfer.attV_P [``FullGaussian.candidate_tree_renyi,
    ``FullGaussian.candidate_tree_summable, ``FullGaussian.distV] (avoidFinite ++ blocked)
  let key := [``falcon_scalar.preparation.prepare_key_q64,
    ``falcon_scalar.signing.SigningKey.from_prepared, ``falcon_scalar.preparation.strict_tree.descend,
    ``falcon_scalar.preparation.strict_spectrum.fft_to, ``Refine.FullExpansion.theorem123,
    ``Refine.FullExpansion.code_certified, ``install_exists]
  let body := [``falcon_scalar.signing.sample_candidate,
    ``falcon_scalar.signing.SigningKey.walk, ``falcon_scalar.signing.sample_pair,
    ``falcon_scalar.signing.LeafGroup.draw, ``falcon_scalar.direct_group.draw_pair,
    ``falcon_scalar.direct_group.draw_one, leaf, ``falcon_scalar.mq.ntt_stage,
    ``falcon_scalar.mq2.ntt_stage]
  let fresh := [``Public.queries, ``Public.api, ``WithSource.execute,
    ``WithSource.sign_prepared, ``WithSource.sample_attempt, ``WithSource.fromRow]
  let deployed := [``Public.deployed, ``Public.streamAdvantage,
    ``CheckedOutput.execute, ``falcon_scalar.signing.pseudorandom_stream,
    ``falcon_scalar.signing.sign_prepared, ``falcon_scalar.signing.sample_attempt]
  let transfer := common ++ selected ++ key ++ body ++ fresh ++
    [draw, ``FullQueryProcess.stateful_charged_prefix, ``FullQueryProcess.stoppedCallsWithState_transfer,
     ``FullSigningQueries.stateful_stopped_with_slack, ``Cert.FullQueryLoss.absorb,
     ``FullRegular.irregular_le, ``FullGaussian.candidate_tree_renyi,
     ``FullGaussian.candidate_tree_summable, ``FullTransfer.Comparison.seq_on,
     ``DirectWalkInst.direct_walk_refines_supported_holds, ``Experiment.conditional_tv,
     ``Public.api_of_safe, ``Public.event_le, ``Public.queries_complete, ``Public.reference_complete,
     ``Public.theorem5_on_calls]
  let cost := [``Public.measured_at, ``Public.measured_exact, ``WithSource.FaultAt,
    ``rawTrial_status, ``Public.singleTrace_law, ``Public.measured_success,
    ``Public.proposition3_on_calls, ``Public.failure_on_calls]
  verifyTransfer ``Public.full_guarantee (transfer ++ deployed ++ cost) blocked
  let event := transfer ++ [``Forgery.Game.forges, ``Forgery.Game.completed,
    ``Forgery.Game.forgery_on_calls]
  verifyTransfer ``Forgery.Game.theorem5_on_calls_512 event blocked
  verifyTransfer ``Forgery.Game.theorem5_on_calls_1024 event blocked
  verifyTransfer ``Forgery.Game.deployed_on_calls_512 (event ++ deployed) blocked
  verifyTransfer ``Forgery.Game.deployed_on_calls_1024 (event ++ deployed) blocked

end FalconQ64.Refine.FullRust.Audit
