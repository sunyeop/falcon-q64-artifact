/-
Check that both public formulations use the preparation, per-profile
leaf estimates and whole-signature comparison for the chosen extraction.
Include both the byte test and the actual sign_prepared definition.
-/
import FalconQ64.Refine.FullOracle
import FalconQ64.Refine.FullAverageAudit
import FalconQ64.Refine.ByteHybridAudit

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.PaperAudit

open Lean
open FalconQ64.Math.FullTransferAudit (verifyTransfer)
open FalconQ64.Math.FullQueryAudit (common previousQueries)

run_cmd do
  let draw := ``FalconQ64.Spec.WalkSampler.directDraw
  let (selected, other) ←
    if draw == `FalconQ64.Spec.DirectSigner.directDraw then
      pure ([`falcon_scalar.direct_group.reserve,
             `FalconQ64.Refine.DirectGroupBlock.invoke_divergence,
             `FalconQ64.Refine.DirectGroupBlock.execute_potential,
             `FalconQ64.Refine.FullLeafRequests.decoded_eighth,
             `FalconQ64.Refine.FullLeafRequests.decoded_failure_zero,
             ``Math.FullBlock.F_bound, ``Math.FullBlock.F_mixture, ``Cert.FullReserve.E_bound],
        `falcon_scalar.direct_group.low_word)
    else if draw == `FalconQ64.Spec.IndependentSigner.directDraw then
      pure ([`falcon_scalar.direct_group.low_word,
             `FalconQ64.Refine.IndependentWords.readWords_product,
             `FalconQ64.Refine.IndependentWords.readWord_eq,
             `FalconQ64.Refine.IndependentAdaptiveBound.extracted_signed_divergence,
             `FalconQ64.Refine.IndependentPosition.rustPosition_divergence,
             `FalconQ64.Refine.IndependentBound.extractedBlock_divergence_lt,
             ``Math.FullLeafIndependent.divergence],
        `falcon_scalar.direct_group.reserve)
    else throwError "Unexpected mathematical sampler {draw}"
  let blocked := other :: previousQueries ++
    [``Experiment.Reader, ``Public.Reader, ``Delivers, ``WithSource.fromRow, ``Public.queries,
     ``Public.OnCalls, ``Public.full_guarantee, ``Public.streamAdvantage,
     ``CheckedOutput.SafeQueries, ``CheckedOutput.Reached, ``CheckedOutput.BadCall,
     ``Clause1.theorem5_direct_rust_clause1_holds]
  let key := [``FullExpansion.ExternalPrefix.preparation, ``FullExpansion.ExternalPrefix.byte_equality,
     ``FullExpansion.ExternalPrefix.no_failure, ``FullExpansion.ExternalPrefix.tree_with_factors,
     ``FullExpansion.ExternalPrefix.install_with_factors, ``FullExpansion.workspace_initialized,
     ``FullExpansion.CodeSuccess.executable, ``FullExpansion.CodeSuccess.nodes,
     ``FullExpansion.CodeSuccess.roots, ``FullExpansion.CodeSuccess.widths,
     ``Math.FullExpansion.Admission.factor_certificate, ``falcon_scalar.preparation.prepare_key_q64,
     ``falcon_scalar.preparation.strict_tree.descend, ``falcon_scalar.preparation.strict_spectrum.fft_to,
     ``falcon_scalar.signing.SigningKey.from_prepared, ``Public.key_guarantee,
     ``Forgery.Inputs.implementation, ``leaf_profile]
  let rust := common ++ selected ++ key ++
    [draw, ``falcon_scalar.signing.sign_prepared, ``falcon_scalar.signing.pseudorandom_stream,
     ``falcon_scalar.signing.sample_attempt, ``falcon_scalar.signing.SigningKey.walk,
     ``falcon_scalar.mq.ntt_stage, ``falcon_scalar.mq2.ntt_stage,
     ``falcon_scalar.direct_group.draw_one, ``falcon_scalar.direct_group.draw_pair,
     ``DirectWalkInst.direct_walk_refines_supported_holds, ``WalkComparison.selectedPath,
     ``Math.FullGaussian.all_integer_paths, ``Math.FullGaussian.candidate_tree_summable,
     ``Public.byteMeasurement_original, ``Public.deployed_byteLaw, ``Public.hashCalls_iff,
     ``Public.freshBytes_bound_on_calls, ``Public.freshBytes_fault_window,
     ``Public.byte_call, ``Forgery.Game.forges, ``Forgery.Game.completed]
  let pmf := rust ++ [``Forgery.Inputs.paper, ``Forgery.Inputs.full_hybrid,
    ``Forgery.Game.full, ``Public.verified, ``Public.byteAdvantage_le_live_mul]
  let general := rust ++ [``Forgery.Oracle.fixedAt_game, ``Forgery.Oracle.paper,
    ``Forgery.Game.MeasurableSecrets.events, ``Forgery.Game.average, ``Public.average_original,
    ``Public.pair_transfer, ``Math.FullMixture.PairTransfer.average, ``Public.gap_eq]
  verifyTransfer ``Forgery.Inputs.paper_512 pmf blocked
  verifyTransfer ``Forgery.Inputs.paper_1024 pmf blocked
  verifyTransfer ``Forgery.Oracle.paper_512 general blocked
  verifyTransfer ``Forgery.Oracle.paper_1024 general blocked

end FalconQ64.Refine.FullRust.PaperAudit
