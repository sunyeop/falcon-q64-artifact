/-
In the extension to arbitrary laws, the ideal event is bounded after
averaging. Check that the pair transfer and the averaging step both occur
in the proof, along with the actual sampled and labeled executions.
-/
import FalconQ64.Refine.FullAverageGame
import FalconQ64.Math.FullQueryAudit

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.AverageAudit

open Lean
open FalconQ64.Math.FullTransferAudit (verifyTransfer)
open FalconQ64.Math.FullQueryAudit (common previousQueries)

run_cmd do
  let draw := ``FalconQ64.Spec.WalkSampler.directDraw
  let (leaf, other) ←
    if draw == `FalconQ64.Spec.DirectSigner.directDraw then
      pure (`falcon_scalar.direct_group.reserve, `falcon_scalar.direct_group.low_word)
    else if draw == `FalconQ64.Spec.IndependentSigner.directDraw then
      pure (`falcon_scalar.direct_group.low_word, `falcon_scalar.direct_group.reserve)
    else throwError "Unexpected mathematical sampler {draw}"
  let blocked := other :: previousQueries ++
    [``Experiment.Reader, ``Public.Reader, ``Delivers, ``WithSource.fromRow, ``Public.queries,
     ``Public.OnCalls, ``Public.full_guarantee, ``Public.streamAdvantage]
  let average := common ++
    [``Math.FullMixture.PairTransfer.average, ``Math.FullMixture.PairTransfer.affine,
     ``Math.FullMixture.pair_prob, ``Public.hashCalls_pair, ``Public.pair_transfer,
     ``Public.average_fresh, ``Public.freshBytes_bound_on_calls,
     ``Public.reference_reweight, ``Public.fresh_reweight, ``Public.hashCalls_iff,
     ``Math.FullRetry.oneQueryBound_iff, ``Public.ByteLive, ``Public.fixedAt]
  let rust := [leaf, draw, ``falcon_scalar.signing.sign_prepared,
    ``falcon_scalar.signing.pseudorandom_stream, ``falcon_scalar.signing.sample_attempt,
    ``falcon_scalar.signing.SigningKey.walk, ``falcon_scalar.preparation.prepare_key_q64,
    ``falcon_scalar.preparation.strict_tree.descend, ``falcon_scalar.preparation.strict_spectrum.fft_to,
    ``Refine.FullExpansion.ExternalPrefix.refines, ``Public.key_guarantee, ``WalkComparison.selectedPath,
    ``Public.byteMeasurement_original, ``Public.byte_call, ``Public.deployed_byteLaw, ``Public.gap_eq,
    ``Public.average_original, ``Public.average_estimate, ``Public.freshBytes_fault_window,
    ``Public.freshBytes_failures_on_calls, ``Forgery.Game.completed, ``Forgery.Game.forges,
    ``Forgery.Game.average]
  verifyTransfer ``Public.average_fresh average blocked
  verifyTransfer ``Forgery.Inputs.average_512 (average ++ rust) blocked
  verifyTransfer ``Forgery.Inputs.average_1024 (average ++ rust) blocked

end FalconQ64.Refine.FullRust.AverageAudit
