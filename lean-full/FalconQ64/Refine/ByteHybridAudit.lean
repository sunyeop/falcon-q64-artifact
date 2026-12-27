/-
Dependency checks for the byte hybrid. Audit the actual kernel terms
of both degree instances, in the selected Rust extraction.
-/
import FalconQ64.Refine.ByteHybridGame
import FalconQ64.Refine.FullGameAudit

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.ByteHybridAudit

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
     ``Public.OnCalls, ``Public.full_guarantee, ``Public.streamAdvantage,
     `FalconQ64.Refine.FullRust.Public.singleAdvantage,
     `FalconQ64.Refine.FullRust.Public.streamAdvantage_le_sum,
     `FalconQ64.Refine.FullRust.Public.streamAdvantage_le_mul]
  let rows := [``Public.byteHybridLaw, ``Public.byteChallengeRows, ``Public.byteReply,
    ``Public.byteNext_labeled, ``Public.uniformRow, ``Public.labeledRow,
    ``Public.byteHybridLaw_zero, ``Public.byteHybridLaw_step, ``Public.byteHybridLaw_past,
    ``Public.byteObservation, ``Public.byteRowGap_sum, ``Public.byteSingleAdvantage,
    ``Public.byteAdvantage_le_sum]
  let stop := [``Public.ByteChallenged, ``Public.feedback_challenge_unused,
    ``Public.byteObservation_challenge_unused, ``Public.byteSingleAdvantage_le_reach,
    ``Public.byteSingleAdvantage_unused, ``Public.byteChallenged_live,
    ``Public.byteAdvantage_le_prefix_sum, ``Public.byteAdvantage_le_prefix_mul,
    ``Public.byteAdvantage_le_live_mul]
  verifyTransfer ``Public.byteAdvantage_le_mul rows blocked
  verifyTransfer ``Public.byteAdvantage_le_live_mul (rows ++ stop) blocked
  verifyTransfer ``Public.byteHybridLaw_support
    [``CheckedOutput.labelRows_supported, ``Public.byteChallengeRows_supported,
     ``Public.byteHybridLaw_step] blocked
  let game := common ++ rows ++ stop ++
    [leaf, draw, ``falcon_scalar.signing.sign_prepared, ``falcon_scalar.signing.pseudorandom_stream,
     ``falcon_scalar.signing.sample_attempt, ``falcon_scalar.signing.SigningKey.walk,
     ``falcon_scalar.preparation.prepare_key_q64, ``Public.deployed_byteLaw, ``Public.deployed_byteDelta,
     ``Public.ByteLive, ``Public.hashCalls_iff, ``Public.byteAdvantage_le_mul,
     ``Public.byteEstimate_of_fresh, ``Public.deployed_byteFailure_hybrid,
     ``Public.deployed_byteReportedFailure_hybrid, ``Public.deployed_byteFault_hybrid,
     ``Public.deployed_byteFault_window_hybrid, ``Public.reportedFailure,
     ``Forgery.Game.completed, ``Forgery.Game.forges, ``Forgery.Game.byteTest,
     ``Forgery.Inputs.full, ``Forgery.Inputs.full_hybrid]
  verifyTransfer ``Forgery.Inputs.full_hybrid_512 game blocked
  verifyTransfer ``Forgery.Inputs.full_hybrid_1024 game blocked

end FalconQ64.Refine.FullRust.ByteHybridAudit
