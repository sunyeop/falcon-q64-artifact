/-
A regression check for the source game and the operational query counts.
The deployed distribution must be computed by the original extraction.
Each security comparison must also depend on the separate fresh service.
-/
import FalconQ64.Refine.CheckedAccounting
import FalconQ64.Refine.CheckedGuarantee
import FalconQ64.Math.FullTransferAudit

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public.Audit

open Lean
open FalconQ64.Math.FullTransferAudit (verifyTransfer)

run_cmd do
  let draw := ``FalconQ64.Spec.WalkSampler.directDraw
  let (leaf, otherLeaf) ←
    if draw == `FalconQ64.Spec.DirectSigner.directDraw then
      pure (`falcon_scalar.direct_group.reserve, `falcon_scalar.direct_group.low_word)
    else if draw == `FalconQ64.Spec.IndependentSigner.directDraw then
      pure (`falcon_scalar.direct_group.low_word, `falcon_scalar.direct_group.reserve)
    else throwError "Unexpected mathematical sampler {draw}"
  let original := [``deployedRun, ``CheckedOutput.execute, ``CheckedOutput.Operational,
    ``DirectOutput.RetryCount, ``falcon_scalar.signing.pseudorandom_stream,
    ``falcon_scalar.signing.sign_prepared, ``falcon_scalar.signing.sample_attempt,
    ``falcon_scalar.signing.attempt_loop_loop.body, ``falcon_scalar.direct_group.draw_one, leaf]
  let blocked := [otherLeaf, ``Clause1.theorem5_direct_rust_clause1_holds,
    ``DirectOutput.direct_code_transcript, ``DirectOutput.attempt_loop_spec]
  verifyTransfer ``deployed original (blocked ++ [``WithSource.execute,
    ``WithSource.fromRow, ``CheckedOutput.outcomes, ``CheckedOutput.Run, ``fresh, draw])
  verifyTransfer ``deployed_samples
    (original ++ [``WithSource.continued_sample, ``WithSource.finished_sample,
      ``WithSource.continuation_increments, ``DirectOutput.RetryCount.sample_at,
      ``WithSource.retryCount_original, ``service_accounting, ``deployed_calls])
    (blocked ++ [``freshService, ``CheckedOutput.Run])
  -- The equality is definitional. Check its type separately since simp
  -- can discharge the corresponding rewrite by reduction.
  verifyTransfer ``WithSource.sign_prepared_original
    [``WithSource.sign_prepared, ``falcon_scalar.signing.sign_prepared,
      ``falcon_scalar.signing.pseudorandom_stream, leaf] blocked
  let game := original ++ [``streamAdvantage, ``original_law, ``fresh_law, ``feedback_original,
    ``observe_original, ``WithSource.execute_original, ``WithSource.operational_original,
    ``WithSource.sign_prepared,
    ``WithSource.retryCount_original, ``WithSource.fromRow, ``queries,
    ``api_of_safe, ``Experiment.rustQueries_eq_run, ``Math.FullQueryProcess.queryTapes,
    ``FullRust.key_entry]
  verifyTransfer ``deployed_failure_window (game ++ [``failure_window, ``failure]) blocked
  verifyTransfer ``deployed_single_bound
    (game ++ [``deployed_bound, ``singleRun_step, ``singleRun_original, ``singleRun_all,
      ``streamAdvantage_le_sum, ``theorem5, ``Experiment.execution_error_le,
      ``Math.FullSigningQueries.stateful_stopped_with_slack]) blocked

end FalconQ64.Refine.FullRust.Public.Audit
