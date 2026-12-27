/-
Dependency checks for the deterministic public execution. This file only
consumes theorems. It compares the active mathematical sampler and the
implementation-specific Rust leaf function in the proof closure.
-/
import FalconQ64.Refine.CheckedSupport
import FalconQ64.Math.FullTransferAudit

set_option autoImplicit false

namespace FalconQ64.Refine.CheckedOutput.Audit

open Lean
open FalconQ64.Math.FullTransferAudit (verifyTransfer)

run_cmd do
  let active := ``FalconQ64.Spec.WalkSampler.directDraw
  let (leaf, otherLeaf, otherDraw) ←
    if active == `FalconQ64.Spec.DirectSigner.directDraw then
      pure (`falcon_scalar.direct_group.reserve, `falcon_scalar.direct_group.low_word,
        `FalconQ64.Spec.IndependentSigner.directDraw)
    else if active == `FalconQ64.Spec.IndependentSigner.directDraw then
      pure (`falcon_scalar.direct_group.low_word, `falcon_scalar.direct_group.reserve,
        `FalconQ64.Spec.DirectSigner.directDraw)
    else throwError "Unexpected mathematical sampler {active}"
  let entry := [``falcon_scalar.preparation.prepare_key_q64,
    ``falcon_scalar.signing.SigningKey.from_prepared, ``falcon_scalar.signing.sign_prepared,
    ``falcon_scalar.signing.SigningKey.sign, ``falcon_scalar.signing.SigningKey.sign_into,
    ``falcon_scalar.signing.SigningKey.sign_in_domain, ``falcon_scalar.signing.attempt_loop,
    ``falcon_scalar.signing.attempt_loop_loop.body, ``falcon_scalar.signing.sample_attempt,
    ``falcon_scalar.signing.sample_candidate, ``falcon_scalar.signing.sample_pair,
    ``falcon_scalar.signing.SigningKey.walk, ``falcon_scalar.signing.LeafGroup.draw,
    ``falcon_scalar.direct_group.draw_pair, ``falcon_scalar.direct_group.draw_one, leaf,
    ``falcon_scalar.mq.ntt_stage, ``falcon_scalar.mq2.ntt_stage]
  let obsolete := [``FalconQ64.Refine.Clause1.theorem5_direct_rust_clause1_holds,
    ``FalconQ64.Refine.DirectOutput.direct_code_transcript,
    ``FalconQ64.Refine.DirectOutput.attempt_loop_spec, otherLeaf, otherDraw]
  -- The observed response must be defined by the executable paths alone.
  verifyTransfer ``execute (entry ++ [``Operational, ``DirectOutput.RetryCount])
    (active :: ``outcomes :: ``Run :: obsolete)
  let checked := [active, ``DirectWalkInst.direct_walk_refines_supported_holds,
    ``DirectOutput.attempt_loop_checked_run, ``DirectOutput.attempt_loop_checked_spec,
    ``DirectOutput.sid_triple, ``SignEntry.attempt_at_limit, ``SignEntry.sign_of_sign_into,
    ``Run.measured, ``sign_of_run, ``RustForgery.attemptTargetUnbounded_witness]
  verifyTransfer ``observed_public_replies
    (entry ++ checked ++ [``Transcript.calls, ``Math.CheckedCalls.timely_split,
      ``RustForgery.observeAttempt_eq, ``Math.SigningQueries.throughCalls]) obsolete
  verifyTransfer ``executeQueries_labeled
    (entry ++ checked ++ [``execute, ``run_of_reached, ``reader_for_label,
      ``Math.CheckedCalls.firstStop_spec, ``Math.CheckedCalls.report_of_path,
      ``Math.CheckedCalls.executeQueries_of_good, ``Math.FullQueryProcess.executeQueries,
      ``FullRust.key_entry, ``FullRust.fresh]) obsolete
  let fromRegistered := entry ++ checked ++ [``execute, ``FullRust.key_entry,
    ``run_of_reached, ``Math.CheckedCalls.firstStop_spec]
  verifyTransfer ``supported_registered
    (fromRegistered ++ [``delivered_bytes, ``labelRows_supported, ``labeled_in_support,
      ``Math.FullQueryProcess.executeQueries_dist, ``FullRust.trial]) obsolete
  let law := fromRegistered ++ [``execute_registered, ``reached_iff,
    ``Math.FullRegular.tv_of_agrees, ``BadCall, ``predicted]
  verifyTransfer ``public_failure_le
    (law ++ [``public_call_tv, ``Math.FullRetry.event_of_tv]) obsolete
  verifyTransfer ``public_queries_tv
    (law ++ [``SafeQueries, ``public_calls_eq, ``Math.CheckedCalls.publicCalls]) obsolete

end FalconQ64.Refine.CheckedOutput.Audit
