/-
Dependency audit for the byte-only model, exact reconstruction status,
and full adaptive forgery bound under the selected Rust extraction.
-/
import FalconQ64.Refine.CheckedByteFinal
import FalconQ64.Math.FullTransferAudit

set_option autoImplicit false

namespace FalconQ64.Refine.CheckedExact.Audit

open Lean
open FalconQ64.Refine.FullRust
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
  let forbidden := [otherLeaf, ``CheckedOutput.SafeQueries, ``CheckedOutput.Reached,
    ``CheckedOutput.BadCall, ``DirectOutput.direct_code_transcript,
    ``Clause1.theorem5_direct_rust_clause1_holds]
  let mathematical := [active, ``trial, ``response, ``fault,
    ``ReconstructionStream.streamFits, ``Math.CheckedCalls.firstStop,
    ``Spec.DirectSigner.directCodeTables]
  let code := [leaf, ``falcon_scalar.signing.sample_attempt, ``falcon_scalar.signing.sign_prepared,
    ``falcon_scalar.signing.pseudorandom_stream, ``WithSource.sample_attempt,
    ``WithSource.sign_prepared, ``WithSource.execute, ``CheckedOutput.execute]
  verifyTransfer ``interpret mathematical (forbidden ++ code ++ [otherDraw,
    ``WithSource.fromRow, ``shake.Shake256Reader.read, ``signing.xof])
  let exactPath := [``Evaluates.result, ``original, ``ReconstructionError.sample_attempt_status,
    ``WithSource.Path.execute_eq, ``WithSource.FailedPath.fault, ``Public.original_exact]
  verifyTransfer ``Public.original_fault
    (exactPath ++ code ++ mathematical) (forbidden ++ [``WithSource.fromRow])
  let arrays := [``Public.streamAdvantage_bytes, ``Public.byteObservation,
    ``Public.deployed_on_bytes, ``Public.queries_bytes_on_calls, ``Public.hashes_on_calls,
    ``Public.labeledLaw, ``Public.api_on_bytes, ``Public.api_labeled, ``supplied, ``interpret]
  verifyTransfer ``Public.streamAdvantage_bytes
    (arrays ++ exactPath ++ code ++ mathematical) forbidden
  verifyTransfer ``Forgery.Game.byteTest_bound
    (arrays ++ exactPath ++ code ++ mathematical ++ [``Forgery.Game.byteTest,
      ``Forgery.Game.completed, ``Forgery.Game.forges, ``Public.theorem5_on_calls])
    forbidden

  verifyTransfer ``Public.full_byte_guarantee
    (arrays ++ exactPath ++ code ++ mathematical ++ [``Public.full_guarantee,
      ``Public.proposition3_on_calls, ``Public.failure_on_calls, ``Public.failure_bytes,
      ``Public.theorem5_on_calls])
    forbidden

end FalconQ64.Refine.CheckedExact.Audit
