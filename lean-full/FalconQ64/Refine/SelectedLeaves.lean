/-
Sampler-specific results for the shared extraction. The common
traversal and the public entry point are checked in FalconQ64.Full.
-/
import FalconQ64.Refine.ActiveSampler
import FalconQ64.Refine.CandidateVisible
import FalconQ64.Math.FullTransferAudit
import FalconQ64.Refine.DirectGroupDivergence
import FalconQ64.Refine.FullLeafRequests

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Spec.WalkSampler (positions blockBytes directStreamLen tape_sizes)
open Math.FullTransferAudit (verifyTransfer)

theorem selected_format : active = .shared ∧
    positions = 128 ∧ blockBytes = 376 ∧
    directStreamLen 512 = 3008 ∧ directStreamLen 1024 = 6016 :=
  ⟨rfl, tape_sizes⟩

run_cmd do
  let calls := [``falcon_scalar.direct_group.draw_one,
    ``falcon_scalar.direct_group.reserve, ``falcon_scalar.direct_group.draw_pair]
  let blocked := [`falcon_scalar.direct_group.low_word]
  verifyTransfer ``DirectGroupBlock.invoke_divergence (calls ++
    [``Math.FullBlock.F_mixture, ``Cert.FullReserve.E_bound]) blocked
  verifyTransfer ``FullLeafRequests.sample_eighth calls blocked

end FalconQ64.Refine.FullRust
