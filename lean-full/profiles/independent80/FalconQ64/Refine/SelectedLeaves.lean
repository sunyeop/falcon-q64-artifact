/-
Sampler-specific results for the independent80 extraction. The common
traversal and the public entry point are checked in FalconQ64.Full.
-/
import FalconQ64.Refine.ActiveSampler
import FalconQ64.Refine.CandidateVisible
import FalconQ64.Math.FullTransferAudit
import FalconQ64.Refine.IndependentAdaptiveBound
import FalconQ64.Refine.IndependentBound
import FalconQ64.Refine.IndependentPathBound
import FalconQ64.Refine.IndependentPosition
import FalconQ64.Refine.IndependentReaderQueries

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Spec.WalkSampler (positions blockBytes directStreamLen tape_sizes)
open Math.FullTransferAudit (verifyTransfer)

theorem selected_format : active = .independent80 ∧
    positions = 64 ∧ blockBytes = 640 ∧
    directStreamLen 512 = 10240 ∧ directStreamLen 1024 = 20480 :=
  ⟨rfl, tape_sizes⟩

run_cmd do
  let word := [``falcon_scalar.direct_group.low_word]
  let calls := word ++ [``falcon_scalar.direct_group.draw_one, ``falcon_scalar.direct_group.draw_pair]
  let blocked := [`falcon_scalar.direct_group.reserve, `FalconQ64.Cert.FullReserve.E_bound]
  verifyTransfer ``IndependentWords.readWords_product word blocked
  verifyTransfer ``IndependentPosition.rustPosition_divergence calls blocked
  verifyTransfer ``IndependentAdaptiveBound.extracted_signed_divergence calls blocked

end FalconQ64.Refine.FullRust
