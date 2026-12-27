/-
The Lean profile `shared` selects the default Rust build with `independent80`
disabled. The identities below follow by reduction.
-/
import FalconQ64.Spec.WalkSampler
import FalconQ64.Math.FullTransferTape

namespace FalconQ64.Refine.FullRust

open FalconQ64.Spec.WalkSampler FalconQ64.Math.FullRegular

abbrev active : Variant := .shared

theorem active_bytes : bytes active = directStreamLen := rfl
theorem active_run : run active = directStreamAttempt := rfl
theorem active_regular : regular active = directStreamRegular := rfl
theorem active_law : law active = distQd := rfl
theorem active_trace : trace active = directAttemptTranscript := rfl

end FalconQ64.Refine.FullRust
