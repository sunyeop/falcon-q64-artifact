/-
Earlier numerical specialization of the shared block proof. See
`Math.FullBlock.F_bound` for the full-paper recurrence and
`Math.FullTransfer.shared_block_divergence` for the bound in nats.

Closing theorem: the statement `Spec.DirectSigner.block_moment_target`
(`exp(D_β(Q_block ‖ G_block)/128) - 1 < δ` with `β = 1880`, `δ = 2^-78.769` (Falcon-512) and
`β = 3072`, `δ = 2^-79.873` (Falcon-1024), every admitted in-block policy), with no remaining
hypotheses.

Assembly: `Math.DirectBlockTarget.block_moment_target_of_endpoint` (leaf moment certificate
`Cert.DirectMoment` with the one-step factor `u = 0.29 / 0.13`, reserve certificate
`Cert.DirectReserve`) applied to the two endpoint theorems `Math.DirectEndpoint.endpointFits_of_admitted`
(every endpoint fits in its decoder cell) and `Math.DirectEndpoint.wz_cellApprox` (`CellApprox` of
`Wz w C z / 2^84` on the 36 noncentral cells, relative weight error `2^-48.01`).
-/
import FalconQ64.Math.DirectBlockTarget
import FalconQ64.Math.DirectEndpoint

set_option autoImplicit false

namespace FalconQ64.Math.DirectBlockClosed

/-- **`block_moment_target`**, unconditionally. -/
theorem block_moment_target_holds : FalconQ64.Spec.DirectSigner.block_moment_target :=
  DirectBlockTarget.block_moment_target_of_endpoint fun deg w C hw1 hw2 hC =>
    ⟨DirectEndpoint.endpointFits_of_admitted deg w C hw1 hw2 hC,
      DirectEndpoint.wz_cellApprox deg w C hw1 hw2 hC⟩

end FalconQ64.Math.DirectBlockClosed
