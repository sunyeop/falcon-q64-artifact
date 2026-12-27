/-
Dependency checks for the full-paper signing-query theorem. Follow types
and proof terms, including private project declarations. This audit only
imports proofs and supplies no hypotheses to them.
-/
import FalconQ64.Math.FullSigningQueries
import FalconQ64.Math.FullSigningQueriesState
import FalconQ64.Math.FullQuerySupply
import FalconQ64.Math.FullQueryTapes
import FalconQ64.Math.FullTransferAudit

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryAudit

open Lean
open FalconQ64.Math.FullTransferAudit (verifyTransfer)

/-- No use of the preliminary query-loss certificate or its transfer. -/
def previousQueries : List Name :=
  [`FalconQ64.Cert.QueryLoss.query_loss_512_sharp,
   `FalconQ64.Cert.QueryLoss.query_loss_1024_sharp,
   `FalconQ64.Cert.QueryLoss.query_loss_le,
   `FalconQ64.Cert.QueryLoss.ideal_with_tail,
   `FalconQ64.Cert.QueryLoss.absorb_irregular,
   `FalconQ64.Math.DirectTransfer.direct_forgery_transfer_numbers,
   `FalconQ64.Math.SigningQueries.query_forgery_bound_with_margin,
   `FalconQ64.Math.SigningQueries.query_forgery_bound]

/-- Common full-paper dependencies for both the mathematical and the
implementation-side results. -/
def common : List Name :=
  [``FalconQ64.Math.FullGaussian.distV,
   ``FalconQ64.Math.FullLeaf.betaN,
   ``FalconQ64.Math.FullTransfer.attV_P,
   ``FalconQ64.Math.FullRetry.retry_comparison,
   ``FalconQ64.Math.FullSigningQueries.probability_preservation,
   ``FalconQ64.Math.FullSigningQueries.reconstruction_coupling,
   ``FalconQ64.Math.FullSigningQueries.retry_tail_lt,
   ``FalconQ64.Math.FullQueryProcess.timely_le_calls,
   ``FalconQ64.Cert.FullQueryLoss.query_loss_le,
   ``FalconQ64.Cert.FullQueryLoss.row_512,
   ``FalconQ64.Cert.FullQueryLoss.row_1024]

def paths : List Name :=
  [``FalconQ64.Math.FullTransfer.candidate_shared_V,
   ``FalconQ64.Math.FullTransfer.candidate_independent_V,
   ``FalconQ64.Math.FullQueryProcess.calls_le_with_limits]

def stateful : List Name :=
  [``FalconQ64.Math.FullQueryProcess.stateful_charged_prefix,
   ``FalconQ64.Math.FullQueryProcess.stoppedCallsWithState_transfer,
   ``FalconQ64.Cert.FullQueryLoss.absorb_irregular,
   ``FalconQ64.Math.FullRegular.irregular_le]

run_cmd do
  verifyTransfer ``FalconQ64.Math.FullSigningQueries.theorem5_stopped
    (common ++ paths ++ [``FalconQ64.Math.FullQueryProcess.stoppedCalls_transfer])
    previousQueries
  verifyTransfer ``FalconQ64.Math.FullSigningQueries.execution_bound
    (common ++ stateful ++ [``FalconQ64.Math.FullQueryProcess.execution_eq,
      ``FalconQ64.Math.FullRetry.executeWithExit_dist]) previousQueries
  verifyTransfer ``FalconQ64.Math.FullSigningQueries.queries_on_bytes
    (common ++ stateful ++ [``FalconQ64.Math.FullTransfer.candidate_shared_V,
      ``FalconQ64.Math.FullTransfer.candidate_independent_V,
      ``FalconQ64.Math.FullRetry.oneQueryBound_iff,
      ``FalconQ64.Math.FullRetry.executeWithExit_success_of_agrees,
      ``FalconQ64.Math.FullRegular.attempt_tv_of_agrees]) previousQueries

end FalconQ64.Math.FullQueryAudit

#print axioms FalconQ64.Math.FullSigningQueries.theorem5_512
#print axioms FalconQ64.Math.FullSigningQueries.theorem5_1024
#print axioms FalconQ64.Math.FullSigningQueries.theorem5_stopped
#print axioms FalconQ64.Math.FullSigningQueries.execution_bound
#print axioms FalconQ64.Math.FullSigningQueries.queries_on_bytes
#print axioms FalconQ64.Math.FullQueryProcess.queryTapes_shape
#print axioms FalconQ64.Math.FullQueryProcess.queryTapes_mass
