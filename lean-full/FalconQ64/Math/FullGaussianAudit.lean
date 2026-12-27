/-
Dependency regression test for Theorem 3 and the two formulations of Theorem 4. This
file imports the completed proofs. No proof imports this test. Walk both
statement and proof constants in the FalconQ64 modules, including private
declarations, to detect use of the previous bounded-support comparison.
-/
import FalconQ64.Math.FullGaussianKey
import Lean

set_option autoImplicit false

open Lean

namespace FalconQ64.Math.FullGaussianAudit

/-- Check that a proof uses the declared comparison, never the previous
finite Gaussian model. The finite-source lemmas are legitimate for the
actual sampler's image of uniformly random bytes. They remain forbidden
when the source distribution is itself an unbounded Gaussian. -/
def checkGaussianProof (root : Name) (required : List Name)
    (allowFiniteSource : Bool := false) (extraForbidden : List Name := []) :
    Lean.Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let kernel := env.checked.get
  let mut todo := [root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    let some i := env.getModuleIdxFor? c | continue
    if !(`FalconQ64).isPrefixOf env.header.moduleNames[i.toNat]! then continue
    seen := seen.insert c
    let some d := kernel.find? c | throwError "Missing declaration {c}"
    let deps := d.type.getUsedConstants ++
      ((d.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    todo := deps.toList ++ todo
  let finiteSource := if allowFiniteSource then [] else
    [`FalconQ64.Math.CandidateDist.k4_summable_of_finite,
      `FalconQ64.Math.CandidateDist.k4_seqDist_finite]
  for c in finiteSource ++ extraForbidden ++ [`FalconQ64.Math.Adaptive.PrefixData.vKernel,
      `FalconQ64.Math.Adaptive.bounded_adaptive_moment,
      `FalconQ64.Math.Adaptive.bounded_adaptive_moment_common_tail,
      `FalconQ64.Math.CandidateDist.adaptive_residual16,
      `FalconQ64.Spec.DirectSigner.directTreeData,
      `FalconQ64.Spec.DirectSigner.distV1,
      `FalconQ64.Spec.DirectSigner.attV1,
      `FalconQ64.Spec.DirectSigner.v1Kernel,
      `FalconQ64.Spec.DirectSigner.directBeta,
      `FalconQ64.Spec.DirectSigner.directDelta,
      `FalconQ64.Spec.DirectSigner.directXNum,
      `FalconQ64.Spec.DirectSigner.directT,
      `FalconQ64.Spec.DirectSigner.directB,
      `FalconQ64.Spec.DirectSigner.directLoss,
      `FalconQ64.Math.DirectBlockTarget.directBetaN,
      `FalconQ64.Math.DirectTransfer.candidate_direct_renyi] do
    if seen.contains c then throwError "Unexpected dependency {c} in {root}"
  for c in required do
    if !seen.contains c then throwError "Missing dependency {c} in {root}"
  logInfo m!"{root}: checked {seen.toList.length} project declarations"

/-- Check the numerical input to the Gaussian comparison at the call
site. A separate field of an enclosing theorem can also contain a level
certificate, so checking that enclosing theorem alone would be weaker. -/
def checkLevelProof (root : Name) (required : List Name := []) :
    Lean.Elab.Command.CommandElabM Unit :=
  checkGaussianProof root (required ++
    [``FullExpansion.Level.setup_centers, ``FullExpansion.Level.setup_context,
      ``FullExpansion.Node.estimate_layout, ``FullExpansion.Precision.leaf_layout,
      ``FullExpansion.Factor.maximum_step, ``FullExpansion.Factor.Estimate.on_circuit,
      ``FullExpansion.Level.Context.walk, ``FullExpansion.Level.Step.combine,
      ``FullExpansion.Level.Law.passes, ``FullExpansion.Level.Context.top,
      ``FullExpansion.Level.Context.all_histories, ``FullExpansion.Level.Bounds.table_sound,
      ``FullExpansion.Level.Context.theorem3]) false
    [``CenterError.center_error_every_history, ``CenterError.center_error_circuit,
      ``CenterErrorProof.circuit_main, ``CenterErrorProof.stored_ideal_close,
      ``Cert.Online.online_table]

run_cmd do
  let shared := [`FalconQ64.Math.FullGaussian.fullKernel,
      `FalconQ64.Math.FullGaussian.single_draw,
      `FalconQ64.Math.FullGaussian.sequential_gaussians]
  checkGaussianProof `FalconQ64.Math.FullGaussian.sequential_gaussians_pmf shared
  checkLevelProof ``CandidateDist.adaptive_W
  checkLevelProof ``FullGaussian.candidate_tree_analytic (shared ++ [``CandidateDist.adaptive_W])
  checkLevelProof `FalconQ64.Math.FullGaussian.candidate_output_renyi
    (shared ++ [`FalconQ64.Math.FullGaussian.distV,
      `FalconQ64.Math.CandidateDist.distP,
      `FalconQ64.Spec.DirectSigner.directGamma,
      `FalconQ64.Math.FullGaussian.xHat,
      ``CandidateDist.adaptive_W,
      `FalconQ64.Math.FullGaussian.table_rounding,
      `FalconQ64.Math.FullGaussian.candidate_tree_analytic,
      `FalconQ64.Math.FullGaussian.candidate_tree_renyi])
  checkLevelProof ``FullExpansion.theorem3
  checkLevelProof `FalconQ64.Math.FullGaussian.admission_and_gaussians
    [`FalconQ64.Math.FullExpansion.admission_and_centers,
      `FalconQ64.Math.FullExpansion.auxiliary_setup,
      `FalconQ64.Math.FullGaussian.all_integer_paths,
      `FalconQ64.Math.FullGaussian.candidate_output_renyi]

end FalconQ64.Math.FullGaussianAudit

#print axioms FalconQ64.Math.FullExpansion.Level.setup_context
#print axioms FalconQ64.Math.FullExpansion.Level.setup_centers
#print axioms FalconQ64.Math.FullExpansion.theorem3
#print axioms FalconQ64.Math.CandidateDist.adaptive_W
#print axioms FalconQ64.Math.FullGaussian.sequential_gaussians_pmf
#print axioms FalconQ64.Math.FullGaussian.all_integer_paths
#print axioms FalconQ64.Math.FullGaussian.candidate_output_renyi
#print axioms FalconQ64.Math.FullGaussian.admission_and_gaussians
