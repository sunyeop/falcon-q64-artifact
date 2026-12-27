/-
Fixed-point Falcon with 64 fractional bits. This entry selects the shared reserve.

Start with FalconQ64.Full for the current paper or Math.SamplerExamples for
two concrete draws. Earlier results remain available through this entry.

  Spec       Integer and probabilistic specifications
  Math       Proofs about the specifications
  Cert       Numerical bounds and their proofs
  Generated  Rust translated by Charon and Aeneas
  Refine     Correctness of the translated functions and the composed bounds

See README.md for the two profiles and PAPER_AND_LEAN.md for the public theorems.
-/
import FalconQ64.Spec.Words
import FalconQ64.Spec.Degree
import FalconQ64.Math.ReciprocalSeed
import FalconQ64.Math.InvSqrt
import FalconQ64.Refine.Scalar
import FalconQ64.Refine.Twiddle126
import FalconQ64.Spec.Reciprocal
import FalconQ64.Math.Reciprocal
import FalconQ64.Refine.Reciprocal
import FalconQ64.Spec.InvSqrt
import FalconQ64.Math.InvSqrtStep
import FalconQ64.Refine.InvSqrt
import FalconQ64.Cert.ExpPoly
import FalconQ64.Spec.Stream
import FalconQ64.Math.StreamDist
import FalconQ64.Math.LogBound
import FalconQ64.Math.Ln2
import FalconQ64.Math.DiscreteGaussian
import FalconQ64.Spec.KeyDomain
import FalconQ64.Math.KeyCondition
import FalconQ64.Spec.Gram
import FalconQ64.Math.Gram
import FalconQ64.Refine.Gram
import FalconQ64.Spec.Spectrum
import FalconQ64.Cert.Twiddle
import FalconQ64.Cert.Projection
import FalconQ64.Math.Spectrum
import FalconQ64.Refine.Spectrum
import FalconQ64.Math.SpectralInvariant
import FalconQ64.Spec.TreeNode
import FalconQ64.Math.TreeNode
import FalconQ64.Refine.TreeNode
import FalconQ64.Spec.Tree
import FalconQ64.Math.TreeLayout
import FalconQ64.Math.TreeError
import FalconQ64.Spec.Storage
import FalconQ64.Math.Storage
import FalconQ64.Refine.Storage
import FalconQ64.Spec.Expand
import FalconQ64.Math.Theorem1
import FalconQ64.Refine.Tree
import FalconQ64.Refine.Prepare
import FalconQ64.Spec.Walk
import FalconQ64.Spec.Fixed
import FalconQ64.Spec.ErrorCircuit
import FalconQ64.Spec.Output
import FalconQ64.Math.Walk
import FalconQ64.Math.SignerSetup
import FalconQ64.Math.Sensitivity
import FalconQ64.Math.ErrorCircuit
import FalconQ64.Math.MultiplierError
import FalconQ64.Math.StoredTreeGain
import FalconQ64.Math.WalkError
import FalconQ64.Math.CenterErrorProof
import FalconQ64.Math.CenterError
import FalconQ64.Math.WordRange
import FalconQ64.Math.Output
import FalconQ64.Cert.Online
import FalconQ64.Cert.WordRange
import FalconQ64.Spec.PathDist
import FalconQ64.Spec.WalkDist
import FalconQ64.Spec.SignAttempt
import FalconQ64.Spec.SignLoop
import FalconQ64.Math.HashTermination
import FalconQ64.Math.GaussianMoments
import FalconQ64.Math.GaussianNormalizer
import FalconQ64.Math.GaussianTail
import FalconQ64.Math.RenyiPath
import FalconQ64.Math.AdaptiveComparison
import FalconQ64.Math.EventTransfer
import FalconQ64.Cert.Budget
import FalconQ64.Math.StreamWalk
import FalconQ64.Math.CandidateDist
import FalconQ64.Math.CandidateNumbers
import FalconQ64.Math.Theorem5
import FalconQ64.Math.ForgeryBound
import FalconQ64.Math.GateEvents
import FalconQ64.Math.IdealGeometry
import FalconQ64.Math.IdealDensity
import FalconQ64.Math.GateNumbers
import FalconQ64.Math.TargetCoset
import FalconQ64.Math.IntegerReference
import FalconQ64.Spec.DirectGroup
import FalconQ64.Spec.DirectModel
import FalconQ64.Spec.DirectCode
import FalconQ64.Spec.DirectSigner
import FalconQ64.Cert.DirectReserve
import FalconQ64.Cert.DirectDecoder
import FalconQ64.Cert.DirectWeight
import FalconQ64.Math.DirectBlockDist
import FalconQ64.Math.DirectBlockMoment
import FalconQ64.Math.DirectRetry
import FalconQ64.Math.DirectLeafMoment
import FalconQ64.Cert.DirectMoment
import FalconQ64.Math.DirectCellMass
import FalconQ64.Math.DirectBlockTarget
import FalconQ64.Math.DirectEndpoint
import FalconQ64.Math.DirectBlockClosed
import FalconQ64.Cert.DirectTreeBound
import FalconQ64.Math.DirectTree
import FalconQ64.Math.DirectTransfer
import FalconQ64.Math.DirectCandidate
import FalconQ64.Math.DirectRegular
import FalconQ64.Cert.DirectLoss
import FalconQ64.Refine.DirectGroup
import FalconQ64.Refine.FixedLimbAux
import FalconQ64.Refine.FixedLimb
import FalconQ64.Refine.FixedBuffers
import FalconQ64.Refine.FixedBuffersInst
import FalconQ64.Refine.DirectWalkAux
import FalconQ64.Refine.DirectWalkLeaf
import FalconQ64.Refine.DirectWalk
import FalconQ64.Refine.DirectWalkInst
import FalconQ64.Refine.DirectTables
import FalconQ64.Refine.DirectSetup
import FalconQ64.Refine.DirectOutputAux
import FalconQ64.Refine.UnboundedHash
import FalconQ64.Refine.DirectOutput
import FalconQ64.Refine.Theorem5Direct
import FalconQ64.Refine.RustForgery
import FalconQ64.Refine.RustQueries
import FalconQ64.Refine.SharedExample
import FalconQ64.Full
