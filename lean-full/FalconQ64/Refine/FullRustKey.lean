/-
Combine the admission and fixed-point results with the full integer
path comparisons for the same key that the Rust signer has read.
-/
import FalconQ64.Refine.FullExpansionNode
import FalconQ64.Refine.WalkFailure
import FalconQ64.Refine.FullRustPublic

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std Result
open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (directCodeTables directGamma prepXof ShakeRefines)
open FalconQ64.Spec.WalkSampler (distQd)
open FalconQ64.Math.CandidateDist (degOf distP)
open FalconQ64.Math.FullGaussian (distV xHat)
open FalconQ64.Math.FullLeaf (betaN)
open FalconQ64.Math.FullTransfer (Comparison)
open FalconQ64.Refine.FullExpansion (Registered Roots Nodes Widths)
open FalconQ64.Refine.RustForgery (PreparedKey)
open FalconQ64.Refine.WalkComparison (coordinateBound)

variable {Ω : Type} {n : ℕ} {X : List ℕ → ℕ → ℕ}

/-- The two Gaussians both give positive mass to all integer paths.
The first inequality uses the tighter feature-specific allowance. -/
structure CandidateGuarantee (k : Math.ForgeryBound.ReturnedKey n) (tg : Walk.Target) :
    Prop where
  supportV : (distV k.S k.t tg).support = {z | z.length = 2*n}
  supportP : (distP k.f k.g k.F k.G tg).support = {z | z.length = 2*n}
  sampler : Comparison (betaN (degOf n)) (2 * (n : ℝ) * coordinateBound (degOf n))
    (distQd k.S k.t tg) (distV k.S k.t tg)
  tree : Comparison (directGamma (degOf n)) (xHat (degOf n))
    (distV k.S k.t tg) (distP k.f k.g k.F k.G tg)

theorem candidate_guarantee (k : Math.ForgeryBound.ReturnedKey n) (tg : Walk.Target) :
    CandidateGuarantee k tg := by
  obtain ⟨hv, hp⟩ := Math.FullGaussian.all_integer_paths k.setup tg
  exact ⟨hv, hp, WalkComparison.selectedPath k tg, Math.FullTransfer.candidate_V_P k.setup tg⟩

/-- The root, nodes and widths contain both numerical estimates and
proofs about the word-reading and computational routines. The registration
field includes the all-history center estimate and sample_pair. -/
structure KeyGuarantee (x : KeyInput n X) (k : PreparedKey n) : Prop where
  registration : Registered x k
  roots : Roots k.runtimeKey k.mathKey.t x.f x.g x.F x.G
  nodes : Nodes k.runtimeKey k.mathKey.t x.f x.g x.F x.G
  widths : Widths k.runtimeKey k.mathKey.t x.f x.g
  candidates : ∀ tg, CandidateGuarantee k.mathKey tg

theorem key_guarantee (h : ShakeRefines (prepXof X)) (x : KeyInput n X) :
    KeyGuarantee x (install h x) := by
  have hs := install_spec h x
  obtain ⟨v, hc⟩ := hs.code
  refine ⟨⟨hs, ?_, hs.admission.traversal x.conditions hs.centers,
    hc.executable h x.encoded x.unit x.conditions hs.admission,
    fun _ h' => Refine.FullExpansion.installed_unique hs h'⟩,
    hc.roots h x.encoded x.unit x.conditions hs.admission,
    hc.nodes h x.encoded x.unit x.conditions hs.admission,
    hc.widths h x.encoded x.unit x.conditions hs.admission,
    candidate_guarantee _⟩
  unfold Refine.FullExpansion.prepareAndRead
  rw [hc.allocated, bind_ok]
  exact hc.reader v.slice rfl

theorem Public.key_guarantee (p : Public Ω n) (ω : Ω) :
    KeyGuarantee (p.input ω) (p.experiment.key ω) :=
  FullRust.key_guarantee p.preparation (p.input ω)

end FalconQ64.Refine.FullRust
