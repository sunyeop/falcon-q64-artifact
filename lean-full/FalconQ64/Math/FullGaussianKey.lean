/-
From a valid input encoding to Theorems 1, 3 and 4 for the same expanded
key. The Gaussian statements quantify over arbitrary fixed targets. They do
not evaluate the hash-to-point function or a pseudorandom signing stream.
-/
import FalconQ64.Math.FullExpansion
import FalconQ64.Math.FullGaussianTree

set_option autoImplicit false

namespace FalconQ64.Math.FullGaussian

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly Encoded KeyCond)
open FalconQ64.Spec.DirectSigner (directGamma)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Math.Theorem1 (SeedBytes)
open FalconQ64.Math.CandidateDist
open FalconQ64.Math.FullExpansion

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {S : Tables}
  {n : ℕ} {raw : List ℕ} {f g F G : Poly n}

/-- The hypotheses concern the raw key, the 40-byte expansion seed and
the public tables. Expansion success, center estimates, full path support,
finite likelihood moments and divergence bounds are all conclusions.
The output bound concerns the deterministic candidate map at a supplied
target. It does not assume any signing distribution for the target. -/
theorem admission_and_gaussians (hX : SeedBytes xof) (hc : CertifiedTables tabs P S)
    (hE : Encoded n raw f g F) (hu : UnitModQ f) (hK : KeyCond n f g F G) :
    let γ : ℝ := directGamma (degOf n)
    ∃ t, Admission xof tabs (Cert.Projection.kappaTrue S.slope) raw f g F G t ∧
      CenterEstimate S t f g F G ∧
      (∀ tg : Target,
        (distV S t tg).support = {z | z.length = 2*n} ∧
        (distP f g F G tg).support = {z | z.length = 2*n} ∧
        Summable (fun z => dens (distV S t tg) z ^ γ * dens (distP f g F G tg) z ^ (1-γ)) ∧
        renyiNatPMF γ (distV S t tg) (distP f g F G tg) ≤ xHat (degOf n)) ∧
      (∀ st : SignTarget,
        renyiNatPMF γ (attV S t st) (Theorem5.attP S t f g F G st) ≤ xHat (degOf n)) := by
  obtain ⟨t, ha, centers⟩ := admission_and_centers hX hc hE hu hK
  -- Only the 40-byte expansion seed enters the fixed-target comparison.
  obtain ⟨_, hS⟩ := auxiliary_setup hX hc hE hu hK ha.prepared
  refine ⟨t, ha, centers, ?_, candidate_output_renyi hS⟩
  intro tg
  obtain ⟨hv,hp⟩ := all_integer_paths hS tg
  exact ⟨hv,hp,candidate_tree_comparison hS tg⟩

end FalconQ64.Math.FullGaussian
