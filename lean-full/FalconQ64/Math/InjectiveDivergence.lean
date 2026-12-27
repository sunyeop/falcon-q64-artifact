/-
Adding a success constructor or another injective encoding to both PMFs
preserves the likelihood moment exactly, even for countably infinite support.
-/
import FalconQ64.Math.RenyiPath

set_option autoImplicit false

namespace FalconQ64.Math
open FalconQ64.Spec.PathDist

/-- On the range of an injection the density is unchanged. -/
theorem dens_map_injective {ι κ : Type} {f : ι → κ} (hf : Function.Injective f) (μ : PMF ι)
    (i : ι) : dens (μ.map f) (f i) = dens μ i := by
  rw [dens_map, pushR, tsum_eq_single i]
  · simp
  · intro j hji
    exact ite_eq_right (fun h => hji (hf h).symm)

/-- Re-indexing probabilities along an injection introduces no likelihood loss. -/
theorem renyiNatPMF_map_injective {ι κ : Type} {f : ι → κ} (hf : Function.Injective f)
    {α : ℝ} (hα : α ≠ 0) (Q P : PMF ι) :
    renyiNatPMF α (Q.map f) (P.map f) = renyiNatPMF α Q P := by
  unfold renyiNatPMF renyiNatT likMoment
  rw [← hf.tsum_eq (f := fun y => dens (Q.map f) y ^ α * dens (P.map f) y ^ (1 - α)) ?supp]
  case supp =>
    intro y hy
    by_contra h
    have zero : Q.map f y = 0 := by
      by_contra hq
      have hm := (PMF.mem_support_iff _ _).2 hq
      rw [PMF.support_map] at hm
      obtain ⟨i, -, hi⟩ := hm
      exact h ⟨i, hi⟩
    apply hy
    simp [dens, zero, Real.zero_rpow hα]
  simp only [dens_map_injective hf]

end FalconQ64.Math
