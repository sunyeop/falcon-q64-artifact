/-
Appendix D.2. The exact Gram energy of each subtree in Fourier
coordinates and the associated local matrix bound. Both children
can belong to one polynomial tree or to different trees at the root.
-/
import FalconQ64.Math.FullExpansionFactorTree
import FalconQ64.Math.FullExpansionNode
import FalconQ64.Math.FullExpansionRootOperator

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Spec.Walk (idealMult)
open FalconQ64.Math.StoredTreeGain
open FalconQ64.Math.Spectrum (slotDiag)

noncomputable section

variable {n L k d p : ℕ} {f g F G : Poly n}

def exactFamily (f g F G : Poly n) := idealMult (Math.Walk.idealTreeOf f g F G)
def σ (f g : Poly n) (b : Bool) (k p : ℕ) := scales (idealSigma f g) n b k p

theorem root_means (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) :
    Sensitivity.RootMeans (slotDiag f g) L := by
  obtain ⟨hs, ht⟩ := Precision.means hk
  have hpos : ∀ i < n / 2, 0 < slotDiag f g i := fun i hi =>
    (Spectrum.aMin_pos n).trans_le (Spectrum.slotDiag_bounds hk i hi).1
  rw [sg_n2 n L hn] at hs ht hpos
  push_cast at hs ht
  exact ⟨hpos, hs, ht⟩

theorem σ_pos (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) (b : Bool)
    (hkd : k + d = L) (hp : p < 2 ^ d) (i : Slots k) : 0 < σ f g b k p i :=
  sg_idealSigma_pos f g L hn (root_means hk hn) _ (sg_slot_lt n L hn b k d p
    (visit k i) hkd hp (visit_lt k i))

theorem gram_energy (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) (b : Bool)
    (hkd : k + d = L) (hp : p < 2 ^ d) (x : Signal) :
    length (σ f g b k p) (coefficients k x ᵥ* (tree (exactFamily f g F G) b k d p).U) ^ 2 =
      qm (subSpec f g b d p) (2 ^ (k + 1)) x / sigmaSig n ^ 2 := by
  rw [σ, length_action]
  exact sg_ideal_energy f g F G L hn (root_means hk hn) b k d p hkd hp x

theorem fourier_gain (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (right left : Bool) {pr pl : ℕ} (hkd : k + d = L) (hr : pr < 2 ^ d) (hl : pl < 2 ^ d)
    (a b : Weights) {w : ℝ} (hw : 0 ≤ w)
    (he : ∀ i < 2 ^ k, subSpec f g left d pl i *
        ((diff a b i).1 ^ 2 + (diff a b i).2 ^ 2) ≤ w ^ 2 * subSpec f g right d pr i) :
    Gain (σ f g right k pr) (σ f g left k pl)
      ((tree (exactFamily f g F G) right k d pr).V *
        (correction k a - correction k b) * (tree (exactFamily f g F G) left k d pl).U) w := by
  apply local_gain
  intro x
  obtain ⟨X, rfl⟩ : ∃ X, coefficients k X = x := ⟨_, coefficients_spectrum k x⟩
  rw [correction_sub, correction_mul]
  apply le_of_sq_le_sq _ (mul_nonneg hw (length_nonneg ..))
  rw [mul_pow, gram_energy hk hn left hkd hl, gram_energy hk hn right hkd hr, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (sg_qm_slotMul k _ _ _ X _ ?_ he) (by positivity)
  intro i hi
  exact (sg_subSpec_bounds f g L hn (root_means hk hn) right d pr i (by omega) hr
    (by rwa [show L - d = k by omega])).1.le

end
end FalconQ64.Math.FullExpansion.Factor
