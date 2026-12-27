/-
Root correction and its local normalized operator bound. Both
component arrays use the same n/2 stride as the stored root.
-/
import FalconQ64.Math.FullExpansionFactorLocal

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open FalconQ64.Spec.KeyDomain (Poly KeyCond crossPoly)
open FalconQ64.Spec.Walk (slotMul idealRoot storedRoot storedMult)
open FalconQ64.Math.StoredTreeGain
open FalconQ64.Math.Spectrum (slotDiag slotMult qR)

noncomputable section

variable {n L : ℕ} {f g F G : Poly n} {t : Spec.Storage.ExpandedKey}

def rootExact (f g F G : Poly n) : Weights :=
  fun i => ((slotMult f g (crossPoly f g F G) i).re, (slotMult f g (crossPoly f g F G) i).im)

def rootStored (n : ℕ) (t : Spec.Storage.ExpandedKey) : Weights :=
  fun i => ((Root.stored n t.roots i).re, (Root.stored n t.roots i).im)

def whole (M : Family) (w : Weights) (L : ℕ) : UnitFactor (Slots (L + 1)) :=
  node (tree M true L 0 0) (tree M false L 0 0) (correction L w)

def widths (s : ℕ → ℝ) (n L : ℕ) : Row (L + 1) :=
  Sum.elim (scales s n true L 0) (scales s n false L 0)

def ideal (f g F G : Poly n) (L : ℕ) :=
  whole (exactFamily f g F G) (rootExact f g F G) L

def stored (S : Spec.Walk.Tables) (t : Spec.Storage.ExpandedKey) (n L : ℕ) :=
  whole (storedMult S t) (rootStored n t) L

theorem root_exact (f g F G : Poly n) (hn : n = 2 ^ (L + 1)) :
    slotMul (2 ^ (L + 2)) (rootExact f g F G) = idealRoot (Math.Walk.idealTreeOf f g F G) n := by
  rw [show 2 ^ (L + 2) = 2 * n by rw [hn, ← pow_succ']]
  rfl

theorem root_stored (ht : t.n = n) (hn : n = 2 ^ (L + 1)) :
    slotMul (2 ^ (L + 2)) (rootStored n t) = storedRoot t := by
  rw [show 2 ^ (L + 2) = 2 * n by rw [hn, ← pow_succ'], ← ht]
  rfl

theorem root_gain (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (he : Root.Estimate t.roots f g F G) :
    Gain (σ f g true L 0) (σ f g false L 0)
      ((tree (exactFamily f g F G) true L 0 0).V *
        (correction L (rootExact f g F G) - correction L (rootStored n t)) *
        (tree (exactFamily f g F G) false L 0 0).U) (Root.R n) := by
  apply fourier_gain hk hn true false (d := 0) rfl (by decide) (by decide) _ _ (Root.R_nonneg hk.deg)
  intro i hi
  have hi' : i < n / 2 := by rwa [sg_n2 n L hn]
  have ha := (Spectrum.aMin_pos n).trans_le (Spectrum.slotDiag_bounds hk i hi').1
  have hq : 0 < qR := by norm_num [qR]
  let e := Root.error f g F G t.roots i
  have hw : slotDiag f g i / qR * ‖e‖ ≤ Root.R n := he.weighted i hi'
  have hs := pow_le_pow_left₀ (by positivity) hw 2
  have hd : (diff (rootExact f g F G) (rootStored n t) i).1 ^ 2 +
      (diff (rootExact f g F G) (rootStored n t) i).2 ^ 2 = ‖e‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [diff, rootExact, rootStored, e, Root.error, Complex.sub_re, Complex.sub_im]
    ring
  rw [hd]
  simp only [subSpec, Bool.false_eq_true, ite_false, ite_true, pow_zero, Nat.sub_self,
    zero_mul, zero_add, Math.idealLevel]
  change slotDiag f g i * ‖e‖ ^ 2 ≤ _ * (qR ^ 2 / slotDiag f g i)
  calc
    _ = (slotDiag f g i / qR * ‖e‖) ^ 2 * (qR ^ 2 / slotDiag f g i) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

end
end FalconQ64.Math.FullExpansion.Factor
