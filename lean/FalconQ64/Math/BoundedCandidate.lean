import FalconQ64.Math.CandidateDist
import FalconQ64.Math.BoundedAdaptive

namespace FalconQ64.Math.CandidateDist

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.WalkDist FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Math.StreamWalk FalconQ64.Math.Adaptive
open FalconQ64.Math.CenterError (bTable aTable)

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- Every integer of the forty-offset support `S` is within 16 stored standard deviations of the implemented
center. -/
theorem adaptive_residual16 (hS : SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (p : List ℤ) (hp : p.length < 2*n) (hsupp : Supported (adaptiveData S t f g F G tg).supp [] p)
    (z : ℤ) (hz : z ∈ (adaptiveData S t f g F G tg).S p) : |(adaptiveData S t f g F G tg).x p z| ≤ 16 := by
  have hq := k_supp_append _ p z hsupp hz
  have h := k_x_bound hS tg (p ++ [z]) hq p.length (by simp) hp
  have hend : (p ++ [z]).getD p.length 0 = z := by
    simp [List.getD_eq_getElem?_getD]
  rw [hend, List.take_left' (by rfl)] at h
  have ht : (5/4 : ℝ) ≤ tMin (degOf n) := by
    unfold tMin
    cases degOf n <;> norm_num [isigmaBounds]
  have hpos : 0 < tMin (degOf n) := by linarith
  have hbound : 20 / tMin (degOf n) ≤ 16 := (div_le_iff₀ hpos).2 (by linarith)
  exact (abs_le.mpr (abs_le_of_sq_le_sq' h (div_nonneg (by norm_num) hpos.le))).trans hbound

end FalconQ64.Math.CandidateDist
