/-
Appendix D.4.  Split and merge using the checked rotation witnesses.
Here we deliberately weaken each individual witness to tau, as in
the level recurrence.
-/
import FalconQ64.Math.FullExpansionLevelProduct

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose omegaList_le_tau Params)

noncomputable section

variable {S : Tables} {k : ℕ}

theorem width_ge_four (k : ℕ) : 4 ≤ width (k+1) :=
  Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 2 ≤ k+2 by omega)

theorem half_width (k : ℕ) : width (k+1) / 2 = width k := pow_half' k

theorem split_isometry (k : ℕ) (x : WalkPoly ℝ) :
    let β := exSplit (width (k+1)) x
    pair (wnormR (width k) β.2) (wnormR (width k) β.1) = wnormR (width (k+1)) x := by
  have h := (exSplit_isometry _ (width_ge_four k) ⟨k+2,rfl⟩ x).1
  rw [half_width] at h
  dsimp only
  rw [pair, add_comm, h, Real.sqrt_sq (wnormR_nonneg _ _)]

theorem merge_isometry (k : ℕ) (x y : WalkPoly ℝ) :
    wnormR (width (k+1)) (exMerge (width (k+1)) x y) =
      pair (wnormR (width k) y) (wnormR (width k) x) := by
  have h := exMerge_isometry _ (width_ge_four k) ⟨k+2,rfl⟩ x y
  rw [half_width] at h
  rw [pair_swap, pair, ← h, Real.sqrt_sq (wnormR_nonneg _ _)]

/-- Only the rotation field of Params occurs in the two primitive theorems. -/
def rotationOnly : Params := ⟨0,0,0,0,0,0,0,0,0,0,fun _ => tauR⟩

theorem split_error (hc : RotationClose S.sine) (hk : k+2 ≤ 10) (x : WalkPoly ℤ) :
    let st := fxSplit S (width (k+1)) x
    let β := exSplit (width (k+1)) (toR x)
    wdist (width k) st.1 β.1 ≤ tauR ∧
    wdist (width k) st.2 β.2 ≤ tauR * wnorm (width (k+1)) x + 2 * tauR := by
  have h := fxSplit_error S rotationOnly (k+2) (by omega) hk
    (fun p hp => (hc _ (by omega) hk p hp).trans (omegaList_le_tau _ (by omega) hk)) x
  rw [pow_half'] at h
  exact h

theorem merge_error (hc : RotationClose S.sine) (hk : k+2 ≤ 10) (x y : WalkPoly ℤ) :
    wdist (width (k+1)) (fxMerge S (width (k+1)) x y)
        (exMerge (width (k+1)) (toR x) (toR y)) ≤ tauR * wnorm (width k) y + 2 * tauR := by
  have h := fxMerge_error S rotationOnly (k+2) (by omega) hk
    (fun p hp => (hc _ (by omega) hk p hp).trans (omegaList_le_tau _ (by omega) hk)) x y
  rw [pow_half'] at h
  refine h.trans (add_le_add le_rfl ?_)
  split <;> linarith [tauR_nonneg]

theorem merge_norm (hc : RotationClose S.sine) (hk : k+2 ≤ 10) (x y : WalkPoly ℤ) :
    wnorm (width (k+1)) (fxMerge S (width (k+1)) x y) ≤
      pair (wnorm (width k) y) (wnorm (width k) x) + (tauR * wnorm (width k) y + 2 * tauR) := by
  refine (wR_sub_le _ _ (exMerge (width (k+1)) (toR x) (toR y))).trans ?_
  rw [merge_isometry]
  exact add_le_add le_rfl (merge_error hc hk x y)

theorem merge_difference (hc : RotationClose S.sine) (hk : k+2 ≤ 10)
    (x y : WalkPoly ℤ) (a b : WalkPoly ℝ) :
    wdist (width (k+1)) (fxMerge S (width (k+1)) x y) (exMerge (width (k+1)) a b) ≤
      pair (wdist (width k) y b) (wdist (width k) x a) + (tauR * wnorm (width k) y + 2 * tauR) := by
  let m := width (k+1)
  let r := toR (fxMerge S m x y)
  let z := exMerge m (toR x) (toR y)
  let dx := fun j => toR x j - a j
  let dy := fun j => toR y j - b j
  have eq := wR_congr m (fun i => r i - exMerge m a b i)
    (fun i => exMerge m dx dy i + (r i - z i)) (fun i _ => by
      unfold dx dy z
      rw [← exMerge_sub]
      ring)
  refine eq.trans_le ((wR_add_le _ _ _).trans (add_le_add ?_ (merge_error hc hk x y)))
  exact (merge_isometry k dx dy).le

end

end FalconQ64.Math.FullExpansion.Level
