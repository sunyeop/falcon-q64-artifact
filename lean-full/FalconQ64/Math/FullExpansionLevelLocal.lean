/-
One parent and its children.  The rounded correction appears in the
output norm and in the input perturbation on the left.  It disappears
from the return error, so there is no product term in nextV.
-/
import FalconQ64.Math.FullExpansionLevelRotation

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Cert.Online (tauR)
open FalconQ64.Math.WalkError (tauR_nonneg)

noncomputable section

variable {n j : ℕ} {x y z r l T R L δr δl : ℝ}

theorem pair_extra (x y : ℝ) (hz : 0 ≤ z) : pair x (y+z) ≤ pair x y + z := by
  have h := pair_add x y 0 z
  rwa [add_zero, pair_swap 0 _, pair_zero hz] at h

theorem pair_shear (j : ℕ) (x y : ℝ) : pair x (y + ell j * x) ≤ shear j * pair x y := by
  apply le_of_sq_le_sq _ (mul_nonneg (shear_nonneg _) (pair_nonneg ..))
  rw [pair_sq, mul_pow, pair_sq]
  exact Factor.shear_le x y (ell_nonneg j)

theorem split_pair (ht : 0 ≤ T) (hr : 0 ≤ δr) (hl : 0 ≤ δl)
    (h1 : δr ≤ tauR * T + 2 * tauR) (h2 : δl ≤ tauR) :
    pair δr δl ≤ splitNoise 1 T := by
  have h := pair_add (tauR*T) 0 (2*tauR) tauR
  rw [zero_add, pair_zero (mul_nonneg tauR_nonneg ht)] at h
  refine (pair_mono hr hl h1 h2).trans (h.trans_eq ?_)
  have he : pair (2*tauR) tauR = Real.sqrt 5 * tauR := by
    have hs := pair_scale tauR_nonneg 2 1
    rw [mul_one, mul_comm tauR 2] at hs
    rw [hs, mul_comm tauR]
    norm_num [pair]
  rw [he, splitNoise, mul_one]

theorem local_U (hr : 0 ≤ r) (hx : 0 ≤ x)
    (h1 : x ≤ l + (ell j * r + 2*tauR))
    (h2 : y ≤ pair r x + (tauR*r + 2*tauR)) :
    y ≤ nextU j 1 (pair r l) := by
  have ht : 0 ≤ 2*tauR := mul_nonneg (by norm_num) tauR_nonneg
  rw [← add_assoc] at h1
  have h := (pair_mono hr hx le_rfl h1).trans
    ((pair_extra _ _ ht).trans (add_le_add (pair_shear j r l) le_rfl))
  have he := mul_le_mul_of_nonneg_left (pair_left r l hr) tauR_nonneg
  refine h2.trans ((add_le_add h (add_le_add he le_rfl)).trans_eq ?_)
  unfold nextU
  ring

theorem local_T (hr : 0 ≤ r) (hl : 0 ≤ l) (hx : 0 ≤ x)
    (hi : pair R L = T) (hs : pair δr δl ≤ splitNoise 1 T)
    (h1 : r ≤ R + δr) (h2 : l ≤ L + δl + (ell j * x + 2*tauR)) :
    pair r l ≤ nextT j 1 T (pair x y) := by
  have hc := add_nonneg (mul_nonneg (ell_nonneg j) hx)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) tauR_nonneg)
  have ha := (pair_add R L δr δl).trans (add_le_add hi.le hs)
  have he := mul_le_mul_of_nonneg_left (pair_left x y hx) (ell_nonneg j)
  refine (pair_mono hr hl h1 h2).trans ((pair_extra _ _ hc).trans ?_)
  refine (add_le_add ha (add_le_add he le_rfl)).trans_eq ?_
  rw [nextT, mul_one, add_assoc (T + _)]

theorem local_V (hx : 0 ≤ x) (hs : pair δr δl ≤ splitNoise 1 T)
    (he : z ≤ pair (r + δr) (l + δl) + (tauR*x + 2*tauR)) :
    z ≤ nextV 1 T (pair x y) (pair r l) := by
  have h := (pair_add r l δr δl).trans (add_le_add le_rfl hs)
  have hm := mul_le_mul_of_nonneg_left (pair_left x y hx) tauR_nonneg
  refine he.trans ((add_le_add h (add_le_add hm le_rfl)).trans_eq ?_)
  rw [nextV, mul_one, add_assoc (pair r l + _)]

theorem local_gap (hx : 0 ≤ x) (hs : pair δr δl ≤ splitNoise 1 T) :
    pair δr (δl + (2*tauR + ell j * (x + δr))) ≤ gap j 1 T (pair x y) := by
  have hc := add_nonneg (mul_nonneg (ell_nonneg j) hx)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) tauR_nonneg)
  rw [show δl + (2*tauR + ell j * (x + δr)) =
    δl + ell j * δr + (ell j * x + 2*tauR) by ring]
  have ha := (pair_shear j δr δl).trans (mul_le_mul_of_nonneg_left hs (shear_nonneg j))
  have he := mul_le_mul_of_nonneg_left (pair_left x y hx) (ell_nonneg j)
  refine (pair_extra _ _ hc).trans ((add_le_add ha (add_le_add he le_rfl)).trans_eq ?_)
  rw [gap, mul_one, add_assoc (shear j * _)]

theorem local_rho (hx : 0 ≤ x) (hs : pair δr δl ≤ splitNoise 1 T)
    (he : z ≤ pair (r + gain n j * δr)
      (l + gain n j * (δl + (2*tauR + ell j * (x + δr))))) :
    z ≤ nextRho n j 1 T (pair x y) (pair r l) := by
  refine he.trans ((pair_add _ _ _ _).trans (add_le_add le_rfl ?_))
  rw [pair_scale (gain_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (local_gap hx hs) (gain_nonneg ..)

end

end FalconQ64.Math.FullExpansion.Level
