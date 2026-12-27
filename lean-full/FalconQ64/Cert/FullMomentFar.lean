/-
Appendix C.5, the split into ten near and eight far offsets per arm.
This also gives the paper's transfer bound directly from 20 prefix
units and 16 small neighboring masses.
-/
import FalconQ64.Cert.FullMomentShared

set_option autoImplicit false

namespace FalconQ64.Cert.FullMomentFar

open FalconQ64.Math FalconQ64.Math.DirectLeafMoment FalconQ64.Spec
open Online (Box boxScale)
open DirectMoment (boxScale_posR sum_Icc18)
open FullMoment.Circuit (toWindow hiKB hiK_val)
open FalconQ64.Math.FullLeaf (Window lost other grid tails)
open FullMomentShared (rectangle rectangle_spec)

noncomputable section

/-- The full rectangle has nearest distance 11 - 1/2 at offset 11
on the arm toward the fractional center. -/
def farBox (deg : Degree) : Box := hiKB (rectangle deg) false 11

theorem far_check (deg : Degree) :
    (farBox deg).valid = true ∧
      (2 ^ 36 + 1) * (farBox deg).high * 2 ^ 23 < 2 ^ 36 * boxScale := by
  cases deg <;> decide +kernel

theorem far_box (deg : Degree) :
    rho * (toWindow (rectangle deg)).hiK false 11 < 1 / 2 ^ 23 := by
  obtain ⟨hv, hh⟩ := far_check deg
  have h : ((2 : ℝ) ^ 36 + 1) * ((farBox deg).high : ℝ) * 2 ^ 23 <
      2 ^ 36 * (boxScale : ℝ) := by exact_mod_cast hh
  rw [← hiK_val (rectangle deg) false 11 (rectangle_spec deg).1]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((farBox deg).encloses hv).2
    (by unfold rho; positivity)) ?_
  rw [← mul_div_assoc, div_lt_div_iff₀ boxScale_posR (by positivity)]
  unfold rho
  linarith only [h]

/-- Substitute the endpoint offsets into the exact C.4 center and
two geometric tails, including distances 37/2 on one side and 19 on
the other. These are the expressions used in check_shared. -/
theorem rectangle_values (deg : Degree) :
    let W := toWindow (rectangle deg)
    let a := W.vl ^ 2 / 2
    W.p0 = W.low * Real.exp (-(W.vh ^ 2 / 8)) ∧
      lost 84 W = W.pos * (1 - W.p0) + 36 / 2 ^ 84 +
        W.high * (Real.exp (-(a * (37 / 2) ^ 2)) + Real.exp (-(a * 19 ^ 2))) /
          (1 - Real.exp (-(38 * a))) := by
  dsimp only
  obtain ⟨_, _, _, hd0, hd1⟩ := rectangle_spec deg
  constructor
  · rw [Window.p0, hd1]
    congr 2
    ring
  · simp only [lost, other, grid, tails, Window.tail, Window.hiK, Window.nr, Window.ratio,
      hd1, hd0, ite_false, ite_true, Nat.cast_ofNat, Bool.false_eq_true, neg_zero, sub_zero]
    rw [show (19 : ℝ) - 1 / 2 = 37 / 2 by norm_num, ← add_div, ← mul_add]
    ring_nf

theorem far_threshold (deg : Degree) :
    let W := toWindow (rectangle deg)
    rho * (W.high * Real.exp (-(W.vl ^ 2 / 2 * (21 / 2) ^ 2))) < 1 / 2 ^ 23 := by
  have h := far_box deg
  obtain ⟨_, _, _, _, hd⟩ := rectangle_spec deg
  rw [Window.hiK, show (toWindow (rectangle deg)).nr false = 1 / 2 from hd,
    show ((11 : ℕ) : ℝ) - 1 / 2 = 21 / 2 by norm_num] at h
  exact h

/-- All four real inequalities of check_shared on the full rectangle. -/
theorem shared_inequalities (deg : Degree) :
    let W := toWindow (rectangle deg)
    let a := W.vl ^ 2 / 2
    let p₀ := W.low * Real.exp (-(W.vh ^ 2 / 8))
    let tail := W.high * (Real.exp (-(a * (37 / 2) ^ 2)) + Real.exp (-(a * 19 ^ 2))) /
        (1 - Real.exp (-(38 * a)))
    let E := W.pos * (1 - p₀) + 36 / 2 ^ 84 + tail
    1 / 5 < p₀ ∧ 1 + W.pos < rho ∧ 1 + E / p₀ < rho ∧
      rho * W.high * Real.exp (-(a * (21 / 2) ^ 2)) < 1 / 2 ^ 23 := by
  dsimp only
  obtain ⟨hp, hE⟩ := rectangle_values deg
  rw [← hp, ← hE, mul_assoc]
  obtain ⟨hp0, he, hE'⟩ := FullMomentShared.rectangle_bounds deg
  obtain ⟨ha, hb⟩ := FullMomentShared.likelihood_bounds (rectangle_spec deg).1 he hE'
  exact ⟨hp0, ha, hb, far_threshold deg⟩

theorem far_gaussian (deg : Degree) {c v : ℝ} {z : ℤ}
    (hv1 : ((isigmaBounds deg).1 : ℝ) / 2 ^ 64 ≤ v)
    (hv2 : v ≤ ((isigmaBounds deg).2 : ℝ) / 2 ^ 64)
    (hd : 21 / 2 ≤ |(z : ℝ) - c|) :
    rho * discreteGaussian c v z < 1 / 2 ^ 23 := by
  obtain ⟨hC, evl, evh, _, _⟩ := rectangle_spec deg
  have hv : (toWindow (rectangle deg)).vl ≤ v ∧ v ≤ (toWindow (rectangle deg)).vh := by
    rw [evl, evh]
    exact ⟨hv1, hv2⟩
  exact (mul_le_mul_of_nonneg_left (Window.g_upper hC hv z _ (by norm_num) hd)
    (by unfold rho; positivity)).trans_lt (far_threshold deg)

def cap (k : ℕ) : ℝ := if k ≤ 10 then 1 / 2 ^ 20 else 1 / 2 ^ 23

/-- On one arm ten near neighbors each cost at most one 20-bit
prefix, and the remaining eight each have mass below 2⁻²³. -/
theorem cap_sum_split :
    ∑ k ∈ Finset.Icc 1 18, cap k = 10 / 2 ^ 20 + 8 / 2 ^ 23 := by
  rw [sum_Icc18]
  norm_num [Finset.sum_range_succ, cap]

theorem cap_sum : ∑ k ∈ Finset.Icc 1 18, cap k = 11 / 2 ^ 20 := by
  rw [cap_sum_split]
  norm_num

section
variable (deg : Degree) {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
  (hv1 : ((isigmaBounds deg).1 : ℝ) / 2 ^ 64 ≤ v)
  (hv2 : v ≤ ((isigmaBounds deg).2 : ℝ) / 2 ^ 64)
  (hcm : |c - m| ≤ 1 / 2) (hq : LeafDist c v m q)
include hv1 hv2 hcm hq

theorem far_neighbor (z : ℤ) (hz : 11 ≤ |z - m|) : q z < 1 / 2 ^ 23 := by
  have hz' : (11 : ℝ) ≤ |(z : ℝ) - m| := by exact_mod_cast hz
  have hd : 21 / 2 ≤ |(z : ℝ) - c| := by
    linarith only [hz', hcm, abs_sub_le (z : ℝ) c m]
  have hr := (FullMomentShared.active deg hv1 hv2 hcm hq).2.1 z
  exact hr.trans_lt (far_gaussian deg hv1 hv2 hd)

/-- Split the transferred mass by the distance from the central integer. -/
theorem moved_split {q' : ℤ → ℝ} (h0 : ∀ z, 0 ≤ q' z)
    (hgrid : ∀ z ∈ cells m, q z - q' z ≤ 1 / 2 ^ 20) :
    ∑ z ∈ cells m, (q z - q' z) ≤ 20 / 2 ^ 20 + 16 / 2 ^ 23 := by
  have limb (b : Bool) :
      ∑ k ∈ Finset.Icc 1 18, (q (armZ m b k) - q' (armZ m b k)) ≤ 10 / 2 ^ 20 + 8 / 2 ^ 23 := by
    rw [← cap_sum_split]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    unfold cap
    split
    · apply hgrid
      rw [mem_cells]
      cases b <;> simp only [armZ, Bool.false_eq_true, ite_false, ite_true] <;> omega
    · have hfar : (11 : ℤ) ≤ |armZ m b k - m| := by
        have h : (11 : ℤ) ≤ k := by omega
        cases b <;> simpa [armZ, abs_of_nonneg (Int.natCast_nonneg k)] using h
      exact (sub_le_self _ (h0 _)).trans (far_neighbor deg hv1 hv2 hcm hq _ hfar).le
  rw [sum_cells]
  exact (add_le_add (limb false) (limb true)).trans (by norm_num)

/-- The twenty near and sixteen far terms give exactly the allowance M. -/
theorem moved {q' : ℤ → ℝ} (h0 : ∀ z, 0 ≤ q' z)
    (hgrid : ∀ z ∈ cells m, q z - q' z ≤ 1 / 2 ^ 20) :
    ∑ z ∈ cells m, (q z - q' z) ≤ 22 / 2 ^ 20 :=
  (moved_split deg hv1 hv2 hcm hq h0 hgrid).trans (by norm_num)

end
end
end FalconQ64.Cert.FullMomentFar
