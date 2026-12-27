/-
Proposition 2 and the reserve-available step of Appendix C.5,
for every leaf law satisfying the respective grid specification.
The reference distribution has full support on ℤ.
-/
import FalconQ64.Cert.FullMomentTrees

set_option autoImplicit false

namespace FalconQ64.Math.FullLeaf

open FalconQ64.Spec FalconQ64.Cert.FullMoment

/-- Number of terminal boxes and greatest number of bisections along
one branch. This audit is independent of the soundness proof. -/
def partitionStats : FalconQ64.Cert.DirectMoment.Tree → ℕ × ℕ
  | .leaf => (1, 0)
  | .splitV l r | .splitD l r =>
    ((partitionStats l).1 + (partitionStats r).1, max (partitionStats l).2 (partitionStats r).2 + 1)

theorem partitions :
    partitionStats tree_80_512 = (51, 18) ∧ partitionStats tree_80_1024 = (84, 14) ∧
    partitionStats tree_84_512 = (3, 2) ∧ partitionStats tree_84_1024 = (1, 0) := by
  decide +kernel

/-- Check the precise bisections described in C.4. The parity tests
certify that the integer midpoints are the real midpoints at every split. -/
def bisections : FalconQ64.Cert.DirectMoment.Tree → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf, _, _, _, _, _ => true
  | .splitV l r, j, vl, vh, dl, dh =>
      decide (j < 48 ∧ j % 3 ≠ 2 ∧ (vl + vh) % 2 = 0) &&
      bisections l (j+1) vl ((vl+vh)/2) dl dh &&
      bisections r (j+1) ((vl+vh)/2) vh dl dh
  | .splitD l r, j, vl, vh, dl, dh =>
      decide (j < 48 ∧ j % 3 = 2 ∧ (dl + dh) % 2 = 0) &&
      bisections l (j+1) vl vh dl ((dl+dh)/2) &&
      bisections r (j+1) vl vh ((dl+dh)/2) dh

def fullBisections (deg : Degree) (tree : FalconQ64.Cert.DirectMoment.Tree) : Bool :=
  bisections tree 0 ((isigmaBounds deg).1 * 2 ^ 26) ((isigmaBounds deg).2 * 2 ^ 26) 0 (2 ^ 39)

theorem bisections_ok :
    fullBisections .n512 tree_80_512 = true ∧ fullBisections .n1024 tree_80_1024 = true ∧
    fullBisections .n512 tree_84_512 = true ∧ fullBisections .n1024 tree_84_1024 = true := by
  decide +kernel

/-- The centered excess of the independent 80-bit likelihood moment. -/
theorem independent_moment (deg : Degree) {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
    (hv1 : ((isigmaBounds deg).1 : ℝ) / 2 ^ 64 ≤ v)
    (hv2 : v ≤ ((isigmaBounds deg).2 : ℝ) / 2 ^ 64)
    (hcm : |c - m| ≤ 1 / 2) (hq : Distribution 80 c v m q) :
    likMoment (betaN deg : ℝ) q (discreteGaussian c v) <
      1 + ((betaN deg : ℝ) - 1) * delta deg := by
  cases deg
  · simpa only [delta, Nat.cast_ofNat] using root_sound tree_80_512_ok hv1 hv2 hcm hq
  · simpa only [delta, Nat.cast_ofNat] using root_sound tree_80_1024_ok hv1 hv2 hcm hq

/-- The same checker also covers 84-bit inputs before depletion. -/
theorem active_moment (deg : Degree) {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
    (hv1 : ((isigmaBounds deg).1 : ℝ) / 2 ^ 64 ≤ v)
    (hv2 : v ≤ ((isigmaBounds deg).2 : ℝ) / 2 ^ 64)
    (hcm : |c - m| ≤ 1 / 2) (hq : Distribution 84 c v m q) :
    likMoment (betaN deg : ℝ) q (discreteGaussian c v) <
      1 + ((betaN deg : ℝ) - 1) * 6 / 2 ^ 81 := by
  cases deg
  · simpa only [mul_div_assoc, Nat.cast_ofNat] using root_sound tree_84_512_ok hv1 hv2 hcm hq
  · simpa only [mul_div_assoc, Nat.cast_ofNat] using root_sound tree_84_1024_ok hv1 hv2 hcm hq

theorem leafMoment_pos {n bits : ℕ} {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
    (hn : 2 ≤ n) (hv : 0 < v) (hq : Distribution bits c v m q) :
    0 < likMoment (n : ℝ) q (discreteGaussian c v) := by
  have hqsum : 0 < ∑ z ∈ DirectLeafMoment.leafSupport m, q z := by
    rw [DirectLeafMoment.leafSupport_eq,
      Finset.sum_insert (DirectLeafMoment.m_notMem_cells m), hq.centre]
    linarith
  obtain ⟨z, hz, hqz⟩ : ∃ z ∈ DirectLeafMoment.leafSupport m, 0 < q z := by
    by_contra! h
    exact (not_le_of_gt hqsum) (Finset.sum_nonpos h)
  rw [DirectLeafMoment.likMoment_eq_sum _ (by omega) _ _ _ hq.support hq.nonneg
    (discreteGaussian_pos hv.ne')]
  exact Finset.sum_pos' (fun i _ =>
    div_nonneg (pow_nonneg (hq.nonneg i) _)
      (pow_nonneg (discreteGaussian_pos (c := c) hv.ne' i).le _))
    ⟨z, hz, div_pos (pow_pos hqz _) (pow_pos (discreteGaussian_pos hv.ne' z) _)⟩

/-- The centered-leaf identity in Proposition 2 for either input grid. -/
theorem centered_leaf {n bits : ℕ} {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
    (hn : 2 ≤ n) (hv : 0 < v) (hq : Distribution bits c v m q) :
    let g := discreteGaussian c v
    Real.exp (((n : ℝ) - 1) * renyiNatT (n : ℝ) q g) - 1 =
      ∑' z : ℤ, g z * rem n (q z / g z) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp only [renyiNatT]
  rw [mul_div_cancel₀ _ (by linarith : (n : ℝ) - 1 ≠ 0), Real.exp_log (leafMoment_pos hn hv hq)]
  exact (centered_sum hn hv hq).1

/-- The independent-input bound in nats. -/
theorem independent_divergence (deg : Degree) {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
    (hv1 : ((isigmaBounds deg).1 : ℝ) / 2 ^ 64 ≤ v)
    (hv2 : v ≤ ((isigmaBounds deg).2 : ℝ) / 2 ^ 64)
    (hcm : |c - m| ≤ 1 / 2) (hq : Distribution 80 c v m q) :
    renyiNatT (betaN deg : ℝ) q (discreteGaussian c v) < delta deg := by
  have hn := betaN_two deg
  have hn' : (2 : ℝ) ≤ betaN deg := by exact_mod_cast hn
  have h := independent_moment deg hv1 hv2 hcm hq
  have hv : 0 < v := by
    have hv0 : (0 : ℝ) < (isigmaBounds deg).1 := by cases deg <;> norm_num [isigmaBounds]
    exact lt_of_lt_of_le (by positivity) hv1
  have hp := leafMoment_pos hn hv hq
  rw [renyiNatT, div_lt_iff₀ (by linarith)]
  linarith [Real.log_le_sub_one_of_pos hp]

end FalconQ64.Math.FullLeaf
