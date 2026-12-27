/-
Appendix C.5. Bound the increase of the central contribution by the
binomial theorem. The bound on the mass moved to the center is supplied
separately by the near and far neighbor estimates.
-/
import FalconQ64.Math.DirectLeafMoment

set_option autoImplicit false

namespace FalconQ64.Math.FullReserveBinomial

open Finset DirectLeafMoment

/-- Remove the term with no factor of the increment. -/
theorem difference (x y : ℝ) (n : ℕ) :
    (x + y) ^ n - x ^ n =
      ∑ i ∈ range n, x ^ i * y ^ (n - i) * (n.choose i : ℝ) := by
  rw [add_pow, sum_range_succ]
  simp

/-- For every positive power, one copy of D/g cancels the prefactor g.
Only the other copies require the reciprocal bound 1/g ≤ 5. -/
theorem positive_power {g D M : ℝ} (hg : 1 / 5 ≤ g) (hD : 0 ≤ D) (hM : D ≤ M)
    {k : ℕ} (hk : 0 < k) :
    g * (D / g) ^ k ≤ (5 * M) ^ k / 5 := by
  have hg0 : 0 < g := by linarith
  have hM0 := hD.trans hM
  have hx : D / g ≤ 5 * M := by
    rw [div_le_iff₀ hg0]
    nlinarith
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  calc
    g * (D / g) ^ (i + 1) = D * (D / g) ^ i := by
      rw [pow_succ', ← mul_assoc, mul_div_cancel₀ _ hg0.ne']
    _ ≤ M * (5 * M) ^ i := mul_le_mul hM
      (pow_le_pow_left₀ (div_nonneg hD hg0.le) hx i) (by positivity) hM0
    _ = (5 * M) ^ (i + 1) / 5 := by rw [pow_succ]; ring

/-- The increase in g times the n-th power of the likelihood ratio. -/
theorem increment (n : ℕ) {g r R D M : ℝ} (hg : 1 / 5 ≤ g) (hr0 : 0 ≤ r)
    (hr : r ≤ R) (hD : 0 ≤ D) (hM : D ≤ M) :
    g * ((r + D / g) ^ n - r ^ n) ≤ ((R + 5 * M) ^ n - R ^ n) / 5 := by
  have hg0 : 0 < g := by linarith
  have hR0 := hr0.trans hr
  rw [difference, difference, mul_sum, sum_div]
  refine sum_le_sum fun i hi => ?_
  have hk : 0 < n - i := Nat.sub_pos_of_lt (mem_range.mp hi)
  calc
    g * (r ^ i * (D / g) ^ (n - i) * (n.choose i : ℝ)) =
        r ^ i * (g * (D / g) ^ (n - i)) * (n.choose i : ℝ) := by ring
    _ ≤ R ^ i * ((5 * M) ^ (n - i) / 5) * (n.choose i : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hr0 hr _) (positive_power hg hD hM hk)
          (by positivity) (by positivity)) (by positivity)
    _ = R ^ i * (5 * M) ^ (n - i) * (n.choose i : ℝ) / 5 := by ring

theorem center_gain (n : ℕ) (hn : 1 ≤ n) {g q R D M : ℝ} (hg : 1 / 5 ≤ g)
    (hq : 0 ≤ q) (hr : q ≤ R * g) (hD : 0 ≤ D) (hM : D ≤ M) :
    (q + D) ^ n / g ^ (n - 1) - q ^ n / g ^ (n - 1) ≤
      ((R + 5 * M) ^ n - R ^ n) / 5 := by
  have hg0 : 0 < g := by linarith
  have h := increment n hg (div_nonneg hq hg0.le) ((div_le_iff₀ hg0).mpr hr) hD hM
  have hrewrite (x : ℝ) : g * (x / g) ^ n = x ^ n / g ^ (n - 1) := by
    rw [div_pow, show g ^ n = g ^ (n - 1) * g by rw [← pow_succ, Nat.sub_add_cancel hn]]
    field_simp
  rw [← add_div, mul_sub, hrewrite, hrewrite] at h
  exact h

/-- When every off-center cell loses mass, only the central term can
increase. Its increment is bounded by `center_gain`. -/
theorem moment_of_moved (n : ℕ) (hn : 1 ≤ n) {c v : ℝ} {m : ℤ} (hv : v ≠ 0)
    {q q' : ℤ → ℝ} (hq : LeafDist c v m q) (hq'0 : ∀ z, 0 ≤ q' z)
    (hq'c : q' m = 1 - ∑ z ∈ cells m, q' z)
    (hle : ∀ z ∈ cells m, q' z ≤ q z) {M : ℝ}
    (hm : ∑ z ∈ cells m, (q z - q' z) ≤ M)
    (hr : q m ≤ rho * discreteGaussian c v m) (hg : 1 / 5 ≤ discreteGaussian c v m) :
    ∑ z ∈ leafSupport m, q' z ^ n / discreteGaussian c v z ^ (n - 1) ≤
      ∑ z ∈ leafSupport m, q z ^ n / discreteGaussian c v z ^ (n - 1) +
        ((rho + 5 * M) ^ n - rho ^ n) / 5 := by
  have hD : 0 ≤ ∑ z ∈ cells m, (q z - q' z) :=
    sum_nonneg fun z hz => sub_nonneg.mpr (hle z hz)
  have hq'm : q' m = q m + ∑ z ∈ cells m, (q z - q' z) := by
    rw [hq'c, hq.centre, sum_sub_distrib]; ring
  have hcells : ∑ z ∈ cells m, q' z ^ n / discreteGaussian c v z ^ (n - 1) ≤
      ∑ z ∈ cells m, q z ^ n / discreteGaussian c v z ^ (n - 1) := by
    refine sum_le_sum fun z hz => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hq'0 z) (hle z hz) n) (pow_nonneg (discreteGaussian_pos hv z).le _)
  have hcenter := center_gain n hn hg (hq.nonneg m) hr hD hm
  rw [← hq'm] at hcenter
  rw [leafSupport_eq, sum_insert (m_notMem_cells m), sum_insert (m_notMem_cells m)]
  linarith only [hcenter, hcells]

end FalconQ64.Math.FullReserveBinomial
