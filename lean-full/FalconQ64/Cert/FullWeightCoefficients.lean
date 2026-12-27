import FalconQ64.Cert.DirectWeight

/-!
Appendix C.3.  Exact coefficients of the difference between the endpoint
polynomial and the degree-eight Taylor polynomial, after the substitution
`r = (2 + z + z⁻¹) / 4`.  The array index `j` stands for exponent `j - 8`.
-/

set_option autoImplicit false

namespace FalconQ64.Cert.FullWeight

noncomputable def u : ℝ := 1 / 2 ^ 64
noncomputable def alpha : ℝ := Real.log 2 / 32

def psi : ℕ → ℕ
  | 0 => 18446744073709550324
  | 1 => 399572145162490215
  | 2 => 4327536027821671
  | 3 => 31246030782652
  | 4 => 169195038448
  | 5 => 725120990
  | _ => 0

noncomputable def d (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((psi k : ℝ) * u - alpha ^ k / k.factorial)

noncomputable def coeff (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range 9, if 8 ≤ j + k then
    ((2 * k).choose (j + k - 8) : ℝ) * d k / 4 ^ k else 0

/-! Bound the rate at scale `2^88` with the rational series for ln 2.
At this precision we can check both endpoints of the last place
reported by `check_weight` before rounding the bound to `1293 u`. -/

private def aqLo : ℚ := 6703708186976009930559261 / 2 ^ 88
private def aqHi : ℚ := 6703708186976009930559262 / 2 ^ 88
private def uq : ℚ := 1 / 2 ^ 64

private theorem alpha_bounds : (aqLo : ℝ) ≤ alpha ∧ alpha ≤ (aqHi : ℝ) := by
  have lo := (Rat.cast_le (K := ℝ)).mpr
    (show aqLo * 32 ≤ Math.ln2Lo by decide +kernel)
  have hi := (Rat.cast_le (K := ℝ)).mpr
    (show Math.ln2Hi ≤ aqHi * 32 by decide +kernel)
  push_cast at lo hi
  unfold alpha
  exact ⟨(le_div_iff₀ (by norm_num)).mpr (lo.trans Math.log_two_enclosure.1),
    (div_le_iff₀ (by norm_num)).mpr (Math.log_two_enclosure.2.trans hi)⟩

private theorem aqLo_nonneg : (0 : ℝ) ≤ aqLo := by
  norm_num [aqLo]

/-- The first omitted absolute Taylor term at the right endpoint. -/
theorem taylor_small : alpha ^ 9 / (Nat.factorial 9 : ℝ) < u := by
  have h : aqHi ^ 9 / (Nat.factorial 9 : ℚ) < uq := by decide +kernel
  have h' := (Rat.cast_lt (K := ℝ)).mpr h
  unfold uq at h'
  push_cast at h'
  refine lt_of_le_of_lt ?_ h'
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (aqLo_nonneg.trans alpha_bounds.1) alpha_bounds.2 _) (Nat.cast_nonneg _)

/-! Each monomial error is monotone in the rate, with direction given by
the sign of `(-1)^k`. Preserve cancellation by summing signed endpoints
before bounding the absolute value of each Laurent coefficient. -/

private def dQ (k : ℕ) (a : ℚ) : ℚ :=
  (-1 : ℚ) ^ k * ((psi k : ℚ) * uq - a ^ k / k.factorial)

private def wQ (j k : ℕ) : ℚ :=
  if 8 ≤ j + k then ((2 * k).choose (j + k - 8) : ℚ) / 4 ^ k else 0

private def lo (k : ℕ) : ℚ := min (dQ k aqLo) (dQ k aqHi)

private def hi (k : ℕ) : ℚ := max (dQ k aqLo) (dQ k aqHi)

private def cQ (f : ℕ → ℚ) (j : ℕ) : ℚ :=
  ∑ k ∈ Finset.range 9, wQ j k * f k

private def bound (j : ℕ) : ℚ := max (-(cQ lo j)) (cQ hi j)

private def lower (j : ℕ) : ℚ := max (cQ lo j) (-(cQ hi j))

private theorem numerical :
    1292.37852 * uq < ∑ j ∈ Finset.range 17, lower j ∧
    ∑ j ∈ Finset.range 17, bound j < 1292.37853 * uq := by
  decide +kernel

private theorem d_bounds (k : ℕ) : (lo k : ℝ) ≤ d k ∧ d k ≤ (hi k : ℝ) := by
  have hL := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ aqLo_nonneg alpha_bounds.1 k) (Nat.cast_nonneg (α := ℝ) k.factorial)
  have hH := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (aqLo_nonneg.trans alpha_bounds.1) alpha_bounds.2 k)
    (Nat.cast_nonneg (α := ℝ) k.factorial)
  unfold lo hi dQ d uq u
  push_cast
  rcases le_total 0 ((-1 : ℝ) ^ k) with hp | hn
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hH _) hp),
      le_max_of_le_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hL _) hp)⟩
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonpos_left (sub_le_sub_left hL _) hn),
      le_max_of_le_right (mul_le_mul_of_nonpos_left (sub_le_sub_left hH _) hn)⟩

private theorem wQ_nonneg (j k : ℕ) : (0 : ℝ) ≤ (wQ j k : ℝ) := by
  unfold wQ
  split <;> push_cast <;> positivity

private theorem coeff_eq (j : ℕ) :
    coeff j = ∑ k ∈ Finset.range 9, (wQ j k : ℝ) * d k := by
  unfold coeff
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold wQ
  split <;> push_cast <;> ring

private theorem coeff_bounds (j : ℕ) : (lower j : ℝ) ≤ |coeff j| ∧ |coeff j| ≤ (bound j : ℝ) := by
  have h1 : (cQ lo j : ℝ) ≤ coeff j := by
    rw [coeff_eq]
    unfold cQ
    push_cast
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (d_bounds k).1 (wQ_nonneg j k)
  have h2 : coeff j ≤ (cQ hi j : ℝ) := by
    rw [coeff_eq]
    unfold cQ
    push_cast
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (d_bounds k).2 (wQ_nonneg j k)
  unfold lower bound
  push_cast
  constructor
  · exact max_le (h1.trans (le_abs_self _)) ((neg_le_neg h2).trans (neg_le_abs _))
  · rw [abs_le, neg_le]
    exact ⟨le_max_of_le_left (neg_le_neg h1), le_max_of_le_right h2⟩

/-- Enclosure of the coefficient sum, in units of the Q64 grid. -/
theorem coeff_display :
    1292.37852 * u < ∑ j ∈ Finset.range 17, |coeff j| ∧
    ∑ j ∈ Finset.range 17, |coeff j| < 1292.37853 * u := by
  have h₁ := (Rat.cast_lt (K := ℝ)).mpr numerical.1
  have h₂ := (Rat.cast_lt (K := ℝ)).mpr numerical.2
  unfold uq at h₁ h₂
  push_cast at h₁ h₂
  exact ⟨h₁.trans_le (Finset.sum_le_sum fun j _ => (coeff_bounds j).1),
    lt_of_le_of_lt (Finset.sum_le_sum fun j _ => (coeff_bounds j).2) h₂⟩

/-- Sum of all seventeen Laurent coefficient magnitudes in Appendix C.3. -/
theorem coeff_sum : ∑ j ∈ Finset.range 17, |coeff j| < 1293 * u := by
  exact coeff_display.2.trans (by norm_num [u])

end FalconQ64.Cert.FullWeight
