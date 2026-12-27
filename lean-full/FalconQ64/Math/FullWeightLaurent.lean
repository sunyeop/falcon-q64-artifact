import FalconQ64.Cert.DirectWeight

/-!
The unit-circle substitution in Appendix C.3. Multiplication by `z ^ 8`
turns exponents `-8, …, 8` into natural indices and preserves the norm.
-/

set_option autoImplicit false

namespace FalconQ64.Math.FullWeight

open Finset

/-- A unit complex number representing `r = (2 + z + z⁻¹) / 4`.
The equation is cleared of its denominator before taking powers. -/
private theorem unit_parameter (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (1 + z) ^ 2 = 4 * (r : ℂ) * z := by
  have h : 0 ≤ 1 - (2 * r - 1) ^ 2 := by nlinarith
  let y := Real.sqrt (1 - (2 * r - 1) ^ 2)
  have hy : y ^ 2 = 1 - (2 * r - 1) ^ 2 := Real.sq_sqrt h
  refine ⟨⟨2 * r - 1, y⟩, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mk]
    nlinarith
  · apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

/-- Reindex the binomial expansion by `j = 8 - k + i`.
The lower tail vanishes by the guard, the upper tail by `Nat.choose`. -/
private theorem shifted_binomial (z : ℂ) (a : ℝ) (k : ℕ) (hk : k ≤ 8) :
    ∑ j ∈ range 17, ((if 8 ≤ j + k then
      ((2 * k).choose (j + k - 8) : ℝ) * a / 4 ^ k else 0 : ℝ) : ℂ) * z ^ j =
      (a : ℂ) / 4 ^ k * z ^ (8 - k) * (1 + z) ^ (2 * k) := by
  let f := fun j : ℕ => ((if 8 ≤ j + k then
    ((2 * k).choose (j + k - 8) : ℝ) * a / 4 ^ k else 0 : ℝ) : ℂ) * z ^ j
  have sub : (range (2 * k + 1)).image (fun i => 8 - k + i) ⊆ range 17 := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    simp only [mem_range] at hi ⊢
    omega
  calc
    _ = ∑ j ∈ (range (2 * k + 1)).image (fun i => 8 - k + i), f j := by
      symm
      apply sum_subset sub
      intro j _ hj
      by_cases h : 8 ≤ j + k
      · have ht : 2 * k < j + k - 8 := by
          by_contra! hle
          exact hj (mem_image.mpr ⟨j + k - 8, mem_range.mpr (by omega), by omega⟩)
        simp [f, h, Nat.choose_eq_zero_of_lt ht]
      · simp [f, h]
    _ = ∑ i ∈ range (2 * k + 1), f (8 - k + i) :=
      sum_image (by intro i _ j _ hij; exact Nat.add_left_cancel hij)
    _ = _ := by
      rw [add_comm (1 : ℂ) z, add_pow, mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp only [f]
      rw [ite_eq_left (show 8 ≤ 8 - k + i + k by omega),
        show 8 - k + i + k - 8 = i by omega, pow_add, one_pow]
      push_cast
      ring

/-- The sum of absolute Laurent coefficients bounds the degree-eight
polynomial uniformly on the entire closed interval `[0, 1]`. -/
theorem laurent_bound (d : ℕ → ℝ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |∑ k ∈ range 9, d k * r ^ k| ≤
      ∑ j ∈ range 17, |∑ k ∈ range 9, if 8 ≤ j + k then
        ((2 * k).choose (j + k - 8) : ℝ) * d k / 4 ^ k else 0| := by
  obtain ⟨z, hz, hzr⟩ := unit_parameter r hr0 hr1
  let c := fun j : ℕ => ∑ k ∈ range 9, if 8 ≤ j + k then
    ((2 * k).choose (j + k - 8) : ℝ) * d k / 4 ^ k else 0
  have heq : ((∑ k ∈ range 9, d k * r ^ k : ℝ) : ℂ) * z ^ 8 =
      ∑ j ∈ range 17, (c j : ℂ) * z ^ j := by
    simp only [c, Complex.ofReal_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    have h : k ≤ 8 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h8 : z ^ 8 = z ^ (8 - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [shifted_binomial z (d k) k h, pow_mul, hzr, mul_pow, mul_pow, h8]
    push_cast
    field_simp
  have bound := norm_sum_le (range 17) (fun j => (c j : ℂ) * z ^ j)
  rw [← heq] at bound
  simpa only [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs] using bound

end FalconQ64.Math.FullWeight
