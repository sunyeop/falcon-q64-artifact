/-
An infinite-sum version of the three-point likelihood estimate. Two additional
tilts dominate both derivative series uniformly on an open interval. This
justifies differentiating the normalizer without a finite-support assumption.
-/
import FalconQ64.Math.AdaptiveComparison

set_option autoImplicit false

namespace FalconQ64.Math.FullGaussian

open Filter Set
open scoped Topology

noncomputable section

def logRatio (q p : ℤ → ℝ) (i : ℤ) : ℝ := Real.log (q i) - Real.log (p i)

def tiltedMass (q p : ℤ → ℝ) (v : ℝ) (i : ℤ) : ℝ := q i ^ v * p i ^ (1-v)

def tiltedDensity (q p : ℤ → ℝ) (v : ℝ) (i : ℤ) : ℝ :=
  tiltedMass q p v i / ∑' j, tiltedMass q p v j

theorem tiltedMass_exp {q p : ℤ → ℝ} (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < p i)
    (v : ℝ) (i : ℤ) :
    tiltedMass q p v i = Real.exp (Real.log (p i) + v * logRatio q p i) := by
  unfold tiltedMass logRatio
  rw [Real.rpow_def_of_pos (hq i), Real.rpow_def_of_pos (hp i), ← Real.exp_add]
  congr 1
  ring

private theorem endpoint_dominates (x b v g : ℝ) (hv : v ∈ Ioo (-1) (g+1)) :
    Real.exp |x| * Real.exp (b + v*x) ≤ Real.exp (b + (-2)*x) + Real.exp (b + (g+2)*x) := by
  rw [← Real.exp_add]
  rcases le_total x 0 with hn | hp
  · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    rw [abs_of_nonpos hn, Real.exp_le_exp]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv.1.le) hn]
  · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    rw [abs_of_nonneg hp, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hv.2.le hp]

private theorem derivative_domination {q p : ℤ → ℝ}
    (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < p i) (g : ℝ) (k : ℕ)
    (i : ℤ) (v : ℝ) (hv : v ∈ Ioo (-1) (g+1)) :
    ‖(logRatio q p i)^k * tiltedMass q p v i‖ ≤
      (k.factorial:ℝ) * (tiltedMass q p (-2) i + tiltedMass q p (g+2) i) := by
  rw [tiltedMass_exp hq hp, tiltedMass_exp hq hp, tiltedMass_exp hq hp, Real.norm_eq_abs,
    abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hk : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h := (div_le_iff₀ hk).1 (Real.pow_div_factorial_le_exp _ (abs_nonneg (logRatio q p i)) k)
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
    ((le_of_eq (by ring : _ = (k.factorial:ℝ) *
      (Real.exp |logRatio q p i| * Real.exp (Real.log (p i) + v * logRatio q p i)))).trans
      (mul_le_mul_of_nonneg_left (endpoint_dominates _ _ _ _ hv) hk.le))

/-- Three-point estimate on ℤ. The likelihood moment and both derivative
series have summable envelopes on the full closed interval [0,g]. -/
theorem tilt_three_point (q p : ℤ → ℝ) (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < p i)
    (q1 : ∑' i, q i = 1) (p1 : ∑' i, p i = 1)
    {g M : ℝ} (hg : 1 < g)
    (hl : Summable (tiltedMass q p (-2))) (hr : Summable (tiltedMass q p (g+2)))
    (hvar : ∀ v, 0 < v → v < g →
      (∑' i, logRatio q p i ^ 2 * tiltedDensity q p v i) -
        (∑' i, logRatio q p i * tiltedDensity q p v i) ^ 2 ≤ M) :
    Summable (tiltedMass q p g) ∧
    ∑' i, tiltedMass q p g i ≤ Real.exp (g * (g-1) / 2 * M) := by
  let I := Ioo (-1:ℝ) (g+1)
  let X := logRatio q p
  let E := tiltedMass q p
  let S (v : ℝ) := ∑' i, E v i
  let S1 (v : ℝ) := ∑' i, X i * E v i
  let S2 (v : ℝ) := ∑' i, X i ^ 2 * E v i
  have inside (v) (hv : v ∈ Icc 0 g) : v ∈ I := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hub (k : ℕ) := (hl.add hr).mul_left (k.factorial:ℝ)
  have dom := derivative_domination hq hp g
  have sm (v) (hv : v ∈ I) : Summable (E v) := by
    refine (hub 0).of_norm_bounded fun i => ?_
    simpa only [pow_zero, one_mul] using dom 0 i v hv
  have dom1 (i : ℤ) (v : ℝ) (hv : v ∈ I) :
      ‖X i * E v i‖ ≤ ((1:ℕ).factorial:ℝ) * (E (-2) i + E (g+2) i) := by
    simpa only [pow_one] using dom 1 i v hv
  have sm1 (v) (hv : v ∈ I) : Summable (fun i => X i * E v i) :=
    (hub 1).of_norm_bounded fun i => dom1 i v hv
  have pos (v) (hv : v ∈ I) : 0 < S v :=
    (sm v hv).tsum_pos (fun i => mul_nonneg (Real.rpow_nonneg (hq i).le _)
      (Real.rpow_nonneg (hp i).le _)) 0
      (mul_pos (Real.rpow_pos_of_pos (hq 0) _) (Real.rpow_pos_of_pos (hp 0) _))
  have der (i : ℤ) (v : ℝ) : HasDerivAt (fun y => E y i) (X i * E v i) v := by
    simp only [E, tiltedMass_exp hq hp]
    have := (((hasDerivAt_id v).mul_const (X i)).const_add (Real.log (p i))).exp
    exact this.congr_deriv (by simp only [X, id]; ring)
  have der1 (i : ℤ) (v : ℝ) :
      HasDerivAt (fun y => X i * E y i) (X i ^ 2 * E v i) v :=
    ((der i v).const_mul (X i)).congr_deriv (by ring)
  have dS (v) (hv : v ∈ I) : HasDerivAt S (S1 v) v :=
    hasDerivAt_tsum_of_isPreconnected (g := fun i y => E y i)
      (g' := fun i y => X i * E y i) (hub 1) isOpen_Ioo isPreconnected_Ioo
      (fun i y _ => der i y) dom1 hv (sm v hv) hv
  have dS1 (v) (hv : v ∈ I) : HasDerivAt S1 (S2 v) v :=
    hasDerivAt_tsum_of_isPreconnected (g := fun i y => X i * E y i)
      (g' := fun i y => X i ^ 2 * E y i) (hub 2) isOpen_Ioo isPreconnected_Ioo
      (fun i y _ => der1 i y) (dom 2) hv (sm1 v hv) hv
  let f (v : ℝ) := Real.log (S v) - M * v ^ 2 / 2
  have df (v) (hv : v ∈ I) : HasDerivAt f (S1 v / S v - M * v) v := by
    have dq : HasDerivAt (fun y : ℝ => M * y ^ 2 / 2) (M * v) v := by
      convert ((hasDerivAt_pow 2 v).const_mul M).div_const 2 using 1
      push_cast
      ring
    exact ((dS v hv).log (pos v hv).ne').sub dq
  have ddf (v) (hv : v ∈ I) :
      HasDerivAt (deriv f) ((S2 v * S v - S1 v * S1 v) / S v ^ 2 - M) v := by
    have h : HasDerivAt (fun y => S1 y / S y - M * y)
        ((S2 v * S v - S1 v * S1 v) / S v ^ 2 - M) v := by
      convert ((dS1 v hv).div (dS v hv) (pos v hv).ne').sub ((hasDerivAt_id v).const_mul M)
        using 1
      · funext s; simp only [Pi.sub_apply, Pi.div_apply, id]
      · ring
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hv] with y hy
    exact (df y hy).deriv
  have hc : ConcaveOn ℝ (Icc 0 g) f := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc 0 g)
    · exact fun v hv => (df v (inside v hv)).continuousAt.continuousWithinAt
    · exact fun v hv => (df v (inside v (interior_subset hv))).differentiableAt.differentiableWithinAt
    · exact fun v hv => (ddf v (inside v (interior_subset hv))).differentiableAt.differentiableWithinAt
    · intro v hv
      have hi := inside v (interior_subset hv)
      rw [interior_Icc] at hv
      show deriv (deriv f) v ≤ 0
      rw [(ddf v hi).deriv]
      have var := hvar v hv.1 hv.2
      simp only [tiltedDensity, ← mul_div_assoc, tsum_div_const] at var
      change S2 v / S v - (S1 v / S v) ^ 2 ≤ M at var
      have eq : (S2 v * S v - S1 v * S1 v) / S v ^ 2 = S2 v / S v - (S1 v / S v) ^ 2 := by
        have := (pos v hi).ne'
        field_simp
      rw [eq]
      exact sub_nonpos.2 var
  have h0 : (0:ℝ) ∈ Icc 0 g := ⟨le_rfl, by linarith⟩
  have hgg : g ∈ Icc 0 g := ⟨by linarith, le_rfl⟩
  have hg0 : 0 < g := by linarith
  have ha : 0 ≤ 1 - 1/g := sub_nonneg.2 ((div_le_one hg0).2 hg.le)
  have h3 : (1 - 1 / g) * f 0 + (1 / g) * f g ≤ f 1 := by
    have := hc.2 h0 hgg ha (show (0:ℝ) ≤ 1 / g by positivity) (by ring)
    simp only [smul_eq_mul] at this
    rwa [show (1 - 1 / g) * 0 + 1 / g * g = 1 by
      rw [mul_zero, zero_add, one_div, inv_mul_cancel₀ hg0.ne']] at this
  have f0 : f 0 = 0 := by simp [f, S, E, tiltedMass, p1]
  have f1 : f 1 = -M / 2 := by simp [f, S, E, tiltedMass, q1]; ring
  rw [f0, mul_zero, zero_add, f1, one_div, inv_mul_le_iff₀ hg0] at h3
  refine ⟨sm g (inside g hgg), (Real.log_le_iff_le_exp (pos g (inside g hgg))).1 ?_⟩
  dsimp only [f] at h3
  linarith

end

end FalconQ64.Math.FullGaussian
