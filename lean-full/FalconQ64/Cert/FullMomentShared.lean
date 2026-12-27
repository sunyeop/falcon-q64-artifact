/-
Appendix C.5, the three one-step constants. Both grid spacings use
the centered bound proved in FullLeafMoment. The likelihood ratio and
central mass use a single full rectangle for each degree.
-/
import FalconQ64.Math.FullLeafMoment

set_option autoImplicit false

namespace FalconQ64.Cert.FullMomentShared

open FalconQ64.Math FalconQ64.Math.DirectLeafMoment FalconQ64.Math.FullLeaf
open FalconQ64.Spec
open DirectMoment (In boxScale_posR)
open FullMoment.Circuit (toWindow valid valid_sound p0B posB lostB pos_val p0_val lost_val)
open Online (Box boxScale)

def rectangle (deg : Degree) : In :=
  ⟨betaN deg, FullMoment.envelopeLimit, (isigmaBounds deg).1 * 2 ^ 26,
    (isigmaBounds deg).2 * 2 ^ 26, 0, 2 ^ 39⟩

theorem rectangle_ok (deg : Degree) :
    valid (rectangle deg) = true ∧ (p0B (rectangle deg)).valid = true ∧
      boxScale < 5 * (p0B (rectangle deg)).low := by
  cases deg <;> decide +kernel

private theorem center_strict (p : In) (hC : (toWindow p).Valid p.n)
    (hv : (p0B p).valid = true)
    (hl : boxScale < 5 * (p0B p).low) : 1 / 5 < (toWindow p).p0 := by
  have h : (boxScale : ℝ) < 5 * ((p0B p).low : ℝ) := by exact_mod_cast hl
  rw [← p0_val p hC]
  refine lt_of_lt_of_le ?_ ((p0B p).encloses hv).1
  rw [div_lt_div_iff₀ (by norm_num) boxScale_posR, one_mul, mul_comm _ (5 : ℝ)]
  exact h

/-- The directed-rounding checks for ε < 2⁻³⁶ and E < p₀ · 2⁻³⁶. -/
theorem likelihood_check (deg : Degree) :
    (posB (rectangle deg)).valid = true ∧
      (posB (rectangle deg)).high * 2 ^ 36 < boxScale ∧
      (lostB (rectangle deg) 84).valid = true ∧
      (lostB (rectangle deg) 84).high * 2 ^ 36 < (p0B (rectangle deg)).low := by
  cases deg <;> decide +kernel

private theorem scale_lt (a : Box) {b : ℕ} (ha : a.valid = true)
    (hb : a.high * 2 ^ 36 < b) : a.val * 2 ^ 36 < (b : ℝ) / boxScale := by
  have h : (a.high : ℝ) * 2 ^ 36 < b := by exact_mod_cast hb
  exact (mul_le_mul_of_nonneg_right (a.encloses ha).2 (by positivity : (0 : ℝ) ≤ 2 ^ 36)).trans_lt
    (by rw [div_mul_eq_mul_div]; exact (div_lt_div_iff_of_pos_right boxScale_posR).mpr h)

/-- The full rectangle of reciprocal standard deviations and absolute
offsets used in the likelihood and far-neighbor tests. -/
theorem rectangle_spec (deg : Degree) :
    let C := toWindow (rectangle deg)
    C.Valid (betaN deg) ∧ C.vl = ((isigmaBounds deg).1 : ℝ) / 2 ^ 64 ∧
      C.vh = ((isigmaBounds deg).2 : ℝ) / 2 ^ 64 ∧ C.dl = 0 ∧ C.dh = 1 / 2 := by
  obtain ⟨hC, evl, evh, edl, edh⟩ := valid_sound _ (rectangle_ok deg).1
  refine ⟨hC, ?_, ?_, ?_, ?_⟩
  · rw [evl]; simp only [rectangle]; push_cast; ring
  · rw [evh]; simp only [rectangle]; push_cast; ring
  · rw [edl]; norm_num [rectangle]
  · rw [edh]; norm_num [rectangle]

/-- The three tests for the active law on the full rectangle. -/
theorem rectangle_bounds (deg : Degree) :
    let C := toWindow (rectangle deg)
    1 / 5 < C.p0 ∧ C.pos * 2 ^ 36 < 1 ∧ lost 84 C * 2 ^ 36 < C.p0 := by
  obtain ⟨_, hp, hl⟩ := rectangle_ok deg
  have hC := (rectangle_spec deg).1
  obtain ⟨he, he', hE, hE'⟩ := likelihood_check deg
  refine ⟨center_strict (rectangle deg) hC hp hl, ?_, ?_⟩
  · have hx := scale_lt _ he he'
    rw [pos_val (rectangle deg) hC, div_self boxScale_posR.ne'] at hx
    exact hx
  · have hx := (scale_lt _ hE hE').trans_le ((p0B (rectangle deg)).encloses hp).1
    rw [lost_val (rectangle deg) 84 hC, p0_val (rectangle deg) hC] at hx
    exact hx

/-- The one full rectangle used for central and neighboring likelihoods,
independent of the subdivisions used to certify the active moment. -/
theorem covered (deg : Degree) {v d : ℝ}
    (hv1 : ((isigmaBounds deg).1 : ℝ) / 2 ^ 64 ≤ v)
    (hv2 : v ≤ ((isigmaBounds deg).2 : ℝ) / 2 ^ 64) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    ∃ C : Window, C.Valid (betaN deg) ∧ C.vl ≤ v ∧ v ≤ C.vh ∧ C.dl ≤ d ∧ d ≤ C.dh ∧
      1 / 5 < C.p0 ∧ C.pos * 2 ^ 36 < 1 ∧ lost 84 C * 2 ^ 36 < C.p0 := by
  obtain ⟨hC, evl, evh, edl, edh⟩ := rectangle_spec deg
  refine ⟨_, hC, ?_, ?_, ?_, ?_, rectangle_bounds deg⟩
  · rwa [evl]
  · rwa [evh]
  · rwa [edl]
  · rwa [edh]

/-- At a nonnegative offset, the conservation-of-mass estimate for the
84-bit grid gives the central likelihood bound 1 + E / p₀. -/
theorem center_ratio_nonneg {n : ℕ} {C : Window} {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
    (hC : C.Valid n) (hv : C.vl ≤ v ∧ v ≤ C.vh)
    (hd : C.dl ≤ c - m ∧ c - m ≤ C.dh) (hq : Distribution 84 c v m q) :
    C.p0 ≤ discreteGaussian c v m ∧
      q m / discreteGaussian c v m ≤ 1 + lost 84 C / C.p0 := by
  have hv0 := Window.v_pos hC hv
  have hmc : |((m : ℤ) : ℝ) - c| = c - m := by
    rw [abs_sub_comm, abs_of_nonneg (hC.dl0.trans hd.1)]
  have hp0 : C.p0 ≤ discreteGaussian c v m :=
    hC.p0.trans (Window.g_lower hC hv m C.dh (by rw [hmc]; exact hd.2))
  have hT0 : 0 ≤ 1 - ∑ z ∈ leafSupport m, discreteGaussian c v z :=
    sub_nonneg.mpr (sum_discreteGaussian_le_one (c := c) hv0.ne' _)
  have hg : ∑ z ∈ cells m, discreteGaussian c v z ≤ other C := by
    have ht := hT0
    rw [leafSupport_eq, Finset.sum_insert (m_notMem_cells m)] at ht
    unfold other
    linarith only [ht, hp0]
  obtain ⟨hlo, hhi⟩ := FullLeaf.center_error hC hv hd hq hg (Window.tail_le hC hv hd) hT0
  have hE : 0 ≤ lost 84 C := by linarith only [hlo, hhi]
  have hmul := mul_le_mul_of_nonneg_left hp0 (div_nonneg hE hC.p00.le)
  rw [div_mul_cancel₀ _ hC.p00.ne'] at hmul
  refine ⟨hp0, (div_le_iff₀ (hC.p00.trans_le hp0)).mpr ?_⟩
  rw [add_mul, one_mul]
  linarith only [hhi, hmul]

/-- Reflection covers the other side of the nearest integer. -/
theorem center_ratio {n : ℕ} {C : Window} {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
    (hC : C.Valid n) (hv : C.vl ≤ v ∧ v ≤ C.vh)
    (hd : C.dl ≤ |c - m| ∧ |c - m| ≤ C.dh) (hq : Distribution 84 c v m q) :
    C.p0 ≤ discreteGaussian c v m ∧
      q m / discreteGaussian c v m ≤ 1 + lost 84 C / C.p0 := by
  rcases le_total 0 (c - m) with h | h
  · rw [abs_of_nonneg h] at hd
    exact center_ratio_nonneg hC hv hd hq
  · rw [abs_of_nonpos h] at hd
    have hd' : C.dl ≤ -c - ((-m : ℤ) : ℝ) ∧ -c - ((-m : ℤ) : ℝ) ≤ C.dh := by
      push_cast; constructor <;> linarith only [hd.1, hd.2]
    simpa only [neg_neg, discreteGaussian_neg] using center_ratio_nonneg hC hv hd' hq.neg

/-- The two likelihood estimates on the full rectangle, with the same
threshold used by the executable checker. -/
theorem likelihood_bounds {n : ℕ} {C : Window} (hC : C.Valid n)
    (he : C.pos * 2 ^ 36 < 1) (hE : lost 84 C * 2 ^ 36 < C.p0) :
    1 + C.pos < rho ∧ 1 + lost 84 C / C.p0 < rho := by
  unfold rho
  refine ⟨add_lt_add_right ((lt_div_iff₀ (by norm_num)).mpr he) _,
    add_lt_add_right ((div_lt_div_iff₀ hC.p00 (by norm_num)).mpr ?_) _⟩
  simpa only [one_mul] using hE

/-- Uniform conditional moment, likelihood ratio and central mass at the
orders used in the full paper. -/
theorem active (deg : Degree) {c v : ℝ} {m : ℤ}
    (hv1 : ((isigmaBounds deg).1 : ℝ) / 2 ^ 64 ≤ v)
    (hv2 : v ≤ ((isigmaBounds deg).2 : ℝ) / 2 ^ 64)
    (hcm : |c - m| ≤ 1 / 2) {q : ℤ → ℝ} (hq : LeafDist c v m q) :
    likMoment (betaN deg : ℝ) q (discreteGaussian c v) <
        1 + ((betaN deg : ℝ) - 1) * 6 / 2 ^ 81 ∧
      (∀ z, q z ≤ rho * discreteGaussian c v z) ∧ 1 / 5 < discreteGaussian c v m := by
  obtain ⟨C, hC, hvl, hvh, hdl, hdh, hp, he, hE⟩ :=
    covered deg hv1 hv2 (abs_nonneg _) hcm
  have h84 := distribution84_iff.2 hq
  obtain ⟨hp0, hqm⟩ := center_ratio hC ⟨hvl, hvh⟩ ⟨hdl, hdh⟩ h84
  obtain ⟨hε, hcenter⟩ := likelihood_bounds hC he hE
  have v0 : 0 < v := lt_of_lt_of_le hC.vl0 hvl
  have hg : ∀ z, 0 < discreteGaussian c v z := discreteGaussian_pos v0.ne'
  refine ⟨active_moment deg hv1 hv2 hcm h84, ?_, hp.trans_le hp0⟩
  intro z
  by_cases hzm : z = m
  · subst z
    exact (div_le_iff₀ (hg m)).mp (hqm.trans hcenter.le)
  by_cases hzS : z ∈ leafSupport m
  · have hz : z ∈ cells m := Finset.mem_erase.2 ⟨hzm, hzS⟩
    exact (FullLeaf.ratio_range hC ⟨hvl, hvh⟩ h84 z hz).2.trans
      (mul_le_mul_of_nonneg_right hε.le (hg z).le)
  · rw [hq.support z hzS]; exact mul_nonneg (by unfold rho; positivity) (hg z).le

theorem betaN_le (deg : Degree) : betaN deg ≤ 3840 := by cases deg <;> decide

/-- Integer forms of the two power tests for h and B in check_shared.
Use 2³⁶ as the common denominator of ρ and ρ + 5M. -/
theorem power_checks (deg : Degree) :
    36 * (2 ^ 36 + 1) ^ (betaN deg - 1) < 37 * (2 ^ 36) ^ (betaN deg - 1) ∧
    60 * (betaN deg - 1) * (2 ^ 36) ^ betaN deg +
        2 * (2 ^ 36 + 1 + 2 ^ 16 * 110) ^ betaN deg * 2 ^ 81 <
      2 ^ 81 * (2 ^ 36) ^ betaN deg + 2 * (2 ^ 36 + 1) ^ betaN deg * 2 ^ 81 := by
  cases deg <;> decide +kernel

private theorem rho_ratio : rho = ((2 : ℝ) ^ 36 + 1) / 2 ^ 36 := by
  norm_num [rho]

/-- At most 36 boundary prefixes. This bound also counts ties on a zero
low cutoff. -/
theorem boundary (deg : Degree) :
    (36 / 2 ^ 20 : ℝ) * rho ^ (betaN deg - 1) < 37 / 2 ^ 20 := by
  rw [rho_ratio, div_pow, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (by positivity),
    ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  exact_mod_cast (power_checks deg).1

/-- The Appendix C.5 estimate at exactly 22 prefix units. -/
theorem exhausted22 (deg : Degree) :
    1 + ((betaN deg : ℝ) - 1) * 6 / 2 ^ 81 +
      ((rho + 5 * (22 / 2 ^ 20)) ^ betaN deg - rho ^ betaN deg) / 5 < 11 / 10 := by
  have hn : 1 ≤ betaN deg := (by decide : 1 ≤ 2).trans (betaN_two deg)
  have h : (60 : ℝ) * ((betaN deg - 1 : ℕ) : ℝ) * (2 ^ 36) ^ betaN deg +
        2 * (2 ^ 36 + 1 + 2 ^ 16 * 110) ^ betaN deg * 2 ^ 81 <
      2 ^ 81 * (2 ^ 36) ^ betaN deg + 2 * (2 ^ 36 + 1) ^ betaN deg * 2 ^ 81 := by
    exact_mod_cast (power_checks deg).2
  rw [Nat.cast_sub hn, Nat.cast_one] at h
  rw [show rho + 5 * (22 / 2 ^ 20) = ((2 : ℝ) ^ 36 + 1 + 2 ^ 16 * 110) / 2 ^ 36 by
    norm_num [rho], rho_ratio, div_pow, div_pow]
  field_simp
  linarith only [h]

/-- A sharper estimate from the per-offset sum implies the paper's
common allowance of 22 prefix units for mass moved to the center. -/
theorem moved : exhaustedMass ≤ 22 / 2 ^ 20 := by
  rw [DirectMoment.exhaustedMass_eq]
  refine DirectReserve.massR_le.trans ?_
  rw [DirectReserve.massNum_eq]
  norm_num

theorem exhausted (deg : Degree) :
    1 + ((betaN deg : ℝ) - 1) * 6 / 2 ^ 81 +
      ((rho + 5 * exhaustedMass) ^ betaN deg - rho ^ betaN deg) / 5 < 11 / 10 := by
  have h0 : 0 ≤ exhaustedMass := by
    rw [DirectMoment.exhaustedMass_eq]; exact DirectReserve.massR_nonneg
  have hu : rho + 5 * exhaustedMass ≤ rho + 5 * (22 / 2 ^ 20) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left moved (by norm_num))
  have hp := pow_le_pow_left₀ (by unfold rho; positivity) hu (betaN deg)
  refine lt_of_le_of_lt ?_ (exhausted22 deg)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub hp le_rfl) (by norm_num))

end FalconQ64.Cert.FullMomentShared
