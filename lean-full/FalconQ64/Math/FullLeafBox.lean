/-
Full paper, Appendix C.4. Charge the common relative error against
the actual total Gaussian mass of the neighbors. Charge each floor
against its clipped pivot and use conservation of mass at the center.
The Gaussian normalization, cell ranges and both infinite tails come
from FullLeaf.Window, with the Fourier ratio h³ and tail ratio exp(-38a).
-/
import FalconQ64.Math.FullLeafRemainder
import FalconQ64.Math.FullLeafWindow

set_option autoImplicit false

namespace FalconQ64.Math.FullLeaf

open DirectLeafMoment Finset

noncomputable section

def grid (bits : ℕ) : ℝ := 1 / 2 ^ bits

def other (C : Window) : ℝ := 1 - C.p0

def tails (C : Window) : ℝ := C.tail false + C.tail true

def lost (bits : ℕ) (C : Window) : ℝ :=
  C.pos * other C + 36 * grid bits + tails C

def cost (n bits : ℕ) (C : Window) (b : Bool) (k : ℕ) : ℝ :=
  increment n (grid bits) (1 - C.pos) (C.loK b k) (C.hiK b k)

def extras (n bits : ℕ) (C : Window) : ℝ :=
  (∑ k ∈ (Icc 1 18 : Finset ℕ), cost n bits C false k) +
  (∑ k ∈ (Icc 1 18 : Finset ℕ), cost n bits C true k)

def total (n bits : ℕ) (C : Window) : ℝ :=
  (other C * rem n (1 + C.pos) + extras n bits C) +
  (((n : ℝ) - 1) * tails C + C.p0 * rem n (1 + lost bits C / C.p0))

/-- The common-denominator expression for H in Appendix C.4. -/
theorem tails_eq (C : Window) :
    tails C = C.high * (Real.exp (-(C.vl ^ 2 / 2 * (19 - C.dh) ^ 2)) +
      Real.exp (-(C.vl ^ 2 / 2 * (19 + C.dl) ^ 2))) / (1 - Real.exp (-(C.vl ^ 2 / 2 * 38))) := by
  simp only [tails, Window.tail, Window.hiK, Window.nr, Window.ratio, Bool.false_eq_true,
    ite_false, ite_true, Nat.cast_ofNat, sub_neg_eq_add, ← add_div, mul_add]

theorem grid_nonneg (bits : ℕ) : 0 ≤ grid bits := by unfold grid; positivity

theorem lost_pos {n : ℕ} {C : Window} (hC : C.Valid n) (bits : ℕ) : 0 < lost bits C := by
  have ho : 0 ≤ other C := sub_nonneg.mpr hC.p01
  have ht : 0 < tails C := add_pos (hC.tail0 false) (hC.tail0 true)
  exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hC.pos0.le ho)
    (mul_nonneg (by norm_num) (grid_nonneg bits))) ht

theorem card_cells (m : ℤ) : (cells m).card = 36 := by
  have h : m ∈ leafSupport m := by simp [leafSupport]
  rw [cells, Finset.card_erase_of_mem h, leafSupport, Int.card_Icc]
  omega

/-- The exact centered likelihood sum over all integers. On the second
line only the sampler's support is finite. The reference law has its
full original mass, including everything outside those 37 integers. -/
theorem centered_sum {n bits : ℕ} {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
    (hn : 2 ≤ n) (hv : 0 < v) (hq : Distribution bits c v m q) :
    let g := discreteGaussian c v
    let M := ∑' z : ℤ, g z * rem n (q z / g z)
    likMoment (n : ℝ) q g - 1 = M ∧
      M = ∑ z ∈ leafSupport m, termF n (g z) (q z) +
        ((n : ℝ) - 1) * (1 - ∑ z ∈ leafSupport m, g z) := by
  let g := discreteGaussian c v
  let f (z : ℤ) := q z ^ n / g z ^ (n - 1) - n * q z
  have hf (z : ℤ) (hz : z ∉ leafSupport m) : f z = 0 := by
    simp [f, hq.support z hz, zero_pow (show n ≠ 0 by omega)]
  have hfs : Summable f := summable_of_ne_finset_zero (s := leafSupport m) hf
  have hgs : Summable g := discreteGaussian_summable hv.ne'
  have hg : ∀ z, 0 < g z := discreteGaussian_pos hv.ne'
  have hsq : ∑ z ∈ leafSupport m, q z = 1 := by
    rw [leafSupport_eq, Finset.sum_insert (m_notMem_cells m), hq.centre]
    ring
  have hterm (z : ℤ) : termF n (g z) (q z) = f z + ((n : ℝ) - 1) * g z := by
    unfold termF f
    ring
  have hsum : (∑' z : ℤ, g z * rem n (q z / g z)) = ∑ z ∈ leafSupport m, f z + ((n : ℝ) - 1) := by
    calc
      _ = ∑' z, (f z + ((n : ℝ) - 1) * g z) := by
        refine tsum_congr fun z => ?_
        rw [← hterm, termF_eq n (by omega) (hg z)]
        rfl
      _ = _ := by
        rw [hfs.tsum_add (hgs.mul_left _), tsum_mul_left, tsum_eq_sum (s := leafSupport m) hf,
          show (∑' z, g z) = 1 from discreteGaussian_tsum hv.ne', mul_one]
  dsimp only
  rw [hsum]
  constructor
  · rw [likMoment_eq_sum n (by omega) q g _ hq.support hq.nonneg hg]
    simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, hsq]
    ring
  · change (∑ z ∈ leafSupport m, f z) + ((n : ℝ) - 1) =
      ∑ z ∈ leafSupport m, termF n (g z) (q z) +
        ((n : ℝ) - 1) * (1 - ∑ z ∈ leafSupport m, g z)
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

section Point

variable {n bits : ℕ} {C : Window} {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
  (hC : C.Valid n) (hv : C.vl ≤ v ∧ v ≤ C.vh)
  (hd : C.dl ≤ c - m ∧ c - m ≤ C.dh) (hq : Distribution bits c v m q)

include hC hv hq

theorem ratio_range (z : ℤ) (hz : z ∈ cells m) :
    (1 - C.pos) * discreteGaussian c v z - grid bits ≤ q z ∧
      q z ≤ (1 + C.pos) * discreteGaussian c v z := by
  have hv0 := Window.v_pos hC hv
  have hg0 := (discreteGaussian_pos (c := c) hv0.ne' z).le

  have he0 : 0 ≤ weightEps := by unfold weightEps; positivity
  have hth0 := Window.th_nonneg hC hv
  have het : 0 ≤ C.th * weightEps := mul_nonneg hth0 he0
  obtain ⟨hlo, hhi⟩ := hq.approx z hz
  constructor
  · refine le_trans ?_ hlo
    apply sub_le_sub_right
    calc (1 - C.pos) * discreteGaussian c v z
        ≤ ((1 - weightEps) * (1 - C.th)) * discreteGaussian c v z :=
          mul_le_mul_of_nonneg_right (by unfold Window.pos; linarith only [het]) hg0
      _ = (1 - weightEps) * ((1 - C.th) * discreteGaussian c v z) := mul_assoc ..
      _ ≤ (1 - weightEps) * cellDensity c v z :=
          mul_le_mul_of_nonneg_left (Window.g_le_f hC hv z) (by linarith only [weightEps_le])
  · calc q z ≤ (1 + weightEps) * cellDensity c v z := hhi
      _ ≤ (1 + weightEps) * ((1 + C.th) * discreteGaussian c v z) :=
          mul_le_mul_of_nonneg_left (Window.f_le_g hC hv z) (by linarith only [he0])
      _ = (1 + C.pos) * discreteGaussian c v z := by unfold Window.pos; ring

include hd

theorem cell_term_le (b : Bool) (k : ℕ) (hk : k ∈ (Icc 1 18 : Finset ℕ)) :
    termF n (discreteGaussian c v (armZ m b k)) (q (armZ m b k)) -
      discreteGaussian c v (armZ m b k) * rem n (1 + C.pos) ≤ cost n bits C b k := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  have hz : armZ m b k ∈ cells m := by
    rw [mem_cells]
    cases b <;> simp only [armZ, Bool.false_eq_true, ite_false, ite_true] <;> omega
  obtain ⟨hl, hh⟩ := ratio_range hC hv hq _ hz
  obtain ⟨hd0, hd1, hd2⟩ := Window.arm_dist hC hv hd b k hk1
  have hlow := (hC.loK b k hk1 hk2).trans (Window.g_lower hC hv _ _ hd2)
  have hhigh := (Window.g_upper hC hv _ _ hd0 hd1).trans (hC.hiK b k hk1 hk2)
  have he := Window.pos_nonneg hC hv hd
  rw [sub_le_iff_le_add, add_comm]
  exact term_le hC.n2 he hC.pos1 (grid_nonneg _) (hC.loK0 b k hk1 hk2)
    hlow hhigh (hq.nonneg _) hl hh

theorem off_center (hg : ∑ z ∈ cells m, discreteGaussian c v z ≤ other C) :
    ∑ z ∈ cells m, termF n (discreteGaussian c v z) (q z) ≤
      other C * rem n (1 + C.pos) + extras n bits C := by
  have h : ∑ z ∈ cells m,
      (termF n (discreteGaussian c v z) (q z) - discreteGaussian c v z * rem n (1 + C.pos)) ≤
      extras n bits C := by
    rw [sum_cells, extras]
    exact add_le_add (Finset.sum_le_sum (cell_term_le hC hv hd hq false))
      (Finset.sum_le_sum (cell_term_le hC hv hd hq true))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  have hmul := mul_le_mul_of_nonneg_right hg (rem_nonneg hC.n2 (Window.pos_nonneg hC hv hd))
  linarith

/-- The total effect of the neighbors on the mass of the central point. -/
theorem center_error (hg : ∑ z ∈ cells m, discreteGaussian c v z ≤ other C)
    (hT : 1 - ∑ z ∈ leafSupport m, discreteGaussian c v z ≤ tails C)
    (hT0 : 0 ≤ 1 - ∑ z ∈ leafSupport m, discreteGaussian c v z) :
    discreteGaussian c v m - q m ≤ lost bits C ∧ q m - discreteGaussian c v m ≤ lost bits C := by
  set g := discreteGaussian c v with hgdef
  have he := Window.pos_nonneg hC hv hd
  have hgrid := grid_nonneg bits
  have hsum : ∑ z ∈ cells m, (C.pos * g z + grid bits) ≤
      C.pos * other C + 36 * grid bits := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_cells, nsmul_eq_mul,
      Nat.cast_ofNat]
    exact add_le_add (mul_le_mul_of_nonneg_left hg he) le_rfl
  have hplus : ∑ z ∈ cells m, (g z - q z) ≤ C.pos * other C + 36 * grid bits := by
    refine le_trans (Finset.sum_le_sum fun z hz => ?_) hsum
    linarith [(ratio_range hC hv hq z hz).1]
  have hminus : ∑ z ∈ cells m, (q z - g z) ≤ C.pos * other C + 36 * grid bits := by
    refine le_trans (Finset.sum_le_sum fun z hz => ?_) hsum
    linarith [(ratio_range hC hv hq z hz).2]
  rw [Finset.sum_sub_distrib] at hplus hminus
  rw [leafSupport_eq, Finset.sum_insert (m_notMem_cells m)] at hT hT0
  rw [hq.centre, lost]
  constructor <;> linarith

/-- The one-box theorem for a nonnegative center offset. The subtraction
of the Gaussian mass outside the 37 outputs contributes (n-1) times the
whole omitted mass. -/
theorem local_moment (hgap : lost bits C < C.p0) :
    ∑ z ∈ leafSupport m, q z ^ n / discreteGaussian c v z ^ (n - 1) ≤
      1 + total n bits C := by
  have v0 := Window.v_pos hC hv
  set g := discreteGaussian c v with hgdef
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hC.n2
  have hn' : (0 : ℝ) ≤ n - 1 := by linarith
  have hSg : ∑ z ∈ leafSupport m, g z = g m + ∑ z ∈ cells m, g z := by
    rw [leafSupport_eq, Finset.sum_insert (m_notMem_cells m)]
  have hT : 1 - ∑ z ∈ leafSupport m, g z ≤ tails C := Window.tail_le hC hv hd
  have hT0 : 0 ≤ 1 - ∑ z ∈ leafSupport m, g z :=
    sub_nonneg.2 (sum_discreteGaussian_le_one (c := c) v0.ne' _)
  have hmc : |((m : ℤ) : ℝ) - c| = c - m := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hd.1, hC.dl0])]
  have hp0 : C.p0 ≤ g m :=
    hC.p0.trans (Window.g_lower hC hv m C.dh (by rw [hmc]; exact hd.2))
  have hg : ∑ z ∈ cells m, g z ≤ other C :=
    by unfold other; linarith only [hT0, hSg, hp0]
  obtain ⟨hlo, hhi⟩ := center_error hC hv hd hq hg hT hT0
  have hE := (lost_pos hC bits).le
  have hm := center_le hC.n2 hC.p00 hp0 hE hgap hlo hhi
  have hcell := off_center hC hv hd hq hg
  obtain ⟨hcent, hsplit⟩ := centered_sum hC.n2 v0 hq
  rw [likMoment_eq_sum n (Nat.le_trans (by decide) hC.n2) q g _ hq.support hq.nonneg
    (discreteGaussian_pos v0.ne'), hsplit] at hcent
  have hF : ∑ z ∈ leafSupport m, termF n (g z) (q z) =
      termF n (g m) (q m) + ∑ z ∈ cells m, termF n (g z) (q z) := by
    rw [leafSupport_eq, Finset.sum_insert (m_notMem_cells m)]
  rw [hF] at hcent
  unfold total
  linarith only [hcent, hm, hcell, mul_le_mul_of_nonneg_left hT hn']

end Point

theorem box_moment {n bits : ℕ} {C : Window} {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
    (hC : C.Valid n) (hv : C.vl ≤ v ∧ v ≤ C.vh)
    (hd : C.dl ≤ |c - m| ∧ |c - m| ≤ C.dh) (hq : Distribution bits c v m q)
    (hgap : lost bits C < C.p0) :
    likMoment (n : ℝ) q (discreteGaussian c v) ≤ 1 + total n bits C := by
  have hn := hC.n2
  rw [likMoment_eq_sum n (by omega) q _ _ hq.support hq.nonneg
    (discreteGaussian_pos (Window.v_pos hC hv).ne')]
  rcases le_total 0 (c - m) with h | h
  · rw [abs_of_nonneg h] at hd
    exact local_moment hC hv hd hq hgap
  · rw [abs_of_nonpos h] at hd
    have hd' : C.dl ≤ -c - ((-m : ℤ) : ℝ) ∧ -c - ((-m : ℤ) : ℝ) ≤ C.dh := by
      push_cast; constructor <;> linarith [hd.1, hd.2]
    have e := sum_leafSupport_neg m (fun z => q z ^ n / discreteGaussian c v z ^ (n - 1))
    rw [← e]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
      (local_moment hC hv hd' hq.neg hgap)
    rw [← discreteGaussian_neg c v (-z), neg_neg]

end
end FalconQ64.Math.FullLeaf
