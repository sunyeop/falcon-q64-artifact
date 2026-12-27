/-
Directed interval arithmetic for Appendix C.4. The box values are exactly
the real expressions in Window. In particular, ε_W is a real power of two,
enclosed by adjacent integers divided by the common box scale.
-/
import FalconQ64.Math.FullLeafWindow
import FalconQ64.Cert.DirectMoment

set_option autoImplicit false

namespace FalconQ64.Cert.FullMoment

open FalconQ64.Math.DirectLeafMoment (weightEps)
open FalconQ64.Math.FullLeaf (Window)
open FalconQ64.Cert.Online (Box boxScale)
open FalconQ64.Cert.Budget.BoxX (expNeg)
open DirectMoment (In one two half nat sq boxScale_posR
  add_val mul_val sub_val div_val frac_val expNeg_val piBox_val sqrt_val max0 lt_one_of)
open DirectMoment.Circ (vlB vhB dlB dhB hhB s2pi)

noncomputable section

theorem one_val : one.val = 1 := by rw [one, frac_val]; norm_num
theorem half_val : half.val = 1 / 2 := by rw [half, frac_val]; norm_num
theorem nat_val (k : ℕ) : (nat k).val = k := by rw [nat, frac_val, Nat.cast_one, div_one]
theorem sq_val (x : Box) : (sq x).val = x.val ^ 2 := by rw [DirectMoment.sq, mul_val]; ring
theorem quotient_val (x y : Box) : (Box.div x y).val = x.val / y.val := by
  rw [div_val, div_eq_mul_inv]

theorem two_val : two.val = 2 := by rw [two, frac_val]; norm_num

namespace Circuit

/-- Exact value of the weight tolerance, with both enclosure inequalities
checked by integer hundredth powers. -/
def epsilonB : Box where
  val := weightEps
  nonneg := by unfold weightEps; positivity
  low := 5406909838699773718807296029254923320952
  high := 5406909838699773718807296029254923320953
  valid := true
  encloses _ := by
    exact ⟨ExpPoly.le_two_rpow_of_nat _ boxScale 4801 (by decide) (by decide +kernel),
      Budget.two_rpow_le_of_nat _ boxScale 4801 (by decide) (by decide) (by decide +kernel)⟩

/-- Absolute difference, so the square is exact even at zero. -/
def distance (x y : Box) : Box := Box.add (Box.sub x y) (Box.sub y x)

theorem distance_sq (x y : Box) : (sq (distance x y)).val = (x.val - y.val) ^ 2 := by
  rw [sq_val, distance, add_val, sub_val, sub_val]
  rcases le_total x.val y.val with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h), zero_add]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), add_zero]

variable (p : In)
def toWindow : Window := ⟨(vlB p).val, (vhB p).val, (dlB p).val, (dhB p).val⟩

def thB : Box :=
  Box.div (Box.mul two (hhB p)) (Box.sub one (Box.mul (sq (hhB p)) (hhB p)))
def posB : Box := Box.add (thB p) (Box.mul (Box.add one (thB p)) epsilonB)
def lowB : Box := Box.div (vlB p) (Box.mul s2pi (Box.add one (thB p)))
def highB : Box := Box.div (vhB p) (Box.mul s2pi (Box.sub one (thB p)))
def loRate : Box := Box.mul (sq (vlB p)) half
def hiRate : Box := Box.mul (sq (vhB p)) half
def p0B : Box := Box.mul (lowB p) (expNeg (Box.mul (hiRate p) (sq (dhB p))))
def hiKB (b : Bool) (k : ℕ) : Box :=
  Box.mul (highB p) (expNeg (Box.mul (loRate p)
    (sq (if b then Box.add (nat k) (dlB p) else distance (nat k) (dhB p)))))
def loKB (b : Bool) (k : ℕ) : Box :=
  Box.mul (lowB p) (expNeg (Box.mul (hiRate p)
    (sq (if b then Box.add (nat k) (dhB p) else distance (nat k) (dlB p)))))
def tailRatioB : Box := expNeg (Box.mul (loRate p) (nat 38))
def tailB (b : Bool) : Box := Box.div (hiKB p b 19) (Box.sub one (tailRatioB p))

theorem s2pi_val : s2pi.val = Real.sqrt (2 * Real.pi) := by
  rw [s2pi, sqrt_val, mul_val, two_val, piBox_val]

theorem hh_val (h : 0 < (toWindow p).vh) : (hhB p).val = (toWindow p).hh := by
  change 0 < (vhB p).val at h
  rw [hhB, expNeg_val, quotient_val, mul_val, mul_val, two_val, piBox_val, sq_val,
    ← Real.exp_neg, Window.hh]
  change Real.exp _ = Real.exp (-(2 * Real.pi ^ 2 * (1 / (vhB p).val) ^ 2))
  congr 1
  field_simp

theorem th_val (h : 0 < (toWindow p).vh) : (thB p).val = (toWindow p).th := by
  have hh0 : 0 ≤ (toWindow p).hh := (Real.exp_pos _).le
  have hh1 : (toWindow p).hh ^ 3 < 1 := pow_lt_one₀ hh0 (Window.hh_lt_one h) (by decide)
  rw [thB, quotient_val, mul_val, two_val, sub_val, one_val, mul_val, sq_val, hh_val p h,
    ← pow_succ, max0 (sub_nonneg.mpr hh1.le)]
  rfl

private theorem pos_eq (h : 0 < (toWindow p).vh) : (posB p).val = (toWindow p).pos := by
  rw [posB, add_val, mul_val, add_val, one_val, th_val p h]
  rfl

private theorem low_eq (h : 0 < (toWindow p).vh) : (lowB p).val = (toWindow p).low := by
  rw [lowB, quotient_val, mul_val, s2pi_val, add_val, one_val, th_val p h]
  rfl

theorem loRate_val : (loRate p).val = (toWindow p).vl ^ 2 / 2 := by
  rw [loRate, mul_val, sq_val, half_val, mul_one_div]
  rfl

theorem hiRate_val : (hiRate p).val = (toWindow p).vh ^ 2 / 2 := by
  rw [hiRate, mul_val, sq_val, half_val, mul_one_div]
  rfl

private theorem p0_eq (h : 0 < (toWindow p).vh) : (p0B p).val = (toWindow p).p0 := by
  rw [p0B, mul_val, expNeg_val, mul_val, sq_val, low_eq p h, hiRate_val, ← Real.exp_neg]
  rfl

def valid : Bool :=
  decide (2 ≤ p.n) && decide (0 < p.vl) && decide (p.vl ≤ p.vh) &&
  decide (p.dl ≤ p.dh) && decide (2 * p.dh ≤ DirectMoment.DS) &&
  (thB p).valid && decide ((thB p).high < boxScale) &&
  (posB p).valid && decide ((posB p).high < boxScale) &&
  (p0B p).valid && decide ((p0B p).high < boxScale)

theorem valid_sound (h : valid p = true) :
    (toWindow p).Valid p.n ∧ (toWindow p).vl = (p.vl : ℝ) / 2 ^ 90 ∧
    (toWindow p).vh = (p.vh : ℝ) / 2 ^ 90 ∧ (toWindow p).dl = (p.dl : ℝ) / 2 ^ 40 ∧
    (toWindow p).dh = (p.dh : ℝ) / 2 ^ 40 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hvl⟩, hvlh⟩, hdlh⟩, hdh⟩, thv⟩, thh⟩, posv⟩, posh⟩, pv⟩, ph⟩ := h
  have evl : (toWindow p).vl = (p.vl : ℝ) / 2 ^ 90 := by norm_num [toWindow, vlB, frac_val, DirectMoment.VS]
  have evh : (toWindow p).vh = (p.vh : ℝ) / 2 ^ 90 := by norm_num [toWindow, vhB, frac_val, DirectMoment.VS]
  have edl : (toWindow p).dl = (p.dl : ℝ) / 2 ^ 40 := by norm_num [toWindow, dlB, frac_val, DirectMoment.DS]
  have edh : (toWindow p).dh = (p.dh : ℝ) / 2 ^ 40 := by norm_num [toWindow, dhB, frac_val, DirectMoment.DS]
  have vl0 : 0 < (toWindow p).vl := by rw [evl]; positivity
  have vlh : (toWindow p).vl ≤ (toWindow p).vh := by
    rw [evl, evh]; exact div_le_div_of_nonneg_right (by exact_mod_cast hvlh) (by positivity)
  have vh0 := vl0.trans_le vlh
  refine ⟨⟨hn, vl0, vlh, (dlB p).nonneg, ?_, ?_, ?_, ?_, ?_⟩, evl, evh, edl, edh⟩
  · rw [edl, edh]; exact div_le_div_of_nonneg_right (by exact_mod_cast hdlh) (by positivity)
  · rw [edh, div_le_iff₀ (by positivity)]
    have hi : (2 : ℝ) * p.dh ≤ 2 ^ 40 := by
      rw [DirectMoment.DS] at hdh
      exact_mod_cast hdh
    linarith only [hi]
  · rw [← th_val p vh0]; exact lt_one_of _ thv thh
  · rw [← pos_eq p vh0]; exact lt_one_of _ posv posh
  · rw [← p0_eq p vh0]; exact (lt_one_of _ pv ph).le


theorem pos_val (h : (toWindow p).Valid p.n) : (posB p).val = (toWindow p).pos :=
  pos_eq p (h.vl0.trans_le h.vlh)

theorem p0_val (h : (toWindow p).Valid p.n) : (p0B p).val = (toWindow p).p0 :=
  p0_eq p (h.vl0.trans_le h.vlh)

theorem high_val (h : (toWindow p).Valid p.n) : (highB p).val = (toWindow p).high := by
  rw [highB, quotient_val, mul_val, s2pi_val, sub_val, one_val, th_val p (h.vl0.trans_le h.vlh),
    max0 (sub_nonneg.mpr h.th1.le)]
  rfl

theorem hiK_val (b : Bool) (k : ℕ) (h : (toWindow p).Valid p.n) :
    (hiKB p b k).val = (toWindow p).hiK b k := by
  rw [hiKB, mul_val, high_val p h, expNeg_val, mul_val, loRate_val, ← Real.exp_neg, Window.hiK]
  cases b
  · simp only [Bool.false_eq_true, ite_false, distance_sq, nat_val, Window.nr, toWindow]
  · simp only [ite_true, sq_val, add_val, nat_val, Window.nr, toWindow, sub_neg_eq_add]

theorem loK_val (b : Bool) (k : ℕ) (h : (toWindow p).Valid p.n) :
    (loKB p b k).val = (toWindow p).loK b k := by
  rw [loKB, mul_val, low_eq p (h.vl0.trans_le h.vlh), expNeg_val, mul_val, hiRate_val,
    ← Real.exp_neg, Window.loK]
  cases b
  · simp only [Bool.false_eq_true, ite_false, distance_sq, nat_val, Window.fr, toWindow]
  · simp only [ite_true, sq_val, add_val, nat_val, Window.fr, toWindow, sub_neg_eq_add]

theorem tailRatio_val : (tailRatioB p).val = (toWindow p).ratio := by
  rw [tailRatioB, expNeg_val, mul_val, nat_val, Nat.cast_ofNat, loRate_val, ← Real.exp_neg]
  rfl

theorem tail_val (b : Bool) (h : (toWindow p).Valid p.n) :
    (tailB p b).val = (toWindow p).tail b := by
  rw [tailB, quotient_val, hiK_val p b 19 h, sub_val, one_val, tailRatio_val,
    max0 (sub_nonneg.mpr (Window.ratio_lt_one h.vl0).le)]
  rfl

end Circuit
end
end FalconQ64.Cert.FullMoment
