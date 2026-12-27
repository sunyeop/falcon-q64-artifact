/-
Five-place upward rounding in check80.py@b4413e1, check_expansion.
The dyadic boxes enclose the real budgets of Appendices A.3–5 and D.2–3.
-/
import FalconQ64.Math.FullExpansionRootBudget
import FalconQ64.Cert.BoxDisplay

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.RootDisplay
noncomputable section

open FalconQ64.Cert.Online
open FalconQ64.Cert.Online.Box (frac)
open FalconQ64.Cert.BoxDisplay (decimal decimal_sound)
open FalconQ64.Math.Spectrum (stages halfN qR gainCap dAMax etaA aMin aMax tErr tErr_nonneg fTwo)

local infixl:65 " +ᵇ " => Box.add
local infixl:65 " -ᵇ " => Box.sub
local infixl:70 " *ᵇ " => Box.mul
local infixl:70 " /ᵇ " => Box.div

/-! The order of operations follows check_expansion, including k = log₂(h)
for h = n/2. Only nonnegative expressions are subtracted in the circuit. -/

private def power (a : Box) : ℕ → Box
  | 0 => Box.one
  | i + 1 => power a i *ᵇ a

private def geometric (a : Box) : ℕ → Box
  | 0 => Box.zero
  | i + 1 => geometric a i +ᵇ power a i

private def k (n : ℕ) := Nat.log2 (n / 2)
private def qB := frac 12289 1
private def two := frac 2 1
private def da (n : ℕ) := two *ᵇ BoxCircuit.u *ᵇ frac (if n = 512 then 2696 else 8200) 1
private def eta (n : ℕ) := da n /ᵇ (qB /ᵇ BoxCircuit.top n)
private def mag (n : ℕ) := frac 127 1 *ᵇ frac n 1 *ᵇ Box.sqrt (qB *ᵇ BoxCircuit.top n)
private def rot := frac 708 1000 *ᵇ BoxCircuit.u
private def t (n : ℕ) := power (Box.one +ᵇ rot) (k n) -ᵇ Box.one
private def f2 (n : ℕ) :=
  Box.sqrt two *ᵇ BoxCircuit.u *ᵇ geometric (Box.sqrt two *ᵇ (Box.one +ᵇ rot)) (k n - 1)
private def eb (n : ℕ) := t n *ᵇ mag n +ᵇ Box.sqrt (frac (n / 2) 1) *ᵇ f2 n
private def xmax := two *ᵇ (Box.one +ᵇ two *ᵇ BoxCircuit.u)
private def lam := (two +ᵇ xmax) *ᵇ BoxCircuit.u
private def phi := BoxCircuit.u *ᵇ (xmax +ᵇ frac 1 2)

private def r (n : ℕ) :=
  ((Box.one +ᵇ lam) *ᵇ eb n +ᵇ (da n /ᵇ qB +ᵇ lam) *ᵇ mag n) /ᵇ
    (qB *ᵇ (Box.one -ᵇ eta n)) +ᵇ Box.sqrt two *ᵇ phi *ᵇ BoxCircuit.top n

private def dmax (n : ℕ) := eta n +ᵇ frac 7 1 *ᵇ frac (k n) 1 *ᵇ BoxCircuit.u
private def rel (n : ℕ) := dmax n /ᵇ (Box.one -ᵇ dmax n)
private def b (n : ℕ) :=
  frac (k n) 1 *ᵇ rel n +ᵇ frac 16 1 *ᵇ BoxCircuit.u *ᵇ BoxCircuit.s *ᵇ
    (frac (n / 2) 1 -ᵇ Box.one)

/-! Each box's real value is the existing bound, before outward rounding. -/

private theorem power_val (a : Box) (j : ℕ) : (power a j).val = a.val ^ j := by
  induction j with
  | zero => simp [power]
  | succ i ih => rw [power, Box.mul_val, ih, pow_succ]

private theorem geometric_val (a : Box) (j : ℕ) :
    (geometric a j).val = ∑ i ∈ Finset.range j, a.val ^ i := by
  induction j with
  | zero => simp [geometric]
  | succ i ih => rw [geometric, Box.add_val, ih, power_val, Finset.sum_range_succ]

private theorem div_val (x y : Box) : (x /ᵇ y).val = x.val / y.val := by
  rw [Box.div_val, div_eq_mul_inv]

private theorem unit_val : BoxCircuit.u.val = Spectrum.u := BoxCircuit.u_val
private theorem two_val : two.val = 2 := by simp [two]
private theorem q_val : qB.val = qR := by simp [qB, qR]
private theorem rot_val : rot.val = Spectrum.tau := by
  rw [rot, Box.mul_val, unit_val, Spectrum.tau]
  simp

variable {n : ℕ}

private theorem k_eq (hn : n = 512 ∨ n = 1024) : k n = stages n := by
  rw [stages, Nat.log2_def, ite_eq_left (by omega)]
  rfl

private theorem cap_val (hn : n = 512 ∨ n = 1024) :
    (BoxCircuit.top n).val = uTop (halfN n) :=
  BoxCircuit.top_val n (by omega)

private theorem da_val (n : ℕ) : (da n).val = dAMax n := by
  rw [da, Box.mul_val, Box.mul_val, two_val, unit_val, dAMax]
  unfold gainCap
  split <;> simp

private theorem eta_val (hn : n = 512 ∨ n = 1024) : (eta n).val = etaA n := by
  rw [eta, div_val, div_val, da_val, q_val, cap_val hn, etaA, aMin]

private theorem mag_val (hn : n = 512 ∨ n = 1024) : (mag n).val = Root.M n := by
  simp only [mag, Box.mul_val, Box.sqrt_val, cap_val hn, q_val, Root.M, aMax,
    Box.frac_val, Nat.cast_one, Nat.cast_ofNat, div_one]

private theorem t_val (hn : n = 512 ∨ n = 1024) : (t n).val = tErr (stages n) := by
  have hp : 1 ≤ (1 + Spectrum.tau) ^ stages n := sub_nonneg.mp (tErr_nonneg _)
  unfold t
  rw [Box.sub_val_of, power_val, Box.add_val, Box.one_val, rot_val, k_eq hn, tErr]
  rwa [power_val, Box.add_val, Box.one_val, rot_val, k_eq hn]

private theorem f2_val (hn : n = 512 ∨ n = 1024) : (f2 n).val = fTwo (stages n) := by
  simp only [f2, Box.mul_val, Box.sqrt_val, two_val, unit_val, geometric_val,
    Box.add_val, Box.one_val, rot_val, k_eq hn, fTwo]

private theorem eb_val (hn : n = 512 ∨ n = 1024) : (eb n).val = Root.E n := by
  simp only [eb, Box.add_val, Box.mul_val, t_val hn, mag_val hn, f2_val hn, Box.sqrt_val,
    Box.frac_val, Nat.cast_one, div_one, Root.E, halfN]

private theorem lam_val : lam.val = Root.lam := by
  simp only [lam, xmax, Box.mul_val, Box.add_val, Box.one_val, two_val, unit_val,
    Root.lam, Root.xmax]

private theorem phi_val : phi.val = Root.phi := by
  simp only [phi, xmax, Box.mul_val, Box.add_val, Box.one_val, two_val, unit_val, Box.frac_val,
    Nat.cast_one, Nat.cast_ofNat, Root.phi, Root.xmax]

private theorem r_val (hn : n = 512 ∨ n = 1024) : (r n).val = Root.R n := by
  have hη : (eta n).val ≤ Box.one.val := by
    rw [eta_val hn, Box.one_val]
    exact (sub_pos.mp (Root.margin hn)).le
  simp only [r, Box.add_val, Box.mul_val, div_val, Box.sub_val_of hη, Box.one_val, lam_val,
    eb_val hn, da_val, q_val, mag_val hn, eta_val hn, Box.sqrt_val, two_val, phi_val,
    cap_val hn, Root.R]

private theorem dmax_val (hn : n = 512 ∨ n = 1024) :
    (dmax n).val = Precision.etaStar n := by
  simp only [dmax, Box.add_val, Box.mul_val, eta_val hn, Box.frac_val, Nat.cast_ofNat,
    Nat.cast_one, div_one, unit_val, Precision.etaStar, k, Spectrum.u, uT]

private theorem rel_val (hn : n = 512 ∨ n = 1024) : (rel n).val = Precision.delta n := by
  have hd : (dmax n).val ≤ Box.one.val := by
    rw [dmax_val hn, Box.one_val]
    exact (Precision.eta_le hn).trans (by norm_num [uT])
  rw [rel, div_val, Box.sub_val_of hd, dmax_val hn, Box.one_val, Precision.delta]

private theorem b_val (hn : n = 512 ∨ n = 1024) : (b n).val = Root.B n := by
  have hh : Box.one.val ≤ (frac (n / 2) 1).val := by
    rw [Box.one_val, Box.frac_val, Nat.cast_one, div_one]
    exact_mod_cast (show 1 ≤ n / 2 by omega)
  have hs : BoxCircuit.s.val = sRatio := BoxCircuit.s_val
  simp only [b, Box.add_val, Box.mul_val, Box.sub_val_of hh, Box.frac_val, Box.one_val,
    Nat.cast_one, Nat.cast_ofNat, div_one, unit_val, hs, rel_val hn, k_eq hn, Root.B, halfN]

/-! Upper endpoints in units of one hundred-thousandth of a Q64 grid unit. -/

def relDigits (n : ℕ) : ℕ := if n = 512 then 12835285 else 50119103
def rootDigits (n : ℕ) : ℕ := if n = 512 then 7667994109 else 25001322478
def totalDigits (n : ℕ) : ℕ := if n = 512 then 8329207107 else 26571646151

private def test (n : ℕ) : Bool :=
  decimal (rel n) 64 (relDigits n) && decimal (r n) 64 (rootDigits n) &&
    decimal (r n +ᵇ b n) 64 (totalDigits n)

private theorem test_pass {n : ℕ} (hn : n = 512 ∨ n = 1024) : test n = true := by
  rcases hn with rfl | rfl <;> decide +kernel

private theorem checks (hn : n = 512 ∨ n = 1024) :
    (decimal (rel n) 64 (relDigits n) = true ∧ decimal (r n) 64 (rootDigits n) = true) ∧
      decimal (r n +ᵇ b n) 64 (totalDigits n) = true := by
  simpa only [test, Bool.and_eq_true] using test_pass hn

private theorem units {a : Box} {x : ℝ} {m : ℕ} (hv : a.val = x)
    (hd : decimal a 64 m = true) :
    ((m : ℝ) - 1) / 10^5 < x / Spectrum.u ∧ x / Spectrum.u < (m : ℝ) / 10^5 := by
  rw [show x / Spectrum.u = 2^64 * a.val by rw [hv, Spectrum.u]; ring]
  exact decimal_sound hd

/-- The ratio error in grid units, rounded up to 128.35285 or 501.19103. -/
theorem rel_units (hn : n = 512 ∨ n = 1024) :
    ((relDigits n : ℝ) - 1) / 10^5 < Precision.delta n / Spectrum.u ∧
    Precision.delta n / Spectrum.u < (relDigits n : ℝ) / 10^5 :=
  units (rel_val hn) (checks hn).1.1

/-- The weighted root bound in grid units, rounded up to 76679.94109 or 250013.22478. -/
theorem R_units (hn : n = 512 ∨ n = 1024) :
    ((rootDigits n : ℝ) - 1) / 10^5 < Root.R n / Spectrum.u ∧
    Root.R n / Spectrum.u < (rootDigits n : ℝ) / 10^5 :=
  units (r_val hn) (checks hn).1.2

/-- The full perturbation bound in grid units, rounded up to 83292.07107 or 265716.46151. -/
theorem total_units (hn : n = 512 ∨ n = 1024) :
    ((totalDigits n : ℝ) - 1) / 10^5 < (Root.R n + Root.B n) / Spectrum.u ∧
    (Root.R n + Root.B n) / Spectrum.u < (totalDigits n : ℝ) / 10^5 :=
  units (by rw [Box.add_val, r_val hn, b_val hn]) (checks hn).2

private theorem ceil_eq {x : ℝ} {m : ℕ}
    (hx : ((m : ℝ) - 1) / 10^5 < x ∧ x < (m : ℝ) / 10^5) :
    ⌈x * 10^5⌉ = (m : ℤ) := by
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  have hp : (0 : ℝ) < 10^5 := by positivity
  exact ⟨(div_lt_iff₀ hp).mp hx.1, ((lt_div_iff₀ hp).mp hx.2).le⟩

/-- Exact ceilings of the three analytical quantities displayed by check_expansion. -/
theorem upward (hn : n = 512 ∨ n = 1024) :
    ⌈Precision.delta n / Spectrum.u * 10^5⌉ = (relDigits n : ℤ) ∧
    ⌈Root.R n / Spectrum.u * 10^5⌉ = (rootDigits n : ℤ) ∧
    ⌈(Root.R n + Root.B n) / Spectrum.u * 10^5⌉ = (totalDigits n : ℤ) :=
  ⟨ceil_eq (rel_units hn), ceil_eq (R_units hn), ceil_eq (total_units hn)⟩

/-- Both strict inequalities in the whole-unit check preceding the display. -/
theorem total_budget (hn : n = 512 ∨ n = 1024) :
    ((if n = 512 then 83293 else 265717 : ℝ) - 1) * Spectrum.u < Root.R n + Root.B n ∧
    Root.R n + Root.B n < (if n = 512 then 83293 else 265717 : ℝ) * Spectrum.u := by
  have hu : 0 < Spectrum.u := by norm_num [Spectrum.u]
  rw [← lt_div_iff₀ hu, ← div_lt_iff₀ hu]
  obtain ⟨hl, hh⟩ := total_units hn
  exact ⟨lt_trans (by rcases hn with rfl | rfl <;> norm_num [totalDigits]) hl,
    lt_trans hh (by rcases hn with rfl | rfl <;> norm_num [totalDigits])⟩

end
end FalconQ64.Math.FullExpansion.RootDisplay
