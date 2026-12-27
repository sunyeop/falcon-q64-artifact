/-
Error of the Q64 FFT and of the root
spectrum; admission of the root diagonal; range of the root words.

Section I follows Appendix A.3 of the full paper at `b4413e1`. In particular,
`gramWords_max_error` proves the strict bound on the maximum over slots.
The other estimates here also serve the original `preparation.tex` development.
 `u = 2^-64`, `k = log₂ n − 1`, `τ = 0.708u`, local complex error `√2 u`,
`t = (1+τ)^k − 1`, `f_∞ = √2u Σ_{i=0}^{k−2} (2+τ)^i`, `f_2 = √2u Σ_{i=0}^{k−2} (√2(1+τ))^i`,
`E_∞ = t√(nS_*) + √2 f_∞`, `E_2 = t√(NS_*) + √(2N) f_2`, `a_min = q/U_N`,
`c_* = 2·127² csc²(π/(2n))`, `B_2 = √(c_* S_* − q²)`, `E_B = t√n B_2 + f_∞`,
`E_{B,2} = √N (t B_2 + f_2)`, `r = E_∞/√a_min`, `η_n = 2r + r² + 2u/a_min`, `b_n^log`, `e_0`,
`J_root`; "16 < â < 2^24"; root components below 6781.5 / 19138.6 (hence below 2^15);
`e_0` and `J_root` (`e0Bound`, `JBound`) follow the Rust `evaluate`: Gram words
within `dAMax n = 2u · gainCap n` of `a_j` (`DiagClose`, `η_A = dAMax n/a_min`) and the Newton root division
with component error `5u |q′| + 3u` (`Math/NewtonRoot.lean`);
intermediate transforms below 2^13 (short) and 2^34 (cross).
Table `tab:prep-errors`: root component 2^-38.76 (n = 512), 2^-36.09 (n = 1024).
`U_h`, `H_h`: `online.tex` §`sec:online-multiplier`.
Python: `checks/kernels/math_transfer.py::strict_root`
(numbers), `checks/kernels/rounded_transfer.py::maximum_long_spectrum`,
`checks/kernels/transfer.py::spectral` (`U_N`, `H_N`); spot checks on keys and random inputs.
Rust: `strict_spectrum.rs` (through `Spec/Spectrum.lean`).

Key condition and Fourier evaluation are those of `Spec/KeyDomain.lean` and
`Math/KeyCondition.lean`: `KeyCond`, `eval`, `zeta`, `diag`, `negMul`, `adj`, `sqNorm`.

Two-decimal exponents: printed bounds are rounded in the looser
direction. Bounds that the paper does not print (η_n, b_n^log, J_root) carry the value of
`checks/kernels/math_transfer.py` rounded the same way.
-/
import FalconQ64.Spec.Spectrum
import FalconQ64.Cert.Twiddle
import FalconQ64.Spec.KeyDomain
import FalconQ64.Math.KeyCondition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import FalconQ64.Math.Reciprocal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import FalconQ64.Math.SpectralInvariant
import FalconQ64.Math.NewtonRoot
import FalconQ64.Math.TreeError
import FalconQ64.Cert.ExpPoly
import FalconQ64.Math.Gram
import FalconQ64.Math.SelfAdjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds

namespace FalconQ64.Math.Spectrum

open FalconQ64.Spec FalconQ64.Spec.Spectrum FalconQ64.Cert.Twiddle FalconQ64.Spec.KeyDomain

/-! ## Units, angles, roots -/

/-- `u = 2^-64`. -/
noncomputable def u : ℝ := 1 / 2 ^ 64

/-- `τ = 0.708 u`, the bound on the complex error of a stored twiddle. -/
noncomputable def tau : ℝ := 708 / 1000 * u

/-- Public angle of table row `i`. -/
noncomputable def theta (i : ℕ) : ℝ := Real.pi * twiddleNum i / 1024

/-- Exact rotation of table row `i`. -/
noncomputable def omega (i : ℕ) : ℂ := ⟨Real.cos (theta i), Real.sin (theta i)⟩

/-- Stored rotation `TWIDDLE64[i]` as a complex number. -/
noncomputable def omegaHat (T : Table126) (i : ℕ) : ℂ :=
  ⟨(tw64 T i 0 : ℝ) / 2 ^ 64, (tw64 T i 1 : ℝ) / 2 ^ 64⟩

/-- Multiplier of `first_rotation`: `t(1 + i)` with `t = TWIDDLE64[1][0]`. -/
noncomputable def omegaFirst (T : Table126) : ℂ :=
  ⟨(tw64 T 1 0 : ℝ) / 2 ^ 64, (tw64 T 1 0 : ℝ) / 2 ^ 64⟩

/-- The root of `X^(2L) + 1` attached to output `j` of a transform with `L` outputs:
`output[2j]` uses `ω_{L/2 + j}` and `output[2j+1]` uses `−ω_{L/2 + j}` (`join_layer`). -/
noncomputable def rootAt (L j : ℕ) : ℂ := (if j % 2 = 0 then 1 else -1) * omega (L / 2 + j / 2)

/-- A lane in Q64 units as a complex number. -/
noncomputable def toC (z : Lane) : ℂ := ⟨(z.1 : ℝ) / 2 ^ 64, (z.2 : ℝ) / 2 ^ 64⟩

/-- The sub-polynomial `Σ_{k < len} p(start + k·stride) z^k` evaluated at `z`. -/
noncomputable def lanePoly (p : ℕ → ℤ) (start stride len : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range len, (p (start + k * stride) : ℂ) * z ^ k

/-- A coefficient vector of `R_n` as the slice the code reads (zero outside `[0, n)`). -/
def extend {n : ℕ} (a : Poly n) : ℕ → ℤ := fun i => if h : i < n then a ⟨i, h⟩ else 0

/-! ## A. Twiddles (from the certificate) -/

/-- Rounding the Q126 floor to Q64 (ties up) is within half a Q64 unit of the real value
(Rust comment in `strict_spectrum.rs`). -/
theorem twiddle64_close (w : ℤ) (x : ℝ) (h1 : (w : ℝ) ≤ 2 ^ 126 * x)
    (h2 : 2 ^ 126 * x ≤ (w : ℝ) + 1) : |(twiddle64 w : ℝ) - 2 ^ 64 * x| ≤ 1 / 2 := by
  unfold twiddle64
  have hM : (0 : ℤ) < 2 ^ 62 := by positivity
  have e := Int.emod_add_mul_ediv (w + 2 ^ 61) (2 ^ 62)
  have r0 := Int.emod_nonneg (w + 2 ^ 61) hM.ne'
  have r1 := Int.emod_lt_of_pos (w + 2 ^ 61) hM
  set t := (w + 2 ^ 61) / 2 ^ 62
  set r := (w + 2 ^ 61) % 2 ^ 62
  have e' : (w : ℝ) + 2 ^ 61 = r + 2 ^ 62 * t := by exact_mod_cast e.symm
  have r0' : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have r1' : (r : ℝ) + 1 ≤ 2 ^ 62 := by exact_mod_cast r1
  have hx : (2 : ℝ) ^ 126 * x = 2 ^ 62 * (2 ^ 64 * x) := by ring
  rw [hx] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem tau_nonneg : 0 ≤ tau := by unfold tau u; positivity

/-- `|a| ≤ 1/2^65` and `|b| ≤ 1/2^65` give `‖⟨a, b⟩‖ ≤ τ`. -/
theorem norm_le_tau_of (z : ℂ) (ha : |z.re| ≤ 1 / 2 ^ 65) (hb : |z.im| ≤ 1 / 2 ^ 65) : ‖z‖ ≤ tau := by
  have h1 := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
  have h2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  apply (sq_le_sq₀ (norm_nonneg _) tau_nonneg).1
  rw [hz]
  unfold tau u
  nlinarith

/-- A stored coordinate is within `1/2^65` of the true one. -/
theorem coord_close (w : ℤ) (x : ℝ) (h1 : (w : ℝ) ≤ 2 ^ 126 * x) (h2 : 2 ^ 126 * x ≤ (w : ℝ) + 1) :
    |(twiddle64 w : ℝ) / 2 ^ 64 - x| ≤ 1 / 2 ^ 65 := by
  have h := twiddle64_close w x h1 h2
  have e : (twiddle64 w : ℝ) / 2 ^ 64 - x = ((twiddle64 w : ℝ) - 2 ^ 64 * x) / 2 ^ 64 := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
  calc _ ≤ 1 / 2 := h
    _ = 1 / 2 ^ 65 * 2 ^ 64 := by norm_num

/-- Each stored rotation has complex error at most `τ` (`√2/2 · u < τ`). -/
theorem omegaHat_close (T : Table126) (hT : TwiddleClose T) (i : ℕ) (h1 : 1 ≤ i) (h2 : i < 512) :
    ‖omegaHat T i - omega i‖ ≤ tau := by
  obtain ⟨c1, c2, s1, s2⟩ := hT i h1 h2
  apply norm_le_tau_of
  · have := coord_close (T i 0) _ c1 c2
    simpa [omegaHat, omega, theta, tw64] using this
  · have := coord_close (T i 1) _ s1 s2
    simpa [omegaHat, omega, theta, tw64] using this

theorem twiddleNum_one : twiddleNum 1 = 256 := by decide +kernel

theorem theta_one : theta 1 = Real.pi / 4 := by
  unfold theta; rw [twiddleNum_one]; push_cast; ring

/-- The multiplier of the first rotation has complex error at most `τ`. -/
theorem omegaFirst_close (T : Table126) (hT : TwiddleClose T) : ‖omegaFirst T - omega 1‖ ≤ tau := by
  obtain ⟨c1, c2, _, _⟩ := hT 1 le_rfl (by norm_num)
  have hc := coord_close (T 1 0) _ c1 c2
  have hcs : Real.cos (theta 1) = Real.sin (theta 1) := by
    rw [theta_one, Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply norm_le_tau_of
  · simpa [omegaFirst, omega, theta, tw64] using hc
  · have : Real.pi * (twiddleNum 1 : ℝ) / 1024 = theta 1 := rfl
    rw [this] at hc
    simp only [omegaFirst, omega, Complex.sub_im, tw64]
    rw [← hcs]; exact hc

/-- Stored words have magnitude at most one (used for the integer range bound). -/
theorem tw64_abs_le (T : Table126) (hT : TwiddleClose T) (i c : ℕ) (h1 : 1 ≤ i) (h2 : i < 512)
    (hc : c < 2) : |tw64 T i c| ≤ 2 ^ 64 := by
  obtain ⟨c1, c2, s1, s2⟩ := hT i h1 h2
  have key : ∀ (w : ℤ) (x : ℝ), (w : ℝ) ≤ 2 ^ 126 * x → 2 ^ 126 * x ≤ (w : ℝ) + 1 → |x| ≤ 1 →
      |twiddle64 w| ≤ 2 ^ 64 := by
    intro w x h1 h2 hx
    have h := twiddle64_close w x h1 h2
    have hx' := abs_le.1 hx
    have ha := abs_le.1 h
    rw [abs_le]
    constructor
    · by_contra hc
      rw [not_le] at hc
      have : (twiddle64 w : ℝ) + 1 ≤ -2 ^ 64 := by exact_mod_cast hc
      nlinarith
    · by_contra hc
      rw [not_le] at hc
      have : (2 : ℝ) ^ 64 + 1 ≤ (twiddle64 w : ℝ) := by exact_mod_cast hc
      nlinarith
  unfold tw64
  interval_cases c
  · exact key _ _ c1 c2 (Real.abs_cos_le_one _)
  · exact key _ _ s1 s2 (Real.abs_sin_le_one _)

/-! ## B. Meaning of the word operations -/

/-- The rounding bit of a remainder: `[r ≥ 2^63] = ⌊(r + 2^63)/2^64⌋` for `r < 2^64`. -/
theorem roundBit_eq (r : ℕ) (hr : r < 2 ^ 64) :
    ((InvSqrt.roundUp (decide (r > 2 ^ 63)) (decide (r = 2 ^ 63)) false).toNat : ℤ) =
      ((r : ℤ) + 2 ^ 63) / 2 ^ 64 := by
  unfold InvSqrt.roundUp
  rw [show (2 : ℕ) ^ 63 = 9223372036854775808 by norm_num,
    show (2 : ℤ) ^ 63 = 9223372036854775808 by norm_num,
    show (2 : ℤ) ^ 64 = 18446744073709551616 by norm_num]
  rw [show (2 : ℕ) ^ 64 = 18446744073709551616 by norm_num] at hr
  by_cases h1 : r > 9223372036854775808 <;> by_cases h2 : r = 9223372036854775808 <;>
    simp [h1, h2] <;> omega

/-- `mul_twiddle` is `R(value · twiddle / 2^64)`, `R(x) = ⌊x + 1/2⌋`. -/
theorem mulTwiddle_eq (value twiddle : ℤ) (h1 : -2 ^ 64 ≤ twiddle) (h2 : twiddle < 2 ^ 64) :
    mulTwiddle value twiddle = (value * twiddle + 2 ^ 63) / 2 ^ 64 := by
  unfold mulTwiddle
  dsimp only
  have hlow := asUnsigned_cast 64 twiddle
  have hvl := asUnsigned_cast 64 value
  set low := asUnsigned 64 twiddle
  set vl := asUnsigned 64 value
  have hPlt : vl * low % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hb := roundBit_eq (vl * low % 2 ^ 64) hPlt
  set s : ℤ := if twiddle < 0 then 1 else 0 with hs
  have hsv : (if twiddle < 0 then value else 0) = s * value := by rw [hs]; split_ifs <;> ring
  have e2 : twiddle = low - 2 ^ 64 * s := by
    rw [hs]
    have h64 : (2 : ℤ) ^ 64 = 18446744073709551616 := by norm_num
    rw [h64] at hlow h1 h2 ⊢
    split_ifs <;> omega
  have e1 : value = vl + 2 ^ 64 * (value / 2 ^ 64) := by
    rw [hvl]; exact (Int.emod_add_mul_ediv value (2 ^ 64)).symm
  have e3 : (vl : ℤ) * low = ((vl * low % 2 ^ 64 : ℕ) : ℤ) + 2 ^ 64 * ((vl * low / 2 ^ 64 : ℕ) : ℤ) := by
    have := Nat.mod_add_div (vl * low) (2 ^ 64)
    exact_mod_cast this.symm
  have key : value * twiddle + 2 ^ 63 = (((vl * low % 2 ^ 64 : ℕ) : ℤ) + 2 ^ 63) +
      2 ^ 64 * (((vl * low / 2 ^ 64 : ℕ) : ℤ) + value / 2 ^ 64 * low - s * value) := by
    linear_combination value * e2 + (low : ℤ) * e1 + e3
  unfold limbProduct
  rw [hsv, key, Int.add_mul_ediv_left _ _ (by norm_num), ← hb]
  ring

theorem emod_mul_emod' (a b n : ℤ) : (a % n * b) % n = (a * b) % n := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-! #### `round_root`: divisor, magnitude, digits -/

set_option maxHeartbeats 1000000

/-- The admitted divisor of `evaluate`: the Gram word itself, or `SAFE_DIAGONAL`. -/
theorem admitted_eq (gram : ℤ) (h1 : -2 ^ 127 ≤ gram) (h2 : gram < 2 ^ 127) :
    let invalid := decide (gram ≤ (diagonalMin : ℤ)) || decide (gram ≥ (diagonalMax : ℤ))
    let mask := mask128 invalid
    (asUnsigned 128 gram &&& (2 ^ 128 - 1 - mask)) ||| (safeDiagonal &&& mask) =
      if invalid then safeDiagonal else gram.toNat := by
  intro invalid mask
  have hs : safeDiagonal < 2 ^ 128 := by unfold safeDiagonal; norm_num
  by_cases hi : invalid = true
  · have hm : mask = 2 ^ 128 - 1 := by simp only [mask, mask128, hi, ↓reduceIte]
    rw [hm, ite_eq_left hi, Nat.sub_self, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hs]
    simp
  · have hm : mask = 0 := by simp only [mask, mask128, hi, Bool.false_eq_true, ↓reduceIte]
    rw [hm, ite_eq_right hi, Nat.sub_zero, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.and_zero, Nat.or_zero]
    simp only [invalid, Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hi
    have g0 : 0 ≤ gram := by
      have : (0 : ℤ) ≤ (diagonalMin : ℤ) := by positivity
      linarith [hi.1]
    unfold asUnsigned
    rw [Int.emod_eq_of_lt g0 (by linarith)]
    exact Nat.mod_eq_of_lt (by omega)

/-! ## C. Roots of the transform -/

/-- `cis1024 k = exp(iπk/1024)` as a pair. -/
noncomputable def cis1024 (k : ℕ) : ℂ := ⟨Real.cos (Real.pi * k / 1024), Real.sin (Real.pi * k / 1024)⟩

theorem omega_eq (i : ℕ) : omega i = cis1024 (twiddleNum i) := rfl

theorem cis1024_eq_exp (k : ℕ) : cis1024 k = Complex.exp (((Real.pi * k / 1024 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; rfl
  · rw [Complex.exp_ofReal_mul_I_im]; rfl

theorem cis1024_add (a b : ℕ) : cis1024 a * cis1024 b = cis1024 (a + b) := by
  apply Complex.ext
  · simp only [cis1024, Complex.mul_re]
    rw [show Real.pi * ((a + b : ℕ) : ℝ) / 1024 = Real.pi * a / 1024 + Real.pi * b / 1024 by push_cast; ring,
      Real.cos_add]
  · simp only [cis1024, Complex.mul_im]
    rw [show Real.pi * ((a + b : ℕ) : ℝ) / 1024 = Real.pi * a / 1024 + Real.pi * b / 1024 by push_cast; ring,
      Real.sin_add]; ring

theorem cis1024_pow (a n : ℕ) : cis1024 a ^ n = cis1024 (a * n) := by
  induction n with
  | zero => simp [cis1024, Complex.ext_iff]
  | succ n ih => rw [pow_succ, ih, cis1024_add, Nat.mul_succ]

theorem cis1024_mod (a : ℕ) : cis1024 a = cis1024 (a % 2048) := by
  have e : Real.pi * (a : ℝ) / 1024 = Real.pi * ((a % 2048 : ℕ) : ℝ) / 1024 + ((a / 2048 : ℕ) : ℝ) * (2 * Real.pi) := by
    have := Nat.mod_add_div a 2048
    have h : (a : ℝ) = ((a % 2048 : ℕ) : ℝ) + 2048 * ((a / 2048 : ℕ) : ℝ) := by exact_mod_cast this.symm
    rw [h]; ring
  apply Complex.ext
  · simp only [cis1024]; rw [e, Real.cos_add_nat_mul_two_pi]
  · simp only [cis1024]; rw [e, Real.sin_add_nat_mul_two_pi]

theorem cis1024_half (a : ℕ) : -cis1024 a = cis1024 (a + 1024) := by
  have e : Real.pi * ((a + 1024 : ℕ) : ℝ) / 1024 = Real.pi * a / 1024 + Real.pi := by push_cast; ring
  apply Complex.ext
  · simp only [cis1024, Complex.neg_re]; rw [e, Real.cos_add_pi]
  · simp only [cis1024, Complex.neg_im]; rw [e, Real.sin_add_pi]

theorem cis1024_conj (a : ℕ) (ha : a ≤ 2048) : (starRingEnd ℂ) (cis1024 a) = cis1024 (2048 - a) := by
  have e : Real.pi * ((2048 - a : ℕ) : ℝ) / 1024 = -(Real.pi * a / 1024) + 1 * (2 * Real.pi) := by
    rw [Nat.cast_sub ha]; push_cast; ring
  apply Complex.ext
  · simp only [cis1024, Complex.conj_re]
    rw [e, one_mul, Real.cos_add_two_pi, Real.cos_neg]
  · simp only [cis1024, Complex.conj_im]
    rw [e, one_mul, Real.sin_add_two_pi, Real.sin_neg]

/-- Kernel check of `ω_{2^e+j}² = root of output j at level 2^e`, as a statement on angles mod 2048. -/
def omegaSqOk : Bool :=
  (List.range 9).all fun e => e == 0 || (List.range (2 ^ e)).all fun j =>
    (2 * twiddleNum (2 ^ e + j)) % 2048 == (twiddleNum (2 ^ e / 2 + j / 2) + 1024 * (j % 2)) % 2048

theorem omegaSqOk_true : omegaSqOk = true := by decide +kernel

theorem rootAt_cis (L j : ℕ) : rootAt L j = cis1024 ((twiddleNum (L / 2 + j / 2) + 1024 * (j % 2)) % 2048) := by
  rw [← cis1024_mod]
  unfold rootAt
  rw [omega_eq]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [h]; simp
  · rw [h]; simp only [one_ne_zero, ite_false, Nat.mul_one, neg_mul, one_mul]; exact cis1024_half _

/-- Consistency of the table with the recursion: `ω_{L+j}² ` is the root of output `j` of
the half-size transform, for every level `L = 2, 4, …, 256` of `join_layer`. -/
theorem omega_sq (e j : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 8) (hj : j < 2 ^ e) :
    omega (2 ^ e + j) ^ 2 = rootAt (2 ^ e) j := by
  have h := omegaSqOk_true
  unfold omegaSqOk at h
  rw [List.all_eq_true] at h
  have h1 := h e (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h1
  rcases h1 with h0 | h1
  · omega
  have h2 := h1 j hj
  rw [omega_eq, cis1024_pow, rootAt_cis, ← h2, ← cis1024_mod]
  congr 1; ring

/-- The roots of the first rotation square to `i`. -/
theorem rootAt_two_sq (j : ℕ) (hj : j < 2) : rootAt 2 j ^ 2 = Complex.I := by
  rw [rootAt_cis, cis1024_pow]
  interval_cases j
  · rw [show (twiddleNum (2 / 2 + 0 / 2) + 1024 * (0 % 2)) % 2048 * 2 = 512 by decide +kernel]
    apply Complex.ext <;> simp [cis1024, show Real.pi * (512 : ℝ) / 1024 = Real.pi / 2 by ring]
  · rw [show (twiddleNum (2 / 2 + 1 / 2) + 1024 * (1 % 2)) % 2048 * 2 = 2560 by decide +kernel,
      cis1024_mod]
    norm_num
    apply Complex.ext <;> simp [cis1024, show Real.pi * (512 : ℝ) / 1024 = Real.pi / 2 by ring]

/-- Kernel check of `rootAt (n/2) j ^ n = −1` on angles. -/
def rootPowOk (n : ℕ) : Bool :=
  (List.range (n / 2)).all fun j =>
    ((twiddleNum (n / 2 / 2 + j / 2) + 1024 * (j % 2)) % 2048 * n) % 2048 == 1024

/-- Output `j` of the full transform is evaluated at a root of `X^n + 1`. -/
theorem rootAt_pow (n : ℕ) (hn : n = 512 ∨ n = 1024) (j : ℕ) (hj : j < n / 2) :
    rootAt (n / 2) j ^ n = -1 := by
  have hok : rootPowOk n = true := by rcases hn with rfl | rfl <;> decide +kernel
  unfold rootPowOk at hok
  rw [List.all_eq_true] at hok
  have h := hok j (List.mem_range.2 hj)
  simp only [beq_iff_eq] at h
  rw [rootAt_cis, cis1024_pow, cis1024_mod, h]
  apply Complex.ext <;> simp [cis1024, show Real.pi * (1024 : ℝ) / 1024 = Real.pi by ring]

/-- Angle index of output `j` of the full transform. -/
def aOf (n j : ℕ) : ℕ := (twiddleNum (n / 2 / 2 + j / 2) + 1024 * (j % 2)) % 2048

/-- Index `k` of the root `ζ_k` from an angle index `a` (`a = (2k+1)·1024/n` or its conjugate). -/
def kOfA (n a : ℕ) : ℕ := if a < 1024 then (a / (1024 / n) - 1) / 2 else ((2048 - a) / (1024 / n) - 1) / 2

def kOf (n j : ℕ) : ℕ := kOfA n (aOf n j)

/-- Inverse of `kOf` (bit reversal). -/
def jOfK (n k : ℕ) : ℕ :=
  if k % 2 = 0 then 2 * KeyDomain.bitRev (Nat.log2 (n / 2) - 1) (k / 2)
  else 2 * KeyDomain.bitRev (Nat.log2 (n / 2) - 1) ((n / 2 - 1 - k) / 2) + 1

def zetaOk (n : ℕ) : Bool := (List.range (n / 2)).all fun j =>
  decide (aOf n j % 1024 ≠ 0) && decide (kOf n j < n / 2) && decide (jOfK n (kOf n j) = j) &&
    decide (aOf n j < 1024 → aOf n j = (2 * kOf n j + 1) * (1024 / n)) &&
    decide (1024 < aOf n j → 2048 - aOf n j = (2 * kOf n j + 1) * (1024 / n)) &&
    decide (jOfK n j < n / 2) && decide (kOf n (jOfK n j) = j)

theorem zetaOk_512 : zetaOk 512 = true := by decide +kernel
theorem zetaOk_1024 : zetaOk 1024 = true := by decide +kernel

theorem zeta_facts (n : ℕ) (hn : n = 512 ∨ n = 1024) (j : ℕ) (hj : j < n / 2) :
    aOf n j % 1024 ≠ 0 ∧ kOf n j < n / 2 ∧ jOfK n (kOf n j) = j ∧
      (aOf n j < 1024 → aOf n j = (2 * kOf n j + 1) * (1024 / n)) ∧
      (1024 < aOf n j → 2048 - aOf n j = (2 * kOf n j + 1) * (1024 / n)) ∧
      jOfK n j < n / 2 ∧ kOf n (jOfK n j) = j := by
  have h : zetaOk n = true := by rcases hn with rfl | rfl; exact zetaOk_512; exact zetaOk_1024
  unfold zetaOk at h
  rw [List.all_eq_true] at h
  have := h j (List.mem_range.2 hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1.1.1.1, this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

theorem zeta_cis (n : ℕ) (hn : n = 512 ∨ n = 1024) (k : ℕ) :
    zeta n k = cis1024 ((2 * k + 1) * (1024 / n)) := by
  rw [cis1024_eq_exp]
  unfold zeta
  congr 3
  rcases hn with rfl | rfl <;> norm_num; ring

theorem rootAt_eq_aOf (n j : ℕ) : rootAt (n / 2) j = cis1024 (aOf n j) := rootAt_cis _ _

/-! ## D. FFT error -/

/-- Accumulated relative twiddle perturbation after `k` stages, `t = (1+τ)^k − 1`. -/
noncomputable def tErr (k : ℕ) : ℝ := (1 + tau) ^ k - 1

/-- Additive error in maximum norm after `k` stages (`k − 1` rounded stages). -/
noncomputable def fInf (k : ℕ) : ℝ :=
  Real.sqrt 2 * u * ∑ i ∈ Finset.range (k - 1), (2 + tau) ^ i

/-- Additive error in root-mean-square norm after `k` stages. -/
noncomputable def fTwo (k : ℕ) : ℝ :=
  Real.sqrt 2 * u * ∑ i ∈ Finset.range (k - 1), (Real.sqrt 2 * (1 + tau)) ^ i

/-! #### Stage error -/

theorem round_err (x : ℤ) : |(((x + 2 ^ 63) / 2 ^ 64 : ℤ) : ℝ) - (x : ℝ) / 2 ^ 64| ≤ 1 / 2 := by
  have hM : (0 : ℤ) < 2 ^ 64 := by positivity
  have e := Int.emod_add_mul_ediv (x + 2 ^ 63) (2 ^ 64)
  have r0 := Int.emod_nonneg (x + 2 ^ 63) hM.ne'
  have r1 := Int.emod_lt_of_pos (x + 2 ^ 63) hM
  set t := (x + 2 ^ 63) / 2 ^ 64
  set r := (x + 2 ^ 63) % 2 ^ 64
  have e' : (x : ℝ) + 2 ^ 63 = r + 2 ^ 64 * t := by exact_mod_cast e.symm
  have r0' : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have r1' : (r : ℝ) + 1 ≤ 2 ^ 64 := by exact_mod_cast r1
  have key : (t : ℝ) - (x : ℝ) / 2 ^ 64 = (2 ^ 63 - (r : ℝ)) / 2 ^ 64 := by
    rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]; linarith
  rw [key, abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

theorem norm_le_sqrt2 (z : ℂ) (c : ℝ) (hc : 0 ≤ c) (ha : |z.re| ≤ c) (hb : |z.im| ≤ c) :
    ‖z‖ ≤ Real.sqrt 2 * c := by
  have h1 := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
  have h2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [hz, mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

theorem norm_omega (i : ℕ) : ‖omega i‖ = 1 := by
  have h : ‖omega i‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [omega]
    nlinarith [Real.sin_sq_add_cos_sq (theta i)]
  have := norm_nonneg (omega i)
  nlinarith

theorem norm_omegaHat_le (T : Table126) (hT : TwiddleClose T) (i : ℕ) (h1 : 1 ≤ i) (h2 : i < 512) :
    ‖omegaHat T i‖ ≤ 1 + tau := by
  have := norm_sub_norm_le (omegaHat T i) (omega i)
  rw [norm_omega] at this
  linarith [omegaHat_close T hT i h1 h2]

theorem cos_pi1024_lt : Real.cos (Real.pi / 1024) < 1 - 1 / 2 ^ 19 := by
  have hx : 0 < Real.pi / 2048 := by positivity
  have hx2 : Real.pi / 2048 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hs := Real.mul_lt_sin hx hx2
  have hs' : 1 / 1024 < Real.sin (Real.pi / 2048) := by
    have : 2 / Real.pi * (Real.pi / 2048) = 1 / 1024 := by field_simp; ring
    linarith
  have hc : Real.cos (Real.pi / 1024) = 1 - 2 * Real.sin (Real.pi / 2048) ^ 2 := by
    rw [show Real.pi / 1024 = 2 * (Real.pi / 2048) by ring, Real.cos_two_mul, Real.cos_sq']; ring
  rw [hc]
  nlinarith

/-- Kernel facts on the angles: `1 ≤ m ≤ 1023`, `m ≠ 512`. -/
def angleOk : Bool := (List.range 511).all fun k =>
  let m := twiddleNum (k + 1)
  decide (1 ≤ m) && decide (m ≤ 1023) && decide (m ≠ 512)

theorem angleOk_true : angleOk = true := by decide +kernel

theorem twiddleNum_range (i : ℕ) (h1 : 1 ≤ i) (h2 : i < 512) :
    1 ≤ twiddleNum i ∧ twiddleNum i ≤ 1023 ∧ twiddleNum i ≠ 512 := by
  have h := angleOk_true
  unfold angleOk at h
  rw [List.all_eq_true] at h
  have := h (i - 1) (List.mem_range.2 (by omega))
  rw [show i - 1 + 1 = i by omega] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem trig_lt (i : ℕ) (h1 : 1 ≤ i) (h2 : i < 512) :
    Real.cos (theta i) < 1 - 1 / 2 ^ 19 ∧ Real.sin (theta i) < 1 - 1 / 2 ^ 19 := by
  obtain ⟨m1, m2, m3⟩ := twiddleNum_range i h1 h2
  have hm1 : (1 : ℝ) ≤ twiddleNum i := by exact_mod_cast m1
  have hm2 : (twiddleNum i : ℝ) ≤ 1023 := by exact_mod_cast m2
  have hp := Real.pi_pos
  constructor
  · apply lt_of_le_of_lt _ cos_pi1024_lt
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · unfold theta; rw [div_le_iff₀ (by norm_num)]; nlinarith
    · unfold theta; rw [div_le_div_iff_of_pos_right (by norm_num)]; nlinarith
  · apply lt_of_le_of_lt _ cos_pi1024_lt
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs]
    have e : Real.pi / 2 - theta i = Real.pi * (512 - (twiddleNum i : ℝ)) / 1024 := by unfold theta; ring
    rw [e]
    rcases lt_or_gt_of_ne m3 with h | h
    · have h' : (twiddleNum i : ℝ) ≤ 511 := by exact_mod_cast (show twiddleNum i ≤ 511 by omega)
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hp.le (by linarith)) (by norm_num))]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      · rw [div_le_iff₀ (by norm_num)]; nlinarith
      · rw [div_le_div_iff_of_pos_right (by norm_num)]; nlinarith
    · have h' : (513 : ℝ) ≤ twiddleNum i := by exact_mod_cast (show 513 ≤ twiddleNum i by omega)
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith))
        (by norm_num)), show -(Real.pi * (512 - (twiddleNum i : ℝ)) / 1024) =
          Real.pi * ((twiddleNum i : ℝ) - 512) / 1024 by ring]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      · rw [div_le_iff₀ (by norm_num)]; nlinarith
      · rw [div_le_div_iff_of_pos_right (by norm_num)]; nlinarith

/-- Stored words are below `2^64` (so `mulTwiddle_eq` applies). -/
theorem tw64_lt (T : Table126) (hT : TwiddleClose T) (i c : ℕ) (h1 : 1 ≤ i) (h2 : i < 512)
    (hc : c < 2) : tw64 T i c < 2 ^ 64 := by
  obtain ⟨c1, c2, s1, s2⟩ := hT i h1 h2
  obtain ⟨tc, ts⟩ := trig_lt i h1 h2
  have key : ∀ (w : ℤ) (x : ℝ), (w : ℝ) ≤ 2 ^ 126 * x → x < 1 - 1 / 2 ^ 19 → twiddle64 w < 2 ^ 64 := by
    intro w x hw hx
    have hw' : (w : ℝ) < 2 ^ 126 - 2 ^ 107 := by nlinarith
    have hw'' : w < 2 ^ 126 - 2 ^ 107 := by exact_mod_cast hw'
    unfold twiddle64
    rw [Int.ediv_lt_iff_lt_mul (by positivity)]
    linarith
  unfold tw64
  interval_cases c
  · exact key _ _ c1 (by simpa [theta] using tc)
  · exact key _ _ s1 (by simpa [theta] using ts)

theorem mulTwiddle_err (v t : ℤ) (h1 : -2 ^ 64 ≤ t) (h2 : t < 2 ^ 64) :
    |((mulTwiddle v t : ℤ) : ℝ) - (v : ℝ) * t / 2 ^ 64| ≤ 1 / 2 := by
  rw [mulTwiddle_eq v t h1 h2]
  have := round_err (v * t)
  push_cast at this ⊢
  exact this

/-- One butterfly against the exact product with the stored rotation. -/
theorem butterfly_err (T : Table126) (hT : TwiddleClose T) (idx : ℕ) (h1 : 1 ≤ idx) (h2 : idx < 512)
    (a b : Lane) :
    ‖toC (butterfly T idx a b).1 - (toC a + omegaHat T idx * toC b)‖ ≤ Real.sqrt 2 * u ∧
      ‖toC (butterfly T idx a b).2 - (toC a - omegaHat T idx * toC b)‖ ≤ Real.sqrt 2 * u := by
  have hc1 : -2 ^ 64 ≤ tw64 T idx 0 := (abs_le.1 (tw64_abs_le T hT idx 0 h1 h2 (by norm_num))).1
  have hs1 : -2 ^ 64 ≤ tw64 T idx 1 := (abs_le.1 (tw64_abs_le T hT idx 1 h1 h2 (by norm_num))).1
  have hc2 := tw64_lt T hT idx 0 h1 h2 (by norm_num)
  have hs2 := tw64_lt T hT idx 1 h1 h2 (by norm_num)
  set c := tw64 T idx 0
  set s := tw64 T idx 1
  have e1 := mulTwiddle_err b.1 c hc1 hc2
  have e2 := mulTwiddle_err b.2 s hs1 hs2
  have e3 := mulTwiddle_err b.1 s hs1 hs2
  have e4 := mulTwiddle_err b.2 c hc1 hc2
  set m1 := mulTwiddle b.1 c
  set m2 := mulTwiddle b.2 s
  set m3 := mulTwiddle b.1 s
  set m4 := mulTwiddle b.2 c
  have hu : u = 1 / 2 ^ 64 := rfl
  have hre : ∀ sg : ℝ, sg = 1 ∨ sg = -1 →
      |(sg * (((m1 - m2 : ℤ) : ℝ) / 2 ^ 64) - sg * (((c : ℝ) / 2 ^ 64) * ((b.1 : ℝ) / 2 ^ 64)
          - ((s : ℝ) / 2 ^ 64) * ((b.2 : ℝ) / 2 ^ 64)))| ≤ u ∧
      |(sg * (((m3 + m4 : ℤ) : ℝ) / 2 ^ 64) - sg * (((c : ℝ) / 2 ^ 64) * ((b.2 : ℝ) / 2 ^ 64)
          + ((s : ℝ) / 2 ^ 64) * ((b.1 : ℝ) / 2 ^ 64)))| ≤ u := by
    intro sg hsg
    rw [hu]
    have a1 := abs_le.1 e1
    have a2 := abs_le.1 e2
    have a3 := abs_le.1 e3
    have a4 := abs_le.1 e4
    push_cast
    rcases hsg with rfl | rfl
    · constructor <;> rw [abs_le] <;> constructor <;>
        (field_simp; field_simp at a1 a2 a3 a4; nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2])
    · constructor <;> rw [abs_le] <;> constructor <;>
        (field_simp; field_simp at a1 a2 a3 a4; nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2])
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  constructor
  · apply norm_le_sqrt2 _ _ hu0
    · have := (hre 1 (Or.inl rfl)).1
      simp only [butterfly, toC, omegaHat, Complex.sub_re, Complex.add_re, Complex.mul_re]
      push_cast at this ⊢
      convert this using 2; ring
    · have := (hre 1 (Or.inl rfl)).2
      simp only [butterfly, toC, omegaHat, Complex.sub_im, Complex.add_im, Complex.mul_im]
      push_cast at this ⊢
      convert this using 2; ring
  · apply norm_le_sqrt2 _ _ hu0
    · have := (hre (-1) (Or.inr rfl)).1
      simp only [butterfly, toC, omegaHat, Complex.sub_re, Complex.mul_re]
      push_cast at this ⊢
      convert this using 2; ring
    · have := (hre (-1) (Or.inr rfl)).2
      simp only [butterfly, toC, omegaHat, Complex.sub_im, Complex.mul_im]
      push_cast at this ⊢
      convert this using 2; ring

theorem flatMap_pair_length {α : Type} (f : ℕ → α × α) (n : ℕ) :
    ((List.range n).flatMap fun j => [(f j).1, (f j).2]).length = 2 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; ring

theorem flatMap_pair_get {α : Type} (f : ℕ → α × α) (n j : ℕ) (d : α) (hj : j < n) :
    ((List.range n).flatMap fun j => [(f j).1, (f j).2]).getD (2 * j) d = (f j).1 ∧
    ((List.range n).flatMap fun j => [(f j).1, (f j).2]).getD (2 * j + 1) d = (f j).2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · rw [List.getElem?_append_left (by rw [flatMap_pair_length]; omega),
        List.getElem?_append_left (by rw [flatMap_pair_length]; omega)]
      have := ih h
      simp only [List.getD_eq_getElem?_getD] at this
      exact this
    · subst h
      rw [List.getElem?_append_right (by rw [flatMap_pair_length]),
        List.getElem?_append_right (by rw [flatMap_pair_length]; omega), flatMap_pair_length]
      simp

theorem joinLayer_length (T : Table126) (scratch : List Lane) (h : ℕ) (hlen : scratch.length = 2 * h) :
    (joinLayer T scratch).length = 2 * h := by
  unfold joinLayer
  rw [hlen, show 2 * h / 2 = h by omega]
  exact flatMap_pair_length (fun j => butterfly T (h + j) (scratch.getD j (0, 0)) (scratch.getD (h + j) (0, 0))) h

theorem joinLayer_get (T : Table126) (scratch : List Lane) (h : ℕ) (hlen : scratch.length = 2 * h)
    (j : ℕ) (hj : j < h) :
    (joinLayer T scratch).getD (2 * j) (0, 0) =
        (butterfly T (h + j) (scratch.getD j (0, 0)) (scratch.getD (h + j) (0, 0))).1 ∧
      (joinLayer T scratch).getD (2 * j + 1) (0, 0) =
        (butterfly T (h + j) (scratch.getD j (0, 0)) (scratch.getD (h + j) (0, 0))).2 := by
  unfold joinLayer
  rw [hlen, show 2 * h / 2 = h by omega]
  exact flatMap_pair_get (fun j => butterfly T (h + j) (scratch.getD j (0, 0)) (scratch.getD (h + j) (0, 0)))
    h j (0, 0) hj

/-- One stage (`join_layer` at level `half = 2^e`): against the exact butterfly with the
STORED rotation, the error grows by the gain `2 + τ` in maximum norm and gains the local
rounding `√2 u` (preparation.tex §`sec:root-evaluation`). -/
theorem fft_q64_stage_error (T : Table126) (hT : TwiddleClose T) (e : ℕ) (he1 : 1 ≤ e)
    (he2 : e ≤ 8) (scratch : List Lane) (hlen : scratch.length = 2 * 2 ^ e) (E O : ℕ → ℂ)
    (err : ℝ) (hE : ∀ j < 2 ^ e, ‖toC (scratch.getD j (0, 0)) - E j‖ ≤ err)
    (hO : ∀ j < 2 ^ e, ‖toC (scratch.getD (2 ^ e + j) (0, 0)) - O j‖ ≤ err) :
    (joinLayer T scratch).length = 2 * 2 ^ e ∧
    ∀ j < 2 ^ e,
      ‖toC ((joinLayer T scratch).getD (2 * j) (0, 0)) - (E j + omegaHat T (2 ^ e + j) * O j)‖
          ≤ (2 + tau) * err + Real.sqrt 2 * u ∧
      ‖toC ((joinLayer T scratch).getD (2 * j + 1) (0, 0)) - (E j - omegaHat T (2 ^ e + j) * O j)‖
          ≤ (2 + tau) * err + Real.sqrt 2 * u := by
  have hh : 2 ^ e ≤ 256 := by
    calc 2 ^ e ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) he2
      _ = 256 := by norm_num
  have hpos : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
  refine ⟨joinLayer_length T scratch (2 ^ e) hlen, ?_⟩
  intro j hj
  obtain ⟨g1, g2⟩ := joinLayer_get T scratch (2 ^ e) hlen j hj
  have hi1 : 1 ≤ 2 ^ e + j := by omega
  have hi2 : 2 ^ e + j < 512 := by omega
  obtain ⟨b1, b2⟩ := butterfly_err T hT (2 ^ e + j) hi1 hi2 (scratch.getD j (0, 0)) (scratch.getD (2 ^ e + j) (0, 0))
  have hw := norm_omegaHat_le T hT (2 ^ e + j) hi1 hi2
  have hEj := hE j hj
  have hOj := hO j hj
  have herr : 0 ≤ err := le_trans (norm_nonneg _) hEj
  set a := toC (scratch.getD j (0, 0))
  set b := toC (scratch.getD (2 ^ e + j) (0, 0))
  set w := omegaHat T (2 ^ e + j)
  have key : ∀ (o : ℂ) (sg : ℂ), ‖sg‖ = 1 → ‖o - (a + sg * (w * b))‖ ≤ Real.sqrt 2 * u →
      ‖o - (E j + sg * (w * O j))‖ ≤ (2 + tau) * err + Real.sqrt 2 * u := by
    intro o sg hsg ho
    have e1 : o - (E j + sg * (w * O j)) = (o - (a + sg * (w * b))) + (a - E j) + sg * (w * (b - O j)) := by ring
    rw [e1]
    calc ‖(o - (a + sg * (w * b))) + (a - E j) + sg * (w * (b - O j))‖
        ≤ ‖o - (a + sg * (w * b))‖ + ‖a - E j‖ + ‖sg * (w * (b - O j))‖ := norm_add₃_le
      _ ≤ Real.sqrt 2 * u + err + (1 + tau) * err := by
          gcongr
          rw [norm_mul, norm_mul, hsg, one_mul]
          exact mul_le_mul hw hOj (norm_nonneg _) (by linarith [tau_nonneg])
      _ = (2 + tau) * err + Real.sqrt 2 * u := by ring
  constructor
  · rw [g1]
    have := key _ 1 (by simp) (by simpa using b1)
    simpa using this
  · rw [g2]
    have := key _ (-1) (by simp) (by
      have e2 : toC (butterfly T (2 ^ e + j) (scratch.getD j (0, 0)) (scratch.getD (2 ^ e + j) (0, 0))).2 -
          (a + -1 * (w * b)) = toC (butterfly T (2 ^ e + j) (scratch.getD j (0, 0))
            (scratch.getD (2 ^ e + j) (0, 0))).2 - (a - w * b) := by ring
      rw [e2]; exact b2)
    have e3 : E j + -1 * (w * O j) = E j - w * O j := by ring
    rw [e3] at this
    exact this

/-- Minkowski for two-component sums. -/
theorem sqrt_sum_add_le (s : Finset ℕ) (p q r t : ℕ → ℝ) :
    Real.sqrt (∑ j ∈ s, ((p j + r j) ^ 2 + (q j + t j) ^ 2)) ≤
      Real.sqrt (∑ j ∈ s, (p j ^ 2 + q j ^ 2)) + Real.sqrt (∑ j ∈ s, (r j ^ 2 + t j ^ 2)) := by
  set X := ∑ j ∈ s, (p j ^ 2 + q j ^ 2)
  set Y := ∑ j ∈ s, (r j ^ 2 + t j ^ 2)
  have hX : 0 ≤ X := Finset.sum_nonneg (fun j _ => by positivity)
  have hY : 0 ≤ Y := Finset.sum_nonneg (fun j _ => by positivity)
  set f := fun j => Real.sqrt (p j ^ 2 + q j ^ 2)
  set g := fun j => Real.sqrt (r j ^ 2 + t j ^ 2)
  have hpt : ∀ j, p j * r j + q j * t j ≤ f j * g j := by
    intro j
    have h1 : (p j * r j + q j * t j) ^ 2 ≤ (p j ^ 2 + q j ^ 2) * (r j ^ 2 + t j ^ 2) := by
      nlinarith [sq_nonneg (p j * t j - q j * r j)]
    calc p j * r j + q j * t j ≤ |p j * r j + q j * t j| := le_abs_self _
      _ ≤ Real.sqrt ((p j ^ 2 + q j ^ 2) * (r j ^ 2 + t j ^ 2)) := Real.abs_le_sqrt h1
      _ = f j * g j := Real.sqrt_mul (by positivity) _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hf2 : ∑ j ∈ s, f j ^ 2 = X := Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (by positivity))
  have hg2 : ∑ j ∈ s, g j ^ 2 = Y := Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (by positivity))
  rw [hf2, hg2] at hcs
  have hZ : ∑ j ∈ s, (p j * r j + q j * t j) ≤ Real.sqrt X * Real.sqrt Y := by
    calc ∑ j ∈ s, (p j * r j + q j * t j) ≤ ∑ j ∈ s, f j * g j := Finset.sum_le_sum (fun j _ => hpt j)
      _ ≤ |∑ j ∈ s, f j * g j| := le_abs_self _
      _ ≤ Real.sqrt (X * Y) := Real.abs_le_sqrt hcs
      _ = Real.sqrt X * Real.sqrt Y := Real.sqrt_mul hX _
  have hexp : ∑ j ∈ s, ((p j + r j) ^ 2 + (q j + t j) ^ 2) = X + 2 * ∑ j ∈ s, (p j * r j + q j * t j) + Y := by
    simp only [X, Y, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hexp, Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt hX
  have := Real.sq_sqrt hY
  nlinarith [Real.sqrt_nonneg X, Real.sqrt_nonneg Y]

theorem parallelogram (x y : ℂ) : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]; ring

/-- One stage, Euclidean form: gain `√2(1+τ)`, local rounding `2u√half` in Euclidean norm
(`√2 u` in root-mean-square norm). -/
theorem fft_q64_stage_error_l2 (T : Table126) (hT : TwiddleClose T) (e : ℕ) (he1 : 1 ≤ e)
    (he2 : e ≤ 8) (scratch : List Lane) (hlen : scratch.length = 2 * 2 ^ e) (E O : ℕ → ℂ) :
    Real.sqrt (∑ j ∈ Finset.range (2 ^ e),
        (‖toC ((joinLayer T scratch).getD (2 * j) (0, 0)) - (E j + omegaHat T (2 ^ e + j) * O j)‖ ^ 2 +
         ‖toC ((joinLayer T scratch).getD (2 * j + 1) (0, 0)) - (E j - omegaHat T (2 ^ e + j) * O j)‖ ^ 2))
      ≤ Real.sqrt 2 * (1 + tau) *
          Real.sqrt (∑ j ∈ Finset.range (2 ^ e),
            (‖toC (scratch.getD j (0, 0)) - E j‖ ^ 2 + ‖toC (scratch.getD (2 ^ e + j) (0, 0)) - O j‖ ^ 2))
        + 2 * u * Real.sqrt (2 ^ e) := by
  have hh : 2 ^ e ≤ 256 := by
    calc 2 ^ e ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) he2
      _ = 256 := by norm_num
  set H := 2 ^ e with hH
  have hpos : 2 ^ 1 ≤ H := Nat.pow_le_pow_right (by norm_num) he1
  set a := fun j => toC (scratch.getD j (0, 0))
  set b := fun j => toC (scratch.getD (H + j) (0, 0))
  set w := fun j => omegaHat T (H + j)
  set ρ0 := fun j => toC ((joinLayer T scratch).getD (2 * j) (0, 0)) - (a j + w j * b j)
  set ρ1 := fun j => toC ((joinLayer T scratch).getD (2 * j + 1) (0, 0)) - (a j - w j * b j)
  have hρ : ∀ j ∈ Finset.range H, ‖ρ0 j‖ ≤ Real.sqrt 2 * u ∧ ‖ρ1 j‖ ≤ Real.sqrt 2 * u := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨g1, g2⟩ := joinLayer_get T scratch H hlen j hj
    obtain ⟨b1, b2⟩ := butterfly_err T hT (H + j) (by omega) (by omega)
      (scratch.getD j (0, 0)) (scratch.getD (H + j) (0, 0))
    simp only [ρ0, ρ1, a, b, w]
    rw [g1, g2]; exact ⟨b1, b2⟩
  have hwn : ∀ j ∈ Finset.range H, ‖w j‖ ≤ 1 + tau := by
    intro j hj; rw [Finset.mem_range] at hj
    exact norm_omegaHat_le T hT (H + j) (by omega) (by omega)
  set x := fun j => a j - E j
  set y := fun j => w j * (b j - O j)
  have e0 : ∀ j, toC ((joinLayer T scratch).getD (2 * j) (0, 0)) - (E j + omegaHat T (H + j) * O j) =
      (x j + y j) + ρ0 j := by intro j; simp only [x, y, ρ0, w]; ring
  have e1 : ∀ j, toC ((joinLayer T scratch).getD (2 * j + 1) (0, 0)) - (E j - omegaHat T (H + j) * O j) =
      (x j - y j) + ρ1 j := by intro j; simp only [x, y, ρ1, w]; ring
  simp only [e0, e1]
  have step1 : Real.sqrt (∑ j ∈ Finset.range H, (‖x j + y j + ρ0 j‖ ^ 2 + ‖x j - y j + ρ1 j‖ ^ 2)) ≤
      Real.sqrt (∑ j ∈ Finset.range H, ((‖x j + y j‖ + ‖ρ0 j‖) ^ 2 + (‖x j - y j‖ + ‖ρ1 j‖) ^ 2)) := by
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum; intro j _
    have h1 := norm_add_le (x j + y j) (ρ0 j)
    have h2 := norm_add_le (x j - y j) (ρ1 j)
    have := norm_nonneg (x j + y j + ρ0 j)
    have := norm_nonneg (x j - y j + ρ1 j)
    nlinarith
  refine le_trans step1 (le_trans (sqrt_sum_add_le _ _ _ _ _) ?_)
  have hA : Real.sqrt (∑ j ∈ Finset.range H, (‖x j + y j‖ ^ 2 + ‖x j - y j‖ ^ 2)) ≤
      Real.sqrt 2 * (1 + tau) * Real.sqrt (∑ j ∈ Finset.range H,
        (‖toC (scratch.getD j (0, 0)) - E j‖ ^ 2 + ‖toC (scratch.getD (H + j) (0, 0)) - O j‖ ^ 2)) := by
    rw [show Real.sqrt 2 * (1 + tau) * Real.sqrt (∑ j ∈ Finset.range H,
        (‖toC (scratch.getD j (0, 0)) - E j‖ ^ 2 + ‖toC (scratch.getD (H + j) (0, 0)) - O j‖ ^ 2)) =
        Real.sqrt (2 * (1 + tau) ^ 2 * ∑ j ∈ Finset.range H,
        (‖toC (scratch.getD j (0, 0)) - E j‖ ^ 2 + ‖toC (scratch.getD (H + j) (0, 0)) - O j‖ ^ 2)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith [tau_nonneg])]]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    rw [parallelogram]
    have hy : ‖y j‖ ≤ (1 + tau) * ‖toC (scratch.getD (H + j) (0, 0)) - O j‖ := by
      simp only [y]; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hwn j hj) (norm_nonneg _)
    have hx : ‖x j‖ = ‖toC (scratch.getD j (0, 0)) - E j‖ := rfl
    have t0 := tau_nonneg
    have hy0 := norm_nonneg (y j)
    have hb0 := norm_nonneg (toC (scratch.getD (H + j) (0, 0)) - O j)
    have hx0 := norm_nonneg (x j)
    rw [hx] at hx0 ⊢
    have q1 : ‖y j‖ * ‖y j‖ ≤ ((1 + tau) * ‖toC (scratch.getD (H + j) (0, 0)) - O j‖) *
        ((1 + tau) * ‖toC (scratch.getD (H + j) (0, 0)) - O j‖) := mul_self_le_mul_self hy0 hy
    have q2 : ‖toC (scratch.getD j (0, 0)) - E j‖ ^ 2 ≤ (1 + tau) ^ 2 * ‖toC (scratch.getD j (0, 0)) - E j‖ ^ 2 := by
      have : (1 : ℝ) ≤ (1 + tau) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖toC (scratch.getD j (0, 0)) - E j‖]
    nlinarith
  have hB : Real.sqrt (∑ j ∈ Finset.range H, (‖ρ0 j‖ ^ 2 + ‖ρ1 j‖ ^ 2)) ≤ 2 * u * Real.sqrt H := by
    have : ∑ j ∈ Finset.range H, (‖ρ0 j‖ ^ 2 + ‖ρ1 j‖ ^ 2) ≤ ∑ j ∈ Finset.range H, (4 * u ^ 2) := by
      apply Finset.sum_le_sum; intro j hj
      obtain ⟨r0, r1⟩ := hρ j hj
      have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have := norm_nonneg (ρ0 j)
      have := norm_nonneg (ρ1 j)
      have hu0 : 0 ≤ u := by unfold u; positivity
      nlinarith [Real.sqrt_nonneg 2]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    calc Real.sqrt _ ≤ Real.sqrt (H * (4 * u ^ 2)) := Real.sqrt_le_sqrt this
      _ = 2 * u * Real.sqrt H := by
        rw [Real.sqrt_mul (by positivity), show (4 : ℝ) * u ^ 2 = (2 * u) ^ 2 by ring,
          Real.sqrt_sq (by unfold u; positivity)]; ring
  rw [hH] at hB
  push_cast at hB
  linarith

/-! #### The whole transform: levels, ideal recursion, errors -/

/-- Computed lanes at level `e` (`2^e` outputs); `fftTo d` is level `d + 3`. -/
def compLevel (T : Table126) (p : ℕ → ℤ) : ℕ → ℕ → ℕ → List Lane
  | 0, _, _ => []
  | 1, start, stride => fourCoeffs T p start stride
  | e + 2, start, stride =>
      joinLayer T (compLevel T p (e + 1) start (2 * stride) ++ compLevel T p (e + 1) (start + stride) (2 * stride))

/-- The transform with exact arithmetic and rotations `w` (first multiplier `w1`). -/
noncomputable def ideal (w : ℕ → ℂ) (w1 : ℂ) (p : ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ → ℂ
  | 0, _, _, _ => 0
  | 1, start, stride, j =>
      if j % 2 = 0 then (⟨p start, p (start + 2 * stride)⟩ : ℂ) + w1 * ⟨p (start + stride), p (start + 3 * stride)⟩
      else (⟨p start, p (start + 2 * stride)⟩ : ℂ) - w1 * ⟨p (start + stride), p (start + 3 * stride)⟩
  | e + 2, start, stride, j =>
      if j % 2 = 0 then
        ideal w w1 p (e + 1) start (2 * stride) (j / 2) +
          w (2 ^ (e + 1) + j / 2) * ideal w w1 p (e + 1) (start + stride) (2 * stride) (j / 2)
      else
        ideal w w1 p (e + 1) start (2 * stride) (j / 2) -
          w (2 ^ (e + 1) + j / 2) * ideal w w1 p (e + 1) (start + stride) (2 * stride) (j / 2)

/-- `Σ |p_k|` over the coefficients of a level-`e` sub-transform. -/
noncomputable def absSum (p : ℕ → ℤ) (e start stride : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ (e + 1)), |(p (start + k * stride) : ℝ)|

/-- `Σ p_k²` over the coefficients of a level-`e` sub-transform. -/
noncomputable def sqSum (p : ℕ → ℤ) (e start stride : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ (e + 1)), ((p (start + k * stride) : ℝ)) ^ 2

theorem sum_range_two_mul' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k = ∑ k ∈ Finset.range n, f (2 * k) + ∑ k ∈ Finset.range n, f (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

theorem split_index (f : ℕ → ℝ) (e start stride : ℕ) :
    ∑ k ∈ Finset.range (2 ^ (e + 2)), f (start + k * stride) =
      ∑ k ∈ Finset.range (2 ^ (e + 1)), f (start + k * (2 * stride)) +
        ∑ k ∈ Finset.range (2 ^ (e + 1)), f (start + stride + k * (2 * stride)) := by
  rw [show 2 ^ (e + 2) = 2 * 2 ^ (e + 1) by ring, sum_range_two_mul']
  congr 1
  · apply Finset.sum_congr rfl; intro k _; congr 1; ring
  · apply Finset.sum_congr rfl; intro k _; congr 1; ring

theorem absSum_split (p : ℕ → ℤ) (e start stride : ℕ) :
    absSum p (e + 1) start stride = absSum p e start (2 * stride) + absSum p e (start + stride) (2 * stride) :=
  split_index (fun i => |(p i : ℝ)|) e start stride

theorem sqSum_split (p : ℕ → ℤ) (e start stride : ℕ) :
    sqSum p (e + 1) start stride = sqSum p e start (2 * stride) + sqSum p e (start + stride) (2 * stride) :=
  split_index (fun i => ((p i : ℝ)) ^ 2) e start stride

theorem fftTo_eq_compLevel (T : Table126) (p : ℕ → ℤ) (d : ℕ) :
    ∀ start stride, fftTo T p d start stride = compLevel T p (d + 3) start stride := by
  induction d with
  | zero => intro start stride; rfl
  | succ d ih =>
    intro start stride
    show joinLayer T (fftTo T p d start (2 * stride) ++ fftTo T p d (start + stride) (2 * stride)) = _
    rw [ih, ih]; rfl

theorem compLevel_length (T : Table126) (p : ℕ → ℤ) (e : ℕ) (he : 1 ≤ e) :
    ∀ start stride, (compLevel T p e start stride).length = 2 ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    intro start stride
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; rfl
    · obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      show (joinLayer T _).length = _
      rw [joinLayer_length T _ (2 ^ (m + 1)) (by rw [List.length_append, ih (by omega), ih (by omega)]; ring)]
      ring

theorem tErr_succ (e : ℕ) : tErr (e + 1) = (1 + tau) * tErr e + tau := by unfold tErr; ring

theorem tErr_nonneg (e : ℕ) : 0 ≤ tErr e := by
  unfold tErr; have := tau_nonneg; have := one_le_pow₀ (show (1 : ℝ) ≤ 1 + tau by linarith) (n := e); linarith

theorem geom_succ (r : ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), r ^ i = r * ∑ i ∈ Finset.range m, r ^ i + 1 := by
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _; ring

theorem fInf_succ (e : ℕ) (he : 1 ≤ e) : fInf (e + 1) = (2 + tau) * fInf e + Real.sqrt 2 * u := by
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  unfold fInf
  rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, geom_succ]
  ring

theorem fTwo_succ (e : ℕ) (he : 1 ≤ e) : fTwo (e + 1) = Real.sqrt 2 * (1 + tau) * fTwo e + Real.sqrt 2 * u := by
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  unfold fTwo
  rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, geom_succ]
  ring

theorem fInf_one : fInf 1 = 0 := by simp [fInf]
theorem fTwo_one : fTwo 1 = 0 := by simp [fTwo]

theorem fTwo_nonneg (e : ℕ) : 0 ≤ fTwo e := by
  unfold fTwo; apply mul_nonneg (by unfold u; positivity)
  apply Finset.sum_nonneg; intro i _; have := tau_nonneg; positivity

theorem fInf_nonneg (e : ℕ) : 0 ≤ fInf e := by
  unfold fInf; apply mul_nonneg (by unfold u; positivity)
  apply Finset.sum_nonneg; intro i _; have := tau_nonneg; positivity

theorem shl64_eq (a : ℤ) (h : |a| < 2 ^ 63) : shl64 a = a * 2 ^ 64 := by
  unfold shl64
  have h1 := abs_lt.1 h
  apply asSigned128_eq
  · rw [Nat.cast_mul, asUnsigned_cast, Nat.cast_pow, Nat.cast_ofNat, emod_mul_emod']
  · nlinarith
  · nlinarith

/-- The first rotation is exact. -/
theorem comp_base (T : Table126) (p : ℕ → ℤ) (hp : ∀ i, |p i| < 2 ^ 63) (start stride j : ℕ) (hj : j < 2) :
    toC ((compLevel T p 1 start stride).getD j (0, 0)) = ideal (omegaHat T) (omegaFirst T) p 1 start stride j := by
  show toC ((fourCoeffs T p start stride).getD j (0, 0)) = _
  unfold fourCoeffs firstRotation
  rw [shl64_eq _ (hp _), shl64_eq _ (hp _)]
  interval_cases j
  · simp only [List.getD_cons_zero, ideal]
    apply Complex.ext <;> simp [toC, omegaFirst] <;> ring
  · simp only [List.getD_cons_succ, List.getD_cons_zero, ideal]
    apply Complex.ext <;> simp [toC, omegaFirst] <;> ring

theorem getD_append_left' (l1 l2 : List Lane) (j : ℕ) (hj : j < l1.length) :
    (l1 ++ l2).getD j (0, 0) = l1.getD j (0, 0) := by
  simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left hj]

theorem getD_append_right' (l1 l2 : List Lane) (j : ℕ) :
    (l1 ++ l2).getD (l1.length + j) (0, 0) = l2.getD j (0, 0) := by
  simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right (by omega)]; simp

/-- Additive error of the computed transform against the exact one with stored rotations. -/
theorem comp_err_max (T : Table126) (hT : TwiddleClose T) (p : ℕ → ℤ) (hp : ∀ i, |p i| < 2 ^ 63) (e : ℕ)
    (he1 : 1 ≤ e) (he2 : e ≤ 9) : ∀ start stride, ∀ j < 2 ^ e,
      ‖toC ((compLevel T p e start stride).getD j (0, 0)) -
        ideal (omegaHat T) (omegaFirst T) p e start stride j‖ ≤ fInf e := by
  induction e with
  | zero => omega
  | succ e ih =>
    intro start stride j hj
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; rw [comp_base T p hp start stride j hj, sub_self, norm_zero, fInf_one]
    · obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      set L1 := compLevel T p (m + 1) start (2 * stride)
      set L2 := compLevel T p (m + 1) (start + stride) (2 * stride)
      have hl1 : L1.length = 2 ^ (m + 1) := compLevel_length T p (m + 1) (by omega) _ _
      have hl2 : L2.length = 2 ^ (m + 1) := compLevel_length T p (m + 1) (by omega) _ _
      have hlen : (L1 ++ L2).length = 2 * 2 ^ (m + 1) := by rw [List.length_append, hl1, hl2]; ring
      obtain ⟨_, hst⟩ := fft_q64_stage_error T hT (m + 1) (by omega) (by omega) (L1 ++ L2) hlen
        (ideal (omegaHat T) (omegaFirst T) p (m + 1) start (2 * stride))
        (ideal (omegaHat T) (omegaFirst T) p (m + 1) (start + stride) (2 * stride)) (fInf (m + 1))
        (by intro i hi; rw [getD_append_left' _ _ _ (by omega)]; exact ih (by omega) (by omega) _ _ i hi)
        (by intro i hi; rw [← hl1, getD_append_right']; exact ih (by omega) (by omega) _ _ i hi)
      have hj2 : j / 2 < 2 ^ (m + 1) := by rw [pow_succ] at hj; omega
      obtain ⟨s0, s1⟩ := hst (j / 2) hj2
      rw [fInf_succ (m + 1) (by omega)]
      show ‖toC ((joinLayer T (L1 ++ L2)).getD j (0, 0)) - ideal (omegaHat T) (omegaFirst T) p (m + 2) start stride j‖ ≤ _
      rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
      · have hjj : j = 2 * (j / 2) := by omega
        simp only [ideal, hpar, ite_true]
        rw [hjj] at s0 ⊢
        rw [show 2 * (j / 2) / 2 = j / 2 by omega] at *
        convert s0 using 4
      · have hjj : j = 2 * (j / 2) + 1 := by omega
        simp only [ideal, hpar, one_ne_zero, ite_false]
        rw [hjj] at s1 ⊢
        rw [show (2 * (j / 2) + 1) / 2 = j / 2 by omega] at *
        convert s1 using 4

/-- Even/odd split of a sub-polynomial. -/
theorem lanePoly_split (p : ℕ → ℤ) (start stride n : ℕ) (z : ℂ) :
    lanePoly p start stride (2 * n) z =
      lanePoly p start (2 * stride) n (z ^ 2) + z * lanePoly p (start + stride) (2 * stride) n (z ^ 2) := by
  unfold lanePoly
  rw [sum_range_two_mul', Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro k _
    rw [show start + 2 * k * stride = start + k * (2 * stride) by ring, ← pow_mul]
  · apply Finset.sum_congr rfl; intro k _
    rw [show start + (2 * k + 1) * stride = start + stride + k * (2 * stride) by ring, pow_succ, ← pow_mul]
    ring

theorem rootAt_eq (L j : ℕ) : rootAt L j = (if j % 2 = 0 then 1 else -1) * omega (L / 2 + j / 2) := rfl

/-- The exact recursion evaluates the sub-polynomial at the attached roots. -/
theorem ideal_exact (p : ℕ → ℤ) (e : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 9) :
    ∀ start stride, ∀ j < 2 ^ e,
      ideal omega (omega 1) p e start stride j = lanePoly p start stride (2 ^ (e + 1)) (rootAt (2 ^ e) j) := by
  induction e with
  | zero => omega
  | succ e ih =>
    intro start stride j hj
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0
      have hz2 := rootAt_two_sq j hj
      have hz : rootAt 2 j = (if j % 2 = 0 then 1 else -1) * omega 1 := by
        rw [rootAt_eq]; congr 2; omega
      unfold lanePoly
      simp only [show 2 ^ (0 + 1 + 1) = 4 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [show (2 : ℕ) ^ (0 + 1) = 2 by norm_num]
      have h3 : rootAt 2 j ^ 3 = Complex.I * rootAt 2 j := by rw [pow_succ, hz2]
      rw [h3, hz2]
      simp only [ideal]
      rw [hz]
      split_ifs <;> apply Complex.ext <;> simp <;> ring
    · obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      have hj2 : j / 2 < 2 ^ (m + 1) := by rw [pow_succ] at hj; omega
      have hsq : rootAt (2 ^ (m + 2)) j ^ 2 = rootAt (2 ^ (m + 1)) (j / 2) := by
        rw [rootAt_eq, mul_pow, show 2 ^ (m + 2) / 2 = 2 ^ (m + 1) by rw [pow_succ]; omega,
          omega_sq (m + 1) (j / 2) (by omega) (by omega) hj2]
        split_ifs <;> simp
      rw [show 2 ^ (m + 2 + 1) = 2 * 2 ^ (m + 2) by ring, lanePoly_split, hsq,
        ← ih (by omega) (by omega) _ _ _ hj2, ← ih (by omega) (by omega) _ _ _ hj2]
      rw [rootAt_eq, show 2 ^ (m + 2) / 2 = 2 ^ (m + 1) by rw [pow_succ]; omega]
      simp only [ideal]
      split_ifs <;> ring

/-- Bound on the exact transform by the `ℓ¹` norm of its coefficients. -/
theorem ideal_norm_le (p : ℕ → ℤ) (e : ℕ) (he1 : 1 ≤ e) :
    ∀ start stride j, ‖ideal omega (omega 1) p e start stride j‖ ≤ absSum p e start stride := by
  induction e with
  | zero => omega
  | succ e ih =>
    intro start stride j
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0
      have hB : ∀ x y : ℤ, ‖(⟨x, y⟩ : ℂ)‖ ≤ |(x : ℝ)| + |(y : ℝ)| := fun x y =>
        Complex.norm_le_abs_re_add_abs_im _
      unfold absSum
      simp only [show 2 ^ (0 + 1 + 1) = 4 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        ideal]
      have h1 := hB (p start) (p (start + 2 * stride))
      have h2 := hB (p (start + stride)) (p (start + 3 * stride))
      have hw := norm_omega 1
      simp only [Nat.zero_mul, add_zero, one_mul] at *
      rw [show start + 2 * stride = start + 2 * stride by rfl] at h1
      split_ifs
      · calc _ ≤ ‖(⟨p start, p (start + 2 * stride)⟩ : ℂ)‖ + ‖omega 1 * ⟨p (start + stride), p (start + 3 * stride)⟩‖ :=
              norm_add_le _ _
          _ ≤ _ := by rw [norm_mul, hw, one_mul]; linarith
      · calc _ ≤ ‖(⟨p start, p (start + 2 * stride)⟩ : ℂ)‖ + ‖omega 1 * ⟨p (start + stride), p (start + 3 * stride)⟩‖ :=
              norm_sub_le _ _
          _ ≤ _ := by rw [norm_mul, hw, one_mul]; linarith
    · obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      rw [absSum_split]
      have hE := ih (by omega) start (2 * stride) (j / 2)
      have hO := ih (by omega) (start + stride) (2 * stride) (j / 2)
      have hw := norm_omega (2 ^ (m + 1) + j / 2)
      simp only [ideal]
      split_ifs
      · calc _ ≤ _ := norm_add_le _ _
          _ ≤ _ := by rw [norm_mul, hw, one_mul]; linarith
      · calc _ ≤ _ := norm_sub_le _ _
          _ ≤ _ := by rw [norm_mul, hw, one_mul]; linarith

/-- Relative perturbation by the stored rotations. -/
theorem ideal_perturb (T : Table126) (hT : TwiddleClose T) (p : ℕ → ℤ) (e : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 9) :
    ∀ start stride, ∀ j < 2 ^ e,
      ‖ideal (omegaHat T) (omegaFirst T) p e start stride j - ideal omega (omega 1) p e start stride j‖ ≤
        tErr e * absSum p e start stride := by
  induction e with
  | zero => omega
  | succ e ih =>
    intro start stride j hj
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0
      have hc := omegaFirst_close T hT
      set B : ℂ := ⟨p (start + stride), p (start + 3 * stride)⟩
      have hB : ‖B‖ ≤ |(p (start + stride) : ℝ)| + |(p (start + 3 * stride) : ℝ)| :=
        Complex.norm_le_abs_re_add_abs_im _
      have hdiff : ‖ideal (omegaHat T) (omegaFirst T) p 1 start stride j - ideal omega (omega 1) p 1 start stride j‖
          = ‖(omegaFirst T - omega 1) * B‖ := by
        simp only [ideal]
        split_ifs
        · congr 1; ring
        · rw [← norm_neg]; congr 1; ring
      rw [hdiff, norm_mul]
      have ht : tErr 1 = tau := by unfold tErr; ring
      rw [ht]
      unfold absSum
      simp only [show 2 ^ (0 + 1 + 1) = 4 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [Nat.zero_mul, add_zero, one_mul] at *
      have := tau_nonneg
      have a0 := abs_nonneg (p start : ℝ)
      have a2 := abs_nonneg (p (start + 2 * stride) : ℝ)
      calc ‖omegaFirst T - omega 1‖ * ‖B‖ ≤ tau * (|(p (start + stride) : ℝ)| + |(p (start + 3 * stride) : ℝ)|) :=
            mul_le_mul hc hB (norm_nonneg _) this
        _ ≤ _ := by nlinarith
    · obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      have hj2 : j / 2 < 2 ^ (m + 1) := by rw [pow_succ] at hj; omega
      have hidx1 : 1 ≤ 2 ^ (m + 1) + j / 2 := by have := Nat.one_le_two_pow (n := m + 1); omega
      have hidx2 : 2 ^ (m + 1) + j / 2 < 512 := by
        have : 2 ^ (m + 1) ≤ 256 := by
          calc 2 ^ (m + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 256 := by norm_num
        omega
      set w := omegaHat T (2 ^ (m + 1) + j / 2)
      set w0 := omega (2 ^ (m + 1) + j / 2)
      set YE := ideal (omegaHat T) (omegaFirst T) p (m + 1) start (2 * stride) (j / 2)
      set XE := ideal omega (omega 1) p (m + 1) start (2 * stride) (j / 2)
      set YO := ideal (omegaHat T) (omegaFirst T) p (m + 1) (start + stride) (2 * stride) (j / 2)
      set XO := ideal omega (omega 1) p (m + 1) (start + stride) (2 * stride) (j / 2)
      have hE := ih (by omega) (by omega) start (2 * stride) (j / 2) hj2
      have hO := ih (by omega) (by omega) (start + stride) (2 * stride) (j / 2) hj2
      have hXO := ideal_norm_le p (m + 1) (by omega) (start + stride) (2 * stride) (j / 2)
      have hw := norm_omegaHat_le T hT _ hidx1 hidx2
      have hwc := omegaHat_close T hT _ hidx1 hidx2
      have key : ‖w * YO - w0 * XO‖ ≤ (1 + tau) * ‖YO - XO‖ + tau * ‖XO‖ := by
        rw [show w * YO - w0 * XO = w * (YO - XO) + (w - w0) * XO by ring]
        calc _ ≤ ‖w * (YO - XO)‖ + ‖(w - w0) * XO‖ := norm_add_le _ _
          _ ≤ _ := by
            rw [norm_mul, norm_mul]
            gcongr
      have hdiff : ‖ideal (omegaHat T) (omegaFirst T) p (m + 2) start stride j - ideal omega (omega 1) p (m + 2) start stride j‖
          ≤ ‖YE - XE‖ + ‖w * YO - w0 * XO‖ := by
        simp only [ideal]
        split_ifs
        · rw [show YE + w * YO - (XE + w0 * XO) = (YE - XE) + (w * YO - w0 * XO) by ring]; exact norm_add_le _ _
        · rw [show YE - w * YO - (XE - w0 * XO) = (YE - XE) - (w * YO - w0 * XO) by ring]; exact norm_sub_le _ _
      rw [absSum_split, tErr_succ]
      have t0 := tau_nonneg
      have te := tErr_nonneg (m + 1)
      have aE : 0 ≤ absSum p (m + 1) start (2 * stride) :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have aO : 0 ≤ absSum p (m + 1) (start + stride) (2 * stride) :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hO' : (1 + tau) * ‖YO - XO‖ ≤ (1 + tau) * (tErr (m + 1) * absSum p (m + 1) (start + stride) (2 * stride)) :=
        mul_le_mul_of_nonneg_left hO (by linarith)
      have hX' : tau * ‖XO‖ ≤ tau * absSum p (m + 1) (start + stride) (2 * stride) := mul_le_mul_of_nonneg_left hXO t0
      have p1 : 0 ≤ tau * (tErr (m + 1) * absSum p (m + 1) start (2 * stride)) := mul_nonneg t0 (mul_nonneg te aE)
      have p2 : 0 ≤ tau * absSum p (m + 1) start (2 * stride) := mul_nonneg t0 aE
      nlinarith [hdiff, key, hE, hO', hX', p1, p2]

theorem fft_max_error (T : Table126) (hT : TwiddleClose T) (d : ℕ) (hd : d ≤ 6)
    (p : ℕ → ℤ) (hp : ∀ i, |p i| < 2 ^ 63) (start stride j : ℕ) (hj : j < 2 ^ (d + 3)) :
    ‖toC ((fftTo T p d start stride).getD j (0, 0)) - lanePoly p start stride (2 * 2 ^ (d + 3)) (rootAt (2 ^ (d + 3)) j)‖ ≤
      tErr (d + 3) * absSum p (d + 3) start stride + fInf (d + 3) := by
  rw [fftTo_eq_compLevel, show 2 * 2 ^ (d + 3) = 2 ^ (d + 3 + 1) by ring,
    ← ideal_exact p (d + 3) (by omega) (by omega) start stride j hj]
  have h1 := comp_err_max T hT p hp (d + 3) (by omega) (by omega) start stride j hj
  have h2 := ideal_perturb T hT p (d + 3) (by omega) (by omega) start stride j hj
  calc _ ≤ ‖toC ((compLevel T p (d + 3) start stride).getD j (0, 0)) -
          ideal (omegaHat T) (omegaFirst T) p (d + 3) start stride j‖ +
        ‖ideal (omegaHat T) (omegaFirst T) p (d + 3) start stride j - ideal omega (omega 1) p (d + 3) start stride j‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

/-- Parseval for the exact recursion (`|ω| = 1`, parallelogram distribution). -/
theorem ideal_parseval (p : ℕ → ℤ) (e : ℕ) (he1 : 1 ≤ e) :
    ∀ start stride, ∑ j ∈ Finset.range (2 ^ e), ‖ideal omega (omega 1) p e start stride j‖ ^ 2 =
      2 ^ e * sqSum p e start stride := by
  induction e with
  | zero => omega
  | succ e ih =>
    intro start stride
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0
      simp only [show 2 ^ (0 + 1) = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ideal,
        show (0 : ℕ) % 2 = 0 by norm_num, show (1 : ℕ) % 2 = 1 by norm_num, ite_true, one_ne_zero, ite_false]
      rw [parallelogram, norm_mul, norm_omega, one_mul]
      unfold sqSum
      simp only [show 2 ^ (0 + 1 + 1) = 4 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [Complex.sq_norm, Complex.normSq_mk, Nat.zero_mul, add_zero, one_mul]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      rw [show 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) by ring, sum_range_two_mul', ← Finset.sum_add_distrib]
      have e1 : ∀ j ∈ Finset.range (2 ^ (m + 1)),
          ‖ideal omega (omega 1) p (m + 2) start stride (2 * j)‖ ^ 2 +
            ‖ideal omega (omega 1) p (m + 2) start stride (2 * j + 1)‖ ^ 2 =
          2 * (‖ideal omega (omega 1) p (m + 1) start (2 * stride) j‖ ^ 2 +
            ‖ideal omega (omega 1) p (m + 1) (start + stride) (2 * stride) j‖ ^ 2) := by
        intro j _
        simp only [ideal, show 2 * j % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega, ite_true, one_ne_zero,
          ite_false, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
        rw [parallelogram, norm_mul, norm_omega, one_mul]
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_add_distrib, ih (by omega), ih (by omega),
        sqSum_split p (m + 1) start stride]
      ring

/-- Euclidean relative perturbation by the stored rotations. -/
theorem ideal_perturb_l2 (T : Table126) (hT : TwiddleClose T) (p : ℕ → ℤ) (e : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 9) :
    ∀ start stride, Real.sqrt (∑ j ∈ Finset.range (2 ^ e),
        ‖ideal (omegaHat T) (omegaFirst T) p e start stride j - ideal omega (omega 1) p e start stride j‖ ^ 2) ≤
      tErr e * Real.sqrt (2 ^ e * sqSum p e start stride) := by
  induction e with
  | zero => omega
  | succ e ih =>
    intro start stride
    have t0 := tau_nonneg
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0
      have hc := omegaFirst_close T hT
      set B : ℂ := ⟨p (start + stride), p (start + 3 * stride)⟩
      have hd : ∀ j < 2, ‖ideal (omegaHat T) (omegaFirst T) p 1 start stride j - ideal omega (omega 1) p 1 start stride j‖
          = ‖(omegaFirst T - omega 1) * B‖ := by
        intro j _
        simp only [ideal]
        split_ifs
        · congr 1; ring
        · rw [← norm_neg]; congr 1; ring
      have hB2 : ‖B‖ ^ 2 = (p (start + stride) : ℝ) ^ 2 + (p (start + 3 * stride) : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk]; ring
      have hsum : ∑ j ∈ Finset.range (2 ^ (0 + 1)),
          ‖ideal (omegaHat T) (omegaFirst T) p 1 start stride j - ideal omega (omega 1) p 1 start stride j‖ ^ 2 ≤
          2 * tau ^ 2 * sqSum p 1 start stride := by
        simp only [show 2 ^ (0 + 1) = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        rw [hd 0 (by norm_num), hd 1 (by norm_num), norm_mul]
        unfold sqSum
        simp only [show 2 ^ (1 + 1) = 4 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Nat.zero_mul, add_zero, one_mul]
        have h1 : ‖omegaFirst T - omega 1‖ ^ 2 ≤ tau ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
        have hB0 := sq_nonneg ‖B‖
        have := sq_nonneg (p start : ℝ)
        have := sq_nonneg (p (start + 2 * stride) : ℝ)
        rw [mul_pow, hB2]
        rw [hB2] at hB0
        nlinarith
      have ht : tErr (0 + 1) = tau := by unfold tErr; ring
      rw [ht]
      calc Real.sqrt _ ≤ Real.sqrt (2 * tau ^ 2 * sqSum p 1 start stride) := Real.sqrt_le_sqrt hsum
        _ = tau * Real.sqrt (2 ^ (0 + 1) * sqSum p (0 + 1) start stride) := by
          rw [show 2 * tau ^ 2 * sqSum p 1 start stride = tau ^ 2 * (2 ^ (0 + 1) * sqSum p (0 + 1) start stride) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq t0]
    · obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      set YE := fun j => ideal (omegaHat T) (omegaFirst T) p (m + 1) start (2 * stride) j
      set XE := fun j => ideal omega (omega 1) p (m + 1) start (2 * stride) j
      set YO := fun j => ideal (omegaHat T) (omegaFirst T) p (m + 1) (start + stride) (2 * stride) j
      set XO := fun j => ideal omega (omega 1) p (m + 1) (start + stride) (2 * stride) j
      set N := 2 ^ (m + 1) with hN
      have hNr : ((N : ℕ) : ℝ) = 2 ^ (m + 1) := by rw [hN]; push_cast; ring
      have hN8 : N ≤ 256 := by
        calc N = 2 ^ (m + 1) := rfl
          _ ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 256 := by norm_num
      have hpair : ∀ j ∈ Finset.range N,
          ‖ideal (omegaHat T) (omegaFirst T) p (m + 2) start stride (2 * j) - ideal omega (omega 1) p (m + 2) start stride (2 * j)‖ ^ 2 +
          ‖ideal (omegaHat T) (omegaFirst T) p (m + 2) start stride (2 * j + 1) - ideal omega (omega 1) p (m + 2) start stride (2 * j + 1)‖ ^ 2
          ≤ 2 * (‖YE j - XE j‖ ^ 2 + ((1 + tau) * ‖YO j - XO j‖ + tau * ‖XO j‖) ^ 2) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hi1 : 1 ≤ N + j := by have := Nat.one_le_two_pow (n := m + 1); omega
        have hi2 : N + j < 512 := by omega
        have hw := norm_omegaHat_le T hT _ hi1 hi2
        have hwc := omegaHat_close T hT _ hi1 hi2
        set w := omegaHat T (N + j)
        set w0 := omega (N + j)
        set V := w * YO j - w0 * XO j
        have hV : ‖V‖ ≤ (1 + tau) * ‖YO j - XO j‖ + tau * ‖XO j‖ := by
          simp only [V]
          rw [show w * YO j - w0 * XO j = w * (YO j - XO j) + (w - w0) * XO j by ring]
          calc _ ≤ ‖w * (YO j - XO j)‖ + ‖(w - w0) * XO j‖ := norm_add_le _ _
            _ ≤ _ := by rw [norm_mul, norm_mul]; gcongr
        simp only [ideal, show 2 * j % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega, ite_true, one_ne_zero,
          ite_false, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
        rw [show YE j + w * YO j - (XE j + w0 * XO j) = (YE j - XE j) + V by simp only [V]; ring,
          show YE j - w * YO j - (XE j - w0 * XO j) = (YE j - XE j) - V by simp only [V]; ring, parallelogram]
        have := norm_nonneg V
        have : ‖V‖ ^ 2 ≤ ((1 + tau) * ‖YO j - XO j‖ + tau * ‖XO j‖) ^ 2 := pow_le_pow_left₀ this hV 2
        linarith
      rw [show 2 ^ (m + 1 + 1) = 2 * N by rw [hN]; ring, sum_range_two_mul', ← Finset.sum_add_distrib]
      have hs1 := Finset.sum_le_sum hpair
      rw [← Finset.mul_sum] at hs1
      have ihE := ih (by omega) (by omega) start (2 * stride)
      have ihO := ih (by omega) (by omega) (start + stride) (2 * stride)
      have parO := ideal_parseval p (m + 1) (by omega) (start + stride) (2 * stride)
      set SE := sqSum p (m + 1) start (2 * stride)
      set SO := sqSum p (m + 1) (start + stride) (2 * stride)
      have hSE : 0 ≤ SE := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hSO : 0 ≤ SO := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have te := tErr_nonneg (m + 1)
      -- Minkowski: (a_j, b_j + c_j)
      have mk := sqrt_sum_add_le (Finset.range N) (fun j => ‖YE j - XE j‖) (fun j => (1 + tau) * ‖YO j - XO j‖)
        (fun _ => 0) (fun j => tau * ‖XO j‖)
      simp only [add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at mk
      have q1 : Real.sqrt (∑ j ∈ Finset.range N, (‖YE j - XE j‖ ^ 2 + ((1 + tau) * ‖YO j - XO j‖) ^ 2)) ≤
          (1 + tau) * (tErr (m + 1) * Real.sqrt (N * (SE + SO))) := by
        have hle : ∑ j ∈ Finset.range N, (‖YE j - XE j‖ ^ 2 + ((1 + tau) * ‖YO j - XO j‖) ^ 2) ≤
            (1 + tau) ^ 2 * (∑ j ∈ Finset.range N, ‖YE j - XE j‖ ^ 2 + ∑ j ∈ Finset.range N, ‖YO j - XO j‖ ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_le_sum; intro j _
          have : (1 : ℝ) ≤ (1 + tau) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ‖YE j - XE j‖, sq_nonneg ‖YO j - XO j‖]
        have hE2 : ∑ j ∈ Finset.range N, ‖YE j - XE j‖ ^ 2 ≤ tErr (m + 1) ^ 2 * (N * SE) := by
          have h0 : 0 ≤ ∑ j ∈ Finset.range N, ‖YE j - XE j‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have := Real.sqrt_le_sqrt (le_refl (∑ j ∈ Finset.range N, ‖YE j - XE j‖ ^ 2))
          have hs := ihE
          rw [← hNr] at hs
          calc _ = Real.sqrt (∑ j ∈ Finset.range N, ‖YE j - XE j‖ ^ 2) ^ 2 := (Real.sq_sqrt h0).symm
            _ ≤ (tErr (m + 1) * Real.sqrt (N * SE)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
            _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hO2 : ∑ j ∈ Finset.range N, ‖YO j - XO j‖ ^ 2 ≤ tErr (m + 1) ^ 2 * (N * SO) := by
          have h0 : 0 ≤ ∑ j ∈ Finset.range N, ‖YO j - XO j‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have hs := ihO
          rw [← hNr] at hs
          calc _ = Real.sqrt (∑ j ∈ Finset.range N, ‖YO j - XO j‖ ^ 2) ^ 2 := (Real.sq_sqrt h0).symm
            _ ≤ (tErr (m + 1) * Real.sqrt (N * SO)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
            _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc Real.sqrt _ ≤ Real.sqrt ((1 + tau) ^ 2 * (tErr (m + 1) ^ 2 * (N * (SE + SO)))) := by
              apply Real.sqrt_le_sqrt; refine le_trans hle ?_
              apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
          _ = _ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith),
              Real.sqrt_sq te]
      have q2 : Real.sqrt (∑ j ∈ Finset.range N, (tau * ‖XO j‖) ^ 2) ≤ tau * Real.sqrt (N * (SE + SO)) := by
        rw [show ∑ j ∈ Finset.range N, (tau * ‖XO j‖) ^ 2 = tau ^ 2 * ∑ j ∈ Finset.range N, ‖XO j‖ ^ 2 by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring]
        have parO' : ∑ j ∈ Finset.range N, ‖XO j‖ ^ 2 = N * SO := by rw [hNr]; exact parO
        rw [parO', Real.sqrt_mul (by positivity), Real.sqrt_sq t0]
        apply mul_le_mul_of_nonneg_left _ t0
        apply Real.sqrt_le_sqrt; nlinarith
      have hsplit : sqSum p (m + 1 + 1) start stride = SE + SO := sqSum_split p (m + 1) start stride
      rw [hsplit, tErr_succ]
      calc Real.sqrt _ ≤ Real.sqrt (2 * ∑ j ∈ Finset.range N,
              (‖YE j - XE j‖ ^ 2 + ((1 + tau) * ‖YO j - XO j‖ + tau * ‖XO j‖) ^ 2)) := Real.sqrt_le_sqrt hs1
        _ = Real.sqrt 2 * Real.sqrt (∑ j ∈ Finset.range N,
              (‖YE j - XE j‖ ^ 2 + ((1 + tau) * ‖YO j - XO j‖ + tau * ‖XO j‖) ^ 2)) := Real.sqrt_mul (by norm_num) _
        _ ≤ Real.sqrt 2 * ((1 + tau) * (tErr (m + 1) * Real.sqrt (N * (SE + SO))) +
              tau * Real.sqrt (N * (SE + SO))) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            calc _ ≤ _ := mk
              _ ≤ _ := add_le_add q1 q2
        _ = ((1 + tau) * tErr (m + 1) + tau) * Real.sqrt (2 ^ (m + 1 + 1) * (SE + SO)) := by
            rw [show (2 : ℝ) ^ (m + 1 + 1) * (SE + SO) = 2 * (N * (SE + SO)) by rw [hNr]; ring,
              Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num) ((N : ℝ) * (SE + SO))]
            ring

/-- Euclidean additive error of the computed transform. -/
theorem comp_err_l2 (T : Table126) (hT : TwiddleClose T) (p : ℕ → ℤ) (hp : ∀ i, |p i| < 2 ^ 63) (e : ℕ)
    (he1 : 1 ≤ e) (he2 : e ≤ 9) : ∀ start stride,
      Real.sqrt (∑ j ∈ Finset.range (2 ^ e), ‖toC ((compLevel T p e start stride).getD j (0, 0)) -
        ideal (omegaHat T) (omegaFirst T) p e start stride j‖ ^ 2) ≤ Real.sqrt (2 ^ e) * fTwo e := by
  induction e with
  | zero => omega
  | succ e ih =>
    intro start stride
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0
      rw [fTwo_one, mul_zero]
      apply le_of_eq
      rw [Real.sqrt_eq_zero']
      apply le_of_eq
      apply Finset.sum_eq_zero; intro j hj
      rw [Finset.mem_range] at hj
      rw [comp_base T p hp start stride j (by simpa using hj), sub_self, norm_zero]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      set L1 := compLevel T p (m + 1) start (2 * stride)
      set L2 := compLevel T p (m + 1) (start + stride) (2 * stride)
      have hl1 : L1.length = 2 ^ (m + 1) := compLevel_length T p (m + 1) (by omega) _ _
      have hl2 : L2.length = 2 ^ (m + 1) := compLevel_length T p (m + 1) (by omega) _ _
      have hlen : (L1 ++ L2).length = 2 * 2 ^ (m + 1) := by rw [List.length_append, hl1, hl2]; ring
      set E := ideal (omegaHat T) (omegaFirst T) p (m + 1) start (2 * stride)
      set O := ideal (omegaHat T) (omegaFirst T) p (m + 1) (start + stride) (2 * stride)
      have st := fft_q64_stage_error_l2 T hT (m + 1) (by omega) (by omega) (L1 ++ L2) hlen E O
      have hsc1 : ∀ j ∈ Finset.range (2 ^ (m + 1)), (L1 ++ L2).getD j (0, 0) = L1.getD j (0, 0) := by
        intro j hj; rw [Finset.mem_range] at hj; exact getD_append_left' _ _ _ (by omega)
      have hsc2 : ∀ j, (L1 ++ L2).getD (2 ^ (m + 1) + j) (0, 0) = L2.getD j (0, 0) := by
        intro j; rw [← hl1]; exact getD_append_right' _ _ _
      have heq : ∑ j ∈ Finset.range (2 ^ (m + 1)),
          (‖toC ((L1 ++ L2).getD j (0, 0)) - E j‖ ^ 2 + ‖toC ((L1 ++ L2).getD (2 ^ (m + 1) + j) (0, 0)) - O j‖ ^ 2) =
          ∑ j ∈ Finset.range (2 ^ (m + 1)),
          (‖toC (L1.getD j (0, 0)) - E j‖ ^ 2 + ‖toC (L2.getD j (0, 0)) - O j‖ ^ 2) :=
        Finset.sum_congr rfl (fun j hj => by rw [hsc1 j hj, hsc2 j])
      rw [heq] at st
      have ihE := ih (by omega) (by omega) start (2 * stride)
      have ihO := ih (by omega) (by omega) (start + stride) (2 * stride)
      have hlhs : ∑ j ∈ Finset.range (2 ^ (m + 1 + 1)), ‖toC ((compLevel T p (m + 1 + 1) start stride).getD j (0, 0)) -
          ideal (omegaHat T) (omegaFirst T) p (m + 1 + 1) start stride j‖ ^ 2 =
          ∑ j ∈ Finset.range (2 ^ (m + 1)),
            (‖toC ((joinLayer T (L1 ++ L2)).getD (2 * j) (0, 0)) - (E j + omegaHat T (2 ^ (m + 1) + j) * O j)‖ ^ 2 +
             ‖toC ((joinLayer T (L1 ++ L2)).getD (2 * j + 1) (0, 0)) - (E j - omegaHat T (2 ^ (m + 1) + j) * O j)‖ ^ 2) := by
        rw [show 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) by ring, sum_range_two_mul', ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        show ‖toC ((joinLayer T (L1 ++ L2)).getD (2 * j) (0, 0)) - ideal (omegaHat T) (omegaFirst T) p (m + 2) start stride (2 * j)‖ ^ 2 +
          ‖toC ((joinLayer T (L1 ++ L2)).getD (2 * j + 1) (0, 0)) - ideal (omegaHat T) (omegaFirst T) p (m + 2) start stride (2 * j + 1)‖ ^ 2 = _
        simp only [ideal, show 2 * j % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega, ite_true, one_ne_zero,
          ite_false, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
        rfl
      rw [hlhs]
      refine le_trans st ?_
      have hin : Real.sqrt (∑ j ∈ Finset.range (2 ^ (m + 1)),
          (‖toC (L1.getD j (0, 0)) - E j‖ ^ 2 + ‖toC (L2.getD j (0, 0)) - O j‖ ^ 2)) ≤
          Real.sqrt (2 ^ (m + 1 + 1)) * fTwo (m + 1) := by
        rw [Finset.sum_add_distrib]
        have f0 := fTwo_nonneg (m + 1)
        have aE : ∑ j ∈ Finset.range (2 ^ (m + 1)), ‖toC (L1.getD j (0, 0)) - E j‖ ^ 2 ≤ 2 ^ (m + 1) * fTwo (m + 1) ^ 2 := by
          have h0 : 0 ≤ ∑ j ∈ Finset.range (2 ^ (m + 1)), ‖toC (L1.getD j (0, 0)) - E j‖ ^ 2 :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          calc _ = Real.sqrt (∑ j ∈ Finset.range (2 ^ (m + 1)), ‖toC (L1.getD j (0, 0)) - E j‖ ^ 2) ^ 2 :=
                (Real.sq_sqrt h0).symm
            _ ≤ (Real.sqrt (2 ^ (m + 1)) * fTwo (m + 1)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ihE 2
            _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
        have aO : ∑ j ∈ Finset.range (2 ^ (m + 1)), ‖toC (L2.getD j (0, 0)) - O j‖ ^ 2 ≤ 2 ^ (m + 1) * fTwo (m + 1) ^ 2 := by
          have h0 : 0 ≤ ∑ j ∈ Finset.range (2 ^ (m + 1)), ‖toC (L2.getD j (0, 0)) - O j‖ ^ 2 :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          calc _ = Real.sqrt (∑ j ∈ Finset.range (2 ^ (m + 1)), ‖toC (L2.getD j (0, 0)) - O j‖ ^ 2) ^ 2 :=
                (Real.sq_sqrt h0).symm
            _ ≤ (Real.sqrt (2 ^ (m + 1)) * fTwo (m + 1)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ihO 2
            _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc Real.sqrt _ ≤ Real.sqrt (2 ^ (m + 1 + 1) * fTwo (m + 1) ^ 2) := by
              apply Real.sqrt_le_sqrt
              rw [show (2 : ℝ) ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) by ring]; linarith
          _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq f0]
      rw [fTwo_succ (m + 1) (by omega)]
      have hs : Real.sqrt ((2 : ℝ) ^ (m + 1 + 1)) = Real.sqrt 2 * Real.sqrt (2 ^ (m + 1)) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
      have := tau_nonneg
      calc Real.sqrt 2 * (1 + tau) * Real.sqrt (∑ j ∈ Finset.range (2 ^ (m + 1)),
              (‖toC (L1.getD j (0, 0)) - E j‖ ^ 2 + ‖toC (L2.getD j (0, 0)) - O j‖ ^ 2)) +
            2 * u * Real.sqrt (2 ^ (m + 1))
          ≤ Real.sqrt 2 * (1 + tau) * (Real.sqrt (2 ^ (m + 1 + 1)) * fTwo (m + 1)) + 2 * u * Real.sqrt (2 ^ (m + 1)) := by
            gcongr
        _ = _ := by
            rw [hs]
            have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            linear_combination (-(Real.sqrt (2 ^ (m + 1))) * u) * s2

theorem sqrt_sum_tri (s : Finset ℕ) (a b : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (c : ℕ → ℝ)
    (hc : ∀ j ∈ s, c j ≤ a j + b j) (hc0 : ∀ j, 0 ≤ c j) :
    Real.sqrt (∑ j ∈ s, c j ^ 2) ≤ Real.sqrt (∑ j ∈ s, a j ^ 2) + Real.sqrt (∑ j ∈ s, b j ^ 2) := by
  have mk := sqrt_sum_add_le s a (fun _ => 0) b (fun _ => 0)
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at mk
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum (fun j hj => ?_))) mk
  exact (sq_le_sq₀ (hc0 j) (add_nonneg (ha j) (hb j))).2 (hc j hj)

/-- Total error of one transform of `L = 2^(d+3)` outputs (`k = d + 3` stages) against the
exact evaluation at the roots: relative part `t·‖p‖₁` plus additive part `f_∞`
(maximum norm), and `t√L‖p‖₂ + √L f_2` (Euclidean norm). Holds for every sub-transform
(`start`, `stride`) that `fft_to` computes. -/
theorem fft_q64_error (T : Table126) (hT : TwiddleClose T) (d : ℕ) (hd : d ≤ 6)
    (p : ℕ → ℤ) (hp : ∀ i, |p i| < 2 ^ 63) (start stride : ℕ) :
    let L := 2 ^ (d + 3)
    let Z := fftTo T p d start stride
    let X := fun j => lanePoly p start stride (2 * L) (rootAt L j)
    Z.length = L ∧
    (∀ j < L, ‖toC (Z.getD j (0, 0)) - X j‖ ≤
        tErr (d + 3) * (∑ k ∈ Finset.range (2 * L), |(p (start + k * stride) : ℝ)|) + fInf (d + 3)) ∧
    Real.sqrt (∑ j ∈ Finset.range L, ‖toC (Z.getD j (0, 0)) - X j‖ ^ 2) ≤
        tErr (d + 3) * Real.sqrt (L * ∑ k ∈ Finset.range (2 * L), ((p (start + k * stride) : ℝ)) ^ 2)
          + Real.sqrt L * fTwo (d + 3) := by
  intro L Z X
  have hL : L = 2 ^ (d + 3) := rfl
  have h2L : 2 * L = 2 ^ (d + 3 + 1) := by rw [hL]; ring
  refine ⟨?_, ?_, ?_⟩
  · show (fftTo T p d start stride).length = L
    rw [fftTo_eq_compLevel]; exact compLevel_length T p (d + 3) (by omega) _ _
  · intro j hj
    have := fft_max_error T hT d hd p hp start stride j hj
    rw [show 2 * 2 ^ (d + 3) = 2 * L from rfl] at this
    unfold absSum at this
    rw [← h2L] at this
    exact this
  · have hX : ∀ j ∈ Finset.range L, X j = ideal omega (omega 1) p (d + 3) start stride j := by
      intro j hj; rw [Finset.mem_range] at hj
      show lanePoly p start stride (2 * L) (rootAt L j) = _
      rw [h2L, ideal_exact p (d + 3) (by omega) (by omega) start stride j hj]
    have hZ : Z = compLevel T p (d + 3) start stride := fftTo_eq_compLevel T p d start stride
    have c1 := comp_err_l2 T hT p hp (d + 3) (by omega) (by omega) start stride
    have c2 := ideal_perturb_l2 T hT p (d + 3) (by omega) (by omega) start stride
    rw [← hZ, ← hL] at c1
    rw [← hL] at c2
    have tri := sqrt_sum_tri (Finset.range L)
      (fun j => ‖toC (Z.getD j (0, 0)) - ideal (omegaHat T) (omegaFirst T) p (d + 3) start stride j‖)
      (fun j => ‖ideal (omegaHat T) (omegaFirst T) p (d + 3) start stride j - ideal omega (omega 1) p (d + 3) start stride j‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun j => ‖toC (Z.getD j (0, 0)) - X j‖)
      (by intro j hj; rw [hX j hj]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _)
      (fun _ => norm_nonneg _)
    have hsq : sqSum p (d + 3) start stride = ∑ k ∈ Finset.range (2 * L), ((p (start + k * stride) : ℝ)) ^ 2 := by
      unfold sqSum; rw [h2L]
    rw [hsq] at c2
    have hLc : ((L : ℕ) : ℝ) = 2 ^ (d + 3) := by rw [hL]; push_cast; ring
    rw [hLc]
    linarith [tri, c1, c2]

theorem mulTwiddle_abs_le (v t : ℤ) (h1 : -2 ^ 64 ≤ t) (h2 : t < 2 ^ 64) : |mulTwiddle v t| ≤ |v| := by
  have h := mulTwiddle_err v t h1 h2
  have ht : |(t : ℝ)| ≤ 2 ^ 64 := by
    rw [abs_le]; constructor
    · exact_mod_cast h1
    · exact_mod_cast h2.le
  have hvt : |(v : ℝ) * t / 2 ^ 64| ≤ |(v : ℝ)| := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have hm : |((mulTwiddle v t : ℤ) : ℝ)| < |(v : ℝ)| + 1 := by
    have := abs_sub_abs_le_abs_sub ((mulTwiddle v t : ℤ) : ℝ) ((v : ℝ) * t / 2 ^ 64); linarith
  have : |mulTwiddle v t| < |v| + 1 := by exact_mod_cast hm
  omega

theorem asSigned128_abs (w : ℕ) : |asSigned 128 w| ≤ 2 ^ 127 := by
  unfold asSigned
  rw [abs_le]
  split_ifs <;> push_cast at * <;> constructor <;> omega

theorem shl64_abs_le (a : ℤ) (A : ℕ) (h : |a| ≤ A) : |shl64 a| ≤ 2 ^ 64 * A := by
  by_cases h63 : |a| < 2 ^ 63
  · rw [shl64_eq a h63, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 64)]; nlinarith
  · have : (2 : ℤ) ^ 63 ≤ A := by omega
    calc |shl64 a| ≤ 2 ^ 127 := asSigned128_abs _
      _ = 2 ^ 64 * 2 ^ 63 := by norm_num
      _ ≤ 2 ^ 64 * A := by nlinarith

theorem getD_bound (l : List Lane) (B : ℤ) (hB : 0 ≤ B) (h : ∀ z ∈ l, |z.1| ≤ B ∧ |z.2| ≤ B) (j : ℕ) :
    |(l.getD j (0, 0)).1| ≤ B ∧ |(l.getD j (0, 0)).2| ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => simp [hB]
  | some x => simpa using h x (List.mem_of_getElem? hj)

theorem bfly_abs (x v B : ℤ) (hx : |x| ≤ B) (hv : |v| ≤ 2 * B) : |x + v| ≤ 3 * B ∧ |x - v| ≤ 3 * B := by
  constructor
  · calc |x + v| ≤ |x| + |v| := abs_add_le _ _
      _ ≤ 3 * B := by linarith
  · calc |x - v| ≤ |x| + |v| := abs_sub _ _
      _ ≤ 3 * B := by linarith

theorem joinLayer_bound (T : Table126) (hT : TwiddleClose T) (scratch : List Lane) (h : ℕ)
    (hlen : scratch.length = 2 * h) (h1 : 1 ≤ h) (h2 : h ≤ 256) (B : ℤ) (hB : 0 ≤ B)
    (hs : ∀ z ∈ scratch, |z.1| ≤ B ∧ |z.2| ≤ B) :
    ∀ z ∈ joinLayer T scratch, |z.1| ≤ 3 * B ∧ |z.2| ≤ 3 * B := by
  intro z hz
  unfold joinLayer at hz
  rw [hlen, show 2 * h / 2 = h by omega, List.mem_flatMap] at hz
  obtain ⟨j, hj, hz⟩ := hz
  rw [List.mem_range] at hj
  obtain ⟨ga1, ga2⟩ := getD_bound scratch B hB hs j
  obtain ⟨gb1, gb2⟩ := getD_bound scratch B hB hs (h + j)
  have hc1 := (abs_le.1 (tw64_abs_le T hT (h + j) 0 (by omega) (by omega) (by norm_num))).1
  have hs1 := (abs_le.1 (tw64_abs_le T hT (h + j) 1 (by omega) (by omega) (by norm_num))).1
  have hc2 := tw64_lt T hT (h + j) 0 (by omega) (by omega) (by norm_num)
  have hs2 := tw64_lt T hT (h + j) 1 (by omega) (by omega) (by norm_num)
  set a := scratch.getD j (0, 0)
  set b := scratch.getD (h + j) (0, 0)
  have m1 := mulTwiddle_abs_le b.1 (tw64 T (h + j) 0) hc1 hc2
  have m2 := mulTwiddle_abs_le b.2 (tw64 T (h + j) 1) hs1 hs2
  have m3 := mulTwiddle_abs_le b.1 (tw64 T (h + j) 1) hs1 hs2
  have m4 := mulTwiddle_abs_le b.2 (tw64 T (h + j) 0) hc1 hc2
  have hre : |mulTwiddle b.1 (tw64 T (h + j) 0) - mulTwiddle b.2 (tw64 T (h + j) 1)| ≤ 2 * B := by
    calc _ ≤ |mulTwiddle b.1 (tw64 T (h + j) 0)| + |mulTwiddle b.2 (tw64 T (h + j) 1)| := abs_sub _ _
      _ ≤ 2 * B := by linarith
  have him : |mulTwiddle b.1 (tw64 T (h + j) 1) + mulTwiddle b.2 (tw64 T (h + j) 0)| ≤ 2 * B := by
    calc _ ≤ |mulTwiddle b.1 (tw64 T (h + j) 1)| + |mulTwiddle b.2 (tw64 T (h + j) 0)| := abs_add_le _ _
      _ ≤ 2 * B := by linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨(bfly_abs _ _ B ga1 hre).1, (bfly_abs _ _ B ga2 him).1⟩
  · exact ⟨(bfly_abs _ _ B ga1 hre).2, (bfly_abs _ _ B ga2 him).2⟩

theorem compLevel_bound (T : Table126) (hT : TwiddleClose T) (p : ℕ → ℤ) (A : ℕ) (hA : ∀ i, |p i| ≤ A)
    (e : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 9) : ∀ start stride, ∀ z ∈ compLevel T p e start stride,
      |z.1| ≤ 3 ^ (e - 1) * (3 * 2 ^ 64 * A) ∧ |z.2| ≤ 3 ^ (e - 1) * (3 * 2 ^ 64 * A) := by
  induction e with
  | zero => omega
  | succ e ih =>
    intro start stride z hz
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0
      have ht := tw64_abs_le T hT 1 0 le_rfl (by norm_num) (by norm_num)
      have b0 := shl64_abs_le _ A (hA start)
      have b2 := shl64_abs_le _ A (hA (start + 2 * stride))
      have x1 := hA (start + stride)
      have x3 := hA (start + 3 * stride)
      have hd : |tw64 T 1 0 * (p (start + stride) - p (start + 3 * stride))| ≤ 2 ^ 64 * (2 * A) := by
        rw [abs_mul]; apply mul_le_mul ht _ (abs_nonneg _) (by positivity)
        calc _ ≤ |p (start + stride)| + |p (start + 3 * stride)| := abs_sub _ _
          _ ≤ 2 * A := by linarith
      have hs' : |tw64 T 1 0 * (p (start + stride) + p (start + 3 * stride))| ≤ 2 ^ 64 * (2 * A) := by
        rw [abs_mul]; apply mul_le_mul ht _ (abs_nonneg _) (by positivity)
        calc _ ≤ |p (start + stride)| + |p (start + 3 * stride)| := abs_add_le _ _
          _ ≤ 2 * A := by linarith
      simp only [compLevel, fourCoeffs, firstRotation, List.mem_cons, List.not_mem_nil, or_false] at hz
      simp only [Nat.zero_add, Nat.sub_self, pow_zero, one_mul]
      have k := fun (x v : ℤ) (hx : |x| ≤ 2 ^ 64 * A) (hv : |v| ≤ 2 ^ 64 * (2 * A)) =>
        bfly_abs x v (2 ^ 64 * A) hx (by linarith)
      rcases hz with rfl | rfl
      · have := k _ _ b0 hd; have := k _ _ b2 hs'
        constructor <;> linarith [(k _ _ b0 hd).1, (k _ _ b2 hs').1]
      · constructor <;> linarith [(k _ _ b0 hd).2, (k _ _ b2 hs').2]
    · obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      have hl1 := compLevel_length T p (m + 1) (by omega) start (2 * stride)
      have hl2 := compLevel_length T p (m + 1) (by omega) (start + stride) (2 * stride)
      have h256 : 2 ^ (m + 1) ≤ 256 := by
        calc 2 ^ (m + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 256 := by norm_num
      have hb := joinLayer_bound T hT _ (2 ^ (m + 1)) (by rw [List.length_append, hl1, hl2]; ring)
        Nat.one_le_two_pow h256 (3 ^ (m + 1 - 1) * (3 * 2 ^ 64 * A)) (by positivity)
        (by
          intro w hw
          rw [List.mem_append] at hw
          rcases hw with hw | hw
          · exact ih (by omega) (by omega) _ _ w hw
          · exact ih (by omega) (by omega) _ _ w hw) z hz
      rw [show m + 1 + 1 - 1 = m + 1 by omega, pow_succ]
      rw [show m + 1 - 1 = m by omega] at hb
      constructor <;> linarith [hb.1, hb.2]

/-- Integer range of every lane word of a transform with `|p_i| ≤ A` (used by Refine for
the absence of `i128` overflow; no key condition needed). -/
theorem fftTo_abs_le (T : Table126) (hT : TwiddleClose T) (d : ℕ) (hd : d ≤ 6) (p : ℕ → ℤ)
    (A : ℕ) (hA : ∀ i, |p i| ≤ A) (start stride : ℕ) :
    ∀ z ∈ fftTo T p d start stride,
      |z.1| ≤ 3 ^ (d + 2) * (2 ^ 66 * A + 1) ∧ |z.2| ≤ 3 ^ (d + 2) * (2 ^ 66 * A + 1) := by
  intro z hz
  rw [fftTo_eq_compLevel] at hz
  have := compLevel_bound T hT p A hA (d + 3) (by omega) (by omega) start stride z hz
  rw [show d + 3 - 1 = d + 2 by omega] at this
  have h3 : (3 : ℤ) ^ (d + 2) * (3 * 2 ^ 64 * A) ≤ 3 ^ (d + 2) * (2 ^ 66 * A + 1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (0 : ℤ) ≤ A := by positivity
    nlinarith
  exact ⟨le_trans this.1 h3, le_trans this.2 h3⟩

/-! ## E. Spectral facts under the key condition -/

/-- `q` as a real number. -/
noncomputable def qR : ℝ := 12289

/-! `sRatio`, `tTop`, `uTop` (= U_h), `hSum` (= H_h) are defined in
`Math/SpectralInvariant.lean`. -/

/-- `c_* = 2·127² csc²(π/(2n))`. -/
noncomputable def cStar (n : ℕ) : ℝ := 2 * 127 ^ 2 / Real.sin (Real.pi / (2 * n)) ^ 2

/-! `B = F f* + G g*` is `KeyDomain.crossPoly`. -/

/-- The root diagonals form a two-sided node under the key condition (the means of
`Math/KeyCondition.lean`). -/
theorem diag_twoSided {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) :
    TwoSided 12289 16823 16823 (fun k : Fin (n / 2) => diag n f g k) := by
  have hN : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    rcases hK.deg with h | h <;> subst h <;> norm_num
  have hS : (Sstar : ℝ) = 16822 := by norm_num [Sstar]
  have hq : ((q : ℕ) : ℝ) = 12289 := by norm_num [KeyDomain.q]
  refine ⟨fun k => KeyCondition.diag_pos hK k, ?_, ?_⟩
  · have h := KeyCondition.Smean_le hK
    unfold Smean at h
    rw [one_div_mul_eq_div, div_le_iff₀ hN, hS] at h
    linarith
  · have h := KeyCondition.rootMean_recip_le hK
    unfold Tmean at h
    rw [one_div_mul_eq_div, div_le_iff₀ hN, show (Tstar : ℝ) = 16823 by norm_num [Tstar], hq] at h
    linarith

/-- Extreme root diagonals (online.tex, h = N): `q/U_N ≤ a_j ≤ q U_N`. -/
theorem spectral_extremes {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (j : ℕ)
    (hj : j < n / 2) :
    qR / uTop (n / 2) ≤ diag n f g j ∧ diag n f g j ≤ qR * uTop (n / 2) := by
  have := twoSided_extremes _ (diag_twoSided hK) ⟨j, hj⟩
  unfold qR; exact this

/-- `Σ_j (a_j/q)² ≤ H_N` (online.tex). -/
theorem spectral_square_sum {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) :
    ∑ j : Fin (n / 2), (diag n f g j / qR) ^ 2 ≤ hSum (n / 2) := by
  unfold qR; exact twoSided_square_sum _ (diag_twoSided hK)

/-! #### Long spectrum: `|Σ_{i<n} ε_i ζ^i| ≤ csc(π/(2n))` for `|ε_i| ≤ 1` -/

theorem abs_cos_add_nat_mul_pi (x : ℝ) (m : ℕ) : |Real.cos (x + m * Real.pi)| = |Real.cos x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show x + ((m + 1 : ℕ) : ℝ) * Real.pi = (x + m * Real.pi) + Real.pi by push_cast; ring,
      Real.cos_add_pi, abs_neg, ih]

/-- `Σ_{k<n} |cos(ψ + kπ/n)|`. -/
noncomputable def cosAbsSum (n : ℕ) (ψ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, |Real.cos (ψ + k * Real.pi / n)|

theorem cosAbsSum_periodic (n : ℕ) (hn : 0 < n) : Function.Periodic (cosAbsSum n) (Real.pi / n) := by
  intro ψ
  unfold cosAbsSum
  set a : ℕ → ℝ := fun k => |Real.cos (ψ + k * Real.pi / n)| with ha
  have hL : ∑ k ∈ Finset.range n, |Real.cos (ψ + Real.pi / n + k * Real.pi / n)| =
      ∑ k ∈ Finset.range n, a (k + 1) := by
    apply Finset.sum_congr rfl; intro k _; simp only [ha]; congr 2; push_cast; ring
  have h1 := Finset.sum_range_succ' a n
  have h2 := Finset.sum_range_succ a n
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h3 : a n = a 0 := by
    simp only [ha]
    rw [show ψ + (n : ℝ) * Real.pi / n = ψ + Real.pi by field_simp, Real.cos_add_pi, abs_neg]
    simp
  rw [hL]
  show _ = ∑ k ∈ Finset.range n, a k
  linarith

/-- Telescoping: `Σ_{k<m} 2 sin h cos(ψ + 2kh) = sin(ψ + (2m−1)h) − sin(ψ − h)`. -/
theorem cos_tele (ψ h : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, 2 * Real.sin h * Real.cos (ψ + 2 * k * h) =
      Real.sin (ψ + (2 * m - 1) * h) - Real.sin (ψ - h) := by
  induction m with
  | zero => simp; ring_nf
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : ψ + (2 * ((m + 1 : ℕ) : ℝ) - 1) * h = (ψ + 2 * m * h) + h := by push_cast; ring
    have e2 : ψ + (2 * (m : ℝ) - 1) * h = (ψ + 2 * m * h) - h := by ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]; ring

theorem cosAbsSum_le_base (n : ℕ) (hn : 0 < n) (ψ : ℝ) (h1 : -(Real.pi / 2) ≤ ψ)
    (h2 : ψ < -(Real.pi / 2) + Real.pi / n) :
    cosAbsSum n ψ ≤ 1 / Real.sin (Real.pi / (2 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (Real.pi / (2 * n)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hterm : ∀ k ∈ Finset.range n, |Real.cos (ψ + k * Real.pi / n)| = Real.cos (ψ + 2 * k * (Real.pi / (2 * n))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have e : ψ + 2 * k * (Real.pi / (2 * n)) = ψ + k * Real.pi / n := by field_simp
    rw [e]
    apply abs_of_nonneg
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 ≤ (k : ℝ) * Real.pi / n := by positivity
      linarith
    · have : (k : ℝ) * Real.pi / n ≤ Real.pi - Real.pi / n := by
        rw [div_le_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']; nlinarith
      linarith
  unfold cosAbsSum
  rw [Finset.sum_congr rfl hterm, le_div_iff₀ hs]
  have ht := cos_tele ψ (Real.pi / (2 * n)) n
  rw [← Finset.mul_sum] at ht
  have e3 : ψ + (2 * (n : ℝ) - 1) * (Real.pi / (2 * n)) = (ψ - Real.pi / (2 * n)) + Real.pi := by
    field_simp; ring
  rw [e3, Real.sin_add_pi] at ht
  have := Real.neg_one_le_sin (ψ - Real.pi / (2 * n))
  nlinarith

/-- `Σ_{k<n} |cos(ψ + kπ/n)| ≤ csc(π/(2n))`. -/
theorem cosAbsSum_le (n : ℕ) (hn : 0 < n) (ψ : ℝ) :
    cosAbsSum n ψ ≤ 1 / Real.sin (Real.pi / (2 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have hc : 0 < Real.pi / n := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊(ψ + Real.pi / 2) / (Real.pi / n)⌋ := ⟨_, rfl⟩
  have hm1 := Int.floor_le ((ψ + Real.pi / 2) / (Real.pi / n))
  have hm2 := Int.lt_floor_add_one ((ψ + Real.pi / 2) / (Real.pi / n))
  rw [← hm] at hm1 hm2
  rw [← (cosAbsSum_periodic n hn).sub_int_mul_eq m]
  apply cosAbsSum_le_base n hn
  · rw [le_div_iff₀ hc] at hm1; linarith
  · rw [div_lt_iff₀ hc, add_mul, one_mul] at hm2; linarith

/-- Reindexing by the odd multiplier `c`: `Σ_{i<n} |cos(π c i/n + ψ)| = Σ_{k<n} |cos(ψ + kπ/n)|`. -/
theorem cos_odd_reindex (n c : ℕ) (hn : 0 < n) (hc : Nat.Coprime n c) (ψ : ℝ) :
    ∑ i ∈ Finset.range n, |Real.cos (Real.pi * c * i / n + ψ)| = cosAbsSum n ψ := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set σ : ℕ → ℕ := fun i => c * i % n
  have hinj : Set.InjOn σ (Finset.range n) := by
    intro i hi i' hi' h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
    have h' : c * i ≡ c * i' [MOD n] := h
    have := Nat.ModEq.cancel_left_of_coprime hc h'
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at this
  have himg : (Finset.range n).image σ = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact Finset.mem_range.2 (Nat.mod_lt _ hn)
    · rw [Finset.card_image_of_injOn hinj]
  unfold cosAbsSum
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i _
  have e := Nat.mod_add_div (c * i) n
  have e' : Real.pi * c * i / n + ψ = (ψ + ((c * i % n : ℕ) : ℝ) * Real.pi / n) + ((c * i / n : ℕ) : ℝ) * Real.pi := by
    have : ((c * i % n : ℕ) : ℝ) + n * ((c * i / n : ℕ) : ℝ) = (c : ℝ) * i := by exact_mod_cast e
    field_simp
    linear_combination (-Real.pi) * this
  rw [e', abs_cos_add_nat_mul_pi]

theorem coprime_odd (n j : ℕ) (hn : n = 512 ∨ n = 1024) : Nat.Coprime n (2 * j + 1) := by
  have h2 : Nat.Coprime 2 (2 * j + 1) := Nat.coprime_two_left.2 ⟨j, by ring⟩
  rcases hn with rfl | rfl
  · exact Nat.Coprime.pow_left 9 h2
  · exact Nat.Coprime.pow_left 10 h2

/-- `|Σ_{i<n} a_i ζ_j^i| ≤ M csc(π/(2n))` for `|a_i| ≤ M`. -/
theorem eval_norm_le {n : ℕ} (hn : n = 512 ∨ n = 1024) (a : Poly n) (M : ℝ) (hM : ∀ i, |(a i : ℝ)| ≤ M)
    (j : ℕ) : ‖eval a (zeta n j)‖ ≤ M / Real.sin (Real.pi / (2 * n)) := by
  have hn0 : 0 < n := by rcases hn with rfl | rfl <;> norm_num
  set S := eval a (zeta n j)
  set α := Complex.arg S
  have hS : Complex.exp (-(α : ℂ) * Complex.I) * S = (‖S‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I S]
    rw [mul_left_comm, ← Complex.exp_add, show -(α : ℂ) * Complex.I + (α : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero, mul_one]
  have hre : ‖S‖ = ∑ i : Fin n, (a i : ℝ) * Real.cos (Real.pi * (2 * j + 1) * i / n + -α) := by
    have := congrArg Complex.re hS
    rw [Complex.ofReal_re] at this
    rw [← this]
    simp only [S, eval, Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [KeyCondition.zeta_pow, mul_left_comm, ← Complex.exp_add]
    have : -(α : ℂ) * Complex.I + ((i * KeyCondition.theta n j : ℝ) : ℂ) * Complex.I =
        ((Real.pi * (2 * j + 1) * i / n + -α : ℝ) : ℂ) * Complex.I := by
      unfold KeyCondition.theta; push_cast; ring
    rw [this, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM ⟨0, hn0⟩)
  calc ‖S‖ = ∑ i : Fin n, (a i : ℝ) * Real.cos (Real.pi * (2 * j + 1) * i / n + -α) := hre
    _ ≤ ∑ i : Fin n, M * |Real.cos (Real.pi * (2 * j + 1) * i / n + -α)| := by
        apply Finset.sum_le_sum; intro i _
        calc (a i : ℝ) * Real.cos (Real.pi * (2 * j + 1) * i / n + -α)
            ≤ |(a i : ℝ) * Real.cos (Real.pi * (2 * j + 1) * i / n + -α)| := le_abs_self _
          _ = |(a i : ℝ)| * |Real.cos (Real.pi * (2 * j + 1) * i / n + -α)| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right (hM i) (abs_nonneg _)
    _ = M * ∑ i ∈ Finset.range n, |Real.cos (Real.pi * ((2 * j + 1 : ℕ) : ℝ) * i / n + -α)| := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => |Real.cos (Real.pi * (2 * j + 1) * i / n + -α)|) n]
        push_cast; rfl
    _ ≤ M * (1 / Real.sin (Real.pi / (2 * n))) := by
        rw [cos_odd_reindex n _ hn0 (coprime_odd n j hn)]
        exact mul_le_mul_of_nonneg_left (cosAbsSum_le n hn0 _) hM0
    _ = M / Real.sin (Real.pi / (2 * n)) := by ring

/-- Long spectrum: `|F(ζ)|² + |G(ζ)|² ≤ c_*` at every root (`|F_i|, |G_i| ≤ 127`;
`|Σ_{i<n} ε_i ζ^i| ≤ csc(π/(2n))` for signs `|ε_i| ≤ 1`). -/
theorem long_spectrum_le {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (j : ℕ) :
    diag n F G j ≤ cStar n := by
  have hF := eval_norm_le hK.deg F 127 (fun i => by exact_mod_cast hK.F_small i) j
  have hG := eval_norm_le hK.deg G 127 (fun i => by exact_mod_cast hK.G_small i) j
  unfold diag cStar
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hF 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
  rw [div_pow] at h1 h2
  have : 2 * 127 ^ 2 / Real.sin (Real.pi / (2 * n)) ^ 2 =
      127 ^ 2 / Real.sin (Real.pi / (2 * n)) ^ 2 + 127 ^ 2 / Real.sin (Real.pi / (2 * n)) ^ 2 := by ring
  rw [this]
  exact add_le_add h1 h2

theorem cStar_nonneg (n : ℕ) : 0 ≤ cStar n := by unfold cStar; positivity
/-- Coefficient norm of `B`: `‖B‖₂² ≤ c_* S_* − q²` (Parseval and `|B|² = ac − q²`). -/
theorem cross_sqNorm_le {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) :
    (sqNorm (crossPoly f g F G) : ℝ) ≤ cStar n * 16822 - qR ^ 2 := by
  have hn0 := KeyCondition.keyCond_n_pos hK
  have h2 := KeyCondition.deg_two_dvd hK.deg
  have hP := KeyCondition.parseval hn0 h2 (crossPoly f g F G)
  have hD := KeyCondition.diag_sum hn0 h2 f g
  have hsum : ∑ j : Fin (n / 2), Complex.normSq (eval (crossPoly f g F G) (zeta n j)) ≤
      ∑ j : Fin (n / 2), (diag n f g j * cStar n - (q : ℝ) ^ 2) := by
    apply Finset.sum_le_sum; intro j _
    have e := KeyCondition.gram_det hn0 hK.ntru j
    have c := long_spectrum_le hK j
    have a0 := KeyCondition.diag_nonneg n f g j
    nlinarith
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hD, hP, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by rcases hK.deg with h | h <;> subst h <;> norm_num
  have hS : (sqNorm f : ℝ) + sqNorm g ≤ 16822 := by exact_mod_cast hK.norm_le
  have hc := cStar_nonneg n
  have hq : ((q : ℕ) : ℝ) = qR := by unfold qR q; norm_num
  rw [hq] at hsum
  have h3 : (sqNorm (crossPoly f g F G) : ℝ) ≤ ((sqNorm f : ℝ) + sqNorm g) * cStar n - qR ^ 2 := by
    have : ((n / 2 : ℕ) : ℝ) * (sqNorm (crossPoly f g F G) : ℝ) ≤
        ((n / 2 : ℕ) : ℝ) * (((sqNorm f : ℝ) + sqNorm g) * cStar n - qR ^ 2) := by linarith
    exact le_of_mul_le_mul_left this hN
  nlinarith

/-! ## F. The root: diagonal, multiplier, ranges -/

/-- `k = log₂ n − 1`. -/
def stages (n : ℕ) : ℕ := Nat.log2 n - 1

/-- `N = n/2`. -/
def halfN (n : ℕ) : ℕ := n / 2

/-- `E_∞ = t√(nS_*) + √2 f_∞`. -/
noncomputable def EInf (n : ℕ) : ℝ :=
  tErr (stages n) * Real.sqrt (n * 16822) + Real.sqrt 2 * fInf (stages n)

/-- `E_2 = t√(NS_*) + √(2N) f_2`. -/
noncomputable def ETwo (n : ℕ) : ℝ :=
  tErr (stages n) * Real.sqrt (halfN n * 16822) + Real.sqrt (2 * halfN n) * fTwo (stages n)

/-- `B_2 = √(c_* S_* − q²)`. -/
noncomputable def BTwo (n : ℕ) : ℝ := Real.sqrt (cStar n * 16822 - qR ^ 2)

/-- `E_B = t√n B_2 + f_∞`. -/
noncomputable def EB (n : ℕ) : ℝ := tErr (stages n) * Real.sqrt n * BTwo n + fInf (stages n)

/-- `E_{B,2} = √N (t B_2 + f_2)`. -/
noncomputable def EBTwo (n : ℕ) : ℝ := Real.sqrt (halfN n) * (tErr (stages n) * BTwo n + fTwo (stages n))

/-- `a_min = q/U_N`. -/
noncomputable def aMin (n : ℕ) : ℝ := qR / uTop (halfN n)

/-- `a_max = q U_N`. -/
noncomputable def aMax (n : ℕ) : ℝ := qR * uTop (halfN n)

/-- `r = E_∞/√a_min`. -/
noncomputable def rRel (n : ℕ) : ℝ := EInf n / Real.sqrt (aMin n)

/-- `η_n = 2r + r² + 2u/a_min`. -/
noncomputable def eta (n : ℕ) : ℝ := 2 * rRel n + rRel n ^ 2 + 2 * u / aMin n

/-- `I_1 = N S_*/q²`. -/
noncomputable def IOne (n : ℕ) : ℝ := halfN n * 16823 / qR ^ 2

/-- `b_n^log`. -/
noncomputable def logErr (n : ℕ) : ℝ :=
  ((2 + rRel n) * (ETwo n / Real.sqrt (aMin n))
      + 2 * u * Real.sqrt (IOne n / aMin n)) / (1 - eta n)

/-- Cap on the gain of the corrected self-adjoint transform of `A` (sup over outputs of the
accumulated error in units of `2u`): `2696` at `n = 512`, `8200` at `n = 1024`. -/
noncomputable def gainCap (n : ℕ) : ℝ := if n = 512 then 2696 else 8200

/-- Strict upper bound for the maximum absolute error `d_A` on the Gram diagonal. -/
noncomputable def dAMax (n : ℕ) : ℝ := 2 * u * gainCap n

theorem dAMax_nonneg (n : ℕ) : 0 ≤ dAMax n := by
  unfold dAMax gainCap u; split_ifs <;> positivity

/-- `η_A = d_A / a_min`: relative error of the Gram words. -/
noncomputable def etaA (n : ℕ) : ℝ := dAMax n / aMin n

/-- Bound on `‖B′_j/a′_j − B_j/a_j‖` (`B′/a′ − B/a = (ΔB − (B/a) Δa)/a′`, `a′ ≥ a_min (1 − η_A)`). -/
noncomputable def quotBound (n : ℕ) : ℝ :=
  (EB n + dAMax n * Real.sqrt (cStar n / aMin n)) / (aMin n * (1 - etaA n))

/-- `e_0`: the quotient error and the Newton root division, whose component error is
`5u |q′| + 3u` (`Math.NewtonRoot.newton_root_err`), with `|q′| ≤ √(c_*/a_min) + quotBound`. -/
noncomputable def e0Bound (n : ℕ) : ℝ :=
  quotBound n + 5 * u * (Real.sqrt (cStar n / aMin n) + quotBound n) + 3 * u

/-- Bound on `J_root`: the quotient error, `5u ‖q′‖ + 3√2 u` per slot from the division, and
`(a_j/q) ‖q′_j‖ ≤ ‖B′_j‖/(q (1 − η_A))` with `‖B‖₂ ≤ √(N c_* S_*)`. -/
noncomputable def JBound (n : ℕ) : ℝ :=
  2 * ((EBTwo n + dAMax n * Real.sqrt (cStar n * IOne n)
          + 5 * u * (Real.sqrt (halfN n * cStar n * 16822) + EBTwo n)) / (qR * (1 - etaA n))
        + 3 * u * Real.sqrt (2 * hSum (halfN n))) ^ 2

/-- The ideal root of slot `j` and the ideal values there. -/
noncomputable def slotRoot (n j : ℕ) : ℂ := rootAt (n / 2) j

/-- Ideal Gram diagonal at slot `j`: `|f(z)|² + |g(z)|²`, `z = rootAt (n/2) j`. -/
noncomputable def slotDiag {n : ℕ} (f g : Poly n) (j : ℕ) : ℝ :=
  Complex.normSq (eval f (slotRoot n j)) + Complex.normSq (eval g (slotRoot n j))

/-- Ideal root multiplier at slot `j`: `ℓ = B(z)/a`. -/
noncomputable def slotMult {n : ℕ} (f g B : Poly n) (j : ℕ) : ℂ :=
  eval B (slotRoot n j) / (slotDiag f g j : ℂ)

theorem eval_conj {n : ℕ} (a : Poly n) (z : ℂ) : eval a ((starRingEnd ℂ) z) = (starRingEnd ℂ) (eval a z) := by
  unfold eval
  rw [map_sum]
  congr 1; ext i
  rw [map_mul, map_pow, map_intCast]

theorem slotDiag_kOf {n : ℕ} (hn : n = 512 ∨ n = 1024) (f g : Poly n) (j : ℕ) (hj : j < n / 2) :
    slotDiag f g j = diag n f g (kOf n j) := by
  obtain ⟨h0, hk, hinv, h4, h5, _, _⟩ := zeta_facts n hn j hj
  have ha : aOf n j < 2048 := Nat.mod_lt _ (by norm_num)
  unfold slotDiag diag slotRoot
  rw [rootAt_eq_aOf]
  by_cases hlt : aOf n j < 1024
  · rw [zeta_cis n hn, ← h4 hlt]
  · have hgt : 1024 < aOf n j := by omega
    have e : cis1024 (aOf n j) = (starRingEnd ℂ) (zeta n (kOf n j)) := by
      rw [zeta_cis n hn, ← h5 hgt, cis1024_conj _ (by omega), show 2048 - (2048 - aOf n j) = aOf n j by omega]
    rw [e, eval_conj, eval_conj, Complex.normSq_conj, Complex.normSq_conj]

/-- Sums over the slot order equal sums over the `ζ_k` order of `KeyDomain`. -/
theorem slotDiag_sum {n : ℕ} (hn : n = 512 ∨ n = 1024) (f g : Poly n) (φ : ℝ → ℝ) :
    ∑ j ∈ Finset.range (n / 2), φ (slotDiag f g j) = ∑ k : Fin (n / 2), φ (diag n f g k) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => φ (diag n f g k)) (n / 2)]
  apply Finset.sum_nbij' (kOf n) (jOfK n)
  · intro j hj; rw [Finset.mem_range] at hj ⊢; exact (zeta_facts n hn j hj).2.1
  · intro k hk; rw [Finset.mem_range] at hk ⊢; exact (zeta_facts n hn k hk).2.2.2.2.2.1
  · intro j hj; rw [Finset.mem_range] at hj; exact (zeta_facts n hn j hj).2.2.1
  · intro k hk; rw [Finset.mem_range] at hk; exact (zeta_facts n hn k hk).2.2.2.2.2.2
  · intro j hj; rw [Finset.mem_range] at hj; rw [slotDiag_kOf hn f g j hj]

theorem lanePoly_extend {n : ℕ} (a : Poly n) (z : ℂ) : lanePoly (extend a) 0 1 n z = eval a z := by
  unfold lanePoly eval
  simp only [zero_add, mul_one]
  rw [← Fin.sum_univ_eq_sum_range (fun k => ((extend a k : ℤ) : ℂ) * z ^ k) n]
  apply Finset.sum_congr rfl; intro i _
  simp [extend, i.isLt]

theorem sq_extend {n : ℕ} (a : Poly n) :
    ∑ k ∈ Finset.range n, ((extend a k : ℤ) : ℝ) ^ 2 = (sqNorm a : ℝ) := by
  unfold sqNorm
  rw [← Fin.sum_univ_eq_sum_range (fun k => ((extend a k : ℤ) : ℝ) ^ 2) n]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  simp [extend, i.isLt]

theorem abs_extend_sq {n : ℕ} (a : Poly n) :
    (∑ k ∈ Finset.range n, |((extend a k : ℤ) : ℝ)|) ^ 2 ≤ n * (sqNorm a : ℝ) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ))
    (fun k => |((extend a k : ℤ) : ℝ)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sq_abs] at h
  rw [sq_extend] at h
  exact h

theorem stages_eq (n : ℕ) (hn : n = 512 ∨ n = 1024) : stages n = fftDepth n + 3 ∧ 2 ^ (fftDepth n + 3) = n / 2 ∧
    fftDepth n ≤ 6 := by
  rcases hn with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Error of the cross transform (`E_B`, `E_{B,2}`). -/
theorem cross_error (T : Table126) (hT : TwiddleClose T) {n : ℕ} {f g F G : Poly n}
    (hK : KeyCond n f g F G) :
    let ZB := fftTo T (extend (crossPoly f g F G)) (fftDepth n) 0 1
    (∀ j < n / 2, ‖toC (ZB.getD j (0, 0)) - eval (crossPoly f g F G) (slotRoot n j)‖ ≤ EB n) ∧
    Real.sqrt (∑ j ∈ Finset.range (n / 2),
      ‖toC (ZB.getD j (0, 0)) - eval (crossPoly f g F G) (slotRoot n j)‖ ^ 2) ≤ EBTwo n := by
  dsimp only
  obtain ⟨hst, hL, hd⟩ := stages_eq n hK.deg
  have hn2 : 2 * (n / 2) = n := by rcases hK.deg with h | h <;> subst h <;> decide
  have hp : ∀ i, |extend (crossPoly f g F G) i| < 2 ^ 63 := by
    intro i; unfold extend; split_ifs with h
    · have := KeyCondition.cross_coeff_abs_le hK ⟨i, h⟩; linarith
    · simp
  obtain ⟨_, m, l⟩ := fft_q64_error T hT (fftDepth n) hd (extend (crossPoly f g F G)) hp 0 1
  rw [hL] at m l
  simp only [hn2, lanePoly_extend, zero_add, mul_one] at m l
  have hB := cross_sqNorm_le hK
  have hb0 : 0 ≤ BTwo n := Real.sqrt_nonneg _
  have hB0 : (0 : ℝ) ≤ sqNorm (crossPoly f g F G) := by unfold sqNorm; push_cast; positivity
  have hBT : BTwo n ^ 2 = cStar n * 16822 - qR ^ 2 := Real.sq_sqrt (by linarith)
  have nB := sq_extend (crossPoly f g F G)
  have aB := abs_extend_sq (crossPoly f g F G)
  have ht := tErr_nonneg (fftDepth n + 3)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  set A := ∑ k ∈ Finset.range n, |((extend (crossPoly f g F G) k : ℤ) : ℝ)|
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hA : A ≤ Real.sqrt n * BTwo n := by
    rw [← Real.sqrt_sq hb0, ← Real.sqrt_mul hn0]
    apply Real.le_sqrt_of_sq_le
    calc A ^ 2 ≤ n * (sqNorm (crossPoly f g F G) : ℝ) := aB
      _ ≤ n * BTwo n ^ 2 := by rw [hBT]; exact mul_le_mul_of_nonneg_left hB hn0
  constructor
  · intro j hj
    have e := m j hj
    unfold EB; rw [hst]
    have := mul_le_mul_of_nonneg_left hA ht
    calc _ ≤ _ := e
      _ ≤ tErr (fftDepth n + 3) * (Real.sqrt n * BTwo n) + fInf (fftDepth n + 3) := by linarith
      _ = _ := by ring
  · rw [nB] at l
    unfold EBTwo halfN; rw [hst]
    have hN0 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by positivity
    have hs : Real.sqrt (((n / 2 : ℕ) : ℝ) * (sqNorm (crossPoly f g F G) : ℝ)) ≤
        Real.sqrt ((n / 2 : ℕ) : ℝ) * BTwo n := by
      rw [← Real.sqrt_sq hb0, ← Real.sqrt_mul hN0]
      apply Real.sqrt_le_sqrt; rw [hBT]; exact mul_le_mul_of_nonneg_left hB hN0
    have := mul_le_mul_of_nonneg_left hs ht
    calc _ ≤ _ := l
      _ ≤ tErr (fftDepth n + 3) * (Real.sqrt ((n / 2 : ℕ) : ℝ) * BTwo n) +
          Real.sqrt ((n / 2 : ℕ) : ℝ) * fTwo (fftDepth n + 3) := by linarith
      _ = _ := by ring

theorem sqrt_le_wit {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : Real.sqrt x ≤ y :=
  calc Real.sqrt x ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt h
    _ = y := Real.sqrt_sq hy

theorem le_sqrt_wit {x y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 ≤ x) : y ≤ Real.sqrt x := by
  rw [← Real.sqrt_sq hy]; exact Real.sqrt_le_sqrt h

/-- `η_n` from upper bounds of its ingredients. -/
theorem eta_le_of (n k N : ℕ) (hk : stages n = k) (hN : halfN n = N) (T FI W UW ell bnd : ℝ)
    (ht : tErr k ≤ T) (hf : fInf k ≤ Real.sqrt 2 * FI) (hW : Real.sqrt ((n : ℝ) * 16822) ≤ W)
    (hU : uTop N ≤ UW) (hell : ell ^ 2 ≤ 12289 / UW) (hell0 : 0 < ell) (hT0 : 0 ≤ T) (hFI : 0 ≤ FI)
    (hfin : 2 * ((T * W + 2 * FI) / ell) + ((T * W + 2 * FI) / ell) ^ 2 + 2 * u * UW / 12289 ≤ bnd) :
    eta n ≤ bnd := by
  have hA := uTop_pos N
  have hUW : 0 < UW := lt_of_lt_of_le hA hU
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hte := tErr_nonneg k
  have hfi := fInf_nonneg k
  have hW0 : 0 ≤ W := le_trans (Real.sqrt_nonneg _) hW
  have hE : EInf n ≤ T * W + 2 * FI := by
    unfold EInf; rw [hk]
    have h1 : tErr k * Real.sqrt ((n : ℝ) * 16822) ≤ T * W := mul_le_mul ht hW (Real.sqrt_nonneg _) hT0
    have h2 : Real.sqrt 2 * fInf k ≤ Real.sqrt 2 * (Real.sqrt 2 * FI) :=
      mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)
    rw [← mul_assoc, hs2] at h2
    linarith
  have hE0 : 0 ≤ EInf n := by
    unfold EInf
    exact add_nonneg (mul_nonneg (tErr_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (fInf_nonneg _))
  have hsa : ell ≤ Real.sqrt (aMin n) := by
    apply le_sqrt_wit hell0.le
    unfold aMin qR; rw [hN]
    calc ell ^ 2 ≤ 12289 / UW := hell
      _ ≤ 12289 / uTop N := div_le_div_of_nonneg_left (by norm_num) hA hU
  have hr : rRel n ≤ (T * W + 2 * FI) / ell := by
    unfold rRel
    exact div_le_div₀ (by positivity) hE hell0 hsa
  have hr0 : 0 ≤ rRel n := by unfold rRel; positivity
  have ham : 2 * u / aMin n ≤ 2 * u * UW / 12289 := by
    unfold aMin qR; rw [hN, div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hU (by unfold u; positivity)
  unfold eta
  have : rRel n ^ 2 ≤ ((T * W + 2 * FI) / ell) ^ 2 := pow_le_pow_left₀ hr0 hr 2
  linarith

/-- The root error parameter of `Math/TreeError.lean` dominates `η_n`. -/
theorem eta_le_etaRootBound (n : ℕ) (hn : n = 512 ∨ n = 1024) : eta n ≤ etaRootBound n := by
  rcases hn with rfl | rfl
  · have hk : stages 512 = 8 := by decide
    have hN : halfN 512 = 256 := by decide
    have ht : tErr 8 ≤ (106989935035894681975869 / 348449143727040986586495598010130648530944 : ℝ) := by unfold tErr tau u; norm_num
    have hf : fInf 8 ≤ Real.sqrt 2 * (4797924346595559537580581 / 696898287454081973172991196020261297061888 : ℝ) := by
      unfold fInf tau u
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
      simp only [show 8 - 1 = 7 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have hW : Real.sqrt ((512 : ℕ) * 16822) ≤ (4090469773237648774775483888718049167322031431 / 1393796574908163946345982392040522594123776 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
    have htT : tTop 256 = (17046226945 / 206737847 : ℝ) := by unfold tTop sRatio; norm_num
    have hU : uTop 256 ≤ (47516198042988308879505299385157187796295316180179651 / 288150503052488036990591916830367577864004301750272 : ℝ) := by
      unfold uTop; rw [htT]
      have := sqrt_le_wit (x := (17046226945 / 206737847 : ℝ) ^ 2 - 1) (y := (114914736980597721503914472135624388215967573 / 1393796574908163946345982392040522594123776 : ℝ)) (by norm_num) (by norm_num)
      linarith
    have hb : etaRootBound 512 = (5299 / 25000000000000000000 : ℝ) := by unfold etaRootBound; norm_num
    rw [hb]
    exact eta_le_of 512 8 256 hk hN _ _ _ _ (1504030097983310788833486058010584557250875 / 174224571863520493293247799005065324265472 : ℝ) _ ht hf hW hU (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by unfold u; norm_num)
  · have hk : stages 1024 = 9 := by decide
    have hN : halfN 1024 = 512 := by decide
    have ht : tErr 9 ≤ (481454707661526068900649 / 1393796574908163946345982392040522594123776 : ℝ) := by unfold tErr tau u; norm_num
    have hf : fInf 9 ≤ Real.sqrt 2 * (4816813812527038118527439 / 348449143727040986586495598010130648530944 : ℝ) := by
      unfold fInf tau u
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
      simp only [show 9 - 1 = 8 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have hW : Real.sqrt ((1024 : ℕ) * 16822) ≤ (361549864361867597871756624968424245262455545 / 87112285931760246646623899502532662132736 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
    have htT : tTop 512 = (33941434369 / 206737847 : ℝ) := by unfold tTop sRatio; norm_num
    have hU : uTop 512 ≤ (47307016184523758240677377681313372055164143752537347 / 144075251526244018495295958415183788932002150875136 : ℝ) := by
      unfold uTop; rw [htT]
      have := sqrt_le_wit (x := (33941434369 / 206737847 : ℝ) ^ 2 - 1) (y := (114411991042126596428569164300994482382837525 / 696898287454081973172991196020261297061888 : ℝ)) (by norm_num) (by norm_num)
      linarith
    have hb : etaRootBound 1024 = (23887 / 50000000000000000000 : ℝ) := by unfold etaRootBound; norm_num
    rw [hb]
    exact eta_le_of 1024 9 512 hk hN _ _ _ _ (4263434393726390697153100075398478718436523 / 696898287454081973172991196020261297061888 : ℝ) _ ht hf hW hU (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by unfold u; norm_num)

/-! ## G. Numerical values (paper's printed constants)

Witness method of `eta_le_etaRootBound`: rational upper bounds of the atoms (`tErr`, `fInf`, `fTwo`,
square roots, `U_N`, `c_*` through `π > 3.14159265358979323846` and `sin x ≥ x − x³/6`), combined by the
monotone lemmas below, then compared with `2^(-k/100)` by `Cert.ExpPoly.le_two_rpow_of_nat`
(`decide +kernel`). Rationals generated by a Python witness search (Python only finds witnesses). -/

/-! #### Monotone combination lemmas for the numerical bounds (witness method of
`eta_le_etaRootBound`: rational upper bounds of the atoms, then exact rational arithmetic). -/

theorem EInf_nonneg (n : ℕ) : 0 ≤ EInf n := by
  unfold EInf
  exact add_nonneg (mul_nonneg (tErr_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (fInf_nonneg _))

theorem ETwo_nonneg (n : ℕ) : 0 ≤ ETwo n := by
  unfold ETwo
  exact add_nonneg (mul_nonneg (tErr_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (fTwo_nonneg _))

theorem EB_nonneg (n : ℕ) : 0 ≤ EB n := by
  unfold EB
  exact add_nonneg (mul_nonneg (mul_nonneg (tErr_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (fInf_nonneg _)

theorem EBTwo_nonneg (n : ℕ) : 0 ≤ EBTwo n := by
  unfold EBTwo
  exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (tErr_nonneg _) (Real.sqrt_nonneg _)) (fTwo_nonneg _))

theorem rRel_nonneg (n : ℕ) : 0 ≤ rRel n := by
  unfold rRel; exact div_nonneg (EInf_nonneg n) (Real.sqrt_nonneg _)

theorem aMin_pos (n : ℕ) : 0 < aMin n := by unfold aMin qR; exact div_pos (by norm_num) (uTop_pos _)

theorem eta_nonneg (n : ℕ) : 0 ≤ eta n := by
  unfold eta
  have := rRel_nonneg n
  have := aMin_pos n
  have : 0 ≤ 2 * u / aMin n := div_nonneg (by unfold u; positivity) this.le
  positivity

theorem EInf_le_of (n k : ℕ) (hk : stages n = k) (T W X : ℝ) (ht : tErr k ≤ T) (hT0 : 0 ≤ T)
    (hW : Real.sqrt ((n : ℝ) * 16822) ≤ W) (hX : Real.sqrt 2 * fInf k ≤ X) : EInf n ≤ T * W + X := by
  unfold EInf; rw [hk]
  have := mul_le_mul ht hW (Real.sqrt_nonneg _) hT0
  linarith

theorem ETwo_le_of (n k N : ℕ) (hk : stages n = k) (hN : halfN n = N) (T W R F : ℝ) (ht : tErr k ≤ T)
    (hT0 : 0 ≤ T) (hW : Real.sqrt ((N : ℝ) * 16822) ≤ W) (hR : Real.sqrt (2 * (N : ℝ)) ≤ R)
    (hF : fTwo k ≤ F) (hR0 : 0 ≤ R) : ETwo n ≤ T * W + R * F := by
  unfold ETwo; rw [hk, hN]
  have := mul_le_mul ht hW (Real.sqrt_nonneg _) hT0
  have := mul_le_mul hR hF (fTwo_nonneg _) hR0
  linarith

theorem EB_le_of (n k : ℕ) (hk : stages n = k) (T W B F : ℝ) (ht : tErr k ≤ T) (hT0 : 0 ≤ T)
    (hW : Real.sqrt (n : ℝ) ≤ W) (hB : BTwo n ≤ B) (hW0 : 0 ≤ W) (hF : fInf k ≤ F) :
    EB n ≤ T * W * B + F := by
  unfold EB; rw [hk]
  have h1 := mul_le_mul ht hW (Real.sqrt_nonneg _) hT0
  have h2 := mul_le_mul h1 hB (Real.sqrt_nonneg _) (mul_nonneg hT0 hW0)
  linarith

theorem EBTwo_le_of (n k N : ℕ) (hk : stages n = k) (hN : halfN n = N) (T W B F : ℝ) (ht : tErr k ≤ T)
    (hT0 : 0 ≤ T) (hW : Real.sqrt (N : ℝ) ≤ W) (hB : BTwo n ≤ B) (hW0 : 0 ≤ W) (hF : fTwo k ≤ F) :
    EBTwo n ≤ W * (T * B + F) := by
  unfold EBTwo; rw [hk, hN]
  have h1 := mul_le_mul ht hB (Real.sqrt_nonneg _) hT0
  have h2 : tErr k * BTwo n + fTwo k ≤ T * B + F := by linarith
  exact mul_le_mul hW h2 (add_nonneg (mul_nonneg (tErr_nonneg _) (Real.sqrt_nonneg _)) (fTwo_nonneg _)) hW0

/-- `c_*` from a lower bound of `π/(2n)` (`sin x ≥ x − x³/6`, increasing on `[0, 1]`). -/
theorem cStar_le_of (n : ℕ) (_hn : 0 < n) (x0 : ℝ) (hx0 : 0 < x0) (hx : x0 ≤ Real.pi / (2 * n))
    (hx1 : Real.pi / (2 * n) ≤ 1) (C : ℝ) (hs0 : 0 < x0 - x0 ^ 3 / 6)
    (hC : 2 * 127 ^ 2 ≤ C * (x0 - x0 ^ 3 / 6) ^ 2) : cStar n ≤ C := by
  set x := Real.pi / (2 * n)
  have hsin := Real.sin_ge_sub_cube (le_trans hx0.le hx)
  have hmono : x0 - x0 ^ 3 / 6 ≤ x - x ^ 3 / 6 := by
    have h1 : 0 ≤ x - x0 := by linarith
    have h2 : 0 ≤ 1 - (x ^ 2 + x * x0 + x0 ^ 2) / 6 := by nlinarith
    nlinarith [mul_nonneg h1 h2]
  have hs : x0 - x0 ^ 3 / 6 ≤ Real.sin x := le_trans hmono hsin
  have hsp : 0 < Real.sin x := lt_of_lt_of_le hs0 hs
  unfold cStar
  rw [div_le_iff₀ (pow_pos hsp 2)]
  calc (2 : ℝ) * 127 ^ 2 ≤ C * (x0 - x0 ^ 3 / 6) ^ 2 := hC
    _ ≤ C * Real.sin x ^ 2 := by
        have hC0 : 0 ≤ C := by
          by_contra! h; nlinarith [sq_nonneg (x0 - x0 ^ 3 / 6)]
        gcongr

theorem aMin_etaA (n : ℕ) : aMin n * (1 - etaA n) = aMin n - dAMax n := by
  unfold etaA; have := aMin_pos n; field_simp

theorem e0Bound_le_of (n : ℕ) (EBu SCA A : ℝ) (hEB : EB n ≤ EBu) (hSCA : Real.sqrt (cStar n / aMin n) ≤ SCA)
    (hA : A ≤ aMin n) (hdA : dAMax n < A) :
    e0Bound n ≤ (EBu + dAMax n * SCA) / (A - dAMax n) * (1 + 5 * u) + 5 * u * SCA + 3 * u := by
  have hd0 := dAMax_nonneg n
  have hb0 := EB_nonneg n
  have hs0 := Real.sqrt_nonneg (cStar n / aMin n)
  have hu : (0 : ℝ) ≤ u := by unfold u; positivity
  have hq : quotBound n ≤ (EBu + dAMax n * SCA) / (A - dAMax n) := by
    unfold quotBound; rw [aMin_etaA]
    have : dAMax n * Real.sqrt (cStar n / aMin n) ≤ dAMax n * SCA := mul_le_mul_of_nonneg_left hSCA hd0
    apply div_le_div₀ (by nlinarith) (by linarith) (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 5 * u)
  have h2 := mul_le_mul_of_nonneg_left hSCA (by positivity : (0 : ℝ) ≤ 5 * u)
  unfold e0Bound
  nlinarith

theorem logErr_le_of (n : ℕ) (R E2 SA SIA H : ℝ) (hR : rRel n ≤ R) (hE2 : ETwo n ≤ E2)
    (hSA : SA ≤ Real.sqrt (aMin n)) (hSA0 : 0 < SA) (hSIA : Real.sqrt (IOne n / aMin n) ≤ SIA)
    (hH : eta n ≤ H) (hH1 : H < 1) :
    logErr n ≤ ((2 + R) * (E2 / SA) + 2 * u * SIA) / (1 - H) := by
  unfold logErr
  have r0 := rRel_nonneg n
  have e0 := ETwo_nonneg n
  have hu : (0 : ℝ) ≤ u := by unfold u; positivity
  have hm0 : 0 ≤ (ETwo n / Real.sqrt (aMin n)) :=
    div_nonneg e0 (Real.sqrt_nonneg _)
  have hm : (ETwo n / Real.sqrt (aMin n)) ≤ E2 / SA :=
    div_le_div₀ (le_trans e0 hE2) hE2 hSA0 hSA
  have h1 : (2 + rRel n) * (ETwo n / Real.sqrt (aMin n)) ≤
      (2 + R) * (E2 / SA) := mul_le_mul (by linarith) hm hm0 (by linarith)
  have h3 : 2 * u * Real.sqrt (IOne n / aMin n) ≤ 2 * u * SIA := mul_le_mul_of_nonneg_left hSIA (by positivity)
  have hnum0 : 0 ≤ (2 + rRel n) * (ETwo n / Real.sqrt (aMin n)) +
      2 * u * Real.sqrt (IOne n / aMin n) := by positivity
  have := div_le_div₀ (by linarith) (by linarith : (2 + rRel n) * (ETwo n / Real.sqrt (aMin n)) + 2 * u * Real.sqrt (IOne n / aMin n) ≤ (2 + R) * (E2 / SA) + 2 * u * SIA)
    (by linarith : (0 : ℝ) < 1 - H) (by linarith : 1 - H ≤ 1 - eta n)
  exact this

theorem JBound_le_of (n : ℕ) (EBT SCI SNC SH A : ℝ) (hEBT : EBTwo n ≤ EBT)
    (hSCI : Real.sqrt (cStar n * IOne n) ≤ SCI) (hSNC : Real.sqrt (halfN n * cStar n * 16822) ≤ SNC)
    (hSH : Real.sqrt (2 * hSum (halfN n)) ≤ SH) (hA : A ≤ aMin n) (hdA : dAMax n < A) :
    JBound n ≤ 2 * ((EBT + dAMax n * SCI + 5 * u * (SNC + EBT)) / (qR * (1 - dAMax n / A)) + 3 * u * SH) ^ 2 := by
  have hd0 := dAMax_nonneg n
  have b0 := EBTwo_nonneg n
  have hu : (0 : ℝ) ≤ u := by unfold u; positivity
  have hq : (0 : ℝ) < qR := by unfold qR; norm_num
  have hA0 : 0 < A := lt_of_le_of_lt hd0 hdA
  have he : etaA n ≤ dAMax n / A := div_le_div_of_nonneg_left hd0 hA0 hA
  have h1 : 0 < 1 - dAMax n / A := by rw [sub_pos, div_lt_one hA0]; exact hdA
  have hs1 := Real.sqrt_nonneg (cStar n * IOne n)
  have hs2 := Real.sqrt_nonneg (halfN n * cStar n * 16822)
  have hs3 := Real.sqrt_nonneg (2 * hSum (halfN n))
  have k1 : dAMax n * Real.sqrt (cStar n * IOne n) ≤ dAMax n * SCI := mul_le_mul_of_nonneg_left hSCI hd0
  have k2 : 5 * u * (Real.sqrt (halfN n * cStar n * 16822) + EBTwo n) ≤ 5 * u * (SNC + EBT) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hnum0 : 0 ≤ EBTwo n + dAMax n * Real.sqrt (cStar n * IOne n) +
      5 * u * (Real.sqrt (halfN n * cStar n * 16822) + EBTwo n) := by positivity
  have hd := div_le_div₀ (by linarith) (by linarith : EBTwo n + dAMax n * Real.sqrt (cStar n * IOne n) +
      5 * u * (Real.sqrt (halfN n * cStar n * 16822) + EBTwo n) ≤ EBT + dAMax n * SCI + 5 * u * (SNC + EBT))
    (mul_pos hq h1) (mul_le_mul_of_nonneg_left (by linarith : 1 - dAMax n / A ≤ 1 - etaA n) hq.le)
  have h4 : 3 * u * Real.sqrt (2 * hSum (halfN n)) ≤ 3 * u * SH := mul_le_mul_of_nonneg_left hSH (by positivity)
  have hin0 : 0 ≤ (EBTwo n + dAMax n * Real.sqrt (cStar n * IOne n) +
      5 * u * (Real.sqrt (halfN n * cStar n * 16822) + EBTwo n)) / (qR * (1 - etaA n)) +
      3 * u * Real.sqrt (2 * hSum (halfN n)) := by
    have : 0 ≤ 1 - etaA n := by linarith
    positivity
  unfold JBound
  have := pow_le_pow_left₀ hin0 (add_le_add hd h4) 2
  linarith

/-! #### Witnesses for n = 512 (k = 8, N = 256) -/

theorem n512_k : stages 512 = 8 := by decide
theorem n512_N : halfN 512 = 256 := by decide
theorem n512_t : tErr 8 ≤ (19190378453 / 62500000000000000000000000000 : ℝ) := by unfold tErr tau u; norm_num
theorem n512_fi : fInf 8 ≤ (486820659797 / 50000000000000000000000000000 : ℝ) := by
  have hs : Real.sqrt 2 ≤ (141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  unfold fInf
  simp only [show 8 - 1 = 7 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have h1 : (0 : ℝ) ≤ tau := tau_nonneg
  calc _ ≤ (141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * u * _ := by gcongr
    _ ≤ _ := by unfold tau u; norm_num
theorem n512_sfi : Real.sqrt 2 * fInf 8 ≤
    (1221693063218285854600800682226052818816223526589228973086130228635128668369630460756775102524665947326195944595010078116506881088289 /
      88725430211866075506509253892578678509965986412026130405455346579667881849780019937279180995332466499116518750764914298527173050368000000000000000000 : ℝ) := by
  unfold fInf
  rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  simp only [show 8 - 1 = 7 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero]
  unfold tau u; norm_num
theorem n512_f2 : fTwo 8 ≤ (1908911583253 / 1000000000000000000000000000000 : ℝ) := by
  have hs : Real.sqrt 2 ≤ (141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  unfold fTwo
  simp only [show 8 - 1 = 7 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have h1 : (0 : ℝ) ≤ tau := tau_nonneg
  calc _ ≤ (141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * u *
          (0 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 0 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 1 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 2 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 3 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 4 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 5 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 6) := by gcongr
    _ ≤ _ := by unfold tau u; norm_num
theorem n512_E : EInf 512 ≤ (457439173092459 / 500000000000000000000000000000 : ℝ) := by
  have hW : Real.sqrt ((512 : ℕ) * 16822) ≤ (1467384066970879986050425074155987 / 500000000000000000000000000000 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  have := EInf_le_of 512 8 n512_k _ _ _ n512_t (by norm_num) hW n512_sfi
  linarith
theorem n512_E2 : ETwo 512 ≤ (68037400775867 / 100000000000000000000000000000 : ℝ) := by
  have hW : Real.sqrt ((256 : ℕ) * 16822) ≤ (1037597224360204232712101449654749 / 500000000000000000000000000000 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  have hR : Real.sqrt (2 * (256 : ℕ)) ≤ (5656854249492380195206754896839 / 250000000000000000000000000000 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  have := ETwo_le_of 512 8 256 n512_k n512_N _ _ _ _ n512_t (by norm_num) hW hR n512_f2 (by norm_num)
  linarith
theorem n512_C : cStar 512 ≤ (3427196203434712437360929276093177552017 / 1000000000000000000000000000000 : ℝ) := by
  apply cStar_le_of 512 (by norm_num) (157079632679489661923 / 51200000000000000000000 : ℝ) (by norm_num) _ _ _ (by norm_num) (by norm_num)
  · rw [le_div_iff₀ (by norm_num)]; push_cast; nlinarith [Real.pi_gt_d20]
  · rw [div_le_iff₀ (by norm_num)]; push_cast; nlinarith [Real.pi_lt_d2]
theorem n512_B2 : BTwo 512 ≤ (7592900862954667382062689867902097397 / 1000000000000000000000000000000 : ℝ) := by
  unfold BTwo; apply sqrt_le_wit (by norm_num); have := n512_C; unfold qR; nlinarith
theorem n512_U : uTop 256 ≤ (34091200178275018481952589547800337564347 / 206737847000000000000000000000000000000 : ℝ) := by
  have htT : tTop 256 = (17046226945 / 206737847 : ℝ) := by unfold tTop sRatio; norm_num
  unfold uTop; rw [htT]
  have := sqrt_le_wit (x := (17046226945 / 206737847 : ℝ) ^ 2 - 1) (y := (82447280363111348847279954249501 / 1000000000000000000000000000000 : ℝ)) (by norm_num) (by norm_num)
  linarith
theorem n512_A : (74523671460590741687597467732699 / 1000000000000000000000000000000 : ℝ) ≤ aMin 512 := by
  unfold aMin qR; rw [n512_N]
  calc (74523671460590741687597467732699 / 1000000000000000000000000000000 : ℝ) ≤ 12289 / (34091200178275018481952589547800337564347 / 206737847000000000000000000000000000000 : ℝ) := by norm_num
    _ ≤ 12289 / uTop 256 := div_le_div_of_nonneg_left (by norm_num) (uTop_pos 256) n512_U
theorem n512_aMax : aMax 512 ≤ 12289 * (34091200178275018481952589547800337564347 / 206737847000000000000000000000000000000 : ℝ) := by
  unfold aMax qR; rw [n512_N]; linarith [n512_U]
theorem n512_SA : (8632709392803092713615611411863 / 1000000000000000000000000000000 : ℝ) ≤ Real.sqrt (aMin 512) :=
  le_sqrt_wit (by norm_num) (le_trans (by norm_num) n512_A)
theorem n512_R : rRel 512 ≤ (105978123965071 / 1000000000000000000000000000000 : ℝ) := by
  unfold rRel
  calc EInf 512 / Real.sqrt (aMin 512) ≤ (457439173092459 / 500000000000000000000000000000 : ℝ) / (8632709392803092713615611411863 / 1000000000000000000000000000000 : ℝ) :=
        div_le_div₀ (by norm_num) n512_E (by norm_num) n512_SA
    _ ≤ _ := by norm_num
theorem n512_H : eta 512 ≤ (5299 / 25000000000000000000 : ℝ) := by
  have := eta_le_etaRootBound 512 (by norm_num)
  unfold etaRootBound at this; norm_num at this ⊢; linarith
theorem n512_I1 : IOne 512 = (4306688 / 151019521 : ℝ) := by unfold IOne qR; rw [n512_N]; norm_num
theorem n512_SIA : Real.sqrt (IOne 512 / aMin 512) ≤ (19561765103003311647203417151 / 1000000000000000000000000000000 : ℝ) := by
  apply sqrt_le_wit (by norm_num)
  rw [n512_I1]
  calc (4306688 / 151019521 : ℝ) / aMin 512 ≤ (4306688 / 151019521 : ℝ) / (74523671460590741687597467732699 / 1000000000000000000000000000000 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) n512_A
    _ ≤ _ := by norm_num
theorem n512_SCA : Real.sqrt (cStar 512 / aMin 512) ≤ (6781446856960679168560697322767707 / 1000000000000000000000000000000 : ℝ) := by
  apply sqrt_le_wit (by norm_num)
  calc cStar 512 / aMin 512 ≤ (3427196203434712437360929276093177552017 / 1000000000000000000000000000000 : ℝ) / (74523671460590741687597467732699 / 1000000000000000000000000000000 : ℝ) := div_le_div₀ (by norm_num) n512_C (by norm_num) n512_A
    _ ≤ _ := by norm_num
theorem n512_SCI : Real.sqrt (cStar 512 * IOne 512) ≤ (9886091936956002531625569657432243 / 1000000000000000000000000000000 : ℝ) := by
  apply sqrt_le_wit (by norm_num)
  rw [n512_I1]
  calc cStar 512 * (4306688 / 151019521 : ℝ) ≤ (3427196203434712437360929276093177552017 / 1000000000000000000000000000000 : ℝ) * (4306688 / 151019521 : ℝ) := by gcongr; exact n512_C
    _ ≤ _ := by norm_num
theorem n512_HS : hSum (halfN 512) ≤ (27327695393255891618750458446510361 / 1000000000000000000000000000000 : ℝ) := by
  rw [n512_N]; unfold hSum
  have hU := n512_U
  have hs : (0 : ℝ) ≤ (256 : ℕ) * (sRatio - 1 / sRatio) := by unfold sRatio; norm_num
  calc _ ≤ (256 : ℕ) * (2 - 1 / sRatio ^ 2) + (256 : ℕ) * (sRatio - 1 / sRatio) * (34091200178275018481952589547800337564347 / 206737847000000000000000000000000000000 : ℝ) := by gcongr
    _ ≤ _ := by unfold sRatio; norm_num
theorem n512_EB : EB 512 ≤ (2637644836883039581 / 50000000000000000000000000000 : ℝ) := by
  have hW : Real.sqrt (512 : ℕ) ≤ (5656854249492380195206754896839 / 250000000000000000000000000000 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  have := EB_le_of 512 8 n512_k _ _ _ _ n512_t (by norm_num) hW n512_B2 (by norm_num) n512_fi
  linarith
theorem n512_EBTwo : EBTwo 512 ≤ (37301954668335182889 / 1000000000000000000000000000000 : ℝ) := by
  have hW : Real.sqrt (256 : ℕ) ≤ (16 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  have := EBTwo_le_of 512 8 256 n512_k n512_N _ _ _ _ n512_t (by norm_num) hW n512_B2 (by norm_num) n512_f2
  linarith
theorem n512_SNC : Real.sqrt (halfN 512 * cStar 512 * 16822) ≤
    (30371643230929401294032404741797729461 / 250000000000000000000000000000 : ℝ) := by
  rw [n512_N]; apply sqrt_le_wit (by norm_num); have := n512_C; push_cast; nlinarith
theorem n512_SH2 : Real.sqrt (2 * hSum (halfN 512)) ≤ (58446231051770878516217610708489 / 250000000000000000000000000000 : ℝ) :=
  sqrt_le_wit (by norm_num) (by linarith [n512_HS])
theorem n512_e0Bound : e0Bound 512 ≤ (((2145247582 : ℕ) : ℝ) / ((1000000000000000000000 : ℕ) : ℝ)) := by
  refine le_trans (e0Bound_le_of 512 _ _ _ n512_EB n512_SCA n512_A (by norm_num [dAMax, gainCap, u])) ?_
  norm_num [u, dAMax, gainCap]
theorem e0Bound_512 : e0Bound 512 ≤ (2 : ℝ) ^ (-(3876 : ℝ) / 100) := by
  have h2 := Cert.ExpPoly.le_two_rpow_of_nat 2145247582 1000000000000000000000 3876 (by norm_num) (by decide +kernel)
  push_cast at h2
  have h1 := n512_e0Bound
  push_cast at h1
  linarith
theorem n512_logErr : logErr 512 ≤ (((1576291131 : ℕ) : ℝ) / ((10000000000000000000000000 : ℕ) : ℝ)) := by
  refine le_trans (logErr_le_of 512 _ _ _ _ _ n512_R n512_E2 n512_SA (by norm_num) n512_SIA n512_H (by norm_num)) ?_
  norm_num [u, qR]
theorem logErr_512 : logErr 512 ≤ (2 : ℝ) ^ (-(5249 : ℝ) / 100) := by
  have h2 := Cert.ExpPoly.le_two_rpow_of_nat 1576291131 10000000000000000000000000 5249 (by norm_num) (by decide +kernel)
  push_cast at h2
  have h1 := n512_logErr
  push_cast at h1
  linarith
theorem n512_JBound : JBound 512 ≤ (((1814185057 : ℕ) : ℝ) / ((10000000000000000000000000000000000000 : ℕ) : ℝ)) := by
  refine le_trans (JBound_le_of 512 _ _ _ _ _ n512_EBTwo n512_SCI n512_SNC n512_SH2 n512_A
    (by norm_num [dAMax, gainCap, u])) ?_
  norm_num [u, qR, dAMax, gainCap]
theorem root_magnitude_512 : Real.sqrt (cStar 512 / aMin 512) + e0Bound 512 < 67815 / 10 := by
  have h1 := n512_SCA
  have h2 := n512_e0Bound
  push_cast at h2
  have : (6781446856960679168560697322767707 / 1000000000000000000000000000000 : ℝ) + 2145247582 / 1000000000000000000000 < (67815 / 10 : ℝ) := by norm_num
  linarith

/-! #### Witnesses for n = 1024 (k = 9, N = 512) -/

theorem n1024_k : stages 1024 = 9 := by decide
theorem n1024_N : halfN 1024 = 512 := by decide
theorem n1024_t : tErr 9 ≤ (172713406077 / 500000000000000000000000000000 : ℝ) := by unfold tErr tau u; norm_num
theorem n1024_fi : fInf 9 ≤ (9774745531357 / 500000000000000000000000000000 : ℝ) := by
  have hs : Real.sqrt 2 ≤ (141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  unfold fInf
  simp only [show 9 - 1 = 8 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have h1 : (0 : ℝ) ≤ tau := tau_nonneg
  calc _ ≤ (141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * u * _ := by gcongr
    _ ≤ _ := by unfold tau u; norm_num
theorem n1024_sfi : Real.sqrt 2 * fInf 9 ≤
    (11312492352012924628389286626530793655844580949082736451745727087310366896038319208524507162720912453348196273212304207571488358039983080932827867265139153 /
      409173825987017733751648712103449894027080255755383098685411421012016724550584319360408761540738019643860835515945008876152157068235674131666065948672000000000000000000000 : ℝ) := by
  unfold fInf
  rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  simp only [show 9 - 1 = 8 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero]
  unfold tau u; norm_num
theorem n1024_f2 : fTwo 9 ≤ (2776273321241 / 1000000000000000000000000000000 : ℝ) := by
  have hs : Real.sqrt 2 ≤ (141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  unfold fTwo
  simp only [show 9 - 1 = 8 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have h1 : (0 : ℝ) ≤ tau := tau_nonneg
  calc _ ≤ (141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * u *
          (0 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 0 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 1 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 2 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 3 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 4 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 5 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 6 +
            ((141421356237309504880168872421 / 100000000000000000000000000000 : ℝ) * (1 + tau)) ^ 7) := by gcongr
    _ ≤ _ := by unfold tau u; norm_num
theorem n1024_E : EInf 1024 ≤ (1461302761440717 / 1000000000000000000000000000000 : ℝ) := by
  have hW : Real.sqrt ((1024 : ℕ) * 16822) ≤ (1037597224360204232712101449654749 / 250000000000000000000000000000 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  have := EInf_le_of 1024 9 n1024_k _ _ _ n1024_t (by norm_num) hW n1024_sfi
  linarith
theorem n1024_E2 : ETwo 1024 ≤ (551294173599179 / 500000000000000000000000000000 : ℝ) := by
  have hW : Real.sqrt ((512 : ℕ) * 16822) ≤ (1467384066970879986050425074155987 / 500000000000000000000000000000 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  have hR : Real.sqrt (2 * (512 : ℕ)) ≤ (32 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  have := ETwo_le_of 1024 9 512 n1024_k n1024_N _ _ _ _ n1024_t (by norm_num) hW hR n1024_f2 (by norm_num)
  linarith
theorem n1024_C : cStar 1024 ≤ (1370875255564396678495435819023645461503 / 100000000000000000000000000000 : ℝ) := by
  apply cStar_le_of 1024 (by norm_num) (157079632679489661923 / 102400000000000000000000 : ℝ) (by norm_num) _ _ _ (by norm_num) (by norm_num)
  · rw [le_div_iff₀ (by norm_num)]; push_cast; nlinarith [Real.pi_gt_d20]
  · rw [div_le_iff₀ (by norm_num)]; push_cast; nlinarith [Real.pi_lt_d2]
theorem n1024_B2 : BTwo 1024 ≤ (1898224847026170466788796119955387887 / 125000000000000000000000000000 : ℝ) := by
  unfold BTwo; apply sqrt_le_wit (by norm_num); have := n1024_C; unfold qR; nlinarith
theorem n1024_U : uTop 512 ≤ (1697055977757757681289395929812914807817 / 5168446175000000000000000000000000000 : ℝ) := by
  have htT : tTop 512 = (33941434369 / 206737847 : ℝ) := by unfold tTop sRatio; norm_num
  unfold uTop; rw [htT]
  have := sqrt_le_wit (x := (33941434369 / 206737847 : ℝ) ^ 2 - 1) (y := (4104328892100524202950589544511 / 25000000000000000000000000000 : ℝ)) (by norm_num) (by norm_num)
  linarith
theorem n1024_A : (7485319974947969139425875093071 / 200000000000000000000000000000 : ℝ) ≤ aMin 1024 := by
  unfold aMin qR; rw [n1024_N]
  calc (7485319974947969139425875093071 / 200000000000000000000000000000 : ℝ) ≤ 12289 / (1697055977757757681289395929812914807817 / 5168446175000000000000000000000000000 : ℝ) := by norm_num
    _ ≤ 12289 / uTop 512 := div_le_div_of_nonneg_left (by norm_num) (uTop_pos 512) n1024_U
theorem n1024_aMax : aMax 1024 ≤ 12289 * (1697055977757757681289395929812914807817 / 5168446175000000000000000000000000000 : ℝ) := by
  unfold aMax qR; rw [n1024_N]; linarith [n1024_U]
theorem n1024_SA : (1223545665265336072607789341147 / 200000000000000000000000000000 : ℝ) ≤ Real.sqrt (aMin 1024) :=
  le_sqrt_wit (by norm_num) (le_trans (by norm_num) n1024_A)
theorem n1024_R : rRel 1024 ≤ (14928976528267 / 62500000000000000000000000000 : ℝ) := by
  unfold rRel
  calc EInf 1024 / Real.sqrt (aMin 1024) ≤ (1461302761440717 / 1000000000000000000000000000000 : ℝ) / (1223545665265336072607789341147 / 200000000000000000000000000000 : ℝ) :=
        div_le_div₀ (by norm_num) n1024_E (by norm_num) n1024_SA
    _ ≤ _ := by norm_num
theorem n1024_H : eta 1024 ≤ (23887 / 50000000000000000000 : ℝ) := by
  have := eta_le_etaRootBound 1024 (by norm_num)
  unfold etaRootBound at this; norm_num at this ⊢; linarith
theorem n1024_I1 : IOne 1024 = (8613376 / 151019521 : ℝ) := by unfold IOne qR; rw [n1024_N]; norm_num
theorem n1024_SIA : Real.sqrt (IOne 1024 / aMin 1024) ≤ (7807463584809229339663824839 / 200000000000000000000000000000 : ℝ) := by
  apply sqrt_le_wit (by norm_num)
  rw [n1024_I1]
  calc (8613376 / 151019521 : ℝ) / aMin 1024 ≤ (8613376 / 151019521 : ℝ) / (7485319974947969139425875093071 / 200000000000000000000000000000 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) n1024_A
    _ ≤ _ := by norm_num
theorem n1024_SCA : Real.sqrt (cStar 1024 / aMin 1024) ≤ (4784634751523331228004594575130581 / 250000000000000000000000000000 : ℝ) := by
  apply sqrt_le_wit (by norm_num)
  calc cStar 1024 / aMin 1024 ≤ (1370875255564396678495435819023645461503 / 100000000000000000000000000000 : ℝ) / (7485319974947969139425875093071 / 200000000000000000000000000000 : ℝ) := div_le_div₀ (by norm_num) n1024_C (by norm_num) n1024_A
    _ ≤ _ := by norm_num
theorem n1024_SCI : Real.sqrt (cStar 1024 * IOne 1024) ≤ (27962057693451508648098635608826191 / 1000000000000000000000000000000 : ℝ) := by
  apply sqrt_le_wit (by norm_num)
  rw [n1024_I1]
  calc cStar 1024 * (8613376 / 151019521 : ℝ) ≤ (1370875255564396678495435819023645461503 / 100000000000000000000000000000 : ℝ) * (8613376 / 151019521 : ℝ) := by gcongr; exact n1024_C
    _ ≤ _ := by norm_num
theorem n1024_HS : hSum (halfN 1024) ≤ (108085379906584982701283122019764491 / 1000000000000000000000000000000 : ℝ) := by
  rw [n1024_N]; unfold hSum
  have hU := n1024_U
  have hs : (0 : ℝ) ≤ (512 : ℕ) * (sRatio - 1 / sRatio) := by unfold sRatio; norm_num
  calc _ ≤ (512 : ℕ) * (2 - 1 / sRatio ^ 2) + (512 : ℕ) * (sRatio - 1 / sRatio) * (1697055977757757681289395929812914807817 / 5168446175000000000000000000000000000 : ℝ) := by gcongr
    _ ≤ _ := by unfold sRatio; norm_num
theorem n1024_EB : EB 1024 ≤ (167858645510390741781 / 1000000000000000000000000000000 : ℝ) := by
  have hW : Real.sqrt (1024 : ℕ) ≤ (32 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  have := EB_le_of 1024 9 n1024_k _ _ _ _ n1024_t (by norm_num) hW n1024_B2 (by norm_num) n1024_fi
  linarith
theorem n1024_EBTwo : EBTwo 1024 ≤ (118694035517502555109 / 1000000000000000000000000000000 : ℝ) := by
  have hW : Real.sqrt (512 : ℕ) ≤ (5656854249492380195206754896839 / 250000000000000000000000000000 : ℝ) := sqrt_le_wit (by norm_num) (by norm_num)
  have := EBTwo_le_of 1024 9 512 n1024_k n1024_N _ _ _ _ n1024_t (by norm_num) hW n1024_B2 (by norm_num) n1024_f2
  linarith
theorem n1024_SNC : Real.sqrt (halfN 1024 * cStar 1024 * 16822) ≤
    (343615513868937411135272156396099200133 / 1000000000000000000000000000000 : ℝ) := by
  rw [n1024_N]; apply sqrt_le_wit (by norm_num); have := n1024_C; push_cast; nlinarith
theorem n1024_SH2 : Real.sqrt (2 * hSum (halfN 1024)) ≤ (3719533388483409996147956932139 / 8000000000000000000000000000 : ℝ) :=
  sqrt_le_wit (by norm_num) (by linarith [n1024_HS])
theorem n1024_e0Bound : e0Bound 1024 ≤ (((1362806628 : ℕ) : ℝ) / ((100000000000000000000 : ℕ) : ℝ)) := by
  refine le_trans (e0Bound_le_of 1024 _ _ _ n1024_EB n1024_SCA n1024_A (by norm_num [dAMax, gainCap, u])) ?_
  norm_num [u, dAMax, gainCap]
theorem e0Bound_1024 : e0Bound 1024 ≤ (2 : ℝ) ^ (-(3609 : ℝ) / 100) := by
  have h2 := Cert.ExpPoly.le_two_rpow_of_nat 1362806628 100000000000000000000 3609 (by norm_num) (by decide +kernel)
  push_cast at h2
  have h1 := n1024_e0Bound
  push_cast at h1
  linarith
theorem n1024_logErr : logErr 1024 ≤ (((3604610192 : ℕ) : ℝ) / ((10000000000000000000000000 : ℕ) : ℝ)) := by
  refine le_trans (logErr_le_of 1024 _ _ _ _ _ n1024_R n1024_E2 n1024_SA (by norm_num) n1024_SIA n1024_H (by norm_num)) ?_
  norm_num [u, qR]
theorem logErr_1024 : logErr 1024 ≤ (2 : ℝ) ^ (-(5130 : ℝ) / 100) := by
  have h2 := Cert.ExpPoly.le_two_rpow_of_nat 3604610192 10000000000000000000000000 5130 (by norm_num) (by decide +kernel)
  push_cast at h2
  have h1 := n1024_logErr
  push_cast at h1
  linarith
theorem n1024_JBound : JBound 1024 ≤ (((1882696241 : ℕ) : ℝ) / ((1000000000000000000000000000000000000 : ℕ) : ℝ)) := by
  refine le_trans (JBound_le_of 1024 _ _ _ _ _ n1024_EBTwo n1024_SCI n1024_SNC n1024_SH2 n1024_A
    (by norm_num [dAMax, gainCap, u])) ?_
  norm_num [u, qR, dAMax, gainCap]
theorem root_magnitude_1024 : Real.sqrt (cStar 1024 / aMin 1024) + e0Bound 1024 < 191386 / 10 := by
  have h1 := n1024_SCA
  have h2 := n1024_e0Bound
  push_cast at h2
  have : (4784634751523331228004594575130581 / 250000000000000000000000000000 : ℝ) + 1362806628 / 100000000000000000000 < (191386 / 10 : ℝ) := by norm_num
  linarith

theorem diag_margin (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    16 < aMin n * (1 - eta n) ∧ aMax n * (1 + eta n) < 2 ^ 24 := by
  have h0 := eta_nonneg n
  have hA0 := aMin_pos n
  rcases hn with rfl | rfl
  · have hA := n512_A
    have hH := n512_H
    have hM := n512_aMax
    constructor
    · calc (16 : ℝ) < (74523671460590741687597467732699 / 1000000000000000000000000000000 : ℝ) * (1 - (5299 / 25000000000000000000 : ℝ)) := by norm_num
        _ ≤ aMin 512 * (1 - eta 512) := mul_le_mul hA (by linarith) (by norm_num) hA0.le
    · calc aMax 512 * (1 + eta 512) ≤ (12289 * (34091200178275018481952589547800337564347 / 206737847000000000000000000000000000000 : ℝ)) * (1 + (5299 / 25000000000000000000 : ℝ)) :=
            mul_le_mul hM (by linarith) (by linarith) (by norm_num)
        _ < 2 ^ 24 := by norm_num
  · have hA := n1024_A
    have hH := n1024_H
    have hM := n1024_aMax
    constructor
    · calc (16 : ℝ) < (7485319974947969139425875093071 / 200000000000000000000000000000 : ℝ) * (1 - (23887 / 50000000000000000000 : ℝ)) := by norm_num
        _ ≤ aMin 1024 * (1 - eta 1024) := mul_le_mul hA (by linarith) (by norm_num) hA0.le
    · calc aMax 1024 * (1 + eta 1024) ≤ (12289 * (1697055977757757681289395929812914807817 / 5168446175000000000000000000000000000 : ℝ)) * (1 + (23887 / 50000000000000000000 : ℝ)) :=
            mul_le_mul hM (by linarith) (by linarith) (by norm_num)
        _ < 2 ^ 24 := by norm_num

/-- The admission range of the Gram words under `DiagClose`. -/
theorem diagA_margin (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    16 < aMin n - dAMax n ∧ aMax n + dAMax n < 2 ^ 24 := by
  rcases hn with rfl | rfl
  · have hA := n512_A
    have hM := n512_aMax
    have hd : dAMax 512 = 2 * (1 / 2 ^ 64) * 2696 := by unfold dAMax gainCap u; norm_num
    rw [hd]; constructor
    · linarith
    · calc _ ≤ 12289 * (34091200178275018481952589547800337564347 / 206737847000000000000000000000000000000 : ℝ) +
            2 * (1 / 2 ^ 64) * 2696 := by linarith
        _ < 2 ^ 24 := by norm_num
  · have hA := n1024_A
    have hM := n1024_aMax
    have hd : dAMax 1024 = 2 * (1 / 2 ^ 64) * 8200 := by unfold dAMax gainCap u; norm_num
    rw [hd]; constructor
    · linarith
    · calc _ ≤ 12289 * (1697055977757757681289395929812914807817 / 5168446175000000000000000000000000000 : ℝ) +
            2 * (1 / 2 ^ 64) * 8200 := by linarith
        _ < 2 ^ 24 := by norm_num

/-! ## F (continued). Per-slot analysis of `evaluate` and the root contract -/

theorem slotRoot_eq {n : ℕ} (hn : n = 512 ∨ n = 1024) (j : ℕ) (hj : j < n / 2) :
    slotRoot n j = zeta n (kOf n j) ∨ slotRoot n j = (starRingEnd ℂ) (zeta n (kOf n j)) := by
  obtain ⟨h0, hk, hinv, h4, h5, _, _⟩ := zeta_facts n hn j hj
  have ha : aOf n j < 2048 := Nat.mod_lt _ (by norm_num)
  unfold slotRoot
  rw [rootAt_eq_aOf]
  by_cases hlt : aOf n j < 1024
  · left; rw [zeta_cis n hn, ← h4 hlt]
  · right
    have hgt : 1024 < aOf n j := by omega
    rw [zeta_cis n hn, ← h5 hgt, cis1024_conj _ (by omega), show 2048 - (2048 - aOf n j) = aOf n j by omega]

theorem normSq_slot {n : ℕ} (hn : n = 512 ∨ n = 1024) (a : Poly n) (j : ℕ) (hj : j < n / 2) :
    Complex.normSq (eval a (slotRoot n j)) = Complex.normSq (eval a (zeta n (kOf n j))) := by
  rcases slotRoot_eq hn j hj with h | h
  · rw [h]
  · rw [h, eval_conj, Complex.normSq_conj]

theorem slot_gram_det {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2) :
    slotDiag f g j * slotDiag F G j - Complex.normSq (eval (crossPoly f g F G) (slotRoot n j)) = qR ^ 2 := by
  rw [slotDiag_kOf hK.deg f g j hj, slotDiag_kOf hK.deg F G j hj, normSq_slot hK.deg _ j hj]
  have := KeyCondition.gram_det (KeyCondition.keyCond_n_pos hK) hK.ntru (kOf n j)
  unfold qR; rw [this]; norm_num [q]

theorem slot_long_le {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2) :
    slotDiag F G j ≤ cStar n := by
  rw [slotDiag_kOf hK.deg F G j hj]; exact long_spectrum_le hK _

theorem slotDiag_bounds {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2) :
    aMin n ≤ slotDiag f g j ∧ slotDiag f g j ≤ aMax n := by
  rw [slotDiag_kOf hK.deg f g j hj]
  have := spectral_extremes hK (kOf n j) (zeta_facts n hK.deg j hj).2.1
  exact this

theorem slotDiag_nonneg {n : ℕ} (f g : Poly n) (j : ℕ) : 0 ≤ slotDiag f g j :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem cross_norm_sq_le {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2) :
    ‖eval (crossPoly f g F G) (slotRoot n j)‖ ^ 2 ≤ slotDiag f g j * slotDiag F G j := by
  rw [← Complex.normSq_eq_norm_sq]
  have := slot_gram_det hK j hj
  have : (0 : ℝ) ≤ qR ^ 2 := by positivity
  linarith

/-! ### The spectrum words -/

theorem slot_gram_getD (φ : ℕ → SlotOut) (n j : ℕ) (hj : j < n) :
    (((List.range n).map φ).map (·.gram)).getD j 0 = (φ j).gram := by
  rw [List.getD_eq_getElem _ _ (by simp [hj])]
  simp

theorem slot_re_getD (φ : ℕ → SlotOut) (n j : ℕ) (hj : j < n) :
    (((List.range n).map φ).map (·.re) ++ ((List.range n).map φ).map (·.im)).getD j 0 = (φ j).re := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [hj])]
  simp

theorem slot_im_getD (φ : ℕ → SlotOut) (n j : ℕ) (hj : j < n) :
    (((List.range n).map φ).map (·.re) ++ ((List.range n).map φ).map (·.im)).getD (n + j) 0 = (φ j).im := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp)]
  simp

theorem any_bad (φ : ℕ → SlotOut) (n : ℕ) (h : ∀ j < n, (φ j).bad = false) :
    ((List.range n).map φ).any (·.bad) = false := by
  rw [List.any_eq_false]
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  rw [List.mem_range] at hj
  rw [h j hj]
  exact Bool.false_ne_true

/-! ### Range of the transform words -/

theorem norm_rootAt (L j : ℕ) : ‖rootAt L j‖ = 1 := by
  unfold rootAt; rw [norm_mul, norm_omega]; split_ifs <;> simp

/-! ### Sums over the slots -/

theorem sum_inv_slotDiag {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) :
    ∑ j ∈ Finset.range (n / 2), 1 / slotDiag f g j ≤ IOne n := by
  rw [slotDiag_sum hK.deg f g (fun x => 1 / x)]
  have hT := hK.T_le
  unfold Tmean at hT
  have hN : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by rcases hK.deg with h | h <;> subst h <;> norm_num
  rw [one_div_mul_eq_div, div_le_iff₀ hN] at hT
  have hq : ((q : ℕ) : ℝ) ^ 2 = qR ^ 2 := by unfold qR q; norm_num
  have hS : ((Tstar : ℕ) : ℝ) = 16823 := by unfold Tstar; norm_num
  rw [hq, hS] at hT
  have hq0 : 0 < qR ^ 2 := by unfold qR; norm_num
  unfold IOne halfN
  rw [le_div_iff₀ hq0]
  have e : (∑ k : Fin (n / 2), 1 / diag n f g k) * qR ^ 2 = ∑ k : Fin (n / 2), qR ^ 2 / diag n f g k := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
  show (∑ k : Fin (n / 2), 1 / diag n f g k) * qR ^ 2 ≤ _
  linarith

theorem sum_sq_slotDiag {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) :
    ∑ j ∈ Finset.range (n / 2), (slotDiag f g j / qR) ^ 2 ≤ hSum (halfN n) := by
  rw [slotDiag_sum hK.deg f g (fun x => (x / qR) ^ 2)]
  exact spectral_square_sum hK

theorem sqrt_sum_mul_sq (s : Finset ℕ) (c : ℝ) (hc : 0 ≤ c) (x : ℕ → ℝ) :
    Real.sqrt (∑ j ∈ s, (c * x j) ^ 2) = c * Real.sqrt (∑ j ∈ s, x j ^ 2) := by
  have : ∑ j ∈ s, (c * x j) ^ 2 = c ^ 2 * ∑ j ∈ s, x j ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hc]

theorem sqrt_sum_four (s : Finset ℕ) (w A B C D : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (hC : ∀ j, 0 ≤ C j) (hD : ∀ j, 0 ≤ D j) (hw : ∀ j ∈ s, w j ≤ A j + B j + C j + D j) (hw0 : ∀ j, 0 ≤ w j) :
    Real.sqrt (∑ j ∈ s, w j ^ 2) ≤ Real.sqrt (∑ j ∈ s, A j ^ 2) + Real.sqrt (∑ j ∈ s, B j ^ 2) +
      Real.sqrt (∑ j ∈ s, C j ^ 2) + Real.sqrt (∑ j ∈ s, D j ^ 2) := by
  have t1 := sqrt_sum_tri s (fun j => A j + B j + C j) D (fun j => by have := hA j; have := hB j; have := hC j; positivity)
    hD w hw hw0
  have t2 := sqrt_sum_tri s (fun j => A j + B j) C (fun j => by have := hA j; have := hB j; positivity) hC
    (fun j => A j + B j + C j) (fun j _ => le_rfl) (fun j => by have := hA j; have := hB j; have := hC j; positivity)
  have t3 := sqrt_sum_tri s A B hA hB (fun j => A j + B j) (fun j _ => le_rfl)
    (fun j => by have := hA j; have := hB j; positivity)
  linarith

/-! ### Root words -/

def invalidOf (G : ℤ) : Bool := decide (G ≤ (diagonalMin : ℤ)) || decide (G ≥ (diagonalMax : ℤ))

def admittedOf (G : ℤ) : ℕ :=
  (asUnsigned 128 G &&& (2 ^ 128 - 1 - mask128 (invalidOf G))) ||| (safeDiagonal &&& mask128 (invalidOf G))

theorem admittedOf_eq (G : ℤ) (h1 : 16 * 2 ^ 64 < G) (h2 : G < 2 ^ 88) :
    admittedOf G = G.toNat ∧ invalidOf G = false := by
  have a1 : ¬ (G ≤ (diagonalMin : ℤ)) := by unfold diagonalMin; push_cast; linarith
  have a2 : ¬ (G ≥ (diagonalMax : ℤ)) := by unfold diagonalMax; push_cast; linarith
  have hinv : invalidOf G = false := by unfold invalidOf; simp [a1, a2]
  refine ⟨?_, hinv⟩
  have h := admitted_eq G (by linarith) (by linarith)
  change admittedOf G = (if invalidOf G = true then safeDiagonal else G.toNat) at h
  rw [h, hinv]; rfl

theorem quot_err (Bh B : ℂ) (ah a : ℝ) (hah : 0 < ah) (ha : 0 < a) :
    ‖Bh / (ah : ℂ) - B / (a : ℂ)‖ ≤ (‖Bh - B‖ + ‖B‖ * |ah - a| / a) / ah := by
  have hah' : (ah : ℂ) ≠ 0 := by exact_mod_cast hah.ne'
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : Bh / (ah : ℂ) - B / (a : ℂ) = (Bh - B) / (ah : ℂ) + B * ((a - ah : ℝ) : ℂ) / ((a * ah : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [e]
  refine le_trans (norm_add_le _ _) (le_of_eq ?_)
  rw [norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hah, abs_of_pos (mul_pos ha hah),
    abs_sub_comm]
  field_simp

/-! ### Root multipliers per slot -/

/-- Computed cross value at slot `j`. -/
noncomputable def cHat (T : Table126) {n : ℕ} (f g F G : Poly n) (j : ℕ) : ℂ :=
  toC ((fftTo T (extend (crossPoly f g F G)) (fftDepth n) 0 1).getD j (0, 0))

/-- Exact `B(z_j)`. -/
noncomputable def slotB {n : ℕ} (f g F G : Poly n) (j : ℕ) : ℂ := eval (crossPoly f g F G) (slotRoot n j)

theorem slotB_bounds {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2) :
    (‖slotB f g F G j‖ / Real.sqrt (slotDiag f g j)) ^ 2 ≤ slotDiag F G j ∧
    (‖slotB f g F G j‖ / slotDiag f g j) ^ 2 ≤ cStar n / slotDiag f g j ∧
    ‖slotB f g F G j‖ / slotDiag f g j ≤ Real.sqrt (cStar n / aMin n) := by
  have hB := cross_norm_sq_le hK j hj
  have hc := slot_long_le hK j hj
  obtain ⟨h1, -⟩ := slotDiag_bounds hK j hj
  have hA := aMin_pos n
  have ha : 0 < slotDiag f g j := lt_of_lt_of_le hA h1
  have hc0 : 0 ≤ slotDiag F G j := slotDiag_nonneg F G j
  unfold slotB
  have e1 : (‖eval (crossPoly f g F G) (slotRoot n j)‖ / Real.sqrt (slotDiag f g j)) ^ 2 =
      ‖eval (crossPoly f g F G) (slotRoot n j)‖ ^ 2 / slotDiag f g j := by
    rw [div_pow, Real.sq_sqrt ha.le]
  have e2 : (‖eval (crossPoly f g F G) (slotRoot n j)‖ / slotDiag f g j) ^ 2 =
      ‖eval (crossPoly f g F G) (slotRoot n j)‖ ^ 2 / slotDiag f g j / slotDiag f g j := by
    rw [div_pow, div_div, sq (slotDiag f g j)]
  have k1 : ‖eval (crossPoly f g F G) (slotRoot n j)‖ ^ 2 / slotDiag f g j ≤ slotDiag F G j := by
    rw [div_le_iff₀ ha]; linarith
  have k2 : (‖eval (crossPoly f g F G) (slotRoot n j)‖ / slotDiag f g j) ^ 2 ≤ cStar n / slotDiag f g j := by
    rw [e2]; exact div_le_div_of_nonneg_right (le_trans k1 hc) ha.le
  refine ⟨by rw [e1]; exact k1, k2, ?_⟩
  apply Real.le_sqrt_of_sq_le
  exact le_trans k2 (div_le_div_of_nonneg_left (cStar_nonneg n) hA h1)

theorem abs_log_le (x η : ℝ) (hη0 : 0 ≤ η) (hη1 : 0 < 1 - η) (hx : 1 - η ≤ x) :
    |Real.log x| ≤ |x - 1| / (1 - η) := by
  have hx0 : 0 < x := lt_of_lt_of_le hη1 hx
  have hx' : x ≠ 0 := hx0.ne'
  have l1 := Real.log_le_sub_one_of_pos hx0
  have l2 := Real.one_sub_inv_le_log_of_pos hx0
  rw [abs_le]
  constructor
  · rcases le_total 1 x with h | h
    · have : 0 ≤ Real.log x := Real.log_nonneg h
      have : 0 ≤ |x - 1| / (1 - η) := div_nonneg (abs_nonneg _) hη1.le
      linarith
    · rw [abs_of_nonpos (by linarith), neg_sub]
      have h3 : (1 - x) / x ≤ (1 - x) / (1 - η) := div_le_div_of_nonneg_left (by linarith) hη1 hx
      have h4 : 1 - x⁻¹ = -((1 - x) / x) := by rw [sub_div, div_self hx', one_div]; ring
      rw [h4] at l2
      linarith
  · have h5 : |x - 1| ≤ |x - 1| / (1 - η) := by
      rw [le_div_iff₀ hη1]; nlinarith [abs_nonneg (x - 1)]
    linarith [le_abs_self (x - 1)]

/-- `J_root` of the root words: weights `a_j/q`, both conjugates counted
(`2 × Σ_{j<N}`), as in online.tex. The center-error proof imports this definition. -/
noncomputable def rootWeightedErr {n : ℕ} (f g F G : Poly n) (roots : List ℤ) : ℝ :=
  2 * ∑ j ∈ Finset.range (n / 2), (slotDiag f g j / qR) ^ 2 *
    ‖(⟨(roots.getD j 0 : ℝ) / 2 ^ 64, (roots.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64⟩ : ℂ)
      - slotMult f g (crossPoly f g F G) j‖ ^ 2

theorem rootLimit_eq : Storage.rootLimit = 2 ^ 79 := by
  unfold Storage.rootLimit Storage.rootCellBytes; norm_num

/-! ## H. The root chain for a supplied Gram diagonal

The Gram word of slot `j` comes from the self-adjoint transform of the
integer `A = f f* + g g*` (`Spec.Spectrum.evaluateD`); the cross lane and the admission are those
of the Rust `evaluate`, the root division is the Newton reciprocal (`newtonPrepare`, `newtonRoundRoot`). The root statements below take the Gram words `D` and an
abstract per-slot error `e` with the four properties that the proofs of section F use about the
`f, g` lane error (`SlotInput`) for the diagonal statements (`eta`, `logErr`); the root
components and `J_root` (`e0Bound`, `JBound`) use `DiagClose` directly, with the Newton root
division of `evaluateSlotD`. `slotInput_of_close` provides `SlotInput` from an
absolute bound `|D_j/2^64 − a_j| ≤ dAMax n`, with `e_j = dAMax n / (2√a_j)`. -/

/-- The computed spectrum of a key when slot `j`'s Gram word is `D j`. -/
def keySpectrumD (T : Table126) {n : ℕ} (D : ℕ → ℤ) (f g F G : Poly n) : SpectrumOut :=
  evaluateD T n D (extend (crossPoly f g F G))

/-- Slot `j` of `keySpectrumD`. -/
abbrev keySlotD (T : Table126) {n : ℕ} (D : ℕ → ℤ) (f g F G : Poly n) (j : ℕ) : SlotOut :=
  evaluateSlotD (D j) ((fftTo T (extend (crossPoly f g F G)) (fftDepth n) 0 1).getD j (0, 0))

theorem keySpectrumD_parts (T : Table126) {n : ℕ} (D : ℕ → ℤ) (f g F G : Poly n) (j : ℕ) (hj : j < n / 2) :
    (keySpectrumD T D f g F G).diagonal.getD j 0 = (keySlotD T D f g F G j).gram ∧
    (keySpectrumD T D f g F G).roots.getD j 0 = (keySlotD T D f g F G j).re ∧
    (keySpectrumD T D f g F G).roots.getD (n / 2 + j) 0 = (keySlotD T D f g F G j).im :=
  ⟨slot_gram_getD (keySlotD T D f g F G) _ _ hj,
    slot_re_getD (keySlotD T D f g F G) _ _ hj,
    slot_im_getD (keySlotD T D f g F G) _ _ hj⟩

theorem keySpectrumD_lengths (T : Table126) {n : ℕ} (D : ℕ → ℤ) (f g F G : Poly n) :
    (keySpectrumD T D f g F G).diagonal.length = n / 2 ∧
    (keySpectrumD T D f g F G).roots.length = 2 * (n / 2) := by
  refine ⟨?_, ?_⟩
  · show (((List.range (n / 2)).map (keySlotD T D f g F G)).map (·.gram)).length = n / 2
    simp
  · show (((List.range (n / 2)).map (keySlotD T D f g F G)).map (·.re) ++
      ((List.range (n / 2)).map (keySlotD T D f g F G)).map (·.im)).length = 2 * (n / 2)
    simp [two_mul]

theorem keySpectrumD_bad (T : Table126) {n : ℕ} (D : ℕ → ℤ) (f g F G : Poly n)
    (h : ∀ j < n / 2, (keySlotD T D f g F G j).bad = false) : (keySpectrumD T D f g F G).bad = false :=
  any_bad (keySlotD T D f g F G) _ h

theorem evaluateSlotD_eq (G : ℤ) (cl : Lane) : evaluateSlotD G cl =
    { gram := G
      re := newtonRoundRoot cl.1 (newtonPrepare (admittedOf G))
      im := newtonRoundRoot cl.2 (newtonPrepare (admittedOf G))
      bad := invalidOf G
        || decide (newtonRoundRoot cl.1 (newtonPrepare (admittedOf G)) < -Storage.rootLimit)
        || decide (newtonRoundRoot cl.1 (newtonPrepare (admittedOf G)) ≥ Storage.rootLimit)
        || decide (newtonRoundRoot cl.2 (newtonPrepare (admittedOf G)) < -Storage.rootLimit)
        || decide (newtonRoundRoot cl.2 (newtonPrepare (admittedOf G)) ≥ Storage.rootLimit) } := rfl

theorem slotD_fields (G : ℤ) (cl : Lane) (h1 : 16 * 2 ^ 64 < G) (h2 : G < 2 ^ 88) :
    (evaluateSlotD G cl).re = newtonRoundRoot cl.1 (newtonPrepare G.toNat) ∧
    (evaluateSlotD G cl).im = newtonRoundRoot cl.2 (newtonPrepare G.toNat) ∧
    (evaluateSlotD G cl).bad =
      (decide (newtonRoundRoot cl.1 (newtonPrepare G.toNat) < -Storage.rootLimit)
        || decide (newtonRoundRoot cl.1 (newtonPrepare G.toNat) ≥ Storage.rootLimit)
        || decide (newtonRoundRoot cl.2 (newtonPrepare G.toNat) < -Storage.rootLimit)
        || decide (newtonRoundRoot cl.2 (newtonPrepare G.toNat) ≥ Storage.rootLimit)) := by
  rw [evaluateSlotD_eq]
  obtain ⟨e1, e2⟩ := admittedOf_eq G h1 h2
  simp only [e1, e2, Bool.false_or, and_self]

/-- What the root statements use about the Gram words `D` and a per-slot error `e`. -/
structure SlotInput (n : ℕ) (f g : Poly n) (D : ℕ → ℤ) (e : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ e j
  le_inf : ∀ j < n / 2, e j ≤ EInf n
  le_rel : ∀ j < n / 2, e j ≤ rRel n * Real.sqrt (slotDiag f g j)
  sum_sq : ∑ j ∈ Finset.range (n / 2), e j ^ 2 ≤ ETwo n ^ 2
  diag : ∀ j < n / 2,
    |(D j : ℝ) / 2 ^ 64 - slotDiag f g j| ≤ (2 + rRel n) * Real.sqrt (slotDiag f g j) * e j + 2 * u

/-- The Gram words `D` are within `dAMax n` of the ideal diagonal at every slot. -/
def DiagClose {n : ℕ} (f g : Poly n) (D : ℕ → ℤ) : Prop :=
  ∀ j < n / 2, |(D j : ℝ) / 2 ^ 64 - slotDiag f g j| ≤ dAMax n

theorem sum_slotDiag_le {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) :
    ∑ j ∈ Finset.range (n / 2), slotDiag f g j ≤ halfN n * 16822 := by
  have e := slotDiag_sum hK.deg f g (fun x => x)
  rw [e]
  have h := KeyCondition.Smean_le hK
  unfold Smean at h
  have hN : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by rcases hK.deg with h | h <;> subst h <;> norm_num
  rw [one_div_mul_eq_div, div_le_iff₀ hN] at h
  have hS : (Sstar : ℝ) = 16822 := by norm_num [Sstar]
  rw [hS] at h
  unfold halfN
  linarith

/-- Component bounds `a |Q_c| + b` give `‖z − Q‖ ≤ a ‖Q‖ + √2 b`. -/
theorem norm_newton (z Q : ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : |z.re - Q.re| ≤ a * |Q.re| + b)
    (h2 : |z.im - Q.im| ≤ a * |Q.im| + b) : ‖z - Q‖ ≤ a * ‖Q‖ + Real.sqrt 2 * b := by
  have hQ : ‖Q‖ ^ 2 = Q.re ^ 2 + Q.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hz : ‖z - Q‖ ^ 2 = (z.re - Q.re) ^ 2 + (z.im - Q.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  have k1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have k2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  have hn0 := norm_nonneg Q
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  -- Cauchy–Schwarz: |Q.re| + |Q.im| ≤ √2 ‖Q‖
  have cs : |Q.re| + |Q.im| ≤ Real.sqrt 2 * ‖Q‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, hs2, hQ]
    nlinarith [sq_nonneg (|Q.re| - |Q.im|), sq_abs Q.re, sq_abs Q.im]
  have t1 : (a * |Q.re| + b) ^ 2 + (a * |Q.im| + b) ^ 2 =
      a ^ 2 * ‖Q‖ ^ 2 + 2 * a * b * (|Q.re| + |Q.im|) + 2 * b ^ 2 := by
    rw [hQ, ← sq_abs Q.re, ← sq_abs Q.im]; ring
  have t2 : (a * ‖Q‖ + Real.sqrt 2 * b) ^ 2 =
      a ^ 2 * ‖Q‖ ^ 2 + 2 * a * b * (Real.sqrt 2 * ‖Q‖) + Real.sqrt 2 ^ 2 * b ^ 2 := by ring
  rw [hs2] at t2
  have t3 := mul_le_mul_of_nonneg_left cs (by positivity : (0 : ℝ) ≤ 2 * a * b)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [hz]
  linarith

section Gen
variable (T : Table126) (hT : TwiddleClose T) {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G)
  (D : ℕ → ℤ) (e : ℕ → ℝ)

/-- The computed diagonal `â_j` of slot `j`. -/
noncomputable def aHatD (j : ℕ) : ℝ := (D j : ℝ) / 2 ^ 64

/-- The two root words of slot `j` as a complex number. -/
noncomputable def rootHatD (j : ℕ) : ℂ :=
  ⟨((keySlotD T D f g F G j).re : ℝ) / 2 ^ 64, ((keySlotD T D f g F G j).im : ℝ) / 2 ^ 64⟩

include hK in
theorem diag_rel_gen (hI : SlotInput n f g D e) (j : ℕ) (hj : j < n / 2) :
    |aHatD D j - slotDiag f g j| ≤ eta n * slotDiag f g j := by
  obtain ⟨h1, -⟩ := slotDiag_bounds hK j hj
  have hA := aMin_pos n
  have ha : 0 < slotDiag f g j := lt_of_lt_of_le hA h1
  have r0 := rRel_nonneg n
  have hs := Real.sq_sqrt ha.le
  have hs0 := Real.sqrt_nonneg (slotDiag f g j)
  have e0 := hI.nonneg j
  have hr := hI.le_rel j hj
  have hd := hI.diag j hj
  have k1 : (2 + rRel n) * Real.sqrt (slotDiag f g j) * e j ≤
      (2 + rRel n) * Real.sqrt (slotDiag f g j) * (rRel n * Real.sqrt (slotDiag f g j)) :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  have k2 : 2 * u ≤ 2 * u / aMin n * slotDiag f g j := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hA]
    exact mul_le_mul_of_nonneg_left h1 (by unfold u; positivity)
  unfold aHatD eta
  nlinarith

include hK in
theorem gram_range_gen (hI : SlotInput n f g D e) (j : ℕ) (hj : j < n / 2) :
    16 * 2 ^ 64 < D j ∧ D j < 2 ^ 88 ∧
    (1 - eta n) * slotDiag f g j ≤ aHatD D j ∧ 0 < 1 - eta n := by
  obtain ⟨h1, h2⟩ := slotDiag_bounds hK j hj
  have hA := aMin_pos n
  have ha : 0 < slotDiag f g j := lt_of_lt_of_le hA h1
  have hd := diag_rel_gen hK D e hI j hj
  obtain ⟨m1, m2⟩ := diag_margin n hK.deg
  have hη := eta_nonneg n
  have hη1 : 0 < 1 - eta n := by
    by_contra! h; nlinarith
  rw [abs_le] at hd
  have lo : aMin n * (1 - eta n) ≤ aHatD D j := by nlinarith
  have hi : aHatD D j ≤ aMax n * (1 + eta n) := by nlinarith
  unfold aHatD at lo hi
  refine ⟨?_, ?_, by unfold aHatD at hd ⊢; linarith [hd.1], hη1⟩
  · have : ((16 * 2 ^ 64 : ℤ) : ℝ) < (D j : ℝ) := by
      push_cast
      have h := lt_of_lt_of_le m1 lo
      rw [lt_div_iff₀ (by positivity)] at h; linarith
    exact_mod_cast this
  · have : (D j : ℝ) < ((2 ^ 88 : ℤ) : ℝ) := by
      push_cast
      have := lt_of_le_of_lt hi m2
      rw [div_lt_iff₀ (by positivity)] at this; linarith
    exact_mod_cast this

include hK in

include hK in
/-- Admission and the relative bound of the Gram words under `DiagClose`. -/
theorem gram_range_close (hD : DiagClose f g D) (j : ℕ) (hj : j < n / 2) :
    16 * 2 ^ 64 < D j ∧ D j < 2 ^ 88 ∧
    (1 - etaA n) * slotDiag f g j ≤ aHatD D j ∧ 0 < 1 - etaA n := by
  obtain ⟨h1, h2⟩ := slotDiag_bounds hK j hj
  have hA := aMin_pos n
  have hd := hD j hj
  obtain ⟨m1, m2⟩ := diagA_margin n hK.deg
  have hd0 := dAMax_nonneg n
  rw [abs_le] at hd
  have hη : dAMax n ≤ etaA n * slotDiag f g j := by
    unfold etaA; rw [div_mul_eq_mul_div, le_div_iff₀ hA]; exact mul_le_mul_of_nonneg_left h1 hd0
  have hη1 : 0 < 1 - etaA n := by
    unfold etaA; rw [sub_pos, div_lt_one hA]; linarith
  refine ⟨?_, ?_, ?_, hη1⟩
  · have : ((16 * 2 ^ 64 : ℤ) : ℝ) < (D j : ℝ) := by
      push_cast
      have : (16 : ℝ) < (D j : ℝ) / 2 ^ 64 := by linarith
      rw [lt_div_iff₀ (by positivity)] at this; linarith
    exact_mod_cast this
  · have : (D j : ℝ) < ((2 ^ 88 : ℤ) : ℝ) := by
      push_cast
      have : (D j : ℝ) / 2 ^ 64 < 2 ^ 24 := by linarith
      rw [div_lt_iff₀ (by positivity)] at this; linarith
    exact_mod_cast this
  · unfold aHatD
    have e : (1 - etaA n) * slotDiag f g j = slotDiag f g j - etaA n * slotDiag f g j := by ring
    rw [e]; linarith

include hK in
theorem slot_quot_close (hD : DiagClose f g D) (j : ℕ) (hj : j < n / 2) :
    ‖cHat T f g F G j / (aHatD D j : ℂ) - slotMult f g (crossPoly f g F G) j‖ * aHatD D j ≤
      ‖cHat T f g F G j - slotB f g F G j‖ + dAMax n * (‖slotB f g F G j‖ / slotDiag f g j) := by
  obtain ⟨h1, -⟩ := slotDiag_bounds hK j hj
  have ha : 0 < slotDiag f g j := lt_of_lt_of_le (aMin_pos n) h1
  obtain ⟨-, -, hlo, hη⟩ := gram_range_close hK D hD j hj
  have hah : 0 < aHatD D j := lt_of_lt_of_le (mul_pos hη ha) hlo
  have hq := quot_err (cHat T f g F G j) (slotB f g F G j) (aHatD D j) (slotDiag f g j) hah ha
  have hm : slotMult f g (crossPoly f g F G) j = slotB f g F G j / (slotDiag f g j : ℂ) := rfl
  rw [hm]
  rw [le_div_iff₀ hah] at hq
  refine le_trans hq ?_
  have hd := hD j hj
  have e : dAMax n * (‖slotB f g F G j‖ / slotDiag f g j) = ‖slotB f g F G j‖ * dAMax n / slotDiag f g j := by ring
  have : ‖slotB f g F G j‖ * |aHatD D j - slotDiag f g j| / slotDiag f g j ≤
      ‖slotB f g F G j‖ * dAMax n / slotDiag f g j :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) ha.le
  rw [e]; linarith

include hT hK in
theorem slot_mult_close (hD : DiagClose f g D) (j : ℕ) (hj : j < n / 2) :
    ‖cHat T f g F G j / (aHatD D j : ℂ) - slotMult f g (crossPoly f g F G) j‖ ≤ quotBound n := by
  have hq := slot_quot_close T hK D hD j hj
  obtain ⟨h1, -⟩ := slotDiag_bounds hK j hj
  obtain ⟨-, -, hlo, hη⟩ := gram_range_close hK D hD j hj
  obtain ⟨-, -, b3⟩ := slotB_bounds hK j hj
  have hX : ‖cHat T f g F G j - slotB f g F G j‖ ≤ EB n := (cross_error T hT hK).1 j hj
  have hA := aMin_pos n
  have hden : aMin n * (1 - etaA n) ≤ aHatD D j := by
    have := mul_le_mul_of_nonneg_right h1 hη.le
    linarith
  have hnum : ‖cHat T f g F G j / (aHatD D j : ℂ) - slotMult f g (crossPoly f g F G) j‖ * aHatD D j ≤
      EB n + dAMax n * Real.sqrt (cStar n / aMin n) := by
    have := mul_le_mul_of_nonneg_left b3 (dAMax_nonneg n)
    linarith
  unfold quotBound
  rw [le_div_iff₀ (mul_pos hA hη)]
  calc _ ≤ ‖cHat T f g F G j / (aHatD D j : ℂ) - slotMult f g (crossPoly f g F G) j‖ * aHatD D j :=
        mul_le_mul_of_nonneg_left hden (norm_nonneg _)
    _ ≤ _ := hnum

include hK in
/-- The Newton root division of slot `j` (`Math.NewtonRoot.newton_root_err`). -/
theorem slot_round_gen (hD : DiagClose f g D) (j : ℕ) (hj : j < n / 2) :
    |(rootHatD T D j (f := f) (g := g) (F := F) (G := G)).re - (cHat T f g F G j / (aHatD D j : ℂ)).re| ≤
        5 * u * |(cHat T f g F G j / (aHatD D j : ℂ)).re| + 3 * u ∧
    |(rootHatD T D j (f := f) (g := g) (F := F) (G := G)).im - (cHat T f g F G j / (aHatD D j : ℂ)).im| ≤
        5 * u * |(cHat T f g F G j / (aHatD D j : ℂ)).im| + 3 * u := by
  obtain ⟨g1, g2, -, -⟩ := gram_range_close hK D hD j hj
  obtain ⟨hre, him, -⟩ := slotD_fields (D j) ((fftTo T (extend (crossPoly f g F G)) (fftDepth n) 0 1).getD j (0, 0)) g1 g2
  set cl := (fftTo T (extend (crossPoly f g F G)) (fftDepth n) 0 1).getD j (0, 0)
  have hD1 : 16 * 2 ^ 64 < (D j).toNat := by omega
  have hD2 : (D j).toNat < 2 ^ 88 := by omega
  have hDc : (((D j).toNat : ℕ) : ℝ) = (D j : ℝ) := by
    have : (0 : ℤ) ≤ D j := by omega
    exact_mod_cast Int.toNat_of_nonneg this
  have hu : NewtonRoot.uN = u := rfl
  have r1 := NewtonRoot.newton_root_err cl.1 (D j).toNat hD1 hD2
  have r2 := NewtonRoot.newton_root_err cl.2 (D j).toNat hD1 hD2
  rw [hDc, hu] at r1 r2
  have hk : keySlotD T D f g F G j = evaluateSlotD (D j) cl := rfl
  have h64 : (2 : ℝ) ^ 64 ≠ 0 := by positivity
  have eQ1 : (cHat T f g F G j / (aHatD D j : ℂ)).re = (cl.1 : ℝ) / D j := by
    rw [Complex.div_ofReal_re]
    show (cl.1 : ℝ) / 2 ^ 64 / ((D j : ℝ) / 2 ^ 64) = _
    rw [div_div_div_cancel_right₀ h64]
  have eQ2 : (cHat T f g F G j / (aHatD D j : ℂ)).im = (cl.2 : ℝ) / D j := by
    rw [Complex.div_ofReal_im]
    show (cl.2 : ℝ) / 2 ^ 64 / ((D j : ℝ) / 2 ^ 64) = _
    rw [div_div_div_cancel_right₀ h64]
  rw [eQ1, eQ2]
  unfold rootHatD
  rw [hk, hre, him]
  exact ⟨r1, r2⟩

include hT hK in
/-- Root components with a supplied diagonal: each part has absolute error at most `e_0`. -/
theorem root_component_error_gen (hD : DiagClose f g D) (j : ℕ) (hj : j < n / 2) :
    let R := (keySpectrumD T D f g F G).roots
    |(R.getD j 0 : ℝ) / 2 ^ 64 - (slotMult f g (crossPoly f g F G) j).re| ≤ e0Bound n ∧
      |(R.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64 - (slotMult f g (crossPoly f g F G) j).im| ≤ e0Bound n := by
  intro R
  obtain ⟨-, hre, him⟩ := keySpectrumD_parts T D f g F G j hj
  have hm := slot_mult_close T hT hK D hD j hj
  obtain ⟨r1, r2⟩ := slot_round_gen T hK D hD j hj
  set Q := cHat T f g F G j / (aHatD D j : ℂ)
  set ℓ := slotMult f g (crossPoly f g F G) j
  have hr : |(Q - ℓ).re| ≤ ‖Q - ℓ‖ := Complex.abs_re_le_norm _
  have hi : |(Q - ℓ).im| ≤ ‖Q - ℓ‖ := Complex.abs_im_le_norm _
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  have hl : ‖ℓ‖ ≤ Real.sqrt (cStar n / aMin n) := by
    obtain ⟨h1, -⟩ := slotDiag_bounds hK j hj
    have ha : 0 < slotDiag f g j := lt_of_lt_of_le (aMin_pos n) h1
    have : ℓ = slotB f g F G j / (slotDiag f g j : ℂ) := rfl
    rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact (slotB_bounds hK j hj).2.2
  have hlr := Complex.abs_re_le_norm ℓ
  have hli := Complex.abs_im_le_norm ℓ
  have hQr : |Q.re| ≤ Real.sqrt (cStar n / aMin n) + quotBound n := by
    have := abs_sub_abs_le_abs_sub Q.re ℓ.re; linarith
  have hQi : |Q.im| ≤ Real.sqrt (cStar n / aMin n) + quotBound n := by
    have := abs_sub_abs_le_abs_sub Q.im ℓ.im; linarith
  have hu : (0 : ℝ) ≤ 5 * u := by unfold u; positivity
  have e1 : (R.getD j 0 : ℝ) / 2 ^ 64 = (rootHatD T D j (f := f) (g := g) (F := F) (G := G)).re := by
    show ((keySpectrumD T D f g F G).roots.getD j 0 : ℝ) / 2 ^ 64 = _
    rw [hre]; rfl
  have e2 : (R.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64 = (rootHatD T D j (f := f) (g := g) (F := F) (G := G)).im := by
    show ((keySpectrumD T D f g F G).roots.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64 = _
    rw [him]; rfl
  rw [e1, e2]
  unfold e0Bound
  constructor
  · have := abs_sub_le (rootHatD T D j (f := f) (g := g) (F := F) (G := G)).re Q.re ℓ.re
    have := mul_le_mul_of_nonneg_left hQr hu
    linarith
  · have := abs_sub_le (rootHatD T D j (f := f) (g := g) (F := F) (G := G)).im Q.im ℓ.im
    have := mul_le_mul_of_nonneg_left hQi hu
    linarith

include hK in
/-- Root diagonal with a supplied diagonal: admission and relative error `η_n`. -/
theorem root_diagonal_gen (hI : SlotInput n f g D e) (j : ℕ) (hj : j < n / 2) :
    let Dw := (keySpectrumD T D f g F G).diagonal.getD j 0
    16 * 2 ^ 64 < Dw ∧ Dw < 2 ^ 88 ∧
      |(Dw : ℝ) / 2 ^ 64 - slotDiag f g j| ≤ eta n * slotDiag f g j := by
  intro Dw
  have hD : Dw = D j := (keySpectrumD_parts T D f g F G j hj).1
  obtain ⟨g1, g2, -, -⟩ := gram_range_gen hK D e hI j hj
  rw [hD]
  exact ⟨g1, g2, diag_rel_gen hK D e hI j hj⟩

include hK in
/-- Norm of the log errors of the root diagonal with a supplied diagonal. -/
theorem root_diagonal_log_gen (hI : SlotInput n f g D e) :
    Real.sqrt (∑ j ∈ Finset.range (n / 2),
      Real.log (((keySpectrumD T D f g F G).diagonal.getD j 0 : ℝ) / 2 ^ 64 / slotDiag f g j) ^ 2)
      ≤ logErr n := by
  have hη0 := eta_nonneg n
  have hA := aMin_pos n
  have r0 := rRel_nonneg n
  have hu : (0 : ℝ) ≤ u := by unfold u; positivity
  have hη1 : 0 < 1 - eta n := by
    obtain ⟨m1, -⟩ := diag_margin n hK.deg
    by_contra! h; nlinarith
  set P : ℕ → ℝ := fun j => (2 + rRel n) / (1 - eta n) * (e j / Real.sqrt (slotDiag f g j))
  set Q : ℕ → ℝ := fun j => 2 * u / (1 - eta n) * (1 / slotDiag f g j)
  have hP0 : ∀ j, 0 ≤ P j := fun j => mul_nonneg (div_nonneg (by linarith) hη1.le)
    (div_nonneg (hI.nonneg j) (Real.sqrt_nonneg _))
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => mul_nonneg (div_nonneg (by linarith) hη1.le)
    (div_nonneg zero_le_one (slotDiag_nonneg f g j))
  have hlog : ∀ j ∈ Finset.range (n / 2),
      |Real.log (((keySpectrumD T D f g F G).diagonal.getD j 0 : ℝ) / 2 ^ 64 / slotDiag f g j)| ≤ P j + Q j := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨h1, -⟩ := slotDiag_bounds hK j hj
    have ha : 0 < slotDiag f g j := lt_of_lt_of_le hA h1
    have hd := hI.diag j hj
    obtain ⟨-, -, hlo, -⟩ := gram_range_gen hK D e hI j hj
    have hD : ((keySpectrumD T D f g F G).diagonal.getD j 0 : ℝ) / 2 ^ 64 = aHatD D j := by
      rw [(keySpectrumD_parts T D f g F G j hj).1]; rfl
    rw [hD]
    have hx : 1 - eta n ≤ aHatD D j / slotDiag f g j := by rw [le_div_iff₀ ha]; linarith
    refine le_trans (abs_log_le _ _ hη0 hη1 hx) ?_
    have eq : aHatD D j / slotDiag f g j - 1 = (aHatD D j - slotDiag f g j) / slotDiag f g j := by
      field_simp
    rw [eq, abs_div, abs_of_pos ha]
    have : |aHatD D j - slotDiag f g j| / slotDiag f g j / (1 - eta n) ≤
        ((2 + rRel n) * Real.sqrt (slotDiag f g j) * e j + 2 * u) / slotDiag f g j / (1 - eta n) := by
      unfold aHatD; gcongr
    refine le_trans this (le_of_eq ?_)
    simp only [P, Q]
    obtain ⟨s, hs_def⟩ : ∃ s, s = Real.sqrt (slotDiag f g j) := ⟨_, rfl⟩
    have hs2 : slotDiag f g j = s ^ 2 := by rw [hs_def, Real.sq_sqrt ha.le]
    have hs0 : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.2 ha
    rw [← hs_def, hs2]
    field_simp
  have tri := sqrt_sum_tri (Finset.range (n / 2)) P Q hP0 hQ0
    (fun j => |Real.log (((keySpectrumD T D f g F G).diagonal.getD j 0 : ℝ) / 2 ^ 64 / slotDiag f g j)|)
    hlog (fun _ => abs_nonneg _)
  simp only [sq_abs] at tri
  refine le_trans tri ?_
  rw [sqrt_sum_mul_sq _ _ (div_nonneg (by linarith) hη1.le), sqrt_sum_mul_sq _ _ (div_nonneg (by linarith) hη1.le)]
  have hIo := sum_inv_slotDiag hK
  have hE2 := hI.sum_sq
  have hsl : ∀ j ∈ Finset.range (n / 2), aMin n ≤ slotDiag f g j := fun j hj =>
    (slotDiag_bounds hK j (Finset.mem_range.1 hj)).1
  have hpos : ∀ j ∈ Finset.range (n / 2), 0 < slotDiag f g j := fun j hj => lt_of_lt_of_le hA (hsl j hj)
  have sq1 : ∀ j ∈ Finset.range (n / 2), (e j / Real.sqrt (slotDiag f g j)) ^ 2 =
      e j ^ 2 / slotDiag f g j := fun j hj => by rw [div_pow, Real.sq_sqrt (hpos j hj).le]
  have m1 : Real.sqrt (∑ j ∈ Finset.range (n / 2), (e j / Real.sqrt (slotDiag f g j)) ^ 2) ≤
      ETwo n / Real.sqrt (aMin n) := by
    rw [Finset.sum_congr rfl sq1]
    apply Real.sqrt_le_iff.2
    refine ⟨div_nonneg (ETwo_nonneg n) (Real.sqrt_nonneg _), ?_⟩
    rw [div_pow, Real.sq_sqrt hA.le]
    calc ∑ j ∈ Finset.range (n / 2), e j ^ 2 / slotDiag f g j
        ≤ ∑ j ∈ Finset.range (n / 2), e j ^ 2 / aMin n :=
          Finset.sum_le_sum (fun j hj => div_le_div_of_nonneg_left (sq_nonneg _) hA (hsl j hj))
      _ = (∑ j ∈ Finset.range (n / 2), e j ^ 2) / aMin n := by rw [Finset.sum_div]
      _ ≤ ETwo n ^ 2 / aMin n := div_le_div_of_nonneg_right hE2 hA.le
  have m3 : Real.sqrt (∑ j ∈ Finset.range (n / 2), (1 / slotDiag f g j) ^ 2) ≤ Real.sqrt (IOne n / aMin n) := by
    apply Real.sqrt_le_sqrt
    calc ∑ j ∈ Finset.range (n / 2), (1 / slotDiag f g j) ^ 2
        ≤ ∑ j ∈ Finset.range (n / 2), (1 / aMin n) * (1 / slotDiag f g j) := by
          apply Finset.sum_le_sum; intro j hj
          rw [sq]
          exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hA (hsl j hj))
            (div_nonneg zero_le_one (hpos j hj).le)
      _ = (1 / aMin n) * ∑ j ∈ Finset.range (n / 2), 1 / slotDiag f g j := by rw [Finset.mul_sum]
      _ ≤ (1 / aMin n) * IOne n := mul_le_mul_of_nonneg_left hIo (by positivity)
      _ = IOne n / aMin n := by ring
  unfold logErr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hη1.le
  have := mul_le_mul_of_nonneg_left m1 (by linarith : (0 : ℝ) ≤ 2 + rRel n)
  have := mul_le_mul_of_nonneg_left m3 (by linarith : (0 : ℝ) ≤ 2 * u)
  linarith

theorem rootWeightedErr_eqD {n : ℕ} (f g F G : Poly n) :
    rootWeightedErr f g F G (keySpectrumD T D f g F G).roots =
      2 * ∑ j ∈ Finset.range (n / 2), (slotDiag f g j / qR *
        ‖rootHatD T D j (f := f) (g := g) (F := F) (G := G) - slotMult f g (crossPoly f g F G) j‖) ^ 2 := by
  unfold rootWeightedErr
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨-, hre, him⟩ := keySpectrumD_parts T D f g F G j (Finset.mem_range.1 hj)
  rw [hre, him, mul_pow]
  rfl

include hT hK in
/-- Weighted squared root error with a supplied diagonal: `J_root ≤ JBound n`. -/
theorem root_weighted_error_gen (hD : DiagClose f g D) :
    rootWeightedErr f g F G (keySpectrumD T D f g F G).roots ≤ JBound n := by
  have hA := aMin_pos n
  have hu : (0 : ℝ) ≤ u := by unfold u; positivity
  have hd0 := dAMax_nonneg n
  have hq : (0 : ℝ) < qR := by unfold qR; norm_num
  have hη1 : 0 < 1 - etaA n := by
    obtain ⟨m1, -⟩ := diagA_margin n hK.deg
    unfold etaA; rw [sub_pos, div_lt_one hA]; linarith
  set K := qR * (1 - etaA n) with hKdef
  have hK0 : 0 < K := mul_pos hq hη1
  set w : ℕ → ℝ := fun j => slotDiag f g j / qR *
    ‖rootHatD T D j (f := f) (g := g) (F := F) (G := G) - slotMult f g (crossPoly f g F G) j‖
  set A : ℕ → ℝ := fun j => (1 + 5 * u) / K * ‖cHat T f g F G j - slotB f g F G j‖
  set B : ℕ → ℝ := fun j => dAMax n / K * (‖slotB f g F G j‖ / slotDiag f g j)
  set C : ℕ → ℝ := fun j => 5 * u / K * ‖slotB f g F G j‖
  set Dd : ℕ → ℝ := fun j => 3 * Real.sqrt 2 * u * (slotDiag f g j / qR)
  have hA0 : ∀ j, 0 ≤ A j := fun j => by positivity
  have hB0 : ∀ j, 0 ≤ B j := fun j => by
    have := slotDiag_nonneg f g j
    positivity
  have hC0 : ∀ j, 0 ≤ C j := fun j => by positivity
  have hD0 : ∀ j, 0 ≤ Dd j := fun j => by
    have := slotDiag_nonneg f g j
    positivity
  have hw0 : ∀ j, 0 ≤ w j := fun j => by
    have := slotDiag_nonneg f g j
    positivity
  have hw : ∀ j ∈ Finset.range (n / 2), w j ≤ A j + B j + C j + Dd j := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨h1, -⟩ := slotDiag_bounds hK j hj
    have ha : 0 < slotDiag f g j := lt_of_lt_of_le hA h1
    obtain ⟨-, -, hlo, -⟩ := gram_range_close hK D hD j hj
    have hah : 0 < aHatD D j := lt_of_lt_of_le (mul_pos hη1 ha) hlo
    have hqt := slot_quot_close T hK D hD j hj
    obtain ⟨r1, r2⟩ := slot_round_gen T hK D hD j hj
    set Q := cHat T f g F G j / (aHatD D j : ℂ)
    set ℓ := slotMult f g (crossPoly f g F G) j
    set Rt := rootHatD T D j (f := f) (g := g) (F := F) (G := G)
    set a := slotDiag f g j
    set ah := aHatD D j
    set nB := ‖slotB f g F G j‖
    set nE := ‖cHat T f g F G j - slotB f g F G j‖
    have hR : ‖Rt - Q‖ ≤ 5 * u * ‖Q‖ + Real.sqrt 2 * (3 * u) :=
      norm_newton Rt Q (5 * u) (3 * u) (by positivity) (by positivity) r1 r2
    have hratio : a / qR / ah ≤ 1 / K := by
      rw [hKdef, div_div, div_le_div_iff₀ (mul_pos hq hah) hK0, one_mul]
      have := mul_le_mul_of_nonneg_left hlo hq.le
      nlinarith
    have hQn : ‖Q‖ = ‖cHat T f g F G j‖ / ah := by
      simp only [Q]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hah]
    have hcB : ‖cHat T f g F G j‖ ≤ nB + nE := by
      have := norm_sub_norm_le (cHat T f g F G j) (slotB f g F G j); simp only [nB, nE]; linarith
    have k1 : a / qR * ‖Q‖ ≤ (nB + nE) / K := by
      rw [hQn]
      have e : a / qR * (‖cHat T f g F G j‖ / ah) = ‖cHat T f g F G j‖ * (a / qR / ah) := by ring
      rw [e]
      calc _ ≤ ‖cHat T f g F G j‖ * (1 / K) := mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
        _ ≤ (nB + nE) * (1 / K) := mul_le_mul_of_nonneg_right hcB (by positivity)
        _ = _ := by rw [mul_one_div]
    have k2 : a / qR * ‖Q - ℓ‖ ≤ (nE + dAMax n * (nB / a)) / K := by
      have e : a / qR * ‖Q - ℓ‖ = (‖Q - ℓ‖ * ah) * (a / qR / ah) := by field_simp
      rw [e]
      have hnum0 : 0 ≤ nE + dAMax n * (nB / a) := by positivity
      calc _ ≤ (nE + dAMax n * (nB / a)) * (a / qR / ah) := mul_le_mul_of_nonneg_right hqt (by positivity)
        _ ≤ (nE + dAMax n * (nB / a)) * (1 / K) := mul_le_mul_of_nonneg_left hratio hnum0
        _ = _ := by rw [mul_one_div]
    have tri : ‖Rt - ℓ‖ ≤ ‖Rt - Q‖ + ‖Q - ℓ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have k3 : w j ≤ a / qR * (5 * u * ‖Q‖ + Real.sqrt 2 * (3 * u)) + a / qR * ‖Q - ℓ‖ := by
      show a / qR * ‖Rt - ℓ‖ ≤ _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have k5 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 5 * u)
    have e6 : 5 * u * ((nB + nE) / K) + (nE + dAMax n * (nB / a)) / K =
        (1 + 5 * u) / K * nE + dAMax n / K * (nB / a) + 5 * u / K * nB := by
      field_simp; ring
    have e7 : a / qR * (5 * u * ‖Q‖ + Real.sqrt 2 * (3 * u)) =
        5 * u * (a / qR * ‖Q‖) + 3 * Real.sqrt 2 * u * (a / qR) := by ring
    show w j ≤ (1 + 5 * u) / K * nE + dAMax n / K * (nB / a) + 5 * u / K * nB + 3 * Real.sqrt 2 * u * (a / qR)
    linarith
  have four := sqrt_sum_four (Finset.range (n / 2)) w A B C Dd hA0 hB0 hC0 hD0 hw hw0
  have nA : Real.sqrt (∑ j ∈ Finset.range (n / 2), A j ^ 2) ≤ (1 + 5 * u) / K * EBTwo n := by
    simp only [A]
    rw [sqrt_sum_mul_sq _ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (cross_error T hT hK).2 (by positivity)
  have hIo := sum_inv_slotDiag hK
  have nB : Real.sqrt (∑ j ∈ Finset.range (n / 2), B j ^ 2) ≤ dAMax n / K * Real.sqrt (cStar n * IOne n) := by
    simp only [B]
    rw [sqrt_sum_mul_sq _ _ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    calc _ ≤ ∑ j ∈ Finset.range (n / 2), cStar n * (1 / slotDiag f g j) := by
          apply Finset.sum_le_sum; intro j hj
          rw [mul_one_div]; exact (slotB_bounds hK j (Finset.mem_range.1 hj)).2.1
      _ = cStar n * ∑ j ∈ Finset.range (n / 2), 1 / slotDiag f g j := by rw [Finset.mul_sum]
      _ ≤ cStar n * IOne n := mul_le_mul_of_nonneg_left hIo (cStar_nonneg n)
  have hSa := sum_slotDiag_le hK
  have nC : Real.sqrt (∑ j ∈ Finset.range (n / 2), C j ^ 2) ≤
      5 * u / K * Real.sqrt (halfN n * cStar n * 16822) := by
    simp only [C]
    rw [sqrt_sum_mul_sq _ _ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    calc _ ≤ ∑ j ∈ Finset.range (n / 2), cStar n * slotDiag f g j := by
          apply Finset.sum_le_sum; intro j hj
          have hj' := Finset.mem_range.1 hj
          obtain ⟨h1, -⟩ := slotDiag_bounds hK j hj'
          have ha : 0 < slotDiag f g j := lt_of_lt_of_le (aMin_pos n) h1
          have b1 := (slotB_bounds hK j hj').1
          have hc := slot_long_le hK j hj'
          rw [div_pow, Real.sq_sqrt ha.le, div_le_iff₀ ha] at b1
          nlinarith
      _ = cStar n * ∑ j ∈ Finset.range (n / 2), slotDiag f g j := by rw [Finset.mul_sum]
      _ ≤ cStar n * (halfN n * 16822) := mul_le_mul_of_nonneg_left hSa (cStar_nonneg n)
      _ = _ := by ring
  have hH := sum_sq_slotDiag hK
  have nD : Real.sqrt (∑ j ∈ Finset.range (n / 2), Dd j ^ 2) ≤ 3 * u * Real.sqrt (2 * hSum (halfN n)) := by
    simp only [Dd]
    rw [sqrt_sum_mul_sq _ _ (by positivity)]
    have hH0 : 0 ≤ hSum (halfN n) := le_trans (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hH
    have h1 : Real.sqrt (∑ j ∈ Finset.range (n / 2), (slotDiag f g j / qR) ^ 2) ≤ Real.sqrt (hSum (halfN n)) :=
      Real.sqrt_le_sqrt hH
    have e : 3 * u * Real.sqrt (2 * hSum (halfN n)) = 3 * Real.sqrt 2 * u * Real.sqrt (hSum (halfN n)) := by
      rw [Real.sqrt_mul (by norm_num)]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hJ : Real.sqrt (∑ j ∈ Finset.range (n / 2), w j ^ 2) ≤
      (EBTwo n + dAMax n * Real.sqrt (cStar n * IOne n)
          + 5 * u * (Real.sqrt (halfN n * cStar n * 16822) + EBTwo n)) / (qR * (1 - etaA n))
        + 3 * u * Real.sqrt (2 * hSum (halfN n)) := by
    have eq : (EBTwo n + dAMax n * Real.sqrt (cStar n * IOne n)
          + 5 * u * (Real.sqrt (halfN n * cStar n * 16822) + EBTwo n)) / (qR * (1 - etaA n)) =
        (1 + 5 * u) / K * EBTwo n + dAMax n / K * Real.sqrt (cStar n * IOne n) +
          5 * u / K * Real.sqrt (halfN n * cStar n * 16822) := by
      rw [← hKdef]; field_simp; ring
    rw [eq]; linarith
  rw [rootWeightedErr_eqD]
  unfold JBound
  have hs0 : 0 ≤ ∑ j ∈ Finset.range (n / 2), w j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hJ 2
  rw [Real.sq_sqrt hs0] at this
  show 2 * ∑ j ∈ Finset.range (n / 2), w j ^ 2 ≤ _
  linarith

include hT hK in
/-- Root words with a supplied diagonal: magnitude bounds, Q16.64 cell, no failure flag. -/
theorem root_range_gen (hD : DiagClose f g D) :
    let out := keySpectrumD T D f g F G
    out.roots.length = n ∧ out.diagonal.length = n / 2 ∧
    (∀ i < n, (n = 512 → |(out.roots.getD i 0 : ℝ)| < 67815 / 10 * 2 ^ 64) ∧
              (n = 1024 → |(out.roots.getD i 0 : ℝ)| < 191386 / 10 * 2 ^ 64)) ∧
    (∀ i < n, -Storage.rootLimit ≤ out.roots.getD i 0 ∧ out.roots.getD i 0 < Storage.rootLimit) ∧
    out.bad = false := by
  intro out
  have hn2 : 2 * (n / 2) = n := by rcases hK.deg with h | h <;> subst h <;> rfl
  obtain ⟨l1, l2⟩ := keySpectrumD_lengths T D f g F G
  have mag : ∀ j < n / 2, ∀ x : ℤ, (|(x : ℝ) / 2 ^ 64 - (slotMult f g (crossPoly f g F G) j).re| ≤ e0Bound n ∨
      |(x : ℝ) / 2 ^ 64 - (slotMult f g (crossPoly f g F G) j).im| ≤ e0Bound n) →
      |(x : ℝ)| ≤ (Real.sqrt (cStar n / aMin n) + e0Bound n) * 2 ^ 64 := by
    intro j hj x hx
    have hb := (slotB_bounds hK j hj).2.2
    have hl : ‖slotMult f g (crossPoly f g F G) j‖ ≤ Real.sqrt (cStar n / aMin n) := by
      obtain ⟨h1, -⟩ := slotDiag_bounds hK j hj
      have ha : 0 < slotDiag f g j := lt_of_lt_of_le (aMin_pos n) h1
      have : slotMult f g (crossPoly f g F G) j = slotB f g F G j / (slotDiag f g j : ℂ) := rfl
      rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; exact hb
    have h1 := Complex.abs_re_le_norm (slotMult f g (crossPoly f g F G) j)
    have h2 := Complex.abs_im_le_norm (slotMult f g (crossPoly f g F G) j)
    have hx' : |(x : ℝ) / 2 ^ 64| ≤ Real.sqrt (cStar n / aMin n) + e0Bound n := by
      rcases hx with hx | hx
      · have := abs_sub_abs_le_abs_sub ((x : ℝ) / 2 ^ 64) (slotMult f g (crossPoly f g F G) j).re; linarith
      · have := abs_sub_abs_le_abs_sub ((x : ℝ) / 2 ^ 64) (slotMult f g (crossPoly f g F G) j).im; linarith
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)] at hx'
    exact hx'
  have hall : ∀ i < n, |(out.roots.getD i 0 : ℝ)| ≤ (Real.sqrt (cStar n / aMin n) + e0Bound n) * 2 ^ 64 := by
    intro i hi
    by_cases h : i < n / 2
    · exact mag i h _ (Or.inl (root_component_error_gen T hT hK D hD i h).1)
    · obtain ⟨j, rfl⟩ : ∃ j, i = n / 2 + j := ⟨i - n / 2, by omega⟩
      exact mag j (by omega) _ (Or.inr (root_component_error_gen T hT hK D hD j (by omega)).2)
  have hlim : ∀ i < n, |out.roots.getD i 0| < 2 ^ 79 := by
    intro i hi
    have := hall i hi
    have hm : Real.sqrt (cStar n / aMin n) + e0Bound n < 191386 / 10 := by
      rcases hK.deg with h | h <;> subst h
      · linarith [root_magnitude_512]
      · exact root_magnitude_1024
    have : |(out.roots.getD i 0 : ℝ)| < (2 : ℝ) ^ 79 := by
      calc _ ≤ _ := this
        _ < (191386 / 10) * 2 ^ 64 := by gcongr
        _ < 2 ^ 79 := by norm_num
    exact_mod_cast this
  refine ⟨by rw [← hn2]; exact l2, l1, ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · intro h5; subst h5
      exact lt_of_le_of_lt (hall i hi) (mul_lt_mul_of_pos_right root_magnitude_512 (by positivity))
    · intro h5; subst h5
      exact lt_of_le_of_lt (hall i hi) (mul_lt_mul_of_pos_right root_magnitude_1024 (by positivity))
  · intro i hi
    have := abs_lt.1 (hlim i hi)
    rw [rootLimit_eq]; constructor <;> linarith
  · apply keySpectrumD_bad
    intro j hj
    obtain ⟨g1, g2, -, -⟩ := gram_range_close hK D hD j hj
    obtain ⟨hre, him, hbad⟩ := slotD_fields (D j)
      ((fftTo T (extend (crossPoly f g F G)) (fftDepth n) 0 1).getD j (0, 0)) g1 g2
    show (evaluateSlotD _ _).bad = false
    rw [hbad, ← hre, ← him]
    obtain ⟨-, pre, pim⟩ := keySpectrumD_parts T D f g F G j hj
    have b1 := abs_lt.1 (hlim j (by omega))
    have b2 := abs_lt.1 (hlim (n / 2 + j) (by omega))
    have pre' : out.roots.getD j 0 = (evaluateSlotD (D j)
        ((fftTo T (extend (crossPoly f g F G)) (fftDepth n) 0 1).getD j (0, 0))).re := pre
    have pim' : out.roots.getD (n / 2 + j) 0 = (evaluateSlotD (D j)
        ((fftTo T (extend (crossPoly f g F G)) (fftDepth n) 0 1).getD j (0, 0))).im := pim
    rw [pre'] at b1
    rw [pim'] at b2
    rw [rootLimit_eq]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le]
    refine ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩

end Gen

/-! ### An absolute diagonal error gives `SlotInput` -/

theorem tErr_ge (k : ℕ) : k * tau ≤ tErr k := by
  unfold tErr
  have := one_add_mul_le_pow (by linarith [tau_nonneg] : (-2 : ℝ) ≤ tau) k
  linarith

/-- `d_A ≤ 2 t_k √(N S_*)`, the only numerical condition of the reconnection. -/
theorem dAMax_le (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    dAMax n ≤ 2 * tErr (stages n) * Real.sqrt (halfN n * 16822) := by
  have ht := tErr_ge (stages n)
  have hτ : tau = 708 / 1000 * u := rfl
  have hu : 0 < u := by unfold u; positivity
  rcases hn with rfl | rfl
  · rw [n512_k] at ht ⊢
    rw [n512_N]
    have hs : (2000 : ℝ) ≤ Real.sqrt (((256 : ℕ) : ℝ) * 16822) := le_sqrt_wit (by norm_num) (by norm_num)
    unfold dAMax gainCap
    rw [ite_eq_left rfl]
    push_cast at ht
    nlinarith
  · rw [n1024_k] at ht ⊢
    rw [n1024_N]
    have hs : (2900 : ℝ) ≤ Real.sqrt (((512 : ℕ) : ℝ) * 16822) := le_sqrt_wit (by norm_num) (by norm_num)
    unfold dAMax gainCap
    rw [ite_eq_right (by norm_num)]
    push_cast at ht
    nlinarith

theorem EInf_ge (n : ℕ) : tErr (stages n) * Real.sqrt (halfN n * 16822) ≤ EInf n := by
  unfold EInf
  have h1 : Real.sqrt (halfN n * 16822) ≤ Real.sqrt (n * 16822) := by
    apply Real.sqrt_le_sqrt
    have : ((halfN n : ℕ) : ℝ) ≤ (n : ℝ) := by unfold halfN; exact_mod_cast Nat.div_le_self n 2
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 (tErr_nonneg (stages n))
  have := fInf_nonneg (stages n)
  have := Real.sqrt_nonneg 2
  nlinarith

theorem ETwo_ge (n : ℕ) : tErr (stages n) * Real.sqrt (halfN n * 16822) ≤ ETwo n := by
  unfold ETwo
  have := fTwo_nonneg (stages n)
  have := Real.sqrt_nonneg (2 * halfN n)
  nlinarith

theorem aMin_ge_one (n : ℕ) (hn : n = 512 ∨ n = 1024) : 1 ≤ aMin n := by
  rcases hn with rfl | rfl
  · have := n512_A; linarith
  · have := n1024_A; linarith

theorem IOne_le_one (n : ℕ) (hn : n = 512 ∨ n = 1024) : IOne n ≤ 1 := by
  rcases hn with rfl | rfl
  · rw [n512_I1]; norm_num
  · rw [n1024_I1]; norm_num

/-- An absolute bound `dAMax n` on the Gram words gives `SlotInput` with
`e_j = dAMax n / (2√a_j)`. -/
theorem slotInput_of_close {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (D : ℕ → ℤ)
    (hD : DiagClose f g D) :
    SlotInput n f g D (fun j => dAMax n / (2 * Real.sqrt (slotDiag f g j))) := by
  have hA := aMin_pos n
  have hA1 := aMin_ge_one n hK.deg
  have hd0 := dAMax_nonneg n
  have hdl := dAMax_le n hK.deg
  have hEi := EInf_ge n
  have hE2 := ETwo_ge n
  have hsA : 1 ≤ Real.sqrt (aMin n) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hA1
  have r0 := rRel_nonneg n
  have hrr : rRel n * Real.sqrt (aMin n) = EInf n := by
    unfold rRel; field_simp
  have pos : ∀ j < n / 2, 0 < slotDiag f g j := fun j hj =>
    lt_of_lt_of_le hA (slotDiag_bounds hK j hj).1
  have sq_ge : ∀ j < n / 2, Real.sqrt (aMin n) ≤ Real.sqrt (slotDiag f g j) := fun j hj =>
    Real.sqrt_le_sqrt (slotDiag_bounds hK j hj).1
  have key : ∀ j < n / 2, dAMax n / (2 * Real.sqrt (slotDiag f g j)) ≤ EInf n := by
    intro j hj
    have hs := Real.sqrt_pos.2 (pos j hj)
    rw [div_le_iff₀ (by positivity)]
    have := sq_ge j hj
    nlinarith
  refine ⟨fun j => div_nonneg hd0 (by positivity), key, ?_, ?_, ?_⟩
  · intro j hj
    refine le_trans (key j hj) ?_
    rw [← hrr]
    exact mul_le_mul_of_nonneg_left (sq_ge j hj) r0
  · have e : ∀ j ∈ Finset.range (n / 2), (dAMax n / (2 * Real.sqrt (slotDiag f g j))) ^ 2 =
        dAMax n ^ 2 / 4 * (1 / slotDiag f g j) := by
      intro j hj
      rw [div_pow, mul_pow, Real.sq_sqrt (pos j (Finset.mem_range.1 hj)).le]; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have hI := sum_inv_slotDiag hK
    have hI1 := IOne_le_one n hK.deg
    have hS : 0 ≤ ∑ j ∈ Finset.range (n / 2), 1 / slotDiag f g j :=
      Finset.sum_nonneg (fun j hj => div_nonneg zero_le_one (pos j (Finset.mem_range.1 hj)).le)
    have h1 : dAMax n ^ 2 / 4 * ∑ j ∈ Finset.range (n / 2), 1 / slotDiag f g j ≤ dAMax n ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_left (le_trans hI hI1) (by positivity : (0 : ℝ) ≤ dAMax n ^ 2 / 4)
      linarith
    have h2 : dAMax n ^ 2 / 4 ≤ ETwo n ^ 2 := by
      have hT0 : 0 ≤ tErr (stages n) * Real.sqrt (halfN n * 16822) :=
        mul_nonneg (tErr_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    linarith
  · intro j hj
    have hs := Real.sqrt_pos.2 (pos j hj)
    have h := hD j hj
    have e : (2 + rRel n) * Real.sqrt (slotDiag f g j) * (dAMax n / (2 * Real.sqrt (slotDiag f g j))) =
        (2 + rRel n) / 2 * dAMax n := by field_simp
    rw [e]
    have : dAMax n ≤ (2 + rRel n) / 2 * dAMax n := by nlinarith
    have : (0 : ℝ) ≤ 2 * u := by unfold u; positivity
    linarith

/-! ## I. Gram words from the self-adjoint transform of `A`

`A = f f* + g g*` is an integer polynomial (`Spec.Gram.gramA`); its first `n/2` coefficients go
through the corrected self-adjoint transform (`Spec.SelfAdjoint.fftSelfAdj`), whose output `t` is
the Gram word of slot `t` (same slot order as `fftTo`). The strict estimate of Appendix A.3
is projected to `diagClose_gramWords` for section H and `slotInput_of_close`. -/

section GramWords

open FalconQ64.Spec.SelfAdjoint (Consts fftSelfAdj)

/-- `log₂ n` for the two parameter sets. -/
def saDepth (n : ℕ) : ℕ := if n = 512 then 9 else 10

/-- Input of the self-adjoint transform: the first `n/2` coefficients of `A = f f* + g g*`. -/
def gramInput {n : ℕ} (f g : Poly n) (i : ℕ) : ℤ :=
  if i < n / 2 then Math.Gram.ofFin (crossPoly f g f g) i else 0

/-- The Gram words of the slots for the transform constants `C`. -/
def gramWords (C : Consts) {n : ℕ} (f g : Poly n) : ℕ → ℤ := fftSelfAdj C (saDepth n) (gramInput f g)

/-- The computed spectrum of a key. -/
def keySpectrum (T : Table126) {n : ℕ} (f g F G : Poly n) : SpectrumOut :=
  keySpectrumD T (gramWords Math.SelfAdjoint.refConsts f g) f g F G

theorem slotRoot_exp (n j : ℕ) :
    slotRoot n j = Complex.exp (((Math.SelfAdjoint.theta n j : ℝ) : ℂ) * Complex.I) := by
  unfold slotRoot rootAt Math.SelfAdjoint.theta Math.SelfAdjoint.phi
  rw [omega_eq, cis1024_eq_exp, show n / 2 / 2 = n / 4 by omega]
  push_cast
  rw [add_mul, Complex.exp_add, mul_comm (Complex.exp _)]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h, Complex.exp_pi_mul_I]

theorem eval_re_cos {n : ℕ} (a : Poly n) (θ : ℝ) :
    (eval a (Complex.exp ((θ : ℂ) * Complex.I))).re =
      ∑ i ∈ Finset.range n, (Math.Gram.ofFin a i : ℝ) * Real.cos (i * θ) := by
  unfold eval
  rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range (fun i => (Math.Gram.ofFin a i : ℝ) * Real.cos (i * θ))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Math.Gram.ofFin_val, ← Complex.exp_nat_mul,
    show ((i : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = ((((i : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show ((a i : ℤ) : ℂ) = (((a i : ℤ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The ideal diagonal is the real value `A(z)` of `A = f f* + g g*` at the slot root. -/
theorem slotDiag_eq_eval {n : ℕ} (hn : n = 512 ∨ n = 1024) (f g : Poly n) (j : ℕ) (hj : j < n / 2) :
    slotDiag f g j = (eval (crossPoly f g f g) (slotRoot n j)).re := by
  have hz := rootAt_pow n hn j hj
  have h1 := norm_rootAt (n / 2) j
  unfold slotDiag crossPoly slotRoot
  rw [KeyCondition.eval_add, KeyCondition.eval_negMul _ _ _ hz, KeyCondition.eval_negMul _ _ _ hz,
    KeyCondition.eval_adj _ _ hz h1, KeyCondition.eval_adj _ _ hz h1, Complex.mul_conj, Complex.mul_conj,
    Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]

theorem ofFin_crossPoly (d : ℕ) (f g : Poly (2 ^ d)) (i : ℕ) (hi : i < 2 ^ d) :
    Math.Gram.ofFin (crossPoly f g f g) i =
      Math.Gram.crossCoeff (2 ^ d) (Math.Gram.ofFin f) (Math.Gram.ofFin g) (Math.Gram.ofFin f)
        (Math.Gram.ofFin g) i :=
  (Math.Gram.ofFin_val _ ⟨i, hi⟩).trans (Math.Gram.crossPoly_ofFin d f g f g ⟨i, hi⟩).symm

/-- `A_{n−k} = −A_k` for `0 < k < n`. -/
theorem crossPoly_selfAdj {d : ℕ} (hd : d ≤ 10) {f g F G : Poly (2 ^ d)} (hK : KeyCond (2 ^ d) f g F G)
    (k : ℕ) (hk0 : 0 < k) (hk : k < 2 ^ d) :
    Math.Gram.ofFin (crossPoly f g f g) (2 ^ d - k) = -Math.Gram.ofFin (crossPoly f g f g) k := by
  have hb : ∀ (a : Poly (2 ^ d)), (∀ i, |a i| ≤ 129) → ∀ i < 2 ^ d, |Math.Gram.ofFin a i| ≤ 129 :=
    fun a ha i hi => by unfold Math.Gram.ofFin; rw [dite_eq_left hi]; exact ha _
  rw [ofFin_crossPoly d f g _ (by omega), ofFin_crossPoly d f g k hk]
  exact Math.Gram.gramA_selfAdj d hd _ _ (hb f fun i => (KeyCondition.f_abs_le hK i).1)
    (hb g fun i => (KeyCondition.f_abs_le hK i).2) k hk (by omega)

/-- `|A_k| ≤ ‖f‖² + ‖g‖² ≤ 16822 < 2^15`. -/
theorem gramInput_le_Sstar {d : ℕ} {f g F G : Poly (2 ^ d)} (hK : KeyCond (2 ^ d) f g F G) (i : ℕ) :
    |gramInput f g i| ≤ 16822 := by
  unfold gramInput
  split_ifs with hi
  · have hi' : i < 2 ^ d := lt_of_lt_of_le hi (Nat.div_le_self _ _)
    rw [ofFin_crossPoly d f g i hi']
    have h1 := Math.Gram.gramA_coeff_le (2 ^ d) (by positivity) (Math.Gram.ofFin f) (Math.Gram.ofFin g) i hi'
    have hs : ∑ j ∈ Finset.range (2 ^ d), (Math.Gram.ofFin f j ^ 2 + Math.Gram.ofFin g j ^ 2) =
        sqNorm f + sqNorm g := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => Math.Gram.ofFin f j ^ 2 + Math.Gram.ofFin g j ^ 2)]
      unfold sqNorm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Math.Gram.ofFin_val, Math.Gram.ofFin_val]
    have h2 := hK.norm_le
    unfold Sstar at h2
    push_cast at h2
    linarith
  · norm_num

theorem gramInput_bound {d : ℕ} {f g F G : Poly (2 ^ d)} (hK : KeyCond (2 ^ d) f g F G) (i : ℕ) :
    |gramInput f g i| ≤ 2 ^ 15 :=
  (gramInput_le_Sstar hK i).trans (by norm_num)

/-- Integer pass range from the first half of the recovered Gram polynomial. -/
theorem gramInput_split_range {d : ℕ} (hd : d = 9 ∨ d = 10) {f g F G : Poly (2 ^ d)}
    (hK : KeyCond (2 ^ d) f g F G) (L p : ℕ) (hL : L ≤ d - 2) (hp : p < 2 ^ (d - 1)) :
    |Spec.SelfAdjoint.splitUpTo (2 ^ (d - 1)) (gramInput f g) L p| ≤
      (2 : ℤ) ^ (d - 1) * 16822 ∧ (2 : ℤ) ^ (d - 1) * 16822 < 2 ^ 24 := by
  have h := Math.SelfAdjoint.split_invariant (2 ^ (d - 1)) (gramInput f g) L
    (p % 2 ^ L) (p / 2 ^ L) (Nat.mod_lt _ (by positivity)) (by rw [Nat.mod_add_div]; exact hp)
  rw [Nat.mod_add_div] at h
  rw [h]
  refine ⟨(Math.SelfAdjoint.subPoly_bound _ 16822 (gramInput_le_Sstar hK) L _ _).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
  · rcases hd with rfl | rfl <;> norm_num

/-- The ideal diagonal of slot `j` is the self-adjoint value of the first `n/2` coefficients of
`A` at the angle `θ_j` of the transform. -/
theorem slotDiag_saVal {d : ℕ} (hd : d = 9 ∨ d = 10) {f g F G : Poly (2 ^ d)}
    (hK : KeyCond (2 ^ d) f g F G) (j : ℕ) (hj : j < 2 ^ d / 2) :
    slotDiag f g j = Math.SelfAdjoint.saVal (2 ^ d) (gramInput f g) (Math.SelfAdjoint.theta (2 ^ d) j) := by
  set θ := Math.SelfAdjoint.theta (2 ^ d) j
  have hz : Complex.exp (((((2 ^ d : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) = -1 := by
    have := rootAt_pow (2 ^ d) hK.deg j hj
    rw [show rootAt (2 ^ d / 2) j = slotRoot (2 ^ d) j from rfl, slotRoot_exp, ← Complex.exp_nat_mul] at this
    rw [← this]; congr 1; push_cast; ring
  have hc := congrArg Complex.re hz
  have hs := congrArg Complex.im hz
  rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] at hc
  rw [Complex.exp_ofReal_mul_I_im, Complex.neg_im, Complex.one_im, neg_zero] at hs
  have hn2 : 2 ^ d % 2 = 0 := by rcases hd with rfl | rfl <;> norm_num
  have hn : 2 ≤ 2 ^ d := by rcases hd with rfl | rfl <;> norm_num
  rw [slotDiag_eq_eval hK.deg f g j hj, slotRoot_exp, eval_re_cos,
    Math.SelfAdjoint.sum_cos_selfAdj (2 ^ d) hn2 hn _ θ hc hs
      (fun k hk0 hk => crossPoly_selfAdj (by omega) hK k hk0 hk)]
  have e : ∀ i < 2 ^ d / 2, gramInput f g i = Math.Gram.ofFin (crossPoly f g f g) i :=
    fun i hi => by unfold gramInput; rw [ite_eq_left hi]
  unfold Math.SelfAdjoint.saVal
  rw [e 0 (by omega)]
  congr 2
  exact Finset.sum_congr rfl (fun i hi => by rw [e i (Finset.mem_Ico.1 hi).2])

/-- Appendix A.3 obtains the backward bound from the valid key. The exact
slot diagonal is nonnegative and Parseval gives its required total mass. -/
theorem gramInput_positiveDiagonal {d : ℕ} (hd : d = 9 ∨ d = 10)
    {f g F G : Poly (2 ^ d)} (hK : KeyCond (2 ^ d) f g F G) :
    Math.SelfAdjoint.PositiveDiagonal (gramInput f g) d := by
  have e : 2 ^ d / 2 = 2 ^ (d - 1) := by rcases hd with rfl | rfl <;> norm_num
  have heq : ∀ j < 2 ^ (d - 1), Math.SelfAdjoint.ideal (gramInput f g) d 0 0 j =
      slotDiag f g j := by
    intro j hj
    rw [slotDiag_saVal hd hK j (by rw [e]; exact hj)]
    simp only [Math.SelfAdjoint.ideal, Nat.sub_zero, Math.SelfAdjoint.subPoly]
  constructor
  · intro j hj
    rw [heq j hj]
    exact slotDiag_nonneg f g j
  · have h := sum_slotDiag_le hK
    unfold halfN at h
    rw [e] at h
    push_cast at h
    exact (Finset.sum_congr rfl (fun j hj => heq j (Finset.mem_range.1 hj))).trans_le h

/-- At the base merge, the second integer input is shifted by 64 bits
before multiplication by the high and low parts of the square root. -/
theorem gramInput_sqrt2_range (C : Consts) (hC : Math.SelfAdjoint.ConstsClose C 512)
    {d : ℕ} (hd : d = 9 ∨ d = 10) {f g F G : Poly (2 ^ d)}
    (hK : KeyCond (2 ^ d) f g F G) (r : ℕ) (hr : r < 2 ^ (d - 2)) :
    Math.SelfAdjoint.ProductRange d
      (Spec.SelfAdjoint.splitUpTo (2 ^ (d - 1)) (gramInput f g) (d - 2)
        (r + 2 ^ (d - 2)) * 2 ^ 64) C.sqrt2 C.sqrt2Tail (Real.sqrt 2) := by
  have hp : r + 2 ^ (d - 2) < 2 ^ (d - 1) := by
    rw [show d - 1 = d - 2 + 1 by omega, pow_succ]
    omega
  have hh := (gramInput_split_range hd hK (d - 2) _ le_rfl hp).1
  refine Math.SelfAdjoint.product_range d (by omega) _ _ _ _ ?_
    Math.SelfAdjoint.sqrt2_bounds.2 hC.sq2tail hC.sq2
  have hlt : |Spec.SelfAdjoint.splitUpTo (2 ^ (d - 1)) (gramInput f g) (d - 2)
      (r + 2 ^ (d - 2))| < Math.SelfAdjoint.wordLimit d := by
    unfold Math.SelfAdjoint.wordLimit; omega
  have h := mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℤ) < 2 ^ 64)
  rw [Int.cast_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 ^ 64 : ℤ) : ℝ))]
  exact_mod_cast h

/-- At a later merge the multiplier at `m + t` acts on the second half of
the actual block, at offset `2 k t + r + k`. -/
theorem gramInput_merge_range (C : Consts) (hC : Math.SelfAdjoint.ConstsClose C 512)
    {d : ℕ} (hd : d = 9 ∨ d = 10) {f g F G : Poly (2 ^ d)}
    (hK : KeyCond (2 ^ d) f g F G) (l r t : ℕ) (h1 : 1 ≤ l) (hl : l ≤ d - 2)
    (hr : r < 2 ^ (d - 2 - l)) (ht : t < 2 ^ l) :
    let k := 2 ^ (d - 2 - l)
    let i := 2 ^ l + t
    Math.SelfAdjoint.ProductRange d
      (Math.SelfAdjoint.stage C d (gramInput f g) (l - 1) (2 * k * t + r + k))
      (C.rnj i) (C.tail i) (Math.SelfAdjoint.sConst i) := by
  intro k i
  have hd' : 2 ^ (d - 1) ≤ 512 := by rcases hd with rfl | rfl <;> norm_num
  have hk : 2 ^ (d - 2 - (l - 1)) = 2 * k := by
    rw [show d - 2 - (l - 1) = d - 2 - l + 1 by omega, pow_succ']
  have h := Math.SelfAdjoint.stage_product_range C d hd (hC.mono hd') (gramInput f g)
    (gramInput_positiveDiagonal hd hK) (l - 1) (r + k) t (by omega) (by rw [hk]; omega)
    (by rw [Nat.sub_add_cancel h1]; exact ht) (by omega)
  dsimp only at h
  rw [Nat.sub_add_cancel h1, hk, show r + k + 2 * k * t = 2 * k * t + r + k by ring] at h
  exact h

/-- Strict diagonal error at each actual RFFT word of a valid key. -/
theorem diagClose_gramWords_strict (C : Consts) (hC : Math.SelfAdjoint.ConstsClose C 512) {n : ℕ}
    {f g F G : Poly n} (hK : KeyCond n f g F G) :
    ∀ j < n / 2, |(gramWords C f g j : ℝ) / 2 ^ 64 - slotDiag f g j| < dAMax n := by
  obtain ⟨d, rfl, hd⟩ : ∃ d, n = 2 ^ d ∧ (d = 9 ∨ d = 10) := by
    rcases hK.deg with h | h
    · exact ⟨9, by rw [h]; norm_num, Or.inl rfl⟩
    · exact ⟨10, by rw [h]; norm_num, Or.inr rfl⟩
  intro j hj
  have hdep : saDepth (2 ^ d) = d := by unfold saDepth; rcases hd with rfl | rfl <;> norm_num
  have hj' : j < 2 ^ (d - 1) := by
    have e : 2 ^ d = 2 * 2 ^ (d - 1) := by
      rw [← pow_succ']; congr 1; rcases hd with rfl | rfl <;> norm_num
    rw [e, Nat.mul_div_cancel_left _ (by norm_num)] at hj
    exact hj
  have h := Math.SelfAdjoint.fftSelfAdj_close_diagonal C hC d hd
    (gramInput f g) (gramInput_positiveDiagonal hd hK) j hj'
  rw [slotDiag_saVal hd hK j hj]
  unfold gramWords
  rw [hdep]
  refine h.trans_eq ?_
  unfold dAMax gainCap u
  rcases hd with rfl | rfl <;> norm_num

/-- The two numerical bounds on `d_A` from Appendix A.3 in Q64 units. -/
theorem gramWords_error (C : Consts) (hC : Math.SelfAdjoint.ConstsClose C 512) {n : ℕ}
    {f g F G : Poly n} (hK : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2) :
    |(gramWords C f g j : ℝ) / 2 ^ 64 - slotDiag f g j| <
      (if n = 512 then 5392 else 16400) * u := by
  refine (diagClose_gramWords_strict C hC hK j hj).trans_eq ?_
  unfold dAMax gainCap
  split <;> ring

/-- The maximum `d_A` over the nonempty set of stored frequencies. -/
theorem gramWords_max_error (C : Consts) (hC : Math.SelfAdjoint.ConstsClose C 512) {n : ℕ}
    {f g F G : Poly n} (hK : KeyCond n f g F G) :
    (Finset.range (n / 2)).sup'
      (Finset.nonempty_range_iff.mpr (by rcases hK.deg with h | h <;> rw [h] <;> norm_num))
      (fun j => |(gramWords C f g j : ℝ) / 2 ^ 64 - slotDiag f g j|) <
      (if n = 512 then 5392 else 16400) * u :=
  (Finset.sup'_lt_iff _).2 fun j hj => gramWords_error C hC hK j (Finset.mem_range.1 hj)

/-- Projection used by every subsequent root and expansion error bound. -/
theorem diagClose_gramWords (C : Consts) (hC : Math.SelfAdjoint.ConstsClose C 512) {n : ℕ}
    {f g F G : Poly n} (hK : KeyCond n f g F G) : DiagClose f g (gramWords C f g) :=
  fun j hj => (diagClose_gramWords_strict C hC hK j hj).le

/-! ### The root statements for the computed spectrum -/

theorem slotInput_keySpectrum {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) :
    SlotInput n f g (gramWords Math.SelfAdjoint.refConsts f g)
      (fun j => dAMax n / (2 * Real.sqrt (slotDiag f g j))) :=
  slotInput_of_close hK _ (diagClose_gramWords _ Math.SelfAdjoint.refConsts_close hK)

theorem root_component_error (T : Table126) (hT : TwiddleClose T) {n : ℕ} {f g F G : Poly n}
    (hK : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2) :
    let R := (keySpectrum T f g F G).roots
    |(R.getD j 0 : ℝ) / 2 ^ 64 - (slotMult f g (crossPoly f g F G) j).re| ≤ e0Bound n ∧
      |(R.getD (n / 2 + j) 0 : ℝ) / 2 ^ 64 - (slotMult f g (crossPoly f g F G) j).im| ≤ e0Bound n :=
  root_component_error_gen T hT hK _ (diagClose_gramWords _ Math.SelfAdjoint.refConsts_close hK) j hj

theorem root_diagonal (T : Table126) (_hT : TwiddleClose T) {n : ℕ} {f g F G : Poly n}
    (hK : KeyCond n f g F G) (j : ℕ) (hj : j < n / 2) :
    let D := (keySpectrum T f g F G).diagonal.getD j 0
    16 * 2 ^ 64 < D ∧ D < 2 ^ 88 ∧
      |(D : ℝ) / 2 ^ 64 - slotDiag f g j| ≤ eta n * slotDiag f g j :=
  root_diagonal_gen T hK _ _ (slotInput_keySpectrum hK) j hj

theorem root_diagonal_log (T : Table126) (_hT : TwiddleClose T) {n : ℕ} {f g F G : Poly n}
    (hK : KeyCond n f g F G) :
    Real.sqrt (∑ j ∈ Finset.range (n / 2),
      Real.log (((keySpectrum T f g F G).diagonal.getD j 0 : ℝ) / 2 ^ 64 / slotDiag f g j) ^ 2)
      ≤ logErr n :=
  root_diagonal_log_gen T hK _ _ (slotInput_keySpectrum hK)

theorem root_weighted_error (T : Table126) (hT : TwiddleClose T) {n : ℕ} {f g F G : Poly n}
    (hK : KeyCond n f g F G) :
    rootWeightedErr f g F G (keySpectrum T f g F G).roots ≤ JBound n :=
  root_weighted_error_gen T hT hK _ (diagClose_gramWords _ Math.SelfAdjoint.refConsts_close hK)

theorem root_range (T : Table126) (hT : TwiddleClose T) {n : ℕ} {f g F G : Poly n}
    (hK : KeyCond n f g F G) :
    let out := keySpectrum T f g F G
    out.roots.length = n ∧ out.diagonal.length = n / 2 ∧
    (∀ i < n, (n = 512 → |(out.roots.getD i 0 : ℝ)| < 67815 / 10 * 2 ^ 64) ∧
              (n = 1024 → |(out.roots.getD i 0 : ℝ)| < 191386 / 10 * 2 ^ 64)) ∧
    (∀ i < n, -Storage.rootLimit ≤ out.roots.getD i 0 ∧ out.roots.getD i 0 < Storage.rootLimit) ∧
    out.bad = false :=
  root_range_gen T hT hK _ (diagClose_gramWords _ Math.SelfAdjoint.refConsts_close hK)

/-! ### Links to the computation -/

/-- `keySpectrum` is `evaluate` on the first `n/2` coefficients of `A`. -/
theorem keySpectrum_eq_evaluate (T : Table126) {n : ℕ} (f g F G : Poly n) :
    keySpectrum T f g F G =
      evaluate T Math.SelfAdjoint.refConsts n (saDepth n) (gramInput f g)
        (extend (crossPoly f g F G)) := rfl

theorem intCoeff_ofFn {m : ℕ} (a : Poly m) : Math.Gram.intCoeff (List.ofFn a) = Math.Gram.ofFin a := by
  funext k
  unfold Math.Gram.intCoeff Math.Gram.ofFin
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; simp

/-- The list `Spec.Gram.gramA` (from the work buffer of `bind_lifted`) read as a function is
`gramInput`. -/
theorem gramA_eq_gramInput (d : ℕ) (h9 : 9 ≤ d) (hd : d ≤ 10) (f g F : Poly (2 ^ d))
    (hf8 : ∀ i, -128 ≤ f i ∧ f i ≤ 127) (hg8 : ∀ i, -128 ≤ g i ∧ g i ≤ 127)
    (hF8 : ∀ i, -128 ≤ F i ∧ F i ≤ 127) :
    (fun i => (FalconQ64.Spec.Gram.gramA (2 ^ d)
        (FalconQ64.Spec.Gram.bindLifted (List.ofFn f) (List.ofFn g) (List.ofFn F)).2.1).getD i 0) =
      gramInput f g := by
  rw [Math.Gram.gramA_exact d hd h9 _ _ _ (by simp) (by simp) (by simp)
    (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hf8 i)
    (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hg8 i)
    (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hF8 i)]
  funext i
  rw [Math.Gram.getD_map_range, intCoeff_ofFn, intCoeff_ofFn]
  unfold gramInput
  split_ifs with h
  · exact (ofFin_crossPoly d f g i (lt_of_lt_of_le h (Nat.div_le_self _ _))).symm
  · rfl

end GramWords

end FalconQ64.Math.Spectrum
