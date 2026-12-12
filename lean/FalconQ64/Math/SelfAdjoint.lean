/-
The mathematics of the real self-adjoint FFT (`Spec/SelfAdjoint.lean`) of key expansion.
Reference: the vendored C code `implementation/c/vendor/c-fn-dsa/sign_xpoly.c` (order of the
real FFT; products by the public constants `RNJ`, `RX_SQRT2` with their tail correction).

Contents.
A. Words: `wrap96` inside the range, the corrected public-constant product
   (`|cmul x r b − x s| ≤ 3/2 + |x|/2^97` word units, i.e. `< 1.75 u` relative to the value
   grid, for `|b| < 2^31`, `|r 2^32 + b − s 2^96| ≤ 1/2` and no overflow).
B. Self-adjoint polynomials as real cosine sums: for the first-half coefficients `c` of a
   self-adjoint polynomial of size `S` (modulo `X^S + 1`), `P(e^{iθ}) = c_0 + 2 Σ_{0<i<S/2} c_i cos(iθ)`
   (`saVal`); the even/odd split `P(X) = E(X²) + X O(X²)` with `Q = (1 + Y) O` gives
   `P(θ) = E(2θ) + Q(2θ)/(2 cos θ)` and `P(θ + π) = E(2θ) − Q(2θ)/(2 cos θ)` when `S θ ≡ π`.
-/
import FalconQ64.Spec.SelfAdjoint
import FalconQ64.Cert.Twiddle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

namespace FalconQ64.Math.SelfAdjoint

open FalconQ64.Spec FalconQ64.Spec.SelfAdjoint FalconQ64.Spec.Spectrum FalconQ64.Cert.Twiddle Finset

/-! ## A. Words -/

theorem wrap96_of (z : ℤ) (h1 : -2 ^ 95 ≤ z) (h2 : z < 2 ^ 95) : wrap96 z = z := by
  unfold wrap96 asSigned asUnsigned
  have hm : (0 : ℤ) ≤ z % 2 ^ 96 := Int.emod_nonneg _ (by norm_num)
  have e : (((z % 2 ^ 96).toNat : ℕ) : ℤ) = z % 2 ^ 96 := Int.toNat_of_nonneg hm
  have e2 : (z % 2 ^ 96).toNat % 2 ^ 96 = (z % 2 ^ 96).toNat := Nat.mod_eq_of_lt (by omega)
  rw [e2]
  norm_num at h1 h2 ⊢
  split_ifs with h <;> omega

/-- Rounding to nearest (ties up) of `z / 2^64`. -/
theorem round64 (z : ℤ) : |(((z + 2 ^ 63) / 2 ^ 64 : ℤ) : ℝ) - (z : ℝ) / 2 ^ 64| ≤ 1 / 2 := by
  have hM : (0 : ℤ) < 2 ^ 64 := by positivity
  have e := Int.emod_add_mul_ediv (z + 2 ^ 63) (2 ^ 64)
  have r0 := Int.emod_nonneg (z + 2 ^ 63) hM.ne'
  have r1 := Int.emod_lt_of_pos (z + 2 ^ 63) hM
  set t := (z + 2 ^ 63) / 2 ^ 64
  set r := (z + 2 ^ 63) % 2 ^ 64
  have e' : (z : ℝ) + 2 ^ 63 = r + 2 ^ 64 * t := by exact_mod_cast e.symm
  have r0' : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have r1' : (r : ℝ) + 1 ≤ 2 ^ 64 := by exact_mod_cast r1
  have h : (t : ℝ) - (z : ℝ) / 2 ^ 64 = (2 ^ 63 - r) / 2 ^ 64 := by field_simp; linarith
  rw [h, abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

/-- Rounding to nearest (ties up) of `z / 2^32`. -/
theorem round32 (z : ℤ) : |(((z + 2 ^ 31) / 2 ^ 32 : ℤ) : ℝ) - (z : ℝ) / 2 ^ 32| ≤ 1 / 2 := by
  have hM : (0 : ℤ) < 2 ^ 32 := by positivity
  have e := Int.emod_add_mul_ediv (z + 2 ^ 31) (2 ^ 32)
  have r0 := Int.emod_nonneg (z + 2 ^ 31) hM.ne'
  have r1 := Int.emod_lt_of_pos (z + 2 ^ 31) hM
  set t := (z + 2 ^ 31) / 2 ^ 32
  set r := (z + 2 ^ 31) % 2 ^ 32
  have e' : (z : ℝ) + 2 ^ 31 = r + 2 ^ 32 * t := by exact_mod_cast e.symm
  have r0' : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have r1' : (r : ℝ) + 1 ≤ 2 ^ 32 := by exact_mod_cast r1
  have h : (t : ℝ) - (z : ℝ) / 2 ^ 32 = (2 ^ 31 - r) / 2 ^ 32 := by field_simp; linarith
  rw [h, abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

/-- The corrected product of an `rx` word by a public constant `s` (`sign_xpoly.c`): with the tail
relation `|r 2^32 + b − s 2^96| ≤ 1/2`, `|b| < 2^31`, `|x| < 2^95` and room for the product,
the result is within `3/2 + |x|/2^97` word units of `x s`. -/
theorem cmul_err (x r b : ℤ) (s : ℝ) (hb : |b| < 2 ^ 31) (hx : |x| < 2 ^ 95)
    (hV : |((r * 2 ^ 32 + b : ℤ) : ℝ) - s * 2 ^ 96| ≤ 1 / 2)
    (hxs : |(x : ℝ) * s| ≤ 2 ^ 95 - 2 ^ 33) :
    |(cmul x r b : ℝ) - x * s| ≤ 3 / 2 + |(x : ℝ)| / 2 ^ 97 := by
  -- integer facts: `x = 2^64 k + ρ`, `|k| ≤ 2^31`
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  have hM : (0 : ℤ) < 2 ^ 64 := by positivity
  have ex := Int.emod_add_mul_ediv x (2 ^ 64)
  have ρ0 := Int.emod_nonneg x hM.ne'
  have ρ1 := Int.emod_lt_of_pos x hM
  have hk1 : x / 2 ^ 64 < 2 ^ 31 := by
    by_contra h; push_neg at h
    have : (2 : ℤ) ^ 64 * 2 ^ 31 ≤ 2 ^ 64 * (x / 2 ^ 64) := mul_le_mul_of_nonneg_left h (by positivity)
    norm_num at this hx2; omega
  have hk2 : -2 ^ 31 ≤ x / 2 ^ 64 := by
    by_contra h; push_neg at h
    have : 2 ^ 64 * (x / 2 ^ 64) ≤ (2 : ℤ) ^ 64 * (-2 ^ 31 - 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    norm_num at this hx1; omega
  set k : ℤ := x / 2 ^ 64 with hk
  set ρ : ℤ := x % 2 ^ 64 with hρ
  set P : ℤ := (x * r + 2 ^ 63) / 2 ^ 64 with hP
  set t : ℤ := (k * b + 2 ^ 31) / 2 ^ 32 with ht
  have hP1 := abs_le.1 (round64 (x * r))
  have ht1 := abs_le.1 (round32 (k * b))
  rw [← hP] at hP1
  rw [← ht] at ht1
  -- real facts
  have ex' : (x : ℝ) = ρ + 2 ^ 64 * k := by exact_mod_cast ex.symm
  have ρ0' : (0 : ℝ) ≤ ρ := by exact_mod_cast ρ0
  have ρ1' : (ρ : ℝ) ≤ 2 ^ 64 := by exact_mod_cast ρ1.le
  have hb' : |(b : ℝ)| ≤ 2 ^ 31 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 31 : ℤ) ≤ b := by omega
      exact_mod_cast this
    · have : b ≤ (2 ^ 31 : ℤ) := by omega
      exact_mod_cast this
  have hk' : |(k : ℝ)| ≤ 2 ^ 31 := by
    rw [abs_le]; constructor
    · exact_mod_cast hk2
    · exact_mod_cast hk1.le
  have hx' : |(x : ℝ)| ≤ 2 ^ 95 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 95 : ℤ) ≤ x := by omega
      exact_mod_cast this
    · have : x ≤ (2 ^ 95 : ℤ) := by omega
      exact_mod_cast this
  set V : ℝ := ((r * 2 ^ 32 + b : ℤ) : ℝ) with hVdef
  have hVr : V = (r : ℝ) * 2 ^ 32 + b := by rw [hVdef]; push_cast; ring
  have hδ : |(x : ℝ) * V / 2 ^ 96 - x * s| ≤ |(x : ℝ)| / 2 ^ 97 := by
    have e : (x : ℝ) * V / 2 ^ 96 - x * s = x * (V - s * 2 ^ 96) / 2 ^ 96 := by ring
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 96)]
    calc |(x : ℝ)| * |V - s * 2 ^ 96| / 2 ^ 96 ≤ |(x : ℝ)| * (1 / 2) / 2 ^ 96 := by gcongr
      _ = |(x : ℝ)| / 2 ^ 97 := by ring
  have hρb : |(ρ : ℝ) * b / 2 ^ 96| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg ρ0', abs_of_pos (by positivity : (0:ℝ) < 2 ^ 96)]
    calc (ρ : ℝ) * |(b : ℝ)| / 2 ^ 96 ≤ 2 ^ 64 * 2 ^ 31 / 2 ^ 96 := by gcongr
      _ = 1 / 2 := by norm_num
  have hxb : |(x : ℝ) * b / 2 ^ 96| ≤ 2 ^ 30 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 96)]
    calc |(x : ℝ)| * |(b : ℝ)| / 2 ^ 96 ≤ 2 ^ 95 * 2 ^ 31 / 2 ^ 96 := by gcongr
      _ = 2 ^ 30 := by norm_num
  have hkb : |(k : ℝ) * b / 2 ^ 32| ≤ 2 ^ 30 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 32)]
    calc |(k : ℝ)| * |(b : ℝ)| / 2 ^ 32 ≤ 2 ^ 31 * 2 ^ 31 / 2 ^ 32 := by gcongr
      _ = 2 ^ 30 := by norm_num
  have hx97 : |(x : ℝ)| / 2 ^ 97 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  obtain ⟨e1, e2⟩ := abs_le.1 hρb
  obtain ⟨f1, f2⟩ := abs_le.1 hxb
  obtain ⟨g1, g2⟩ := abs_le.1 hkb
  obtain ⟨s1, s2⟩ := abs_le.1 hxs
  have hxr : ((x * r : ℤ) : ℝ) / 2 ^ 64 = (x : ℝ) * V / 2 ^ 96 - (x : ℝ) * b / 2 ^ 96 := by
    rw [hVr]; push_cast; ring
  have hkb' : ((k * b : ℤ) : ℝ) / 2 ^ 32 = (k : ℝ) * b / 2 ^ 32 := by push_cast; ring
  have hxbk : (x : ℝ) * b / 2 ^ 96 = (k : ℝ) * b / 2 ^ 32 + (ρ : ℝ) * b / 2 ^ 96 := by
    rw [ex']; ring
  -- the sum and its range
  have hsum : |((P + t : ℤ) : ℝ) - x * s| ≤ 3 / 2 + |(x : ℝ)| / 2 ^ 97 := by
    push_cast
    rw [abs_le]
    constructor <;> linarith [hP1.1, hP1.2, ht1.1, ht1.2]
  have hPr1 : (-(2 : ℝ) ^ 95) ≤ P := by linarith [hP1.1]
  have hPr2 : (P : ℝ) < 2 ^ 95 := by linarith [hP1.2]
  have hPr : -2 ^ 95 ≤ P ∧ P < 2 ^ 95 := ⟨by exact_mod_cast hPr1, by exact_mod_cast hPr2⟩
  have hs3 := abs_le.1 hsum
  have hSr1 : (-(2 : ℝ) ^ 95) ≤ ((P + t : ℤ) : ℝ) := by linarith [hs3.1]
  have hSr2 : ((P + t : ℤ) : ℝ) < 2 ^ 95 := by linarith [hs3.2]
  have hSr : -2 ^ 95 ≤ P + t ∧ P + t < 2 ^ 95 := ⟨by exact_mod_cast hSr1, by exact_mod_cast hSr2⟩
  have hc : cmul x r b = P + t := by
    show wrap96 (wrap96 ((x * r + 2 ^ 63) / 2 ^ 64) + (x / 2 ^ 64 * b + 2 ^ 31) / 2 ^ 32) = P + t
    rw [← hP, wrap96_of P hPr.1 hPr.2, ← hk, ← ht, wrap96_of _ hSr.1 hSr.2]
  rw [hc]
  exact hsum

/-! ## B. Self-adjoint polynomials as cosine sums -/

/-- The value at `e^{iθ}` of the self-adjoint polynomial of size `S` with first-half
coefficients `c`: `c_0 + 2 Σ_{0<i<S/2} c_i cos(iθ)` (`P_{S−i} = −P_i`, `P_{S/2} = 0`, and
`e^{iSθ} = −1`). -/
noncomputable def saVal (S : ℕ) (c : ℕ → ℤ) (θ : ℝ) : ℝ :=
  c 0 + 2 * ∑ i ∈ Ico 1 (S / 2), (c i : ℝ) * Real.cos (i * θ)

/-- Even part `E`: `e_b = c_{2b}`. -/
def splitE (c : ℕ → ℤ) (b : ℕ) : ℤ := c (2 * b)

/-- `Q = (1 + Y) O` for the odd part `O_b = c_{2b+1}`: `q_0 = 2 c_1` (self-adjointness of
`X O(X²)` gives `O_{−1} = O_0` after the wrap), `q_b = c_{2b+1} + c_{2b−1}`. -/
def splitQ (c : ℕ → ℤ) (b : ℕ) : ℤ := if b = 0 then 2 * c 1 else c (2 * b + 1) + c (2 * b - 1)

theorem sum_Ico_even_odd (f : ℕ → ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∑ i ∈ Ico 1 (2 * M), f i = ∑ b ∈ Ico 1 M, f (2 * b) + ∑ b ∈ range M, f (2 * b + 1) := by
  induction M with
  | zero => omega
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0; simp
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega), ih h0, sum_Ico_succ_top (by omega), sum_range_succ]
    ring

/-- The odd part times `2 cos θ` telescopes into the cosine sum of `Q` at `2θ`. -/
theorem odd_tele (c : ℕ → ℤ) (θ : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∑ b ∈ range M, (c (2 * b + 1) : ℝ) * (Real.cos ((2 * b + 2 : ℕ) * θ) + Real.cos ((2 * b : ℕ) * θ)) =
      c 1 + ∑ b ∈ Ico 1 M, ((c (2 * b + 1) : ℝ) + c (2 * b - 1)) * Real.cos ((b : ℕ) * (2 * θ)) +
        c (2 * M - 1) * Real.cos ((2 * M : ℕ) * θ) := by
  induction M with
  | zero => omega
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0; simp; ring
    rw [sum_range_succ, ih h0, sum_Ico_succ_top (by omega)]
    have e1 : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
    have e2 : ((M : ℕ) : ℝ) * (2 * θ) = ((2 * M : ℕ) : ℝ) * θ := by push_cast; ring
    have e3 : ((2 * M + 2 : ℕ) : ℝ) = ((2 * (M + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [e1, e2, e3]
    ring

/-- The even/odd split of the real FFT: for `S = 4M`, `S θ ≡ π` (`cos(S θ/2) = 0`) and `cos θ ≠ 0`,
`P(θ) = E(2θ) + Q(2θ)/(2 cos θ)` and `P(θ + π) = E(2θ) − Q(2θ)/(2 cos θ)`. -/
theorem saVal_split (M : ℕ) (hM : 1 ≤ M) (c : ℕ → ℤ) (θ : ℝ)
    (hθ : Real.cos ((2 * M : ℕ) * θ) = 0) (hc : Real.cos θ ≠ 0) :
    saVal (4 * M) c θ = saVal (2 * M) (splitE c) (2 * θ) + saVal (2 * M) (splitQ c) (2 * θ) / (2 * Real.cos θ) ∧
    saVal (4 * M) c (θ + Real.pi) =
      saVal (2 * M) (splitE c) (2 * θ) - saVal (2 * M) (splitQ c) (2 * θ) / (2 * Real.cos θ) := by
  have h4 : 4 * M / 2 = 2 * M := by omega
  have h2 : 2 * M / 2 = M := by omega
  unfold saVal
  rw [h4, h2]
  -- even and odd parts of the size-`4M` sum
  have hs := sum_Ico_even_odd (fun i => (c i : ℝ) * Real.cos (i * θ)) M hM
  have hsπ := sum_Ico_even_odd (fun i => (c i : ℝ) * Real.cos (i * (θ + Real.pi))) M hM
  rw [hs, hsπ]
  have ev : ∀ b : ℕ, Real.cos (((2 * b : ℕ) : ℝ) * θ) = Real.cos ((b : ℝ) * (2 * θ)) := by
    intro b; congr 1; push_cast; ring
  have evπ : ∀ b : ℕ, Real.cos (((2 * b : ℕ) : ℝ) * (θ + Real.pi)) = Real.cos ((b : ℝ) * (2 * θ)) := by
    intro b
    have : ((2 * b : ℕ) : ℝ) * (θ + Real.pi) = (b : ℝ) * (2 * θ) + (b : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.cos_add_nat_mul_two_pi]
  have odπ : ∀ b : ℕ, Real.cos (((2 * b + 1 : ℕ) : ℝ) * (θ + Real.pi)) = -Real.cos (((2 * b + 1 : ℕ) : ℝ) * θ) := by
    intro b
    have : ((2 * b + 1 : ℕ) : ℝ) * (θ + Real.pi) = ((2 * b + 1 : ℕ) : ℝ) * θ + Real.pi + (b : ℕ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  have hE : ∑ b ∈ Ico 1 M, (c (2 * b) : ℝ) * Real.cos (((2 * b : ℕ) : ℝ) * θ) =
      ∑ b ∈ Ico 1 M, ((splitE c b : ℤ) : ℝ) * Real.cos ((b : ℝ) * (2 * θ)) :=
    sum_congr rfl (fun b _ => by rw [ev]; rfl)
  have hEπ : ∑ b ∈ Ico 1 M, (c (2 * b) : ℝ) * Real.cos (((2 * b : ℕ) : ℝ) * (θ + Real.pi)) =
      ∑ b ∈ Ico 1 M, ((splitE c b : ℤ) : ℝ) * Real.cos ((b : ℝ) * (2 * θ)) :=
    sum_congr rfl (fun b _ => by rw [evπ]; rfl)
  have hOπ : ∑ b ∈ range M, (c (2 * b + 1) : ℝ) * Real.cos (((2 * b + 1 : ℕ) : ℝ) * (θ + Real.pi)) =
      -∑ b ∈ range M, (c (2 * b + 1) : ℝ) * Real.cos (((2 * b + 1 : ℕ) : ℝ) * θ) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl (fun b _ => by rw [odπ]; ring)
  rw [hE, hEπ, hOπ]
  -- the odd part times `2 cos θ`
  have hodd : 2 * Real.cos θ * (2 * ∑ b ∈ range M, (c (2 * b + 1) : ℝ) * Real.cos (((2 * b + 1 : ℕ) : ℝ) * θ)) =
      ((splitQ c 0 : ℤ) : ℝ) + 2 * ∑ b ∈ Ico 1 M, ((splitQ c b : ℤ) : ℝ) * Real.cos ((b : ℝ) * (2 * θ)) := by
    have t := odd_tele c θ M hM
    rw [hθ, mul_zero, add_zero] at t
    have e1 : 2 * Real.cos θ * (2 * ∑ b ∈ range M, (c (2 * b + 1) : ℝ) * Real.cos (((2 * b + 1 : ℕ) : ℝ) * θ)) =
        2 * ∑ b ∈ range M, (c (2 * b + 1) : ℝ) *
          (Real.cos (((2 * b + 2 : ℕ) : ℝ) * θ) + Real.cos (((2 * b : ℕ) : ℝ) * θ)) := by
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl (fun b _ => ?_)
      have e3 : ((2 * b + 2 : ℕ) : ℝ) * θ = ((2 * b + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have e4 : ((2 * b : ℕ) : ℝ) * θ = ((2 * b + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [e3, e4, Real.cos_add, Real.cos_sub]; ring
    rw [e1, t]
    have hq0 : ((splitQ c 0 : ℤ) : ℝ) = 2 * c 1 := by simp [splitQ]
    have hq : ∑ b ∈ Ico 1 M, ((c (2 * b + 1) : ℝ) + c (2 * b - 1)) * Real.cos ((b : ℕ) * (2 * θ)) =
        ∑ b ∈ Ico 1 M, ((splitQ c b : ℤ) : ℝ) * Real.cos ((b : ℝ) * (2 * θ)) := by
      refine sum_congr rfl (fun b hb => ?_)
      have hb0 : b ≠ 0 := by rw [mem_Ico] at hb; omega
      simp [splitQ, hb0]
    rw [hq0, hq]; ring
  have he0 : ((splitE c 0 : ℤ) : ℝ) = c 0 := by simp [splitE]
  rw [he0]
  set X := ∑ b ∈ range M, (c (2 * b + 1) : ℝ) * Real.cos (((2 * b + 1 : ℕ) : ℝ) * θ)
  set Qv := ((splitQ c 0 : ℤ) : ℝ) + 2 * ∑ b ∈ Ico 1 M, ((splitQ c b : ℤ) : ℝ) * Real.cos ((b : ℝ) * (2 * θ))
  have hX : 2 * X = Qv / (2 * Real.cos θ) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hc), ← hodd]; ring
  constructor
  · linear_combination hX
  · linear_combination -hX

/-! ## C. The public constants and the gain

`RNJ[i]` (`2 ≤ i < 512`) is `s_i = 1/(2 cos φ_i)` with `φ_i = π · twiddleNum i / 1024`, the angle of
row `i` of `TWIDDLE126` (Pornin's definition, `sign_xpoly.c` comment above `RNJ`, is the same
angle). The tail relation `|r 2^32 + b − s 2^96| ≤ 1/2` is checked against the quarter-wave sine
witness of `Cert/Twiddle.lean` (`cos φ_i = ± sin(π r/1024)`, enclosure on the `2^144` grid) by
integer comparisons; `constsOk_sound` turns a passing check into `ConstsClose`. No decimal
constant is used. The gain of the error recursion uses the upper bound `2^143 / sineLo r` of
`|s_i|` from the same witness, so it does not depend on the stored words. -/

/-- The angle of `RNJ[i]`. -/
noncomputable def phi (i : ℕ) : ℝ := Real.pi * twiddleNum i / 1024

/-- `s_i = 1/(2 cos φ_i)`. -/
noncomputable def sConst (i : ℕ) : ℝ := 1 / (2 * Real.cos (phi i))

/-- The constants used by a transform of size `n` (`RNJ[i]`, `2 ≤ i < n/2`, and `√2`). -/
structure ConstsClose (C : Consts) (I : ℕ) : Prop where
  rnj : ∀ i, 2 ≤ i → i < I → |((C.rnj i * 2 ^ 32 + C.tail i : ℤ) : ℝ) - sConst i * 2 ^ 96| ≤ 1 / 2
  tail : ∀ i, 2 ≤ i → i < I → |C.tail i| < 2 ^ 31
  sq2 : |((C.sqrt2 * 2 ^ 32 + C.sqrt2Tail : ℤ) : ℝ) - Real.sqrt 2 * 2 ^ 96| ≤ 1 / 2
  sq2tail : |C.sqrt2Tail| < 2 ^ 31

/-- `|V − ±2^239/S| ≤ 1/2` for every `S ∈ [sineLo r, sineHi r]`. -/
def tailEntryOk (V : ℤ) (neg : Bool) (r : ℕ) : Bool :=
  let L : ℤ := sineLo r
  let H : ℤ := sineHi r
  if neg then decide (0 < L) && decide ((-2 * V - 1) * H ≤ 2 ^ 240) && decide (2 ^ 240 ≤ (1 - 2 * V) * L)
  else decide (0 < L) && decide ((2 * V - 1) * H ≤ 2 ^ 240) && decide (2 ^ 240 ≤ (2 * V + 1) * L)

/-- Entry `i` of the constants. -/
def constOk (C : Consts) (i : ℕ) : Bool :=
  let m := twiddleNum i
  decide (0 < m) && decide (m < 1024) &&
    tailEntryOk (C.rnj i * 2 ^ 32 + C.tail i) (entryRef m 0).1 (entryRef m 0).2 &&
    decide (C.tail i < 2 ^ 31) && decide (-2 ^ 31 < C.tail i)

/-- Entries `start, …, start + count − 1`. -/
def constsOk (C : Consts) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, count + 1 => constOk C start && constsOk C (start + 1) count

/-- The `√2` constant. -/
def sqrt2Ok (C : Consts) : Bool :=
  let V := C.sqrt2 * 2 ^ 32 + C.sqrt2Tail
  decide (0 ≤ 2 * V - 1) && decide ((2 * V - 1) ^ 2 ≤ 2 ^ 195) && decide (2 ^ 195 ≤ (2 * V + 1) ^ 2) &&
    decide (C.sqrt2Tail < 2 ^ 31) && decide (-2 ^ 31 < C.sqrt2Tail)

theorem constsOk_get (C : Consts) (start count k : ℕ) (h : constsOk C start count = true) (hk : k < count) :
    constOk C (start + k) = true := by
  induction count generalizing start k with
  | zero => omega
  | succ c ih =>
    simp only [constsOk, Bool.and_eq_true] at h
    rcases k with _ | k
    · rw [Nat.add_zero]; exact h.1
    · have := ih (start + 1) k h.2 (by omega)
      rwa [show start + 1 + k = start + (k + 1) by omega] at this

theorem half_close (V S : ℝ) (hS : 0 < S) (h1 : (2 * V - 1) * S ≤ 2 ^ 240) (h2 : 2 ^ 240 ≤ (2 * V + 1) * S) :
    |V - 2 ^ 239 / S| ≤ 1 / 2 := by
  rw [abs_le]
  constructor
  · have : 2 ^ 239 / S ≤ V + 1 / 2 := by rw [div_le_iff₀ hS]; linarith
    linarith
  · have : V - 1 / 2 ≤ 2 ^ 239 / S := by rw [le_div_iff₀ hS]; linarith
    linarith

theorem check_to_S (W L H S : ℝ) (hL : 0 < L) (hS1 : L ≤ S) (hS2 : S ≤ H)
    (h1 : (2 * W - 1) * H ≤ 2 ^ 240) (h2 : 2 ^ 240 ≤ (2 * W + 1) * L) :
    (2 * W - 1) * S ≤ 2 ^ 240 ∧ 2 ^ 240 ≤ (2 * W + 1) * S := by
  have hp : 0 < 2 * W + 1 := by
    by_contra hc; push_neg at hc
    have : (2 * W + 1) * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hL.le
    linarith [show (0 : ℝ) < 2 ^ 240 by positivity]
  constructor
  · rcases le_or_gt 0 (2 * W - 1) with hv | hv
    · exact le_trans (mul_le_mul_of_nonneg_left hS2 hv) h1
    · have : (2 * W - 1) * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv.le (le_trans hL.le hS1)
      linarith [show (0 : ℝ) < 2 ^ 240 by positivity]
  · exact le_trans h2 (mul_le_mul_of_nonneg_left hS1 hp.le)

/-- `V` within `1/2` of `±2^239/S` for `S` in the witness interval. -/
theorem tailEntryOk_sound (V : ℤ) (neg : Bool) (r : ℕ) (S : ℝ) (hS1 : (sineLo r : ℝ) ≤ S)
    (hS2 : S ≤ (sineHi r : ℝ)) (h : tailEntryOk V neg r = true) :
    0 < S ∧ |(V : ℝ) - (if neg then -1 else 1) * (2 ^ 239 / S)| ≤ 1 / 2 := by
  unfold tailEntryOk at h
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have h0' : (0 : ℝ) < (sineLo r : ℝ) := by exact_mod_cast h0
    have h1' : ((2 * V - 1 : ℤ) : ℝ) * (sineHi r : ℝ) ≤ 2 ^ 240 := by exact_mod_cast h1
    have h2' : (2 : ℝ) ^ 240 ≤ ((2 * V + 1 : ℤ) : ℝ) * (sineLo r : ℝ) := by exact_mod_cast h2
    push_cast at h1' h2'
    have hS : 0 < S := lt_of_lt_of_le h0' hS1
    obtain ⟨a1, a2⟩ := check_to_S (V : ℝ) _ _ S h0' hS1 hS2 h1' h2'
    refine ⟨hS, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact half_close _ S hS a1 a2
  · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have h0' : (0 : ℝ) < (sineLo r : ℝ) := by exact_mod_cast h0
    have h1' : ((-2 * V - 1 : ℤ) : ℝ) * (sineHi r : ℝ) ≤ 2 ^ 240 := by exact_mod_cast h1
    have h2' : (2 : ℝ) ^ 240 ≤ ((1 - 2 * V : ℤ) : ℝ) * (sineLo r : ℝ) := by exact_mod_cast h2
    push_cast at h1' h2'
    have hS : 0 < S := lt_of_lt_of_le h0' hS1
    obtain ⟨a1, a2⟩ := check_to_S (-(V : ℝ)) _ _ S h0' hS1 hS2 (by linarith) (by linarith)
    refine ⟨hS, ?_⟩
    simp only [↓reduceIte]
    have := half_close (-(V : ℝ)) S hS a1 a2
    rw [show (V : ℝ) - -1 * (2 ^ 239 / S) = -(-(V : ℝ) - 2 ^ 239 / S) by ring, abs_neg]
    exact this

/-- `|s_i| ≤ 2^143 / sineLo r` and `cos φ_i ≠ 0`, from the witness alone. -/
theorem sConst_abs_le (i : ℕ) (hm0 : 0 < twiddleNum i) (hm1 : twiddleNum i < 1024)
    (hL : 0 < sineLo (entryRef (twiddleNum i) 0).2) :
    Real.cos (phi i) ≠ 0 ∧ |sConst i| ≤ 2 ^ 143 / (sineLo (entryRef (twiddleNum i) 0).2 : ℝ) := by
  set e := entryRef (twiddleNum i) 0
  have hr := entryRef_le (twiddleNum i) 0 hm1
  obtain ⟨lo, -⟩ := sine_enclosure e.2 hr
  have hc := cos_entry (twiddleNum i) hm0 hm1
  have hphi : phi i = Real.pi * (twiddleNum i : ℕ) / 1024 := rfl
  set sn := Real.sin (Real.pi * (e.2 : ℝ) / 1024)
  have hcos : Real.cos (phi i) = (if e.1 then -1 else 1) * sn := by rw [hphi]; exact hc
  have hL' : (0 : ℝ) < (sineLo e.2 : ℝ) := by exact_mod_cast hL
  have hsn : 0 < sn := by
    have : (0 : ℝ) < 2 ^ 144 * sn := lt_of_lt_of_le hL' lo
    have h2 : (0 : ℝ) < 2 ^ 144 := by positivity
    exact pos_of_mul_pos_right this h2.le
  have habs : |Real.cos (phi i)| = sn := by
    rw [hcos]; cases e.1 <;> simp [abs_of_pos hsn]
  have hne : Real.cos (phi i) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at habs; linarith
  refine ⟨hne, ?_⟩
  unfold sConst
  rw [abs_div, abs_one, abs_mul, abs_two, habs, div_le_div_iff₀ (by positivity) hL']
  nlinarith

/-- Soundness of the check of entry `i`. -/
theorem constOk_sound (C : Consts) (i : ℕ) (h : constOk C i = true) :
    |((C.rnj i * 2 ^ 32 + C.tail i : ℤ) : ℝ) - sConst i * 2 ^ 96| ≤ 1 / 2 ∧ |C.tail i| < 2 ^ 31 := by
  unfold constOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm0, hm1⟩, hT⟩, hb1⟩, hb2⟩ := h
  set m := twiddleNum i
  set e := entryRef m 0
  have hr := entryRef_le m 0 hm1
  obtain ⟨lo, hi⟩ := sine_enclosure e.2 hr
  have hc := cos_entry m hm0 hm1
  obtain ⟨hS, hV⟩ := tailEntryOk_sound _ e.1 e.2 _ lo hi hT
  have hphi : phi i = Real.pi * (m : ℕ) / 1024 := rfl
  set sn := Real.sin (Real.pi * (e.2 : ℝ) / 1024)
  have hcos : Real.cos (phi i) = (if e.1 then -1 else 1) * sn := by rw [hphi]; exact hc
  have hsn : 0 < sn := by
    have h2 : (0 : ℝ) < 2 ^ 144 := by positivity
    exact pos_of_mul_pos_right hS h2.le
  refine ⟨?_, by rw [abs_lt]; constructor <;> omega⟩
  have hs : sConst i * 2 ^ 96 = (if e.1 then -1 else 1) * (2 ^ 239 / (2 ^ 144 * sn)) := by
    unfold sConst; rw [hcos]
    cases e.1 <;> simp <;> field_simp
  rw [hs]; exact hV
/-- Soundness of the `√2` check. -/
theorem sqrt2Ok_sound (C : Consts) (h : sqrt2Ok C = true) :
    |((C.sqrt2 * 2 ^ 32 + C.sqrt2Tail : ℤ) : ℝ) - Real.sqrt 2 * 2 ^ 96| ≤ 1 / 2 ∧ |C.sqrt2Tail| < 2 ^ 31 := by
  unfold sqrt2Ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  set V := C.sqrt2 * 2 ^ 32 + C.sqrt2Tail
  have h0' : (0 : ℝ) ≤ 2 * (V : ℝ) - 1 := by exact_mod_cast h0
  have h1' : (2 * (V : ℝ) - 1) ^ 2 ≤ 2 ^ 195 := by exact_mod_cast h1
  have h2' : (2 : ℝ) ^ 195 ≤ (2 * (V : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  have hs : (Real.sqrt 2 * 2 ^ 96) ^ 2 = 2 ^ 193 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 2 * 2 ^ 96 := by positivity
  refine ⟨?_, by rw [abs_lt]; constructor <;> omega⟩
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (Real.sqrt 2 * 2 ^ 96 - (V : ℝ) - 1 / 2)]
  · nlinarith [sq_nonneg (Real.sqrt 2 * 2 ^ 96 - (V : ℝ) + 1 / 2)]

theorem constsClose_of (C : Consts) (I : ℕ) (h : constsOk C 2 (I - 2) = true) (h2 : sqrt2Ok C = true) :
    ConstsClose C I := by
  have g : ∀ i, 2 ≤ i → i < I → constOk C i = true := fun i hi1 hi2 => by
    have := constsOk_get C 2 (I - 2) (i - 2) h (by omega)
    rwa [show 2 + (i - 2) = i by omega] at this
  obtain ⟨s1, s2⟩ := sqrt2Ok_sound C h2
  exact ⟨fun i a b => (constOk_sound C i (g i a b)).1, fun i a b => (constOk_sound C i (g i a b)).2, s1, s2⟩

/-! ### Reference constants (computed from the witness, checked by the kernel) -/

/-- `V_i ≈ s_i 2^96` from the witness: `±⌊(2^240 + L)/(2L)⌋`. -/
def refV (i : ℕ) : ℤ :=
  let e := entryRef (twiddleNum i) 0
  let L : ℤ := sineLo e.2
  let v := (2 ^ 240 + L) / (2 * L)
  if e.1 then -v else v

/-- `√2 · 2^96` rounded: `(⌊√(2^195)⌋ + 1)/2`. -/
def refV2 : ℤ := ((Nat.sqrt (2 ^ 195) + 1) / 2 : ℕ)

/-- Reference constants: Q64 word `⌊(V + 2^31)/2^32⌋` and tail `V − r 2^32`. -/
def refConsts : Consts where
  rnj := fun i => (refV i + 2 ^ 31) / 2 ^ 32
  tail := fun i => refV i - (refV i + 2 ^ 31) / 2 ^ 32 * 2 ^ 32
  sqrt2 := (refV2 + 2 ^ 31) / 2 ^ 32
  sqrt2Tail := refV2 - (refV2 + 2 ^ 31) / 2 ^ 32 * 2 ^ 32

theorem refConsts_ok_0 : constsOk refConsts 2 126 = true := by decide +kernel
theorem refConsts_ok_1 : constsOk refConsts 128 128 = true := by decide +kernel
theorem refConsts_ok_2 : constsOk refConsts 256 128 = true := by decide +kernel
theorem refConsts_ok_3 : constsOk refConsts 384 128 = true := by decide +kernel
theorem refConsts_sqrt2 : sqrt2Ok refConsts = true := by decide +kernel

/-! ## D. The transform: layout, ideal values, merges

`subPoly a L r` (`r < 2^L`) is the first-half coefficient function of the sub-polynomial of class
`r` after `L` splits (`E` keeps the class, `Q` adds `2^L`); pass 1 leaves its coefficient `b` at
position `r + 2^L b` (`split_invariant`). The ideal value `t` of class `r` at level `L`
(size `S = 2^(ℓ−L)`) is `saVal S (subPoly a L r) (theta S t)` with
`theta S t = φ_{S/4 + ⌊t/2⌋} + π (t mod 2)`; the merges keep it at position `r + 2^L t`. At
`L = 0` these are the values of `A` at the roots of `fftTo`'s slot order. -/

/-- The sub-polynomial of class `r` after `L` splits. -/
def subPoly (a : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, _ => a
  | L + 1, r => if r < 2 ^ L then splitE (subPoly a L r) else splitQ (subPoly a L (r - 2 ^ L))

theorem subPoly_E (a : ℕ → ℤ) (L r : ℕ) (hr : r < 2 ^ L) :
    subPoly a (L + 1) r = splitE (subPoly a L r) := by
  simp [subPoly, hr]

theorem subPoly_Q (a : ℕ → ℤ) (L r : ℕ) (hr : r < 2 ^ L) :
    subPoly a (L + 1) (r + 2 ^ L) = splitQ (subPoly a L r) := by
  simp [subPoly]

/-- Pass 1 leaves coefficient `b` of class `r` at position `r + 2^L b`. -/
theorem split_invariant (hn : ℕ) (a : ℕ → ℤ) (L : ℕ) :
    ∀ r b, r < 2 ^ L → r + 2 ^ L * b < hn → splitUpTo hn a L (r + 2 ^ L * b) = subPoly a L r b := by
  induction L with
  | zero => intro r b hr _; simp at hr; subst hr; simp [splitUpTo, subPoly]
  | succ L ih =>
    intro r b hr hp
    have hK : 0 < 2 ^ L := by positivity
    set K := 2 ^ L with hKdef
    have h2 : 2 ^ (L + 1) = 2 * K := by rw [pow_succ]; ring
    rw [h2] at hr hp ⊢
    show splitLevel hn L (splitUpTo hn a L) (r + 2 * K * b) = subPoly a (L + 1) r b
    have hmod : (r + 2 * K * b) % (2 * K) = r := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    unfold splitLevel
    rw [← hKdef, hmod]
    by_cases hr1 : r < K
    · rw [if_neg (by omega), subPoly_E a L r hr1]
      unfold splitE
      rw [show r + 2 * K * b = r + K * (2 * b) by ring]
      exact ih r (2 * b) hr1 (by rw [show r + K * (2 * b) = r + 2 * K * b by ring]; exact hp)
    · obtain ⟨r', rfl⟩ : ∃ r', r = K + r' := ⟨r - K, by omega⟩
      have hr' : r' < K := by omega
      rw [if_pos ⟨hp, by omega⟩, show K + r' = r' + 2 ^ L by rw [hKdef]; ring, subPoly_Q a L r' hr']
      rw [show r' + 2 ^ L = K + r' by rw [hKdef]; ring]
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        rw [if_neg (by omega), show splitQ (subPoly a L r') 0 = 2 * subPoly a L r' 1 by simp [splitQ]]
        rw [show K + r' + 2 * K * 0 = r' + K * 1 by ring, ih r' 1 hr' (by omega)]
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have hle : 2 * K ≤ K + r' + 2 * K * (b' + 1) := by nlinarith
        rw [if_pos hle]
        simp only [splitQ, if_neg (Nat.succ_ne_zero b')]
        rw [show K + r' + 2 * K * (b' + 1) = r' + K * (2 * (b' + 1) + 1) by ring,
          ih r' _ hr' (by rw [show r' + K * (2 * (b' + 1) + 1) = K + r' + 2 * K * (b' + 1) by ring]; exact hp)]
        rw [show 2 * (b' + 1) - 1 = 2 * b' + 1 by omega,
          show r' + K * (2 * (b' + 1) + 1) - 2 * K = r' + K * (2 * b' + 1) by
            rw [Nat.sub_eq_of_eq_add]; ring,
          ih r' _ hr' (by nlinarith)]

/-- Coefficients grow at most by a factor `2` per split. -/
theorem subPoly_bound (a : ℕ → ℤ) (B : ℤ) (ha : ∀ i, |a i| ≤ B) (L : ℕ) :
    ∀ r i, |subPoly a L r i| ≤ 2 ^ L * B := by
  induction L with
  | zero => intro r i; simpa [subPoly] using ha i
  | succ L ih =>
    intro r i
    have hB : 0 ≤ B := le_trans (abs_nonneg _) (ha 0)
    unfold subPoly
    split_ifs
    · unfold splitE
      have := ih r (2 * i)
      have : (2 : ℤ) ^ L * B ≤ 2 ^ (L + 1) * B := by
        rw [pow_succ]; nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) L]
      linarith
    · unfold splitQ
      split_ifs
      · rw [abs_mul, abs_two, pow_succ]
        have := ih (r - 2 ^ L) 1
        linarith
      · have h1 := ih (r - 2 ^ L) (2 * i + 1)
        have h2 := ih (r - 2 ^ L) (2 * i - 1)
        rw [pow_succ]
        calc _ ≤ |subPoly a L (r - 2 ^ L) (2 * i + 1)| + |subPoly a L (r - 2 ^ L) (2 * i - 1)| := abs_add_le _ _
          _ ≤ _ := by linarith

/-- `|saVal S c θ| ≤ S · max |c_i|`. -/
theorem saVal_bound (S : ℕ) (hS2 : 2 ≤ S) (c : ℕ → ℤ) (B : ℝ) (hc : ∀ i, |(c i : ℝ)| ≤ B) (θ : ℝ) :
    |saVal S c θ| ≤ S * B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hc 0)
  unfold saVal
  have h1 : |∑ i ∈ Ico 1 (S / 2), (c i : ℝ) * Real.cos (i * θ)| ≤ ∑ i ∈ Ico 1 (S / 2), B := by
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun i _ => ?_))
    rw [abs_mul]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (hc i)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
  have hS : ((S / 2 - 1 : ℕ) : ℝ) * 2 + 1 ≤ S := by
    have : (S / 2 - 1) * 2 + 1 ≤ S := by omega
    exact_mod_cast this
  calc |(c 0 : ℝ) + 2 * ∑ i ∈ Ico 1 (S / 2), (c i : ℝ) * Real.cos (i * θ)|
      ≤ |(c 0 : ℝ)| + 2 * |∑ i ∈ Ico 1 (S / 2), (c i : ℝ) * Real.cos (i * θ)| := by
        refine le_trans (abs_add_le _ _) ?_; rw [abs_mul, abs_two]
    _ ≤ B + 2 * (((S / 2 - 1 : ℕ) : ℝ) * B) := by linarith [hc 0]
    _ = (((S / 2 - 1 : ℕ) : ℝ) * 2 + 1) * B := by ring
    _ ≤ S * B := mul_le_mul_of_nonneg_right hS hB

/-! ### Angles (kernel checks on the twiddle numerators) -/

/-- The angle of value `t` of a sub-polynomial of size `S`. -/
noncomputable def theta (S t : ℕ) : ℝ := phi (S / 4 + t / 2) + Real.pi * ((t % 2 : ℕ) : ℝ)

/-- Merge facts for `m` blocks (`m = 2^lm`, children of size `2m`): `2m · twiddleNum(m+t) ≡ 512`
(mod 1024) and `2 twiddleNum(m+t) ≡ ±(twiddleNum(m/2 + ⌊t/2⌋) + 1024 (t mod 2))` (mod 2048). -/
def mergeAnglesOk (m : ℕ) : Bool :=
  (List.range m).all fun t =>
    let w := twiddleNum (m + t)
    let c := twiddleNum (m / 2 + t / 2) + 1024 * (t % 2)
    decide ((2 * m * w) % 1024 = 512) && (decide ((2 * w) % 2048 = c % 2048) || decide ((2 * w + c) % 2048 = 0))

/-- The constants used at level `m` are inside `(0, 1024)` with a positive witness row. -/
def sinePosOk (m : ℕ) : Bool :=
  (List.range m).all fun t =>
    decide (0 < twiddleNum (m + t)) && decide (twiddleNum (m + t) < 1024) &&
      decide (0 < sineLo (entryRef (twiddleNum (m + t)) 0).2)

theorem angles_ok : (List.range 8).all (fun lm => mergeAnglesOk (2 ^ (lm + 1)) && sinePosOk (2 ^ (lm + 1))) = true := by
  decide +kernel

theorem twiddleNum_one' : twiddleNum 1 = 256 := by decide +kernel

theorem cos_congr (x y : ℕ) (h : (x % 2048 = y % 2048) ∨ ((x + y) % 2048 = 0)) (i : ℕ) :
    Real.cos (i * (Real.pi * x / 1024)) = Real.cos (i * (Real.pi * y / 1024)) := by
  rcases h with h | h
  · have e : (x : ℤ) = y + 2048 * (((x : ℤ) - y) / 2048) := by
      have : ((x : ℤ) - y) % 2048 = 0 := by omega
      omega
    have : (i : ℝ) * (Real.pi * x / 1024) = i * (Real.pi * y / 1024) + ((i * (((x : ℤ) - y) / 2048) : ℤ) : ℝ) * (2 * Real.pi) := by
      have e' : (x : ℝ) = y + 2048 * ((((x : ℤ) - y) / 2048 : ℤ) : ℝ) := by exact_mod_cast e
      rw [e']; push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  · have e : (x : ℤ) = -y + 2048 * (((x : ℤ) + y) / 2048) := by
      have : ((x : ℤ) + y) % 2048 = 0 := by omega
      omega
    have : (i : ℝ) * (Real.pi * x / 1024) = -(i * (Real.pi * y / 1024)) + ((i * (((x : ℤ) + y) / 2048) : ℤ) : ℝ) * (2 * Real.pi) := by
      have e' : (x : ℝ) = -y + 2048 * ((((x : ℤ) + y) / 2048 : ℤ) : ℝ) := by exact_mod_cast e
      rw [e']; push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]

theorem saVal_congr (S : ℕ) (c : ℕ → ℤ) (x y : ℝ) (h : ∀ i : ℕ, Real.cos (i * x) = Real.cos (i * y)) :
    saVal S c x = saVal S c y := by
  unfold saVal; congr 2; exact sum_congr rfl (fun i _ => by rw [h i])

/-- The facts of level `m` (`m = 2^lm`, `1 ≤ lm ≤ 8`). -/
theorem level_facts (lm : ℕ) (h1 : 1 ≤ lm) (h9 : lm ≤ 8) (t : ℕ) (ht : t < 2 ^ lm) :
    Real.cos ((2 * 2 ^ lm : ℕ) * phi (2 ^ lm + t)) = 0 ∧
    (∀ i : ℕ, Real.cos (i * (2 * phi (2 ^ lm + t))) = Real.cos (i * theta (2 * 2 ^ lm) t)) ∧
    Real.cos (phi (2 ^ lm + t)) ≠ 0 ∧
    |sConst (2 ^ lm + t)| ≤ 2 ^ 143 / (sineLo (entryRef (twiddleNum (2 ^ lm + t)) 0).2 : ℝ) := by
  have h := angles_ok
  rw [List.all_eq_true] at h
  obtain ⟨lm', rfl⟩ : ∃ lm', lm = lm' + 1 := ⟨lm - 1, by omega⟩
  have hl := h lm' (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, mergeAnglesOk, sinePosOk, List.all_eq_true, List.mem_range] at hl
  obtain ⟨hA, hP⟩ := hl
  have ha := hA t ht
  have hp := hP t ht
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha hp
  obtain ⟨hm, hc⟩ := ha
  obtain ⟨⟨hp0, hp1⟩, hpL⟩ := hp
  obtain ⟨hne, hs⟩ := sConst_abs_le _ hp0 hp1 hpL
  refine ⟨?_, ?_, hne, hs⟩
  · -- `2m · w ≡ 512 (mod 1024)`
    have e : ((2 * 2 ^ (lm' + 1) : ℕ) : ℝ) * phi (2 ^ (lm' + 1) + t) =
        Real.pi / 2 + (((2 * 2 ^ (lm' + 1) * twiddleNum (2 ^ (lm' + 1) + t)) / 1024 : ℕ) : ℝ) * Real.pi := by
      unfold phi
      have := Nat.div_add_mod (2 * 2 ^ (lm' + 1) * twiddleNum (2 ^ (lm' + 1) + t)) 1024
      rw [hm] at this
      have e2 : ((2 * 2 ^ (lm' + 1) * twiddleNum (2 ^ (lm' + 1) + t) : ℕ) : ℝ) =
          1024 * (((2 * 2 ^ (lm' + 1) * twiddleNum (2 ^ (lm' + 1) + t)) / 1024 : ℕ) : ℝ) + 512 := by
        exact_mod_cast this.symm
      push_cast at e2 ⊢
      field_simp
      linarith
    rw [e, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
  · intro i
    have e1 : 2 * phi (2 ^ (lm' + 1) + t) = Real.pi * ((2 * twiddleNum (2 ^ (lm' + 1) + t) : ℕ) : ℝ) / 1024 := by
      unfold phi; push_cast; ring
    have hdiv : 2 * 2 ^ (lm' + 1) / 4 = 2 ^ (lm' + 1) / 2 := by
      rw [pow_succ]; omega
    have e2 : theta (2 * 2 ^ (lm' + 1)) t =
        Real.pi * ((twiddleNum (2 ^ (lm' + 1) / 2 + t / 2) + 1024 * (t % 2) : ℕ) : ℝ) / 1024 := by
      unfold theta phi; rw [hdiv]; push_cast; ring
    rw [e1, e2]
    exact cos_congr _ _ hc i

/-- The ideal value `t` of class `r` at level `L` for `n = 2^ℓ`. -/
noncomputable def ideal (a : ℕ → ℤ) (ℓ L r t : ℕ) : ℝ :=
  saVal (2 ^ (ℓ - L)) (subPoly a L r) (theta (2 ^ (ℓ - L)) t)

/-- The merge of level `lm` (`m = 2^lm` blocks, parent level `L`, `ℓ = L + lm + 2`): the parent
values `2t`, `2t+1` are `E_t ± s_{m+t} Q_t`. -/
theorem ideal_merge (a : ℕ → ℤ) (L lm : ℕ) (h1 : 1 ≤ lm) (h9 : lm ≤ 8) (r t : ℕ) (hr : r < 2 ^ L)
    (ht : t < 2 ^ lm) :
    ideal a (L + lm + 2) L r (2 * t) =
        ideal a (L + lm + 2) (L + 1) r t + sConst (2 ^ lm + t) * ideal a (L + lm + 2) (L + 1) (r + 2 ^ L) t ∧
    ideal a (L + lm + 2) L r (2 * t + 1) =
        ideal a (L + lm + 2) (L + 1) r t - sConst (2 ^ lm + t) * ideal a (L + lm + 2) (L + 1) (r + 2 ^ L) t := by
  obtain ⟨hz, hcong, hne, -⟩ := level_facts lm h1 h9 t ht
  have hS : 2 ^ (L + lm + 2 - L) = 4 * 2 ^ lm := by
    rw [show L + lm + 2 - L = lm + 2 by omega, pow_add]; ring
  have hS1 : 2 ^ (L + lm + 2 - (L + 1)) = 2 * 2 ^ lm := by
    rw [show L + lm + 2 - (L + 1) = lm + 1 by omega, pow_succ]; ring
  have hM : 1 ≤ 2 ^ lm := Nat.one_le_two_pow
  obtain ⟨s1, s2⟩ := saVal_split (2 ^ lm) hM (subPoly a L r) (phi (2 ^ lm + t)) hz hne
  have th0 : theta (4 * 2 ^ lm) (2 * t) = phi (2 ^ lm + t) := by
    unfold theta
    rw [show 4 * 2 ^ lm / 4 = 2 ^ lm by omega, show 2 * t / 2 = t by omega, show 2 * t % 2 = 0 by omega]
    simp
  have th1 : theta (4 * 2 ^ lm) (2 * t + 1) = phi (2 ^ lm + t) + Real.pi := by
    unfold theta
    rw [show 4 * 2 ^ lm / 4 = 2 ^ lm by omega, show (2 * t + 1) / 2 = t by omega,
      show (2 * t + 1) % 2 = 1 by omega]
    simp
  unfold ideal
  rw [hS, hS1, subPoly_E a L r hr, subPoly_Q a L r hr, th0, th1]
  have eE := saVal_congr (2 * 2 ^ lm) (splitE (subPoly a L r)) _ _ hcong
  have eQ := saVal_congr (2 * 2 ^ lm) (splitQ (subPoly a L r)) _ _ hcong
  have hsc : sConst (2 ^ lm + t) = 1 / (2 * Real.cos (phi (2 ^ lm + t))) := rfl
  rw [s1, s2, ← eE, ← eQ, hsc]
  constructor <;> ring

/-- The base (pass 2): values `0`, `1` of a class at level `ℓ − 2` are `c_0 ± √2 c_1`. -/
theorem ideal_base (a : ℕ → ℤ) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (r : ℕ) :
    ideal a ℓ (ℓ - 2) r 0 = subPoly a (ℓ - 2) r 0 + Real.sqrt 2 * subPoly a (ℓ - 2) r 1 ∧
    ideal a ℓ (ℓ - 2) r 1 = subPoly a (ℓ - 2) r 0 - Real.sqrt 2 * subPoly a (ℓ - 2) r 1 := by
  have hS : 2 ^ (ℓ - (ℓ - 2)) = 4 := by rw [show ℓ - (ℓ - 2) = 2 by omega]; norm_num
  have hphi : phi 1 = Real.pi / 4 := by unfold phi; rw [twiddleNum_one']; push_cast; ring
  unfold ideal theta saVal
  rw [hS]
  norm_num [hphi, Real.cos_add_pi, Real.cos_pi_div_four]
  constructor <;> ring

/-! ### The gain (kernel computation over `ℚ`) -/

/-- Upper bound of `|s_i|` from the witness: `2^143 / sineLo r`. -/
def sUp (i : ℕ) : ℚ := 2 ^ 143 / (sineLo (entryRef (twiddleNum i) 0).2 : ℚ)

/-- The error gain: `G_0 = 1` after the `√2` merge, `G_{l+1}(j) = (1 + |s_{2^(l+1)+j}|) G_l(⌊j/2⌋) + 1`
for the outputs of block `j` of merge level `l + 1`. -/
def gainQ : ℕ → ℕ → ℚ
  | 0, _ => 1
  | l + 1, j => (1 + sUp (2 ^ (l + 1) + j)) * gainQ l (j / 2) + 1

/-- Every gain of levels `0 … lmax` is at most `cap`. -/
def gainOk (lmax : ℕ) (cap : ℚ) : Bool :=
  (List.range (lmax + 1)).all fun l => (List.range (2 ^ l)).all fun j => decide (gainQ l j ≤ cap)

/-- Every `sUp` used by levels `1 … lmax` is at most `bound`. -/
def sUpOk (lmax : ℕ) (bound : ℚ) : Bool :=
  (List.range lmax).all fun l => (List.range (2 ^ (l + 1))).all fun t => decide (sUp (2 ^ (l + 1) + t) ≤ bound)

theorem gain_512 : gainOk 7 2696 = true := by decide +kernel
theorem gain_1024 : gainOk 8 8200 = true := by decide +kernel
theorem sUp_ok : sUpOk 8 200 = true := by decide +kernel

theorem gainQ_nonneg (l j : ℕ) : 0 ≤ gainQ l j := by
  induction l generalizing j with
  | zero => simp [gainQ]
  | succ l ih =>
    simp only [gainQ]
    have : 0 ≤ sUp (2 ^ (l + 1) + j) := by unfold sUp; positivity
    have := ih (j / 2)
    positivity

theorem gainOk_get (lmax : ℕ) (cap : ℚ) (h : gainOk lmax cap = true) (l j : ℕ) (hl : l ≤ lmax)
    (hj : j < 2 ^ l) : gainQ l j ≤ cap := by
  unfold gainOk at h
  rw [List.all_eq_true] at h
  have h1 := h l (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at h1
  exact of_decide_eq_true (h1 j (List.mem_range.2 hj))

theorem sUpOk_get (lmax : ℕ) (bound : ℚ) (h : sUpOk lmax bound = true) (lm t : ℕ) (h1 : 1 ≤ lm)
    (hl : lm ≤ lmax) (ht : t < 2 ^ lm) : sUp (2 ^ lm + t) ≤ bound := by
  unfold sUpOk at h
  rw [List.all_eq_true] at h
  obtain ⟨l, rfl⟩ : ∃ l, lm = l + 1 := ⟨lm - 1, by omega⟩
  have h2 := h l (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at h2
  exact of_decide_eq_true (h2 t (List.mem_range.2 ht))

theorem sConst_le_sUp (lm t : ℕ) (h1 : 1 ≤ lm) (h8 : lm ≤ 8) (ht : t < 2 ^ lm) :
    |sConst (2 ^ lm + t)| ≤ (sUp (2 ^ lm + t) : ℝ) := by
  have := (level_facts lm h1 h8 t ht).2.2.2
  unfold sUp; push_cast; exact this

/-! ### The error induction -/

/-- The words after merge level `lm` (`0` = after the `√2` merge). -/
def stage (C : Consts) (ℓ : ℕ) (a : ℕ → ℤ) (lm : ℕ) : ℕ → ℤ :=
  mergeUpTo C ℓ (mergeSqrt2 C (2 ^ (ℓ - 2)) (splitUpTo (2 ^ (ℓ - 1)) a (ℓ - 2))) lm

theorem fftSelfAdj_eq (C : Consts) (ℓ : ℕ) (a : ℕ → ℤ) : fftSelfAdj C ℓ a = stage C ℓ a (ℓ - 2) := rfl

/-- Ideal values are below `2^(ℓ+15)` for coefficients below `2^15`. -/
theorem ideal_bound (a : ℕ → ℤ) (ha : ∀ i, |a i| ≤ 2 ^ 15) (ℓ L r t : ℕ) (hL : L < ℓ) :
    |ideal a ℓ L r t| ≤ 2 ^ (ℓ + 15) := by
  have hc : ∀ i, |((subPoly a L r i : ℤ) : ℝ)| ≤ 2 ^ L * 2 ^ 15 := fun i => by
    have := subPoly_bound a (2 ^ 15) ha L r i
    exact_mod_cast this
  have hS : 2 ≤ 2 ^ (ℓ - L) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (ℓ - L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := saVal_bound (2 ^ (ℓ - L)) hS (subPoly a L r) _ hc (theta (2 ^ (ℓ - L)) t)
  unfold ideal
  refine le_trans h (le_of_eq ?_)
  push_cast
  rw [← pow_add, ← pow_add, show ℓ - L + (L + 15) = ℓ + 15 by omega]

/-- The words of the transform, one level at a time: value `t` of class `r` at level
`L = ℓ − 2 − lm` sits at `r + 2^L t` within `2 G_lm(⌊t/2⌋)` word units of its ideal value. -/
theorem stage_err (C : Consts) (ℓ : ℕ) (hℓ1 : 3 ≤ ℓ) (hℓ2 : ℓ ≤ 10) (hC : ConstsClose C (2 ^ (ℓ - 1)))
    (a : ℕ → ℤ) (ha : ∀ i, |a i| ≤ 2 ^ 15) (cap : ℚ) (hcap : cap ≤ 8200)
    (hg : ∀ l ≤ ℓ - 2, ∀ j < 2 ^ l, gainQ l j ≤ cap) :
    ∀ lm, lm ≤ ℓ - 2 → ∀ r < 2 ^ (ℓ - 2 - lm), ∀ t < 2 ^ (lm + 1),
      |(stage C ℓ a lm (r + 2 ^ (ℓ - 2 - lm) * t) : ℝ) - ideal a ℓ (ℓ - 2 - lm) r t * 2 ^ 64| ≤
        2 * (gainQ lm (t / 2) : ℝ) := by
  have hV : ∀ L r t, L < ℓ → |ideal a ℓ L r t| ≤ 2 ^ 25 := fun L r t hL =>
    le_trans (ideal_bound a ha ℓ L r t hL) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hG : ∀ l ≤ ℓ - 2, ∀ j < 2 ^ l, (gainQ l j : ℝ) ≤ 8200 := fun l hl j hj => by
    have := le_trans (hg l hl j hj) hcap
    exact_mod_cast this
  have hG0 : ∀ l j, (0 : ℝ) ≤ gainQ l j := fun l j => by exact_mod_cast gainQ_nonneg l j
  intro lm
  induction lm with
  | zero =>
    intro _ r hr t ht
    set qn := 2 ^ (ℓ - 2) with hqn
    have hhn : 2 ^ (ℓ - 1) = 2 * qn := by
      rw [hqn, ← pow_succ']; congr 1; omega
    have hr' : r < qn := by simpa using hr
    set A1 := splitUpTo (2 ^ (ℓ - 1)) a (ℓ - 2)
    have c0 : A1 r = subPoly a (ℓ - 2) r 0 := by
      have := split_invariant (2 ^ (ℓ - 1)) a (ℓ - 2) r 0 hr' (by rw [hhn]; omega)
      simpa using this
    have c1 : A1 (r + qn) = subPoly a (ℓ - 2) r 1 := by
      have := split_invariant (2 ^ (ℓ - 1)) a (ℓ - 2) r 1 hr' (by rw [hhn]; omega)
      simpa using this
    have hcb : ∀ i, |((subPoly a (ℓ - 2) r i : ℤ) : ℝ)| ≤ 2 ^ 23 := fun i => by
      have := subPoly_bound a (2 ^ 15) ha (ℓ - 2) r i
      have h2 : (2 : ℤ) ^ (ℓ - 2) * 2 ^ 15 ≤ 2 ^ 23 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact_mod_cast le_trans this h2
    obtain ⟨ib0, ib1⟩ := ideal_base a ℓ (by omega) r
    -- the product by `√2`
    set y : ℤ := subPoly a (ℓ - 2) r 1 * 2 ^ 64
    have hy : |(y : ℝ)| ≤ 2 ^ 87 := by
      have := hcb 1
      have ey : (y : ℝ) = ((subPoly a (ℓ - 2) r 1 : ℤ) : ℝ) * 2 ^ 64 := by simp only [y]; push_cast; ring
      rw [ey, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 64)]
      calc _ ≤ (2 : ℝ) ^ 23 * 2 ^ 64 := by gcongr
        _ = 2 ^ 87 := by norm_num
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hys : |(y : ℝ) * Real.sqrt 2| ≤ 2 ^ 95 - 2 ^ 33 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      calc _ ≤ (2 : ℝ) ^ 87 * 2 := mul_le_mul hy hs2 (Real.sqrt_nonneg _) (by positivity)
        _ ≤ _ := by norm_num
    have hyi : |y| < 2 ^ 95 := by
      have : |(y : ℝ)| < 2 ^ 95 := lt_of_le_of_lt hy (by norm_num)
      exact_mod_cast this
    have hcm := cmul_err y C.sqrt2 C.sqrt2Tail (Real.sqrt 2) hC.sq2tail hyi hC.sq2 hys
    have hcm' : |(cmul y C.sqrt2 C.sqrt2Tail : ℝ) - y * Real.sqrt 2| ≤ 2 := by
      have : |(y : ℝ)| / 2 ^ 97 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hx0 : |((subPoly a (ℓ - 2) r 0 : ℤ) : ℝ) * 2 ^ 64| ≤ 2 ^ 87 := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 64)]
      calc _ ≤ (2 : ℝ) ^ 23 * 2 ^ 64 := by gcongr; exact hcb 0
        _ = 2 ^ 87 := by norm_num
    have hstage : ∀ p, stage C ℓ a 0 p = mergeSqrt2 C qn A1 p := fun p => rfl
    simp only [gainQ, Rat.cast_one, mul_one]
    have ht2 : t = 0 ∨ t = 1 := by simp at ht; omega
    rcases ht2 with rfl | rfl
    · rw [show ℓ - 2 - 0 = ℓ - 2 by omega, mul_zero, add_zero, hstage]
      have hcond : r < qn := hr'
      unfold mergeSqrt2
      simp only [if_pos hcond]
      rw [c1, c0]
      set z := (subPoly a (ℓ - 2) r 0 * 2 ^ 64 + cmul y C.sqrt2 C.sqrt2Tail)
      have hz : |(z : ℝ) - ideal a ℓ (ℓ - 2) r 0 * 2 ^ 64| ≤ 2 := by
        have e : (z : ℝ) - ideal a ℓ (ℓ - 2) r 0 * 2 ^ 64 = (cmul y C.sqrt2 C.sqrt2Tail : ℝ) - y * Real.sqrt 2 := by
          rw [ib0]; simp only [z, y]; push_cast; ring
        rw [e]; exact hcm'
      have hzr : -2 ^ 95 ≤ z ∧ z < 2 ^ 95 := by
        have h1 := abs_le.1 hz
        have h2 := abs_le.1 (hV (ℓ - 2) r 0 (by omega))
        have : -(2 : ℝ) ^ 95 ≤ z ∧ (z : ℝ) < 2 ^ 95 := by constructor <;> linarith
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      rw [wrap96_of z hzr.1 hzr.2]
      exact hz
    · rw [show ℓ - 2 - 0 = ℓ - 2 by omega, mul_one, ← hqn, hstage]
      unfold mergeSqrt2
      simp only [if_neg (show ¬ (r + qn < qn) by omega), if_pos (show r + qn < 2 * qn by omega),
        show r + qn - qn = r by omega]
      rw [c1, c0]
      set z := (subPoly a (ℓ - 2) r 0 * 2 ^ 64 - cmul y C.sqrt2 C.sqrt2Tail)
      have hz : |(z : ℝ) - ideal a ℓ (ℓ - 2) r 1 * 2 ^ 64| ≤ 2 := by
        have e : (z : ℝ) - ideal a ℓ (ℓ - 2) r 1 * 2 ^ 64 = -((cmul y C.sqrt2 C.sqrt2Tail : ℝ) - y * Real.sqrt 2) := by
          rw [ib1]; simp only [z, y]; push_cast; ring
        rw [e, abs_neg]; exact hcm'
      have hzr : -2 ^ 95 ≤ z ∧ z < 2 ^ 95 := by
        have h1 := abs_le.1 hz
        have h2 := abs_le.1 (hV (ℓ - 2) r 1 (by omega))
        have : -(2 : ℝ) ^ 95 ≤ z ∧ (z : ℝ) < 2 ^ 95 := by constructor <;> linarith
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      rw [wrap96_of z hzr.1 hzr.2]
      exact hz
  | succ lm ih =>
    intro hlm r hr t' ht'
    -- parent level `L'`, children level `L = L' + 1`, `m = 2^(lm+1)` blocks of `2k`
    set L' := ℓ - 2 - (lm + 1) with hL'
    have hLL : ℓ - 2 - lm = L' + 1 := by omega
    set k := 2 ^ L' with hk
    set m := 2 ^ (lm + 1) with hm
    set t := t' / 2 with htdef
    have ht : t < 2 ^ (lm + 1) := by
      have : t' < 2 * 2 ^ (lm + 1) := by rw [← pow_succ']; exact ht'
      omega
    have hk0 : 0 < k := by positivity
    have hmk : m * (2 * k) = 2 ^ (ℓ - 1) := by
      rw [hm, hk, ← mul_assoc, mul_comm _ 2, ← pow_succ', ← pow_add]; congr 1; omega
    have hpar := ideal_merge a L' (lm + 1) (by omega) (by omega) r t hr ht
    rw [show L' + (lm + 1) + 2 = ℓ by omega] at hpar
    obtain ⟨hp0, hp1⟩ := hpar
    -- the children
    have hx := ih (by omega) r (by rw [hLL, pow_succ]; omega) t ht
    have hyq := ih (by omega) (r + k) (by rw [hLL, pow_succ]; omega) t ht
    rw [hLL] at hx hyq
    have pos1 : r + 2 ^ (L' + 1) * t = r + 2 * k * t := by rw [pow_succ]; ring
    have pos2 : r + k + 2 ^ (L' + 1) * t = r + 2 * k * t + k := by rw [pow_succ]; ring
    rw [pos1] at hx
    rw [pos2] at hyq
    set E := ideal a ℓ (L' + 1) r t
    set Q := ideal a ℓ (L' + 1) (r + k) t
    set s := sConst (m + t)
    set G := (gainQ lm (t / 2) : ℝ)
    have hGb : G ≤ 8200 := hG lm (by omega) (t / 2) (by rw [pow_succ] at ht; omega)
    have hG0' : 0 ≤ G := hG0 _ _
    have hsU : |s| ≤ (sUp (m + t) : ℝ) := sConst_le_sUp (lm + 1) t (by omega) (by omega) ht
    have hsU' : (sUp (m + t) : ℝ) ≤ 200 := by
      have := sUpOk_get 8 200 sUp_ok (lm + 1) t (by omega) (by omega) ht
      exact_mod_cast this
    have hEb := hV (L' + 1) r t (by omega)
    have hQb := hV (L' + 1) (r + k) t (by omega)
    have hP0b := hV L' r (2 * t) (by omega)
    have hP1b := hV L' r (2 * t + 1) (by omega)
    have hsQ : |s * Q| ≤ 2 ^ 25 := by
      have e : s * Q = (ideal a ℓ L' r (2 * t) - ideal a ℓ L' r (2 * t + 1)) / 2 := by
        rw [hp0, hp1]; ring
      rw [e, abs_div, abs_two, div_le_iff₀ (by norm_num)]
      calc _ ≤ |ideal a ℓ L' r (2 * t)| + |ideal a ℓ L' r (2 * t + 1)| := abs_sub _ _
        _ ≤ _ := by linarith
    -- the corrected product of the `Q` child
    set y := stage C ℓ a lm (r + 2 * k * t + k)
    have hyb : |(y : ℝ)| ≤ 2 ^ 89 + 2 ^ 15 := by
      have h1 := abs_le.1 hyq
      have h2 := abs_le.1 hQb
      rw [abs_le]; constructor <;> linarith
    have hyi : |y| < 2 ^ 95 := by
      have : |(y : ℝ)| < 2 ^ 95 := lt_of_le_of_lt hyb (by norm_num)
      exact_mod_cast this
    have hys : |(y : ℝ) * s| ≤ 2 ^ 95 - 2 ^ 33 := by
      have e : (y : ℝ) * s = ((y : ℝ) - Q * 2 ^ 64) * s + s * Q * 2 ^ 64 := by ring
      rw [e]
      have a1 : |((y : ℝ) - Q * 2 ^ 64) * s| ≤ 2 * 8200 * 200 := by
        rw [abs_mul]
        exact mul_le_mul (by linarith) (le_trans hsU hsU') (abs_nonneg _) (by norm_num)
      have a2 : |s * Q * 2 ^ 64| ≤ 2 ^ 25 * 2 ^ 64 := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 64)]
        exact mul_le_mul_of_nonneg_right hsQ (by positivity)
      calc _ ≤ |((y : ℝ) - Q * 2 ^ 64) * s| + |s * Q * 2 ^ 64| := abs_add_le _ _
        _ ≤ _ := by norm_num at a1 a2 ⊢; linarith
    have hj := (level_facts (lm + 1) (by omega) (by omega) t ht)
    have hidx : 2 ≤ m + t ∧ m + t < 2 ^ (ℓ - 1) := by
      constructor
      · have : 2 ≤ m := by rw [hm]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ lm + 1))
        omega
      · have : m + t < 2 * m := by omega
        have : 2 * m ≤ 2 ^ (ℓ - 1) := by
          rw [hm, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    have hcm := cmul_err y (C.rnj (m + t)) (C.tail (m + t)) s (hC.tail _ hidx.1 hidx.2) hyi
      (hC.rnj _ hidx.1 hidx.2) hys
    have hcm' : |(cmul y (C.rnj (m + t)) (C.tail (m + t)) : ℝ) - y * s| ≤ 7 / 4 := by
      have : |(y : ℝ)| / 2 ^ 97 ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; norm_num at hyb ⊢; linarith
      linarith
    -- the error of `x ± cmul(y)`
    have hsy : |(y : ℝ) * s - s * Q * 2 ^ 64| ≤ (sUp (m + t) : ℝ) * (2 * G) := by
      rw [show (y : ℝ) * s - s * Q * 2 ^ 64 = s * ((y : ℝ) - Q * 2 ^ 64) by ring, abs_mul]
      exact mul_le_mul hsU hyq (abs_nonneg _) (by unfold sUp; positivity)
    have hgain : (gainQ (lm + 1) (t' / 2) : ℝ) = (1 + (sUp (m + t) : ℝ)) * G + 1 := by
      simp only [gainQ, G, htdef, hm]; push_cast; ring
    rw [hgain]
    set x := stage C ℓ a lm (r + 2 * k * t)
    have hstage : stage C ℓ a (lm + 1) = mergeLevel C m (2 ^ (ℓ - 2 - (lm + 1))) (stage C ℓ a lm) := rfl
    rw [hstage]
    have hpos : r + 2 ^ (ℓ - 2 - (lm + 1)) * t' = r + 2 * k * t + k * (t' % 2) := by
      rw [← hL', ← hk]
      have := Nat.div_add_mod t' 2
      rw [← htdef] at this
      nlinarith
    rw [hpos]
    unfold mergeLevel
    rw [← hL', ← hk]
    have hkm : k * (t' % 2) ≤ k := by
      have := Nat.mul_le_mul_left k (show t' % 2 ≤ 1 by omega); simpa using this
    have hrk : r < k := hr
    have hlt2 : r + k * (t' % 2) < 2 * k := by linarith
    have htm : t + 1 ≤ m := by omega
    have hplt : r + 2 * k * t + k * (t' % 2) < m * (2 * k) := by
      have h2 : (t + 1) * (2 * k) ≤ m * (2 * k) := Nat.mul_le_mul_right _ htm
      have e : (t + 1) * (2 * k) = 2 * k * t + 2 * k := by ring
      linarith
    have hdiv : (r + 2 * k * t + k * (t' % 2)) / (2 * k) = t := by
      apply Nat.div_eq_of_lt_le
      · linarith [show t * (2 * k) = 2 * k * t by ring, Nat.zero_le (k * (t' % 2)), Nat.zero_le r]
      · linarith [show (t + 1) * (2 * k) = 2 * k * t + 2 * k by ring]
    have hmod : (r + 2 * k * t + k * (t' % 2)) % (2 * k) = r + k * (t' % 2) := by
      rw [show r + 2 * k * t + k * (t' % 2) = r + k * (t' % 2) + 2 * k * t by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
    simp only [if_pos hplt, hdiv, hmod]
    rcases Nat.mod_two_eq_zero_or_one t' with he | ho
    · -- even output: `x + cmul(y)`
      rw [he, mul_zero, add_zero, add_zero, if_pos (by omega)]
      have ht'' : t' = 2 * t := by omega
      rw [ht''] at ⊢
      set z := x + cmul y (C.rnj (m + t)) (C.tail (m + t))
      have hz : |(z : ℝ) - ideal a ℓ L' r (2 * t) * 2 ^ 64| ≤ 2 * ((1 + (sUp (m + t) : ℝ)) * G + 1) := by
        rw [hp0]
        have e : (z : ℝ) - (E + s * Q) * 2 ^ 64 = ((x : ℝ) - E * 2 ^ 64) +
            ((cmul y (C.rnj (m + t)) (C.tail (m + t)) : ℝ) - y * s) + ((y : ℝ) * s - s * Q * 2 ^ 64) := by
          simp only [z]; push_cast; ring
        rw [e]
        have := abs_add_le (((x : ℝ) - E * 2 ^ 64) + ((cmul y (C.rnj (m + t)) (C.tail (m + t)) : ℝ) - y * s))
          ((y : ℝ) * s - s * Q * 2 ^ 64)
        have := abs_add_le ((x : ℝ) - E * 2 ^ 64) ((cmul y (C.rnj (m + t)) (C.tail (m + t)) : ℝ) - y * s)
        linarith
      have hzr : -2 ^ 95 ≤ z ∧ z < 2 ^ 95 := by
        have h1 := abs_le.1 hz
        have h2 := abs_le.1 hP0b
        have hsu0 : (0 : ℝ) ≤ sUp (m + t) := by unfold sUp; positivity
        have : 2 * ((1 + (sUp (m + t) : ℝ)) * G + 1) ≤ 2 * ((1 + 200) * 8200 + 1) := by
          gcongr
        have : -(2 : ℝ) ^ 95 ≤ z ∧ (z : ℝ) < 2 ^ 95 := by constructor <;> linarith
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      rw [wrap96_of z hzr.1 hzr.2]
      exact hz
    · -- odd output: `x − cmul(y)`
      rw [ho, mul_one, if_neg (by omega), show r + 2 * k * t + k - k = r + 2 * k * t by omega]
      have ht'' : t' = 2 * t + 1 := by omega
      rw [ht''] at ⊢
      set z := x - cmul y (C.rnj (m + t)) (C.tail (m + t))
      have hz : |(z : ℝ) - ideal a ℓ L' r (2 * t + 1) * 2 ^ 64| ≤ 2 * ((1 + (sUp (m + t) : ℝ)) * G + 1) := by
        rw [hp1]
        have e : (z : ℝ) - (E - s * Q) * 2 ^ 64 = ((x : ℝ) - E * 2 ^ 64) -
            ((cmul y (C.rnj (m + t)) (C.tail (m + t)) : ℝ) - y * s) - ((y : ℝ) * s - s * Q * 2 ^ 64) := by
          simp only [z]; push_cast; ring
        rw [e]
        have := abs_sub ((x : ℝ) - E * 2 ^ 64 - ((cmul y (C.rnj (m + t)) (C.tail (m + t)) : ℝ) - y * s))
          ((y : ℝ) * s - s * Q * 2 ^ 64)
        have := abs_sub ((x : ℝ) - E * 2 ^ 64) ((cmul y (C.rnj (m + t)) (C.tail (m + t)) : ℝ) - y * s)
        linarith
      have hzr : -2 ^ 95 ≤ z ∧ z < 2 ^ 95 := by
        have h1 := abs_le.1 hz
        have h2 := abs_le.1 hP1b
        have hsu0 : (0 : ℝ) ≤ sUp (m + t) := by unfold sUp; positivity
        have : 2 * ((1 + (sUp (m + t) : ℝ)) * G + 1) ≤ 2 * ((1 + 200) * 8200 + 1) := by
          gcongr
        have : -(2 : ℝ) ^ 95 ≤ z ∧ (z : ℝ) < 2 ^ 95 := by constructor <;> linarith
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      rw [wrap96_of z hzr.1 hzr.2]
      exact hz

/-- The output word of slot `t` is within `2 · cap` word units of `A(θ_t) · 2^64`. -/
theorem fftSelfAdj_err (C : Consts) (ℓ : ℕ) (hℓ1 : 3 ≤ ℓ) (hℓ2 : ℓ ≤ 10) (hC : ConstsClose C (2 ^ (ℓ - 1)))
    (a : ℕ → ℤ) (ha : ∀ i, |a i| ≤ 2 ^ 15) (cap : ℚ) (hcap : cap ≤ 8200)
    (hg : ∀ l ≤ ℓ - 2, ∀ j < 2 ^ l, gainQ l j ≤ cap) (t : ℕ) (ht : t < 2 ^ (ℓ - 1)) :
    |(fftSelfAdj C ℓ a t : ℝ) - saVal (2 ^ ℓ) a (theta (2 ^ ℓ) t) * 2 ^ 64| ≤ 2 * (cap : ℝ) := by
  have h := stage_err C ℓ hℓ1 hℓ2 hC a ha cap hcap hg (ℓ - 2) le_rfl 0 (by simp) t
    (by rw [show ℓ - 2 + 1 = ℓ - 1 by omega]; exact ht)
  rw [show ℓ - 2 - (ℓ - 2) = 0 by omega] at h
  simp only [pow_zero, one_mul, zero_add] at h
  rw [fftSelfAdj_eq]
  have hgc : (gainQ (ℓ - 2) (t / 2) : ℝ) ≤ cap := by
    have := hg (ℓ - 2) le_rfl (t / 2) (by
      have : t < 2 * 2 ^ (ℓ - 2) := by rw [← pow_succ']; rw [show ℓ - 2 + 1 = ℓ - 1 by omega]; exact ht
      omega)
    exact_mod_cast this
  unfold ideal at h
  simp only [Nat.sub_zero, subPoly] at h
  exact le_trans h (by linarith)

/-! ### The transform at `n = 512, 1024` -/

theorem ConstsClose.mono {C : Consts} {I J : ℕ} (h : ConstsClose C I) (hJ : J ≤ I) : ConstsClose C J :=
  ⟨fun i a b => h.rnj i a (by omega), fun i a b => h.tail i a (by omega), h.sq2, h.sq2tail⟩

theorem constsOk_append (C : Consts) (s a b : ℕ) :
    constsOk C s (a + b) = (constsOk C s a && constsOk C (s + a) b) := by
  induction a generalizing s with
  | zero => simp [constsOk]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [constsOk]
    rw [ih, Bool.and_assoc, show s + 1 + a = s + (a + 1) by omega]

/-- The reference constants serve both sizes (`RNJ[i]`, `2 ≤ i < 512`, and `√2`). -/
theorem refConsts_close : ConstsClose refConsts 512 := by
  have h23 : constsOk refConsts 256 256 = true := by
    have e := constsOk_append refConsts 256 128 128
    rw [refConsts_ok_2, show (256 : ℕ) + 128 = 384 from rfl, refConsts_ok_3] at e
    exact e
  have h1 : constsOk refConsts 128 384 = true := by
    have e := constsOk_append refConsts 128 128 256
    rw [refConsts_ok_1, show (128 : ℕ) + 128 = 256 from rfl, h23] at e
    exact e
  have h0 : constsOk refConsts 2 510 = true := by
    have e := constsOk_append refConsts 2 126 384
    rw [refConsts_ok_0, show (2 : ℕ) + 126 = 128 from rfl, h1] at e
    exact e
  exact constsClose_of refConsts 512 h0 refConsts_sqrt2

/-- Output `t` of the transform of size `2^ℓ ∈ {512, 1024}` is within `2 · gain / 2^64` of
`A(θ_t)`, with gain `2696` (`n = 512`) or `8200` (`n = 1024`). -/
theorem fftSelfAdj_close (C : Consts) (hC : ConstsClose C 512) (ℓ : ℕ) (hℓ : ℓ = 9 ∨ ℓ = 10)
    (a : ℕ → ℤ) (ha : ∀ i, |a i| ≤ 2 ^ 15) (t : ℕ) (ht : t < 2 ^ (ℓ - 1)) :
    |(fftSelfAdj C ℓ a t : ℝ) / 2 ^ 64 - saVal (2 ^ ℓ) a (theta (2 ^ ℓ) t)| ≤
      2 * (if ℓ = 9 then 2696 else 8200) / 2 ^ 64 := by
  have key : ∀ cap : ℚ, cap ≤ 8200 → (∀ l ≤ ℓ - 2, ∀ j < 2 ^ l, gainQ l j ≤ cap) →
      |(fftSelfAdj C ℓ a t : ℝ) / 2 ^ 64 - saVal (2 ^ ℓ) a (theta (2 ^ ℓ) t)| ≤ 2 * (cap : ℝ) / 2 ^ 64 := by
    intro cap hcap hg
    have hC' : ConstsClose C (2 ^ (ℓ - 1)) := hC.mono (by rcases hℓ with rfl | rfl <;> norm_num)
    have h := fftSelfAdj_err C ℓ (by omega) (by omega) hC' a ha cap hcap hg t ht
    rw [show (fftSelfAdj C ℓ a t : ℝ) / 2 ^ 64 - saVal (2 ^ ℓ) a (theta (2 ^ ℓ) t) =
      ((fftSelfAdj C ℓ a t : ℝ) - saVal (2 ^ ℓ) a (theta (2 ^ ℓ) t) * 2 ^ 64) / 2 ^ 64 by ring,
      abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 64)]
    exact div_le_div_of_nonneg_right h (by positivity)
  rcases hℓ with rfl | rfl
  · have := key 2696 (by norm_num) (fun l hl j hj => gainOk_get 7 2696 gain_512 l j hl hj)
    rw [if_pos rfl]; push_cast at this; exact this
  · have := key 8200 le_rfl (fun l hl j hj => gainOk_get 8 8200 gain_1024 l j hl hj)
    rw [if_neg (by norm_num)]; push_cast at this; exact this

/-- For a self-adjoint `a` (`a_{n−k} = −a_k`) and `e^{inθ} = −1`, the real part
`Σ_{i<n} a_i cos(iθ)` of `a(e^{iθ})` is `saVal n a θ`. -/
theorem sum_cos_selfAdj (n : ℕ) (hn2 : n % 2 = 0) (hn : 2 ≤ n) (a : ℕ → ℤ) (θ : ℝ)
    (hc : Real.cos ((n : ℝ) * θ) = -1) (hs : Real.sin ((n : ℝ) * θ) = 0)
    (ha : ∀ k, 0 < k → k < n → a (n - k) = -a k) :
    ∑ i ∈ range n, (a i : ℝ) * Real.cos (i * θ) = saVal n a θ := by
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n / 2, by omega⟩
  have hN0 : a N = 0 := by
    have := ha N (by omega) (by omega)
    rw [show 2 * N - N = N by omega] at this
    omega
  have hrefl : ∑ i ∈ Ico (N + 1) (2 * N), (a i : ℝ) * Real.cos (i * θ) =
      ∑ i ∈ Ico 1 N, (a i : ℝ) * Real.cos (i * θ) := by
    apply Finset.sum_nbij' (fun i => 2 * N - i) (fun i => 2 * N - i)
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_Ico] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_Ico] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_Ico] at hi; omega
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_Ico] at hi; omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      have e1 := ha i (by omega) (by omega)
      have e2 : ((2 * N - i : ℕ) : ℝ) * θ = ((2 * N : ℕ) : ℝ) * θ - i * θ := by
        rw [Nat.cast_sub (by omega)]; ring
      rw [e1, e2, Real.cos_sub, hc, hs]; push_cast; ring
  unfold saVal
  rw [show 2 * N / 2 = N by omega, ← Finset.sum_range_add_sum_Ico _ (show N + 1 ≤ 2 * N by omega),
    Finset.sum_range_succ, hN0, hrefl, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, zero_add, Int.cast_zero, add_zero]
  ring

end FalconQ64.Math.SelfAdjoint
