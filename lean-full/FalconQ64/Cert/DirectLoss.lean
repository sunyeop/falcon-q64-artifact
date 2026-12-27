/-
The earlier estimate counts attempts. For adaptive signing queries and
reported retry counts, use `Cert.FullQueryLoss.query_loss_le`.

Certificate `Cert.DirectLoss`: the forgery-exponent loss of the SamplerZAC
signer, `direct_loss_numbers` of `Spec.DirectSigner` (`Spec/DirectModel.lean`).

Formula (`Spec.DirectSigner.directLoss`, `N` = number of signing attempts, `N ≤ 2^64`):
  `loss = (1-ab) λ + ab T + b B + ab N 2^λ ε / ln 2`,
  `a = (γ-1)/γ`, `b = (β-1)/β`, `γ = 5120 / 1664`, `β = 1880 / 3072`, `λ = 128 / 256`,
  `ε = 2^-871 / 2^-870`, `B = N · 2n · δ / ln 2` with `δ = directDelta = 2^-78.769 / 2^-79.873`,
  `T = N X̂_γ / ln 2` with `X̂_γ = directXNum / 2^180`.
The proof uses Mathlib's `Real.log_two_gt_d9` (`0.6931471803 < ln 2`) and the upward dyadic
`deltaUp512 / 2^256 ≥ 2^-78.769`, `deltaUp1024 / 2^256 ≥ 2^-79.873` (checked by the kernel).

Results (`direct_loss_512_sharp`, `direct_loss_1024_sharp`): loss < 0.1706152 (margin to 0.171:
> 0.00038 bits) and < 0.4473259 (margin to 0.448: > 0.00067 bits); the exact values at `N = 2^64`
are 0.17061519… and 0.44732587….
Witness generator: `scripts/direct/loss_cert.py`; it only produces the integers below.
-/
import FalconQ64.Spec.DirectModel
import FalconQ64.Math.CandidateNumbers
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
-- `norm_num` evaluates `2^871` and `2^870` exactly.
set_option exponentiation.threshold 1024

namespace FalconQ64.Cert.DirectLoss

open FalconQ64.Spec FalconQ64.Spec.DirectSigner
open FalconQ64.Math.CandidateDist (degOf degOf_512 degOf_1024)

/-- `lossL γ β λ T B = (1-ab) λ + ab T + b B` (`a = (γ-1)/γ`, `b = (β-1)/β`). -/
theorem lossL_eq (γ β lam T B : ℝ) (hγ : γ ≠ 0) (hβ : β ≠ 0) :
    Math.lossL γ β lam T B =
      (1 - (γ - 1) / γ * ((β - 1) / β)) * lam + (γ - 1) / γ * ((β - 1) / β) * T +
        (β - 1) / β * B := by
  unfold Math.lossL Math.lossL0
  field_simp
  ring

/-- **The loss in explicit form** (as evaluated by `scripts/direct/loss_cert.py`). -/
theorem directLoss_eq (n N : ℕ) (hn : n = 512 ∨ n = 1024) :
    directLoss n N =
      let β := directBeta (degOf n)
      let γ : ℝ := directGamma (degOf n)
      let lam := Math.ForgeryBound.lamTable n
      let a := (γ - 1) / γ
      let b := (β - 1) / β
      (1 - a * b) * lam + a * b * directT n N + b * directB n N +
        a * b * (N * (2 : ℝ) ^ lam * directEps n / Real.log 2) := by
  have hβ : directBeta (degOf n) ≠ 0 := by
    rcases hn with rfl | rfl
    · rw [degOf_512]; norm_num [directBeta]
    · rw [degOf_1024]; norm_num [directBeta]
  have hγ : (directGamma (degOf n) : ℝ) ≠ 0 := by
    rcases hn with rfl | rfl
    · rw [degOf_512]; norm_num [directGamma]
    · rw [degOf_1024]; norm_num [directGamma]
  unfold directLoss
  simp only
  rw [lossL_eq _ _ _ _ _ hγ hβ]
  ring

/-- `2^{-k/1000} ≤ a/b` from `b^1000 ≤ a^1000 · 2^k`. -/
theorem two_rpow_milli_le_of_nat (a b k : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : b ^ 1000 ≤ a ^ 1000 * 2 ^ k) :
    (2 : ℝ) ^ (-(k : ℝ) / 1000) ≤ (a : ℝ) / b := by
  have hq : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) hq (by norm_num : (1000 : ℕ) ≠ 0),
    ← Real.rpow_natCast ((2 : ℝ) ^ (-(k : ℝ) / 1000)), ← Real.rpow_mul (by norm_num),
    show -(k : ℝ) / 1000 * ((1000 : ℕ) : ℝ) = -(k : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, div_pow, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-- Least `D` with `2^-78.769 ≤ D/2^256`. -/
def deltaUp512 : ℕ := 224826324970193322110976593407783054222945072460317324

/-- Least `D` with `2^-79.873 ≤ D/2^256`. -/
def deltaUp1024 : ℕ := 104594788555571631048996210530108325920458948159582705

theorem directDelta_le_512 : directDelta .n512 ≤ (deltaUp512 : ℝ) / 2 ^ 256 := by
  have h := two_rpow_milli_le_of_nat deltaUp512 (2 ^ 256) 78769 (by decide) (by positivity)
    (by decide +kernel)
  have e : ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 := by norm_num
  rw [e] at h
  exact h

theorem directDelta_le_1024 : directDelta .n1024 ≤ (deltaUp1024 : ℝ) / 2 ^ 256 := by
  have h := two_rpow_milli_le_of_nat deltaUp1024 (2 ^ 256) 79873 (by decide) (by positivity)
    (by decide +kernel)
  have e : ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 := by norm_num
  rw [e] at h
  exact h

theorem directDelta_nonneg (d : Degree) : 0 ≤ directDelta d := by
  cases d <;> exact Real.rpow_nonneg (by norm_num) _

theorem two_rpow_nat (k : ℕ) : (2 : ℝ) ^ (k : ℝ) = 2 ^ k := Real.rpow_natCast 2 k

theorem two_rpow_neg_nat (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = 1 / 2 ^ k := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]

/-- Monotone replacement of `N`, `δ` and `ln 2`. -/
theorem replace_bound (c0 p q δ D x L N M : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ D) (hL : 0 < L) (hx : L ≤ x) (hN : 0 ≤ N) (hNM : N ≤ M) :
    c0 + N * (p + q * δ) / x ≤ c0 + M * (p + q * D) / L := by
  have h1 : N * (p + q * δ) ≤ M * (p + q * D) :=
    mul_le_mul hNM (by nlinarith) (by positivity) (le_trans hN hNM)
  have h2 : 0 ≤ M * (p + q * D) := by
    have : 0 ≤ D := le_trans hδ0 hδ
    have : 0 ≤ M := le_trans hN hNM
    positivity
  have hx0 : 0 < x := lt_of_lt_of_le hL hx
  have h3 : N * (p + q * δ) / x ≤ M * (p + q * D) / x := div_le_div_of_nonneg_right h1 hx0.le
  have h4 : M * (p + q * D) / x ≤ M * (p + q * D) / L := div_le_div_of_nonneg_left h2 hL hx
  linarith

/-- The loss as `c0 + N (p + q δ)/ln 2` (Falcon-512). -/
theorem directLoss_512_form (N : ℕ) :
    directLoss 512 N = (1 - 5119 / 5120 * (1879 / 1880)) * 128 +
      (N : ℝ) * (5119 / 5120 * (1879 / 1880) * ((directXNum .n512 : ℝ) / 2 ^ 180) +
        5119 / 5120 * (1879 / 1880) * (2 ^ 128 * (1 / 2 ^ 871)) +
        1879 / 1880 * (2 * 512) * directDelta .n512) / Real.log 2 := by
  rw [directLoss_eq 512 N (Or.inl rfl)]
  simp only [degOf_512, directBeta, directGamma, Math.ForgeryBound.lamTable, directT, directB,
    directEps, ite_eq_left]
  rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, two_rpow_nat,
    show (871 : ℝ) = ((871 : ℕ) : ℝ) by norm_num, two_rpow_neg_nat]
  push_cast
  ring

/-- The loss as `c0 + N (p + q δ)/ln 2` (Falcon-1024). -/
theorem directLoss_1024_form (N : ℕ) :
    directLoss 1024 N = (1 - 1663 / 1664 * (3071 / 3072)) * 256 +
      (N : ℝ) * (1663 / 1664 * (3071 / 3072) * ((directXNum .n1024 : ℝ) / 2 ^ 180) +
        1663 / 1664 * (3071 / 3072) * (2 ^ 256 * (1 / 2 ^ 870)) +
        3071 / 3072 * (2 * 1024) * directDelta .n1024) / Real.log 2 := by
  rw [directLoss_eq 1024 N (Or.inr rfl)]
  simp only [degOf_1024, directBeta, directGamma, Math.ForgeryBound.lamTable, directT, directB,
    directEps, show (1024 : ℕ) ≠ 512 by norm_num, ite_eq_right, not_false_eq_true]
  rw [show (256 : ℝ) = ((256 : ℕ) : ℝ) by norm_num, two_rpow_nat,
    show (870 : ℝ) = ((870 : ℕ) : ℝ) by norm_num, two_rpow_neg_nat]
  push_cast
  ring

/-- **Falcon-512, sharp**: for `N ≤ 2^64`, `directLoss 512 N < 0.1706152` bits. -/
theorem direct_loss_512_sharp (N : ℕ) (hN : N ≤ 2 ^ 64) : directLoss 512 N < 1706152 / 10 ^ 7 := by
  rw [directLoss_512_form]
  have hN' : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  refine lt_of_le_of_lt (replace_bound _ _ _ _ _ _ (0.6931471803 : ℝ) _ (2 ^ 64) (by positivity)
    (by norm_num) (directDelta_nonneg _) directDelta_le_512 (by norm_num) Real.log_two_gt_d9.le
    (by positivity) hN') ?_
  norm_num [directXNum, deltaUp512]

/-- **Falcon-1024, sharp**: for `N ≤ 2^64`, `directLoss 1024 N < 0.4473259` bits. -/
theorem direct_loss_1024_sharp (N : ℕ) (hN : N ≤ 2 ^ 64) :
    directLoss 1024 N < 4473259 / 10 ^ 7 := by
  rw [directLoss_1024_form]
  have hN' : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  refine lt_of_le_of_lt (replace_bound _ _ _ _ _ _ (0.6931471803 : ℝ) _ (2 ^ 64) (by positivity)
    (by norm_num) (directDelta_nonneg _) directDelta_le_1024 (by norm_num) Real.log_two_gt_d9.le
    (by positivity) hN') ?_
  norm_num [directXNum, deltaUp1024]

/-- **`direct_loss_numbers`** (`Spec.DirectSigner`): for `N ≤ 2^64` attempts the loss is below
`0.171` (Falcon-512) / `0.448` (Falcon-1024) bits. -/
theorem direct_loss_numbers_holds : direct_loss_numbers := by
  intro n N hn hN
  rcases hn with rfl | rfl
  · have h := direct_loss_512_sharp N hN
    unfold directLossLimit
    rw [ite_eq_left rfl]
    linarith
  · have h := direct_loss_1024_sharp N hN
    unfold directLossLimit
    rw [ite_eq_right (by norm_num)]
    linarith

end FalconQ64.Cert.DirectLoss
