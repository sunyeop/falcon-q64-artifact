/-
The two event transfers in the single-attempt appendix. The multiplier
uses T₁ = X̂_γ / log 2 and B₁ = 2nδ / log 2, both in bits.
-/
import FalconQ64.Math.FullRetryParameters
import FalconQ64.Math.FullProbability

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (directGamma)
open FalconQ64.Math.CandidateDist (degOf degOf_512 degOf_1024)
open FalconQ64.Math.FullLeaf (betaN delta)
open FalconQ64.Math.FullGaussian (xHat xNum)
open FalconQ64.Math.FullTransfer (Comparison beta_gt gamma_gt)
open FalconQ64.Math.GateEvents (epsTable)
open FalconQ64.Cert.FullQueryLoss (omegaB omegaT omegaB_mem omegaT_mem)

/-- The right hand side of the appendix event bound, at ideal probability p. -/
noncomputable def eventLimit (n : ℕ) (p : ℝ) : ℝ :=
  let γ := (directGamma (degOf n) : ℝ)
  let β := (betaN (degOf n) : ℝ)
  let T := xHat (degOf n) / Real.log 2
  let B := 2 * n * delta (degOf n) / Real.log 2
  (2 : ℝ) ^ (omegaT γ β * T + omegaB β * B) * p ^ omegaT γ β

/-- The two path comparisons imply this bound on any event, with no
finiteness assumption on either of the Gaussian laws. -/
theorem eventLimit_of_comparisons {ι : Type} {Q V P : PMF ι} (n : ℕ)
    (hQ : Comparison (betaN (degOf n) : ℝ) (2 * n * delta (degOf n)) Q V)
    (hT : Comparison (directGamma (degOf n) : ℝ) (xHat (degOf n)) V P)
    (E : Set ι) {p : ℝ} (hp : prob P E ≤ p) :
    prob Q E ≤ eventLimit n p := by
  have h := FullSigningQueries.probability_preservation_bits
    (gamma_gt (degOf n)) (beta_gt (degOf n)) hT.support hQ.support hT.summable hQ.summable
    hT.bits hQ.bits E hp
  refine h.trans_eq ?_
  simp only [eventLimit, omegaT, omegaB]
  rw [add_comm, mul_comm (1 - 1 / (betaN (degOf n) : ℝ))
    (1 - 1 / (directGamma (degOf n) : ℝ))]

private theorem bits_small {x : ℝ} (hx : x ≤ 1 / 2000) :
    x / Real.log 2 ≤ 1 / 1000 := by
  have hl := Real.log_two_gt_d9
  exact (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr (by linarith)

/-- Round the event multiplier with a separate exponent for each
comparison. This keeps the arithmetic in small rational inequalities. -/
theorem eventLimit_le (n : ℕ) (hn : n = 512 ∨ n = 1024) {p lam a b : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ (2:ℝ)^(-lam))
    (ha : a ≤ (lam - 1/1000) * (1 - 1/(directGamma (degOf n) : ℝ)))
    (hb : b ≤ (a - 1/1000) * (1 - 1/(betaN (degOf n) : ℝ))) :
    eventLimit n p ≤ (2:ℝ)^(-b) := by
  let γ := (directGamma (degOf n) : ℝ)
  let β := (betaN (degOf n) : ℝ)
  let T := xHat (degOf n) / Real.log 2
  let B := 2 * n * delta (degOf n) / Real.log 2
  have hγ : 1 < γ := gamma_gt _
  have hβ : 1 < β := beta_gt _
  have hT : T ≤ 1 / 1000 := bits_small (tree_limits (degOf n)).2.2.2
  have hB : B ≤ 1 / 1000 := bits_small (sampler_limits n hn).2.2.2
  have ht : a ≤ (lam - T) * omegaB γ :=
    ha.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hT lam) (omegaB_mem hγ).1)
  have hu : b ≤ ((lam - T) * omegaB γ - B) * omegaB β :=
    hb.trans (mul_le_mul_of_nonneg_right (sub_le_sub ht hB) (omegaB_mem hβ).1)
  change (2:ℝ)^(omegaT γ β * T + omegaB β * B) * p^omegaT γ β ≤ _
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp0 hp (omegaT_mem hγ hβ).1) (by positivity)).trans ?_
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  refine le_trans (le_of_eq ?_) (neg_le_neg hu)
  unfold omegaT omegaB
  ring

/-- Apply both event comparisons before rounding. Here the two
divergences are for a single attempt and are still in nats. -/
noncomputable def failureExponent (n : ℕ) : ℝ :=
  let γ := (directGamma (degOf n) : ℝ)
  let β := (betaN (degOf n) : ℝ)
  let e : ℝ := if n = 512 then 871 else 870
  omegaT γ β * e - (omegaT γ β * xHat (degOf n) +
    omegaB β * (2 * n * delta (degOf n))) / Real.log 2

theorem eventLimit_exponent (n : ℕ) :
    eventLimit n (epsTable n) = (2:ℝ)^(-failureExponent n) := by
  have he : epsTable n = (2:ℝ)^(-(if n = 512 then 871 else 870 : ℝ)) := by
    unfold epsTable
    split <;> rfl
  unfold eventLimit failureExponent
  dsimp only
  rw [he, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  ring

/-- Downward rounding of the positive exponent. These are the bounds
printed by `check80.py` for the single-attempt failure allowance. -/
def failureBits (n : ℕ) : ℚ :=
  if n = 512 then 87050494 / 10^5 else 86925073 / 10^5

theorem failure_exponent_interval (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    (failureBits n : ℝ) < failureExponent n ∧
      failureExponent n < (failureBits n : ℝ) + 1 / 10^5 := by
  let γ := (directGamma (degOf n) : ℝ)
  let β := (betaN (degOf n) : ℝ)
  let c := omegaT γ β * (if n = 512 then 871 else 870 : ℝ)
  let p := omegaT γ β * xHat (degOf n) + omegaB β * (2 * n * delta (degOf n))
  have hl := Real.log_two_gt_d9
  have h₀ : 0 < Real.log 2 := by linarith
  have h₁ : p / Real.log 2 < c - (failureBits n : ℝ) := by
    apply (div_lt_iff₀ h₀).2
    rcases hn with rfl | rfl <;>
      norm_num [p, c, γ, β, degOf_512, degOf_1024, directGamma, betaN, xHat, xNum, delta,
        failureBits, omegaT, omegaB] <;> linarith
  have h₂ : c - ((failureBits n : ℝ) + 1/10^5) < p / Real.log 2 := by
    apply (lt_div_iff₀ h₀).2
    rcases hn with rfl | rfl <;>
      norm_num [p, c, γ, β, degOf_512, degOf_1024, directGamma, betaN, xHat, xNum, delta,
        failureBits, omegaT, omegaB] <;> linarith
  change (failureBits n : ℝ) < c - p / Real.log 2 ∧
    c - p / Real.log 2 < (failureBits n : ℝ) + 1/10^5
  constructor <;> linarith only [h₁, h₂]

theorem arithmetic_limit_display (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    (2:ℝ)^(-((failureBits n : ℝ) + 1/10^5)) < eventLimit n (epsTable n) ∧
      eventLimit n (epsTable n) < (2:ℝ)^(-(failureBits n : ℝ)) := by
  rw [eventLimit_exponent]
  have h := failure_exponent_interval n hn
  exact ⟨Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg h.2),
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg h.1)⟩

theorem arithmetic_limit (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    eventLimit n (epsTable n) ≤ (2:ℝ)^(-(8691/10:ℝ)) := by
  refine (arithmetic_limit_display n hn).2.le.trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by rcases hn with rfl | rfl <;> norm_num [failureBits])

theorem arithmetic_limit_lt (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    eventLimit n (epsTable n) < 1 / 2^869 := by
  refine (arithmetic_limit n hn).trans_lt ?_
  rw [show (1:ℝ) / 2^869 = (2:ℝ)^(-(869:ℝ)) by norm_num]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

theorem irregular_limit (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    eventLimit n ((2:ℝ)^(-(1788:ℝ))) ≤ (2:ℝ)^(-(1783:ℝ)) :=
  eventLimit_le n hn (lam := 1788) (a := 1785) (by positivity) le_rfl
    (irregular_exponents (degOf n)).1 (irregular_exponents (degOf n)).2

end FalconQ64.Math.FullRetry
