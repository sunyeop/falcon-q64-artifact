/-
Lemma 1 of the full paper b4413e1. The input bounds dT and dB are in
bits. The event may be any predicate on the common sample space. The
proof needs no finite support, and requires summability explicitly.
-/
import FalconQ64.Math.EventTransfer
import FalconQ64.Cert.FullQueryNumbers

set_option autoImplicit false

namespace FalconQ64.Math.FullSigningQueries

open FalconQ64.Spec.PathDist
open FalconQ64.Cert.FullQueryLoss (omegaB_mem omegaT omegaB)

/-- Unrestricted ideal probability p, including any additive exceptions. -/
theorem probability_preservation_bits {ι : Type} {γ β dT dB p : ℝ}
    {Q V P : PMF ι} (hγ : 1 < γ) (hβ : 1 < β)
    (hacVP : V.support ⊆ P.support) (hacQV : Q.support ⊆ V.support)
    (hsVP : Summable fun z => dens V z ^ γ * dens P z ^ (1 - γ))
    (hsQV : Summable fun z => dens Q z ^ β * dens V z ^ (1 - β))
    (hVP : renyiBitPMF γ V P ≤ dT) (hQV : renyiBitPMF β Q V ≤ dB)
    (F : Set ι) (hP : prob P F ≤ p) :
    prob Q F ≤ (2 : ℝ)^((1 - 1 / β) * dB + (1 - 1 / β) * (1 - 1 / γ) * dT) *
      p^((1 - 1 / γ) * (1 - 1 / β)) := by
  have hp := (prob_nonneg _ _).trans hP
  have hV := event_transfer_pmf hγ V P hacVP hsVP hVP F
  have hQ := event_transfer_pmf hβ Q V hacQV hsQV hQV F
  rw [Real.mul_rpow (by positivity) (prob_nonneg _ _), ← Real.rpow_mul (by norm_num)] at hV hQ
  have h1 : prob V F ≤ (2 : ℝ)^(dT * (1 - 1 / γ)) * p^(1 - 1 / γ) :=
    hV.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (prob_nonneg _ _) hP (omegaB_mem hγ).1) (by positivity))
  refine hQ.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (prob_nonneg _ _) h1 (omegaB_mem hβ).1) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hp _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul hp, ← mul_assoc, ← Real.rpow_add (by norm_num)]
  congr 2
  unfold omegaB
  ring

/-- Lemma 1, with L as displayed in equation eq:security-transfer. -/
theorem lemma1 {ι : Type} {γ β dT dB lam : ℝ}
    {Q V P : PMF ι} (hγ : 1 < γ) (hβ : 1 < β)
    (hacVP : V.support ⊆ P.support) (hacQV : Q.support ⊆ V.support)
    (hsVP : Summable fun z => dens V z ^ γ * dens P z ^ (1 - γ))
    (hsQV : Summable fun z => dens Q z ^ β * dens V z ^ (1 - β))
    (hVP : renyiBitPMF γ V P ≤ dT) (hQV : renyiBitPMF β Q V ≤ dB)
    (F : Set ι) (hP : prob P F ≤ (2 : ℝ)^(-lam)) :
    prob Q F ≤ (2 : ℝ)^(-(lam -
      ((1 - omegaT γ β) * lam + omegaT γ β * dT + omegaB β * dB))) := by
  refine (probability_preservation_bits hγ hβ hacVP hacQV hsVP hsQV hVP hQV F hP).trans_eq ?_
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  unfold omegaT omegaB
  ring

end FalconQ64.Math.FullSigningQueries
