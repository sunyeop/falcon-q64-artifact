/-
Appendix A.5. Transfer the 1086u bound to each stored width.
-/
import FalconQ64.Math.FullExpansionEndpoints
import FalconQ64.Math.FullExpansionPrecision
import FalconQ64.Math.StoredTreeGain

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Precision
noncomputable section

open FalconQ64.Spec
open FalconQ64.Spec.Tree (treeDegree isigmaScale)

variable {n : ℕ}

theorem strict_range (hn : n = 512 ∨ n = 1024) {V : ℕ}
    (hl : (isigmaBounds (treeDegree n)).1 ≤ V) (hh : V ≤ (isigmaBounds (treeDegree n)).2) :
    127/100 < (2 : ℝ) ^ 64 / V ∧ (2 : ℝ) ^ 64 / V < 1821/1000 := by
  have hl' : (10379392415608314711 : ℝ) ≤ V := by
    exact_mod_cast (show 10379392415608314711 ≤ V by
      rcases hn with rfl | rfl <;> norm_num [isigmaBounds, treeDegree] at hl <;> omega)
  have hh' : (V : ℝ) ≤ 14436202808370926194 := by
    exact_mod_cast (show V ≤ 14436202808370926194 by
      rcases hn with rfl | rfl <;> norm_num [isigmaBounds, treeDegree] at hh <;> omega)
  have hp : 0 < (V : ℝ) := by linarith
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

private theorem relative (hn : n = 512 ∨ n = 1024) (V T w : ℝ) (hT : 0 < T) (hw : 0 < w)
    (hV : |V - T| ≤ 1037 * uT * T)
    (he : 2 ^ 64 / T = (2 ^ 64 / (isigmaScale (treeDegree n) : ℝ) / sigmaSig n) * w) :
    |2 ^ 64 / V / w - 1| < 1086 * uT := by
  have hh := te_sigma_rel V T _ (1037 * uT) (48 * uT) w hT hw
    (by norm_num [uT]) (by norm_num [uT]) (by norm_num [uT]) (by norm_num [uT])
    hV (scale hn).le he
  rw [show 2 ^ 64 / V / w - 1 = (2 ^ 64 / V - w) / w by rw [sub_div, div_self hw.ne'],
    abs_div, abs_of_pos hw, div_lt_iff₀ hw]
  exact hh.trans_lt (mul_lt_mul_of_pos_right total hw)

theorem paired_widths (hn : n = 512 ∨ n = 1024) {X : ℕ} {D η : ℝ}
    (hD1 : (12289 : ℝ) ^ 2 / 16823 ≤ D) (hD2 : D ≤ 16823)
    (h0 : 0 ≤ η) (h1 : η ≤ etaStar n) (hX : |(X : ℝ) / 2 ^ 64 - D| ≤ η * D) :
    let r := InvSqrt.roundedLeafIsigmas X (isigmaScale (treeDegree n))
      (isigmaBounds (treeDegree n)).1 (isigmaBounds (treeDegree n)).2
    |2 ^ 64 / (r.1 : ℝ) / (sigmaSig n / Real.sqrt D) - 1| < 1086 * uT ∧
      |2 ^ 64 / (r.2 : ℝ) / (sigmaSig n * Real.sqrt D / 12289) - 1| < 1086 * uT := by
  intro r
  have hl : η ≤ 1 / 2 ^ 50 := h1.trans ((eta_le hn).trans (by norm_num [uT]))
  obtain ⟨ha, hb⟩ := isigma_error n hn X D η hD1 hD2 h0 hl hX
  have he := (inverse_width hn h0 h1).le
  have hs := StoredTreeGain.sg_sigmaSig_pos n (by omega)
  have hw : 0 < (isigmaScale (treeDegree n) : ℝ) := by
    rcases hn with rfl | rfl <;> norm_num [isigmaScale, treeDegree]
  have hD := (te_sqrt_facts D hD1 hD2).1
  constructor
  · exact relative hn _ _ _ (by positivity) (by positivity)
      (ha.trans (mul_le_mul_of_nonneg_right he (by positivity))) (by field_simp)
  · exact relative hn _ _ _ (by positivity) (by positivity)
      (hb.trans (mul_le_mul_of_nonneg_right he (by positivity))) (by field_simp)

end
end FalconQ64.Math.FullExpansion.Precision
