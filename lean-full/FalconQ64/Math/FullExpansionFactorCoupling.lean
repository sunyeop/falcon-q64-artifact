/-
Root multiplier gains from the same diagonal change of variables.
The weights use the actual stored complex multiplier and the two
ideal children of the full factor.
-/
import FalconQ64.Math.FullExpansionFactorIsometry

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.Spectrum (slotDiag halfN)
open FalconQ64.Math.StoredTreeGain

noncomputable section

variable {n L : ℕ} {f g F G : Poly n} {t : Spec.Storage.ExpandedKey}

def cp (n : ℕ) := 127 * (n : ℝ) + 1
def first (n : ℕ) : ℝ := if n = 512 then 880 else 1800
def second (n : ℕ) : ℝ := if n = 512 then 400 else 780
def plain (n : ℕ) : ℝ := if n = 512 then 7600 else 21400

theorem cp_pos (n : ℕ) : 0 < cp n := by unfold cp; positivity
theorem plain_pos (n : ℕ) : 0 < plain n := by unfold plain; split <;> norm_num

theorem coupling_constants (hd : n = 512 ∨ n = 1024) :
    gainCap * (signingScale n * cp n / 12289) < first n ∧
    gainCap * (cp n / signingScale n) < second n ∧
    cp n * Real.sqrt (uTop (halfN n) / 12289) < plain n := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hd with rfl | rfl <;> norm_num [gainCap, signingScale, Spec.Tree.treeDegree,
      Spec.Tree.isigmaScale, cp, first]
  · rcases hd with rfl | rfl <;> norm_num [gainCap, signingScale, Spec.Tree.treeDegree,
      Spec.Tree.isigmaScale, cp, second]
  · rw [mul_comm, ← lt_div_iff₀ (cp_pos n), Real.sqrt_lt' (div_pos (plain_pos n) (cp_pos n))]
    refine (div_le_div_of_nonneg_right (Root.U_bound hd) (by norm_num : (0 : ℝ) ≤ 12289)).trans_lt ?_
    rcases hd with rfl | rfl <;> norm_num [plain, cp]

theorem root_sq (hk : KeyCond n f g F G) (he : Root.Estimate t.roots f g F G)
    (j : ℕ) (hj : j < n / 2) :
    slotDiag f g j * ((rootStored n t j).1 ^ 2 + (rootStored n t j).2 ^ 2) ≤ cp n ^ 2 ∧
    (rootStored n t j).1 ^ 2 + (rootStored n t j).2 ^ 2 ≤ plain n ^ 2 := by
  have ha := (Spectrum.aMin_pos n).trans_le (Spectrum.slotDiag_bounds hk j hj).1
  have hsq : (rootStored n t j).1 ^ 2 + (rootStored n t j).2 ^ 2 = ‖Root.stored n t.roots j‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [rootStored, sq]
  obtain ⟨h₁, h₂, _⟩ := he.signed j hj
  rw [hsq]
  have h := pow_le_pow_left₀ (by positivity) h₁.le 2
  rw [mul_pow, Real.sq_sqrt ha.le] at h
  exact ⟨h, pow_le_pow_left₀ (norm_nonneg _) h₂.le 2⟩

theorem plain_gain (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (he : Root.Estimate t.roots f g F G) :
    Gain (unit L) (unit L) (correction L (rootStored n t)) (plain n) :=
  correction_gain L _ (plain_pos n).le (fun i hi => (root_sq hk he i (by rwa [sg_n2 n L hn])).2)

theorem left_product (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (he : Root.Estimate t.roots f g F G) :
    Gain (unit L) (rounded f g false L 0)
      (correction L (rootStored n t) * (exactTree f g F G false L 0 0).U)
      (cp n / signingScale n) := by
  intro x
  obtain ⟨X, rfl⟩ : ∃ X, coefficients L X = x := ⟨_, coefficients_spectrum L x⟩
  have hc := cp_pos n
  have hs := signingScale_pos n
  have h := sg_qm_slotMul L (fun _ => 1) (subSpec f g false 0 0) (rootStored n t) X (cp n ^ 2)
    (fun _ _ => zero_le_one) (by
      intro i hi
      simp only [subSpec, Bool.false_eq_true, ite_false, zero_mul, zero_add, Math.idealLevel, mul_one]
      exact (root_sq hk he i (by rwa [sg_n2 n L hn])).1)
  rw [sg_qm_one] at h
  apply le_of_sq_le_sq _ (mul_nonneg (div_pos hc hs).le (length_nonneg ..))
  rw [← vecMul_vecMul, correction_mul, rounded_energy hk hn false (d := 0) rfl (by decide),
    parseval, mul_pow, div_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem right_product (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (he : Root.Estimate t.roots f g F G) :
    Gain (rounded f g true L 0) (unit L)
      ((exactTree f g F G true L 0 0).V * correction L (rootStored n t))
      (signingScale n * cp n / 12289) := by
  intro x
  let r := exactTree f g F G true L 0 0
  let X := spectrum L (x ᵥ* r.V)
  have hx : x = coefficients L X ᵥ* r.U := by
    unfold X
    rw [coefficients_spectrum, vecMul_vecMul, r.left, vecMul_one]
  have hc := cp_pos n
  have hs := signingScale_pos n
  have h := sg_qm_slotMul L (subSpec f g true 0 0) (fun _ => 1) (rootStored n t) X
    ((cp n / 12289) ^ 2) (by
      intro i hi
      exact (sg_subSpec_bounds f g L hn (root_means hk hn) true 0 0 i (by omega)
        (by decide) (by simpa using hi)).1.le) (by
      intro i hi
      have hi' : i < n / 2 := by rwa [sg_n2 n L hn]
      have ha := (Spectrum.aMin_pos n).trans_le (Spectrum.slotDiag_bounds hk i hi').1
      simp only [subSpec, ite_true, pow_zero, Nat.sub_self, zero_mul, zero_add, Math.idealLevel, one_mul]
      have h := (root_sq hk he i hi').1
      field_simp
      linarith only [h])
  rw [sg_qm_one] at h
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (length_nonneg ..))
  rw [hx, ← vecMul_vecMul, vecMul_vecMul _ r.U, r.right, vecMul_one, correction_mul,
    parseval, mul_pow]
  change _ ≤ _ * length _ (_ ᵥ* (exactTree f g F G true L 0 0).U) ^ 2
  rw [rounded_energy hk hn true (d := 0) rfl (by decide)]
  refine h.trans_eq ?_
  field_simp

end
end FalconQ64.Math.FullExpansion.Factor
