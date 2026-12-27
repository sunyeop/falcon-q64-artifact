/-
Observable conditional laws of the shared profile for the observation
including the extracted sample_pair. The remaining count is a latent
variable. Its posterior is normalized and supported in {0,...,7}.
-/
import FalconQ64.Refine.CandidateWalk

set_option autoImplicit false

namespace FalconQ64.Refine.CandidateVisible

open Aeneas Aeneas.Std Result
open falcon_scalar FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (directCodeTables directStreamLen)
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Math.SharedCandidateHistory (fields priorPrefix priorPrefixCount lowLaw)
open FalconQ64.Refine.CandidateWalk (Tapes distribution inputView input_law)
open FalconQ64.Refine.CandidateWord (Prior Sample Low seen low)
open FalconQ64.Refine.CandidateInputs (joint_apply)
open FalconQ64.Refine.WalkTotal (Input)
open scoped ENNReal

abbrev High := Fin (2^20)
abbrev Visible := Prior × High

def visible (z : Prior) (w : Sample) : Visible := (z, w.1)

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey} {Ω : Type}
  (hs : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
  (I : Input t) (src : Tapes Ω t) (i : Fin (2 * t.n))

theorem prefix_given_history (y : Prior)
    (hy : (distribution hs I src i).map (inputView I i (fun z _ => z)) (ok y) ≠ 0) (p : High) :
    (distribution hs I src i).map (inputView I i visible) (ok (y,p)) /
      (distribution hs I src i).map (inputView I i (fun z _ => z)) (ok y) =
        ((2 : ℝ≥0∞) ^ 20)⁻¹ := by
  rw [input_law] at hy
  rw [input_law, input_law]
  exact CandidateInputs.prefix_given_history hs I.target (src.source I) i y hy p

noncomputable def posterior (y : Visible) (k : ℕ) : ℝ≥0∞ :=
  (distribution hs I src i).map (inputView I i seen) (ok (y,k)) /
    (distribution hs I src i).map (inputView I i visible) (ok y)

theorem sum_count (y : Visible) :
    ∑' k : ℕ, (distribution hs I src i).map (inputView I i seen) (ok (y,k)) =
      (distribution hs I src i).map (inputView I i visible) (ok y) := by
  simp only [input_law, joint_apply]
  exact (Math.SharedCandidateHistory.sum_hidden_left (streamDist (directStreamLen t.n))
    (priorPrefix directCodeTables t I.target i)
    (fun u => (fields directCodeTables t I.target i u).2.1) y).symm

theorem posterior_normalized (y : Visible)
    (hy : (distribution hs I src i).map (inputView I i visible) (ok y) ≠ 0) :
    ∑' k : ℕ, posterior hs I src i y k = 1 := by
  simp only [posterior, div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [sum_count, ENNReal.mul_inv_cancel hy (PMF.apply_ne_top _ _)]

theorem posterior_support (y : Visible) (k : ℕ) (hk : 7 < k) :
    posterior hs I src i y k = 0 := by
  unfold posterior
  rw [input_law, joint_apply]
  have he : (streamDist (directStreamLen t.n)).map
      (priorPrefixCount directCodeTables t I.target i) (y,k) = 0 := by
    classical
    rw [PMF.map_apply]
    rw [tsum_eq_zero_iff]
    refine fun u => ite_eq_right (fun h => ?_)
    have e := (Prod.mk.inj h).2
    simp only [fields, DirectGroup.remaining, DirectGroup.suffixCount] at e
    omega
  erw [he, ENNReal.zero_div]

noncomputable def posteriorLaw (y : Visible)
    (hy : (distribution hs I src i).map (inputView I i visible) (ok y) ≠ 0) : PMF ℕ :=
  ⟨posterior hs I src i y, CompleteLattice.summable.hasSum_iff.mpr (posterior_normalized hs I src i y hy)⟩

theorem posteriorLaw_apply (y : Visible)
    (hy : (distribution hs I src i).map (inputView I i visible) (ok y) ≠ 0) (k : ℕ) :
    posteriorLaw hs I src i y hy k = posterior hs I src i y k := rfl

/-- The mass at k=0 is attached to an all-ones low word. Every k>0
contributes the uniform 64-bit law. The weights use the current prefix
as well as the earlier virtual draws and their current center. -/
theorem low_given_visible_prefix (y : Visible)
    (hy : (distribution hs I src i).map (inputView I i visible) (ok y) ≠ 0) (a : Low) :
    (distribution hs I src i).map (inputView I i (fun z w => (visible z w, low w))) (ok (y,a)) /
      (distribution hs I src i).map (inputView I i visible) (ok y) =
        ((posteriorLaw hs I src i y hy).bind lowLaw) a := by
  have hm := CandidateInputs.low_hidden_count hs I.target (src.source I) i y a
  rw [PMF.bind_apply]
  simp only [posteriorLaw_apply, posterior, input_law, div_eq_mul_inv]
  erw [hm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [mul_right_comm]
  rfl

/-- The sum is genuinely finite, independent of the number of outputs
consistent with the observed history. -/
theorem low_given_visible_prefix_finite (y : Visible)
    (hy : (distribution hs I src i).map (inputView I i visible) (ok y) ≠ 0) (a : Low) :
    (distribution hs I src i).map (inputView I i (fun z w => (visible z w, low w))) (ok (y,a)) /
      (distribution hs I src i).map (inputView I i visible) (ok y) =
        ∑ k ∈ Finset.range 8, posterior hs I src i y k * lowLaw k a := by
  rw [low_given_visible_prefix hs I src i y hy, PMF.bind_apply]
  simp only [posteriorLaw_apply]
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [posterior_support hs I src i y k (by omega), zero_mul]

end FalconQ64.Refine.CandidateVisible
