/-
Sampling-order coefficients and Fourier coordinates. The common
change of basis splits the odd child before the even child. The result
uses only the first 2^(k+1) entries of a walk polynomial.
-/
import FalconQ64.Math.FullExpansionFactorSlots
import FalconQ64.Math.CenterErrorProof

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open FalconQ64.Spec.Walk
open FalconQ64.Math.CenterErrorProof (exSplit_congr exSplit_neg_merge)

noncomputable section

abbrev Signal := WalkPoly ℝ

def coefficients : (k : ℕ) → Signal → Row k
  | 0 => fun x (i : Fin 2) => x i
  | k + 1 => fun x => Sum.elim (coefficients k (exSplit (2 ^ (k + 2)) x).2)
    (coefficients k (exSplit (2 ^ (k + 2)) x).1)

def spectrum : (k : ℕ) → Row k → Signal
  | 0 => fun (x : Fin 2 → ℝ) i => if i = 0 then x 0 else x 1
  | k + 1 => fun x => exMerge (2 ^ (k + 2))
    (spectrum k (x ∘ Sum.inr)) (spectrum k (x ∘ Sum.inl))

theorem split_add (m : ℕ) (x y : Signal) :
    exSplit m (x + y) = exSplit m x + exSplit m y := by
  apply Prod.ext <;> funext i <;>
    simp only [exSplit, exSplitSlot, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split <;> ring

theorem split_smul (m : ℕ) (a : ℝ) (x : Signal) :
    exSplit m (a • x) = a • exSplit m x := by
  apply Prod.ext <;> funext i <;>
    simp only [exSplit, exSplitSlot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] <;>
      split <;> ring

theorem merge_smul (m : ℕ) (a : ℝ) (x y : Signal) :
    exMerge m (a • x) (a • y) = a • exMerge m x y := by
  funext i
  simp only [exMerge, exMergeSlot, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem coefficients_add (k : ℕ) (x y : Signal) :
    coefficients k (x + y) = coefficients k x + coefficients k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [coefficients, split_add, Prod.fst_add, Prod.snd_add]
    funext i
    change Slots k ⊕ Slots k at i
    cases i <;> exact congrFun (ih _ _) _

theorem coefficients_smul (k : ℕ) (a : ℝ) (x : Signal) :
    coefficients k (a • x) = a • coefficients k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [coefficients, split_smul, Prod.smul_fst, Prod.smul_snd]
    funext i
    change Slots k ⊕ Slots k at i
    cases i <;> exact congrFun (ih _) _

theorem spectrum_add (k : ℕ) (x y : Row k) : spectrum k (x + y) = spectrum k x + spectrum k y := by
  induction k with
  | zero =>
    funext i
    simp only [spectrum, Pi.add_apply]
    split <;> rfl
  | succ k ih =>
    change exMerge _ (spectrum k (x ∘ Sum.inr + y ∘ Sum.inr))
      (spectrum k (x ∘ Sum.inl + y ∘ Sum.inl)) = _
    rw [ih, ih]
    funext i
    exact Math.Walk.exMerge_add _ _ _ _ _ i

theorem spectrum_smul (k : ℕ) (a : ℝ) (x : Row k) : spectrum k (a • x) = a • spectrum k x := by
  induction k with
  | zero =>
    funext i
    simp only [spectrum, Pi.smul_apply]
    split <;> rfl
  | succ k ih =>
    change exMerge _ (spectrum k (a • (x ∘ Sum.inr))) (spectrum k (a • (x ∘ Sum.inl))) = _
    rw [ih, ih]
    exact merge_smul _ _ _ _

theorem coefficients_congr (k : ℕ) (x y : Signal) (h : ∀ i < 2 ^ (k + 1), x i = y i) :
    coefficients k x = coefficients k y := by
  induction k generalizing x y with
  | zero => exact funext (fun i : Fin 2 => h i i.isLt)
  | succ k ih =>
    have hw : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    simp only [coefficients, hw]
    rw [hw] at h
    refine congrArg₂ Sum.elim (ih _ _ ?_) (ih _ _ ?_)
    · intro i hi
      rw [pow_succ'] at hi
      exact (exSplit_congr _ _ _ h i hi).2
    · intro i hi
      rw [pow_succ'] at hi
      exact (exSplit_congr _ _ _ h i hi).1

private theorem split_merge (q : ℕ) (x y : Signal) (i : ℕ) (hi : i < 2 * q) :
    (exSplit (4 * q) (exMerge (4 * q) x y)).1 i = x i ∧
    (exSplit (4 * q) (exMerge (4 * q) x y)).2 i = y i := by
  have h := exSplit_neg_merge q x y i hi
  have hm := split_smul (4 * q) (-1) (exMerge (4 * q) x y)
  simp only [neg_one_smul] at hm
  change (exSplit (4 * q) (-exMerge (4 * q) x y)).1 i = _ ∧
    (exSplit (4 * q) (-exMerge (4 * q) x y)).2 i = _ at h
  rw [hm] at h
  simpa using h

theorem coefficients_spectrum (k : ℕ) (x : Row k) : coefficients k (spectrum k x) = x := by
  induction k with
  | zero =>
    funext i
    change Fin 2 at i
    fin_cases i <;> rfl
  | succ k ih =>
    simp only [coefficients, spectrum, show 2 ^ (k + 2) = 4 * 2 ^ k by ring]
    have h (i : ℕ) (hi : i < 2 ^ (k + 1)) :=
      split_merge (2 ^ k) (spectrum k (x ∘ Sum.inr)) (spectrum k (x ∘ Sum.inl)) i
        (by rwa [← pow_succ'])
    rw [coefficients_congr k _ _ (fun i hi => (h i hi).2),
      coefficients_congr k _ _ (fun i hi => (h i hi).1), ih, ih]
    funext i
    change Slots k ⊕ Slots k at i
    cases i <;> rfl

theorem spectrum_coefficients (k : ℕ) (x : Signal) :
    ∀ i < 2 ^ (k + 1), spectrum k (coefficients k x) i = x i := by
  induction k generalizing x with
  | zero =>
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  | succ k ih =>
    intro i hi
    have hm : 4 ≤ 2 ^ (k + 2) :=
      Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) (by omega : 2 ≤ k + 2)
    have hm4 := StoredTreeGain.sg_pow_mod4 k
    refine Eq.trans ?_ (Math.Walk.exMerge_exSplit _ hm hm4 x i hi)
    rw [spectrum, coefficients]
    apply Math.Walk.exMerge_congr _ hm4 _ _ _ _ _ i hi
    intro j hj
    rw [StoredTreeGain.sg_pow_half] at hj
    exact ⟨ih _ j hj, ih _ j hj⟩

end
end FalconQ64.Math.FullExpansion.Factor
