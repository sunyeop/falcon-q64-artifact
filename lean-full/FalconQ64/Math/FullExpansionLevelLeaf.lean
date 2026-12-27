/-
At a degree-two node each returned coordinate is the negative residual
times its stored standard deviation. The same two target rounding
errors control both V and the standardized error via the stored gain.
-/
import FalconQ64.Math.FullExpansionLevelGain

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (wordWidth)
open FalconQ64.Math.StoredTreeGain (centerDiff centerDiffBy leafSigma)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

theorem leaf_norm (x : WalkPoly ℝ) :
    wnormR (width 0) x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  norm_num [width, wnormR, Finset.sum_range_succ]

theorem leaf_energy (t : ExpandedKey) (n : ℕ) (b : Bool) (z : History) (A : SubOut ℤ) :
    energy t n b z 0 A =
    Real.sqrt (subResid t n b z A 0 ^ 2 + subResid t n b z A 1 ^ 2) := by
  norm_num [energy, width, Finset.sum_range_succ]

theorem Context.leaf_result (h : Context S t f g F G)
    (hd : 0+d = leafLevel n) (hp : p < 2 ^ d)
    (b : Bool) (res : ℕ → ℤ) (z : History) (x : WalkPoly ℤ) :
    let A := walkTree (fxArith S t) n b res z 0 d p x
    wnorm (width 0) A.ret ≤ (1821/1000) * energy t n b z 0 A := by
  intro A
  have hn : n = 2^d*2 := by rw [← pow_succ, show d = leafLevel n by omega]; exact h.cert.factors.size
  let s := if b then n/2+p else p
  have hs : s < n := by unfold s; split <;> omega
  have hpos : (if b then s - n/2 else s) = p := by unfold s; cases b <;> simp
  let σ := wordWidth t s
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 127/100) (h.sigma s hs).1
  have he : ∀ i < 2, toR A.ret i = -(σ * subResid t n b z A i) := by
    intro i hi
    have hσ' : (2:ℝ)^64 / (t.leaves.getD s 0 : ℝ) = σ := rfl
    have hslot : (if b then n/2+p else p) = s := rfl
    interval_cases i <;>
      simp only [toR, A, subResid, walkTree, fxArith, List.getD_cons_succ, List.getD_cons_zero,
        ↓reduceIte, one_ne_zero, hslot, hpos, hσ', mul_div_cancel₀ _ hσ.ne'] <;>
      push_cast <;> norm_num <;> ring
  rw [wnorm, leaf_norm, leaf_energy, he 0 (by omega), he 1 (by omega), neg_sq, neg_sq,
    mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ.le]
  exact mul_le_mul_of_nonneg_right (h.sigma s hs).2 (Real.sqrt_nonneg _)

theorem Context.leaf (h : Context S t f g F G)
    (hd : 0+d = leafLevel n) (hp : p < 2 ^ d) :
    Leaf n 1 (stats S t n b res z 0 d p x) := by
  have h₀ := qGrid_err (res (leafCoord n p))
  have h₁ := qGrid_err (res (leafCoord n p + n/2))
  let δ : WalkPoly ℝ := fun i => if i = 0 then
      (qGrid (res (leafCoord n p)) : ℝ) / 2 ^ 64 - (res (leafCoord n p) : ℝ) / 12289
    else (qGrid (res (leafCoord n p + n/2)) : ℝ) / 2 ^ 64 - (res (leafCoord n p + n/2) : ℝ) / 12289
  have hδ : wnormR (width 0) δ ≤ tauR := by
    rw [leaf_norm, Real.sqrt_le_left tauR_nonneg]
    exact qGrid_pair_le _ _ h₀ h₁
  refine ⟨h.leaf_result hd hp b res z x, ?_, ?_⟩
  · simp only [stats, measured, wdist, mul_one]
    rw [leaf_norm, Real.sqrt_le_left tauR_nonneg]
    simp only [toR, walkTree, fxArith, storedArith, exactArith, ↓reduceIte, one_ne_zero]
    refine (le_of_eq ?_).trans (qGrid_pair_le _ _ h₀ h₁)
    push_cast
    ring
  · let run := walkTree (storedArith S t) n b res z 0 d p
    have he : (stats S t n b res z 0 d p x).ρ =
        centerDiff t (run (toR x + δ)) (run (toR x)) := by
      simp only [stats, measured, run, subCenterErr, centerDiff, centerDiffBy, leafSigma,
        walkTree, fxArith, storedArith, exactArith, List.zip_cons_cons, List.zip_nil_right,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, δ, Pi.add_apply, toR,
        ↓reduceIte, one_ne_zero]
      congr 1
      push_cast
      ring
    rw [he, mul_one]
    refine (h.gain hd hp b res z (toR x + δ) (toR x)).trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left hδ (Level.gain_nonneg ..)

end

end FalconQ64.Math.FullExpansion.Level
