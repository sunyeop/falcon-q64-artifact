/-
An upper certificate can be checked level by level.  The proof that
it bounds a run makes precisely three traversals of the inequalities.
-/
import FalconQ64.Math.FullExpansionLevelBranch

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Cert.Online (tauR)
open FalconQ64.Math.WalkError (tauR_nonneg)

noncomputable section

variable {n k j : ℕ} {a b : Profile} {h H E T u U v V r R t : ℝ}

theorem split_mono (hh : h ≤ H) (ht : t ≤ T) : splitNoise h t ≤ splitNoise H T :=
  add_le_add (mul_le_mul_of_nonneg_left ht tauR_nonneg)
    (mul_le_mul_of_nonneg_left hh (mul_nonneg (Real.sqrt_nonneg _) tauR_nonneg))

theorem nextU_mono (j : ℕ) (hh : h ≤ H) (hu : u ≤ U) : nextU j h u ≤ nextU j H U :=
  add_le_add (mul_le_mul_of_nonneg_left hu (add_nonneg (shear_nonneg _) tauR_nonneg))
    (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) tauR_nonneg))

theorem nextT_mono (j : ℕ) (hh : h ≤ H) (ht : t ≤ T) (hu : u ≤ U) :
    nextT j h t u ≤ nextT j H T U :=
  add_le_add (add_le_add (add_le_add ht (split_mono hh ht))
    (mul_le_mul_of_nonneg_left hu (ell_nonneg _)))
    (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) tauR_nonneg))

theorem nextV_mono (hh : h ≤ H) (ht : t ≤ T) (hu : u ≤ U) (hv : v ≤ V) :
    nextV h t u v ≤ nextV H T U V :=
  add_le_add (add_le_add (add_le_add hv (split_mono hh ht))
    (mul_le_mul_of_nonneg_left hu tauR_nonneg))
    (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) tauR_nonneg))

theorem nextRho_mono (n j : ℕ) (hh : h ≤ H) (ht : t ≤ T) (hv : v ≤ V) (hr : r ≤ R) :
    nextRho n j h t v r ≤ nextRho n j H T V R :=
  add_le_add hr (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (split_mono hh ht) (shear_nonneg _))
    (mul_le_mul_of_nonneg_left hv (ell_nonneg _)))
    (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) tauR_nonneg))) (gain_nonneg _ _))

structure Upper (n k : ℕ) (H E T : ℝ) (b : Profile) : Prop where
  root : T ≤ (b k).T
  leafU : (1821/1000) * E ≤ (b 0).U
  leafV : tauR * (count k 0 * H) ≤ (b 0).V
  leafR : gain n 0 * (tauR * (count k 0 * H)) ≤ (b 0).ρ
  U : ∀ i < k, nextU i (count k (i+1) * H) (b i).U ≤ (b (i+1)).U
  input : ∀ i < k, nextT i (count k (i+1) * H) (b (i+1)).T (b i).U ≤ (b i).T
  V : ∀ i < k, nextV (count k (i+1) * H) (b (i+1)).T (b i).U (b i).V ≤ (b (i+1)).V
  ρ : ∀ i < k, nextRho n i (count k (i+1) * H) (b (i+1)).T (b i).V (b i).ρ ≤ (b (i+1)).ρ

structure Below (k : ℕ) (a b : Profile) : Prop where
  U : ∀ j ≤ k, (a j).U ≤ (b j).U
  T : ∀ j ≤ k, (a j).T ≤ (b j).T
  V : ∀ j ≤ k, (a j).V ≤ (b j).V
  ρ : ∀ j ≤ k, (a j).ρ ≤ (b j).ρ

theorem Law.below (ha : Law n k h a) (hb : Upper n k H E T b)
    (hh : h ≤ H) (he : (a k).E ≤ E) (ht : (a k).T ≤ T) : Below k a b := by
  have hc (i : ℕ) := mul_le_mul_of_nonneg_left hh (count_nonneg k i)
  have u (j : ℕ) (hj : j ≤ k) : (a j).U ≤ (b j).U := by
    induction j with
    | zero =>
      refine ha.leaf.U.trans (le_trans ?_ hb.leafU)
      rw [← ha.energy (Nat.zero_le _)]
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    | succ i ih =>
      exact (ha.step i hj).U.trans ((nextU_mono i (hc _) (ih (by omega))).trans (hb.U i hj))
  have t (j : ℕ) (hj : j ≤ k) : (a j).T ≤ (b j).T := by
    induction hj using Nat.decreasingInduction with
    | self => exact ht.trans hb.root
    | of_succ i hi ih =>
      exact (ha.step i hi).T.trans ((nextT_mono i (hc _) ih (u i hi.le)).trans (hb.input i hi))
  have e (j : ℕ) (hj : j ≤ k) : (a j).V ≤ (b j).V ∧ (a j).ρ ≤ (b j).ρ := by
    induction j with
    | zero =>
      have hv := mul_le_mul_of_nonneg_left (hc 0) tauR_nonneg
      exact ⟨ha.leaf.V.trans (hv.trans hb.leafV),
        ha.leaf.ρ.trans ((mul_le_mul_of_nonneg_left hv (gain_nonneg _ _)).trans hb.leafR)⟩
    | succ i ih =>
      obtain ⟨hv,hr⟩ := ih (by omega)
      have hs := ha.step i hj
      exact ⟨hs.V.trans ((nextV_mono (hc _) (t _ hj) (u i (by omega)) hv).trans (hb.V i hj)),
        hs.ρ.trans ((nextRho_mono n i (hc _) (t _ hj) hv hr).trans (hb.ρ i hj))⟩
  exact ⟨u, t, fun j hj => (e j hj).1, fun j hj => (e j hj).2⟩

end

end FalconQ64.Math.FullExpansion.Level
