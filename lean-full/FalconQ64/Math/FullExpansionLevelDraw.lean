/-
A deterministic support theorem for each current mathematical draw,
including a shared draw after the seven reserve words are exhausted.
Only the sign bit, radius and rounding to the nearest integer matter.
-/
import FalconQ64.Math.FullExpansionLevelWords
import FalconQ64.Spec.IndependentModel

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Spec (Degree)
open FalconQ64.Spec.DirectSigner (DirectState)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

def NearWord (C : ℕ) (o : ℤ) := |o * 2^64 - (C:ℤ)| ≤ 37 * 2^63

theorem near_formula (C near off : ℕ) (hC : C < 2^64) (hn : near ≤ 1) (ho : off ≤ 18) :
    let b : ℕ := C / 2^63
    NearWord C ((b:ℤ) + (1 - 2*((b ^^^ (1-near) : ℕ):ℤ)) * off) := by
  have hb : C / 2^63 = 0 ∨ C / 2^63 = 1 := by omega
  have hd : C / 2^63 = 0 → C ≤ 2^63 := by omega
  have he : C / 2^63 = 1 → 2^63 ≤ C := by omega
  dsimp only [NearWord]
  rcases hb with hb|hb <;> interval_cases near <;> rw [hb, abs_le] <;> norm_num <;> omega

theorem clipped (b : Bool) (i : ℕ) : (if b then 18-i/2 else 0) ≤ 18 := by
  split <;> omega

theorem shared_near (deg : Degree) (C p ss sc w : ℕ) (hC : C < 2^64) :
    NearWord C (Spec.DirectGroup.oneCore deg C p ss sc w).1 := by
  dsimp only [Spec.DirectGroup.oneCore]
  refine near_formula C _ _ hC (by omega) ?_
  exact clipped _ _

theorem independent_near (deg : Degree) (C p ss sc w : ℕ) (hC : C < 2^64) :
    NearWord C (Spec.IndependentGroup.oneCore deg C p ss sc w) := by
  dsimp only [Spec.IndependentGroup.oneCore]
  refine near_formula C _ _ hC (by omega) ?_
  exact clipped _ _

theorem within_iff (c y : ℤ) : Within c y ↔ |y * 2^64 - c| ≤ 37*2^63 := by
  rw [Within, show (y:ℝ) - c/2^64 = ((y:ℝ)*2^64-c) / 2^64 by ring, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2^64), div_le_iff₀ (by norm_num)]
  rw [show (37/2:ℝ) * 2^64 = 37*2^63 by norm_num]
  norm_cast

theorem near_word (c o : ℤ) (h : NearWord (c % 2^64).toNat o) : Within c (c / 2^64 + o) := by
  have hm := Int.emod_nonneg c (by norm_num : (2:ℤ)^64 ≠ 0)
  unfold NearWord at h
  rw [Int.toNat_of_nonneg hm,abs_le] at h
  rw [within_iff,abs_le]
  have := Int.ediv_mul_add_emod c (2^64)
  omega

theorem center_word_lt (c : ℤ) : (c % 2^64).toNat < 2^64 := by
  have := Int.emod_lt_of_pos c (by norm_num : (0:ℤ) < 2^64)
  omega

def DrawBound {σ : Type} (draw : σ → ℕ → ℤ → Draw σ) :=
  ∀ s slot c y s', draw s slot c = .ok y s' → Within c y

theorem shared_draw (deg : Degree) (leaves : List ℕ) :
    DrawBound (Spec.DirectSigner.directDraw deg leaves) := by
  intro s slot c y s' hd
  unfold Spec.DirectSigner.directDraw at hd
  dsimp only at hd
  split at hd
  · cases hd
  · cases hd
    apply near_word
    exact shared_near deg _ _ _ _ _ (center_word_lt c)

theorem independent_draw (deg : Degree) (leaves : List ℕ) :
    DrawBound (Spec.IndependentSigner.directDraw deg leaves) := by
  intro s slot c y s' hd
  unfold Spec.IndependentSigner.directDraw at hd
  dsimp only at hd
  split at hd
  · cases hd
  · cases hd
    apply near_word
    exact independent_near deg _ _ _ _ _ (center_word_lt c)

theorem Within.offset {c y : ℤ} (h : Within c y) :
    -18 ≤ y - c/2^64 ∧ y - c/2^64 ≤ 19 := by
  rw [within_iff,abs_le] at h
  omega

end

end FalconQ64.Math.FullExpansion.Level
