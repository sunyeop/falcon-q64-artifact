/-
The two nonnegative affine forms of D.6. Evaluating them at (0,0)
and (sqrt n,sqrt n) is enough to compute the two table entries.
-/
import FalconQ64.Math.FullExpansionLevelMix

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (first second plain)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

abbrev Form := ℝ → ℝ → ℝ → ℝ

def constant (F : Form) := F 1 0 0
def slopeR (F : Form) := F 0 1 0
def slopeL (F : Form) := F 0 0 1
def star (n : ℕ) (F : Form) := F 1 (Real.sqrt n) (Real.sqrt n)

structure Affine (F : Form) : Prop where
  value : ∀ H R L, Mix H R L (constant F) (slopeR F) (slopeL F) (F H R L)
  c : 0 ≤ constant F
  d : 0 ≤ slopeR F
  e : 0 ≤ slopeL F

theorem phi_mix (n k : ℕ) (H R L : ℝ) :
    Mix H R L (constant (phi1 n k)) (slopeR (phi1 n k)) (slopeL (phi1 n k)) (phi1 n k H R L) ∧
    Mix H R L (constant (phi2 n k)) (slopeR (phi2 n k)) (slopeL (phi2 n k)) (phi2 n k H R L) := by
  have hh : Mix H R L 1 0 0 H := by simp [Mix]
  have hr : Mix H R L 0 1 0 R := by simp [Mix]
  have hl : Mix H R L 0 0 1 L := by simp [Mix]
  obtain ⟨hv,hρ⟩ := hh.errors n k hr Mix.zero k
  have ht := (((hr.add hρ).scale (first n)).add (hv.scale (plain n))).add (hh.scale (2*uR))
  have hleft := (hh.errors n k hl ht k).2
  exact ⟨hρ, (hleft.add (hv.scale (second n))).add (hh.scale (2*uR*Level.gain n k))⟩

theorem phi_affine (n k : ℕ) : Affine (phi1 n k) ∧ Affine (phi2 n k) := by
  have hc := phi_pos n k zero_le_one le_rfl le_rfl
  have hd := phi_pos n k le_rfl zero_le_one le_rfl
  have he := phi_pos n k le_rfl le_rfl zero_le_one
  exact ⟨⟨fun H R L => (phi_mix n k H R L).1, hc.1, hd.1, he.1⟩,
    ⟨fun H R L => (phi_mix n k H R L).2, hc.2, hd.2, he.2⟩⟩

variable {A : Form}

theorem Affine.eval (h : Affine A) (R L : ℝ) :
    A 1 R L = constant A + slopeR A * R + slopeL A * L := by
  have hv := h.value 1 R L
  unfold Mix at hv
  rwa [mul_one] at hv

theorem Affine.star_nonneg (h : Affine A) (n : ℕ) : 0 ≤ star n A := by
  rw [star, h.eval]
  exact add_nonneg (add_nonneg h.c (mul_nonneg h.d (Real.sqrt_nonneg _)))
    (mul_nonneg h.e (Real.sqrt_nonneg _))

theorem Affine.linear (h : Affine A) (n : ℕ) :
    star n A - constant A = A 0 (Real.sqrt n) (Real.sqrt n) := by
  have hv := h.value 0 (Real.sqrt n) (Real.sqrt n)
  unfold Mix at hv
  rw [star, h.eval, hv]
  ring

theorem Affine.star_diff (h : Affine A) (n : ℕ) :
    star n A - constant A = (slopeR A + slopeL A) * Real.sqrt n := by
  rw [star, h.eval]
  ring

end

end FalconQ64.Math.FullExpansion.Level
