/-
Appendix D.6. Couple the two copies of the recurrence by their root
input. All constant terms are multiplied by H, including root
rounding, for the later exact separation of the affine coefficients.
-/
import FalconQ64.Math.FullExpansionLevelWalk

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (first second plain plain_pos ξ ξ_nonneg)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

def right (n k : ℕ) (H R : ℝ) := pass n k H R 0

def leftT (n k : ℕ) (H R : ℝ) :=
  let a := right n k H R k
  first n * (R + a.ρ) + plain n * a.V + 2 * uR * H

def left (n k : ℕ) (H R L : ℝ) := pass n k H L (leftT n k H R)

def phi1 (n k : ℕ) (H R _L : ℝ) := (right n k H R k).ρ

def phi2 (n k : ℕ) (H R L : ℝ) :=
  (left n k H R L k).ρ + second n * (right n k H R k).V + 2 * uR * gain n k * H

def total (n k : ℕ) (R L : ℝ) :=
  ξ n * pair R L + (1 + ξ n) * pair (phi1 n k 1 R L) (phi2 n k 1 R L)

theorem first_pos (n : ℕ) : 0 < first n := by unfold first; split <;> norm_num
theorem second_pos (n : ℕ) : 0 < second n := by unfold second; split <;> norm_num
theorem unit_pos : 0 < uR := by unfold uR; positivity

variable {H R L H' R' L' : ℝ}

theorem right_pos (n k : ℕ) (hh : 0 ≤ H) (hr : 0 ≤ R) :
    Positive (right n k H R k) := pass_pos n le_rfl hh hr le_rfl

theorem leftT_pos (n k : ℕ) (hh : 0 ≤ H) (hr : 0 ≤ R) : 0 ≤ leftT n k H R := by
  have a := right_pos n k hh hr
  exact add_nonneg (add_nonneg (mul_nonneg (first_pos _).le (add_nonneg hr a.ρ))
    (mul_nonneg (plain_pos _).le a.V)) (mul_nonneg (mul_nonneg (by norm_num) unit_pos.le) hh)

theorem left_pos (n k : ℕ) (hh : 0 ≤ H) (hr : 0 ≤ R) (hl : 0 ≤ L) :
    Positive (left n k H R L k) := pass_pos n le_rfl hh hl (leftT_pos n k hh hr)

theorem phi_pos (n k : ℕ) (hh : 0 ≤ H) (hr : 0 ≤ R) (hl : 0 ≤ L) :
    0 ≤ phi1 n k H R L ∧ 0 ≤ phi2 n k H R L := by
  have a := right_pos n k hh hr
  exact ⟨a.ρ, add_nonneg (add_nonneg (left_pos n k hh hr hl).ρ
    (mul_nonneg (second_pos _).le a.V)) (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) unit_pos.le) (Level.gain_nonneg ..)) hh)⟩

theorem total_nonneg (n k : ℕ) (R L : ℝ) : 0 ≤ total n k R L :=
  add_nonneg (mul_nonneg (ξ_nonneg _) (pair_nonneg ..))
    (mul_nonneg (add_nonneg zero_le_one (ξ_nonneg _)) (pair_nonneg ..))

theorem leftT_mono (n k : ℕ) (hh : 0 ≤ H) (hr : 0 ≤ R) (hh' : H ≤ H') (hr' : R ≤ R') :
    leftT n k H R ≤ leftT n k H' R' := by
  have a := pass_mono n k hh hr (le_refl 0) hh' hr' le_rfl
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hr' (a.ρ _ le_rfl)) (first_pos _).le)
    (mul_le_mul_of_nonneg_left (a.V _ le_rfl) (plain_pos _).le))
    (mul_le_mul_of_nonneg_left hh' (mul_nonneg (by norm_num) unit_pos.le))

theorem left_mono (n k : ℕ) (hh : 0 ≤ H) (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hh' : H ≤ H') (hr' : R ≤ R') (hl' : L ≤ L') :
    Below k (left n k H R L) (left n k H' R' L') :=
  pass_mono n k hh hl (leftT_pos n k hh hr) hh' hl' (leftT_mono n k hh hr hh' hr')

theorem phi_mono (n k : ℕ) (hh : 0 ≤ H) (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hh' : H ≤ H') (hr' : R ≤ R') (hl' : L ≤ L') :
    phi1 n k H R L ≤ phi1 n k H' R' L' ∧ phi2 n k H R L ≤ phi2 n k H' R' L' := by
  have a := pass_mono n k hh hr (le_refl 0) hh' hr' le_rfl
  have c := left_mono n k hh hr hl hh' hr' hl'
  exact ⟨a.ρ _ le_rfl, add_le_add (add_le_add (c.ρ _ le_rfl)
    (mul_le_mul_of_nonneg_left (a.V _ le_rfl) (second_pos _).le))
    (mul_le_mul_of_nonneg_left hh' (mul_nonneg
      (mul_nonneg (by norm_num) unit_pos.le) (Level.gain_nonneg ..)))⟩

end

end FalconQ64.Math.FullExpansion.Level
