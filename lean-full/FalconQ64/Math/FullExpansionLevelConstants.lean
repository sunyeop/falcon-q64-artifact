/-
Numerical primitives for D.5 and D.6. Reuse only the directed dyadic
arithmetic, not the older node circuit or its numerical estimates.
The coefficient scales and all gains are the ones in check_centers.
-/
import FalconQ64.Math.FullExpansionLevelTrace

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level.Bounds

open FalconQ64.Cert.Online
open FalconQ64.Cert.Online.Box (frac)
open FalconQ64.Cert.Online.BoxCircuit (u tau)
open FalconQ64.Spec.Tree (isigmaScale treeDegree)
open FalconQ64.Cert.Online.BoxCircuit (top)

noncomputable section

local infixl:65 " +ᵇ " => Box.add
local infixl:65 " -ᵇ " => Box.sub
local infixl:70 " *ᵇ " => Box.mul
local infixl:70 " /ᵇ " => Box.div

def C (k j : ℕ) := Box.sqrt (frac (2^(k-j)) 1)

def D (j : ℕ) :=
  let a := frac 4 1 /ᵇ (frac (width (j+1)) 1 *ᵇ BoxCircuit.s)
  Box.sqrt (Box.one -ᵇ (a *ᵇ a)) +ᵇ frac 1 (2^49)

def F (j : ℕ) := (D j +ᵇ Box.sqrt (frac 4 1 +ᵇ D j *ᵇ D j)) /ᵇ frac 2 1

def G (n j : ℕ) :=
  (Box.one +ᵇ frac 1 (2^40)) *ᵇ Box.sqrt (frac 12289 1 *ᵇ top (width j)) /ᵇ
    frac (2^64) (isigmaScale (treeDegree n))

def Xi (n : ℕ) :=
  let a := Box.one +ᵇ frac 1 (2^49)
  let P := if n = 512 then 90000 else 270000
  a *ᵇ a *ᵇ frac P (2^64 - P)

def A₁ (n : ℕ) := frac (if n = 512 then 880 else 1800) 1
def A₂ (n : ℕ) := frac (if n = 512 then 400 else 780) 1
def M (n : ℕ) := frac (if n = 512 then 7600 else 21400) 1

theorem C_val (k j : ℕ) : (C k j).val = count k j := by simp [C, count]

theorem sqrt_difference (a b : Box) : (Box.sqrt (a -ᵇ b)).val = Real.sqrt (a.val - b.val) := by
  change Real.sqrt (max 0 (a.val-b.val)) = _
  rcases le_total 0 (a.val-b.val) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

theorem D_val (j : ℕ) : (D j).val = ell j := by
  unfold D
  dsimp only
  rw [Box.add_val, sqrt_difference]
  simp only [ell, Node.maximum, Box.mul_val, Box.div_val, Box.frac_val, Box.one_val, BoxCircuit.s_val]
  push_cast
  rw [show Cert.Online.sR = sRatio by rfl]
  norm_num [div_eq_mul_inv, sq]

theorem F_val (j : ℕ) : (F j).val = shear j := by
  simp only [F, Box.div_val, Box.add_val, Box.sqrt_val, Box.mul_val, Box.frac_val, D_val,
    shear, Factor.φ]
  push_cast
  norm_num [div_eq_mul_inv, sq]

theorem G_val (n j : ℕ) : (G n j).val = gain n j := by
  have h2 : 2 ≤ width j :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ j+1 by omega)
  have ht : (top (width j)).val = uTop (width j / 2) := BoxCircuit.top_val _ h2
  simp only [G, Box.div_val, Box.mul_val, Box.add_val, Box.one_val, Box.frac_val, Box.sqrt_val, ht,
    gain, Factor.shiftBound, Factor.gainCap, Factor.signingScale]
  push_cast
  norm_num [div_eq_mul_inv]

theorem Xi_val (n : ℕ) : (Xi n).val = Factor.ξ n := by
  unfold Xi Factor.ξ Factor.ratio Factor.κ Root.P
  split <;> norm_num [Spectrum.u]

theorem A₁_val (n : ℕ) : (A₁ n).val = Factor.first n := by
  unfold A₁ Factor.first
  split <;> norm_num

theorem A₂_val (n : ℕ) : (A₂ n).val = Factor.second n := by
  unfold A₂ Factor.second
  split <;> norm_num

theorem M_val (n : ℕ) : (M n).val = Factor.plain n := by
  unfold M Factor.plain
  split <;> norm_num

end

end FalconQ64.Math.FullExpansion.Level.Bounds
