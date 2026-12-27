/-
Appendix D.5, one of the two degree-n subtrees.
Index 0 denotes a degree-2 leaf.  Actual norms at height j are
concatenations over every node of degree 2^(j+1), in traversal order.
The local equations below also apply to an arbitrary collection of
equally high subtrees, with h the square root of their number.
-/
import FalconQ64.Math.FullExpansionFactorShear

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Cert.Online (tauR)
open FalconQ64.Math.WalkError (tauR_nonneg)

noncomputable section

def width (j : ℕ) : ℕ := 2 ^ (j + 1)

def count (k j : ℕ) : ℝ := Real.sqrt ((2 : ℝ) ^ (k - j))

def ell (j : ℕ) := Node.maximum (width (j+1))
def shear (j : ℕ) := Factor.φ (ell j)
def gain (n j : ℕ) := Factor.shiftBound n (width j)

theorem count_nonneg (k j : ℕ) : 0 ≤ count k j := Real.sqrt_nonneg _
theorem ell_nonneg (j : ℕ) : 0 ≤ ell j := by unfold ell Node.maximum; positivity
theorem shear_nonneg (j : ℕ) : 0 ≤ shear j := (Factor.φ_pos (ell_nonneg j)).le
theorem gain_nonneg (n j : ℕ) : 0 ≤ gain n j := by
  unfold gain Factor.shiftBound
  exact div_nonneg (mul_nonneg Factor.gainCap_pos.le (Real.sqrt_nonneg _))
    (Factor.signingScale_pos _).le

theorem count_eq {k j : ℕ} (hj : j ≤ k) :
    count k j = Real.sqrt ((width k : ℝ) / width j) := by
  unfold count width
  push_cast
  rw [div_eq_mul_inv, ← pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) (show j+1 ≤ k+1 by omega)]
  simp

/-- Error in a split, and the two downward contributions from the correction. -/
def splitNoise (h T : ℝ) := tauR * T + Real.sqrt 5 * tauR * h
def nextT (j : ℕ) (h T U : ℝ) := T + splitNoise h T + ell j * U + 2 * tauR * h

def nextU (j : ℕ) (h U : ℝ) := (shear j + tauR) * U + 4 * tauR * h
def nextV (h T U V : ℝ) := V + splitNoise h T + tauR * U + 2 * tauR * h
def gap (j : ℕ) (h T V : ℝ) := shear j * splitNoise h T + ell j * V + 2 * tauR * h
def nextRho (n j : ℕ) (h T V ρ : ℝ) := ρ + gain n j * gap j h T V

structure Norms where
  E : ℝ
  T : ℝ
  U : ℝ
  V : ℝ
  ρ : ℝ

def pair (x y : ℝ) := Real.sqrt (x ^ 2 + y ^ 2)

def join (a b : Norms) : Norms :=
  ⟨pair a.E b.E, pair a.T b.T, pair a.U b.U, pair a.V b.V, pair a.ρ b.ρ⟩

structure Positive (a : Norms) : Prop where
  E : 0 ≤ a.E
  T : 0 ≤ a.T
  U : 0 ≤ a.U
  V : 0 ≤ a.V
  ρ : 0 ≤ a.ρ

structure Leaf (n : ℕ) (h : ℝ) (a : Norms) : Prop where
  U : a.U ≤ (1821/1000) * a.E
  V : a.V ≤ tauR * h
  ρ : a.ρ ≤ gain n 0 * (tauR * h)

structure Step (n j : ℕ) (h : ℝ) (a c : Norms) : Prop where
  E : a.E = c.E
  U : a.U ≤ nextU j h c.U
  T : c.T ≤ nextT j h a.T c.U
  V : a.V ≤ nextV h a.T c.U c.V
  ρ : a.ρ ≤ nextRho n j h a.T c.V c.ρ

abbrev Profile := ℕ → Norms

structure Law (n k : ℕ) (h : ℝ) (a : Profile) : Prop where
  pos : ∀ j ≤ k, Positive (a j)
  leaf : Leaf n (count k 0 * h) (a 0)
  step : ∀ j < k, Step n j (count k (j+1) * h) (a (j+1)) (a j)

end

end FalconQ64.Math.FullExpansion.Level
