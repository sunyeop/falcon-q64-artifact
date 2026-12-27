/-
Linearity of the three passes simultaneously in the common constant
scale H, the residual norm and the incoming norm.  We keep the three
independent evaluations generic to allow the left incoming norm to be
a linear combination supplied by the right subtree.
-/
import FalconQ64.Math.FullExpansionLevelTop

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

def Mix (H R L c d e y : ℝ) := y = c*H + d*R + e*L

variable {H R L a b' c e m r s u v w y : ℝ}
  {c₀ c₁ c₂ E₀ E₁ E₂ T₀ T₁ T₂ E T : ℝ}

theorem Mix.zero : Mix H R L 0 0 0 0 := by simp [Mix]

theorem Mix.add (ha : Mix H R L a b' c e) (hu : Mix H R L u v w y) :
    Mix H R L (a+u) (b'+v) (c+w) (e+y) := by
  unfold Mix at *
  rw [ha,hu]
  ring

theorem Mix.scale (m : ℝ) (ha : Mix H R L a b' c e) :
    Mix H R L (m*a) (m*b') (m*c) (m*e) := by
  unfold Mix at *
  rw [ha]
  ring

theorem Mix.split (hh : Mix H R L c₀ c₁ c₂ s) (ht : Mix H R L T₀ T₁ T₂ T) :
    Mix H R L (splitNoise c₀ T₀) (splitNoise c₁ T₁) (splitNoise c₂ T₂) (splitNoise s T) :=
  (ht.scale tauR).add (hh.scale (Real.sqrt 5 * tauR))

theorem Mix.outputs (k : ℕ) (hh : Mix H R L c₀ c₁ c₂ s) (he : Mix H R L E₀ E₁ E₂ E)
    (j : ℕ) :
    Mix H R L (Level.outputs k c₀ E₀ j) (Level.outputs k c₁ E₁ j)
      (Level.outputs k c₂ E₂ j) (Level.outputs k s E j) := by
  induction j with
  | zero => exact he.scale (1821/1000)
  | succ j ih =>
    exact (ih.scale (shear j + tauR)).add ((hh.scale (count k (j+1))).scale (4*tauR))

theorem Mix.downward (k : ℕ) (hh : Mix H R L c₀ c₁ c₂ s) (he : Mix H R L E₀ E₁ E₂ E)
    (ht : Mix H R L T₀ T₁ T₂ T) (d : ℕ) :
    Mix H R L (Level.downward k c₀ E₀ T₀ d) (Level.downward k c₁ E₁ T₁ d)
      (Level.downward k c₂ E₂ T₂ d) (Level.downward k s E T d) := by
  induction d with
  | zero => exact ht
  | succ d ih =>
    let j := k-(d+1)
    have hc := hh.scale (count k (j+1))
    have hu := hh.outputs k he j
    exact ((ih.add (hc.split ih)).add (hu.scale (ell j))).add (hc.scale (2*tauR))

theorem Mix.errors (n k : ℕ) (hh : Mix H R L c₀ c₁ c₂ s) (he : Mix H R L E₀ E₁ E₂ E)
    (ht : Mix H R L T₀ T₁ T₂ T) (j : ℕ) :
    Mix H R L (Level.errors n k c₀ E₀ T₀ j).1 (Level.errors n k c₁ E₁ T₁ j).1
      (Level.errors n k c₂ E₂ T₂ j).1 (Level.errors n k s E T j).1 ∧
    Mix H R L (Level.errors n k c₀ E₀ T₀ j).2 (Level.errors n k c₁ E₁ T₁ j).2
      (Level.errors n k c₂ E₂ T₂ j).2 (Level.errors n k s E T j).2 := by
  induction j with
  | zero =>
    have hv := (hh.scale (count k 0)).scale tauR
    exact ⟨hv,hv.scale (Level.gain n 0)⟩
  | succ j ih =>
    obtain ⟨hv,hr⟩ := ih
    have hc := hh.scale (count k (j+1))
    have hs := hc.split (hh.downward k he ht (k-(j+1)))
    have hn := hc.scale (2*tauR)
    have hg := ((hs.scale (shear j)).add (hv.scale (ell j))).add hn
    exact ⟨((hv.add hs).add ((hh.outputs k he j).scale tauR)).add hn,
      hr.add (hg.scale (Level.gain n j))⟩

end

end FalconQ64.Math.FullExpansion.Level
