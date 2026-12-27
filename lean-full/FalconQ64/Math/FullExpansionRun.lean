/-
Appendix A.7, generator norm tests starting at integer coefficient
pairs. Only elementary arithmetic and the public twiddle errors are
assumed. The exact-frequency property is proved by the radix-two FFT.
-/
import FalconQ64.Math.FullExpansionFFT
import FalconQ64.Math.FullExpansionFloatTrace
import FalconQ64.Math.FullExpansionGeneratedKey
import FalconQ64.Math.FullExpansionWords

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.FFT
noncomputable section

open FalconQ64.Spec.KeyDomain
open Q32 (Vec Initial)

variable {n L : ℕ} {f g F G : Poly n}

/-- Fixed-point norm computation before applying any cutoff. The inverse
hypothesis allows both placements of the per-stage halving and arbitrary
permutations of lanes. -/
structure FixedRun (f g : Poly n) (L : ℕ) where
  size : n / 2 = 2 ^ L
  X : ℕ → Vec (n / 2)
  Y : ℕ → Vec (n / 2)
  D : Fin (n / 2) → ℝ
  S : Fin (n / 2) × Bool → ℝ
  start : X 0 = initial f g L
  forward : ∀ i (hi : i < L), ∃ t : Fin (n / 2) → ℂ,
    (∀ j, ‖t j - twiddle i j‖ ≤ Q32.u) ∧
    Q32.ForwardRound t (X i ∘ inputs size hi) (X (i+1) ∘ outputs size (by omega))
  denominator : Q32.Denominator (X L) D
  dual : Q32.RoundedDual (X L) (Y 0) D
  inverse : Q32.InverseTrace Y L
  squares : ∀ p, Q32.Squares (Y L p) (S p)

namespace FixedRun

variable (r : FixedRun f g L)

def trace (hn : n = 512 ∨ n = 1024) : Q32.Trace f g where
  stages := L
  count := r.size.symm
  x := level f g L
  X := r.X
  Y := r.Y
  D := r.D
  S := r.S
  forward := by
    refine ⟨r.start.trans (level_zero f g L).symm, ?_⟩
    intro i hi
    obtain ⟨t, ht, hr⟩ := r.forward i hi
    exact ⟨inputs r.size hi, outputs r.size (by omega), twiddle i, t, twiddle_norm i, ht,
      level_step f g r.size (count r.size hn).2.1 hi, hr⟩
  fourier := fourier f g r.size hn
  denom := r.denominator
  dual := r.dual
  inverse := r.inverse
  sum := r.squares

theorem fndsa (h : Initial f g F G)
    (ht : ∑ p, r.S p ≤ 72107278641426 / 2 ^ 32) : Tmean n f g < 16789 := by
  apply (r.trace h.deg).fndsa h
  change ∑ p, r.S p ≤ (Q32.fndsaCut : ℝ) * Q32.u
  norm_num [Q32.fndsaCut, Q32.u] at ht ⊢
  exact ht

theorem ntrugen (h : Initial f g F G)
    (ht : ∑ p, r.S p ≤ 72251709809335 / 2 ^ 32) : Tmean n f g < 16822584 / 1000 := by
  apply (r.trace h.deg).ntrugen h
  change ∑ p, r.S p ≤ (Q32.ntrugenCut : ℝ) * Q32.u
  norm_num [Q32.ntrugenCut, Q32.u] at ht ⊢
  exact ht

/-- Convert the generator's checks without an exact determinant or a
dual-norm premise. The checked quantity is the rounded sum itself. -/
theorem checks (hn : n = 512 ∨ n = 1024)
    (hf : Secret.Thresholds f) (hg : Secret.Thresholds g) (hu : UnitModQ f)
    (hF : ∀ i, |F i| ≤ 127) (hG : ∀ i, |G i| ≤ 127)
    (hd : GeneratorDetCheck f g F G) (hs : sqNorm f + sqNorm g ≤ 16822)
    (ht : ∑ p, r.S p ≤ 72107278641426 / 2 ^ 32) : GeneratorChecks f g F G := by
  refine ⟨hn, hf, hg, hu, hF, hG, hd, hs, r.trace hn, ?_⟩
  change ∑ p, r.S p ≤ (Q32.fndsaCut : ℝ) * Q32.u
  norm_num [Q32.fndsaCut, Q32.u] at ht ⊢
  exact ht

end FixedRun

/-- Scalar binary64 in source order with per-component table errors. -/
structure FloatRun (f g : Poly n) (L : ℕ) where
  size : n / 2 = 2 ^ L
  X : ℕ → Vec (n / 2)
  Y : ℕ → Vec (n / 2)
  Z : Vec (n / 2)
  measured : ℝ
  start : X 0 = initial f g L
  forward : ∀ i (hi : i < L), ∃ t : Fin (n / 2) → ℂ,
    (∀ j, |(t j).re - (twiddle i j).re| ≤ Binary64.u ∧
      |(t j).im - (twiddle i j).im| ≤ Binary64.u) ∧
    ∀ j, Binary64.FwdPair (t j)
      (X i (inputs size hi (j, true))) (X i (inputs size hi (j, false)))
      (X (i+1) (outputs size (by omega) (j, true)))
      (X (i+1) (outputs size (by omega) (j, false)))
  dual : Binary64.DualStep (X L) (Y 0)
  inverse : ∀ i < L, Binary64.InvStep (Y i) (Y (i+1))
  normalize : Binary64.Normalize (Y L) Z
  squares : Binary64.SquaredNorm Z measured

namespace FloatRun

variable (r : FloatRun f g L)

def trace (hn : n = 512 ∨ n = 1024) : Binary64.Trace f g where
  k := L
  count := r.size.symm
  x := level f g L
  X := r.X
  Y := r.Y
  Z := r.Z
  measured := r.measured
  start := r.start.trans (level_zero f g L).symm
  forward := by
    intro i hi
    obtain ⟨t, ht, hr⟩ := r.forward i hi
    exact ⟨inputs r.size hi, outputs r.size (by omega), twiddle i, t,
      fun j => ⟨twiddle_norm _ _, ht j⟩, level_step f g r.size (count r.size hn).2.1 hi, hr⟩
  fourier := fourier f g r.size hn
  dual := r.dual
  inverse := r.inverse
  normalize := r.normalize
  sum := r.squares

theorem measured_lower (h : Initial f g F G) :
    (1 - 1 / 2 ^ 39) * Tmean n f g / (1 + 1 / 2 ^ 27) ^ 2 - 1 / 2 ^ 800 ≤ r.measured :=
  (r.trace h.deg).measured_lower h

theorem reference (h : Initial f g F G) (ht : r.measured < Binary64.cutoff) :
    Tmean n f g < 16822413 / 1000 := (r.trace h.deg).reference h ht

theorem keyCond (h : Initial f g F G) (ht : r.measured < Binary64.cutoff) :
    KeyCond n f g F G := (r.trace h.deg).keyCond h ht

end FloatRun

end
end FalconQ64.Math.FullExpansion.FFT
