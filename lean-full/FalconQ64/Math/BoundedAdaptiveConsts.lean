import FalconQ64.Math.AdaptiveComparison

/-! Constants for the earlier finite-support comparison in `BoundedAdaptive`. -/

namespace FalconQ64.Math.Adaptive.Consts

noncomputable def boundedP (k : Consts) : ℝ :=
  Real.sqrt (k.K * gaussC2 * (1 + k.ε)^2 / k.D^3)

noncomputable def boundedQ (k : Consts) : ℝ :=
  k.ε * Real.sqrt (k.K * gaussC4) / (2*k.D) + k.ℓ/2

noncomputable def boundedU (k : Consts) (M : ℝ) : ℝ := k.b + M^2 * k.A

noncomputable def boundedB (k : Consts) (M : ℝ) : ℝ :=
  k.b + k.A * (Real.sqrt (k.K * gaussC2 / k.D) +
    (k.γ-1)*(1+k.ε)*Real.sqrt (k.boundedU M)/k.D)^2

noncomputable def boundedY (k : Consts) (m : ℕ) (w : ℝ) : ℝ :=
  (k.boundedP * Real.sqrt w + k.boundedQ * Real.sqrt m)^2

noncomputable def boundedBound (k : Consts) (m : ℕ) (M : ℝ) : ℝ :=
  m * k.tStar + k.γ/2 * k.boundedY m (k.boundedB M) /
    (1 - (k.γ*(k.γ-1)/2)*k.boundedY m (k.boundedU M))

end FalconQ64.Math.Adaptive.Consts
