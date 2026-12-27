/-
This target uses the earlier leaf orders. The full-paper target is
`Math.FullTransfer.shared_block_divergence`.

Derivation of `DirectSigner.block_moment_target`
(`exp(D_β(Q_block ‖ G_block)/128) - 1 < directDelta deg = 2^-78.769 / 2^-79.873`,
`β = 1880 / 3072`, every admitted policy) from
* the reserve certificate `Cert.DirectReserve.reserve_bound_512_of_le`, `reserve_bound_1024_of_le`
  (`F(128,7) < (1+δ)^(128(β-1))` with the rational `δ = deltaR β`, `deltaR_1880_lt`,
  `deltaR_3072_lt`: `deltaR β < directDelta deg`), and
* the three leaf bounds for admitted `(w, c)`:
  `stepMoment deg β (w,c) 1 ≤ activeR β` (`activeR β = exp((β-1) u 2^-77)`, `u = activeU β = 0.29 / 0.13`),
  `boundaryMoment deg β (w,c) 1 ≤ hitR β`, `stepMoment deg β (w,c) 0 ≤ exhaustedR β`.
`0 ≤ hitR ≤ activeR ≤ exhaustedR` is `params_le`. `Cert.DirectReserve.reserveF` is the same
recurrence as `DirectBlockMoment.reserveF` (`reserveF_eq`); the ℕ power `(1+δ)^(128(β-1))` is
converted to the real power of `block_moment_bound` (`pow_conv`).

Endpoint form (`block_moment_target_of_endpoint`): with the moment certificate
(`Cert.DirectMoment`, active factor `u = 0.29 / 0.13`) the three leaf bounds follow from the interface
`Cert.DirectMoment.CellMasses deg (w, C) (Wz w C)`, which `cellMasses_of_fits` builds from the explicit cell
masses (`Math.DirectCellMass`) plus the two endpoint facts of `Math.DirectEndpoint`:
`EndpointFits deg w C` and `CellApprox` of `Wz w C z / 2^84` on the 36 intervals.
-/
import FalconQ64.Math.DirectBlockMoment
import FalconQ64.Cert.DirectReserve
import FalconQ64.Math.DirectCellMass
import FalconQ64.Cert.DirectMoment

set_option autoImplicit false

namespace FalconQ64.Math.DirectBlockTarget

open FalconQ64.Spec FalconQ64.Spec.DirectSigner FalconQ64.Math.DirectBlockMoment
open FalconQ64.Cert.DirectReserve (activeR hitR exhaustedR deltaR deltaR_1880_lt deltaR_3072_lt
  deltaR_nonneg reserve_bound_512_of_le reserve_bound_1024_of_le params_le order512_ok order1024_ok
  act512_ok act1024_ok a512 h512 e512 a1024 h1024 e1024 a512_ok h512_ok e512_ok a1024_ok h1024_ok
  e1024_ok)

/-- The recurrence of `Cert.DirectReserve` is the recurrence of `Math.DirectBlockMoment`. -/
theorem reserveF_eq (A H E : ℝ) : ∀ t k,
    DirectBlockMoment.reserveF A H E t k = Cert.DirectReserve.reserveF A H E t k
  | 0, _ => rfl
  | t + 1, 0 => by
    simp only [DirectBlockMoment.reserveF, Cert.DirectReserve.reserveF, reserveF_eq A H E t 0]
  | t + 1, k + 1 => by
    simp only [DirectBlockMoment.reserveF, Cert.DirectReserve.reserveF, reserveF_eq A H E t k,
      reserveF_eq A H E t (k + 1)]

/-- The Rényi order as a natural number: 1880 (Falcon-512), 3072 (Falcon-1024). -/
def directBetaN : Degree → ℕ
  | .n512 => 1880
  | .n1024 => 3072

/-- The reserve certificate's rational `δ` is below the target: `deltaR β < directDelta deg`. -/
theorem deltaR_lt_directDelta (deg : Degree) : deltaR (directBetaN deg) < directDelta deg := by
  cases deg
  · exact deltaR_1880_lt
  · exact deltaR_3072_lt

/-- `F < (1+deltaR β)^(128(β-1))` (ℕ power) gives `F < (1+directDelta deg)^((128:ℝ)(β-1))`. -/
theorem pow_conv (deg : Degree) {F : ℝ}
    (hF : F < (1 + deltaR (directBetaN deg)) ^ (128 * (directBetaN deg - 1))) :
    F < (1 + directDelta deg) ^ ((128 : ℝ) * (directBeta deg - 1)) := by
  have hd := deltaR_lt_directDelta deg
  have he : (128 : ℝ) * (directBeta deg - 1) = ((128 * (directBetaN deg - 1) : ℕ) : ℝ) := by
    cases deg <;> norm_num [directBetaN, directBeta]
  rw [he, Real.rpow_natCast]
  exact hF.trans_le (pow_le_pow_left₀ (by linarith [deltaR_nonneg (directBetaN deg)]) (by linarith) _)

/-- **`block_moment_target` from the three leaf bounds**, for every admitted
isigma word `w` and center word `c`. -/
theorem block_moment_target_of_leaf_bounds
    (hA : ∀ deg : Degree, ∀ w c : ℕ, (isigmaBounds deg).1 ≤ w →
      w ≤ (isigmaBounds deg).2 → c < 2 ^ 64 →
      stepMoment deg (directBeta deg) (w, c) 1 ≤ activeR (directBetaN deg))
    (hT : ∀ deg : Degree, ∀ w c : ℕ, (isigmaBounds deg).1 ≤ w →
      w ≤ (isigmaBounds deg).2 → c < 2 ^ 64 →
      boundaryMoment deg (directBeta deg) (w, c) 1 ≤ hitR (directBetaN deg))
    (hE : ∀ deg : Degree, ∀ w c : ℕ, (isigmaBounds deg).1 ≤ w →
      w ≤ (isigmaBounds deg).2 → c < 2 ^ 64 →
      stepMoment deg (directBeta deg) (w, c) 0 ≤ exhaustedR (directBetaN deg)) :
    block_moment_target := by
  apply block_moment_target_of_bounds
  intro deg
  obtain ⟨p0, p1, p2, hres⟩ : 0 ≤ hitR (directBetaN deg) ∧
      hitR (directBetaN deg) ≤ activeR (directBetaN deg) ∧
      activeR (directBetaN deg) ≤ exhaustedR (directBetaN deg) ∧
      Cert.DirectReserve.reserveF (activeR (directBetaN deg)) (hitR (directBetaN deg))
        (exhaustedR (directBetaN deg)) 128 7 <
          (1 + deltaR (directBetaN deg)) ^ (128 * (directBetaN deg - 1)) := by
    cases deg
    · obtain ⟨-, o2, o3⟩ := order512_ok
      obtain ⟨-, -, -, p0, p1, p2⟩ := params_le 1880 a512 h512 e512 (by norm_num) act512_ok
        a512_ok h512_ok e512_ok o2 o3
      exact ⟨p0, p1, p2, reserve_bound_512_of_le p0 p1 p2 le_rfl le_rfl le_rfl⟩
    · obtain ⟨-, o2, o3⟩ := order1024_ok
      obtain ⟨-, -, -, p0, p1, p2⟩ := params_le 3072 a1024 h1024 e1024 (by norm_num) act1024_ok
        a1024_ok h1024_ok e1024_ok o2 o3
      exact ⟨p0, p1, p2, reserve_bound_1024_of_le p0 p1 p2 le_rfl le_rfl le_rfl⟩
  refine ⟨_, _, _, p0, p1, p2, hA deg, hT deg, hE deg, ?_⟩
  rw [reserveF_eq]
  exact pow_conv deg hres

/-! ### The cell-mass interface of `Cert.DirectMoment` and the endpoint form of the target -/

open FalconQ64.Math.DirectLeafMoment (cells CellApprox mem_cells)
open FalconQ64.Math.DirectCellMass (EndpointFits Wz margK_cell_pos margK_cell_zero boundary_mass)

/-- **`cellMasses_of_fits`**: the interface `Cert.DirectMoment.CellMasses (w, C) W` with the common
`W = DirectCellMass.Wz w C`, from the endpoint fit (`EndpointFits`) and the `CellApprox` of the
endpoints (both proved in `Math.DirectEndpoint`): fields `active`, `exhausted` (`margK_cell_pos`,
`margK_cell_zero`, `outDist h k = (K h k).map Prod.fst`) and `tie` (`boundary_mass`). -/
theorem cellMasses_of_fits (deg : Degree) (w C : ℕ) (hC : C < 2 ^ 64) (hfit : EndpointFits deg w C)
    (happrox : ∀ z ∈ cells (Cert.DirectMoment.centreInt C),
      CellApprox ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) z ((Wz w C z : ℝ) / 2 ^ 84)) :
    Cert.DirectMoment.CellMasses deg (w, C) (Wz w C) where
  approx := happrox
  active z hz := by
    obtain ⟨h0, h1, h2⟩ := mem_cells.1 hz
    exact margK_cell_pos deg w C 1 hC one_ne_zero hfit z h0 h1 h2
  exhausted z hz := by
    obtain ⟨h0, h1, h2⟩ := mem_cells.1 hz
    exact margK_cell_zero deg w C hC hfit z h0 h1 h2
  boundary := boundary_mass deg w C 1 one_ne_zero

theorem directBetaN_eq (deg : Degree) : directBetaN deg = Cert.DirectMoment.betaN deg := by
  cases deg <;> rfl

/-- **`block_moment_target_of_endpoint`**: the target from the endpoint facts alone: for every
admitted isigma word `w` and center word `C`, the 36 endpoints fit in their cells and approximate the
normalised Gaussian density (`CellApprox`). Uses `Cert.DirectMoment.active_bound`, `boundary_bound`,
`exhausted_bound` (moment certificate), the reserve bound of `Cert.DirectReserve` and
`block_moment_of_bounds`. -/
theorem block_moment_target_of_endpoint
    (h : ∀ deg : Degree, ∀ w C : ℕ, (isigmaBounds deg).1 ≤ w →
      w ≤ (isigmaBounds deg).2 → C < 2 ^ 64 →
      EndpointFits deg w C ∧ ∀ z ∈ cells (Cert.DirectMoment.centreInt C),
        CellApprox ((C : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) z ((Wz w C z : ℝ) / 2 ^ 84)) :
    block_moment_target := by
  have hM : ∀ deg : Degree, ∀ w C : ℕ, (isigmaBounds deg).1 ≤ w →
      w ≤ (isigmaBounds deg).2 → C < 2 ^ 64 → Cert.DirectMoment.CellMasses deg (w, C) (Wz w C) :=
    fun deg w C h1 h2 h3 => cellMasses_of_fits deg w C h3 (h deg w C h1 h2 h3).1 (h deg w C h1 h2 h3).2
  apply block_moment_target_of_leaf_bounds
  · intro deg w C h1 h2 h3
    rw [Cert.DirectMoment.directBeta_eq, directBetaN_eq]
    exact Cert.DirectMoment.active_bound deg w C h1 h2 h3 (hM deg w C h1 h2 h3)
  · intro deg w C h1 h2 h3
    rw [Cert.DirectMoment.directBeta_eq, directBetaN_eq]
    exact Cert.DirectMoment.boundary_bound deg w C h1 h2 h3 (hM deg w C h1 h2 h3)
  · intro deg w C h1 h2 h3
    rw [Cert.DirectMoment.directBeta_eq, directBetaN_eq]
    exact Cert.DirectMoment.exhausted_bound deg w C h1 h2 h3 (hM deg w C h1 h2 h3)

end FalconQ64.Math.DirectBlockTarget
