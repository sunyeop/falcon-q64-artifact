/-
The formula and the indexing of Appendix B.3, stated independently of
the concrete representation of the coefficient tables.  The real slope
and coefficient in the statement only use the public angle.
-/
import FalconQ64.Math.FullProjectionRows

set_option autoImplicit false

namespace FalconQ64.Math.FullProjection

open FalconQ64.Cert.FullProjection
open FalconQ64.Cert.Projection
open FalconQ64.Spec.Spectrum (Table126 tw64)
open FalconQ64.Spec.Walk (Tables theta swapped)
open Real

noncomputable def round64 (x : ℝ) : ℝ := (nearest x : ℝ) / 2 ^ 64

noncomputable def coordinates (a j : ℕ) : ℝ × ℝ :=
  let t := paperAngle a j
  if |cos t| < |sin t| then (sin t, cos t) else (cos t, sin t)

noncomputable def slope (a j : ℕ) : ℝ :=
  round64 ((coordinates a j).2 / (coordinates a j).1)

noncomputable def project (a j : ℕ) : ℝ :=
  ((coordinates a j).1 + slope a j * (coordinates a j).2) / (1 + slope a j ^ 2)

/-- The same Q64 words as in Appendix B.3, including the direct-axis
negation and the partner word on the swapped axis. -/
structure At (T : Table126) (P p : ℕ → ℤ) (S : Tables) (a j : ℕ) : Prop where
  row : Row T P p S (2^a+j)
  angle : theta (2^a+j) = paperAngle a j
  rotation_words : rotation S.sine (2^a) j =
    (nearest (cos (paperAngle a j)), nearest (sin (paperAngle a j)))
  axes : (phaseX S.slope (2^a+j), phaseY S.slope (2^a+j)) = coordinates a j
  sign : (if swapped S (2^a+j) then S.slope ((2^a+j) ^^^ 1) else -S.slope (2^a+j)) =
    nearest ((coordinates a j).2 / (coordinates a j).1)
  coefficient : p (2^a+j) = nearest (project a j)
  small : |slope a j| ≤ 1
  slope_error : |slope a j - (coordinates a j).2 / (coordinates a j).1| ≤ u/2
  projection_error :
    ((coordinates a j).1 - round64 (project a j))^2 +
    ((coordinates a j).2 - slope a j * round64 (project a j))^2 ≤ 3*u^2/4
  projection_size : |round64 (project a j)| ≤ |(coordinates a j).1| + u
  axis_size : |(coordinates a j).1| + u ≤ cos (π / degree a) + u
  cosine_size : cos (π / degree a) + u ≤ 1 - 2 / (degree a : ℝ)^2 + u
  strict : 1 - 2 / (degree a : ℝ)^2 + u < 1

variable {T : Table126} {P p : ℕ → ℤ} {S : Tables} {a j : ℕ}

theorem At.magnitude (h : At T P p S a j) : |round64 (project a j)| < 1 :=
  h.projection_size.trans_lt (h.axis_size.trans_lt (h.cosine_size.trans_lt h.strict))

theorem at_slot (ha : a ≤ 8) (hj : j < 2 ^ a)
    (hr : Row T P p S (2 ^ a + j))
    (hw : rotationOk T S.sine (2 ^ a + j) = true) : At T P p S a j := by
  have hθ := theta_eq ha hj
  have hs : rotation S.sine (2^a) j =
      (tw64 T (2^a+j) 0, tw64 T (2^a+j) 1) := by
    unfold rotationOk at hw
    rw [(slot ha hj).2.2] at hw
    simpa only [Nat.add_sub_cancel_left] using of_decide_eq_true hw
  have hc : (phaseX S.slope (2^a+j), phaseY S.slope (2^a+j)) = coordinates a j := by
    have hd := direct_iff S (2 ^ a + j)
    rw [hr.selects, hθ] at hd
    simp only [phaseX,phaseY,xCol,yCol,hd,ite_not,coordinates,trig,← hθ,theta]
    split <;> simp
  have h₁ : (coordinates a j).1 = phaseX S.slope (2^a+j) := (congrArg Prod.fst hc).symm
  have h₂ : (coordinates a j).2 = phaseY S.slope (2^a+j) := (congrArg Prod.snd hc).symm
  have hb : slope a j = slopeB S.slope (2^a+j) := by
    rw [slope, round64, h₁, h₂, hr.slope.word]
    rfl
  have hp : project a j = kappaHat S.slope (2^a+j) := by
    rw [project, hb, h₁, h₂]
    rfl
  have hk : round64 (project a j) = kappa p (2^a+j) := by
    rw [round64, hp, hr.projection.value.word]
    rfl
  refine ⟨hr, hθ, ?_, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (gap ha).1, (gap ha).2⟩
  · rw [← hθ, hr.cosine.value.word, hr.sine.value.word]
    exact hs
  · rw [h₁, h₂, hr.slope.word, hr.direction]
  · rw [hp, hr.projection.value.word]
  · rw [hb]
    exact hr.bounded
  · rw [hb, h₁, h₂]
    exact hr.slope_error
  · rw [hk, hb, h₁, h₂]
    exact hr.error
  · rw [hk, h₁]
    exact hr.magnitude
  · obtain ⟨h₃,h₄⟩ := coordinate a j
    apply add_le_add_left
    dsimp only [coordinates]
    split
    · exact h₄
    · exact h₃

/-- Coverage of every slot and every parent degree, including m = 4. -/
structure Certificate (T : Table126) (P p : ℕ → ℤ) (S : Tables) : Prop where
  all_rows : ∀ i, 1 ≤ i → i < 512 → Row T P p S i
  all_angles : ∀ a, a ≤ 8 → ∀ j, j < 2^a → At T P p S a j
  first : slope 0 0 = 1

theorem certify (ht : Cert.Twiddle.TwiddleClose T)
    (hp : ProjectionWitness P S.slope) (hw : ∀ i, p i = phase64 (P i))
    (hs : S.slope 1 = -2 ^ 64)
    (hr : ∀ i, 1 ≤ i → i < 512 → rowOk T P S.slope i = true)
    (hv : ∀ i, 1 ≤ i → i < 512 → rotationOk T S.sine i = true) :
    Certificate T P p S := by
  have ha := fun i h₁ h₂ => row ht hp (hw i) hs h₁ h₂ (hr i h₁ h₂)
  have all (a : ℕ) (h : a ≤ 8) (j : ℕ) (hj : j < 2 ^ a) : At T P p S a j := by
    obtain ⟨h₁,h₂,_⟩ := slot h hj
    exact at_slot h hj (ha _ h₁ h₂) (hv _ h₁ h₂)
  refine ⟨ha, all, ?_⟩
  have first := all 0 (by decide) 0 (by decide)
  have hh := first.sign
  rw [← first.row.direction] at hh
  rw [slope, round64, ← hh]
  exact (degree_four hs).2.2

end FalconQ64.Math.FullProjection
