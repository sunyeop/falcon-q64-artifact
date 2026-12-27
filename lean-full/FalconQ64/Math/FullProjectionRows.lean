/-
Appendix B.3.  From integer interval checks to the nearest rotation,
nearest slope and nearest coefficient of the orthogonal projection.
The axis and the signed slope are the ones used in the online traversal.
-/
import FalconQ64.Math.FullProjectionGeometry

set_option autoImplicit false

namespace FalconQ64.Math.FullProjection

open FalconQ64.Cert.FullProjection
open FalconQ64.Cert.Projection
open FalconQ64.Spec.Spectrum (Table126 tw64)
open FalconQ64.Spec.Walk (Tables theta swapped)
open Real

variable {T : Table126} {P : ℕ → ℤ} {S : Tables} {i : ℕ}

private theorem order_of {x y : ℝ} {B : ℤ} (hx : 0 < |x|)
    (hs : Precise (y/x) B) (hb : |B| < 2 ^ 64) : |y| < |x| := by
  have hB : |(B : ℝ)| + 1 ≤ 2 ^ 64 := by
    exact_mod_cast (show |B| + 1 ≤ 2 ^ 64 by omega)
  have h := abs_sub_abs_le_abs_sub (y/x) ((B : ℝ) / 2 ^ 64)
  rw [abs_sub_comm, abs_div (B : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 64)] at h
  have he := hs.error
  unfold u at he
  have ha : |y/x| < 1 := by linarith only [h,he,hB]
  rwa [abs_div, div_lt_one hx] at ha

theorem direct_iff (S : Tables) (i : ℕ) :
    direct S.slope i = true ↔ ¬ swapped S i := by
  unfold direct swapped
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem degree_four (hs : S.slope 1 = -2 ^ 64) :
    direct S.slope 1 = true ∧ phaseX S.slope 1 = phaseY S.slope 1 ∧
      slopeB S.slope 1 = 1 := by
  have hd : direct S.slope 1 = true := by unfold direct; rw [hs]; decide
  refine ⟨hd, ?_, ?_⟩
  · have ht : Spec.Spectrum.twiddleNum 1 = 256 := by decide +kernel
    have hπ : π * 256 / 1024 = π / 4 := by ring
    simp [phaseX, phaseY, xCol, yCol, hd, trig, ht, hπ, cos_pi_div_four, sin_pi_div_four]
  · norm_num [slopeB, slopeNum, hd, hs]

private theorem axis (hs : S.slope 1 = -2 ^ 64)
    (ht : i = 1 ∨ |slopeNum S.slope i| < 2 ^ 64)
    (hx : 0 < |phaseX S.slope i|)
    (hp : Precise (phaseY S.slope i / phaseX S.slope i) (slopeNum S.slope i)) :
    (swapped S i ↔ |cos (theta i)| < |sin (theta i)|) ∧
      (i ≠ 1 → |phaseY S.slope i| < |phaseX S.slope i|) := by
  have hstrict : i ≠ 1 → |phaseY S.slope i| < |phaseX S.slope i| :=
    fun hi => order_of hx hp (ht.resolve_left hi)
  refine ⟨?_, hstrict⟩
  by_cases hi : i = 1
  · subst i
    obtain ⟨hd, he, _⟩ := degree_four hs
    have hns := (direct_iff S 1).mp hd
    have he' : cos (theta 1) = sin (theta 1) := by
      simpa only [phaseX,phaseY,xCol,yCol,hd,↓reduceIte,trig,one_ne_zero,theta] using he
    simp [he', hns]
  have hl := hstrict hi
  by_cases hd : direct S.slope i = true
  · have : |sin (theta i)| < |cos (theta i)| := by
      simpa [phaseX,phaseY,xCol,yCol,hd,trig,theta] using hl
    exact iff_of_false ((direct_iff S i).mp hd) (not_lt_of_ge this.le)
  · have hsw : swapped S i := by
      by_contra h
      exact hd ((direct_iff S i).mpr h)
    have : |cos (theta i)| < |sin (theta i)| := by
      simpa [phaseX,phaseY,xCol,yCol,hd,trig,theta] using hl
    exact iff_of_true hsw this

noncomputable def kappa (p : ℕ → ℤ) (i : ℕ) : ℝ := (p i : ℝ) / 2 ^ 64

/-- All three endpoint pairs in the statement of Appendix B.3, along
with the sign convention of the code and the exact projection error. -/
structure Row (T : Table126) (P p : ℕ → ℤ) (S : Tables) (i : ℕ) : Prop where
  cosine : Interval 62 (T i 0) (cos (theta i)) (tw64 T i 0)
  sine : Interval 62 (T i 1) (sin (theta i)) (tw64 T i 1)
  selects : swapped S i ↔ |cos (theta i)| < |sin (theta i)|
  order : i ≠ 1 → |phaseY S.slope i| < |phaseX S.slope i|
  nonzero : 0 < |phaseX S.slope i|
  direction : slopeNum S.slope i = if swapped S i then S.slope (i ^^^ 1) else -S.slope i
  slope : Precise (phaseY S.slope i / phaseX S.slope i) (slopeNum S.slope i)
  bounded : |slopeB S.slope i| ≤ 1
  slope_error : |slopeB S.slope i - phaseY S.slope i / phaseX S.slope i| ≤ u/2
  residual : |phaseY S.slope i - slopeB S.slope i * phaseX S.slope i| ≤ u/2
  projection : Interval 32 (P i) (kappaHat S.slope i) (p i)
  orthogonal :
    (phaseX S.slope i - kappa p i)^2 + (phaseY S.slope i - slopeB S.slope i * kappa p i)^2 =
    (phaseY S.slope i - slopeB S.slope i * phaseX S.slope i)^2 / (1 + slopeB S.slope i ^ 2) +
      (1 + slopeB S.slope i ^ 2) * (kappaHat S.slope i - kappa p i)^2
  error : (phaseX S.slope i - kappa p i)^2 +
      (phaseY S.slope i - slopeB S.slope i * kappa p i)^2 ≤ 3*u^2/4
  magnitude : |kappa p i| ≤ |phaseX S.slope i| + u

theorem row {p : ℕ → ℤ} (ht : Cert.Twiddle.TwiddleClose T)
    (hp : ProjectionWitness P S.slope) (hw : p i = phase64 (P i))
    (hs : S.slope 1 = -2 ^ 64) (h₁ : 1 ≤ i) (h₂ : i < 512)
    (h : rowOk T P S.slope i = true) : Row T P p S i := by
  unfold rowOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc,hd⟩,he⟩,hr⟩,hb⟩ := h
  obtain ⟨hc₁, hc₂, hd₁, hd₂⟩ := ht i h₁ h₂
  obtain ⟨hsb, _, he₁, he₂⟩ := hp i h₁ h₂
  have hcos : Interval 62 (T i 0) (cos (theta i)) (tw64 T i 0) := by
    apply interval_of hc <;> rw [← pow_add]
    · exact hc₁
    · exact hc₂
  have hsin : Interval 62 (T i 1) (sin (theta i)) (tw64 T i 1) := by
    apply interval_of hd <;> rw [← pow_add]
    · exact hd₁
    · exact hd₂
  have hphase : Interval 32 (P i) (kappaHat S.slope i) (p i) := by
    rw [hw]
    apply interval_of he <;> rw [← pow_add]
    · exact he₁
    · exact he₂
  have hc' : |2 ^ 126 * cos (theta i) - (T i 0 : ℝ)| ≤ 1 := by
    unfold theta
    rw [abs_le]
    constructor <;> linarith only [hc₁,hc₂]
  have hd' : |2 ^ 126 * sin (theta i) - (T i 1 : ℝ)| ≤ 1 := by
    unfold theta
    rw [abs_le]
    constructor <;> linarith only [hd₁,hd₂]
  have hx : |2 ^ 126 * phaseX S.slope i - (T i (xCol S.slope i) : ℝ)| ≤ 1 := by
    unfold phaseX
    rcases xCol_cases S.slope i with h | h
    · rw [h]; exact hc'
    · rw [h]; exact hd'
  have hy' : |2 ^ 126 * phaseY S.slope i - (T i (yCol S.slope i) : ℝ)| ≤ 1 := by
    unfold phaseY
    rcases yCol_cases S.slope i with h | h
    · rw [h]; exact hc'
    · rw [h]; exact hd'
  obtain ⟨hx0,hpr⟩ := ratio_of hx hy' hr
  obtain ⟨haxis,hord⟩ := axis hs hb hx0 hpr
  have hx1 : |phaseX S.slope i| ≤ 1 := by
    unfold phaseX
    rcases xCol_cases S.slope i with h | h
    · rw [h]; exact abs_cos_le_one _
    · rw [h]; exact abs_sin_le_one _
  have herr : |phaseY S.slope i - slopeB S.slope i * phaseX S.slope i| ≤ u/2 := by
    have hb' : |slopeB S.slope i - phaseY S.slope i / phaseX S.slope i| ≤ u/2 :=
      hpr.error.le
    rw [abs_sub_comm, show slopeB S.slope i * phaseX S.slope i - phaseY S.slope i =
      (slopeB S.slope i - phaseY S.slope i / phaseX S.slope i) * phaseX S.slope i by
        rw [sub_mul, div_mul_cancel₀ _ (abs_pos.mp hx0)], abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx1).trans hb'
  have hbnd := projection_bound hsb herr hphase.value.error.le
  refine ⟨hcos,hsin,haxis,hord,hx0,?_,hpr,hsb,hpr.error.le,herr,hphase,
    identity _ _ _ _,hbnd.1,hbnd.2⟩
  simp only [slopeNum, direct_iff, ite_not]

end FalconQ64.Math.FullProjection
