/-
Appendix B.3.  Strict integer interval tests on the existing Q126 and Q96
enclosures.  The checks concern the actual target words.  Open half-word
margins also exclude ties at either end of every enclosing interval.
-/
import FalconQ64.Cert.Projection

set_option autoImplicit false

namespace FalconQ64.Cert.FullProjection

open FalconQ64.Spec.Spectrum
open FalconQ64.Cert.Projection

noncomputable def u : ℝ := 1 / 2 ^ 64
noncomputable def nearest (x : ℝ) : ℤ := ⌊2 ^ 64 * x + 1 / 2⌋

/-- Strict half-unit distance and the specified upward tie convention. -/
structure Precise (x : ℝ) (w : ℤ) : Prop where
  word : nearest x = w
  error : |(w : ℝ) / 2 ^ 64 - x| < u / 2

theorem precise_of {x : ℝ} {w : ℤ} (h : |2 ^ 64 * x - w| < 1 / 2) : Precise x w := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  refine ⟨Int.floor_eq_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  · rw [abs_lt, u]
    constructor <;> linarith

/-- `d` is the number of fractional bits beyond Q64. -/
noncomputable def point (d : ℕ) (l : ℤ) : ℝ := (l : ℝ) / (2 ^ 64 * 2 ^ d)

structure Interval (d : ℕ) (l : ℤ) (x : ℝ) (w : ℤ) : Prop where
  contains : point d l ≤ x ∧ x ≤ point d (l+1)
  lower : Precise (point d l) w
  upper : Precise (point d (l+1)) w
  value : Precise x w

def cellOk (d : ℕ) (l w : ℤ) : Bool :=
  decide (2 * (|l - w * 2 ^ d| + 1) < 2 ^ d)

private theorem in_cell {d : ℕ} {l w : ℤ} (h : cellOk d l w = true)
    {x : ℝ} (hl : (l : ℝ) ≤ 2 ^ 64 * 2 ^ d * x)
    (hh : 2 ^ 64 * 2 ^ d * x ≤ (l : ℝ) + 1) : Precise x w := by
  have h' : 2 * (|(l : ℝ) - (w : ℝ) * 2 ^ d| + 1) < 2 ^ d := by
    unfold cellOk at h
    exact_mod_cast (of_decide_eq_true h)
  have hb := abs_le.mp (le_refl |(l : ℝ) - (w : ℝ) * 2 ^ d|)
  apply precise_of
  rw [abs_lt]
  have hd : (0 : ℝ) < 2 ^ d := by positivity
  constructor
  · rw [← mul_lt_mul_iff_of_pos_right hd]
    linarith only [h', hb.1, hl]
  · rw [← mul_lt_mul_iff_of_pos_right hd]
    linarith only [h', hb.2, hh]

theorem interval_of {d : ℕ} {l w : ℤ} (h : cellOk d l w = true)
    {x : ℝ} (hl : (l : ℝ) ≤ 2 ^ 64 * 2 ^ d * x)
    (hh : 2 ^ 64 * 2 ^ d * x ≤ (l : ℝ) + 1) : Interval d l x w := by
  have hpt (m : ℤ) : 2 ^ 64 * 2 ^ d * point d m = m := by
    unfold point
    field_simp
  refine ⟨?_, in_cell h ?_ ?_, in_cell h ?_ ?_, in_cell h hl hh⟩
  · unfold point
    rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_comm x,
      Int.cast_add, Int.cast_one]
    exact ⟨hl, hh⟩
  · exact (hpt l).ge
  · rw [hpt]; linarith
  · rw [hpt, Int.cast_add, Int.cast_one]; linarith
  · rw [hpt, Int.cast_add, Int.cast_one]

/-- Check the half-unit margin on the slope itself by cross multiplication.
The two input intervals have width one on the Q126 grid. -/
def ratioOk (X Y B : ℤ) : Bool :=
  decide (2 * (|2 ^ 64 * Y - X * B| + 2 ^ 64 + |B|) + 1 < |X|)

theorem ratio_of {x y : ℝ} {X Y B : ℤ}
    (hx : |2 ^ 126 * x - X| ≤ 1) (hy : |2 ^ 126 * y - Y| ≤ 1)
    (h : ratioOk X Y B = true) : 0 < |x| ∧ Precise (y/x) B := by
  have h' : 2 * (|2 ^ 64 * (Y : ℝ) - (X : ℝ) * B| + 2 ^ 64 + |(B : ℝ)|) + 1 < |(X : ℝ)| := by
    unfold ratioOk at h
    exact_mod_cast (of_decide_eq_true h)
  have herr : |2 ^ 126 * (2 ^ 64 * y - x * B)| ≤
      |2 ^ 64 * (Y : ℝ) - (X : ℝ) * B| + 2 ^ 64 + |(B : ℝ)| := by
    have ex : |(2 ^ 126 * x - X) * B| ≤ |(B : ℝ)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hx
    have ey : |2 ^ 64 * (2 ^ 126 * y - Y)| ≤ 2 ^ 64 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 64)]
      exact mul_le_of_le_one_right (by positivity) hy
    rw [show 2 ^ 126 * (2 ^ 64 * y - x * B) =
      (2 ^ 64 * (Y : ℝ) - (X : ℝ) * B + 2 ^ 64 * (2 ^ 126 * y - Y)) -
       (2 ^ 126 * x - X) * B by ring]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ey)) ex)
  have hX : |(X : ℝ)| ≤ 2 ^ 126 * |x| + 1 := by
    have h₁ := abs_sub_abs_le_abs_sub (X : ℝ) (2 ^ 126 * x)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 126),
      abs_sub_comm (X : ℝ)] at h₁
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 126)] at herr
  have hstep : 2 * |2 ^ 64 * y - x * B| < |x| := by
    linarith only [herr, h', hX]
  have hx0 : 0 < |x| := by linarith only [hstep, abs_nonneg (2 ^ 64 * y - x * B)]
  refine ⟨hx0, precise_of ?_⟩
  rw [← mul_div_assoc, div_sub' (abs_pos.mp hx0), abs_div, div_lt_iff₀ hx0]
  rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by norm_num), mul_comm _ (2 : ℝ)]
  exact hstep

/-- Extra checks supplementing the witnesses of `Cert.Twiddle` and
`Cert.Projection`, with no new transcendental approximations. -/
def rowOk (T : Table126) (P S : ℕ → ℤ) (i : ℕ) : Bool :=
  cellOk 62 (T i 0) (tw64 T i 0) &&
  cellOk 62 (T i 1) (tw64 T i 1) &&
  cellOk 32 (P i) (phase64 (P i)) &&
  ratioOk (T i (xCol S i)) (T i (yCol S i)) (slopeNum S i) &&
  decide (i = 1 ∨ |slopeNum S i| < 2 ^ 64)

/-- Same sine-word selectors and signs as the split and merge of a parent
with `4*k` real coordinates. The formula also covers `k = 1`. -/
def rotation (sine : ℕ → ℕ) (k j : ℕ) : ℤ × ℤ :=
  let r := (j - j % 2) / 2
  let c : ℤ := sine (2 * k - 1 - r)
  let s : ℤ := sine (k + r)
  if j % 2 = 0 then (c, s) else (-s, c)

def rotationOk (T : Table126) (sine : ℕ → ℕ) (i : ℕ) : Bool :=
  let k := 2 ^ Nat.log2 i
  decide (rotation sine k (i - k) = (tw64 T i 0, tw64 T i 1))

end FalconQ64.Cert.FullProjection
