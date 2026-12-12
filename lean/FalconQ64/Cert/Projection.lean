/-
Certificate of the public projection
words `PROJECTION` (point_table.rs, Q96 floors) and of the online slope words (`signing/slopes.bin`,
96-bit little-endian, Q64 units) against the true projection.

Paper: `primitive.tex` §`app:expansion-constants` ("Public rotation and projection constants"):
slot `i` uses the angle θ_i of the rotation table; the slope `b` approximates `tan θ` on the direct
axis and `cot θ` on the swapped axis, `|b| ≤ 1`, half-unit error; `(x, y)` is the unit phase in the
selected order; the projection coefficient `κ̂ = (x + b y)/(1 + b²)` is rounded to Q64; `|κ̂ − x| ≤
|y − b x|/2 ≤ u/4`; the rounded coefficient has magnitude below one, with its additional error `u/2`.
Rust: `preparation/point_table.rs::PROJECTION`, `preparation/strict_tree.rs::q64_projections`
(`PHASE[j] = (PROJECTION[j] + 2^31) >> 32`), `signing/fixed.rs::{slope_word, correct}` (axis choice
`|slope| ≤ 2^64` direct, otherwise the partner word `j ^ 1`).
Python check (all 511 slots at 400 bits): `|y − b x| ≤ 0.4903 u`,
`|κ̂ − x| ≤ 0.1896 u`, `PROJECTION = ⌊2^96 κ̂⌋`, `|PHASE − 2^64 x| ≤ 0.6247`, `|PHASE| ≤ 2^64(1 − 2^-17.70)`,
closest `2^96 κ̂` is `2^-8.10` from an integer, far above the `2^-40.6` width of the witness intervals.

Design: the angles and the sine witness are those of `Cert/Twiddle.lean` (no new transcendental data).
For each slot, `x` and `y` are enclosed on the 2^144 grid (`trigLo`, `trigHi`), the slope is the
exact rational `B / 2^64`, and two integer interval checks decide (a) `|y − b x| ≤ 0.491 u`
(sharper than the paper's `u/2`, so that `|P/2^96 − κ| ≤ u/4` survives the `2^-96` floor), and (b) the Q96 floor of `κ̂ = 2^64 (2^64 x + B y)/(2^128 + B²)`. The tables are arguments;
the concrete kernel run over the extracted `PROJECTION` and `SLOPE` arrays is part of the code
refinement (walk the two lists once; no random access into the 6144-byte literal).

`projRowsOk_append` splits the concrete run into
chunks (`projRowsOk_of_chunks`: eight chunks give the full check), each a `decide +kernel` run
on the refinement's table definitions over the extracted `PROJECTION`/`SLOPE`.
-/
import FalconQ64.Cert.Twiddle

namespace FalconQ64.Cert.Projection

open FalconQ64.Spec.Spectrum FalconQ64.Cert.Twiddle Real

/-- Direct axis: the slope word of slot `i` satisfies `|S i| ≤ 2^64`. -/
def direct (S : ℕ → ℤ) (i : ℕ) : Bool := decide (-2 ^ 64 ≤ S i) && decide (S i ≤ 2 ^ 64)

/-- `2^64 b`: the negated own slope on the direct axis, the partner slope `S (i ^^^ 1)` otherwise. -/
def slopeNum (S : ℕ → ℤ) (i : ℕ) : ℤ := if direct S i then -S i else S (i ^^^ 1)

/-- Column of `x` in the rotation table: cos on the direct axis, sin on the swapped axis. -/
def xCol (S : ℕ → ℤ) (i : ℕ) : ℕ := if direct S i then 0 else 1

/-- Column of `y`. -/
def yCol (S : ℕ → ℤ) (i : ℕ) : ℕ := if direct S i then 1 else 0

/-- True coordinate (cos or sin of θ_i). -/
noncomputable def trig (i c : ℕ) : ℝ :=
  if c = 0 then Real.cos (π * twiddleNum i / 1024) else Real.sin (π * twiddleNum i / 1024)

/-- `x` and `y` of the unit phase in the selected order. -/
noncomputable def phaseX (S : ℕ → ℤ) (i : ℕ) : ℝ := trig i (xCol S i)
noncomputable def phaseY (S : ℕ → ℤ) (i : ℕ) : ℝ := trig i (yCol S i)

/-- The slope `b`. -/
noncomputable def slopeB (S : ℕ → ℤ) (i : ℕ) : ℝ := (slopeNum S i : ℝ) / 2 ^ 64

/-- The exact projection coefficient `κ̂ = (x + b y)/(1 + b²)`. -/
noncomputable def kappaHat (S : ℕ → ℤ) (i : ℕ) : ℝ :=
  (phaseX S i + slopeB S i * phaseY S i) / (1 + slopeB S i ^ 2)

/-- The true projection constant of slot `i`: the selected coordinate of
the unit phase, i.e. the cosine of the public angle `θ_i` on the direct axis and of `π/2 − θ_i` on the
swapped axis. -/
noncomputable def kappaTrue (S : ℕ → ℤ) (i : ℕ) : ℝ := phaseX S i

/-- Intermediate facts the checker establishes (sine witness + exact slope). -/
def ProjectionWitness (P S : ℕ → ℤ) : Prop :=
  ∀ i, 1 ≤ i → i < 512 →
    |slopeB S i| ≤ 1 ∧
    |phaseY S i - slopeB S i * phaseX S i| ≤ 491 / 1000 * (1 / 2 ^ 64) ∧
    (P i : ℝ) ≤ 2 ^ 96 * kappaHat S i ∧ 2 ^ 96 * kappaHat S i ≤ (P i : ℝ) + 1

/-- The projection statement: `|P i / 2^96 − κ_i| ≤ u/4` and `|κ_i| ≤ 1`.
From the witness: `|κ̂ − x| = |b| |y − b x|/(1 + b²) ≤ 0.2455 u` and `|P/2^96 − κ̂| ≤ 2^-96`. -/
def ProjectionClose (P S : ℕ → ℤ) : Prop :=
  ∀ i, 1 ≤ i → i < 512 →
    |(P i : ℝ) / 2 ^ 96 - kappaTrue S i| ≤ 1 / 4 * (1 / 2 ^ 64) ∧ |kappaTrue S i| ≤ 1

/-- `PHASE[i] = (PROJECTION[i] + 2^31) >> 32` (`strict_tree.rs::q64_projections`). -/
def phase64 (w : ℤ) : ℤ := (w + 2 ^ 31) / 2 ^ 32

/-! ### Integer checker on the sine witness -/

/-- Enclosure of `2^144 · trig i c`. -/
def trigLo (i c : ℕ) : ℤ :=
  let ref := entryRef (twiddleNum i) c
  if ref.1 then -(sineHi ref.2 : ℤ) else (sineLo ref.2 : ℤ)

def trigHi (i c : ℕ) : ℤ :=
  let ref := entryRef (twiddleNum i) c
  if ref.1 then -(sineLo ref.2 : ℤ) else (sineHi ref.2 : ℤ)

/-- Row check: `|B| ≤ 2^64`, `|2^64 Y − B X| ≤ 2^143` and the Q96 floor, on the box
`X ∈ [xl, xh]`, `Y ∈ [yl, yh]` (`X = 2^144 x`, `Y = 2^144 y`). -/
def projRowOk (P S : ℕ → ℤ) (i : ℕ) : Bool :=
  let B := slopeNum S i
  let xl := trigLo i (xCol S i)
  let xh := trigHi i (xCol S i)
  let yl := trigLo i (yCol S i)
  let yh := trigHi i (yCol S i)
  let D := 2 ^ 128 + B ^ 2
  decide (0 < twiddleNum i) && decide (twiddleNum i < 1024) &&
  decide (-2 ^ 64 ≤ B) && decide (B ≤ 2 ^ 64) &&
  decide (-(491 * 2 ^ 144) ≤ 1000 * (2 ^ 64 * yl - max (B * xl) (B * xh))) &&
  decide (1000 * (2 ^ 64 * yh - min (B * xl) (B * xh)) ≤ 491 * 2 ^ 144) &&
  decide (P i * D ≤ 2 ^ 16 * (2 ^ 64 * xl + min (B * yl) (B * yh))) &&
  decide (2 ^ 16 * (2 ^ 64 * xh + max (B * yl) (B * yh)) ≤ (P i + 1) * D)

def projRowsOk (P S : ℕ → ℤ) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, count + 1 => projRowOk P S start && projRowsOk P S (start + 1) count

/-! ### Soundness -/

theorem projRowsOk_get (P S : ℕ → ℤ) (start count k : ℕ) (h : projRowsOk P S start count = true)
    (hk : k < count) : projRowOk P S (start + k) = true := by
  induction count generalizing start k with
  | zero => omega
  | succ c ih =>
    simp only [projRowsOk, Bool.and_eq_true] at h
    rcases k with _ | k
    · rw [Nat.add_zero]; exact h.1
    · have := ih (start + 1) k h.2 (by omega)
      rwa [show start + 1 + k = start + (k + 1) by omega] at this

/-- Chunking: `projRowsOk P S a (b + c)` splits at `a + b` (for the concrete kernel run). -/
theorem projRowsOk_append (P S : ℕ → ℤ) (a b c : ℕ) :
    projRowsOk P S a (b + c) = (projRowsOk P S a b && projRowsOk P S (a + b) c) := by
  induction b generalizing a with
  | zero => simp [projRowsOk]
  | succ b ih =>
    rw [show b + 1 + c = (b + c) + 1 by omega]
    simp only [projRowsOk]
    rw [ih (a + 1), show a + 1 + b = a + (b + 1) by omega, Bool.and_assoc]

/-- The concrete run in eight `decide +kernel` chunks (64 rows each, the last 63) gives the full check. -/
theorem projRowsOk_of_chunks (P S : ℕ → ℤ) (h0 : projRowsOk P S 1 64 = true)
    (h1 : projRowsOk P S 65 64 = true) (h2 : projRowsOk P S 129 64 = true)
    (h3 : projRowsOk P S 193 64 = true) (h4 : projRowsOk P S 257 64 = true)
    (h5 : projRowsOk P S 321 64 = true) (h6 : projRowsOk P S 385 64 = true)
    (h7 : projRowsOk P S 449 63 = true) : projRowsOk P S 1 511 = true := by
  rw [show (511 : ℕ) = 64 + 447 from rfl, projRowsOk_append, h0, Bool.true_and,
    show (1 + 64 : ℕ) = 65 from rfl, show (447 : ℕ) = 64 + 383 from rfl, projRowsOk_append, h1, Bool.true_and,
    show (65 + 64 : ℕ) = 129 from rfl, show (383 : ℕ) = 64 + 319 from rfl, projRowsOk_append, h2, Bool.true_and,
    show (129 + 64 : ℕ) = 193 from rfl, show (319 : ℕ) = 64 + 255 from rfl, projRowsOk_append, h3, Bool.true_and,
    show (193 + 64 : ℕ) = 257 from rfl, show (255 : ℕ) = 64 + 191 from rfl, projRowsOk_append, h4, Bool.true_and,
    show (257 + 64 : ℕ) = 321 from rfl, show (191 : ℕ) = 64 + 127 from rfl, projRowsOk_append, h5, Bool.true_and,
    show (321 + 64 : ℕ) = 385 from rfl, show (127 : ℕ) = 64 + 63 from rfl, projRowsOk_append, h6, Bool.true_and,
    show (385 + 64 : ℕ) = 449 from rfl, h7]

theorem trig_enclosure (i c : ℕ) (hc : c = 0 ∨ c = 1) (h0 : 0 < twiddleNum i) (h1 : twiddleNum i < 1024) :
    (trigLo i c : ℝ) ≤ 2 ^ 144 * trig i c ∧ 2 ^ 144 * trig i c ≤ (trigHi i c : ℝ) := by
  have key : trig i c = (if (entryRef (twiddleNum i) c).1 then -1 else 1) *
      Real.sin (π * ((entryRef (twiddleNum i) c).2 : ℕ) / 1024) := by
    rcases hc with rfl | rfl
    · simp only [trig, if_pos rfl]; exact cos_entry _ h0 h1
    · simp only [trig, one_ne_zero, if_false]; exact sin_entry _ h0 h1
  obtain ⟨lo, hi⟩ := sine_enclosure (entryRef (twiddleNum i) c).2 (entryRef_le _ c h1)
  unfold trigLo trigHi
  rw [key]
  generalize (entryRef (twiddleNum i) c) = ref at lo hi ⊢
  obtain ⟨neg, r⟩ := ref
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Int.cast_natCast]
    exact ⟨lo, hi⟩
  · simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast]
    constructor <;> linarith

theorem xCol_cases (S : ℕ → ℤ) (i : ℕ) : xCol S i = 0 ∨ xCol S i = 1 := by
  unfold xCol; split <;> simp

theorem yCol_cases (S : ℕ → ℤ) (i : ℕ) : yCol S i = 0 ∨ yCol S i = 1 := by
  unfold yCol; split <;> simp

theorem mul_between (B xl xh X : ℝ) (h1 : xl ≤ X) (h2 : X ≤ xh) :
    min (B * xl) (B * xh) ≤ B * X ∧ B * X ≤ max (B * xl) (B * xh) := by
  rcases le_total 0 B with hB | hB
  · have a := mul_le_mul_of_nonneg_left h1 hB
    have b := mul_le_mul_of_nonneg_left h2 hB
    exact ⟨le_trans (min_le_left _ _) a, le_trans b (le_max_right _ _)⟩
  · have a := mul_le_mul_of_nonpos_left h1 hB
    have b := mul_le_mul_of_nonpos_left h2 hB
    exact ⟨le_trans (min_le_right _ _) b, le_trans a (le_max_left _ _)⟩

/-- Soundness of the checker (uses `Cert.Twiddle.sine_enclosure`). -/
theorem projCheck_sound (P S : ℕ → ℤ) (h : projRowsOk P S 1 511 = true) : ProjectionWitness P S := by
  intro i h1 h2
  have hr := projRowsOk_get P S 1 511 (i - 1) h (by omega)
  rw [show 1 + (i - 1) = i by omega] at hr
  unfold projRowOk at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨hm0, hm1⟩, hB1⟩, hB2⟩, hY1⟩, hY2⟩, hK1⟩, hK2⟩ := hr
  obtain ⟨xlo, xhi⟩ := trig_enclosure i (xCol S i) (xCol_cases S i) hm0 hm1
  obtain ⟨ylo, yhi⟩ := trig_enclosure i (yCol S i) (yCol_cases S i) hm0 hm1
  have eX : trig i (xCol S i) = phaseX S i := rfl
  have eY : trig i (yCol S i) = phaseY S i := rfl
  rw [eX] at xlo xhi
  rw [eY] at ylo yhi
  set B := slopeNum S i
  set X := 2 ^ 144 * phaseX S i
  set Y := 2 ^ 144 * phaseY S i
  have hb : slopeB S i = (B : ℝ) / 2 ^ 64 := rfl
  have hB1' : (-2 ^ 64 : ℝ) ≤ B := by exact_mod_cast hB1
  have hB2' : (B : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hB2
  obtain ⟨bx1, bx2⟩ := mul_between (B : ℝ) _ _ X xlo xhi
  obtain ⟨by1, by2⟩ := mul_between (B : ℝ) _ _ Y ylo yhi
  have hY1' : -(491 * (2 : ℝ) ^ 144) ≤ 1000 * (2 ^ 64 * (trigLo i (yCol S i) : ℝ) -
      max ((B : ℝ) * trigLo i (xCol S i)) ((B : ℝ) * trigHi i (xCol S i))) := by exact_mod_cast hY1
  have hY2' : 1000 * (2 ^ 64 * (trigHi i (yCol S i) : ℝ) -
      min ((B : ℝ) * trigLo i (xCol S i)) ((B : ℝ) * trigHi i (xCol S i))) ≤ 491 * (2 : ℝ) ^ 144 := by
    exact_mod_cast hY2
  have hK1' : (P i : ℝ) * (2 ^ 128 + (B : ℝ) ^ 2) ≤ 2 ^ 16 * (2 ^ 64 * (trigLo i (xCol S i) : ℝ) +
      min ((B : ℝ) * trigLo i (yCol S i)) ((B : ℝ) * trigHi i (yCol S i))) := by exact_mod_cast hK1
  have hK2' : 2 ^ 16 * (2 ^ 64 * (trigHi i (xCol S i) : ℝ) +
      max ((B : ℝ) * trigLo i (yCol S i)) ((B : ℝ) * trigHi i (yCol S i))) ≤
      ((P i : ℝ) + 1) * (2 ^ 128 + (B : ℝ) ^ 2) := by exact_mod_cast hK2
  have hD : (0 : ℝ) < 2 ^ 128 + (B : ℝ) ^ 2 := by positivity
  have hk : 2 ^ 96 * kappaHat S i = 2 ^ 16 * (2 ^ 64 * X + (B : ℝ) * Y) / (2 ^ 128 + (B : ℝ) ^ 2) := by
    unfold kappaHat; rw [hb]; simp only [X, Y]; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_one (by positivity), abs_le]
    exact ⟨hB1', hB2'⟩
  · have e : phaseY S i - slopeB S i * phaseX S i = (2 ^ 64 * Y - (B : ℝ) * X) / 2 ^ 208 := by
      rw [hb]; simp only [X, Y]; field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 208), div_le_iff₀ (by positivity), abs_le]
    constructor <;> nlinarith
  · rw [hk, le_div_iff₀ hD]; nlinarith
  · rw [hk, div_le_iff₀ hD]; nlinarith

/-- The witness gives the projection statement `ProjectionClose`. -/
theorem projection_close (P S : ℕ → ℤ) (h : ProjectionWitness P S) : ProjectionClose P S := by
  intro i h1 h2
  obtain ⟨hb, hy, hp1, hp2⟩ := h i h1 h2
  set b := slopeB S i
  set x := phaseX S i
  set y := phaseY S i
  have hb2 : 0 < 1 + b ^ 2 := by positivity
  have hab : |b| / (1 + b ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ hb2]; nlinarith [sq_nonneg (|b| - 1), sq_abs b]
  have e : kappaHat S i - x = b * (y - b * x) / (1 + b ^ 2) := by
    unfold kappaHat; field_simp; ring
  have h1' : |kappaHat S i - x| ≤ 1 / 2 * (491 / 1000 * (1 / 2 ^ 64)) := by
    rw [e, abs_div, abs_mul, abs_of_pos hb2, mul_div_right_comm]
    exact mul_le_mul hab hy (abs_nonneg _) (by norm_num)
  have h2' : |(P i : ℝ) / 2 ^ 96 - kappaHat S i| ≤ 1 / 2 ^ 96 := by
    have e : (P i : ℝ) / 2 ^ 96 - kappaHat S i = ((P i : ℝ) - 2 ^ 96 * kappaHat S i) / 2 ^ 96 := by
      rw [sub_div, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ 96 ≠ 0)]
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 96),
      div_le_div_iff_of_pos_right (by positivity), abs_le]
    constructor <;> linarith
  constructor
  · have := abs_sub_le ((P i : ℝ) / 2 ^ 96) (kappaHat S i) x
    unfold kappaTrue
    have : (1 : ℝ) / 2 ^ 96 + 1 / 2 * (491 / 1000 * (1 / 2 ^ 64)) ≤ 1 / 4 * (1 / 2 ^ 64) := by norm_num
    linarith
  · unfold kappaTrue phaseX trig
    split_ifs
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _

theorem phase64_err (w : ℤ) : |(phase64 w : ℝ) - (w : ℝ) / 2 ^ 32| ≤ 1 / 2 := by
  have hM : (0 : ℤ) < 2 ^ 32 := by positivity
  have e := Int.emod_add_mul_ediv (w + 2 ^ 31) (2 ^ 32)
  have r0 := Int.emod_nonneg (w + 2 ^ 31) hM.ne'
  have r1 := Int.emod_lt_of_pos (w + 2 ^ 31) hM
  unfold phase64
  set t := (w + 2 ^ 31) / 2 ^ 32
  set r := (w + 2 ^ 31) % 2 ^ 32
  have e' : (r : ℝ) + 2 ^ 32 * t = w + 2 ^ 31 := by exact_mod_cast e
  have r0' : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have r1' : (r : ℝ) < 2 ^ 32 := by exact_mod_cast r1
  have key : (t : ℝ) - (w : ℝ) / 2 ^ 32 = (2 ^ 31 - r) / 2 ^ 32 := by
    rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]; linarith
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32), div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith

/-- `|PHASE[i]/2^64 − x_i| ≤ u/4 + u/2` (paper: `|κ̂ − x| ≤ |y − bx|/2 ≤ u/4`, then one rounding). -/
theorem phase_close (P S : ℕ → ℤ) (h : ProjectionWitness P S) (i : ℕ) (h1 : 1 ≤ i) (h2 : i < 512) :
    |(phase64 (P i) : ℝ) / 2 ^ 64 - phaseX S i| ≤ 1 / 2 ^ 66 + 1 / 2 ^ 65 := by
  have hc := (projection_close P S h i h1 h2).1
  unfold kappaTrue at hc
  have hr := phase64_err (P i)
  have e : (phase64 (P i) : ℝ) / 2 ^ 64 - (P i : ℝ) / 2 ^ 96 = ((phase64 (P i) : ℝ) - (P i : ℝ) / 2 ^ 32) / 2 ^ 64 := by
    field_simp
  have hr' : |(phase64 (P i) : ℝ) / 2 ^ 64 - (P i : ℝ) / 2 ^ 96| ≤ 1 / 2 ^ 65 := by
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
    calc _ ≤ 1 / 2 := hr
      _ = _ := by norm_num
  have := abs_sub_le ((phase64 (P i) : ℝ) / 2 ^ 64) ((P i : ℝ) / 2 ^ 96) (phaseX S i)
  have : (1 : ℝ) / 4 * (1 / 2 ^ 64) = 1 / 2 ^ 66 := by norm_num
  linarith

end FalconQ64.Cert.Projection
