/-
Appendix A.7, signed Q32.32 range of the scalar intermediates. These
proofs apply before the final cutoff. They also cover transitory additions
inside the three-product complex multiply and incomplete sums of squares.
-/
import FalconQ64.Math.FullExpansionRange

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Q32
noncomputable section

open FalconQ64.Spec.KeyDomain

/-- Strict endpoints also allow negation of the signed value. -/
def Fits (x : ℝ) : Prop := |x| < 2 ^ 31

theorem Fits.word {w : ℤ} (hw : Fits ((w : ℝ) / 2 ^ 32)) :
    -(2 : ℤ) ^ 63 < w ∧ w < 2 ^ 63 := by
  unfold Fits at hw
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32), div_lt_iff₀ (by positivity),
    ← pow_add, abs_lt] at hw
  exact_mod_cast hw

def PairFits (x : ℂ) : Prop := Fits x.re ∧ Fits x.im

private theorem pair_fit {x : ℂ} (hx : ‖x‖ ≤ 1000000) : PairFits x :=
  ⟨lt_of_le_of_lt (Complex.abs_re_le_norm x) (by linarith),
   lt_of_le_of_lt (Complex.abs_im_le_norm x) (by linarith)⟩

private theorem down_bound {x y a : ℝ} (h : Down x y) (hx : |x| ≤ a) : |y| ≤ a + 1 := by
  have hu : u ≤ 1 := by norm_num [u]
  rw [abs_le] at hx ⊢
  constructor <;> linarith [h.1, h.2]

private theorem bounded_mul {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Includes the unscaled sums in the third product and the intermediate
subtraction in the imaginary component. -/
def ProductFits (v x : ℂ) : Prop :=
  Fits (v.re + v.im) ∧ Fits (x.re + x.im) ∧
  ∀ a b c, Down (v.re * x.re) a → Down (v.im * x.im) b →
    Down ((v.re + v.im) * (x.re + x.im)) c →
    Fits a ∧ Fits b ∧ Fits c ∧ Fits (a - b) ∧ Fits (c - a) ∧ Fits (c - a - b)

theorem product_fits {v x : ℂ} (hv : ‖v‖ ≤ 2) (hx : ‖x‖ ≤ 300000) :
    ProductFits v x := by
  have vr := (Complex.abs_re_le_norm v).trans hv
  have vi := (Complex.abs_im_le_norm v).trans hv
  have xr := (Complex.abs_re_le_norm x).trans hx
  have xi := (Complex.abs_im_le_norm x).trans hx
  have vs := (abs_add_le v.re v.im).trans (add_le_add vr vi)
  have xs := (abs_add_le x.re x.im).trans (add_le_add xr xi)
  refine ⟨lt_of_le_of_lt vs (by norm_num), lt_of_le_of_lt xs (by norm_num), ?_⟩
  intro a b c ha hb hc
  have ha' := abs_le.mp (down_bound ha (bounded_mul vr xr))
  have hb' := abs_le.mp (down_bound hb (bounded_mul vi xi))
  have hc' := abs_le.mp (down_bound hc (bounded_mul vs xs))
  unfold Fits
  simp only [abs_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

private theorem rounded_mul {v x z : ℂ} (hv : ‖v‖ ≤ 2) (hx : ‖x‖ ≤ 300000)
    (hz : Product v x z) : ‖z‖ ≤ 600001 := by
  have h1 := norm_sub_norm_le z (v * x)
  rw [norm_mul] at h1
  linarith [mul_le_mul hv hx (norm_nonneg _) (by norm_num), hz.error,
    show 3 * u ≤ 1 by norm_num [u]]

private theorem rounded_half {x y : ℂ} {a : ℝ} (hx : ‖x‖ ≤ a) (hy : Half x y) :
    ‖y‖ ≤ a / 2 + 1 := by
  have h1 := norm_sub_norm_le y (x / 2)
  rw [norm_div, Complex.norm_ofNat] at h1
  linarith [hy.error, show u ≤ 1 by norm_num [u]]

/-- Both placements of a rounded halving relative to the inverse
multiplication are covered. -/
structure ButterflyFits (v x y : ℂ) : Prop where
  twiddle : PairFits v
  first : PairFits x
  second : PairFits y
  sum : PairFits (x + y)
  diff : PairFits (x - y)
  half_sum : ∀ a, Half (x + y) a → PairFits a
  mul : ProductFits v y
  mul_diff : ProductFits v (x - y)
  forward : ∀ z, Product v y z → PairFits z ∧ PairFits (x + z) ∧ PairFits (x - z)
  mul_first : ∀ d, Product v (x - y) d → PairFits d ∧ ∀ z, Half d z → PairFits z
  half_first : ∀ d, Half (x - y) d → PairFits d ∧ ProductFits v d ∧
    ∀ z, Product v d z → PairFits z

theorem butterfly_fits {v w x y : ℂ} (hw : ‖w‖ = 1) (hv : ‖v - w‖ ≤ u)
    (hx : ‖x‖ ≤ 132251) (hy : ‖y‖ ≤ 132251) : ButterflyFits v x y := by
  have ht : ‖v‖ ≤ 2 := by linarith [norm_sub_norm_le v w, show u ≤ 1 by norm_num [u]]
  have hp : ‖x + y‖ ≤ 300000 := by linarith [norm_add_le x y]
  have hm : ‖x - y‖ ≤ 300000 := by linarith [norm_sub_le x y]
  refine ⟨pair_fit (by linarith), pair_fit (by linarith), pair_fit (by linarith),
    pair_fit (by linarith), pair_fit (by linarith), ?_, product_fits ht (by linarith),
    product_fits ht hm, ?_, ?_, ?_⟩
  · intro a ha
    exact pair_fit (by linarith [rounded_half hp ha])
  · intro z hz
    have h := rounded_mul ht (show ‖y‖ ≤ 300000 by linarith) hz
    exact ⟨pair_fit (by linarith), pair_fit (by linarith [norm_add_le x z]),
      pair_fit (by linarith [norm_sub_le x z])⟩
  · intro d hd
    have h := rounded_mul ht hm hd
    exact ⟨pair_fit (by linarith), fun z hz => pair_fit (by linarith [rounded_half h hz])⟩
  · intro d hd
    have h : ‖d‖ ≤ 300000 := by linarith [rounded_half hm hd]
    exact ⟨pair_fit (by linarith), product_fits ht h,
      fun z hz => pair_fit (by linarith [rounded_mul ht h hz])⟩

namespace Trace

variable {n : ℕ} {f g F G : Poly n} (t : Trace f g) (h : Initial f g F G)

include h in
/-- The estimate is uniform in the actual layout permutations and in
the location of the pair at each stage. -/
theorem butterfly_words {i : ℕ} (hi : i ≤ t.stages)
    (p q : Fin (n / 2) × Bool) {v w : ℂ} (hw : ‖w‖ = 1) (hv : ‖v - w‖ ≤ u) :
    ButterflyFits v (t.X i p) (t.X i q) ∧ ButterflyFits v (t.Y i p) (t.Y i q) := by
  have hf : length (t.X i) ≤ 132251 := by linarith [t.forward_prefix h i hi]
  have hg := (t.inverse_prefix h i hi).le
  exact ⟨butterfly_fits hw hv ((coord_le _ _).trans hf) ((coord_le _ _).trans hf),
    butterfly_fits hw hv ((coord_le _ _).trans hg) ((coord_le _ _).trans hg)⟩

/-- One unrounded real square, either coordinate of a pair. -/
theorem square_fits {x y : ℝ} (hx : x ^ 2 ≤ 33049000) (hy : Down (x ^ 2) y) :
    Fits y ∧ |y| ≤ 33049001 := by
  have h1 := down_bound hy (show |x ^ 2| ≤ 33049000 by rwa [abs_of_nonneg (sq_nonneg _)])
  exact ⟨lt_of_le_of_lt h1 (by norm_num), by linarith⟩

private theorem coord_sq {x : ℂ} (hx : ‖x‖ ^ 2 ≤ 33049000) :
    x.re ^ 2 ≤ 33049000 ∧ x.im ^ 2 ≤ 33049000 := by
  rw [Complex.sq_norm, Complex.normSq_apply] at hx
  constructor <;> nlinarith [sq_nonneg x.re, sq_nonneg x.im]

include h in
theorem denominator_words (j : Fin (n / 2)) :
    Fits (t.D j) ∧ Fits (1 / t.D j) ∧
      ∀ a b c d,
        Down ((t.X t.stages (j, true)).re ^ 2) a →
        Down ((t.X t.stages (j, true)).im ^ 2) b →
        Down ((t.X t.stages (j, false)).re ^ 2) c →
        Down ((t.X t.stages (j, false)).im ^ 2) d →
        Fits a ∧ Fits b ∧ Fits c ∧ Fits d ∧ Fits (a + b) ∧ Fits (c + d) ∧
          Fits (a + b + c) ∧ Fits (a + b + c + d) := by
  obtain ⟨h1, h2, h3⟩ := (t.safe_forward h).2 j
  have hp : 0 < t.D j := by linarith
  have hm : 0 ≤ 1 / t.D j := by positivity
  refine ⟨by unfold Fits; rw [abs_of_pos hp]; linarith,
    by unfold Fits; rw [abs_of_nonneg hm]; linarith, ?_⟩
  intro a b c d ha hb hc hd
  have hs (k : Bool) : ‖t.X t.stages (j, k)‖ ^ 2 ≤ 33049000 := by
    exact (pow_le_pow_left₀ (norm_nonneg _)
      ((coord_le _ _).trans (t.safe_forward h).1.le) 2).trans (by norm_num)
  obtain ⟨ha1, ha2⟩ := square_fits (coord_sq (hs true)).1 ha
  obtain ⟨hb1, hb2⟩ := square_fits (coord_sq (hs true)).2 hb
  obtain ⟨hc1, hc2⟩ := square_fits (coord_sq (hs false)).1 hc
  obtain ⟨hd1, hd2⟩ := square_fits (coord_sq (hs false)).2 hd
  rw [abs_le] at ha2 hb2 hc2 hd2
  refine ⟨ha1, hb1, hc1, hd1, ?_, ?_, ?_, ?_⟩ <;> unfold Fits <;>
    rw [abs_lt] <;> constructor <;> linarith

include h in
theorem reciprocal_words (j : Fin (n / 2)) (b : Bool) {R : ℝ}
    (hr : |R - 1 / t.D j| ≤ u / 2) :
    Fits R ∧ Fits (12289 * R) ∧ Fits (t.Y 0 (j, b)).re ∧ Fits (t.Y 0 (j, b)).im := by
  obtain ⟨hl, hh⟩ := t.reciprocal_range h hr
  have h1 := pair_fit (x := t.Y 0 (j, b))
    ((coord_le _ _).trans ((t.dual_length h).trans (by norm_num)))
  exact ⟨by unfold Fits; rw [abs_of_pos hl]; linarith,
    by unfold Fits; rw [abs_of_pos (by positivity)]; linarith, h1⟩

include h in
theorem partial_lower (I : Finset (Fin (n / 2) × Bool)) :
    -1 ≤ ∑ p ∈ I, t.S p := by
  have hm : (I.card : ℝ) ≤ 1024 := by
    have hc := Finset.card_le_univ I
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
    exact_mod_cast (show I.card ≤ 1024 by have := h.deg; omega)
  have hl : ∑ _ ∈ I, -(2 * u) ≤ ∑ p ∈ I, t.S p := by
    apply Finset.sum_le_sum
    intro p _
    linarith [(t.sum p).error.1, sq_nonneg ‖t.Y t.stages p‖]
  rw [Finset.sum_const, nsmul_eq_mul] at hl
  unfold u at hl
  linarith

include h in
/-- Also allow the accumulation to stop after either scalar coordinate
of an unfinished pair. The completed part can be any subset. -/
theorem accumulation_words (I : Finset (Fin (n / 2) × Bool)) (p : Fin (n / 2) × Bool) :
    Fits (∑ j ∈ I, t.S j) ∧
    ∀ a b, Down ((t.Y t.stages p).re ^ 2) a → Down ((t.Y t.stages p).im ^ 2) b →
      Fits a ∧ Fits b ∧ Fits (a + b) ∧ Fits ((∑ j ∈ I, t.S j) + a) ∧
      Fits ((∑ j ∈ I, t.S j) + b) ∧ Fits ((∑ j ∈ I, t.S j) + a + b) := by
  have h1 := t.partial_lower h I
  have h2 := t.partial_sum h I
  refine ⟨by unfold Fits; rw [abs_lt]; constructor <;> linarith, ?_⟩
  intro a b ha hb
  have hs := coord_sq ((pow_le_pow_left₀ (norm_nonneg _) (coord_le (t.Y t.stages) p) 2).trans
    (t.final_squares h).le)
  obtain ⟨ha1, ha2⟩ := square_fits hs.1 ha
  obtain ⟨hb1, hb2⟩ := square_fits hs.2 hb
  rw [abs_le] at ha2 hb2
  refine ⟨ha1, hb1, ?_, ?_, ?_, ?_⟩ <;> unfold Fits <;> rw [abs_lt] <;>
    constructor <;> linarith

end Trace

end
end FalconQ64.Math.FullExpansion.Q32
