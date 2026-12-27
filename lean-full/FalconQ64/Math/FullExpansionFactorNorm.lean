/-
Appendix D.2. The weighted Euclidean operator norm and its literal
diagonal-matrix expression. Suprema are only used with a proved finite
upper bound. Division by a zero input norm contributes zero.
-/
import FalconQ64.Math.FullExpansionFactorMatrix
import FalconQ64.Math.Sensitivity

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def length (s x : I → ℝ) : ℝ := Real.sqrt (∑ i, (x i / s i) ^ 2)

theorem length_nonneg (s x : I → ℝ) : 0 ≤ length s x := Real.sqrt_nonneg _

theorem length_sq (s x : I → ℝ) : length s x ^ 2 = ∑ i, (x i / s i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[simp] theorem length_zero (s : I → ℝ) : length s 0 = 0 := by simp [length]

theorem length_add (s x y : I → ℝ) : length s (x + y) ≤ length s x + length s y := by
  have h := Sensitivity.mink Finset.univ (fun _ : I => (1 : ℝ)) (fun i => x i / s i)
    (fun i => y i / s i) (fun _ _ => zero_le_one)
  simpa only [length, Pi.add_apply, add_div, mul_one] using h

theorem length_blocks (s : I → ℝ) (t : J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    length (Sum.elim s t) (Sum.elim x y) ^ 2 = length s x ^ 2 + length t y ^ 2 := by
  simp [length_sq, Fintype.sum_sum_type]

theorem length_left (s : I → ℝ) (t : J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    length s x ≤ length (Sum.elim s t) (Sum.elim x y) := by
  apply le_of_sq_le_sq _ (length_nonneg ..)
  rw [length_blocks]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem length_pos {s x : I → ℝ} (hs : ∀ i, 0 < s i) (hx : x ≠ 0) : 0 < length s x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h : x i / s i ≠ 0 := div_ne_zero hi (hs i).ne'
  apply Real.sqrt_pos.mpr
  exact (sq_pos_of_ne_zero h).trans_le (Finset.single_le_sum
    (f := fun j => (x j / s j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

def Gain (s : I → ℝ) (t : J → ℝ) (A : Matrix I J ℝ) (c : ℝ) : Prop :=
  ∀ x, length t (x ᵥ* A) ≤ c * length s x

def norm (s : I → ℝ) (t : J → ℝ) (A : Matrix I J ℝ) : ℝ :=
  sSup (Set.range fun x => length t (x ᵥ* A) / length s x)

variable {s : I → ℝ} {t : J → ℝ} {A : Matrix I J ℝ} {c d : ℝ}

theorem Gain.mono (h : Gain s t A c) (hc : c ≤ d) : Gain s t A d :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hc (length_nonneg _ _))

theorem Gain.ratio (h : Gain s t A c) (hc : 0 ≤ c) (x : I → ℝ) :
    length t (x ᵥ* A) / length s x ≤ c := by
  rcases (length_nonneg s x).eq_or_lt with he | he
  · rw [← he, div_zero]
    exact hc
  · exact (div_le_iff₀ he).mpr (h x)

theorem Gain.le (h : Gain s t A c) (hc : 0 ≤ c) : norm s t A ≤ c := by
  apply csSup_le (Set.range_nonempty _)
  rintro y ⟨x, rfl⟩
  exact h.ratio hc x

theorem Gain.lower (h : Gain s t A c) (hc : 0 ≤ c) (x : I → ℝ) :
    length t (x ᵥ* A) / length s x ≤ norm s t A := by
  apply le_csSup _ (Set.mem_range_self x)
  exact ⟨c, by rintro y ⟨z, rfl⟩; exact h.ratio hc z⟩

theorem Gain.nonneg (h : Gain s t A c) (hc : 0 ≤ c) : 0 ≤ norm s t A :=
  (div_nonneg (length_nonneg _ _) (length_nonneg _ _)).trans (h.lower hc 0)

theorem Gain.spectral (h : Gain s t A c) (hc : 0 ≤ c) (hs : ∀ i, 0 < s i) :
    Gain s t A (norm s t A) := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · exact (div_le_iff₀ (length_pos hs hx)).mp (h.lower hc x)

variable [DecidableEq I] [DecidableEq J]

def rescale (s : I → ℝ) (t : J → ℝ) (A : Matrix I J ℝ) :=
  Matrix.diagonal s * A * Matrix.diagonal (fun j => (t j)⁻¹)

/-- The usual Euclidean norm, with no diagonal weighting. -/
def opNorm (A : Matrix I J ℝ) := norm (fun _ => 1) (fun _ => 1) A

theorem rescale_norm (s : I → ℝ) (t : J → ℝ) (A : Matrix I J ℝ) (hs : ∀ i, 0 < s i) :
    opNorm (rescale s t A) = norm s t A := by
  unfold opNorm norm
  congr 1
  have h (x : I → ℝ) :
      length (fun _ => 1) (x ᵥ* rescale s t A) / length (fun _ => 1) x =
      length t ((x ᵥ* Matrix.diagonal s) ᵥ* A) / length s (x ᵥ* Matrix.diagonal s) := by
    rw [rescale, ← vecMul_vecMul, ← vecMul_vecMul]
    congr 1
    · simp [length, Matrix.vecMul_diagonal, div_eq_mul_inv]
    · unfold length
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.vecMul_diagonal, div_one, mul_div_cancel_right₀ _ (hs i).ne']
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x ᵥ* Matrix.diagonal s, (h x).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => x i / s i, ?_⟩
    have he : (fun i => x i / s i) ᵥ* Matrix.diagonal s = x := by
      funext i
      rw [Matrix.vecMul_diagonal, div_mul_cancel₀ _ (hs i).ne']
    dsimp only
    rw [h, he]

end

/-! The Euclidean Gram identity in Appendix D.5. The columnwise
Cauchy–Schwarz bound first ensures that each supremum is finite.
The exact norm and the sharper bound below use only row energies. -/

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem unit_gain_finite (t : J → ℝ) (A : Matrix I J ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ Gain (fun _ => 1) t A b := by
  let B := ∑ j, ∑ i, (A i j / t j) ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (length_nonneg ..))
  rw [length_sq, mul_pow, Real.sq_sqrt hB, length_sq, mul_comm B]
  unfold B
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simp only [Matrix.vecMul, dotProduct, Finset.sum_div, mul_div_assoc, div_one]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun i => A i j / t j)

theorem unit_gain_norm (t : J → ℝ) (A : Matrix I J ℝ) :
    0 ≤ norm (fun _ => 1) t A ∧ Gain (fun _ => 1) t A (norm (fun _ => 1) t A) := by
  obtain ⟨b, hb, h⟩ := unit_gain_finite t A
  exact ⟨h.nonneg hb, h.spectral hb (fun _ => zero_lt_one)⟩

theorem length_one_sq (x : I → ℝ) :
    length (fun _ => 1) x ^ 2 = x ⬝ᵥ x := by
  rw [length_sq]
  simp only [dotProduct, sq, div_one]

theorem dot_le_length (x y : I → ℝ) :
    x ⬝ᵥ y ≤ length (fun _ => 1) x * length (fun _ => 1) y := by
  apply le_of_sq_le_sq _ (mul_nonneg (length_nonneg ..) (length_nonneg ..))
  simp only [mul_pow, length_sq, div_one, dotProduct]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

variable [DecidableEq J]

/-- Gram matrix of the rows of A with column widths t at scale c.
For a triangular factor this is definitionally the matrix in D.2. -/
def weightedGram (A : Matrix I J ℝ) (t : J → ℝ) (c : ℝ) :=
  A * Matrix.diagonal (fun j => (c / t j) ^ 2) * Aᵀ

theorem weightedGram_pair (A : Matrix I J ℝ) (t : J → ℝ) (c : ℝ) (x y : I → ℝ) :
    (x ᵥ* weightedGram A t c) ⬝ᵥ y =
      c ^ 2 * ∑ j, ((x ᵥ* A) j / t j) * ((y ᵥ* A) j / t j) := by
  rw [weightedGram, ← vecMul_vecMul, dotProduct_vecMul_transpose, ← vecMul_vecMul,
    Finset.mul_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.vecMul_diagonal]
  simp only [div_eq_mul_inv]
  ring

theorem weightedGram_energy (A : Matrix I J ℝ) (t : J → ℝ) (c : ℝ) (x : I → ℝ) :
    (x ᵥ* weightedGram A t c) ⬝ᵥ x = c ^ 2 * length t (x ᵥ* A) ^ 2 := by
  rw [weightedGram_pair, length_sq]
  simp only [sq]

theorem weightedGram_cauchy (A : Matrix I J ℝ) (t : J → ℝ) (c : ℝ) (x y : I → ℝ) :
    let G := weightedGram A t c
    ((x ᵥ* G) ⬝ᵥ y) ^ 2 ≤ ((x ᵥ* G) ⬝ᵥ x) * ((y ᵥ* G) ⬝ᵥ y) := by
  dsimp only
  rw [weightedGram_energy, weightedGram_energy, weightedGram_pair, length_sq, length_sq, mul_pow]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => (x ᵥ* A) j / t j) (fun j => (y ᵥ* A) j / t j)) (sq_nonneg _)).trans_eq ?_
  ring

/-- A uniform bound on the quadratic form controls the induced operator
norm. Test the bilinear form on x and xΓ, with the zero row handled
before cancellation. -/
theorem weightedGram_op_le (A : Matrix I J ℝ) (t : J → ℝ) (c : ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ x, (x ᵥ* weightedGram A t c) ⬝ᵥ x ≤ B * length (fun _ => 1) x ^ 2) :
    opNorm (weightedGram A t c) ≤ B := by
  refine Gain.le ?_ hb
  intro x
  let G := weightedGram A t c
  let y := x ᵥ* G
  change length (fun _ => 1) y ≤ B * length (fun _ => 1) x
  by_cases hy : y = 0
  · rw [hy, length_zero]
    exact mul_nonneg hb (length_nonneg ..)
  have hp : 0 < length (fun _ => 1) y := length_pos (fun _ => zero_lt_one) hy
  have hpos : 0 ≤ (y ᵥ* G) ⬝ᵥ y := by
    rw [show G = weightedGram A t c from rfl, weightedGram_energy]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hb (length_nonneg ..)) hp.le)
  rw [← sq, length_one_sq]
  refine (weightedGram_cauchy A t c x y).trans ?_
  refine (mul_le_mul (h x) (h y) hpos (mul_nonneg hb (sq_nonneg _))).trans_eq ?_
  ring

/-- D.5, with the same operator norm as in the perturbation proof.
The inequality in one direction uses the Gram quadratic form, and
the other follows by testing the Gram operator on each input row. -/
theorem weightedGram_norm_sq [DecidableEq I] (A : Matrix I J ℝ) (t : J → ℝ)
    {c : ℝ} (hc : 0 < c) :
    opNorm (rescale (fun _ => 1) t A) ^ 2 = opNorm (weightedGram A t c) / c ^ 2 := by
  rw [rescale_norm _ _ _ (fun _ => zero_lt_one)]
  obtain ⟨ha, hA⟩ := unit_gain_norm t A
  let G := weightedGram A t c
  have hg : 0 ≤ opNorm G := (unit_gain_norm (fun _ => 1) G).1
  have hG : Gain (fun _ => 1) (fun _ => 1) G (opNorm G) := (unit_gain_norm _ G).2
  have hp := pow_pos hc 2
  apply le_antisymm
  · have hn := div_nonneg hg hp.le
    apply (Real.le_sqrt ha hn).mp
    refine Gain.le ?_ (Real.sqrt_nonneg _)
    intro x
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (length_nonneg ..))
    rw [mul_pow, Real.sq_sqrt hn, div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm _ (c ^ 2),
      ← weightedGram_energy]
    refine (dot_le_length (x ᵥ* G) x).trans ?_
    exact (mul_le_mul_of_nonneg_right (hG x) (length_nonneg ..)).trans_eq (by ring)
  · rw [div_le_iff₀ hp, mul_comm _ (c ^ 2)]
    refine weightedGram_op_le A t c (mul_nonneg hp.le (sq_nonneg _)) ?_
    intro x
    rw [weightedGram_energy, mul_assoc, ← mul_pow (norm (fun _ => 1) t A)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (length_nonneg ..) (hA x) 2) hp.le

end
end FalconQ64.Math.FullExpansion.Factor
