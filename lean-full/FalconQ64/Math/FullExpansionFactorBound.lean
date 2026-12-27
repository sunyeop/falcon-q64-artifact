/-
Appendix D.3. The direct-sum and off-diagonal estimates in the
Euclidean operator norm of the scaled row action.
-/
import FalconQ64.Math.FullExpansionFactorNorm

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
    {s : I → ℝ} {t : J → ℝ} {R : Matrix I I ℝ} {L : Matrix J J ℝ}
    {E : Matrix I J ℝ} {a b c : ℝ}

/-- The norm on a direct sum gives the maximum of the two gains as
an upper bound. No sum over all nodes of the same depth is needed. -/
theorem diagonal_le (ha : 0 ≤ a) (hr : Gain s s R a) (hl : Gain t t L b)
    (x : I → ℝ) (y : J → ℝ) :
    length (Sum.elim s t) (Sum.elim (x ᵥ* R) (y ᵥ* L)) ≤
      max a b * length (Sum.elim s t) (Sum.elim x y) := by
  have hm : 0 ≤ max a b := ha.trans (le_max_left _ _)
  apply le_of_sq_le_sq _ (mul_nonneg hm (length_nonneg ..))
  rw [length_blocks, mul_pow, length_blocks, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add
    (pow_le_pow_left₀ (length_nonneg ..) (hr.mono (le_max_left _ b) x) 2)
    (pow_le_pow_left₀ (length_nonneg ..) (hl.mono (le_max_right a _) y) 2)

/-- An arbitrary upper-right block contributes its gain, with no
extra dimension or norm-conversion factor. -/
theorem block_gain (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hr : Gain s s R a) (hl : Gain t t L b) (he : Gain s t E c) :
    Gain (Sum.elim s t) (Sum.elim s t) (fromBlocks R E 0 L) (max a b + c) := by
  intro z
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have hz : Sum.elim x y = z := by funext i; cases i <;> rfl
  let u : I ⊕ J → ℝ := Sum.elim (x ᵥ* R) (y ᵥ* L)
  let v : I ⊕ J → ℝ := Sum.elim 0 (x ᵥ* E)
  have huv : z ᵥ* fromBlocks R E 0 L = u + v := by
    rw [vecMul_fromBlocks, vecMul_zero, add_zero]
    funext i
    cases i <;> simp [u, v, x, y, add_comm]
  have hvl : length (Sum.elim s t) v = length t (x ᵥ* E) := by
    apply (sq_eq_sq₀ (length_nonneg ..) (length_nonneg ..)).mp
    unfold v
    rw [length_blocks, length_zero]
    ring
  rw [huv, add_mul, ← hz]
  refine (length_add _ _ _).trans (add_le_add (diagonal_le ha hr hl x y) ?_)
  rw [hvl]
  exact (he x).trans (mul_le_mul_of_nonneg_left (length_left _ _ x y) hc)

variable [DecidableEq I] [DecidableEq J]
  {r r' : UnitFactor I} {l l' : UnitFactor J} {C C' : Matrix I J ℝ}

/-- Change coordinates by the ideal right factor, as in D.2. -/
theorem local_gain (h : ∀ x : I → ℝ,
    length t ((x ᵥ* E) ᵥ* l.U) ≤ c * length s (x ᵥ* r.U)) :
    Gain s t (r.V * E * l.U) c := by
  intro x
  have he := h (x ᵥ* r.V)
  rw [vecMul_vecMul x r.V r.U, r.left, vecMul_one] at he
  rw [← vecMul_vecMul, ← vecMul_vecMul]
  exact he

theorem restored (hc : 0 ≤ c) (hr : Gain s s (D r r') a)
    (he : Gain s t (r.V * E * l.U) c) :
    Gain s t (r'.V * E * l.U) ((1 + a) * c) := by
  rw [upper_right r r' l E]
  intro x
  have h : length s (x ᵥ* (1 + D r r')) ≤ (1 + a) * length s x := by
    rw [vecMul_add, vecMul_one, add_mul, one_mul]
    exact (length_add _ _ _).trans (add_le_add le_rfl (hr x))
  rw [← vecMul_vecMul]
  exact (he _).trans ((mul_le_mul_of_nonneg_left h hc).trans_eq (by ring))

theorem recurrence_gain (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hr : Gain s s (D r r') a) (hl : Gain t t (D l l') b)
    (he : Gain s t (r.V * (C - C') * l.U) c) :
    Gain (Sum.elim s t) (Sum.elim s t) (D (node r l C) (node r' l' C'))
      (max a b + (1 + a) * c) := by
  rw [recurrence]
  exact block_gain ha (by positivity) hr hl (restored hc hr he)

/-- The numerical recurrence for the actual child operator norms. -/
theorem operator_recurrence (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : Gain s s (D r r') a) (hl : Gain t t (D l l') b)
    (he : Gain s t (r.V * (C - C') * l.U) c) :
    let sr := Sum.elim s t
    let dr := opNorm (rescale s s (D r r'))
    let dl := opNorm (rescale t t (D l l'))
    let w := opNorm (rescale s t (r.V * (C - C') * l.U))
    opNorm (rescale sr sr (D (node r l C) (node r' l' C'))) ≤
      max dr dl + (1 + dr) * w := by
  have hst : ∀ i, 0 < Sum.elim s t i := by rintro (i|i); exact hs i; exact ht i
  dsimp only
  rw [rescale_norm _ _ _ hst, rescale_norm _ _ _ hs, rescale_norm _ _ _ ht,
    rescale_norm _ _ _ hs]
  have hr0 := hr.nonneg ha
  have hl0 := hl.nonneg hb
  have he0 := he.nonneg hc
  exact (recurrence_gain hr0 he0 (hr.spectral ha hs) (hl.spectral hb ht)
    (he.spectral hc hs)).le (by positivity)

end
end FalconQ64.Math.FullExpansion.Factor
