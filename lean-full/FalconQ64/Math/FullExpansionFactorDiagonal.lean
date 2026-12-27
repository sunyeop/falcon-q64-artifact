/-
Exact norm of the block diagonal and concrete local gains in the
normalization of Appendix D.3. The maximum is independent of the
number of blocks at a depth.
-/
import FalconQ64.Math.FullExpansionFactorTop

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Math.StoredTreeGain (effW)
open FalconQ64.Spec.Walk (storedMult)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)

noncomputable section

section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {s : I → ℝ} {t : J → ℝ} {R : Matrix I I ℝ} {L : Matrix J J ℝ} {a b : ℝ}

theorem Gain.op_le {A : Matrix I J ℝ} (h : Gain s t A a) (ha : 0 ≤ a) (hs : ∀ i, 0 < s i) :
    opNorm (rescale s t A) ≤ a := by
  rw [rescale_norm _ _ _ hs]
  exact h.le ha

theorem exact_diagonal (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : Gain s s R a) (hl : Gain t t L b) :
    let u := Sum.elim s t
    opNorm (rescale u u (fromBlocks R 0 0 L)) =
      max (opNorm (rescale s s R)) (opNorm (rescale t t L)) := by
  intro u
  have hu : ∀ i, 0 < u i := by rintro (i|i); exact hs i; exact ht i
  rw [rescale_norm _ _ _ hu, rescale_norm _ _ _ hs, rescale_norm _ _ _ ht]
  let A := fromBlocks R (0 : Matrix I J ℝ) 0 L
  have hm := (hr.nonneg ha).trans (le_max_left _ (norm t t L))
  have he (x : I → ℝ) (y : J → ℝ) :
      Sum.elim x y ᵥ* A = Sum.elim (x ᵥ* R) (y ᵥ* L) := by
    rw [vecMul_fromBlocks, vecMul_zero, vecMul_zero, add_zero, zero_add]
    rfl
  have h : Gain u u A (max (norm s s R) (norm t t L)) := by
    intro x
    obtain ⟨v, w, rfl⟩ : ∃ v w, Sum.elim v w = x :=
      ⟨x ∘ Sum.inl, x ∘ Sum.inr, by funext i; cases i <;> rfl⟩
    rw [he]
    exact diagonal_le (hr.nonneg ha) (hr.spectral ha hs) (hl.spectral hb ht) v w
  have h₁ (x : I → ℝ) : length u (Sum.elim x 0) = length s x := by
    apply (sq_eq_sq₀ (length_nonneg ..) (length_nonneg ..)).mp
    rw [show u = Sum.elim s t by rfl, length_blocks, length_zero]
    ring
  have h₂ (x : J → ℝ) : length u (Sum.elim 0 x) = length t x := by
    apply (sq_eq_sq₀ (length_nonneg ..) (length_nonneg ..)).mp
    rw [show u = Sum.elim s t by rfl, length_blocks, length_zero]
    ring
  apply le_antisymm (h.le hm)
  apply max_le
  · refine Gain.le ?_ (h.nonneg hm)
    intro x
    have hx := h.spectral hm hu (Sum.elim x 0)
    rwa [he, zero_vecMul, h₁, h₁] at hx
  · refine Gain.le ?_ (h.nonneg hm)
    intro x
    have hx := h.spectral hm hu (Sum.elim 0 x)
    rwa [he, zero_vecMul, h₂, h₂] at hx

end

variable {n L k d p : ℕ} {f g F G : Poly n}
    {S : Spec.Walk.Tables} {t : Spec.Storage.ExpandedKey}

theorem Estimate.leaf_zero (h : Estimate S t f g F G L) (hk : KeyCond n f g F G)
    (b : Bool) (hp : p < 2 ^ L) : subNorm S t f g F G b 0 L p = 0 := by
  have he := inner_step hk h.size h.nodes b (k := 0) (d := L) (by omega) hp
  have hm := he.2.2
  rw [step, ite_eq_left rfl] at hm
  exact le_antisymm hm he.1

theorem Estimate.local_op (h : Estimate S t f g F G L) (hk : KeyCond n f g F G)
    (b : Bool) (hkd : k + 1 + d = L) (hp : p < 2 ^ d) :
    let r := exactTree f g F G b k (d + 1) (2 * p + 1)
    let l := exactTree f g F G b k (d + 1) (2 * p)
    let E := correction k (effW (exactFamily f g F G) b k d p) -
        correction k (effW (storedMult S t) b k d p)
    opNorm (rescale (rounded f g b k (2 * p + 1)) (rounded f g b k (2 * p))
      (r.V * E * l.U)) ≤ Node.limit n (n / 2 ^ d) := by
  intro r l E
  rw [rounded, rounded, rescale_scaled _ _ _ (scaleFactor_pos hk.deg)]
  exact (Factor.inner_gain hk h.size h.nodes b hkd hp).op_le (limit_nonneg hk.deg _)
    (σ_pos hk h.size b (d := d + 1) (by omega) (by rw [pow_succ]; omega))

theorem Estimate.root_op_local (h : Estimate S t f g F G L) (hk : KeyCond n f g F G) :
    let r := exactTree f g F G true L 0 0
    let l := exactTree f g F G false L 0 0
    let E := correction L (rootExact f g F G) - M n L t
    opNorm (rescale (rounded f g true L 0) (rounded f g false L 0)
      (r.V * E * l.U)) ≤ Root.R n := by
  intro r l E
  rw [rounded, rounded, rescale_scaled _ _ _ (scaleFactor_pos hk.deg)]
  exact (root_gain hk h.size h.root).op_le (Root.R_nonneg hk.deg)
    (σ_pos hk h.size true (d := 0) rfl (by decide))

end
end FalconQ64.Math.FullExpansion.Factor
