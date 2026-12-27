/-
Uniform input laws, little-endian decoding and the two centers of a pair.
These lemmas are shared by the two Rust byte layouts. Their original
namespace preserves the API used by the shared-reserve proof.
-/
import FalconQ64.Spec.DirectGroup

set_option autoImplicit false

namespace FalconQ64.Math.DirectBlockDist

open FalconQ64.Spec FalconQ64.Spec.DirectGroup
open scoped ENNReal

/-! ### Uniform distributions on finite types -/

section Uniform

variable {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ]
  [Nonempty γ]

theorem uniformPMF_apply (a : α) : uniformPMF α a = ((Fintype.card α : ℝ≥0∞))⁻¹ := by
  simp only [uniformPMF, PMF.ofFintype_apply]

/-- An equivalence maps the uniform distribution to the uniform distribution. -/
theorem uniformPMF_map_equiv (e : α ≃ β) : (uniformPMF α).map e = uniformPMF β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [uniformPMF_apply, Fintype.card_congr e]
  · intro a ha
    have hb : b ≠ e a := fun h => ha (by rw [h, Equiv.symm_apply_apply])
    simp [hb]

/-- The uniform distribution on a product is the product of the uniform distributions. -/
theorem uniformPMF_prod :
    uniformPMF (α × β) = (uniformPMF α).bind fun a => (uniformPMF β).map (Prod.mk a) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a, PMF.map_apply, tsum_eq_single b]
  · simp only [ite_true, uniformPMF_apply, Fintype.card_prod, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  · intro b' hb'
    have : (a, b) ≠ (a, b') := fun h => hb' (Prod.mk.inj h).2.symm
    simp [this]
  · intro a' ha'
    rw [PMF.map_apply]
    have : ∀ b', (a, b) ≠ (a', b') := fun b' h => ha' (Prod.mk.inj h).1.symm
    simp [this]

theorem uniformPMF_map_fst : (uniformPMF (α × β)).map Prod.fst = uniformPMF α := by
  rw [uniformPMF_prod, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (uniformPMF α)]
  congr 1
  funext a
  rw [PMF.map_comp]
  exact PMF.map_const (uniformPMF β) a

/-- Resampling one component: if `(a, c) ↦ (g a c, r a)` is an involution, drawing `a`
uniformly and then replacing its component by a fresh uniform `c` gives the uniform distribution. -/
theorem uniformPMF_resample (g : α → γ → α) (r : α → γ) (h1 : ∀ a c, g (g a c) (r a) = a)
    (h2 : ∀ a c, r (g a c) = c) :
    ((uniformPMF α).bind fun a => (uniformPMF γ).map (g a)) = uniformPMF α := by
  let e : α × γ ≃ α × γ :=
    { toFun := fun p => (g p.1 p.2, r p.1)
      invFun := fun p => (g p.1 p.2, r p.1)
      left_inv := fun p => by simp [h1, h2]
      right_inv := fun p => by simp [h1, h2] }
  have key : ((uniformPMF α).bind fun a => (uniformPMF γ).map (g a)) =
      ((uniformPMF (α × γ)).map e).map Prod.fst := by
    rw [PMF.map_comp, uniformPMF_prod, PMF.map_bind]
    congr 1
    funext a
    rw [PMF.map_comp]
    rfl
  rw [key, uniformPMF_map_equiv, uniformPMF_map_fst]

end Uniform

theorem bind_map_comm {α β γ : Type} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a => q.map (f a)) = q.bind fun b => p.map fun a => f a b := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm _ _ _

/-! ### Little-endian decoding -/

theorem leValue_inj : ∀ l l' : List ℕ, l.length = l'.length → (∀ x ∈ l, x < 256) →
    (∀ x ∈ l', x < 256) → Storage.leValue l = Storage.leValue l' → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: xs, y :: ys, hl, hx, hy, he => by
    simp only [Storage.leValue] at he
    have h1 := hx x (by simp)
    have h2 := hy y (by simp)
    have hxy : x = y := by omega
    have hv : Storage.leValue xs = Storage.leValue ys := by omega
    rw [hxy, leValue_inj xs ys (by simpa using hl) (fun z hz => hx z (by simp [hz]))
      (fun z hz => hy z (by simp [hz])) hv]

/-! ### The two parameters of a pair -/

theorem drawParams_even (π : Policy) (prev : List ℤ) (t : ℕ) (hl : prev.length = 2 * t) :
    drawParams π prev = ((π prev).isigma, (π prev).c0) := by
  unfold drawParams
  rw [hl, show 2 * t % 2 = 0 by omega, Nat.sub_zero, ← hl, List.take_length]
  simp

theorem drawParams_odd (π : Policy) (prev : List ℤ) (z : ℤ) (t : ℕ) (hl : prev.length = 2 * t) :
    drawParams π (prev ++ [z]) = ((π prev).isigma, (π prev).c1) := by
  unfold drawParams
  have hl' : (prev ++ [z]).length = 2 * t + 1 := by simp [hl]
  rw [hl', show (2 * t + 1) % 2 = 1 by omega, show 2 * t + 1 - 1 = prev.length by omega,
    List.take_left]
  simp

end FalconQ64.Math.DirectBlockDist
