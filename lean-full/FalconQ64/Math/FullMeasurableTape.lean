/-
For a random tape with a countable alphabet, a deterministic procedure
that reads finitely many coordinates at each tape has measurable
action fibers. The amount of reading may itself depend on the tape.
-/
import FalconQ64.Math.FullMeasurable

set_option autoImplicit false

namespace FalconQ64.Math.FullMeasurable

variable {α β : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- A finite determining prefix at each tape. No uniform read budget
and no probability law on tapes are assumed. -/
def FiniteRead (f : (ℕ → α) → β) : Prop :=
  ∀ r, ∃ m : ℕ, ∀ s, (∀ i < m, s i = r i) → f s = f r

theorem FiniteRead.fibers {f : (ℕ → α) → β} (h : FiniteRead f) : Fibers f := by
  intro b
  let cell (m : ℕ) (v : Fin m → α) := {r : ℕ → α | ∀ i : Fin m, r i = v i}
  have hc (m : ℕ) (v : Fin m → α) : MeasurableSet (cell m v) := by
    simp only [cell, Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => (measurableSet_singleton (v i)).preimage
      (measurable_pi_apply (i : ℕ)))
  have he : {r | f r = b} =
      ⋃ m : ℕ, ⋃ v : Fin m → α, cell m v ∩ {r : ℕ → α | ∀ t ∈ cell m v, f t = b} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hr
      obtain ⟨m, hm⟩ := h r
      exact ⟨m, fun i => r i, fun _ => rfl,
        fun t ht => (hm t fun i hi => ht ⟨i, hi⟩).trans hr⟩
    · rintro ⟨m, v, hr, hall⟩
      exact hall r hr
  rw [he]
  apply MeasurableSet.iUnion
  intro m
  apply MeasurableSet.iUnion
  intro v
  apply (hc m v).inter
  by_cases hp : ∀ t ∈ cell m v, f t = b <;> simp [hp]

end FalconQ64.Math.FullMeasurable
