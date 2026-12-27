/-
Finite row indices for the right-before-left order. The last butterfly
has two scalar leaves, so depth zero contains two visits.
-/
import FalconQ64.Math.FullExpansionFactorBound

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

def Slots : ℕ → Type
  | 0 => Fin 2
  | k + 1 => Slots k ⊕ Slots k

instance slotsFinite : (k : ℕ) → Fintype (Slots k)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | k + 1 =>
    letI := slotsFinite k
    inferInstanceAs (Fintype (Slots k ⊕ Slots k))

instance slotsDec : (k : ℕ) → DecidableEq (Slots k)
  | 0 => inferInstanceAs (DecidableEq (Fin 2))
  | k + 1 =>
    letI := slotsDec k
    inferInstanceAs (DecidableEq (Slots k ⊕ Slots k))

abbrev Row (k : ℕ) := Slots k → ℝ

def visit : (k : ℕ) → Slots k → ℕ
  | 0 => fun i : Fin 2 => i.val
  | k + 1 => Sum.elim (visit k) (fun i => 2 ^ (k + 1) + visit k i)

theorem visit_lt (k : ℕ) (i : Slots k) : visit k i < 2 ^ (k + 1) := by
  induction k with
  | zero => exact (show Fin 2 from i).isLt
  | succ k ih =>
    change Slots k ⊕ Slots k at i
    rw [pow_succ]
    cases i with
    | inl i => change visit k i < _; have := ih i; omega
    | inr i => change 2 ^ (k + 1) + visit k i < _; have := ih i; omega

theorem sum_visit (k : ℕ) (f : ℕ → ℝ) :
    (∑ i : Slots k, f (visit k i)) = ∑ i ∈ Finset.range (2 ^ (k + 1)), f i := by
  induction k generalizing f with
  | zero =>
    change (∑ i : Fin 2, f i) = _
    exact Fin.sum_univ_eq_sum_range f 2
  | succ k ih =>
    change (∑ i : Slots k ⊕ Slots k, f (Sum.elim (visit k)
      (fun j => 2 ^ (k + 1) + visit k j) i)) = _
    rw [Fintype.sum_sum_type, show (2 : ℕ) ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) by ring,
      Finset.sum_range_add]
    exact congrArg₂ (· + ·) (ih f) (ih fun j => f (2 ^ (k + 1) + j))

theorem card (k : ℕ) : Fintype.card (Slots k) = 2 ^ (k + 1) := by
  have h := sum_visit k (fun _ => 1)
  simp at h
  exact_mod_cast h

theorem visit_surjective (k j : ℕ) (hj : j < 2 ^ (k + 1)) : ∃ i : Slots k, visit k i = j := by
  induction k generalizing j with
  | zero => exact ⟨(⟨j, hj⟩ : Fin 2), rfl⟩
  | succ k ih =>
    rw [pow_succ] at hj
    by_cases h : j < 2 ^ (k + 1)
    · obtain ⟨i, hi⟩ := ih j h
      exact ⟨Sum.inl i, hi⟩
    obtain ⟨i, hi⟩ := ih (j - 2 ^ (k + 1)) (by omega)
    refine ⟨Sum.inr i, ?_⟩
    change 2 ^ (k + 1) + visit k i = j
    omega

theorem visit_injective (k : ℕ) : Function.Injective (visit k) := by
  induction k with
  | zero => exact fun i j h => Fin.ext h
  | succ k ih =>
    intro i j
    change Slots k ⊕ Slots k at i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact fun h => congrArg Sum.inl (ih h)
      | inr j =>
        change visit k i = 2 ^ (k + 1) + visit k j → _
        have := visit_lt k i
        omega
    | inr i =>
      cases j with
      | inl j =>
        change 2 ^ (k + 1) + visit k i = visit k j → _
        have := visit_lt k j
        omega
      | inr j =>
        change 2 ^ (k + 1) + visit k i = 2 ^ (k + 1) + visit k j → _
        exact fun h => congrArg Sum.inr (ih (Nat.add_left_cancel h))

end FalconQ64.Math.FullExpansion.Factor
