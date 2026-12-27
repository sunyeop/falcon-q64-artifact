/-
A profile is indexed from the leaves.  Concatenation is used only for
heights up to k, and the parent run itself supplies height k+1.
-/
import FalconQ64.Math.FullExpansionLevelPair

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

noncomputable section

variable {n k j : ℕ} {r s : Profile} {a : Norms}

theorem count_succ (hj : j ≤ k) : count (k+1) j = count k j * Real.sqrt 2 := by
  unfold count
  rw [show k+1-j = (k-j)+1 by omega, pow_succ, Real.sqrt_mul (by positivity)]

theorem count_self (k : ℕ) : count k k = 1 := by simp [count]

def branch (k : ℕ) (a : Norms) (r s : Profile) : Profile :=
  fun j => if j ≤ k then join (r j) (s j) else a

theorem branch_top : branch k a r s (k+1) = a := by simp [branch]

theorem branch_child (hj : j ≤ k) : branch k a r s j = join (r j) (s j) :=
  by simp only [branch, hj, ↓reduceIte]

theorem Law.single (hp : Positive a) (hl : Leaf n 1 a) : Law n 0 1 (fun _ => a) :=
  ⟨fun _ _ => hp, by rw [count_self, one_mul]; exact hl, fun _ h => by omega⟩

theorem Law.branch (hr : Law n k 1 r) (hs : Law n k 1 s) (hp : Positive a)
    (ht : Step n k 1 a (join (r k) (s k))) :
    Law n (k+1) 1 (Level.branch k a r s) := by
  have hc := hr.combine zero_le_one zero_le_one hs
  rw [pair_one] at hc
  constructor
  · intro j hj
    by_cases h : j ≤ k
    · rw [branch_child h]
      exact hc.pos j h
    · rw [show j = k+1 by omega, branch_top]
      exact hp
  · rw [branch_child (Nat.zero_le _), mul_one, count_succ (Nat.zero_le _)]
    exact hc.leaf
  · intro j hj
    by_cases h : j < k
    · rw [branch_child h, branch_child h.le, mul_one, count_succ h]
      exact hc.step j h
    · rw [show j = k by omega, branch_top, branch_child le_rfl, count_self, mul_one]
      exact ht

theorem Law.energy {h : ℝ} (ha : Law n k h r) (hj : j ≤ k) :
    (r k).E = (r j).E := by
  suffices ∀ i ≤ k, (r i).E = (r 0).E from (this k le_rfl).trans (this j hj).symm
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih => exact (ha.step i hi).E.trans (ih (by omega))

end

end FalconQ64.Math.FullExpansion.Level
