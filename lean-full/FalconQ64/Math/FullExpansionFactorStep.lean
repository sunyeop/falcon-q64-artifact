/-
The recurrence on the operator norms of the actual expanded key.
The simultaneous induction proves finiteness of every norm before
we use the supremum of its action on nonzero vectors.
-/
import FalconQ64.Math.FullExpansionFactorRoot

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Spec.Walk (storedMult)
open FalconQ64.Math.StoredTreeGain

noncomputable section

variable {n L k d p : ℕ} {f g F G : Poly n}
  {S : Spec.Walk.Tables} {t : Spec.Storage.ExpandedKey}

def subD (S : Spec.Walk.Tables) (t : Spec.Storage.ExpandedKey) (f g F G : Poly n)
    (b : Bool) (k d p : ℕ) :=
  D (tree (exactFamily f g F G) b k d p) (tree (storedMult S t) b k d p)

def subNorm (S : Spec.Walk.Tables) (t : Spec.Storage.ExpandedKey) (f g F G : Poly n)
    (b : Bool) (k d p : ℕ) :=
  opNorm (rescale (σ f g b k p) (σ f g b k p) (subD S t f g F G b k d p))

def wholeD (S : Spec.Walk.Tables) (t : Spec.Storage.ExpandedKey) (f g F G : Poly n) (L : ℕ) :=
  D (ideal f g F G L) (stored S t n L)

def widths₀ (f g : Poly n) (L : ℕ) := widths (idealSigma f g) n L

def wholeNorm (S : Spec.Walk.Tables) (t : Spec.Storage.ExpandedKey) (f g F G : Poly n) (L : ℕ) :=
  opNorm (rescale (widths₀ f g L) (widths₀ f g L) (wholeD S t f g F G L))

section
variable {I : Type} [Fintype I] [DecidableEq I] {s : I → ℝ} {A : Matrix I I ℝ} {c : ℝ}

def Tight (s : I → ℝ) (A : Matrix I I ℝ) (c : ℝ) : Prop :=
  0 ≤ opNorm (rescale s s A) ∧ Gain s s A (opNorm (rescale s s A)) ∧ opNorm (rescale s s A) ≤ c

theorem Gain.tight (h : Gain s s A c) (hs : ∀ i, 0 < s i) (hc : 0 ≤ c) : Tight s A c := by
  rw [Tight, rescale_norm _ _ _ hs]
  exact ⟨h.nonneg hc, h.spectral hc hs, h.le hc⟩

end

def step (n : ℕ) (D : ℕ → ℕ → ℕ → ℝ) (k d p : ℕ) :=
  if k = 0 then 0 else
    max (D (k - 1) (d + 1) (2 * p + 1)) (D (k - 1) (d + 1) (2 * p)) +
      (1 + D (k - 1) (d + 1) (2 * p + 1)) * Node.limit n (n / 2 ^ d)

theorem inner_step (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (ha : Node.All S t f g F G) (b : Bool) (hkd : k + d = L) (hp : p < 2 ^ d) :
    Tight (σ f g b k p) (subD S t f g F G b k d p)
      (step n (subNorm S t f g F G b) k d p) := by
  have hs := σ_pos hk hn b hkd hp
  induction k generalizing d p with
  | zero =>
    refine Gain.tight ?_ hs (by simp [step])
    intro x
    simp [step, subD, tree]
  | succ k ih =>
    have hR : 2 * p + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
    have hL : 2 * p < 2 ^ (d + 1) := by rw [pow_succ]; omega
    obtain ⟨hr, gr, _⟩ := ih (d := d + 1) (p := 2 * p + 1) (by omega) hR
      (σ_pos hk hn b (by omega) hR)
    obtain ⟨hl, gl, _⟩ := ih (d := d + 1) (p := 2 * p) (by omega) hL
      (σ_pos hk hn b (by omega) hL)
    have hc := limit_nonneg hk.deg (n / 2 ^ d)
    have h := recurrence_gain hr hc gr gl (inner_gain hk hn ha b hkd hp)
    refine Gain.tight ?_ hs ?_
    · rw [σ, scales_node, subD, internal, internal, step, ite_eq_right (Nat.succ_ne_zero k)]
      exact h
    · rw [step, ite_eq_right (Nat.succ_ne_zero k)]
      exact add_nonneg (hr.trans (le_max_left ..)) (mul_nonneg (add_nonneg zero_le_one hr) hc)

theorem widths₀_pos (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1)) (i : Slots (L + 1)) :
    0 < widths₀ f g L i := by
  change Slots L ⊕ Slots L at i
  cases i with
  | inl i => exact σ_pos hk hn true (k := L) (d := 0) (p := 0) rfl (by decide) i
  | inr i => exact σ_pos hk hn false (k := L) (d := 0) (p := 0) rfl (by decide) i

theorem whole_step (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (ha : Node.All S t f g F G) (he : Root.Estimate t.roots f g F G) :
    Tight (widths₀ f g L) (wholeD S t f g F G L)
      (max (subNorm S t f g F G true L 0 0) (subNorm S t f g F G false L 0 0) +
        (1 + subNorm S t f g F G true L 0 0) * Root.R n) := by
  obtain ⟨hr, gr, _⟩ := inner_step hk hn ha true (k := L) (d := 0) (p := 0) rfl (by decide)
  obtain ⟨hl, gl, _⟩ := inner_step hk hn ha false (k := L) (d := 0) (p := 0) rfl (by decide)
  have hc := Root.R_nonneg hk.deg
  exact Gain.tight (recurrence_gain hr hc gr gl (root_gain hk hn he)) (widths₀_pos hk hn)
    (add_nonneg (hr.trans (le_max_left ..)) (mul_nonneg (add_nonneg zero_le_one hr) hc))

end
end FalconQ64.Math.FullExpansion.Factor
