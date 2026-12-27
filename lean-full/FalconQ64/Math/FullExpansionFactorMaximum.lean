/-
All subtrees, including the two polynomial leaves and the full
triangular factor, occur in the finite maximum d_* of Appendix D.3.
The cost of a level is charged only once on any path.
-/
import FalconQ64.Math.FullExpansionFactorStep
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open FalconQ64.Spec.KeyDomain (Poly KeyCond)

noncomputable section

variable {n L k d p : ℕ} {f g F G : Poly n}
  {S : Spec.Walk.Tables} {t : Spec.Storage.ExpandedKey}

/-- The root is none, and a node strictly below it is described by
the polynomial, its depth and its position within that depth. -/
abbrev Index (L : ℕ) := Option (Bool × (Σ d : Fin (L + 1), Fin (2 ^ d.val)))

def value (S : Spec.Walk.Tables) (t : Spec.Storage.ExpandedKey) (f g F G : Poly n) (L : ℕ) :
    Index L → ℝ
  | none => wholeNorm S t f g F G L
  | some (b, ⟨d, p⟩) => subNorm S t f g F G b (L - d.val) d.val p.val

def dStar (S : Spec.Walk.Tables) (t : Spec.Storage.ExpandedKey) (f g F G : Poly n) (L : ℕ) :=
  Finset.univ.sup' Finset.univ_nonempty (value S t f g F G L)

theorem attained (S : Spec.Walk.Tables) (t : Spec.Storage.ExpandedKey) (f g F G : Poly n) (L : ℕ) :
    ∃ i, dStar S t f g F G L = value S t f g F G L i := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (value S t f g F G L)
  exact ⟨i, h⟩

theorem whole_le : wholeNorm S t f g F G L ≤ dStar S t f g F G L :=
  Finset.le_sup' (value S t f g F G L) (Finset.mem_univ none)

theorem sub_le (b : Bool) (hkd : k + d = L) (hp : p < 2 ^ d) :
    subNorm S t f g F G b k d p ≤ dStar S t f g F G L := by
  rw [show k = L - d by omega]
  exact Finset.le_sup' (value S t f g F G L)
    (Finset.mem_univ (some (b, ⟨⟨d, by omega⟩, ⟨p, hp⟩⟩)))

theorem nonneg (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (ha : Node.All S t f g F G) (he : Root.Estimate t.roots f g F G) :
    0 ≤ dStar S t f g F G L :=
  (whole_step hk hn ha he).1.trans whole_le

def remaining (n d : ℕ) :=
  Root.B n - ∑ j ∈ Finset.range d, Node.limit n (n / 2 ^ j)

theorem remaining_zero (n : ℕ) : remaining n 0 = Root.B n := by simp [remaining]

theorem remaining_leaf (hd : n = 512 ∨ n = 1024) (hn : n = 2 ^ (L + 1)) :
    remaining n L = 0 := by
  have hL : Spec.Walk.leafLevel n = L := by
    unfold Spec.Walk.leafLevel
    rw [hn, Nat.log2_two_pow]
    omega
  rw [remaining, ← hL, Node.level_sum hd, sub_self]

theorem remaining_step (n d : ℕ) :
    remaining n d = remaining n (d + 1) + Node.limit n (n / 2 ^ d) := by
  unfold remaining
  rw [Finset.sum_range_succ]
  ring

theorem remaining_le (hd : n = 512 ∨ n = 1024) (d : ℕ) : remaining n d ≤ Root.R n + Root.B n := by
  exact (sub_le_self _ (Finset.sum_nonneg fun i _ => limit_nonneg hd (n / 2 ^ i))).trans
    (le_add_of_nonneg_left (Root.R_nonneg hd))

theorem path (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (ha : Node.All S t f g F G) (b : Bool) (hkd : k + d = L) (hp : p < 2 ^ d) :
    subNorm S t f g F G b k d p ≤ (1 + dStar S t f g F G L) * remaining n d := by
  induction k generalizing d p with
  | zero =>
    have h := (inner_step hk hn ha b hkd hp).2.2
    rw [step, ite_eq_left rfl] at h
    have hz : remaining n d = 0 := by rw [show d = L by omega, remaining_leaf hk.deg hn]
    rw [hz, mul_zero]
    exact h
  | succ k ih =>
    have hkd' : k + (d + 1) = L := by omega
    have hR : 2 * p + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
    have hL : 2 * p < 2 ^ (d + 1) := by rw [pow_succ]; omega
    have h := (inner_step hk hn ha b hkd hp).2.2
    rw [step, ite_eq_right (Nat.succ_ne_zero k)] at h
    rw [remaining_step n d, mul_add]
    refine h.trans (add_le_add (max_le (ih hkd' hR) (ih hkd' hL)) ?_)
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (sub_le b hkd' hR))
      (limit_nonneg hk.deg _)

theorem full_path (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (ha : Node.All S t f g F G) (he : Root.Estimate t.roots f g F G) :
    wholeNorm S t f g F G L ≤ (1 + dStar S t f g F G L) * (Root.R n + Root.B n) := by
  have hh := (whole_step hk hn ha he).2.2
  have h (b : Bool) := path hk hn ha b (k := L) (d := 0) (p := 0) rfl (by decide)
  rw [add_comm (Root.R n), mul_add, ← remaining_zero]
  refine hh.trans (add_le_add (max_le (h true) (h false)) ?_)
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (sub_le true (k := L) (d := 0) (p := 0) rfl (by decide)))
    (Root.R_nonneg hk.deg)

/-- The maximum obeys the scalar inequality used in Root.perturbation,
derived here from the matrices rather than postulated. -/
theorem maximum_step (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (ha : Node.All S t f g F G) (he : Root.Estimate t.roots f g F G) :
    dStar S t f g F G L ≤ (1 + dStar S t f g F G L) * (Root.R n + Root.B n) := by
  apply Finset.sup'_le
  rintro (_ | ⟨b, ⟨d, p⟩⟩) _
  · exact full_path hk hn ha he
  · have h := path hk hn ha b (k := L - d.val) (d := d.val) (p := p.val) (by omega) p.isLt
    exact h.trans (mul_le_mul_of_nonneg_left (remaining_le hk.deg d.val)
      (add_nonneg zero_le_one (nonneg hk hn ha he)))

def κ (n : ℕ) := Root.P n * Spectrum.u / (1 - Root.P n * Spectrum.u)

theorem κ_nonneg (n : ℕ) : 0 ≤ κ n := by
  unfold κ Root.P
  split <;> norm_num [Spectrum.u]

theorem maximum_le (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (ha : Node.All S t f g F G) (he : Root.Estimate t.roots f g F G) :
    dStar S t f g F G L ≤ κ n :=
  Root.perturbation hk.deg (nonneg hk hn ha he) (maximum_step hk hn ha he)

theorem inner_ideal (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (ha : Node.All S t f g F G) (he : Root.Estimate t.roots f g F G)
    (b : Bool) (hkd : k + d = L) (hp : p < 2 ^ d) :
    Gain (σ f g b k p) (σ f g b k p) (subD S t f g F G b k d p) (κ n) :=
  (inner_step hk hn ha b hkd hp).2.1.mono ((sub_le b hkd hp).trans (maximum_le hk hn ha he))

theorem whole_ideal (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (ha : Node.All S t f g F G) (he : Root.Estimate t.roots f g F G) :
    Gain (widths₀ f g L) (widths₀ f g L) (wholeD S t f g F G L) (κ n) :=
  (whole_step hk hn ha he).2.1.mono (whole_le.trans (maximum_le hk hn ha he))

end
end FalconQ64.Math.FullExpansion.Factor
