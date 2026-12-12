import FalconQ64.Math.BoundedAdaptiveTree

namespace FalconQ64.Math.Adaptive

open FalconQ64.Spec.PathDist

/-- A common bound for every standardized draw gives a deterministic cap on the
sum of squared center errors along any complete supported path. -/
theorem path_W_bounded (k : Consts) (X : PrefixData) (a : ℕ → ℝ) (M : ℝ) (m : ℕ)
    (ha : ∀ i, 0 ≤ a i) (hA : ∑ i ∈ Finset.range m, a i ≤ k.A)
    (hW : ∀ p : List ℤ, p.length = m → Supported X.supp [] p → X.W p ≤ k.b + X.quad a p)
    (hres : ∀ h : List ℤ, h.length < m → Supported X.supp [] h →
      ∀ z ∈ X.S h, |X.x h z| ≤ M)
    (p : List ℤ) (hlen : p.length = m) (hsupp : Supported X.supp [] p) :
    X.W p ≤ k.boundedU M := by
  apply (hW p hlen hsupp).trans
  apply add_le_add_right
  calc
    X.quad a p ≤ ∑ i ∈ Finset.range m, a i * M ^ 2 := by
      simp only [PrefixData.quad, hlen]
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ha i)
      have hi' := Finset.mem_range.mp hi
      have hx := hres (p.take i) (by simp [List.length_take, hlen]; omega)
        (supported_take _ _ _ hsupp i) (p.getD i 0)
        (supported_getD _ p hsupp i (by omega))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    _ = (∑ i ∈ Finset.range m, a i) * M ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ k.A * M ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
    _ = M ^ 2 * k.A := mul_comm _ _

/-- Complete a supported prefix using a member of each remaining transition. -/
private theorem supported_completion (X : PrefixData) (m : ℕ)
    (hne : ∀ h : List ℤ, h.length < m → Supported X.supp [] h → (X.S h).Nonempty)
    (h : List ℤ) (hh : h.length ≤ m) (hs : Supported X.supp [] h) :
    ∃ p : List ℤ, p.take h.length = h ∧ p.length = m ∧ Supported X.supp [] p := by
  suffices ∀ extra : ℕ, h.length + extra ≤ m →
      ∃ p : List ℤ, p.take h.length = h ∧ p.length = h.length + extra ∧ Supported X.supp [] p by
    obtain ⟨p,hp,hl,hs'⟩ := this (m - h.length) (by omega)
    exact ⟨p,hp,by omega,hs'⟩
  intro extra
  induction extra with
  | zero =>
    intro _
    exact ⟨h,List.take_length,by simp,hs⟩
  | succ extra ih =>
    intro hlen
    obtain ⟨p,hp,hl,hs'⟩ := ih (by omega)
    obtain ⟨z,hz⟩ := hne p (by omega) hs'
    refine ⟨p++[z], ?_, by simp [hl, Nat.add_assoc], extend_mem X hs' hz⟩
    rw [List.take_append_of_le_length (by omega), hp]

/-- At every reachable prefix, its center displacement is a term of the
complete path's sum of squares. -/
theorem prefix_delta_bounded (k : Consts) (X : PrefixData) (a : ℕ → ℝ) (M : ℝ) (m : ℕ)
    (ha : ∀ i, 0 ≤ a i) (hA : ∑ i ∈ Finset.range m, a i ≤ k.A)
    (hW : ∀ p : List ℤ, p.length = m → Supported X.supp [] p → X.W p ≤ k.b + X.quad a p)
    (hres : ∀ h : List ℤ, h.length < m → Supported X.supp [] h →
      ∀ z ∈ X.S h, |X.x h z| ≤ M)
    (hne : ∀ h : List ℤ, h.length < m → Supported X.supp [] h → (X.S h).Nonempty)
    (h : List ℤ) (hh : h.length < m) (hs : Supported X.supp [] h) :
    |X.Δ h| ≤ Real.sqrt (k.boundedU M) := by
  obtain ⟨p,hp,hl,hps⟩ := supported_completion X m hne h hh.le hs
  have hsum : X.Δ (p.take h.length) ^ 2 ≤ X.W p :=
    Finset.single_le_sum (f := fun i => X.Δ (p.take i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
  rw [hp] at hsum
  exact Real.abs_le_sqrt (hsum.trans (path_W_bounded k X a M m ha hA hW hres p hl hps))

end FalconQ64.Math.Adaptive
