/-
Consequences of on-close. The forward and inverse changes of
factor have the common gain allowance used for the shifts and
the root product in Appendix D.5–6.
-/
import FalconQ64.Math.FullExpansionFactorCompare

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Math.StoredTreeGain
open FalconQ64.Spec.KeyDomain (Poly)

noncomputable section

def gainCap : ℝ := 1 + 1 / 2 ^ 40

theorem gainCap_pos : 0 < gainCap := by norm_num [gainCap]

theorem gain_margin (n : ℕ) :
    0 < 1 - ξ n ∧ ratio / (1 - ξ n) < gainCap ∧ ratio * (1 + ξ n) < gainCap := by
  unfold gainCap ξ κ Root.P
  split <;> norm_num [Spectrum.u, ratio]

section
variable {I J : Type} [Fintype I] [Fintype J] {s t : I → ℝ} {v : J → ℝ}
    {n : ℕ} {c : ℝ}

theorem length_sub (s x y : I → ℝ) : length s (x - y) ≤ length s x + length s y := by
  have h : length s (-y) = length s y := by simp [length, neg_div]
  rw [sub_eq_add_neg, ← h]
  exact length_add ..

variable [DecidableEq I] {a b : UnitFactor I}

/-- Transfer an output bound on xU to the stored xŨ. -/
theorem forward (h : Gain t t (D a b) (ξ n)) (hc : ∀ i, Near (s i) (t i)) (x : I → ℝ) :
    length t (x ᵥ* b.U) ≤ gainCap * length s (x ᵥ* a.U) := by
  obtain ⟨hm, hg, _⟩ := gain_margin n
  have hx := h (x ᵥ* b.U)
  rw [displacement] at hx
  have ht := length_sub t (x ᵥ* a.U) (x ᵥ* a.U - x ᵥ* b.U)
  rw [sub_sub_cancel] at ht
  have hst := length_le (fun i => (hc i).1) (fun i => (hc i).2.1) (fun i => (hc i).2.2.1)
    (x ᵥ* a.U)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg.le (length_nonneg s (x ᵥ* a.U)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith only [ht, hx, hst]

/-- Transfer an input bound on the ideal inverse to the stored
inverse. This direction uses 1 + xi instead of 1 / (1 - xi). -/
theorem inverse (h : Gain t t (D a b) (ξ n)) (hc : ∀ i, Near (s i) (t i)) (x : I → ℝ) :
    length s (x ᵥ* (1 + D a b)) ≤ gainCap * length t x := by
  have hg := (gain_margin n).2.2
  have hst := length_le (fun i => (hc i).2.1) (fun i => (hc i).1) (fun i => (hc i).2.2.2)
  refine (hst _).trans ?_
  rw [vecMul_add, vecMul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg.le (length_nonneg t x))
  rw [mul_assoc, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left ((length_add _ _ _).trans (add_le_add le_rfl (h x))) ratio_pos.le

theorem forward_product (h : Gain t t (D a b) (ξ n)) (hc : ∀ i, Near (s i) (t i))
    (M : Matrix J I ℝ) (hm : Gain v s (M * a.U) c) : Gain v t (M * b.U) (gainCap * c) := by
  intro x
  rw [← vecMul_vecMul, mul_assoc]
  refine (forward h hc _).trans (mul_le_mul_of_nonneg_left ?_ gainCap_pos.le)
  rw [vecMul_vecMul]
  exact hm x

theorem inverse_product (h : Gain t t (D a b) (ξ n)) (hc : ∀ i, Near (s i) (t i))
    (M : Matrix I J ℝ) (h₀ : 0 ≤ c) (hm : Gain s v (a.V * M) c) :
    Gain t v (b.V * M) (gainCap * c) := by
  have he : b.V * M = (1 + D a b) * (a.V * M) := by
    rw [one_add_D, Matrix.mul_assoc, ← Matrix.mul_assoc a.U, a.right, Matrix.one_mul]
  intro x
  rw [he, ← vecMul_vecMul, mul_comm gainCap, mul_assoc]
  exact (hm _).trans (mul_le_mul_of_nonneg_left (inverse h hc x) h₀)

end

variable {n L k d p : ℕ} {f g F G : Poly n} {S : Spec.Walk.Tables} {t : Spec.Storage.ExpandedKey}

def storedTree (S : Spec.Walk.Tables) (t : Spec.Storage.ExpandedKey) (b : Bool) (k d p : ℕ) :=
  tree (Spec.Walk.storedMult S t) b k d p

def represented (t : Spec.Storage.ExpandedKey) (n : ℕ) (b : Bool) (k p : ℕ) :=
  scales (wordWidth t) n b k p

theorem Estimate.near (h : Estimate S t f g F G L) (b : Bool)
    (hkd : k + d = L) (hp : p < 2 ^ d) (i : Slots k) :
    Near (rounded f g b k p i) (represented t n b k p i) := by
  have hu : 1 ≤ n := by rw [h.size]; exact Nat.one_le_two_pow
  have h' := h.words _ (sg_slot_lt n L h.size b k d p (visit k i) hkd hp (visit_lt k i))
  rw [roundedWidth_eq f g hu] at h'
  exact h'

theorem Estimate.inner_gain (h : Estimate S t f g F G L) (b : Bool)
    (hkd : k + d = L) (hp : p < 2 ^ d) :
    Gain (represented t n b k p) (represented t n b k p)
      (D (exactTree f g F G b k d p) (storedTree S t b k d p)) (ξ n) :=
  (h.inner b k d p hkd hp).2.1.mono (h.inner_op b hkd hp)

end
end FalconQ64.Math.FullExpansion.Factor
