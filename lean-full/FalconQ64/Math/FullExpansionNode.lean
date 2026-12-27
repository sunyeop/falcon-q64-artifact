/-
The internal multiplier estimates in Appendix D.3 for the actual
tree. Each complex pair uses the stored coefficient and slope table
of the signer, with the same ideal tree as the center-error theorem.
-/
import FalconQ64.Math.FullExpansionNodeLocal

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Math.Sensitivity (signedRatio)
open FalconQ64.Math.MultiplierError (reprLevel me_node)
open FalconQ64.Math.FullExpansion.Precision (delta)

variable {n : ℕ} {f g F G : Poly n} {xof : Expand.Xof} {tabs : Expand.Tables}
  {P : ℕ → ℤ} {S : Spec.Walk.Tables} {raw : List ℕ} {t : Storage.ExpandedKey}
  {κ : ℕ → ℝ}

namespace Node

noncomputable section

def left (f g : Poly n) (d p i : ℕ) := level f g d (index n d p i)
def right (f g : Poly n) (d p i : ℕ) := level f g d (index n d p i + 1)
def ideal (f g F G : Poly n) (d p i : ℕ) :=
  Spec.Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i

theorem length_ideal (f g F G : Poly n) (d p i : ℕ) :
    size (ideal f g F G d p i) = |signedRatio (left f g d p i) (right f g d p i)| := by
  have hw : n / 2 ^ d / 4 = n / 2 ^ (d + 2) := by rw [Nat.div_div_eq_div_mul, pow_add]; rfl
  unfold size ideal Spec.Walk.idealMult Math.Walk.idealTreeOf
  simp only [hw]
  let r := signedRatio (left f g d p i) (right f g d p i)
  let θ := Spec.Walk.theta (n / 2 ^ (d + 2) + i)
  change Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = |r|
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq_eq_abs]

structure Estimate (n m : ℕ) (x y : ℝ) (v z : ℝ × ℝ) : Prop where
  weight_range : 1 ≤ weight x y ∧ weight x y ≤ maxWeight m
  weighted : weight x y * distance v z ≤ limit n m
  absolute : distance v z ≤ delta n + 16 * uT
  small : distance v z < 1 / 2 ^ 49
  magnitude : size v < maximum m
  contraction : maximum m < 1

def At (S : Spec.Walk.Tables) (t : Storage.ExpandedKey) (f g F G : Poly n) (d p i : ℕ) :=
  Estimate n (n / 2 ^ d) (left f g d p i) (right f g d p i)
    (Spec.Walk.storedMult S t (n / 2 ^ d) d p i) (ideal f g F G d p i)

/-- At a fixed position the ideal and represented diagonals have the
same block index. This also covers the last pair above a leaf. -/
theorem estimate_layout {compact : Bool} {h : Fin n → ℕ}
    (hs : SignerSetup xof tabs P S compact raw f g F G h t)
    (d p i : ℕ) (hd : d < Spec.Walk.leafLevel n) (hp : p < 2 ^ d) (hi : i < n / 2 ^ d / 4) :
    At S t f g F G d p i := by
  let j := index n d p i
  let x := left f g d p i
  let y := right f g d p i
  let X := reprLevel tabs compact f g F G d j
  let Y := reprLevel tabs compact f g F G d (j + 1)
  let m := n / 2 ^ d
  let v := Spec.Walk.storedMult S t m d p i
  let z := ideal f g F G d p i
  obtain ⟨hidx, hx, hy, h1, hw⟩ := location hs.key d p i hd hp hi
  have hspl : weight x y * |signedRatio X Y - signedRatio x y| ≤ delta n :=
    split hs.key.deg hx hy
      (represented_layout compact tabs hs.twiddle hs.key d j hd.le (Nat.lt_of_succ_lt hidx))
      (represented_layout compact tabs hs.twiddle hs.key d (j + 1) hd.le hidx)
  obtain ⟨ρ, par, perp, he, _, hdiv, hpar, hperp⟩ := me_node hs d p i hd hp hi
  have hpar' : |par| ≤ Sensitivity.eParallel true := by
    refine hpar.trans ?_
    cases compact
    · unfold Sensitivity.eParallel
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (half_le_self (by positivity)) _) (Real.sqrt_nonneg _)
    · exact le_rfl
  have hperp' : |perp| ≤ (2 : ℝ) ^ (-(64 : ℤ)) / 2 :=
    hperp.trans (by split <;> first | exact le_rfl | positivity)
  have hlocal : distance v z ≤ delta n + 16 * uT ∧ weight x y * distance v z ≤ limit n m :=
    local_error hx hy hw hspl he hdiv hpar' hperp'
  have hsmall := hlocal.1.trans_lt (bound_lt hs.key.deg)
  have hmax : size v < maximum m := by
    have heq : size z = |signedRatio x y| := length_ideal f g F G d p i
    refine (size_triangle v z).trans_lt ?_
    rw [heq]
    exact add_lt_add_of_le_of_lt (ideal_size hx hy hw) hsmall
  have hm : 0 < m := by unfold m; omega
  have hm' : m ≤ 1024 := (Nat.div_le_self _ _).trans (by have := hs.key.deg; omega)
  exact ⟨⟨h1, hw⟩, hlocal.2, hlocal.1, hsmall, hmax, max_lt_one hm hm'⟩

theorem estimate {h : Fin n → ℕ} (hs : SignerSetup xof tabs P S true raw f g F G h t)
    (d p i : ℕ) (hd : d < Spec.Walk.leafLevel n) (hp : p < 2 ^ d) (hi : i < n / 2 ^ d / 4) :
    At S t f g F G d p i :=
  estimate_layout hs d p i hd hp hi

/-- The sum is exactly the budget B used together with R. -/
theorem level_sum (hn : n = 512 ∨ n = 1024) :
    (∑ d ∈ Finset.range (Spec.Walk.leafLevel n), limit n (n / 2 ^ d)) = Root.B n := by
  rcases hn with rfl | rfl
  · rw [show Spec.Walk.leafLevel 512 = 8 by decide +kernel]
    norm_num [Finset.sum_range_succ, limit, maxWeight, Root.B, Spectrum.n512_N,
      Spectrum.n512_k, Spectrum.u, uT]
    ring
  · rw [show Spec.Walk.leafLevel 1024 = 9 by decide +kernel]
    norm_num [Finset.sum_range_succ, limit, maxWeight, Root.B, Spectrum.n1024_N,
      Spectrum.n1024_k, Spectrum.u, uT]
    ring

structure All (S : Spec.Walk.Tables) (t : Storage.ExpandedKey) (f g F G : Poly n) : Prop where
  each : ∀ d p i, d < Spec.Walk.leafLevel n → p < 2 ^ d → i < n / 2 ^ d / 4 → At S t f g F G d p i
  total : Root.R n + (∑ d ∈ Finset.range (Spec.Walk.leafLevel n), limit n (n / 2 ^ d)) <
    (if n = 512 then 83293 else 265717 : ℝ) * Spectrum.u

end
end Node

theorem Admission.node_estimate (ha : Admission xof tabs κ raw f g F G t)
    (hx : Theorem1.SeedBytes xof) (hc : CertifiedTables tabs P S)
    (he : Encoded n raw f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    Node.All S t f g F G := by
  obtain ⟨_, hs⟩ := auxiliary_setup hx hc he hu hk ha.prepared
  exact ⟨Node.estimate hs, by rw [Node.level_sum hk.deg]; exact Root.budget hk.deg⟩

end FalconQ64.Math.FullExpansion
