/-
Exact Fourier quotient for a pair of children. The weights are
H_j times the squared Fourier magnitudes. A single occupied complex
slot attains its ratio, including when all multiplier errors vanish.
-/
import FalconQ64.Math.FullExpansionFactorQuotient

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Spec.Walk (slotMul cmul)
open FalconQ64.Math.StoredTreeGain

noncomputable section

variable {n L k d pr pl : ℕ} {f g F G : Poly n}

def power (k : ℕ) (x : Signal) (j : ℕ) := x j ^ 2 + x (2 ^ k + j) ^ 2

def point (H A : ℕ → ℝ) (e : Weights) (j : ℕ) :=
  A j * ((e j).1 ^ 2 + (e j).2 ^ 2) / H j

def average (k : ℕ) (H A : ℕ → ℝ) (e : Weights) (x : Signal) :=
  (∑ j ∈ Finset.range (2 ^ k), H j * power k x j * point H A e j) /
    ∑ j ∈ Finset.range (2 ^ k), H j * power k x j

theorem qm_sum (k : ℕ) (H : ℕ → ℝ) (x : Signal) :
    qm H (2 ^ (k + 1)) x =
      (2 / ((2 ^ (k + 1) : ℕ) : ℝ)) * ∑ j ∈ Finset.range (2 ^ k), H j * power k x j := by
  rw [qm, show 2 ^ (k + 1) / 2 = 2 ^ k by rw [pow_succ]; omega]
  rfl

theorem qm_product (k : ℕ) (H A : ℕ → ℝ) (e : Weights) (x : Signal)
    (hh : ∀ j < 2 ^ k, 0 < H j) :
    qm A (2 ^ (k + 1)) (slotMul (2 ^ (k + 2)) e x) =
      (2 / ((2 ^ (k + 1) : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (2 ^ k), H j * power k x j * point H A e j := by
  rw [qm_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hp := hh i h
  have hn : ¬ 2 ^ k + i < 2 ^ k := by omega
  simp only [point, power, slotMul, sg_pow_quarter, h, hn, ite_true, ite_false,
    Nat.add_sub_cancel_left, cmul]
  field_simp
  ring

def tone (i : ℕ) : Signal := fun j => if j = i then 1 else 0

theorem tone_ne {i : ℕ} (hi : i < 2 ^ k) : coefficients k (tone i) ≠ 0 := by
  intro he
  have h := spectrum_coefficients k (tone i) i (by rw [pow_succ]; omega)
  have hz := spectrum_coefficients k 0 i (by rw [pow_succ]; omega)
  rw [coefficients_zero] at hz
  rw [he, hz] at h
  simp [tone] at h

theorem average_tone (H A : ℕ → ℝ) (e : Weights) {i : ℕ} (hi : i < 2 ^ k)
    (hh : 0 < H i) : average k H A e (tone i) = point H A e i := by
  have hw : ∀ j, power k (tone i) j = if j = i then 1 else 0 := by
    intro j
    have hn : 2 ^ k + j ≠ i := by omega
    by_cases hj : j = i <;> simp [power, tone, hn, hj]
  simp only [average, hw, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_range, hi, ite_true]
  field_simp

def exactTree (f g F G : Poly n) (b : Bool) (k d p : ℕ) := tree (exactFamily f g F G) b k d p
def rounded (f g : Poly n) (b : Bool) (k p : ℕ) := scaled (scaleFactor n) (σ f g b k p)

theorem quotient_average (hk : KeyCond n f g F G) (hn : n = 2 ^ (L + 1))
    (right left : Bool) (hkd : k + d = L) (hr : pr < 2 ^ d) (hl : pl < 2 ^ d)
    (a b : Weights) (x : Signal) :
    quotient (exactTree f g F G right k d pr) (exactTree f g F G left k d pl)
      (rounded f g right k pr) (rounded f g left k pl) (correction k a - correction k b)
      (signingScale n) (coefficients k x) =
      average k (subSpec f g right d pr) (subSpec f g left d pl) (diff a b) x := by
  have hh (j : ℕ) (hj : j < 2 ^ k) := (sg_subSpec_bounds f g L hn (root_means hk hn)
    right d pr j (by omega) hr (by rwa [show L - d = k by omega])).1
  have h (E A : Matrix (Slots k) (Slots k) ℝ) (v : Row k) :
      quadratic (E * A * Eᵀ) v = quadratic A (v ᵥ* E) := by
    rw [quadratic, ← vecMul_vecMul, dotProduct_vecMul_transpose, ← vecMul_vecMul, dotProduct_comm]
    rfl
  rw [quotient, h, correction_sub, correction_mul, exactTree, exactTree, rounded, rounded,
    gram_fourier hk hn right hkd hr, gram_fourier hk hn left hkd hl, qm_product _ _ _ _ _ hh,
    qm_sum, mul_div_mul_left _ _ (by positivity)]
  rfl

end
end FalconQ64.Math.FullExpansion.Factor
