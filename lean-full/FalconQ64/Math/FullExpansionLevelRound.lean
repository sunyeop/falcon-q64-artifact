/-
D.4 gives a strict root error smaller than 2u. Expose the two
component bounds and the exact product-of-sums inequality at each
actual frequency of the level proof.
-/
import FalconQ64.Math.FullExpansionLevelRootTemp

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (productError)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

theorem sum_component (a b : ℝ) : |a+b| ≤ Real.sqrt 2 * pair a b := by
  have hs : (a+b)^2 ≤ 2 * (a^2+b^2) := by linarith only [sq_nonneg (a-b)]
  rw [← Real.sqrt_sq_eq_abs, pair, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt hs

theorem product_of_sums (a b c d : ℝ) : |(a+b)*(c+d)| ≤ 2 * pair a b * pair c d := by
  rw [abs_mul]
  refine (mul_le_mul (sum_component a b) (sum_component c d)
    (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pair_nonneg a b))).trans_eq ?_
  calc
    _ = (Real.sqrt 2)^2 * pair a b * pair c d := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num)]

theorem complex_size (a b c d : ℝ) :
    pair (a*c-b*d) (a*d+b*c) = pair a b * pair c d := by
  rw [pair, pair, pair, ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

theorem root_errors (a b c d : ℤ) :
    |((rmul a c - rmul b d:ℤ):ℝ)/2^64 -
      ((a:ℝ)/2^64 * ((c:ℝ)/2^64) - (b:ℝ)/2^64 * ((d:ℝ)/2^64))| ≤ uR ∧
    |((intermediate a b c d - rmul b d:ℤ):ℝ)/2^64 -
      ((a:ℝ)/2^64 * ((d:ℝ)/2^64) + (b:ℝ)/2^64 * ((c:ℝ)/2^64))| ≤ 3*uR/2 := by
  obtain ⟨r₁,h₁,e₁⟩ := rmul_real' a c
  obtain ⟨r₂,h₂,e₂⟩ := rmul_real' b d
  obtain ⟨r₃,h₃,e₃⟩ := rmul_real' (a+b) (c+d)
  have hr : ((rmul a c - rmul b d:ℤ):ℝ)/2^64 -
      ((a:ℝ)/2^64 * ((c:ℝ)/2^64) - (b:ℝ)/2^64 * ((d:ℝ)/2^64)) =
      (r₁-r₂)/2^64 := by
    rw [Int.cast_sub,e₁,e₂]
    ring
  have hi : ((intermediate a b c d - rmul b d:ℤ):ℝ)/2^64 -
      ((a:ℝ)/2^64 * ((d:ℝ)/2^64) + (b:ℝ)/2^64 * ((c:ℝ)/2^64)) =
      (r₃-r₁-r₂)/2^64 := by
    rw [intermediate,Int.cast_sub,Int.cast_sub,e₃,e₁,e₂]
    push_cast
    ring
  rw [hr,hi,uR,abs_le,abs_le]
  rw [abs_le] at h₁ h₂ h₃
  constructor <;> constructor <;> linarith

theorem root_slot_error (t : ExpandedKey) (x : WalkPoly ℤ) (i : ℕ) (hi : i < t.n/2) :
    |productError t x i| ≤ uR ∧ |productError t x (t.n/2+i)| ≤ 3*uR/2 := by
  simp only [productError, Pi.sub_apply, toR, fxRootMul, fxRootSlot, storedRoot, slotMul, cmul,
    show 2*t.n/4 = t.n/2 by omega, ite_eq_left hi, ite_eq_right (show ¬ t.n/2+i < t.n/2 by omega),
    show t.n/2+i-t.n/2 = i by omega]
  exact root_errors (x i) (x (t.n/2+i)) (rootWord t i) (rootWord t (t.n/2+i))

def radius := (Real.sqrt 13 / 2) * uR

theorem radius_lt : radius < 2*uR := by
  unfold radius
  apply mul_lt_mul_of_pos_right _ unit_pos
  have h : Real.sqrt 13 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith only [h]

theorem Context.tight_round (h : Context S t f g F G) (x : WalkPoly ℤ) :
    wdist n (fxRootMul t x) (storedRoot t (toR x)) ≤ radius := by
  have ht := h.cert.factors.degree
  have hn : n = 2*(t.n/2) := by have := h.cert.key.deg; omega
  change wnormR n (productError t x) ≤ radius
  rw [hn]
  apply wnormR_le_of_slots _ (by have := h.cert.key.deg; omega)
    _ _ (by unfold radius; have := unit_pos; positivity)
  intro i hi
  obtain ⟨hr,hb⟩ := root_slot_error t x i hi
  refine (add_le_add (sq_le_of_abs hr) (sq_le_of_abs hb)).trans_eq ?_
  rw [radius,mul_pow (Real.sqrt 13/2),div_pow (Real.sqrt 13),Real.sq_sqrt (by norm_num)]
  ring

structure RootRound (t : ExpandedKey) (n : ℕ) (x : WalkPoly ℤ) : Prop where
  slots : ∀ i < n/2, |productError t x i| ≤ uR ∧ |productError t x (n/2+i)| ≤ 3*uR/2
  sums : ∀ i < n/2,
    let a := (x i : ℝ)
    let b := (x (n/2+i) : ℝ)
    let c := (rootWord t i : ℝ)
    let d := (rootWord t (n/2+i) : ℝ)
    |(a+b)*(c+d)| ≤ 2 * pair a b * pair c d ∧ pair (a*c-b*d) (a*d+b*c) = pair a b * pair c d
  tight : wdist n (fxRootMul t x) (storedRoot t (toR x)) ≤ radius
  strict : wdist n (fxRootMul t x) (storedRoot t (toR x)) < 2*uR

theorem Context.root_round (h : Context S t f g F G) (x : WalkPoly ℤ) : RootRound t n x := by
  refine ⟨?_,fun _ _ => ⟨product_of_sums ..,complex_size ..⟩,h.tight_round x,
    (h.tight_round x).trans_lt radius_lt⟩
  rw [← h.cert.factors.degree]
  exact root_slot_error t x


end

end FalconQ64.Math.FullExpansion.Level
