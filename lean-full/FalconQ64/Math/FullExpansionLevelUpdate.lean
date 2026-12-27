/-
The signed correction and its inverse on the left.  Expressing the
shifted product difference as the local rounding error plus a stored
linear product keeps the split and the return errors separate.
-/
import FalconQ64.Math.FullExpansionLevelCancellation

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

theorem update_norm (m : ℕ) (b : Bool) (x c : WalkPoly ℤ) :
    wnorm m (update b x c) ≤ wnorm m x + wnorm m c := by
  let s : ℝ := if b then -1 else 1
  have hs : s = 1 ∨ s = -1 := by unfold s; split <;> simp
  have he := wR_congr m (toR (update b x c)) (fun i => toR x i + s * toR c i)
    (fun i _ => by cases b <;> simp [toR, update, s] <;> ring)
  refine he.trans_le ((wR_add_le m (toR x) (fun i => s * toR c i)).trans_eq ?_)
  rw [wR_sign _ s hs]
  rfl

theorem undo_norm (m : ℕ) (b : Bool) (x c : WalkPoly ℤ) :
    wnorm m (undo b x c) ≤ wnorm m x + wnorm m c := by
  cases b
  · exact update_norm m true x c
  · exact update_norm m false x c

theorem update_dist (m : ℕ) (b : Bool) (x c : WalkPoly ℤ) (y e : WalkPoly ℝ) :
    wdist m (update b x c) (update b y e) ≤ wdist m x y + wdist m c e := by
  let s : ℝ := if b then -1 else 1
  have hs : s = 1 ∨ s = -1 := by unfold s; split <;> simp
  have he := wR_congr m (fun i => toR (update b x c) i - update b y e i)
    (fun i => toR x i - y i + s * (toR c i - e i))
    (fun i _ => by cases b <;> simp [toR, update, s] <;> ring)
  refine he.trans_le ((wR_add_le m (fun i => toR x i - y i)
    (fun i => s * (toR c i - e i))).trans_eq ?_)
  rw [wR_sign _ s hs (fun i => toR c i - e i)]
  rfl

theorem product_error (h : Core S t f g F G) (hd : k+1+d = leafLevel n)
    (hp : p < 2 ^ d) (r : WalkPoly ℤ) :
    wdist (width k) (fxCorrect S t (width (k+1)) d p r)
        (storedCorrect S t (width (k+1)) d p (toR r)) ≤ 2 * tauR := by
  refine (product h hd hp r (toR r)).1.trans ?_
  have he : 1 + ell k ≤ 2 := by linarith only [contract h hd]
  exact (mul_le_mul_of_nonneg_left he tauR_nonneg).trans_eq (mul_comm ..)

theorem product_norm (h : Core S t f g F G) (hd : k+1+d = leafLevel n)
    (hp : p < 2 ^ d) (r : WalkPoly ℤ) :
    wnorm (width k) (fxCorrect S t (width (k+1)) d p r) ≤ ell k * wnorm (width k) r + 2*tauR :=
  (wR_sub_le _ _ _).trans
    (add_le_add (product h hd hp r (toR r)).2 (product_error h hd hp r))

theorem product_shift (h : Core S t f g F G) (hd : k+1+d = leafLevel n)
    (hp : p < 2 ^ d) (r : WalkPoly ℤ) (y : WalkPoly ℝ) :
    wdist (width k) (fxCorrect S t (width (k+1)) d p r)
      (storedCorrect S t (width (k+1)) d p y) ≤ 2*tauR + ell k * wdist (width k) r y := by
  let c := toR (fxCorrect S t (width (k+1)) d p r)
  let C := storedCorrect S t (width (k+1)) d p
  let dy := fun i => toR r i - y i
  have he := wR_congr (width k) (fun i => c i - C y i)
    (fun i => (c i - C (toR r) i) + C dy i) (fun i _ => by
      unfold dy C
      rw [← storedCorrect_sub]
      ring)
  exact he.trans_le ((wR_add_le _ _ _).trans
    (add_le_add (product_error h hd hp r) (product h hd hp r dy).2))

end

end FalconQ64.Math.FullExpansion.Level
