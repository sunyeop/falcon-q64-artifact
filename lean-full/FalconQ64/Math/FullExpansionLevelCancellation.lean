/-
The cancellation identity for the exact stored run, and the induced
bounds on child return errors.  The reverse correction is required even
if the two incoming corrections and the product errors differ.
-/
import FalconQ64.Math.FullExpansionLevelLeaf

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

theorem return_shift (S : Tables) (t : ExpandedKey) (n : ℕ) (b : Bool)
    (res : ℕ → ℤ) (z : History) (k d p : ℕ) (u v : WalkPoly ℝ) (i : ℕ) (hi : i < width k) :
    let run := walkTree (storedArith S t) n b res z k d p
    (run u).ret i - (run v).ret i = u i - v i := by
  dsimp only
  rw [storedArith_eq, Math.Walk.walk_return_cancellation _ _ _ _ _ _ _ _ _ _ i hi,
    Math.Walk.walk_return_cancellation _ _ _ _ _ _ _ _ _ _ i hi]
  ring

theorem return_change (S : Tables) (t : ExpandedKey) (n : ℕ) (b : Bool)
    (res : ℕ → ℤ) (z : History) (k d p : ℕ) (x : WalkPoly ℤ) (y : WalkPoly ℝ) :
    let A := walkTree (fxArith S t) n b res z k d p x
    let B := walkTree (storedArith S t) n b res z k d p y
    wdist (width k) A.ret B.ret ≤ (stats S t n b res z k d p x).V + wdist (width k) x y := by
  intro A B
  let B' := walkTree (storedArith S t) n b res z k d p (toR x)
  have he := wR_congr (width k) (fun i => toR A.ret i - B.ret i)
    (fun i => (toR A.ret i - B'.ret i) + (toR x i - y i)) (fun i hi => by
      have h : B'.ret i - B.ret i = toR x i - y i := return_shift S t n b res z k d p _ _ i hi
      rw [← h]
      ring)
  exact he.trans_le (wR_add_le ..)

theorem undo_change (S : Tables) (t : ExpandedKey) (n : ℕ) (b : Bool) (res : ℕ → ℤ) (z : History)
    (k d p : ℕ) (x c : WalkPoly ℤ) (y e : WalkPoly ℝ) :
    let A := walkTree (fxArith S t) n b res z k d p (update b x c)
    let B := walkTree (storedArith S t) n b res z k d p (update b y e)
    wdist (width k) (undo b A.ret c) (undo b B.ret e) ≤
      (stats S t n b res z k d p (update b x c)).V + wdist (width k) x y := by
  intro A B
  let B' := walkTree (storedArith S t) n b res z k d p (toR (update b x c))
  have he := wR_congr (width k) (fun i => toR (undo b A.ret c) i - undo b B.ret e i)
    (fun i => (toR A.ret i - B'.ret i) + (toR x i - y i)) (fun i hi => by
      have h : B'.ret i - B.ret i = toR (update b x c) i - update b y e i :=
        return_shift S t n b res z k d p _ _ i hi
      have h' : B'.ret i = toR (update b x c) i - update b y e i + B.ret i := by
        rw [← h, sub_add_cancel]
      rw [h']
      cases b <;> simp [update, undo, toR] <;> ring)
  exact he.trans_le (wR_add_le ..)

end

end FalconQ64.Math.FullExpansion.Level
