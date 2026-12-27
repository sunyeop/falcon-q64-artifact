/-
The five measured quantities for actual walkTree calls.  The stored
comparison starts at the same argument, even inside the left child.
The parent profile is indexed from the leaves, using branch.
-/
import FalconQ64.Math.FullExpansionLevelLocal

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

def pos (b : Bool) (d p : ℕ) := if b then 2 ^ d - 1 - p else p

def update {R : Type} [Add R] [Sub R] (b : Bool) (x c : WalkPoly R) : WalkPoly R :=
  fun i => if b then x i - c i else x i + c i

def undo {R : Type} [Add R] [Sub R] (b : Bool) (x c : WalkPoly R) : WalkPoly R :=
  fun i => if b then x i + c i else x i - c i

def energy (t : ExpandedKey) (n : ℕ) (b : Bool) (z : History) (k : ℕ) (A : SubOut ℤ) :=
  Real.sqrt (∑ i ∈ Finset.range (width k), subResid t n b z A i ^ 2)

def measured (t : ExpandedKey) (n : ℕ) (b : Bool) (z : History) (k : ℕ)
    (x : WalkPoly ℤ) (A : SubOut ℤ) (B : SubOut ℝ) : Norms :=
  ⟨energy t n b z k A, wnorm (width k) x, wnorm (width k) A.ret,
   wdist (width k) A.ret B.ret, subCenterErr t A B⟩

def stats (S : Tables) (t : ExpandedKey) (n : ℕ) (b : Bool) (res : ℕ → ℤ) (z : History)
    (k d p : ℕ) (x : WalkPoly ℤ) :=
  measured t n b z k x (walkTree (fxArith S t) n b res z k d p x)
    (walkTree (storedArith S t) n b res z k d p (toR x))

def profile (S : Tables) (t : ExpandedKey) (n : ℕ) (b : Bool) (res : ℕ → ℤ) (z : History) :
    ℕ → ℕ → ℕ → WalkPoly ℤ → Profile
  | 0,d,p,x => fun _ => stats S t n b res z 0 d p x
  | k+1,d,p,x =>
    let st := fxSplit S (width (k+1)) x
    let R := walkTree (fxArith S t) n b res z k (d+1) (2*p+1) st.2
    let c := fxCorrect S t (width (k+1)) d (pos b d p) R.ret
    branch k (stats S t n b res z (k+1) d p x)
      (profile S t n b res z k (d+1) (2*p+1) st.2)
      (profile S t n b res z k (d+1) (2*p) (update b st.1 c))

theorem profile_top : profile S t n b res z k d p x k = stats S t n b res z k d p x := by
  cases k with
  | zero => rfl
  | succ k => rw [profile]; exact branch_top

theorem stats_pos : Positive (stats S t n b res z k d p x) :=
  ⟨Real.sqrt_nonneg _, wnormR_nonneg .., wnormR_nonneg .., wnormR_nonneg .., Real.sqrt_nonneg _⟩

theorem pos_lt (b : Bool) (hp : p < 2 ^ d) : pos b d p < 2 ^ d := by
  unfold pos
  split <;> omega

theorem child_right (hp : p < 2 ^ d) : 2*p+1 < 2^(d+1) := by rw [pow_succ]; omega
theorem child_left (hp : p < 2 ^ d) : 2*p < 2^(d+1) := by rw [pow_succ]; omega

theorem energy_join (t : ExpandedKey) (n : ℕ) (b : Bool) (z : History) (k : ℕ)
    (A R L : SubOut ℤ) (ha : A.visits = R.visits ++ L.visits)
    (hr : R.visits.length = width k) :
    energy t n b z (k+1) A = pair (energy t n b z k R) (energy t n b z k L) := by
  have he : width (k+1) = width k + width k := pow_succ_two k
  unfold energy pair
  rw [he, Finset.sum_range_add, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  congr 1
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [subResid, ha]
    rw [List.getD_append _ _ _ _ (by rw [hr]; exact Finset.mem_range.mp hi)]
  · apply Finset.sum_congr rfl
    intro i hi
    have h₂ : width k = 2 * 2 ^ k := by unfold width; ring
    simp only [subResid, ha]
    rw [List.getD_append_right _ _ _ _ (by rw [hr]; omega), hr,
      show width k + i - width k = i by omega,
      show (width k + i) % 2 = i % 2 by omega]

end

end FalconQ64.Math.FullExpansion.Level
