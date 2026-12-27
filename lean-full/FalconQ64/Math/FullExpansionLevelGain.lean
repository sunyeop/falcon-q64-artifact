/-
The same D.3 certificate supplies every stored subtree gain.  We use
the visit order of walkTree, including nonzero depths and both signs.
-/
import FalconQ64.Math.FullExpansionLevelProfile

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open Matrix
open FalconQ64.Math.FullExpansion.Factor
open FalconQ64.Math.CenterErrorProof (cen slt centerDiffBy_eq)
open FalconQ64.Math.StoredTreeGain (centerDiff slotF sg_visits slotMul_corLin shiftF)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

structure Context (S : Tables) (t : ExpandedKey) (f g F G : Poly n) : Prop where
  cert : Core S t f g F G
  rotation : RotationClose S.sine
  sigma : ∀ i < n, 127 / 100 ≤ wordWidth t i ∧ wordWidth t i ≤ 1821 / 1000

theorem Context.level (h : Context S t f g F G) (hd : k+1+d = leafLevel n) : k+2 ≤ 10 := by
  have hl : leafLevel n ≤ 9 := by
    rcases h.cert.key.deg with hn | hn <;> rw [hn] <;> decide +kernel
  omega

theorem subtree_difference (S : Tables) (t : ExpandedKey) (n : ℕ) (b : Bool)
    (res : ℕ → ℤ) (z : History) (k d p : ℕ) (u v : Signal) :
    let run := walkTree (storedArith S t) n b res z k d p
    centerDiff t (run u) (run v) =
      length (represented t n b k p)
        (coefficients k (u - v) ᵥ* (storedTree S t b k d p).U) := by
  intro run
  have hl (x : Signal) : (run x).visits.length = 2 ^ (k + 1) :=
    Math.Walk.walkTree_len _ _ _ _ _ _ _ _ _
  let C := cor (storedMult S t)
  have h (j : ℕ) (hj : j < 2 ^ (k + 1)) :
      cen (run u) j - cen (run v) j = shiftF C b k d p (u - v) j ∧
      slt (run u) j = slotF n b k p j :=
    sg_visits C (storedRoot t) (slotMul_corLin (storedMult S t)) n b res
      z k d p u v (u - v) (fun _ _ => rfl) j hj
  rw [centerDiff, centerDiffBy_eq _ _ _ _ (hl u) (hl v), storedTree, action, length]
  congr 1
  let φ (j : ℕ) := (shiftF C b k d p (u - v) j / wordWidth t (slotF n b k p j)) ^ 2
  refine Eq.trans ?_ (sum_visit k φ).symm
  apply Finset.sum_congr rfl
  intro i hi
  have hh := h i (Finset.mem_range.mp hi)
  unfold φ
  rw [hh.1, hh.2, div_pow]
  rfl

theorem Context.gain (h : Context S t f g F G) (hd : k+d = leafLevel n) (hp : p < 2 ^ d)
    (b : Bool) (res : ℕ → ℤ) (z : History) (u v : Signal) :
    let run := walkTree (storedArith S t) n b res z k d p
    centerDiff t (run u) (run v) ≤ Level.gain n k * wnormR (width k) (u - v) := by
  have hg := h.cert.factors.shift_gain h.cert.key b hd hp (coefficients k (u-v))
  rw [parseval] at hg
  exact (subtree_difference ..).trans_le hg

theorem Context.shift (h : Context S t f g F G) (hd : k+d = leafLevel n) (hp : p < 2 ^ d)
    (b : Bool) (res : ℕ → ℤ) (z : History) (x : WalkPoly ℤ) (v : Signal) :
    subCenterErr t (walkTree (fxArith S t) n b res z k d p x)
      (walkTree (storedArith S t) n b res z k d p v) ≤
      (stats S t n b res z k d p x).ρ + Level.gain n k * wdist (width k) x v := by
  refine (subCenterErr_tri t _ (walkTree (storedArith S t) n b res z k d p (toR x)) _
    (width k) (Math.Walk.walkTree_len ..) (Math.Walk.walkTree_len ..)
    (Math.Walk.walkTree_len ..) ?_).trans (add_le_add le_rfl (h.gain hd hp b res z (toR x) v))
  intro i hi
  rw [(Math.Walk.walkTree_visit_coord _ _ _ _ _ _ _ _ _ _ i hi).2,
    (Math.Walk.walkTree_visit_coord _ _ _ _ _ _ _ _ _ _ i hi).2]

theorem admission_context {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {P : ℕ → ℤ}
    {q : ℕ → ℝ} {raw : List ℕ} (ha : Admission xof tabs q raw f g F G t)
    (hx : Theorem1.SeedBytes xof) (hc : CertifiedTables tabs P S)
    (he : Spec.KeyDomain.Encoded n raw f g F) (hu : UnitModQ f)
    (hk : KeyCond n f g F G) : Context S t f g F G := by
  have hn : n = 2 ^ (leafLevel n + 1) := by
    rcases hk.deg with e | e <;> rw [e] <;> decide +kernel
  obtain ⟨_,hs⟩ := auxiliary_setup hx hc he hu hk ha.prepared
  exact ⟨⟨hk,ha.factors hx hc he hu hk hn,fxRootMul_error hs⟩,hc.rotation,ha.guarantee.sigma_range⟩

end

end FalconQ64.Math.FullExpansion.Level
