/-
Replay of an arbitrary fixed history on a single subtree. All local
word hypotheses will follow from the three level passes at the root.
This also exposes the return vector for each internal node.
-/
import FalconQ64.Math.FullExpansionLevelFrames

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Spec.Fixed (InWord fixedArith)
open FalconQ64.Math.Walk (split_eq correct_eq merge_eq merge_mem nodeWord_inWord
  fiA_center fxA_center fiA_ret fxA_ret muWord_eq leafValue_ret_eq pk_eq)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

variable {y : WalkPoly ℤ}

theorem replay_leaf (hw : ∀ i, |res i| ≤ 6144)
    (hy : ∀ i < width 0, y i = x i)
    (ht : ∀ v ∈ (walkTree (fxArith S t) n b res z 0 d p x).temps, InWord v) :
    Replay (fixedArith S t) (fxArith S t) n b res z 0 d p y x := by
  have hr (i : ℕ) : -2^15 ≤ res i ∧ res i < 2^15 := by have := abs_le.mp (hw i); omega
  have h₀ := hy 0 (by decide +kernel)
  have h₁ := hy 1 (by decide +kernel)
  simp only [walkTree,fxA_center,fxA_ret,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at ht
  obtain ⟨c₀,c₁,r₀,r₁⟩ := ht
  refine replay_zero hy ?_ ?_
  · intro i _
    simp only [walkTree,fiA_center,fxA_center,fiA_ret,fxA_ret,h₀,h₁,
      muWord_eq _ _ (hr _) c₀,muWord_eq _ _ (hr _) c₁,leafValue_ret_eq _ _ r₀,leafValue_ret_eq _ _ r₁]
    split
    · exact ⟨trivial,r₀⟩
    · exact ⟨trivial,r₁⟩
  · simp only [walkTree,fiA_center,fxA_center,h₀,h₁,muWord_eq _ _ (hr _) c₀,muWord_eq _ _ (hr _) c₁]

theorem branch_agree (S : Tables) (t : ExpandedKey) (b : Bool) {a a' c c' : ℤ}
    (ha : a' = a) (hc : c' = c)
    (hw : InWord (if b then (fxArith S t).sub a c else (fxArith S t).add a c)) :
    (if b then (fixedArith S t).sub a' c' else (fixedArith S t).add a' c') =
    (if b then (fxArith S t).sub a c else (fxArith S t).add a c) := by
  subst a' c'
  cases b <;> exact pk_eq _ hw

theorem reverse_agree (S : Tables) (t : ExpandedKey) (b : Bool) {a a' c c' : ℤ}
    (ha : a' = a) (hc : c' = c)
    (hw : InWord (if b then (fxArith S t).add a c else (fxArith S t).sub a c)) :
    (if b then (fixedArith S t).add a' c' else (fixedArith S t).sub a' c') =
    (if b then (fxArith S t).add a c else (fxArith S t).sub a c) := by
  subst a' c'
  cases b <;> exact pk_eq _ hw

set_option maxHeartbeats 900000 in
theorem Machine.replay (h : Machine S t f g F G) (hw : ∀ i, |res i| ≤ 6144)
    (hy : ∀ i < width k, y i = x i)
    (ht : ∀ v ∈ (walkTree (fxArith S t) n b res z k d p x).temps, InWord v) :
    Replay (fixedArith S t) (fxArith S t) n b res z k d p y x := by
  induction k generalizing d p x y with
  | zero => exact replay_leaf hw hy ht
  | succ k ih =>
    let A := fixedArith S t
    let B := fxArith S t
    let m := width (k+1)
    let R := walkTree B n b res z k (d+1) (2*p+1) (secondHalf B k x)
    let R' := walkTree A n b res z k (d+1) (2*p+1) (secondHalf A k y)
    let u := firstHalf B n b res z k d p x
    let u' := firstHalf A n b res z k d p y
    let L := walkTree B n b res z k (d+1) (2*p) u
    let w := restored B n b res z k d p x
    let w' := restored A n b res z k d p y
    have hm : m % 4 = 0 := by rw [show m = 4 * 2^k by unfold m width; ring]; simp
    have hm' : m / 2 = width k := half_width k
    change ∀ v ∈ fxSplitT S m x ++ R.temps ++ fxCorrectT S t m d (pos b d p) R.ret ++
      (List.range (width k)).map u ++ L.temps ++ (List.range (width k)).map w ++
      fxMergeT S m w R.ret, InWord v at ht
    simp only [List.mem_append] at ht
    have hs := split_eq S m hm y x hy (fun v hv => ht v (by simp [hv]))
    rw [hm'] at hs
    have hr : Replay A B n b res z k (d+1) (2*p+1) (secondHalf A k y) (secondHalf B k x) :=
      ih (fun i hi => (hs i hi).2.1) (fun v hv => ht v (by change v ∈ R.temps at hv; simp [hv]))
    have hc := correct_eq S t m d (pos b d p) hm R'.ret R.ret
      (by rw [hm']; exact hr.ret) h.words (nodeWord_inWord t h.storage)
      (fun v hv => ht v (by simp [hv]))
    rw [hm'] at hc
    have hu (i : ℕ) (hi : i < width k) : u' i = u i :=
      branch_agree S t b (hs i hi).1 (hc i hi).1
        (ht _ (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))))))
    have hl : Replay A B n b res z k (d+1) (2*p) u' u :=
      ih hu (fun v hv => ht v (by change v ∈ L.temps at hv; simp [hv]))
    have hv (i : ℕ) (hi : i < width k) : w' i = w i :=
      reverse_agree S t b (hl.ret i hi).1 (hc i hi).1
        (ht _ (Or.inl (Or.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))))
    have hme := merge_eq S m hm w' R'.ret w R.ret
      (by rw [hm']; exact fun i hi => ⟨hv i hi,(hr.ret i hi).1⟩) (fun v hv => ht v (Or.inr hv))
    refine replay_step hy ?_ hr hl
    exact fun i hi => ⟨hme i hi,ht _ (Or.inr (merge_mem S m hm w R.ret i hi))⟩


end

end FalconQ64.Math.FullExpansion.Level
