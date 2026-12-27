/-
The value returned to the tree uses the full integer even when the
range flag masks the stored integer. The center itself is among the
temporaries bounded by D.7.
-/
import FalconQ64.Math.FullExpansionLevelDraw

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (fixedWalk)
open FalconQ64.Spec.Fixed (InWord leafInteger leafValue leafZ)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

theorem center_in_tree (S : Tables) (t : ExpandedKey) (n : ℕ) (b : Bool) (res : ℕ → ℤ)
    (z : History) (k d p : ℕ) (x : WalkPoly ℤ) (v : Visit ℤ)
    (hv : v ∈ (walkTree (fxArith S t) n b res z k d p x).visits) :
    v.center ∈ (walkTree (fxArith S t) n b res z k d p x).temps := by
  induction k generalizing d p x with
  | zero =>
    simp only [walkTree,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
    rcases hv with rfl|rfl <;> simp
  | succ k ih =>
    rw [walkTree] at hv ⊢
    dsimp only at hv ⊢
    simp only [List.mem_append] at hv ⊢
    rcases hv with hr|hl
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (ih _ _ _ hr))))))
    · exact Or.inl (Or.inl (Or.inr (ih _ _ _ hl)))

theorem center_in_walk (S : Tables) (t : ExpandedKey) (n : ℕ) (tg : Target) (z : History)
    (v : Visit ℤ) (hv : v ∈ (fixedWalk S t n tg z).visits n) :
    v.center ∈ (fixedWalk S t n tg z).temps (fxArith S t) := by
  unfold WalkOut.visits at hv
  unfold WalkOut.temps
  rcases List.mem_append.mp hv with hr|hl
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inl (center_in_tree S t n true tg.a1 z _ _ _ _ u hu))))
  · exact List.mem_append.mpr (Or.inr (center_in_tree S t n false tg.a0
      (fun i => z (n+i)) _ _ _ _ v hl))

variable {tg : Target}

theorem Machine.center_word (h : Machine S t f g F G)
    (ht : Centered tg) (hz : InSupport S t tg z) (i : ℕ) :
    InWord ((cFx S t tg z).getD i 0) := by
  rcases Math.Walk.mw_getD_mem_or (cFx S t tg z) i 0 with hm|he
  · rw [cFx,h.ctx.cert.factors.degree,WalkOut.centers] at hm ⊢
    obtain ⟨v,hv,hc⟩ := List.mem_map.mp hm
    rw [← hc]
    exact (h.words_safe ht hz _ (center_in_walk S t n tg z v hv)).2
  · rw [he]
    unfold InWord
    norm_num

structure LeafAgreement (c y : ℤ) : Prop where
  center : InWord c
  offset : -18 ≤ y - c/2^64 ∧ y - c/2^64 ≤ 19
  range : -32767 ≤ machineZ c y ∧ machineZ c y ≤ 32766
  integer : leafZ c (y - c/2^64) = machineZ c y
  returned : leafValue c (y - c/2^64) = c - y*2^64
  flag : (leafInteger c).2 = !decide (intRangeOk (c / 2^64))

theorem Within.agreement {c y : ℤ} (h : Within c y) (hc : InWord c) : LeafAgreement c y := by
  have ho := h.offset
  obtain ⟨ha,hb,hf⟩ := Math.Walk.leaf_machine_output c (y - c/2^64) hc (by omega) (by omega)
  rw [show c/2^64 + (y-c/2^64) = y by omega] at ha hb
  have hr := WordRange.machineZ_range c y (by simp only [Math.offsets,Finset.mem_Icc]; omega)
  exact ⟨hc,ho,hr,ha,hb,hf⟩

theorem Machine.agreement (h : Machine S t f g F G) (ht : Centered tg)
    (hz : InSupport S t tg z) (i : ℕ) (hi : i < 2*n) :
    LeafAgreement ((cFx S t tg z).getD i 0) (z i) :=
  (hz i (by rwa [h.ctx.cert.factors.degree])).agreement (h.center_word ht hz i)

end

end FalconQ64.Math.FullExpansion.Level
