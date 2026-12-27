/-
The level bounds imply agreement of both fixed and virtual traversals
on all sampler paths. The implicit comparison of returned integers
uses the masking convention of Spec.Fixed.leafZ.
-/
import FalconQ64.Math.FullExpansionLevelMask

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (fixedWalk)
open FalconQ64.Spec.Fixed (fixedArith InWord)
open FalconQ64.Math.Walk (fixed_drive_full_eq_virtual virtual_walk_recurrence drive_draw_invariant)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

variable {σ : Type} {draw : σ → ℕ → ℤ → Draw σ} {s s' : σ} {tg : Target}
  {out : WalkOut ℤ} {zs : List ℤ}

structure Agreement (S : Tables) (t : ExpandedKey) (n : ℕ) (tg : Target)
    (draw : σ → ℕ → ℤ → Draw σ) (s s' : σ) (out : WalkOut ℤ) (zs : List ℤ) : Prop where
  count : zs.length = 2*n
  actual : drive (fxArith S t) t.n tg draw s = .ok out zs s'
  recurrence : fixedWalk S t n tg (fun i => zs.getD i 0) = out
  support : InSupport S t tg (fun i => zs.getD i 0)
  right : Safe (leafLevel n) (runR S t n tg (fun i => zs.getD i 0))
  left : Safe (leafLevel n) (runL S t n tg (fun i => zs.getD i 0))
  raw : ∀ v ∈ out.temps (fxArith S t), |(v:ℝ)| / 2^64 ≤ 4*kappaM n*2^20 + uR ∧
    4*kappaM n*2^20 + uR < 2^27
  all_words : ∀ v ∈ out.temps (fxArith S t), InWord v
  outputs : ∀ i < 2*n,
    LeafAgreement ((cFx S t tg (fun j => zs.getD j 0)).getD i 0) (zs.getD i 0)
  machine : ∃ B, drive (fixedArith S t) t.n tg draw s = .ok B zs s' ∧
    B.visits n = out.visits n ∧ (∀ i < n, B.right.ret i = out.right.ret i) ∧
    (∀ i < n, B.leftIn i = out.leftIn i) ∧ ∀ i < n, B.left.ret i = out.left.ret i

theorem Machine.drive (h : Machine S t f g F G) (ht : Centered tg) (hb : DrawBound draw)
    (hd : Spec.Walk.drive (fxArith S t) t.n tg draw s = .ok out zs s') :
    Agreement S t n tg draw s s' out zs := by
  let zz : History := fun i => zs.getD i 0
  have he := h.ctx.cert.factors.degree
  have hn := he.trans h.ctx.cert.factors.size
  obtain ⟨hz,hw⟩ := virtual_walk_recurrence _ _ _ hn _ _ _ _ _ _ hd
  have hs : InSupport S t tg zz := by
    have hi := drive_draw_invariant _ _ _ hn _ _ Within hb _ _ _ _ hd
    unfold InSupport
    rw [cFx,hw]
    exact hi
  rw [he] at hz hw
  obtain ⟨hr,hl⟩ := h.ctx.range hs
  have ht' (v : ℤ) (hv : v ∈ out.temps (fxArith S t)) :
      v ∈ (fixedWalk S t n tg zz).temps (fxArith S t) := by
    rw [fixedWalk]
    exact hw.symm ▸ hv
  have ha (v : ℤ) (hv : v ∈ out.temps (fxArith S t)) : InWord v :=
    (h.words_safe ht hs v (ht' v hv)).2
  refine ⟨hz,hd,hw,hs,hr,hl,fun v hv => h.raw_intermediate ht hs v (ht' v hv),ha,h.agreement ht hs,?_⟩
  have ht₀ : ∀ i, -2^15 ≤ tg.a0 i ∧ tg.a0 i < 2^15 := by
    intro i
    have := abs_le.mp (ht i).1
    omega
  have ht₁ : ∀ i, -2^15 ≤ tg.a1 i ∧ tg.a1 i < 2^15 := by
    intro i
    have := abs_le.mp (ht i).2
    omega
  obtain ⟨B,hB,hw⟩ := fixed_drive_full_eq_virtual S t h.logn tg draw s s' out zs ht₀ ht₁
    h.words (Math.Walk.nodeWord_inWord t h.storage) (Math.Walk.rootWord_inWord t h.storage) hd ha
  rw [he] at hw
  exact ⟨B,hB,hw⟩

end

end FalconQ64.Math.FullExpansion.Level
