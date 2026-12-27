/-
Realization of the five local inequalities on an actual pair of
walkTree calls. The two comparison calls starting at the children's
own fixed inputs are distinct from the children of the stored parent.
-/
import FalconQ64.Math.FullExpansionLevelUpdate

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

set_option maxHeartbeats 800000 in
theorem Context.step (h : Context S t f g F G)
    (hd : k+1+d = leafLevel n) (hp : p < 2 ^ d)
    (b : Bool) (res : ℕ → ℤ) (z : History) (x : WalkPoly ℤ) :
    let st := fxSplit S (width (k+1)) x
    let R := walkTree (fxArith S t) n b res z k (d+1) (2*p+1) st.2
    let c := fxCorrect S t (width (k+1)) d (pos b d p) R.ret
    let xl := update b st.1 c
    Step n k 1 (stats S t n b res z (k+1) d p x)
      (join (stats S t n b res z k (d+1) (2*p+1) st.2)
        (stats S t n b res z k (d+1) (2*p) xl)) := by
  intro st R c xl
  let m := width (k+1)
  let w := width k
  let L := walkTree (fxArith S t) n b res z k (d+1) (2*p) xl
  let β := exSplit m (toR x)
  let r := walkTree (storedArith S t) n b res z k (d+1) (2*p+1) β.2
  let e := storedCorrect S t m d (pos b d p) r.ret
  let yl := update b β.1 e
  let l := walkTree (storedArith S t) n b res z k (d+1) (2*p) yl
  let A := walkTree (fxArith S t) n b res z (k+1) d p x
  let B := walkTree (storedArith S t) n b res z (k+1) d p (toR x)
  have ha : A.visits = R.visits ++ L.visits := rfl
  have hb : B.visits = r.visits ++ l.visits := rfl
  have hl : R.visits.length = w := Math.Walk.walkTree_len ..
  have hr : r.visits.length = w := Math.Walk.walkTree_len ..
  have hk := h.level hd
  have hs : pair (wdist w st.2 β.2) (wdist w st.1 β.1) ≤ splitNoise 1 (wnorm m x) := by
    obtain ⟨hs₁,hs₂⟩ := split_error h.rotation hk x
    exact split_pair (wnormR_nonneg ..) (wnormR_nonneg ..) (wnormR_nonneg ..) hs₂ hs₁
  have hc : wnorm w c ≤ ell k * wnorm w R.ret + 2*tauR :=
    product_norm h.cert hd (pos_lt b hp) R.ret
  have hD := return_change S t n b res z k (d+1) (2*p+1) st.2 β.2
  have hd' : k+(d+1) = leafLevel n := by omega
  constructor
  · exact energy_join t n b z k A R L ha hl
  · have hu := (undo_norm w b L.ret c).trans (add_le_add le_rfl hc)
    exact local_U (wnormR_nonneg ..) (wnormR_nonneg ..) hu
      (merge_norm h.rotation hk (undo b L.ret c) R.ret)
  · have hi : pair (wnormR w β.2) (wnormR w β.1) = wnorm m x := split_isometry k (toR x)
    have h1 : wnorm w st.2 ≤ wnormR w β.2 + wdist w st.2 β.2 := wR_sub_le ..
    have h2 := (update_norm w b st.1 c).trans
      (add_le_add (wR_sub_le w (toR st.1) β.1) hc)
    exact local_T (wnormR_nonneg ..) (wnormR_nonneg ..) (wnormR_nonneg ..) hi hs h1 h2
  · have hv := (merge_difference h.rotation hk (undo b L.ret c) R.ret (undo b l.ret e) r.ret).trans
      (add_le_add (pair_mono (wnormR_nonneg ..) (wnormR_nonneg ..) hD
        (undo_change S t n b res z k (d+1) (2*p) st.1 c β.1 e)) le_rfl)
    exact local_V (wnormR_nonneg ..) hs hv
  · have hcr := h.shift hd' (child_right hp) b res z st.2 β.2
    have hcl := h.shift hd' (child_left hp) b res z xl yl
    have hx := (update_dist w b st.1 c β.1 e).trans
      (add_le_add le_rfl ((product_shift h.cert hd (pos_lt b hp) R.ret r.ret).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (ell_nonneg k)))))
    have hcl' := hcl.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (Level.gain_nonneg n k)))
    have hρ := (subCenterErr_append t A R L B r l ha hb (hl.trans hr.symm)).trans_le
      (pair_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hcr hcl')
    exact local_rho (wnormR_nonneg ..) hs hρ

theorem Context.walk (h : Context S t f g F G)
    (hd : k+d = leafLevel n) (hp : p < 2 ^ d) :
    Law n k 1 (profile S t n b res z k d p x) := by
  induction k generalizing d p x with
  | zero => exact Law.single stats_pos (h.leaf hd hp)
  | succ k ih =>
    have hd' : k+(d+1) = leafLevel n := by omega
    rw [profile]
    refine Law.branch (ih hd' (child_right hp)) (ih hd' (child_left hp)) stats_pos ?_
    rw [profile_top, profile_top]
    exact h.step hd hp b res z x

end

end FalconQ64.Math.FullExpansion.Level
