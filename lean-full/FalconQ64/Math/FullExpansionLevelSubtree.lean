/-
Propagate the concatenated bounds to every actual child, including
the reverse update used only when merging. This proof uses no modulus
on an intermediate virtual value.
-/
import FalconQ64.Math.FullExpansionLevelBlocks

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.WordRange (leaf_center_le)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

theorem RawList.append {l r : List ℤ} (hl : RawList n l) (hr : RawList n r) :
    RawList n (l ++ r) := by
  intro v hv
  exact (List.mem_append.mp hv).elim (hl v) (hr v)

theorem RawList.map {m : ℕ} (hx : ∀ i < m, RawSafe n (x i)) :
    RawList n ((List.range m).map x) := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  exact hx i (List.mem_range.mp hi)

theorem Context.leaf_center (h : Context S t f g F G) (hx : wnorm (width 0) x ≤ 2^20)
    (i : ℕ) (hi : i < width 0) (r : ℤ) (hr : |r| ≤ 6144) : RawSafe n (x i + qGrid r) := by
  have ha := WordRange.raw_of_norm (width 0) (by decide +kernel) x _ hx i hi
  rw [show kappaM (width 0) = 1 from WordRange.kappa_two] at ha
  have hb : (|x i + qGrid r| : ℝ) ≤ (|x i| : ℝ) + 2^63 := by
    exact_mod_cast leaf_center_le (x i) r hr
  unfold RawSafe rawMax
  push_cast
  linarith only [hb,ha,h.kappa.1]

theorem Context.leaf_temps (h : Context S t f g F G) (hd : 0+d = leafLevel n)
    (hr : ∀ i, |res i| ≤ 6144) (ha : Safe 0 (profile S t n b res z 0 d p x)) :
    RawList n (walkTree (fxArith S t) n b res z 0 d p x).temps := by
  have hm := below_width h hd
  have h₀ := h.leaf_center ha.input.le 0 (by decide +kernel) _ (hr (leafCoord n p))
  have h₁ := h.leaf_center ha.input.le 1 (by decide +kernel) _ (hr (leafCoord n p + n/2))
  have r₀ := raw_output hm ha.output.le 0 (by decide +kernel)
  have r₁ := raw_output hm ha.output.le 1 (by decide +kernel)
  intro v hv
  simp only [walkTree, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact r₀
  · exact r₁

theorem correction_bound (h : Core S t f g F G) (hd : k+1+d = leafLevel n) (hp : p < 2^d)
    (hr : wnorm (width k) x < 2^16) :
    ∀ i < width k, |fxCorrect S t (width (k+1)) d p x i| ≤ correctionLimit (width k) := by
  have hu := (mul_le_mul_of_nonneg_right (contract h hd).le
    (show 0 ≤ wnorm (width k) x from wnormR_nonneg ..)).trans_eq (one_mul _)
  exact raw_le ((product_norm h hd hp x).trans (add_le_add (hu.trans hr.le) le_rfl))

set_option maxHeartbeats 800000 in
theorem Machine.subtree (h : Machine S t f g F G) (hd : k+d = leafLevel n) (hp : p < 2^d)
    (hr : ∀ i, |res i| ≤ 6144) (ha : Safe k (profile S t n b res z k d p x)) :
    RawList n (walkTree (fxArith S t) n b res z k d p x).temps := by
  induction k generalizing d p x with
  | zero => exact h.ctx.leaf_temps hd hr ha
  | succ k ih =>
    let w := width k
    let m := width (k+1)
    let st := fxSplit S m x
    let R := walkTree (fxArith S t) n b res z k (d+1) (2*p+1) st.2
    let c := fxCorrect S t m d (pos b d p) R.ret
    let y := update b st.1 c
    let L := walkTree (fxArith S t) n b res z k (d+1) (2*p) y
    let a := undo b L.ret c
    have hd' : k+(d+1) = leafLevel n := by omega
    have hm := below_width h.ctx hd'
    have hsplit := h.split hd ha.input.le
    rw [profile] at ha
    obtain ⟨hR,hL⟩ := ha.children (h.ctx.walk hd' (child_right hp)) (h.ctx.walk hd' (child_left hp))
    have vR : wnorm w R.ret < 2^16 := hR.output
    have vL : wnorm w L.ret < 2^16 := hL.output
    have hc := correction_bound h.ctx.cert hd (pos_lt b hp) vR
    have ha' : ∀ i < w, |a i| ≤ outputLimit w + correctionLimit w := undo_bound b (raw_le vL.le) hc
    have hy : RawList n ((List.range w).map y) := RawList.map (raw_input hm hL.input.le)
    have hu : RawList n ((List.range w).map a) := by
      apply RawList.map
      intro i hi
      have ho : 0 ≤ outputLimit w := rawLimit_nonneg _ (by norm_num)
      apply merge_small hm
      unfold mergeLimit
      exact (ha' i hi).trans (le_add_of_nonneg_right (by positivity))
    have htR := ih hd' (child_right hp) hR
    have htL := ih hd' (child_left hp) hL
    have htC := h.correct hd (pos b d p) vR.le
    have htM := h.merge hd ha' vR.le
    exact (((((hsplit.append htR).append htC).append hy).append htL).append hu).append htM

end

end FalconQ64.Math.FullExpansion.Level
