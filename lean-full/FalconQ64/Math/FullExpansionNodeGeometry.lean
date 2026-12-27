/-
Each actual node location selects two adjacent words in one block.
Both the represented pair and the exact pair use this same indexing.
-/
import FalconQ64.Math.FullExpansionPair

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Node

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Math.Spectrum (slotDiag etaA)
open FalconQ64.Math.FullExpansion.Precision (etaStar)
open FalconQ64.Math.MultiplierError (reprLevel)

noncomputable section

variable {n : ℕ} {f g F G : Poly n}

def index (n d p i : ℕ) := 2 * p * (n / 2 ^ (d + 2)) + 2 * i
def level (f g : Poly n) (d i : ℕ) := idealLevel (slotDiag f g) (n / 2) d i
def maxWeight (m : ℕ) : ℝ := m * sRatio / 4

/-- The sharper root estimate from the self-adjoint transform is used
for all the represented levels, up to and including the leaf level. -/
theorem represented_layout (compact : Bool) (tabs : Expand.Tables)
    (ht : Cert.Twiddle.TwiddleClose tabs.twiddle)
    (hk : KeyCond n f g F G) (d j : ℕ) (hd : d ≤ Spec.Walk.leafLevel n) (hj : j < n / 2) :
    |reprLevel tabs compact f g F G d j - level f g d j| ≤ etaStar n * level f g d j := by
  obtain ⟨L, hN, hlog, hlog2, h1, h9, _⟩ := te_deg_facts n hk.deg
  have hdL : d ≤ L := by unfold Spec.Walk.leafLevel at hd; omega
  have ha : ∀ j < n / 2, 0 < slotDiag f g j := fun j hj =>
    (Spectrum.aMin_pos n).trans_le (Spectrum.slotDiag_bounds hk j hj).1
  obtain ⟨hs, hr⟩ := Precision.means hk
  obtain ⟨hlen, had⟩ := Theorem1.t1_diag_facts tabs.twiddle ht f g F G hk
  have hdiag := Precision.diagonal tabs.twiddle hk
  have hh := Precision.every_level hk.deg d (by omega)
  have h0 := Precision.eta_nonneg n
  have hl : etaA n ≤ 1 / 2 ^ 50 :=
    (Precision.eta_bounds hk.deg).2.1.trans ((Precision.eta_le hk.deg).trans (by norm_num [uT]))
  unfold reprLevel level
  rw [hN] at ha hs hr hlen hdiag hh hj ⊢
  push_cast at hs hr
  have he := tree_error tabs.phase (if compact then 1 else 0) L h1 h9 _ ha hs hr _ (by simp [hlen])
    (te_cur_admitted _ had) _ h0 hl
    (fun i hi => by rw [te_root_cur _ had]; exact hdiag i hi) d hdL j hj
  exact he.trans (mul_le_mul_of_nonneg_right hh.2 (te_idealLevel_pos _ L ha d hdL j hj).le)

theorem represented (tabs : Expand.Tables) (ht : Cert.Twiddle.TwiddleClose tabs.twiddle)
    (hk : KeyCond n f g F G) (d j : ℕ) (hd : d ≤ Spec.Walk.leafLevel n) (hj : j < n / 2) :
    |reprLevel tabs true f g F G d j - level f g d j| ≤ etaStar n * level f g d j :=
  represented_layout true tabs ht hk d j hd hj

theorem location (hk : KeyCond n f g F G) (d p i : ℕ)
    (hd : d < Spec.Walk.leafLevel n) (hp : p < 2 ^ d) (hi : i < n / 2 ^ d / 4) :
    let j := index n d p i
    let x := level f g d j
    let y := level f g d (j + 1)
    j + 1 < n / 2 ∧ 0 < x ∧ 0 < y ∧
    1 ≤ weight x y ∧ weight x y ≤ maxWeight (n / 2 ^ d) := by
  obtain ⟨L, hN, hlog, _, _, _, hnL⟩ := te_deg_facts n hk.deg
  have hdL : d < L := by unfold Spec.Walk.leafLevel at hd; omega
  have ha : ∀ j < n / 2, 0 < slotDiag f g j := fun j hj =>
    (Spectrum.aMin_pos n).trans_le (Spectrum.slotDiag_bounds hk j hj).1
  obtain ⟨hs, hr⟩ := Precision.means hk
  rw [hN] at ha hs hr
  push_cast at hs hr
  obtain ⟨hpos, hsum, hinv⟩ := te_block_inv _ L ha hs hr d hdL.le p hp
  let k := 2 ^ L / 2 ^ d
  have hm : n / 2 ^ d = 2 * k := by
    unfold k
    rw [hnL, Nat.pow_div (by omega) (by norm_num), Nat.pow_div (by omega) (by norm_num),
      show L + 1 - d = L - d + 1 by omega, pow_succ']
  have hw : 2 * (n / 2 ^ (d + 2)) = k := by
    rw [hnL, Nat.pow_div (by omega) (by norm_num)]
    unfold k
    rw [Nat.pow_div (by omega) (by norm_num), ← pow_succ']
    congr 1
    omega
  have hj : 2 * i + 1 < k := by omega
  have hk' : 2 ^ d * k = 2 ^ L := by
    unfold k
    rw [Nat.pow_div (by omega) (by norm_num), ← pow_add, Nat.add_sub_of_le hdL.le]
  have hidx : index n d p i = p * k + 2 * i := by
    unfold index
    rw [← hw]
    ring
  have hj' : p * k + 2 * i + 1 < 2 ^ L := by
    have := Nat.mul_le_mul_right k hp
    rw [Nat.succ_mul, hk'] at this
    omega
  have hpair := block (k := k) (i := 2 * i)
    (fun j => idealLevel (slotDiag f g) (2 ^ L) d (p * k + j)) hpos hsum hinv hj
  dsimp only [level, maxWeight]
  rw [hN, hidx, hm, Nat.cast_mul, Nat.cast_ofNat, Nat.add_assoc (p * k) (2 * i) 1]
  rw [Nat.add_assoc] at hj'
  exact ⟨hj', hpos _ (by omega), hpos _ hj, hpair⟩

end
end FalconQ64.Math.FullExpansion.Node
