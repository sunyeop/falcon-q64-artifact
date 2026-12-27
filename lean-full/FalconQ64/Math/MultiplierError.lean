/-
The stored internal multipliers and the represented tree. This file imports neither
`Math/WalkError.lean` nor `Math/CenterError.lean`; both import it.

Paper:
* `preparation.tex` Table `tab:prep-errors` (internal multiplier `2^-52.04 / 2^-50.88`),
  eq. `prep-recur`, §`sec:expansion-word-ranges`;
* `online.tex` §`sec:online-multiplier` (`J_v = 2 Σ_j |ℓ_j − ℓ̃_j|² A_j/H_j`) and
  §`sec:online-storage` (`J_input`, `J_quot`, `J_proj`, `e_∥`, `e_⊥`, the per-level log
  rounding `β`).
Objects: `Spec.Walk.storedMult` / `idealMult` (the stored complex multiplier
`v̂·direction(slope)` and the ideal `r ζ`), the work array of `Spec.Tree.buildLayout`
(`Spec.Tree.workAt`), `idealLevel`, `slotDiag`.
Python: `checks/kernels/rounded_transfer.py::rounded_geometry`.

`innerJ` is defined here with the body of `Math.WalkError.innerJ`.
-/
import FalconQ64.Spec.Walk
import FalconQ64.Math.Theorem1
import FalconQ64.Math.LevelNumbers
import FalconQ64.Cert.Projection
import FalconQ64.Math.Walk
import FalconQ64.Math.SignerSetup

namespace FalconQ64.Math.MultiplierError

open FalconQ64.Spec FalconQ64.Spec.Expand FalconQ64.Spec.Storage FalconQ64.Cert.Twiddle
open FalconQ64.Spec.KeyDomain (Poly Encoded Matching KeyCond)
open FalconQ64.Math.Spectrum (slotDiag slotMult)
open FalconQ64.Math.Theorem1 (SeedBytes PhaseBounded)
open FalconQ64.Math (nodeErrBound)

/-- The weighted multiplier error of the internal nodes, both polynomial trees and both
conjugates: `J_inner = Σ_v J_v`, `J_v = 2 Σ_j |ℓ_j − ℓ̃_j|² A_j/H_j` (`online.tex` §`sec:online-multiplier`); the
second tree uses the same multipliers up to sign (`walkTree`), hence the factor 4.
(Same body as `Math.WalkError.innerJ`.) -/
noncomputable def innerJ (S : Walk.Tables) (t : ExpandedKey) {n : ℕ} (f g F G : Poly n) : ℝ :=
  4 * ∑ d ∈ Finset.range (Walk.leafLevel n), ∑ p ∈ Finset.range (2 ^ d),
    ∑ i ∈ Finset.range (n / 2 ^ d / 4),
      (((Walk.storedMult S t (n / 2 ^ d) d p i).1 -
          (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).1) ^ 2 +
        ((Walk.storedMult S t (n / 2 ^ d) d p i).2 -
          (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).2) ^ 2) *
      Math.Sensitivity.ratioAH
        (Math.idealLevel (Math.Spectrum.slotDiag f g) (n / 2) d (2 * p * (n / 2 ^ (d + 2)) + 2 * i))
        (Math.idealLevel (Math.Spectrum.slotDiag f g) (n / 2) d (2 * p * (n / 2 ^ (d + 2)) + 2 * i + 1))

/-- The represented level `d` of the key's tree (Q64 words of the work array of
`Spec.Tree.buildLayout` after `d` levels, in real units). -/
noncomputable def reprLevel (tabs : Expand.Tables) (compact : Bool) {n : ℕ} (f g F G : Poly n)
    (d i : ℕ) : ℝ :=
  ((Spec.Tree.workAt tabs.phase (if compact then 1 else 0) (n / 2)
      ((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.map (fun x => (Spec.Tree.checkDiagonal x).1))
      d).getD i 0 : ℝ) / 2 ^ 64

/-! ### Helper lemmas -/

/-- The degree, the root words and the root hypotheses of the tree lemmas for a key of
`SignerSetup` (as in the proof of Theorem `thm:admission`). -/
theorem me_setup {xof : Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {S : Walk.Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
    {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs P S compact raw f g F G h t) :
    ∃ L, n / 2 = 2 ^ L ∧ Nat.log2 n = L + 1 ∧ Nat.log2 (n / 2) = L ∧ 1 ≤ L ∧ L ≤ 9 ∧
      n = 2 ^ (L + 1) ∧
      (Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.length = 2 ^ L ∧
      (∀ x ∈ (Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88) ∧
      Math.Sensitivity.RootMeans (slotDiag f g) L ∧
      0 ≤ Math.Spectrum.eta n ∧ Math.Spectrum.eta n ≤ Math.etaRootBound n ∧
      (∀ i < 2 ^ L, |((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.getD i 0 : ℝ) / 2 ^ 64 -
        slotDiag f g i| ≤ Math.Spectrum.eta n * slotDiag f g i) := by
  have hn := hS.key.deg
  have hK := hS.key
  have hT := hS.twiddle
  obtain ⟨L, hn2, hlog, hlog2, hL1, hL9, hnL⟩ := Math.te_deg_facts n hn
  obtain ⟨hdlen, hadm⟩ := Theorem1.t1_diag_facts tabs.twiddle hT f g F G hK
  set sp := Math.Spectrum.keySpectrum tabs.twiddle f g F G with hsp
  have hN : 0 < n / 2 := by rw [hn2]; positivity
  have ha : ∀ i < n / 2, 0 < slotDiag f g i := by
    intro i hi
    obtain ⟨d1, -, d3⟩ := Math.Spectrum.root_diagonal tabs.twiddle hT hK i hi
    have h0 : 0 ≤ slotDiag f g i := Math.Spectrum.slotDiag_nonneg f g i
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero, sub_zero] at d3
      have hD : (0 : ℝ) < ((sp.diagonal.getD i 0 : ℤ) : ℝ) / 2 ^ 64 := by
        apply div_pos _ (by positivity)
        exact_mod_cast (show (0 : ℤ) < sp.diagonal.getD i 0 by linarith)
      have := abs_pos.mpr hD.ne'
      linarith
  have he0 : 0 ≤ Math.Spectrum.eta n := by
    obtain ⟨-, -, d3⟩ := Math.Spectrum.root_diagonal tabs.twiddle hT hK 0 hN
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (ha 0 hN)
    linarith [abs_nonneg (((sp.diagonal.getD 0 0 : ℤ) : ℝ) / 2 ^ 64 - slotDiag f g 0)]
  have hNr : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hN
  have hS' : ∑ i ∈ Finset.range (n / 2), slotDiag f g i ≤ (n / 2 : ℕ) * 16823 := by
    have hsum := Math.Spectrum.slotDiag_sum hn f g id
    simp only [id] at hsum
    have hSm := Math.KeyCondition.Smean_le hK
    unfold KeyDomain.Smean KeyDomain.Sstar at hSm
    rw [one_div, inv_mul_le_iff₀ hNr] at hSm
    rw [hsum]
    push_cast at hSm
    linarith
  have hT' : ∑ i ∈ Finset.range (n / 2), (12289 : ℝ) ^ 2 / slotDiag f g i ≤ (n / 2 : ℕ) * 16823 := by
    have hsum := Math.Spectrum.slotDiag_sum hn f g (fun x => (12289 : ℝ) ^ 2 / x)
    have hTm := Math.KeyCondition.rootMean_recip_le hK
    unfold KeyDomain.Tmean KeyDomain.Tstar KeyDomain.q at hTm
    rw [one_div, inv_mul_le_iff₀ hNr] at hTm
    rw [hsum]
    push_cast at hTm
    linarith
  rw [hn2] at ha hS' hT'
  push_cast at hS' hT'
  refine ⟨L, hn2, hlog, hlog2, hL1, hL9, hnL, hdlen.trans hn2, hadm, ⟨ha, hS', hT'⟩, he0,
    Math.Spectrum.eta_le_etaRootBound n hn, fun i hi => ?_⟩
  exact (Math.Spectrum.root_diagonal tabs.twiddle hT hK i (by rw [hn2]; exact hi)).2.2

/-- Number of splitting levels: 8 (n = 512), 9 (n = 1024). -/
def levelCount (n : ℕ) : ℕ := if n = 512 then 8 else 9

/-- Numbers of Table `tab:prep-errors` with room for the complex form: a level error
`η ≤ η_root + (levels)·(6.515 u)` gives `η/(1−η) + 16u ≤ 2^-52.04 / 2^-50.88`. -/
theorem me_num (n : ℕ) (hn : n = 512 ∨ n = 1024) (η : ℝ) (h0 : 0 ≤ η)
    (h : η ≤ Math.etaRootBound n + levelCount n * (1303 / 200 * Math.uT)) :
    η / (1 - η) + 16 * Math.uT ≤ nodeErrBound n := by
  have key : ∀ (E B : ℝ) (k : ℕ), η ≤ E → E ≤ 1 / 2 → E / (1 - E) + 16 * Math.uT ≤ B →
      B ≤ (2 : ℝ) ^ (-(k : ℝ) / 100) → η / (1 - η) + 16 * Math.uT ≤ (2 : ℝ) ^ (-(k : ℝ) / 100) := by
    intro E B k hE hE1 hB hBk
    have : η / (1 - η) ≤ E / (1 - E) := by
      exact div_le_div₀ (h0.trans hE) hE (by linarith) (by linarith)
    linarith
  rcases hn with rfl | rfl
  · have hB := FalconQ64.Cert.ExpPoly.le_two_rpow_of_nat 21570 (10 ^ 20) 5204 (by norm_num)
      (by decide +kernel)
    unfold nodeErrBound; rw [ite_eq_left rfl]
    have := key (21196 / 10 ^ 20 + 8 * (1303 / 200 * (1 / 2 ^ 64))) (21570 / 10 ^ 20) 5204
      (by unfold Math.etaRootBound Math.uT levelCount at h; norm_num at h ⊢; linarith) (by norm_num)
      (by unfold Math.uT; norm_num) (by norm_num at hB ⊢; linarith)
    simpa using this
  · have hB := FalconQ64.Cert.ExpPoly.le_two_rpow_of_nat 48183 (10 ^ 20) 5088 (by norm_num)
      (by decide +kernel)
    unfold nodeErrBound; rw [ite_eq_right (by norm_num)]
    have := key (47774 / 10 ^ 20 + 9 * (1303 / 200 * (1 / 2 ^ 64))) (48183 / 10 ^ 20) 5088
      (by unfold Math.etaRootBound Math.uT levelCount at h; norm_num at h ⊢; linarith) (by norm_num)
      (by unfold Math.uT; norm_num) (by norm_num at hB ⊢; linarith)
    simpa using this

/-- The level error of the tree recursion stays within the room of `me_num`. -/
theorem me_eta_le (L : ℕ) (hL9 : L ≤ 9) (e0 : ℝ) (he0 : 0 ≤ e0) (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (hnL : n / 2 = 2 ^ L)
    (he1 : e0 ≤ Math.etaRootBound n) (d : ℕ) (hd : d ≤ L) :
    0 ≤ Math.etaLevel (2 ^ L) e0 d ∧
      Math.etaLevel (2 ^ L) e0 d ≤ Math.etaRootBound n + levelCount n * (1303 / 200 * Math.uT) := by
  have hN : 2 ^ L ≤ 512 := by
    calc 2 ^ L ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hL9
      _ = 512 := by norm_num
  have he1' : e0 ≤ 1 / 2 ^ 50 := le_trans he1 (by
    unfold Math.etaRootBound; rcases hn with rfl | rfl <;> norm_num)
  obtain ⟨h0, h1⟩ := Math.te_etaLevel_le (2 ^ L) hN e0 he0 he1' d (by omega)
  refine ⟨h0, h1.trans ?_⟩
  have hu : 0 < Math.uT := Math.te_uT_pos
  have hdc : d ≤ levelCount n := by
    unfold levelCount
    rcases hn with rfl | rfl
    · have : L = 8 := by
        have h8 : (512 / 2 : ℕ) = 2 ^ 8 := by norm_num
        rw [h8] at hnL; exact (Nat.pow_right_injective (le_refl 2) hnL).symm
      simp; omega
    · simp; omega
  have : (d : ℝ) ≤ levelCount n := by exact_mod_cast hdc
  nlinarith

/-- The root words as the level-0 work array, and its admitted words. -/
theorem me_cur (diag : List ℤ) (L : ℕ) (hlen : diag.length = 2 ^ L)
    (hadm : ∀ x ∈ diag, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88) :
    (diag.map (fun x => (Spec.Tree.checkDiagonal x).1)).length = 2 ^ L ∧
      ∀ x ∈ diag.map (fun x => (Spec.Tree.checkDiagonal x).1), 16 * 2 ^ 64 < x ∧ x < 2 ^ 88 :=
  ⟨by simp [hlen], Math.te_cur_admitted diag hadm⟩

/-- Halving rounds down: the arithmetic child word is within log distance `u/31`. -/
theorem me_word_left (X Y : ℕ) (hx1 : 16 * 2 ^ 64 < X) (hy1 : 16 * 2 ^ 64 < Y) :
    |Real.log ((Spec.TreeNode.pairLeft X Y : ℝ) / 2 ^ 64) -
        Real.log (Math.Sensitivity.arith ((X : ℝ) / 2 ^ 64) ((Y : ℝ) / 2 ^ 64))| ≤ Math.uT / 31 := by
  obtain ⟨l1, l2⟩ := Math.pair_left_error X Y
  have l1' : (0 : ℝ) ≤ ((X : ℝ) + Y) / 2 - (Spec.TreeNode.pairLeft X Y : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr l1; push_cast at this; exact this
  have l2' : ((X : ℝ) + Y) / 2 - (Spec.TreeNode.pairLeft X Y : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr l2; push_cast at this; exact this
  have hX : (16 * 2 ^ 64 : ℝ) < X := by exact_mod_cast hx1
  have hY : (16 * 2 ^ 64 : ℝ) < Y := by exact_mod_cast hy1
  set M := ((X : ℝ) + Y) / 2 with hMdef
  have hM : 16 * 2 ^ 64 < M := by rw [hMdef]; linarith
  have hP : 0 < (Spec.TreeNode.pairLeft X Y : ℝ) := by linarith
  have e : Real.log ((Spec.TreeNode.pairLeft X Y : ℝ) / 2 ^ 64) -
      Real.log (Math.Sensitivity.arith ((X : ℝ) / 2 ^ 64) ((Y : ℝ) / 2 ^ 64)) =
      Real.log ((Spec.TreeNode.pairLeft X Y : ℝ) / M) := by
    rw [← Real.log_div (by positivity) (by unfold Math.Sensitivity.arith; positivity)]
    congr 1
    unfold Math.Sensitivity.arith
    rw [hMdef]
    field_simp
  rw [e]
  have hr : |(Spec.TreeNode.pairLeft X Y : ℝ) / M - 1| ≤ Math.uT / 32 := by
    rw [show (Spec.TreeNode.pairLeft X Y : ℝ) / M - 1 = -((M - Spec.TreeNode.pairLeft X Y) / M) by
      field_simp; ring, abs_neg, abs_div, abs_of_nonneg l1', abs_of_pos (by linarith),
      div_le_iff₀ (by linarith)]
    unfold Math.uT
    linarith
  have := Math.Sensitivity.ip_abs_log_le (div_pos hP (by linarith)) (by unfold Math.uT; norm_num) hr
  refine this.trans ?_
  unfold Math.uT
  norm_num

/-- The harmonic child word (Proposition `prop:newton-work` quotient, rounded product) is within log distance
`6.5313 u`. -/
theorem me_word_right (X Y : ℕ) (hx1 : 16 * 2 ^ 64 < X) (hx2 : X < 2 ^ 88)
    (hy1 : 16 * 2 ^ 64 < Y) (hy2 : Y < 2 ^ 88) :
    |Real.log ((Spec.TreeNode.pairRight X Y : ℝ) / 2 ^ 64) -
        Real.log (Math.Sensitivity.harm ((X : ℝ) / 2 ^ 64) ((Y : ℝ) / 2 ^ 64))| ≤
      65313 / 10000 * Math.uT := by
  have hR' := Math.pair_right_error X Y hx1 hx2 hy1 hy2
  have hR : |(Spec.TreeNode.pairRight X Y : ℝ) - 2 * X * Y / ((X : ℝ) + Y)| <
      13 / 2 * (2 * X * Y / ((X : ℝ) + Y) / 2 ^ 64) + 1 / 2 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hR'; push_cast at this; exact this
  have hX : (16 * 2 ^ 64 : ℝ) < X := by exact_mod_cast hx1
  have hY : (16 * 2 ^ 64 : ℝ) < Y := by exact_mod_cast hy1
  set H := 2 * (X : ℝ) * Y / ((X : ℝ) + Y) with hHdef
  have hH : 16 * 2 ^ 64 < H := by
    rw [hHdef, lt_div_iff₀ (by linarith)]; nlinarith
  obtain ⟨r1, r2⟩ := abs_lt.1 hR
  have hQ : 0 < (Spec.TreeNode.pairRight X Y : ℝ) := by
    have : 13 / 2 * (H / 2 ^ 64) + 1 / 2 < H := by
      have : H / 2 ^ 64 ≤ H / 16 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
      linarith
    linarith
  have e : Real.log ((Spec.TreeNode.pairRight X Y : ℝ) / 2 ^ 64) -
      Real.log (Math.Sensitivity.harm ((X : ℝ) / 2 ^ 64) ((Y : ℝ) / 2 ^ 64)) =
      Real.log ((Spec.TreeNode.pairRight X Y : ℝ) / H) := by
    rw [← Real.log_div (by positivity) (by unfold Math.Sensitivity.harm; positivity)]
    congr 1
    unfold Math.Sensitivity.harm
    rw [hHdef]
    field_simp
  rw [e]
  have hr : |(Spec.TreeNode.pairRight X Y : ℝ) / H - 1| ≤ 209 / 32 * Math.uT := by
    rw [show (Spec.TreeNode.pairRight X Y : ℝ) / H - 1 = ((Spec.TreeNode.pairRight X Y : ℝ) - H) / H by
      field_simp, abs_div, abs_of_pos (show (0 : ℝ) < H by linarith), div_le_iff₀ (by linarith)]
    have h1 : |(Spec.TreeNode.pairRight X Y : ℝ) - H| ≤ 13 / 2 * (H / 2 ^ 64) + 1 / 2 := hR.le
    unfold Math.uT
    have : (1 : ℝ) / 2 ≤ 1 / 32 * (1 / 2 ^ 64) * H := by nlinarith
    have e2 : 209 / 32 * (1 / 2 ^ 64) * H = 13 / 2 * (H / 2 ^ 64) + 1 / 32 * (1 / 2 ^ 64) * H := by ring
    linarith
  have := Math.Sensitivity.ip_abs_log_le (div_pos hQ (by linarith)) (by unfold Math.uT; norm_num) hr
  refine this.trans ?_
  unfold Math.uT
  norm_num

/-- A level split into its blocks: arithmetic children first, then the harmonic ones. -/
theorem me_level_blocks (G : ℕ → ℝ) (L d : ℕ) (hd : d < L) :
    ∑ i ∈ Finset.range (2 ^ L), G i = ∑ b ∈ Finset.range (2 ^ d), ∑ e ∈ Finset.range (2 ^ L / 2 ^ (d + 1)),
      (G (b * (2 * (2 ^ L / 2 ^ (d + 1))) + e) +
        G (b * (2 * (2 ^ L / 2 ^ (d + 1))) + (2 ^ L / 2 ^ (d + 1) + e))) := by
  obtain ⟨hw, hN, hN2⟩ := Math.Sensitivity.block_facts L d hd
  generalize hwd : 2 ^ L / 2 ^ (d + 1) = w at hw hN hN2 ⊢
  rw [show Finset.range (2 ^ L) = Finset.range (2 ^ d * (2 * w)) by rw [hN], Math.Sensitivity.sum_blocks]
  apply Finset.sum_congr rfl; intro b _
  rw [show Finset.range (2 * w) = Finset.range (w + w) by rw [two_mul], Finset.sum_range_add,
    ← Finset.sum_add_distrib]

/-- The arithmetic child word of the work array. -/
theorem me_work_arith (phase : ℕ → ℤ) (c L d : ℕ) (cur : List ℕ) (hd : d < L) (b e : ℕ)
    (hb : b < 2 ^ d) (he : e < 2 ^ L / 2 ^ (d + 1)) :
    (Spec.Tree.workAt phase c (2 ^ L) cur (d + 1)).getD (b * (2 * (2 ^ L / 2 ^ (d + 1))) + e) 0 =
      Spec.TreeNode.pairLeft
        ((Spec.Tree.workAt phase c (2 ^ L) cur d).getD (2 * (b * (2 ^ L / 2 ^ (d + 1)) + e)) 0)
        ((Spec.Tree.workAt phase c (2 ^ L) cur d).getD (2 * (b * (2 ^ L / 2 ^ (d + 1)) + e) + 1) 0) := by
  obtain ⟨hw, hN, -⟩ := Math.Sensitivity.block_facts L d hd
  have hi : b * (2 * (2 ^ L / 2 ^ (d + 1))) + e < 2 ^ L := by
    have : (b + 1) * (2 * (2 ^ L / 2 ^ (d + 1))) ≤ 2 ^ d * (2 * (2 ^ L / 2 ^ (d + 1))) :=
      Nat.mul_le_mul_right _ hb
    nlinarith
  have h := Math.workAt_succ_getD phase c L d cur hd _ hi
  simp only [] at h
  rw [h]
  generalize hwd : 2 ^ L / 2 ^ (d + 1) = w at hw he ⊢
  have h1 : (b * (2 * w) + e) / (2 * w) = b := by
    rw [show b * (2 * w) + e = 2 * w * b + e by ring, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
      add_zero]
  have h2 : (b * (2 * w) + e) % (2 * w) = e := by
    rw [show b * (2 * w) + e = 2 * w * b + e by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, ite_eq_left he, show b * (2 * w) + 2 * e = 2 * (b * w + e) by ring]
  rfl

/-- The harmonic child word of the work array. -/
theorem me_work_harm (phase : ℕ → ℤ) (c L d : ℕ) (cur : List ℕ) (hd : d < L) (b e : ℕ)
    (hb : b < 2 ^ d) (he : e < 2 ^ L / 2 ^ (d + 1)) :
    (Spec.Tree.workAt phase c (2 ^ L) cur (d + 1)).getD
        (b * (2 * (2 ^ L / 2 ^ (d + 1))) + (2 ^ L / 2 ^ (d + 1) + e)) 0 =
      Spec.TreeNode.pairRight
        ((Spec.Tree.workAt phase c (2 ^ L) cur d).getD (2 * (b * (2 ^ L / 2 ^ (d + 1)) + e)) 0)
        ((Spec.Tree.workAt phase c (2 ^ L) cur d).getD (2 * (b * (2 ^ L / 2 ^ (d + 1)) + e) + 1) 0) := by
  obtain ⟨hw, hN, -⟩ := Math.Sensitivity.block_facts L d hd
  have hi : b * (2 * (2 ^ L / 2 ^ (d + 1))) + (2 ^ L / 2 ^ (d + 1) + e) < 2 ^ L := by
    have : (b + 1) * (2 * (2 ^ L / 2 ^ (d + 1))) ≤ 2 ^ d * (2 * (2 ^ L / 2 ^ (d + 1))) :=
      Nat.mul_le_mul_right _ hb
    nlinarith
  have h := Math.workAt_succ_getD phase c L d cur hd _ hi
  simp only [] at h
  rw [h]
  generalize hwd : 2 ^ L / 2 ^ (d + 1) = w at hw he ⊢
  have h1 : (b * (2 * w) + (w + e)) / (2 * w) = b := by
    rw [show b * (2 * w) + (w + e) = 2 * w * b + (w + e) by ring, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), add_zero]
  have h2 : (b * (2 * w) + (w + e)) % (2 * w) = w + e := by
    rw [show b * (2 * w) + (w + e) = 2 * w * b + (w + e) by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
  have h3 : ¬ (w + e < w) := by omega
  rw [h1, h2, ite_eq_right h3, show w + e - w = e by omega, show b * (2 * w) + 2 * e = 2 * (b * w + e) by ring]
  rfl

/-- (a) Every represented entry is positive and within relative error `2^-52.04 / 2^-50.88`
of the ideal entry (`tree_error` with the root error of `Math/Spectrum.lean`). -/
theorem repr_level_close {xof : Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {S : Walk.Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
    {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (d i : ℕ) (hd : d ≤ Nat.log2 (n / 2)) (hi : i < n / 2) :
    0 < reprLevel tabs compact f g F G d i ∧
      |reprLevel tabs compact f g F G d i / Math.idealLevel (slotDiag f g) (n / 2) d i - 1| ≤
        nodeErrBound n := by
  have hn := hS.key.deg
  obtain ⟨L, hn2, -, hlog2, hL1, hL9, -, hlen, hadm, hR, he0, he1, hroot⟩ := me_setup hS
  rw [hlog2] at hd
  rw [hn2] at hi
  unfold reprLevel
  rw [hn2]
  obtain ⟨hcur, hcadm⟩ := me_cur _ L hlen hadm
  have hroot' : ∀ i < 2 ^ L, |(((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.map
      (fun x => (Spec.Tree.checkDiagonal x).1)).getD i 0 : ℝ) / 2 ^ 64 - slotDiag f g i| ≤
      Math.Spectrum.eta n * slotDiag f g i := fun i hi => by
    rw [Math.te_root_cur _ hadm i]; exact hroot i hi
  have he1' : Math.Spectrum.eta n ≤ 1 / 2 ^ 50 := le_trans he1 (by
    unfold Math.etaRootBound; rcases hn with h | h <;> rw [h] <;> norm_num)
  have hT := Math.tree_error tabs.phase (if compact then 1 else 0) L hL1 hL9 (slotDiag f g) hR.pos
    hR.mean hR.recip_mean _ hcur hcadm _ he0 he1' hroot' d hd i hi
  obtain ⟨hlW, hadmW⟩ := Math.workAt_admitted tabs.phase (if compact then 1 else 0) L _ hcur hcadm d hd
  set W := Spec.Tree.workAt tabs.phase (if compact then 1 else 0) (2 ^ L)
    ((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.map (fun x => (Spec.Tree.checkDiagonal x).1)) d
  have hWi : 16 * 2 ^ 64 < W.getD i 0 := by
    apply (hadmW _ _).1; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hpos : (0 : ℝ) < (W.getD i 0 : ℝ) / 2 ^ 64 := by
    apply div_pos _ (by positivity); exact_mod_cast (show 0 < W.getD i 0 by omega)
  have hI : 0 < Math.idealLevel (slotDiag f g) (2 ^ L) d i :=
    (Math.te_idealLevel_pos _ L hR.pos d hd) i hi
  obtain ⟨hη0, hη⟩ := me_eta_le L hL9 _ he0 n hn hn2 he1 d hd
  have hnum := me_num n hn _ hη0 hη
  have hfr : Math.etaLevel (2 ^ L) (Math.Spectrum.eta n) d ≤ nodeErrBound n := by
    have hη1 : Math.etaLevel (2 ^ L) (Math.Spectrum.eta n) d ≤ 1 / 2 := by
      have : Math.etaRootBound n + levelCount n * (1303 / 200 * Math.uT) ≤ 1 / 2 := by
        unfold Math.etaRootBound Math.uT levelCount; rcases hn with h | h <;> rw [h] <;> norm_num
      linarith
    have : Math.etaLevel (2 ^ L) (Math.Spectrum.eta n) d ≤
        Math.etaLevel (2 ^ L) (Math.Spectrum.eta n) d / (1 - Math.etaLevel (2 ^ L) (Math.Spectrum.eta n) d) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have : (0 : ℝ) ≤ 16 * Math.uT := by have := Math.te_uT_pos; positivity
    linarith
  refine ⟨hpos, ?_⟩
  rw [show (W.getD i 0 : ℝ) / 2 ^ 64 / Math.idealLevel (slotDiag f g) (2 ^ L) d i - 1 =
      ((W.getD i 0 : ℝ) / 2 ^ 64 - Math.idealLevel (slotDiag f g) (2 ^ L) d i) /
        Math.idealLevel (slotDiag f g) (2 ^ L) d i by field_simp]
  rw [abs_div, abs_of_pos hI, div_le_iff₀ hI]
  exact hT.trans (mul_le_mul_of_nonneg_right hfr hI.le)

/-- (b) Log-ℓ2 distance of the represented root diagonal from the ideal one (the relative ℓ2
bound `logErr` 2^-52.49 / 2^-51.30, converted to logarithms). -/
theorem repr_root_log {xof : Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {S : Walk.Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
    {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs P S compact raw f g F G h t) :
    Real.sqrt (∑ i ∈ Finset.range (n / 2),
      (Real.log (reprLevel tabs compact f g F G 0 i) - Real.log (slotDiag f g i)) ^ 2) ≤
      if n = 512 then (2 : ℝ) ^ (-(5248 : ℝ) / 100) else (2 : ℝ) ^ (-(5129 : ℝ) / 100) := by
  have hn := hS.key.deg
  obtain ⟨L, hn2, -, -, -, -, -, hlen, hadm, hR, -, -, -⟩ := me_setup hS
  have hlog := Math.Spectrum.root_diagonal_log tabs.twiddle hS.twiddle hS.key
  have hsum : ∑ i ∈ Finset.range (n / 2),
      (Real.log (reprLevel tabs compact f g F G 0 i) - Real.log (slotDiag f g i)) ^ 2 =
      ∑ j ∈ Finset.range (n / 2),
        Real.log (((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.getD j 0 : ℝ) / 2 ^ 64 /
          slotDiag f g j) ^ 2 := by
    apply Finset.sum_congr rfl; intro i hi
    have hi' := Finset.mem_range.1 hi
    have hD := (Math.Spectrum.root_diagonal tabs.twiddle hS.twiddle hS.key i hi').1
    have hDp : (0 : ℝ) < ((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.getD i 0 : ℝ) / 2 ^ 64 := by
      apply div_pos _ (by positivity); exact_mod_cast (show (0 : ℤ) < _ by linarith)
    have ha : 0 < slotDiag f g i := hR.pos i (by rw [← hn2]; exact hi')
    have hr : reprLevel tabs compact f g F G 0 i =
        ((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.getD i 0 : ℝ) / 2 ^ 64 := by
      unfold reprLevel
      rw [show Spec.Tree.workAt tabs.phase (if compact then 1 else 0) (n / 2)
        ((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.map (fun x => (Spec.Tree.checkDiagonal x).1)) 0 =
        (Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.map (fun x => (Spec.Tree.checkDiagonal x).1) from rfl,
        Math.te_root_cur _ hadm i]
    rw [hr, Real.log_div hDp.ne' ha.ne']
  rw [hsum]
  refine hlog.trans ?_
  rcases hn with h | h
  · subst h
    rw [ite_eq_left rfl]
    refine Math.Spectrum.logErr_512.trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  · subst h
    rw [ite_eq_right (by norm_num)]
    refine Math.Spectrum.logErr_1024.trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- (c) Per-level log rounding `β`: one level of the represented tree is the
arithmetic/harmonic children of the previous represented level up to log-ℓ2 distance
`β = 7 u sqrt(N/2)` (halving rounds down; harmonic child `s + round(s ρ)` with the quotient
of Proposition `prop:newton-work`). -/
theorem repr_level_step {xof : Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {S : Walk.Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
    {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (d : ℕ) (hd : d < Nat.log2 (n / 2)) :
    Real.sqrt (∑ i ∈ Finset.range (n / 2),
      (Real.log (reprLevel tabs compact f g F G (d + 1) i) -
        Real.log (Math.Sensitivity.childStep (reprLevel tabs compact f g F G d) (n / 2) d i)) ^ 2) ≤
      Math.Sensitivity.levelLogRound (n / 2) := by
  have hn := hS.key.deg
  obtain ⟨L, hn2, -, hlog2, hL1, hL9, -, hlen, hadm, hR, -, -, -⟩ := me_setup hS
  rw [hlog2] at hd
  obtain ⟨hcur, hcadm⟩ := me_cur _ L hlen hadm
  have hrep : ∀ d' i, reprLevel tabs compact f g F G d' i =
      ((Spec.Tree.workAt tabs.phase (if compact then 1 else 0) (2 ^ L)
        ((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.map (fun x => (Spec.Tree.checkDiagonal x).1))
        d').getD i 0 : ℝ) / 2 ^ 64 := by
    intro d' i; unfold reprLevel; rw [hn2]
  obtain ⟨hlW, hadmW⟩ := Math.workAt_admitted tabs.phase (if compact then 1 else 0) L _ hcur hcadm d hd.le
  have hget : ∀ k < 2 ^ L, 16 * 2 ^ 64 < (Spec.Tree.workAt tabs.phase (if compact then 1 else 0) (2 ^ L)
        ((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.map (fun x => (Spec.Tree.checkDiagonal x).1))
        d).getD k 0 ∧ (Spec.Tree.workAt tabs.phase (if compact then 1 else 0) (2 ^ L)
        ((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.map (fun x => (Spec.Tree.checkDiagonal x).1))
        d).getD k 0 < 2 ^ 88 := fun k hk => by
    apply hadmW; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  obtain ⟨hw, hN, hN2⟩ := Math.Sensitivity.block_facts L d hd
  set K := (Math.uT / 31) ^ 2 + (65313 / 10000 * Math.uT) ^ 2 with hK
  have hsum : ∑ i ∈ Finset.range (2 ^ L), (Real.log (reprLevel tabs compact f g F G (d + 1) i) -
      Real.log (Math.Sensitivity.childStep (reprLevel tabs compact f g F G d) (2 ^ L) d i)) ^ 2 ≤
      ((2 ^ L / 2 : ℕ) : ℝ) * K := by
    rw [me_level_blocks _ L d hd]
    calc _ ≤ ∑ b ∈ Finset.range (2 ^ d), ∑ e ∈ Finset.range (2 ^ L / 2 ^ (d + 1)), K := by
          apply Finset.sum_le_sum; intro b hb; apply Finset.sum_le_sum; intro e he
          have hb' := Finset.mem_range.1 hb
          have he' := Finset.mem_range.1 he
          have hidx : 2 * (b * (2 ^ L / 2 ^ (d + 1)) + e) + 1 < 2 ^ L := by
            have : (b + 1) * (2 ^ L / 2 ^ (d + 1)) ≤ 2 ^ d * (2 ^ L / 2 ^ (d + 1)) :=
              Nat.mul_le_mul_right _ hb'
            have : 2 ^ d * (2 ^ L / 2 ^ (d + 1)) * 2 = 2 ^ L := by
              rw [show 2 ^ d * (2 ^ L / 2 ^ (d + 1)) * 2 = 2 ^ d * (2 * (2 ^ L / 2 ^ (d + 1))) by ring]; exact hN
            nlinarith
          obtain ⟨a1, a2⟩ := hget (2 * (b * (2 ^ L / 2 ^ (d + 1)) + e)) (by omega)
          obtain ⟨b1, b2⟩ := hget _ hidx
          rw [Math.Sensitivity.cs_arith _ _ d b e _ rfl hw he',
            Math.Sensitivity.cs_harm _ _ d b e _ rfl hw he']
          simp only [hrep]
          rw [me_work_arith _ _ L d _ hd b e hb' he', me_work_harm _ _ L d _ hd b e hb' he']
          have t1 := me_word_left _ _ a1 b1
          have t2 := me_word_right _ _ a1 a2 b1 b2
          have s1 := pow_le_pow_left₀ (abs_nonneg _) t1 2
          have s2 := pow_le_pow_left₀ (abs_nonneg _) t2 2
          rw [sq_abs] at s1 s2
          rw [hK]
          exact add_le_add s1 s2
      _ = ((2 ^ L / 2 : ℕ) : ℝ) * K := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← hN2]; push_cast; ring
  rw [hn2]
  apply (Real.sqrt_le_left (by unfold Math.Sensitivity.levelLogRound; positivity)).2
  apply hsum.trans
  rw [Math.Sensitivity.levelLogRound, mul_pow, Real.sq_sqrt (by positivity)]
  calc ((2^L/2:ℕ):ℝ) * K ≤ ((2^L/2:ℕ):ℝ) * (7*(1/2^64))^2 :=
          mul_le_mul_of_nonneg_left (by norm_num [hK, Math.uT]) (by positivity)
       _ = _ := by ring

/-! ### Helpers for `stored_mult_complex_error` and `inner_J_le`: one stored multiplier -/

theorem me_quot_fin (T p0 sg : ℝ) (hsg : |sg| = 1) (_hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (h1 : -(1 + 12 * p0) < T - 2 ^ 64 * p0) (h2 : T - 2 ^ 64 * p0 < 2 * p0) :
    |sg * T / 2 ^ 64 - sg * p0| ≤ 13 * Math.uT := by
  have e : sg * T / 2 ^ 64 - sg * p0 = sg * ((T - 2 ^ 64 * p0) / 2 ^ 64) := by field_simp
  rw [e, abs_mul, hsg, one_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64),
    div_le_iff₀ (by positivity)]
  have : 13 * Math.uT * 2 ^ 64 = 13 := by unfold Math.uT; field_simp
  rw [this, abs_le]; constructor <;> linarith

/-- Proposition `prop:newton-work` in signed form: the computed signed ratio is within `13u` of the signed ratio
`p'` of the represented words (`−(1+12|p'|)u < ρ − p' < 2|p'|u` in magnitude). -/
theorem me_quot (X Y : ℕ) (hx1 : 16 * 2 ^ 64 < X) (hx2 : X < 2 ^ 88) (hy1 : 16 * 2 ^ 64 < Y)
    (hy2 : Y < 2 ^ 88) :
    |(if X < Y then -1 else 1 : ℝ) * (Spec.TreeNode.pairRatio X Y : ℝ) / 2 ^ 64 -
        ((X : ℝ) - Y) / ((X : ℝ) + Y)| ≤ 13 * Math.uT := by
  have hu : 0 < Math.uT := Math.te_uT_pos
  have hs : (0 : ℝ) < (X : ℝ) + Y := by positivity
  rcases lt_trichotomy X Y with hxy | hxy | hxy
  · have hb := Math.pair_rounding_bound X Y hx1 hx2 hy1 hy2 (ne_of_lt hxy)
    rw [max_eq_right hxy.le, min_eq_left hxy.le] at hb
    have h1 : -(1 + 12 * (((Y : ℝ) - X) / ((X : ℝ) + Y))) <
        (Spec.TreeNode.pairRatio X Y : ℝ) - 2 ^ 64 * (((Y : ℝ) - X) / ((X : ℝ) + Y)) := by
      have := (Rat.cast_lt (K := ℝ)).mpr hb.1; push_cast at this; rw [mul_div_assoc] at this; exact this
    have h2 : (Spec.TreeNode.pairRatio X Y : ℝ) - 2 ^ 64 * (((Y : ℝ) - X) / ((X : ℝ) + Y)) <
        2 * (((Y : ℝ) - X) / ((X : ℝ) + Y)) := by
      have := (Rat.cast_lt (K := ℝ)).mpr hb.2; push_cast at this; rw [mul_div_assoc] at this; exact this
    have hp0 : (0 : ℝ) ≤ ((Y : ℝ) - X) / ((X : ℝ) + Y) := by
      apply div_nonneg _ hs.le; have : (X : ℝ) < Y := by exact_mod_cast hxy
      linarith
    have e : ((X : ℝ) - Y) / ((X : ℝ) + Y) = (-1) * (((Y : ℝ) - X) / ((X : ℝ) + Y)) := by ring
    rw [ite_eq_left hxy, e]
    have hp1 : ((Y : ℝ) - X) / ((X : ℝ) + Y) ≤ 1 := by
      rw [div_le_one hs]; linarith [(Nat.cast_nonneg X : (0:ℝ) ≤ X)]
    exact me_quot_fin _ _ _ (by norm_num) hp0 hp1 h1 h2
  · subst hxy
    rw [Math.pair_ratio_eq_zero X hx1 hx2]
    simp only [lt_irrefl, ite_false, Nat.cast_zero, mul_zero, zero_div, sub_self, abs_zero]
    positivity
  · have hb := Math.pair_rounding_bound X Y hx1 hx2 hy1 hy2 (ne_of_gt hxy)
    rw [max_eq_left hxy.le, min_eq_right hxy.le] at hb
    have h1 : -(1 + 12 * (((X : ℝ) - Y) / ((X : ℝ) + Y))) <
        (Spec.TreeNode.pairRatio X Y : ℝ) - 2 ^ 64 * (((X : ℝ) - Y) / ((X : ℝ) + Y)) := by
      have := (Rat.cast_lt (K := ℝ)).mpr hb.1; push_cast at this; rw [mul_div_assoc] at this; exact this
    have h2 : (Spec.TreeNode.pairRatio X Y : ℝ) - 2 ^ 64 * (((X : ℝ) - Y) / ((X : ℝ) + Y)) <
        2 * (((X : ℝ) - Y) / ((X : ℝ) + Y)) := by
      have := (Rat.cast_lt (K := ℝ)).mpr hb.2; push_cast at this; rw [mul_div_assoc] at this; exact this
    have hp0 : (0 : ℝ) ≤ ((X : ℝ) - Y) / ((X : ℝ) + Y) := by
      apply div_nonneg _ hs.le; have : (Y : ℝ) < X := by exact_mod_cast hxy
      linarith
    have e : ((X : ℝ) - Y) / ((X : ℝ) + Y) = 1 * (((X : ℝ) - Y) / ((X : ℝ) + Y)) := by ring
    have hp1 : ((X : ℝ) - Y) / ((X : ℝ) + Y) ≤ 1 := by
      rw [div_le_one hs]; linarith [(Nat.cast_nonneg Y : (0:ℝ) ≤ Y)]
    rw [ite_eq_right (by omega), e]
    exact me_quot_fin _ _ _ (by norm_num) hp0 hp1 h1 h2

/-- The phase word `PHASE = (P + 2^31) >> 32` is within `u/2` of `κ̂` when `P = ⌊2^96 κ̂⌋`
(sharper than `phase_close`'s `u/4 + u/2` because the rounding and the floor share one grid). -/
theorem me_phase64 (Pw : ℤ) (κ : ℝ) (h1 : (Pw : ℝ) ≤ 2 ^ 96 * κ) (h2 : 2 ^ 96 * κ ≤ (Pw : ℝ) + 1) :
    |(Cert.Projection.phase64 Pw : ℝ) / 2 ^ 64 - κ| ≤ Math.uT / 2 := by
  have hM : (0 : ℤ) < 2 ^ 32 := by positivity
  have e := Int.emod_add_mul_ediv (Pw + 2 ^ 31) (2 ^ 32)
  have r0 := Int.emod_nonneg (Pw + 2 ^ 31) hM.ne'
  have r1 := Int.emod_lt_of_pos (Pw + 2 ^ 31) hM
  unfold Cert.Projection.phase64
  set q := (Pw + 2 ^ 31) / 2 ^ 32
  set r := (Pw + 2 ^ 31) % 2 ^ 32
  have r1' : r ≤ 2 ^ 32 - 1 := by omega
  have e' : (r : ℝ) + 2 ^ 32 * q = Pw + 2 ^ 31 := by exact_mod_cast e
  have r0' : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have r1'' : (r : ℝ) ≤ 2 ^ 32 - 1 := by exact_mod_cast r1'
  have key : (q : ℝ) / 2 ^ 64 - κ = (2 ^ 32 * (q : ℝ) - 2 ^ 96 * κ) / 2 ^ 96 := by
    field_simp
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 96), div_le_iff₀ (by positivity), abs_le]
  unfold Math.uT
  constructor <;> nlinarith

/-- Minkowski in the plane. -/
theorem me_mink2 (p1 p2 q1 q2 : ℝ) :
    Real.sqrt ((p1 + q1) ^ 2 + (p2 + q2) ^ 2) ≤ Real.sqrt (p1 ^ 2 + p2 ^ 2) + Real.sqrt (q1 ^ 2 + q2 ^ 2) := by
  have hP := Real.sqrt_nonneg (p1 ^ 2 + p2 ^ 2)
  have hQ := Real.sqrt_nonneg (q1 ^ 2 + q2 ^ 2)
  have hP2 := Real.sq_sqrt (show 0 ≤ p1 ^ 2 + p2 ^ 2 by positivity)
  have hQ2 := Real.sq_sqrt (show 0 ≤ q1 ^ 2 + q2 ^ 2 by positivity)
  have hcs : (p1 * q1 + p2 * q2) ^ 2 ≤ (Real.sqrt (p1 ^ 2 + p2 ^ 2) * Real.sqrt (q1 ^ 2 + q2 ^ 2)) ^ 2 := by
    rw [mul_pow, hP2, hQ2]; nlinarith [sq_nonneg (p1 * q2 - p2 * q1)]
  have hle : p1 * q1 + p2 * q2 ≤ Real.sqrt (p1 ^ 2 + p2 ^ 2) * Real.sqrt (q1 ^ 2 + q2 ^ 2) := by
    have := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hP hQ)] at this
    exact le_trans (le_abs_self _) this
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

/-- One stored multiplier `v (1, b)` against the ideal `r (x, y)` (unit `(x, y)`): splitting `v`
at `ρ κ̂` (`κ̂ = (x + b y)/(1 + b²)`, the projection coefficient) gives a ratio part `|ρ − r|`, a
part along `(1, b)` and a part across it (online.tex `e_∥`, `e_⊥`). -/
theorem me_geom (v b x y r ρ : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    Real.sqrt ((v - r * x) ^ 2 + (v * b - r * y) ^ 2) ≤
      |ρ - r| + Real.sqrt ((Real.sqrt (1 + b ^ 2) * (v - ρ * ((x + b * y) / (1 + b ^ 2)))) ^ 2 +
        (r * (y - b * x) / Real.sqrt (1 + b ^ 2)) ^ 2) := by
  have hb2 : 0 < 1 + b ^ 2 := by positivity
  have hs2 : Real.sqrt (1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt hb2.le
  have hs0 : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.2 hb2
  set κ := (x + b * y) / (1 + b ^ 2) with hκ
  set γ := (y - b * x) / (1 + b ^ 2) with hγ
  have e1 : v - r * x = (ρ - r) * κ + ((v - ρ * κ) + r * b * γ) := by
    rw [hκ, hγ]; field_simp; ring
  have e2 : v * b - r * y = (ρ - r) * κ * b + (b * (v - ρ * κ) - r * γ) := by
    rw [hκ, hγ]; field_simp; ring
  rw [e1, e2]
  refine le_trans (me_mink2 _ _ _ _) (add_le_add ?_ (le_of_eq ?_))
  · have hcs : (x + b * y) ^ 2 ≤ 1 + b ^ 2 := by
      have : (x + b * y) ^ 2 + (y - b * x) ^ 2 = 1 + b ^ 2 := by linear_combination (1 + b ^ 2) * hxy
      nlinarith [sq_nonneg (y - b * x)]
    have hp : ((ρ - r) * κ) ^ 2 + ((ρ - r) * κ * b) ^ 2 ≤ (ρ - r) ^ 2 := by
      have e : ((ρ - r) * κ) ^ 2 + ((ρ - r) * κ * b) ^ 2 = (ρ - r) ^ 2 * ((x + b * y) ^ 2 / (1 + b ^ 2)) := by
        rw [hκ]; field_simp
      rw [e]
      have : (x + b * y) ^ 2 / (1 + b ^ 2) ≤ 1 := by rw [div_le_one hb2]; exact hcs
      nlinarith [sq_nonneg (ρ - r)]
    calc Real.sqrt (((ρ - r) * κ) ^ 2 + ((ρ - r) * κ * b) ^ 2) ≤ Real.sqrt ((ρ - r) ^ 2) :=
          Real.sqrt_le_sqrt hp
      _ = |ρ - r| := Real.sqrt_sq_eq_abs _
  · congr 1
    rw [mul_pow, div_pow, hs2, hγ]
    field_simp
    ring

/-- The stored direction in the selected axis order (the projection witness): `(x, y)` the unit
phase, `b` the slope; at slot `1` (degree four) the slope is exact (`S 1 = −2^64`). -/
theorem me_dir (P : ℕ → ℤ) (S : Walk.Tables) (hW : Cert.Projection.ProjectionWitness P S.slope)
    (h1 : S.slope 1 = -2 ^ 64) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < 512) :
    ∃ x y b : ℝ, x ^ 2 + y ^ 2 = 1 ∧ |b| ≤ 1 ∧ |y - b * x| ≤ 491 / 1000 * Math.uT ∧
      (P j : ℝ) ≤ 2 ^ 96 * ((x + b * y) / (1 + b ^ 2)) ∧
      2 ^ 96 * ((x + b * y) / (1 + b ^ 2)) ≤ (P j : ℝ) + 1 ∧ (j = 1 → y - b * x = 0) ∧
      ∀ v r : ℝ,
        ((if Walk.swapped S j then ((S.slope (j ^^^ 1) : ℝ) / 2 ^ 64 * v, v)
            else (v, -((S.slope j : ℝ) / 2 ^ 64) * v)).1 - r * Real.cos (Walk.theta j)) ^ 2 +
          ((if Walk.swapped S j then ((S.slope (j ^^^ 1) : ℝ) / 2 ^ 64 * v, v)
            else (v, -((S.slope j : ℝ) / 2 ^ 64) * v)).2 - r * Real.sin (Walk.theta j)) ^ 2 =
        (v - r * x) ^ 2 + (v * b - r * y) ^ 2 := by
  obtain ⟨hb, hy, hp1, hp2⟩ := hW j hj1 hj2
  refine ⟨Cert.Projection.phaseX S.slope j, Cert.Projection.phaseY S.slope j,
    Cert.Projection.slopeB S.slope j, ?_, hb, by unfold Math.uT; exact hy, hp1, hp2, ?_, ?_⟩
  · unfold Cert.Projection.phaseX Cert.Projection.phaseY Cert.Projection.trig Cert.Projection.xCol
      Cert.Projection.yCol
    cases Cert.Projection.direct S.slope j <;> simp [Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq]
  · intro hj
    subst hj
    have hd : Cert.Projection.direct S.slope 1 = true := by
      unfold Cert.Projection.direct; rw [h1]; decide
    have htw : Spec.Spectrum.twiddleNum 1 = 256 := by decide +kernel
    unfold Cert.Projection.phaseX Cert.Projection.phaseY Cert.Projection.trig Cert.Projection.xCol
      Cert.Projection.yCol Cert.Projection.slopeB Cert.Projection.slopeNum
    simp only [hd, ite_true, htw, h1]
    have hπ : Real.pi * ((256 : ℕ) : ℝ) / 1024 = Real.pi / 4 := by push_cast; ring
    simp only [hπ, Real.cos_pi_div_four, Real.sin_pi_div_four]
    norm_num
  · intro v r
    by_cases hs : Walk.swapped S j
    · have hd : Cert.Projection.direct S.slope j = false := by
        have hs' := hs
        unfold Walk.swapped at hs'
        unfold Cert.Projection.direct
        rcases hs' with h | h
        · simp; intro; omega
        · simp; intro; omega
      rw [ite_eq_left hs]
      unfold Cert.Projection.phaseX Cert.Projection.phaseY Cert.Projection.trig Cert.Projection.xCol
        Cert.Projection.yCol Cert.Projection.slopeB Cert.Projection.slopeNum Walk.theta
      simp only [hd, Bool.false_eq_true, ite_false, one_ne_zero, ite_true]
      ring
    · have hd : Cert.Projection.direct S.slope j = true := by
        have hs' := hs
        unfold Walk.swapped at hs'
        push Not at hs'
        unfold Cert.Projection.direct
        simp; exact ⟨by omega, by omega⟩
      rw [ite_eq_right hs]
      unfold Cert.Projection.phaseX Cert.Projection.phaseY Cert.Projection.trig Cert.Projection.xCol
        Cert.Projection.yCol Cert.Projection.slopeB Cert.Projection.slopeNum Walk.theta
      simp only [hd, ite_true, one_ne_zero, ite_false]
      push_cast
      ring

theorem me_sqrt2 : Real.sqrt 2 ≤ 1415 / 1000 := by
  rw [show (2 : ℝ) = Real.sqrt 2 ^ 2 from (Real.sq_sqrt (by norm_num)).symm] at *
  rw [Real.sqrt_le_left (by norm_num)]
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

theorem me_cell (b : Bool) :
    (2 : ℝ) ^ (if b then 1 else 0) * Math.uT / 2 = if b then Math.uT else Math.uT / 2 := by
  cases b <;> simp

theorem me_upow : (2 : ℝ) ^ (-(64 : ℤ)) = Math.uT := by
  unfold Math.uT; rw [zpow_neg]; norm_num

set_option maxHeartbeats 1600000 in
/-- One internal node `(d, p)`, child slot `i`: the stored complex multiplier against the ideal
`r ζ` splits into the ratio error `|ρ − r|` (`ρ` the computed signed ratio), a part along the
stored direction (`e_∥`) and a part across it (`e_⊥`, zero at degree four); `ρ` is within
`η/(1−η) + 2u` of `r` and within `u·max(1, 2|p'|)` of the signed ratio `p'` of the
represented pair (Proposition `prop:newton-work`). -/
theorem me_node {xof : Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {S : Walk.Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
    {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (d p i : ℕ) (hd : d < Walk.leafLevel n) (hp : p < 2 ^ d) (hi : i < n / 2 ^ d / 4) :
    ∃ ρ epar eperp : ℝ,
      Real.sqrt (((Walk.storedMult S t (n / 2 ^ d) d p i).1 -
          (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).1) ^ 2 +
        ((Walk.storedMult S t (n / 2 ^ d) d p i).2 -
          (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).2) ^ 2) ≤
        |ρ - Math.Sensitivity.signedRatio
            (Math.idealLevel (slotDiag f g) (n / 2) d (2 * p * (n / 2 ^ (d + 2)) + 2 * i))
            (Math.idealLevel (slotDiag f g) (n / 2) d (2 * p * (n / 2 ^ (d + 2)) + 2 * i + 1))| +
          Real.sqrt (epar ^ 2 + eperp ^ 2) ∧
      |ρ - Math.Sensitivity.signedRatio
            (Math.idealLevel (slotDiag f g) (n / 2) d (2 * p * (n / 2 ^ (d + 2)) + 2 * i))
            (Math.idealLevel (slotDiag f g) (n / 2) d (2 * p * (n / 2 ^ (d + 2)) + 2 * i + 1))| ≤
        Math.etaLevel (n / 2) (Math.Spectrum.eta n) d /
          (1 - Math.etaLevel (n / 2) (Math.Spectrum.eta n) d) + 13 * Math.uT ∧
      |ρ - Math.Sensitivity.signedRatio
            (reprLevel tabs compact f g F G d (2 * p * (n / 2 ^ (d + 2)) + 2 * i))
            (reprLevel tabs compact f g F G d (2 * p * (n / 2 ^ (d + 2)) + 2 * i + 1))| ≤
        13 * (2 : ℝ) ^ (-(64 : ℤ)) ∧
      |epar| ≤ Math.Sensitivity.eParallel compact ∧
      |eperp| ≤ (if d + 1 = Nat.log2 (n / 2) then 0 else (2 : ℝ) ^ (-(64 : ℤ)) / 2) := by
  have hn := hS.key.deg
  obtain ⟨L, hn2, hlog, hlog2, hL1, hL9, hnL, hlen, hadm, hR, he0, he1, hroot⟩ := me_setup hS
  have hdL : d < L := by unfold Walk.leafLevel at hd; omega
  have hw1 : n / 2 ^ d / 4 = 2 ^ L / 2 ^ (d + 1) := by
    rw [hnL, Nat.div_div_eq_div_mul, show 2 ^ d * 4 = 2 ^ (d + 2) by ring,
      Nat.pow_div (by omega) (by norm_num), Nat.pow_div (by omega) (by norm_num)]
    congr 1; omega
  have hw2 : n / 2 ^ (d + 2) = 2 ^ L / 2 ^ (d + 1) := by
    rw [hnL, Nat.pow_div (by omega) (by norm_num), Nat.pow_div (by omega) (by norm_num)]
    congr 1; omega
  obtain ⟨hw, hN, hN2⟩ := Math.Sensitivity.block_facts L d hdL
  rw [hw1] at hi
  rw [hlog2, hw2, hn2]
  have hu : 0 < Math.uT := Math.te_uT_pos
  rw [me_upow]
  -- the work array and the pair words
  obtain ⟨hcur, hcadm⟩ := me_cur _ L hlen hadm
  obtain ⟨_, hadmW⟩ := Math.workAt_admitted tabs.phase (if compact then 1 else 0) L _ hcur hcadm d hdL.le
  have hidx1 : 2 * p * (2 ^ L / 2 ^ (d + 1)) + 2 * i + 1 < 2 ^ L := by
    have : (p + 1) * (2 * (2 ^ L / 2 ^ (d + 1))) ≤ 2 ^ d * (2 * (2 ^ L / 2 ^ (d + 1))) :=
      Nat.mul_le_mul_right _ hp
    nlinarith
  set W := Spec.Tree.workAt tabs.phase (if compact then 1 else 0) (2 ^ L)
    ((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.map (fun x => (Spec.Tree.checkDiagonal x).1)) d
    with hWdef
  have hgetW : ∀ k < 2 ^ L, 16 * 2 ^ 64 < W.getD k 0 ∧ W.getD k 0 < 2 ^ 88 := fun k hk => by
    apply hadmW; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  obtain ⟨a1, a2⟩ := hgetW (2 * p * (2 ^ L / 2 ^ (d + 1)) + 2 * i) (by omega)
  obtain ⟨b1, b2⟩ := hgetW _ hidx1
  set X := W.getD (2 * p * (2 ^ L / 2 ^ (d + 1)) + 2 * i) 0 with hXdef
  set Y := W.getD (2 * p * (2 ^ L / 2 ^ (d + 1)) + 2 * i + 1) 0 with hYdef
  have hrep : ∀ k, reprLevel tabs compact f g F G d k = (W.getD k 0 : ℝ) / 2 ^ 64 := by
    intro k; unfold reprLevel; rw [hn2]
  -- the ideal pair
  set x := Math.idealLevel (slotDiag f g) (2 ^ L) d (2 * p * (2 ^ L / 2 ^ (d + 1)) + 2 * i) with hxdef
  set y := Math.idealLevel (slotDiag f g) (2 ^ L) d (2 * p * (2 ^ L / 2 ^ (d + 1)) + 2 * i + 1) with hydef
  have hx : 0 < x := (Math.te_idealLevel_pos _ L hR.pos d hdL.le) _ (by omega)
  have hy : 0 < y := (Math.te_idealLevel_pos _ L hR.pos d hdL.le) _ hidx1
  have hr1 : |(x - y) / (x + y)| ≤ 1 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < x + y by linarith), div_le_one (by linarith), abs_le]
    constructor <;> linarith
  -- level errors
  have he1' : Math.Spectrum.eta n ≤ 1 / 2 ^ 50 := le_trans he1 (by
    unfold Math.etaRootBound; rcases hn with h | h <;> rw [h] <;> norm_num)
  have hroot' : ∀ i < 2 ^ L, |(((Math.Spectrum.keySpectrum tabs.twiddle f g F G).diagonal.map
      (fun x => (Spec.Tree.checkDiagonal x).1)).getD i 0 : ℝ) / 2 ^ 64 - slotDiag f g i| ≤
      Math.Spectrum.eta n * slotDiag f g i := fun i hi => by
    rw [Math.te_root_cur _ hadm i]; exact hroot i hi
  have hX := Math.tree_error tabs.phase (if compact then 1 else 0) L hL1 hL9 (slotDiag f g) hR.pos
    hR.mean hR.recip_mean _ hcur hcadm _ he0 he1' hroot' d hdL.le
    (2 * p * (2 ^ L / 2 ^ (d + 1)) + 2 * i) (by omega)
  have hY := Math.tree_error tabs.phase (if compact then 1 else 0) L hL1 hL9 (slotDiag f g) hR.pos
    hR.mean hR.recip_mean _ hcur hcadm _ he0 he1' hroot' d hdL.le _ hidx1
  obtain ⟨hη0, hηb⟩ := me_eta_le L hL9 _ he0 n hn hn2 he1 d hdL.le
  have hηs : Math.etaLevel (2 ^ L) (Math.Spectrum.eta n) d ≤ 1 / 2 ^ 50 := hηb.trans (by
    unfold Math.etaRootBound Math.uT levelCount; rcases hn with h | h <;> rw [h] <;> norm_num)
  -- the slot of the node
  have hph2 : (2 ^ L / 2 ^ (d + 1)) + i < 512 := by
    have h512 : 2 ^ L ≤ 512 := by
      calc 2 ^ L ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hL9
        _ = 512 := by norm_num
    have : 2 ^ L / 2 ^ (d + 1) * 2 ≤ 2 ^ L := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      nlinarith
    omega
  have hph1 : 1 ≤ (2 ^ L / 2 ^ (d + 1)) + i := by omega
  obtain ⟨hp1, hp2⟩ := hS.phase_bounded _ hph2
  have hc : (if compact then 1 else 0) ≤ 1 := by split_ifs <;> omega
  obtain ⟨hsp1, hsp2⟩ := Math.node_split_error X Y a1 a2 b1 b2 x y _ hx hy hη0 hηs hX hY
    (tabs.phase ((2 ^ L / 2 ^ (d + 1)) + i)) hp1 hp2 (if compact then 1 else 0) hc
  set ρ := (if X < Y then -1 else 1 : ℝ) * (Spec.TreeNode.pairRatio X Y : ℝ) / 2 ^ 64 with hρdef
  have hρ1 : |ρ| ≤ 1 := by
    have hT := Math.pair_ratio_lt X Y a1 a2 b1 b2
    have hTr : ((Spec.TreeNode.pairRatio X Y : ℕ) : ℝ) + 2 < 2 ^ 64 := by exact_mod_cast hT
    have hT0 : (0 : ℝ) ≤ (Spec.TreeNode.pairRatio X Y : ℕ) := Nat.cast_nonneg _
    rw [hρdef, abs_div, abs_mul, div_le_one (by positivity)]
    have : |(if X < Y then -1 else 1 : ℝ)| = 1 := by split_ifs <;> simp
    rw [this, one_mul, abs_of_nonneg hT0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]; linarith
  -- the stored value `v`
  have hv : (Walk.nodeWord t d p i : ℝ) / 2 ^ 64 =
      (asSigned 128 (Spec.TreeNode.nodeWord (Spec.TreeNode.pairSwap X Y) (Spec.TreeNode.pairRatio X Y)
        (tabs.phase ((2 ^ L / 2 ^ (d + 1)) + i)) (if compact then 1 else 0)) : ℝ) /
        2 ^ (64 - (if compact then 1 else 0)) := by
    have ht := hS.prepare_eq_t1Rec
    have hidx : Math.Storage.NodeIndex (L + 1) d p i := by
      refine ⟨by omega, hp, ?_⟩
      rw [Nat.pow_div (by omega) (by norm_num), show L + 1 - (d + 2) = L - (d + 1) by omega,
        ← Nat.pow_div (by omega) (by norm_num)]
      exact hi
    have hb := Math.buildLayout_node tabs.phase compact _ L hlen hL1 d p i hidx
    rw [ht]
    unfold Walk.nodeWord
    simp only [Theorem1.t1Rec]
    rw [hlog, Theorem1.t1_getD_map_asSigned, hb]
    show ((Storage.nodeOnline compact (asSigned 128 (Spec.TreeNode.nodeWord (Spec.TreeNode.pairSwap X Y)
      (Spec.TreeNode.pairRatio X Y) (tabs.phase ((2 ^ L / 2 ^ (d + 1)) + i)) (if compact then 1 else 0))) : ℤ) : ℝ) / 2 ^ 64 = _
    unfold Storage.nodeOnline
    cases compact
    · simp
    · simp only [ite_true]
      push_cast
      field_simp
  -- the phase word against the exact projection coefficient
  obtain ⟨x0, y0, b0, hxy0, hb0, hperp0, hk1, hk2, hlast, hE⟩ :=
    me_dir P S hS.projection hS.slope_one _ hph1 hph2
  have hκw : |(tabs.phase ((2 ^ L / 2 ^ (d + 1)) + i) : ℝ) / 2 ^ 64 - (x0 + b0 * y0) / (1 + b0 ^ 2)| ≤
      Math.uT / 2 := by
    rw [hS.phase_eq]
    have e : (Expand.phaseOf P ((2 ^ L / 2 ^ (d + 1)) + i) : ℝ) =
        (Cert.Projection.phase64 (P ((2 ^ L / 2 ^ (d + 1)) + i)) : ℝ) := rfl
    rw [e]
    exact me_phase64 _ _ hk1 hk2
  have hs2 : Real.sqrt (1 + b0 ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith [abs_le.1 hb0])
  have hs1 : 1 ≤ Real.sqrt (1 + b0 ^ 2) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + b0 ^ 2 by nlinarith)
    rwa [Real.sqrt_one] at this
  set v := (Walk.nodeWord t d p i : ℝ) / 2 ^ 64 with hvdef
  refine ⟨ρ, Real.sqrt (1 + b0 ^ 2) * (v - ρ * ((x0 + b0 * y0) / (1 + b0 ^ 2))),
    ((x - y) / (x + y)) * (y0 - b0 * x0) / Real.sqrt (1 + b0 ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Walk.storedMult, Walk.idealMult, Math.Walk.idealTreeOf]
    rw [hw1, hn2, hE]
    exact me_geom _ _ _ _ _ _ hxy0
  · exact hsp1
  · rw [hrep, hrep, ← hXdef, ← hYdef]
    have e : Math.Sensitivity.signedRatio ((X : ℝ) / 2 ^ 64) ((Y : ℝ) / 2 ^ 64) =
        ((X : ℝ) - Y) / ((X : ℝ) + Y) := by
      unfold Math.Sensitivity.signedRatio; field_simp
    rw [e]
    exact me_quot X Y a1 a2 b1 b2
  · -- parallel part
    have hD : |v - ρ * ((x0 + b0 * y0) / (1 + b0 ^ 2))| ≤
        (if compact then Math.uT else Math.uT / 2) + Math.uT / 2 := by
      have e : v - ρ * ((x0 + b0 * y0) / (1 + b0 ^ 2)) =
          (v - ρ * ((tabs.phase ((2 ^ L / 2 ^ (d + 1)) + i) : ℝ) / 2 ^ 64)) +
            ρ * ((tabs.phase ((2 ^ L / 2 ^ (d + 1)) + i) : ℝ) / 2 ^ 64 - (x0 + b0 * y0) / (1 + b0 ^ 2)) := by
        ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [hv]
        refine hsp2.trans (le_of_eq ?_)
        exact me_cell compact
      · rw [abs_mul]
        calc |ρ| * _ ≤ 1 * (Math.uT / 2) := mul_le_mul hρ1 hκw (abs_nonneg _) (by norm_num)
          _ = Math.uT / 2 := one_mul _
    rw [abs_mul, abs_of_pos (by linarith)]
    unfold Math.Sensitivity.eParallel
    rw [me_upow]
    have hD0 : 0 ≤ |v - ρ * ((x0 + b0 * y0) / (1 + b0 ^ 2))| := abs_nonneg _
    calc Real.sqrt (1 + b0 ^ 2) * |v - ρ * ((x0 + b0 * y0) / (1 + b0 ^ 2))| ≤
        Real.sqrt 2 * ((if compact then Math.uT else Math.uT / 2) + Math.uT / 2) :=
          mul_le_mul hs2 hD hD0 (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * (Math.uT / 2 + if compact then Math.uT else Math.uT / 2) := by ring
  · -- perpendicular part
    split_ifs with hlastd
    · have hw1' : 2 ^ L / 2 ^ (d + 1) = 1 := by
        rw [Nat.pow_div (by omega) (by norm_num), show L - (d + 1) = 0 by omega]
      have hi0 : i = 0 := by omega
      rw [hlast (by omega)]
      simp
    · have hsq0 : (0 : ℝ) < Real.sqrt (1 + b0 ^ 2) := by linarith
      rw [abs_div, abs_mul, abs_of_pos hsq0, div_le_iff₀ hsq0]
      have h1 : |(x - y) / (x + y)| * |y0 - b0 * x0| ≤ 1 * (491 / 1000 * Math.uT) :=
        mul_le_mul hr1 hperp0 (abs_nonneg _) (by norm_num)
      have h2 : Math.uT / 2 ≤ Math.uT / 2 * Real.sqrt (1 + b0 ^ 2) := by nlinarith
      linarith

/-- Complex error of the stored multiplier `v̂ · direction(slope)` (`storedMult`) against
the ideal `r ζ` (`idealMult` of `idealTreeOf`), for every internal node `(d, p)` and child slot
`i` (`m = n/2^d` coordinates, `i < m/4`). Bound: Table `tab:prep-errors`, internal multiplier
`2^-52.04 / 2^-50.88` (the paper's complex worst case is 2^-52.0633 / 2^-50.8929). The proof needs
`node_split_error` (ratio error and storage error separately) and the slope witness; the
`Guarantee.node_error` scalar bound alone only gives `√2·2^-52.06 + 0.491u`. -/
theorem stored_mult_complex_error {xof : Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {S : Walk.Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
    {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (d p i : ℕ) (hd : d < Walk.leafLevel n) (hp : p < 2 ^ d) (hi : i < n / 2 ^ d / 4) :
    Real.sqrt (((Walk.storedMult S t (n / 2 ^ d) d p i).1 -
        (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).1) ^ 2 +
      ((Walk.storedMult S t (n / 2 ^ d) d p i).2 -
        (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).2) ^ 2) ≤
      nodeErrBound n := by
  have hn := hS.key.deg
  obtain ⟨L, hn2, hlog, -, -, hL9, -, -, -, -, he0, he1, -⟩ := me_setup hS
  have hdL : d ≤ L := by unfold Walk.leafLevel at hd; omega
  obtain ⟨ρ, epar, eperp, h1, h2, -, h4, h5⟩ := me_node hS d p i hd hp hi
  have hu : 0 < Math.uT := Math.te_uT_pos
  rw [hn2] at h1 h2
  obtain ⟨hη0, hηb⟩ := me_eta_le L hL9 _ he0 n hn hn2 he1 d hdL
  have hnum := me_num n hn _ hη0 hηb
  have hsq : Real.sqrt (epar ^ 2 + eperp ^ 2) ≤ |epar| + |eperp| := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg epar, abs_nonneg eperp, sq_abs epar, sq_abs eperp,
      mul_nonneg (abs_nonneg epar) (abs_nonneg eperp)]
  have h5' : |eperp| ≤ Math.uT / 2 := by
    refine h5.trans ?_
    rw [me_upow]; split_ifs <;> linarith
  have h4' : |epar| ≤ 1415 / 1000 * (3 / 2 * Math.uT) := by
    refine h4.trans ?_
    unfold Math.Sensitivity.eParallel
    rw [me_upow]
    have : Math.uT / 2 + (if compact then Math.uT else Math.uT / 2) ≤ 3 / 2 * Math.uT := by
      split_ifs <;> linarith
    exact mul_le_mul me_sqrt2 this (by split_ifs <;> positivity) (by norm_num)
  linarith

/-- (d) `J_inner ≤ 2^-99 / 2^-96`, the certificate's `jInner` (from eq. `eq:on-close`,
`Sensitivity.level_input_part`/`quot_part_uniform`/`proj_part_uniform`/`level_inner_le` and (a)-(c)). -/
theorem inner_J_le {xof : Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {S : Walk.Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
    {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs P S compact raw f g F G h t) :
    innerJ S t f g F G ≤ if n = 512 then (2 : ℝ) ^ (-(99 : ℤ)) else (2 : ℝ) ^ (-(96 : ℤ)) := by
  have hn := hS.key.deg
  obtain ⟨L, hn2, hlog, hlog2, hL1, hL9, hnL, -, -, hR, -, -, -⟩ := me_setup hS
  have hleaf : Walk.leafLevel n = L := by unfold Walk.leafLevel; omega
  have hwd : ∀ d, d < L → n / 2 ^ d / 4 = 2 ^ L / 2 ^ (d + 1) ∧ n / 2 ^ (d + 2) = 2 ^ L / 2 ^ (d + 1) := by
    intro d hd
    constructor
    · rw [hnL, Nat.div_div_eq_div_mul, show 2 ^ d * 4 = 2 ^ (d + 2) by ring,
        Nat.pow_div (by omega) (by norm_num), Nat.pow_div (by omega) (by norm_num)]
      congr 1; omega
    · rw [hnL, Nat.pow_div (by omega) (by norm_num), Nat.pow_div (by omega) (by norm_num)]
      congr 1; omega
  -- the squared complex error of node `(d, p)`, slot `i`
  set E2 : ℕ → ℕ → ℕ → ℝ := fun d p i =>
    ((Walk.storedMult S t (n / 2 ^ d) d p i).1 -
        (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).1) ^ 2 +
      ((Walk.storedMult S t (n / 2 ^ d) d p i).2 -
        (Walk.idealMult (Math.Walk.idealTreeOf f g F G) (n / 2 ^ d) d p i).2) ^ 2 with hE2
  have hE20 : ∀ d p i, 0 ≤ E2 d p i := fun d p i => by rw [hE2]; positivity
  set R := reprLevel tabs compact f g F G with hRdef
  set wf : ℕ → ℕ := fun d => 2 ^ L / 2 ^ (d + 1) with hwf
  -- per-node witnesses (me_node), in the pair indexing `k = p w + i`
  have hex : ∀ d k, ∃ ρ epar eperp : ℝ, d < L → k < 2 ^ L / 2 →
      Real.sqrt (E2 d (k / wf d) (k % wf d)) ≤
          |ρ - Math.Sensitivity.signedRatio (Math.Sensitivity.pairX (slotDiag f g) (2 ^ L) d k)
            (Math.Sensitivity.pairY (slotDiag f g) (2 ^ L) d k)| + Real.sqrt (epar ^ 2 + eperp ^ 2) ∧
        |ρ - Math.Sensitivity.signedRatio (R d (2 * k)) (R d (2 * k + 1))| ≤
          13 * (2 : ℝ) ^ (-(64 : ℤ)) ∧
        |epar| ≤ Math.Sensitivity.eParallel compact ∧
        |eperp| ≤ (if d + 1 = L then 0 else (2 : ℝ) ^ (-(64 : ℤ)) / 2) := by
    intro d k
    by_cases hdk : d < L ∧ k < 2 ^ L / 2
    · obtain ⟨hd, hk⟩ := hdk
      obtain ⟨hw, hN, hN2⟩ := Math.Sensitivity.block_facts L d hd
      obtain ⟨hw1, hw2⟩ := hwd d hd
      have hp : k / wf d < 2 ^ d := by
        rw [hwf]; simp only []
        rw [Nat.div_lt_iff_lt_mul hw, hN2]; exact hk
      have hi : k % wf d < n / 2 ^ d / 4 := by
        rw [hw1, hwf]; exact Nat.mod_lt _ hw
      obtain ⟨ρ, epar, eperp, h1, -, h3, h4, h5⟩ := me_node hS d (k / wf d) (k % wf d) (by rw [hleaf]; exact hd) hp hi
      have hidx : 2 * (k / wf d) * (n / 2 ^ (d + 2)) + 2 * (k % wf d) = 2 * k := by
        rw [hw2]
        have := Nat.div_add_mod k (2 ^ L / 2 ^ (d + 1))
        simp only [hwf]
        nlinarith
      rw [hidx] at h1 h3
      rw [hn2] at h1
      rw [hlog2] at h5
      exact ⟨ρ, epar, eperp, fun _ _ => ⟨h1, h3, h4, h5⟩⟩
    · exact ⟨0, 0, 0, fun hd hk => absurd ⟨hd, hk⟩ hdk⟩
  choose ρf eparf eperpf hspec using hex
  -- the three error parts
  set e1 : ℕ → ℕ → ℝ := fun d k => |Math.Sensitivity.signedRatio (R d (2 * k)) (R d (2 * k + 1)) -
      Math.Sensitivity.signedRatio (Math.Sensitivity.pairX (slotDiag f g) (2 ^ L) d k)
        (Math.Sensitivity.pairY (slotDiag f g) (2 ^ L) d k)| with he1
  set e2 : ℕ → ℕ → ℝ := fun d k => |ρf d k - Math.Sensitivity.signedRatio (R d (2 * k)) (R d (2 * k + 1))|
    with he2
  set e3 : ℕ → ℕ → ℝ := fun d k => Real.sqrt (eparf d k ^ 2 + eperpf d k ^ 2) with he3
  set errF : ℕ → ℕ → ℝ := fun d k => Real.sqrt (E2 d (k / wf d) (k % wf d)) with herrF
  have hsplit : ∀ d < L, ∀ k < 2 ^ L / 2, |errF d k| ≤ e1 d k + e2 d k + e3 d k := by
    intro d hd k hk
    obtain ⟨h1, -, -, -⟩ := hspec d k hd hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    simp only [he1, he2, he3]
    have := abs_sub_le (ρf d k) (Math.Sensitivity.signedRatio (R d (2 * k)) (R d (2 * k + 1)))
      (Math.Sensitivity.signedRatio (Math.Sensitivity.pairX (slotDiag f g) (2 ^ L) d k)
        (Math.Sensitivity.pairY (slotDiag f g) (2 ^ L) d k))
    linarith
  have hT := Math.Sensitivity.pairJ_triangle L (slotDiag f g) hR errF e1 e2 e3
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _) (fun _ _ => Real.sqrt_nonneg _) hsplit
  -- the represented tree ((a)-(c))
  set eta := nodeErrBound n with hetadef
  set bLog : ℝ := if n = 512 then (2 : ℝ) ^ (-(5248 : ℝ) / 100) else (2 : ℝ) ^ (-(5129 : ℝ) / 100)
    with hbdef
  set beta : ℝ := Math.Sensitivity.levelLogRound (n / 2)
    with hbetadef
  have heta0 : 0 ≤ eta := by rw [hetadef]; unfold nodeErrBound; split_ifs <;> positivity
  have heta1 : eta < 1 / 2 := by
    rw [hetadef]; unfold nodeErrBound; split_ifs
    · exact lt_of_le_of_lt (Math.Sensitivity.rpow_le_inv_pow 5204 52 (by norm_num)) (by norm_num)
    · exact lt_of_le_of_lt (Math.Sensitivity.rpow_le_inv_pow 5088 50 (by norm_num)) (by norm_num)
  have hb0 : 0 ≤ bLog := by rw [hbdef]; split_ifs <;> positivity
  have hbeta0 : 0 ≤ beta := by rw [hbetadef]; unfold Math.Sensitivity.levelLogRound; positivity
  have hRpos : ∀ d ≤ L, ∀ i < 2 ^ L, 0 < R d i := fun d hd i hi =>
    (repr_level_close hS d i (by rw [hlog2]; exact hd) (by rw [hn2]; exact hi)).1
  have hclose : ∀ d < L, ∀ i < 2 ^ L, |R d i / Math.idealLevel (slotDiag f g) (2 ^ L) d i - 1| ≤ eta := by
    intro d hd i hi
    have := (repr_level_close hS d i (by rw [hlog2]; exact hd.le) (by rw [hn2]; exact hi)).2
    rw [hn2] at this; exact this
  have hroot : Real.sqrt (∑ i ∈ Finset.range (2 ^ L), (Real.log (R 0 i) - Real.log (slotDiag f g i)) ^ 2) ≤
      bLog := by
    have := repr_root_log hS; rw [hn2] at this; exact this
  have hstep : ∀ d < L, Real.sqrt (∑ i ∈ Finset.range (2 ^ L),
      (Real.log (R (d + 1) i) - Real.log (Math.Sensitivity.childStep (R d) (2 ^ L) d i)) ^ 2) ≤ beta := by
    intro d hd
    have := repr_level_step hS d (by rw [hlog2]; exact hd); rw [hn2] at this; rw [hbetadef, hn2]; exact this
  have hA := Math.Sensitivity.level_input_part L (slotDiag f g) hR R eta bLog beta heta0 heta1 hb0 hbeta0
    hRpos hclose hroot hstep
  have hA' : Math.Sensitivity.pairJ (slotDiag f g) (2 ^ L) e1 ≤
      (L:ℝ) * (Real.exp (2 * eta / (1 - eta)) * (bLog + L * beta) ^ 2 / 2) := by
    refine le_of_eq_of_le ?_ hA
    unfold Math.Sensitivity.pairJ
    apply Finset.sum_congr rfl; intro d _; apply Finset.sum_congr rfl; intro k _
    simp only [he1, sq_abs]
  have hB := Math.Sensitivity.quot_part_uniform L (slotDiag f g) hR e2
    (fun d hd k hk => by rw [he2]; simp only [abs_abs]; exact (hspec d k hd hk).2.1)
  have hC := Math.Sensitivity.proj_part_uniform L (slotDiag f g) hR compact eparf eperpf
    (fun d hd k hk => (hspec d k hd hk).2.2.1) (fun d hd k hk => (hspec d k hd hk).2.2.2)
  -- `innerJ = 4 · pairJ errF`
  have key : innerJ S t f g F G = 4 * Math.Sensitivity.pairJ (slotDiag f g) (2 ^ L) errF := by
    unfold innerJ Math.Sensitivity.pairJ
    rw [hleaf, Nat.log2_two_pow]
    congr 1
    apply Finset.sum_congr rfl; intro d hd
    have hd' := Finset.mem_range.1 hd
    obtain ⟨hw, hN, hN2⟩ := Math.Sensitivity.block_facts L d hd'
    obtain ⟨hw1, hw2⟩ := hwd d hd'
    rw [hw1, ← hN2, Math.Sensitivity.sum_blocks]
    apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro e he
    have he' := Finset.mem_range.1 he
    have hdiv : (b * (2 ^ L / 2 ^ (d + 1)) + e) / (2 ^ L / 2 ^ (d + 1)) = b := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt he', zero_add]
    have hmod : (b * (2 ^ L / 2 ^ (d + 1)) + e) % (2 ^ L / 2 ^ (d + 1)) = e := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he']
    simp only [herrF, hwf, hdiv, hmod]
    rw [Real.sq_sqrt (hE20 _ _ _), hw2, hn2]
    unfold Math.Sensitivity.pairX Math.Sensitivity.pairY
    rw [show 2 * (b * (2 ^ L / 2 ^ (d + 1)) + e) = 2 * b * (2 ^ L / 2 ^ (d + 1)) + 2 * e by ring]
  have hJ := Math.Sensitivity.level_inner_le n hn compact eta bLog beta heta0 hb0 hbeta0
    (by rw [hetadef]; unfold nodeErrBound; exact le_rfl) le_rfl le_rfl
  dsimp only at hJ
  rw [hlog2, hn2] at hJ
  rw [key]
  apply le_trans (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 4))
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by norm_num : (0:ℝ) ≤ 4)) hJ
  exact add_le_add (add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB)) (Real.sqrt_le_sqrt hC)

end FalconQ64.Math.MultiplierError
