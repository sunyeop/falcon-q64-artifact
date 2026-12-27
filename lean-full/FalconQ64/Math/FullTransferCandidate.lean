/-
From the conditional law of a block (shared) or a draw (independent80) to the
full 2n-coordinate law of the fixed-point signer. The reference is the exact
Gaussian at the computed parameters on every step, with support ℤ.
-/
import FalconQ64.Math.FullTransferBase
import FalconQ64.Math.InjectiveDivergence
import FalconQ64.Math.FullGaussianModel
import FalconQ64.Math.DirectTransfer
import FalconQ64.Math.DirectBlockMoment
import FalconQ64.Spec.IndependentModel

set_option autoImplicit false

namespace FalconQ64.Math.FullTransfer

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (directGamma saltAtt AttemptCtx)
open FalconQ64.Math.CandidateDist FalconQ64.Math.FullGaussian
open FalconQ64.Math.DirectTransfer
open FalconQ64.Math.DirectBlockMoment (gaussAt)
open FalconQ64.Spec.DirectGroup (blockDist positions)
open FalconQ64.Spec.DirectSigner (PolicyAdmitted gaussBlockDist)

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- The comparison used in the lift from offsets to integers is precisely the
untruncated Gaussian traversal. -/
theorem gPath_eq_distV (S : Tables) (t : Storage.ExpandedKey) (tg : Target) :
    gPath S t tg = distV S t tg := rfl

section Shared

/-- The previous absolute coordinates determine the integer translation
of the next offset. Equality of absolute paths therefore determines all
the offsets, even when the translation changes at each draw. -/
theorem liftZ_injective (S : Tables) (t : Storage.ExpandedKey) (tg : Target) (H : List ℤ) :
    Function.Injective (liftZ S t tg H) := by
  intro xs
  induction xs generalizing H with
  | nil =>
    intro ys h
    cases ys <;> simp [liftZ, liftL] at *
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [liftZ, liftL] at h
    | cons y ys =>
      simp only [liftZ, liftL, List.cons.injEq] at h
      have e : x = y := by
        have hh := h.1
        unfold stepZ at hh
        exact add_left_cancel hh
      subst y
      exact congrArg (List.cons x) (ih (H ++ [stepZ S t tg H x]) h.2)

/-- The block divergence on absolute integers equals the offset divergence.
The Gaussian still has its full support on every coordinate. -/
theorem shared_block_renyi_eq (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) {β : ℝ} (hβ : β ≠ 0)
    (cs : List (List ℤ)) (hcs : ∀ c ∈ cs, c.length = positions)
    (hlt : cs.flatten.length + positions ≤ 2 * t.n) :
    renyiNatPMF β (qBlock S t tg cs) (gBlock S t tg cs) =
      renyiNatPMF β (blockDist (degOf n) (polOf S t tg cs.flatten))
        (gaussBlockDist (polOf S t tg cs.flatten)) := by
  have hY : cs.flatten.length % positions = 0 := by
    rw [flatten_length_of_blocks positions cs hcs]; simp
  have hq : qBlock S t tg cs =
      (blockDist (degOf n) (polOf S t tg cs.flatten)).map (liftZ S t tg cs.flatten) := by
    rw [degOf_eq hS]
    exact qBlock_eq hS tg cs.flatten hY hlt
  have hg : gBlock S t tg cs =
      (gaussBlockDist (polOf S t tg cs.flatten)).map (liftZ S t tg cs.flatten) :=
    gBlock_eq hS tg cs.flatten hY hlt
  rw [hq, hg]
  exact renyiNatPMF_map_injective (liftZ_injective S t tg cs.flatten) hβ _ _

/-- Every complete block within the candidate preserves a strict bound
on the offset divergence. The preceding history need not be reachable. -/
theorem shared_block_of_strict_bound (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) {β X : ℝ} (hβ : 1 < β)
    (hb : ∀ π, PolicyAdmitted (degOf n) π →
      renyiNatPMF β (blockDist (degOf n) π) (gaussBlockDist π) < X)
    (cs : List (List ℤ)) (hcs : ∀ c ∈ cs, c.length = positions)
    (hlt : cs.flatten.length + positions ≤ 2 * t.n) :
    renyiNatPMF β (qBlock S t tg cs) (gBlock S t tg cs) < X := by
  rw [shared_block_renyi_eq hS tg (by linarith : β ≠ 0) cs hcs hlt]
  exact hb _ (polOf_admitted hS tg cs.flatten)

/-- The weak comparison interface for a general per-policy allowance. -/
theorem shared_block_of_bound (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) {β X : ℝ} (hβ : 1 < β)
    (hb : ∀ π, PolicyAdmitted (degOf n) π →
      renyiNatPMF β (blockDist (degOf n) π) (gaussBlockDist π) ≤ X)
    (cs : List (List ℤ)) (hcs : ∀ c ∈ cs, c.length = positions)
    (hlt : cs.flatten.length + positions ≤ 2 * t.n) :
    Comparison β X (qBlock S t tg cs) (gBlock S t tg cs) := by
  refine ⟨fun _ hx => seqDist_full_support _ (gKernel_full hS tg) _ _ _
    (qBlock_length S t tg cs _ hx), k4_summable_of_finite _ _
      (qBlock_finite S t tg cs) (by linarith), ?_⟩
  -- If the actual divergence exceeded X, it would itself be a strict
  -- upper bound for every offset law, hence also for its own lift.
  apply le_of_not_gt
  intro hgt
  exact lt_irrefl _ (shared_block_of_strict_bound hS tg hβ
    (fun π hπ => (hb π hπ).trans_lt hgt) cs hcs hlt)

/-- Compose bounds on blocks of signed integers. The hidden reserve
count is marginalized before the next block starts. -/
theorem candidate_shared_of_integer_blocks (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) {β δ : ℝ} (hβ : 1 < β) (hδ : 0 ≤ δ)
    (hb : ∀ cs : List (List ℤ), (∀ c ∈ cs, c.length = positions) →
      cs.flatten.length + positions ≤ 2 * t.n →
      renyiNatPMF β (qBlock S t tg cs) (gBlock S t tg cs) ≤ positions * δ) :
    Comparison β (2 * (n : ℝ) * δ) (DirectSigner.distQd S t tg) (distV S t tg) := by
  have htn := tn_eq hS
  let B := n / 64
  have hB : 2 * t.n = positions * B := by
    unfold B
    rw [htn]; rcases hS.key.deg with rfl | rfl <;> rfl
  have hpath : Comparison β ((B : ℝ) * (positions * δ))
      (seqDist (qBlock S t tg) B []) (seqDist (gBlock S t tg) B []) := by
    have hac : ∀ cs, (qBlock S t tg cs).support ⊆ (gBlock S t tg cs).support :=
      fun cs _ hx => seqDist_full_support _ (gKernel_full hS tg) _ _ _
        (qBlock_length S t tg cs _ hx)
    have hs := fun cs => k4_summable_of_finite (qBlock S t tg cs) (gBlock S t tg cs)
      (qBlock_finite S t tg cs) (by linarith : 0 < β)
    refine Comparison.seq_on hβ (mul_nonneg (Nat.cast_nonneg _) hδ) _ _ B [] hac hs ?_
    intro cs hl hsupp
    simp only [List.nil_append]
    have hcs : ∀ c ∈ cs, c.length = positions := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact qBlock_length S t tg _ _ (hsupp i hi)
    refine ⟨hac cs, hs cs, hb cs hcs ?_⟩
    rw [flatten_length_of_blocks positions cs hcs, hB, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left positions hl
  have hscale : (B : ℝ) * (positions * δ) = 2 * n * δ := by
    rw [htn] at hB
    have hB' : (2 : ℝ) * n = positions * (B : ℝ) := by exact_mod_cast hB
    rw [hB']
    ring
  rw [← gPath_eq_distV, distQd_blocks S t tg B hB, gPath_blocks S t tg B hB, ← hscale]
  exact hpath.map hβ List.flatten

/-- The general offset interface follows by the same absolute-coordinate lift. -/
theorem candidate_shared_of_blocks (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) {β δ : ℝ} (hβ : 1 < β) (hδ : 0 ≤ δ)
    (hb : ∀ π, PolicyAdmitted (degOf n) π →
      renyiNatPMF β (blockDist (degOf n) π) (gaussBlockDist π) ≤ positions * δ) :
    Comparison β (2 * (n : ℝ) * δ) (DirectSigner.distQd S t tg) (distV S t tg) :=
  candidate_shared_of_integer_blocks hS tg hβ hδ fun cs hcs hlt =>
    (shared_block_of_bound hS tg hβ hb cs hcs hlt).renyi

end Shared

section Independent

open FalconQ64.Spec.IndependentSigner (directQKernel)
open FalconQ64.Spec.IndependentGroup (K)

/-- The centered law for a single 80-bit draw is a finite image of its
actual input space. No finiteness assumption on the Gaussian is needed. -/
theorem independent_finite (deg : Degree) (a : ℕ × ℕ) : (K deg a).support.Finite := by
  unfold K
  rw [PMF.support_map]
  exact (Set.toFinite _).image _

/-- Translation by the integer part of a Q64 center preserves the original
Gaussian on every integer. -/
theorem shifted_gauss (c : ℤ) (w : ℕ) (hv : (w : ℝ) / 2 ^ 64 ≠ 0) :
    gaussPMF ((c : ℝ) / 2 ^ 64) ((w : ℝ) / 2 ^ 64) =
      (gaussAt (w, (c % 2 ^ 64).toNat)).map (fun z => c / 2 ^ 64 + z) := by
  apply dens_ext
  intro z
  rw [dens_map_add, gaussPMF_dens _ _ hv]
  unfold gaussAt
  dsimp only
  rw [gaussPMF_dens _ _ hv]
  have he := k5_gauss_shift c ((w : ℝ) / 2 ^ 64) (z - c / 2 ^ 64)
  rw [show c / 2 ^ 64 + (z - c / 2 ^ 64) = z by ring,
    show ((FalconQ64.Spec.H : ℕ) : ℝ) = 2 ^ 64 by norm_num [FalconQ64.Spec.H]] at he
  exact he

/-- At every integer history the centered 80-bit law is compared to its
Gaussian and both laws are translated by the common integer part. -/
theorem independent_step_of_bound
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) {β δ : ℝ} (hβ : 1 < β)
    (hb : ∀ w C : ℕ, (isigmaBounds (degOf n)).1 ≤ w → w ≤ (isigmaBounds (degOf n)).2 →
      C < 2 ^ 64 → renyiNatPMF β (K (degOf n) (w, C)) (gaussAt (w, C)) ≤ δ)
    (pre : List ℤ) :
    Comparison β δ (directQKernel S t tg pre) (vKernel S t tg pre) := by
  let w := t.leaves.getD (stepSlot t.n pre.length) 0
  let c := fxCenter S t tg pre
  let C := (c % 2 ^ 64).toNat
  obtain ⟨hw, hw', _⟩ := leaf_pos hS pre.length
  obtain ⟨hσ, hv⟩ := gKernel_v hS pre.length
  have hcmp : Comparison β δ (K (degOf n) (w, C)) (gaussAt (w, C)) := by
    refine ⟨?_, k4_summable_of_finite _ _ (independent_finite _ _) (by linarith),
      hb w C hw hw' (frac_lt c)⟩
    intro z _
    exact k4_gaussPMF_support _ _ hv z
  have href : vKernel S t tg pre = (gaussAt (w, C)).map (fun z => c / 2 ^ 64 + z) := by
    unfold vKernel
    rw [hσ]
    exact shifted_gauss c w hv
  rw [href]
  rw [degOf_eq hS] at hcmp
  exact hcmp.map hβ (fun z => c / 2 ^ 64 + z)

/-- Compose the independent 80-bit comparisons without grouping or
resetting any hidden counter. -/
theorem candidate_independent_of_steps
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) {β δ : ℝ} (hβ : 1 < β) (hδ : 0 ≤ δ)
    (hb : ∀ w C : ℕ, (isigmaBounds (degOf n)).1 ≤ w → w ≤ (isigmaBounds (degOf n)).2 →
      C < 2 ^ 64 → renyiNatPMF β (K (degOf n) (w, C)) (gaussAt (w, C)) ≤ δ) :
    Comparison β (2 * (n : ℝ) * δ) (IndependentSigner.distQd S t tg) (distV S t tg) := by
  have hs := independent_step_of_bound hS tg hβ hb
  have hpath := Comparison.seq hβ hδ _ _ (2 * t.n) [] hs
  apply hpath.mono
  rw [tn_eq hS]
  push_cast
  exact le_rfl

end Independent

end FalconQ64.Math.FullTransfer
