/-
Earlier bound for a fixed number of attempts. See `Math.FullTransfer`
for the integer-path comparison and `Refine.FullStatement` for the
adaptive query theorems.

This file transfers the earlier block estimate to salted attempts
(`saltAtt` in the model of `Spec.DirectModel`).

(a) `Q_direct → V1`. One candidate of the direct signer (`distQd`, hidden reserve count reset at
    every block of 128 draws) is the flattening of `2n/128` blocks; conditionally on the earlier
    blocks, a block is the push-forward of `DirectGroup.blockDist deg π` under the injective map
    "offset ↦ ⌊c⌋ + offset" (`liftZ`), for the in-block policy `π = polOf …` read off the key and
    the earlier outputs (pair inputs: stored leaf word, both center words; both centers of a pair are
    fixed before the pair, `walk_visit_pair`). The same holds for the Gaussian comparison
    `gaussBlockDist π` and the path distribution `G` of Gaussians at the computed centers and stored standard deviations
    (`gPath`). Hence `D_β(Q_direct‖G) ≤ (2n/128) · 128 log(1+δ) ≤ 2nδ` (nats) from the block bound
    `block_moment_bound`. Finally `V1 ≥ G` on every supported path: per prefix `V1 = G / G(S)`
    with `G(S) ≤ 1` (`directOffsets_subset`: the 37 direct cells lie in the forty offsets), so the
    likelihood moment against `V1` is at most the one against `G`. The per-target bound carries
    over to salted attempts (fresh uniform salt, then the candidate at the salt's target, the same
    rule on both sides: `Math.DirectRetry`), and composition over `N` attempts gives
    `D_β(Q_direct^N‖V1^N) ≤ directB n N` bits (`direct_transcript_QdV1`).
(b) The two-step Hölder transfer (`Math.forgery_transfer_integer`), with the ideal bound stated for
    the integer-reconstruction signer with the same fresh-salt rule:
    `direct_forgery_transfer_abstract` (abstract), and `direct_forgery_transfer` (the signer, loss
    `directLoss`). The adversary observes every attempt outcome: signatures, failures and the
    number of attempts.
(c) The integer-reconstruction exception: `Math.IntegerReference.attP_attInt_tv` (event
    `Math.GateEvents.bad`, `ε = epsTable n = directEps n`) depends only on the ideal path distribution `P`
    and the common output map, not on the leaf sampler; it holds per target and therefore per
    salted attempt (`DirectRetry.saltAtt_tv_le`).
-/
import FalconQ64.Math.DirectTree
import FalconQ64.Math.IntegerReference

set_option autoImplicit false

namespace FalconQ64.Math.DirectTransfer

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.WalkDist FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.DirectGroup
open scoped ENNReal

/-! ### General facts on sequential distributions -/

theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff _ _).2 ha)]

/-- A sequential distribution only reads the kernel after its prefix. -/
theorem seqDist_prefix_congr {α : Type} (κ : Kernel α) :
    ∀ (m : ℕ) (pre pre' : List α), (∀ p, κ (pre ++ p) = κ (pre' ++ p)) →
      seqDist κ m pre = seqDist κ m pre'
  | 0, _, _, _ => rfl
  | m + 1, pre, pre', h => by
    simp only [seqDist]
    rw [show κ pre = κ pre' by simpa using h []]
    congr 1
    funext z
    rw [seqDist_prefix_congr κ m (pre ++ [z]) (pre' ++ [z])
      (fun p => by simpa [List.append_assoc] using h ([z] ++ p))]

/-- `m₁ + m₂` draws are `m₁` draws followed by `m₂` draws. -/
theorem seqDist_add {α : Type} (κ : Kernel α) (m₂ : ℕ) :
    ∀ (m₁ : ℕ) (pre : List α), seqDist κ (m₁ + m₂) pre =
      (seqDist κ m₁ pre).bind (fun p => (seqDist κ m₂ (pre ++ p)).map (p ++ ·))
  | 0, pre => by
    simp only [Nat.zero_add, seqDist, PMF.pure_bind, List.append_nil, List.nil_append]
    exact (PMF.map_id _).symm
  | m₁ + 1, pre => by
    rw [show m₁ + 1 + m₂ = (m₁ + m₂) + 1 by omega]
    simp only [seqDist]
    rw [PMF.bind_bind]
    congr 1
    funext z
    rw [seqDist_add κ m₂ m₁ (pre ++ [z]), PMF.map_bind, PMF.bind_map]
    congr 1
    funext p
    simp only [Function.comp, PMF.map_comp, List.append_assoc, List.singleton_append]
    rfl

/-- Block decomposition: `m · B` draws are `B` blocks of `m` draws. -/
theorem seqDist_blocks {α : Type} (κ : Kernel α) (m : ℕ) :
    ∀ (B : ℕ) (bs : List (List α)), seqDist κ (m * B) bs.flatten =
      (seqDist (fun cs => seqDist κ m cs.flatten) B bs).map List.flatten
  | 0, bs => by simp [seqDist, PMF.pure_map]
  | B + 1, bs => by
    rw [show m * (B + 1) = m + m * B by ring, seqDist_add κ (m * B) m]
    simp only [seqDist, PMF.map_bind]
    congr 1
    funext p
    rw [show bs.flatten ++ p = (bs ++ [p]).flatten by simp, seqDist_blocks κ m B (bs ++ [p]),
      PMF.map_comp, PMF.map_comp]
    congr 1

/-- Push-forward of a sequential distribution by an elementwise map. -/
theorem seqDist_map_map {α β : Type} (κ : Kernel α) (κ' : Kernel β) (f : α → β)
    (P : List α → Prop) (hP : ∀ cs a, P cs → a ∈ (κ cs).support → P (cs ++ [a]))
    (hκ : ∀ cs, P cs → (κ cs).map f = κ' (cs.map f)) :
    ∀ (B : ℕ) (cs : List α), P cs → (seqDist κ B cs).map (List.map f) = seqDist κ' B (cs.map f)
  | 0, cs, _ => by simp [seqDist, PMF.pure_map]
  | B + 1, cs, hc => by
    simp only [seqDist, PMF.map_bind]
    rw [← hκ cs hc, PMF.bind_map]
    refine bind_congr_support _ _ _ fun a ha => ?_
    rw [PMF.map_comp, Function.comp_apply,
      show (List.map f ∘ List.cons a) = (List.cons (f a)) ∘ List.map f by funext l; simp,
      ← PMF.map_comp, seqDist_map_map κ κ' f P hP hκ B (cs ++ [a]) (hP cs a hc ha), List.map_append]
    rfl

/-- Lift of a path along a prefix-dependent step map. -/
def liftL {α β : Type} (φ : List β → α → β) : List β → List α → List β
  | _, [] => []
  | bpre, a :: xs => φ bpre a :: liftL φ (bpre ++ [φ bpre a]) xs

theorem liftL_length {α β : Type} (φ : List β → α → β) :
    ∀ (bpre : List β) (xs : List α), (liftL φ bpre xs).length = xs.length
  | _, [] => rfl
  | bpre, a :: xs => by simp [liftL, liftL_length φ _ xs]

theorem liftL_append {α β : Type} (φ : List β → α → β) :
    ∀ (bpre : List β) (xs : List α) (a : α),
      liftL φ bpre (xs ++ [a]) = liftL φ bpre xs ++ [φ (bpre ++ liftL φ bpre xs) a]
  | bpre, [], a => by simp [liftL]
  | bpre, x :: xs, a => by
    simp only [List.cons_append, liftL, liftL_append φ _ xs a, List.append_assoc,
      List.nil_append]

theorem liftL_take {α β : Type} (φ : List β → α → β) :
    ∀ (bpre : List β) (xs : List α) (m : ℕ), liftL φ bpre (xs.take m) = (liftL φ bpre xs).take m
  | _, [], m => by simp [liftL]
  | bpre, a :: xs, 0 => by simp [liftL]
  | bpre, a :: xs, m + 1 => by
    simp only [List.take_succ_cons, liftL, liftL_take φ _ xs m]

/-- Transport of a sequential distribution along a lift (the kernels correspond through `φ`). -/
theorem seqDist_lift {α β : Type} (κA : Kernel α) (κB : Kernel β) (φ : List β → α → β)
    (R : List α → List β → Prop) (L : ℕ)
    (hR : ∀ apre bpre a, R apre bpre → apre.length < L → a ∈ (κA apre).support →
      R (apre ++ [a]) (bpre ++ [φ bpre a]))
    (hκ : ∀ apre bpre, R apre bpre → apre.length < L → κB bpre = (κA apre).map (φ bpre)) :
    ∀ (m : ℕ) (apre : List α) (bpre : List β), R apre bpre → apre.length + m ≤ L →
      (seqDist κA m apre).map (liftL φ bpre) = seqDist κB m bpre
  | 0, _, _, _, _ => by simp [seqDist, PMF.pure_map, liftL]
  | m + 1, apre, bpre, hr, hl => by
    have hlt : apre.length < L := by omega
    simp only [seqDist, PMF.map_bind]
    rw [hκ apre bpre hr hlt, PMF.bind_map]
    refine bind_congr_support _ _ _ fun a ha => ?_
    rw [PMF.map_comp, Function.comp_apply,
      show (liftL φ bpre ∘ List.cons a) = (List.cons (φ bpre a)) ∘ liftL φ (bpre ++ [φ bpre a]) by
        funext l; simp [liftL],
      ← PMF.map_comp, seqDist_lift κA κB φ R L hR hκ m (apre ++ [a]) (bpre ++ [φ bpre a])
        (hR apre bpre a hr hlt ha) (by simp; omega)]

/-- Every path of the right length is in the support of a sequential distribution with full-support
kernels. -/
theorem seqDist_full_support {α : Type} (κ : Kernel α) (hκ : ∀ h z, z ∈ (κ h).support) :
    ∀ (m : ℕ) (pre p : List α), p.length = m → p ∈ (seqDist κ m pre).support
  | 0, pre, p, hp => by
    rw [List.length_eq_zero_iff] at hp
    subst hp
    rw [PMF.mem_support_iff, seqDist_zero_apply]; simp
  | m + 1, pre, [], hp => by simp at hp
  | m + 1, pre, z :: zs, hp => by
    rw [PMF.mem_support_iff, seqDist_apply]
    exact mul_ne_zero ((PMF.mem_support_iff _ _).1 (hκ pre z))
      ((PMF.mem_support_iff _ _).1 (seqDist_full_support κ hκ m _ zs (by simpa using hp)))

/-- Sequential densities are monotone in the kernels along a path. -/
theorem seqDens_mono {α : Type} (k k' : List α → α → ℝ) (P : List α → α → Prop)
    (hk' : ∀ h z, 0 ≤ k' h z) (hle : ∀ h z, P h z → k' h z ≤ k h z) :
    ∀ (m : ℕ) (pre p : List α), (∀ i (hi : i < p.length), P (pre ++ p.take i) p[i]) →
      seqDens k' m pre p ≤ seqDens k m pre p
  | 0, _, p, _ => by cases p <;> simp [seqDens]
  | m + 1, _, [], _ => by simp [seqDens]
  | m + 1, pre, z :: zs, hp => by
    rw [seqDens_succ_cons, seqDens_succ_cons]
    have h0 := hp 0 (by simp)
    simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at h0
    refine mul_le_mul (hle _ _ h0) (seqDens_mono k k' P hk' hle m (pre ++ [z]) zs fun i hi => ?_)
      (seqDens_nonneg _ hk' _ _ _) ((hk' _ _).trans (hle _ _ h0))
    have := hp (i + 1) (by simp; omega)
    simpa [List.take_succ_cons, List.append_assoc] using this

theorem dens_ext {α : Type} (μ ν : PMF α) (h : ∀ a, dens μ a = dens ν a) : μ = ν := by
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (h a)

theorem dens_map_add (μ : PMF ℤ) (b z : ℤ) : dens (μ.map (b + ·)) z = dens μ (z - b) := by
  classical
  unfold dens
  rw [PMF.map_apply, tsum_eq_single (z - b)]
  · rw [ite_eq_left (by ring)]
  · intro y hy
    rw [ite_eq_right]
    intro h
    exact hy (by omega)

/-! ### Both centers of a pair are fixed before the pair -/

/-- Visit `j` of a subtree depends on the history only before the pair of `j`. -/
theorem walkTree_visit_pair {α : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (z z' : History) (k d p : ℕ) (t : WalkPoly α) (hp : (p + 1) * 2 ^ k ≤ n / 2) (dv : Visit α)
    (j : ℕ) (hj : j < 2 ^ (k + 1))
    (hz : ∀ j' < j - j % 2, z (2 * (n / 2 - (p + 1) * 2 ^ k) + j') =
      z' (2 * (n / 2 - (p + 1) * 2 ^ k) + j')) :
    (walkTree A n tree res z k d p t).visits.getD j dv =
      (walkTree A n tree res z' k d p t).visits.getD j dv := by
  induction k generalizing d p t j with
  | zero => simp [walkTree]
  | succ k ih =>
    have hpk : (2 * p + 1 + 1) * 2 ^ k ≤ n / 2 := by
      have : (2 * p + 1 + 1) * 2 ^ k = (p + 1) * 2 ^ (k + 1) := by ring
      omega
    have hpk' : (2 * p + 1) * 2 ^ k ≤ n / 2 := le_trans (Nat.mul_le_mul_right _ (by omega)) hpk
    have eb : 2 * (n / 2 - (2 * p + 1 + 1) * 2 ^ k) = 2 * (n / 2 - (p + 1) * 2 ^ (k + 1)) := by
      congr 2; ring
    have eb' : ∀ j, 2 * (n / 2 - (2 * p + 1) * 2 ^ k) + j =
        2 * (n / 2 - (p + 1) * 2 ^ (k + 1)) + (2 ^ (k + 1) + j) := by
      intro j
      have : (p + 1) * 2 ^ (k + 1) = (2 * p + 1) * 2 ^ k + 2 ^ k := by ring
      rw [this, pow_succ]; omega
    have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have hev : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    simp only [walkTree]
    by_cases hjk : j < 2 ^ (k + 1)
    · rw [List.getD_append _ _ _ _ (by rw [Math.Walk.walkTree_len]; exact hjk),
        List.getD_append _ _ _ _ (by rw [Math.Walk.walkTree_len]; exact hjk)]
      exact ih _ _ _ hpk j hjk (fun j' hj' => by rw [eb]; exact hz j' hj')
    · have eR : walkTree A n tree res z k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2 =
          walkTree A n tree res z' k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2 :=
        Math.Walk.walkTree_congr_z A n tree res z z' k _ _ _ hpk
          (fun j' hj' => by rw [eb]; exact hz j' (by omega))
      rw [List.getD_append_right _ _ _ _ (by rw [Math.Walk.walkTree_len]; omega),
        List.getD_append_right _ _ _ _ (by rw [Math.Walk.walkTree_len]; omega)]
      rw [eR, Math.Walk.walkTree_len]
      exact ih _ _ _ hpk' _ (by omega) (fun j' hj' => by rw [eb' j']; exact hz _ (by omega))

/-- The visit at step `i` depends only on `z_{< i - i mod 2}` (both centers of a leaf pair are
computed from the input of the pair). -/
theorem walk_visit_pair {α : Type} (A : Arith α) (L n : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target)
    (z z' : History) (i : ℕ) (hi : i < 2 * n) (hz : ∀ j < i - i % 2, z j = z' j) :
    ((walk A n tg z).visits n).getD i ⟨0, 0, A.zero⟩ =
      ((walk A n tg z').visits n).getD i ⟨0, 0, A.zero⟩ := by
  obtain ⟨hL, hN⟩ := Math.Walk.mw_leafLevel L n hn
  have hev : n % 2 = 0 := by rw [hn, pow_succ]; omega
  unfold walk WalkOut.visits
  simp only [hL]
  have hlen : ∀ (tree : Bool) res z' t, (walkTree A n tree res z' L 0 0 t).visits.length = n := by
    intros; rw [Math.Walk.walkTree_len, hn]
  have hb : (0 + 1) * 2 ^ L ≤ n / 2 := by rw [hN]; simp
  have hbase : 2 * (n / 2 - (0 + 1) * 2 ^ L) = 0 := by rw [hN]; simp
  by_cases hin : i < n
  · rw [List.getD_append _ _ _ _ (by simp only [List.length_map, hlen]; exact hin),
      List.getD_append _ _ _ _ (by simp only [List.length_map, hlen]; exact hin)]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, hlen]; exact hin), List.getElem_map,
      List.getD_eq_getElem _ _ (by simp only [List.length_map, hlen]; exact hin), List.getElem_map]
    have := walkTree_visit_pair A n true tg.a1 z z' L 0 0 (fun _ => A.zero) hb ⟨0, 0, A.zero⟩ i
      (by rw [← hn]; exact hin) (fun j hj => by rw [hbase, zero_add]; exact hz j hj)
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hin),
      List.getD_eq_getElem _ _ (by rw [hlen]; exact hin)] at this
    rw [this]
  · have eR : walkTree A n true tg.a1 z L 0 0 (fun _ => A.zero) =
        walkTree A n true tg.a1 z' L 0 0 (fun _ => A.zero) :=
      Math.Walk.walkTree_congr_z A n true tg.a1 z z' L 0 0 _ hb (fun j hj => by
        rw [hbase, zero_add]; exact hz j (by rw [← hn] at hj; omega))
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_map, hlen]; omega),
      List.getD_append_right _ _ _ _ (by simp only [List.length_map, hlen]; omega)]
    simp only [List.length_map, hlen, eR]
    exact walkTree_visit_pair A n false tg.a0 _ _ L 0 0 _ hb _ (i - n) (by rw [← hn]; omega)
      (fun j hj => by rw [hbase, zero_add]; exact hz _ (by omega))

/-! ### Small list facts -/

theorem getLast?_append_ne_nil {α : Type} (l l' : List α) (h : l' ≠ []) :
    (l ++ l').getLast? = l'.getLast? := by
  rw [List.getLast?_append]
  cases hl : l'.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hl) h
  | some x => rfl

theorem getD_append_take (A B C : List ℤ) (m j : ℕ) (hj : j < A.length + m) (hm : m ≤ B.length) :
    (A ++ B.take m ++ C).getD j 0 = (A ++ B).getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  by_cases hA : j < A.length
  · rw [List.getElem?_append_left hA, List.getElem?_append_left hA]
  · push Not at hA
    rw [List.getElem?_append_right hA, List.getElem?_append_right hA,
      List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]

theorem flatten_length_of_blocks {α : Type} (m : ℕ) :
    ∀ cs : List (List α), (∀ c ∈ cs, c.length = m) → cs.flatten.length = m * cs.length
  | [], _ => by simp
  | c :: cs, h => by
    rw [List.flatten_cons, List.length_append, h c (by simp),
      flatten_length_of_blocks m cs (fun c' hc' => h c' (by simp [hc'])), List.length_cons]
    ring

/-! ### The direct candidate -/

open FalconQ64.Math.CandidateDist
open FalconQ64.Spec.DirectSigner (directQKernel distQd distV1 v1Kernel attQd attV1 directTreeData
  PolicyAdmitted gaussKernel gaussBlockDist block_moment_bound directB directT directLoss
  directLossAt directLoss_eq_at directBeta directGamma directDelta directEps directLossLimit direct_loss_numbers saltAtt AttemptCtx)

section Defs

variable (S : Tables) (t : Storage.ExpandedKey) (tg : Target)

/-- Comparison kernel `G`: the Gaussian on `ℤ` at the computed center and the stored standard deviation. -/
noncomputable def gKernel : Kernel ℤ := fun pre =>
  gaussPMF ((fxCenter S t tg pre : ℝ) / 2 ^ 64) (1 / storedSigma t pre.length)

/-- `G`: the path distribution of the comparison Gaussians. -/
noncomputable def gPath : PMF (List ℤ) := seqDist (gKernel S t tg) (2 * t.n) []

/-- Step map of the lift on (output, remaining suffixes): offset `r ↦ ⌊c/2^64⌋ + r`. -/
noncomputable def stepQ (bpre : List (ℤ × ℕ)) (a : ℤ × ℕ) : ℤ × ℕ :=
  (fxCenter S t tg (bpre.map Prod.fst) / 2 ^ 64 + a.1, a.2)

/-- Step map of the lift on integers. -/
noncomputable def stepZ (bpre : List ℤ) (r : ℤ) : ℤ := fxCenter S t tg bpre / 2 ^ 64 + r

/-- In-block offsets to virtual integers, after the earlier outputs `H`. -/
noncomputable def liftZ (H : List ℤ) : List ℤ → List ℤ := liftL (stepZ S t tg) H

/-- **The in-block policy** of the block that follows the outputs `H`: the stored leaf word of the
step and both center words (fractional parts, Q64) of the pair, from the outputs before the pair
(a fixed admitted value past the candidate). -/
noncomputable def polOf (H : List ℤ) : Policy := fun prev =>
  if H.length + prev.length < 2 * t.n then
    ⟨t.leaves.getD (stepSlot t.n (H.length + prev.length)) 0,
      (fxCenter S t tg (H ++ liftZ S t tg H prev) % 2 ^ 64).toNat,
      (fxCenter S t tg (H ++ liftZ S t tg H prev ++ [0]) % 2 ^ 64).toNat⟩
  else ⟨(isigmaBounds (Storage.degreeOf t.logn)).1, 0, 0⟩

/-- `Q_direct`'s kernel on lists of blocks (hidden count forgotten at the block boundary). -/
noncomputable def qBlock : Kernel (List ℤ) := fun cs =>
  (seqDist (directQKernel S t tg) positions (cs.flatten.map fun z => (z, suffixCount))).map
    (List.map Prod.fst)

/-- `G`'s kernel on lists of blocks. -/
noncomputable def gBlock : Kernel (List ℤ) := fun cs => seqDist (gKernel S t tg) positions cs.flatten

end Defs

section Proofs

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

theorem liftQ_fst (S : Tables) (t : Storage.ExpandedKey) (tg : Target) :
    ∀ (Hp apre : List (ℤ × ℕ)), (liftL (stepQ S t tg) Hp apre).map Prod.fst =
      liftZ S t tg (Hp.map Prod.fst) (apre.map Prod.fst)
  | _, [] => rfl
  | Hp, a :: xs => by
    have ih := liftQ_fst S t tg (Hp ++ [stepQ S t tg Hp a]) xs
    simp only [liftL, List.map_cons, liftZ] at ih ⊢
    rw [ih]
    simp [stepQ, stepZ, List.map_append]

theorem liftQ_snd (S : Tables) (t : Storage.ExpandedKey) (tg : Target) :
    ∀ (Hp apre : List (ℤ × ℕ)), (liftL (stepQ S t tg) Hp apre).map Prod.snd = apre.map Prod.snd
  | _, [] => rfl
  | Hp, a :: xs => by
    simp only [liftL, List.map_cons, liftQ_snd S t tg _ xs]
    rfl

/-- `Q_direct`'s kernel reads the hidden count of the prefix only inside a block. -/
theorem qKernel_congr (S : Tables) (t : Storage.ExpandedKey) (tg : Target)
    (pre pre' p : List (ℤ × ℕ)) (hm : pre.map Prod.fst = pre'.map Prod.fst)
    (hl : pre.length % positions = 0) :
    directQKernel S t tg (pre ++ p) = directQKernel S t tg (pre' ++ p) := by
  have hlen : pre.length = pre'.length := by simpa using congrArg List.length hm
  have hc : (pre ++ p).map Prod.fst = (pre' ++ p).map Prod.fst := by simp [hm]
  have hl2 : (pre ++ p).length = (pre' ++ p).length := by simp [hlen]
  have hk : (if (pre' ++ p).length % positions = 0 then suffixCount
        else (((pre ++ p).getLast?).map Prod.snd).getD suffixCount) =
      (if (pre' ++ p).length % positions = 0 then suffixCount
        else (((pre' ++ p).getLast?).map Prod.snd).getD suffixCount) := by
    by_cases hp : p = []
    · subst hp
      simp only [List.append_nil]
      rw [ite_eq_left (hlen ▸ hl), ite_eq_left (hlen ▸ hl)]
    · rw [getLast?_append_ne_nil _ _ hp, getLast?_append_ne_nil _ _ hp]
  unfold directQKernel
  dsimp only
  rw [hc, hl2, hk]

theorem stepSlot_lt_all (n i : ℕ) (hn : 2 ≤ n) : stepSlot n i < n := by
  unfold stepSlot stepPos
  split_ifs <;> simp only [] <;> omega

theorem stepSlot_pair (n i : ℕ) (hn : n % 2 = 0) : stepSlot n (i - i % 2) = stepSlot n i := by
  unfold stepSlot stepPos
  split_ifs <;> simp only [] <;> omega

theorem fxCenter_pair (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (hh hh' : List ℤ) (hl : hh.length = hh'.length) (hlt : hh.length < 2 * n)
    (hag : ∀ j < hh.length - hh.length % 2, hh.getD j 0 = hh'.getD j 0) :
    fxCenter S t tg hh = fxCenter S t tg hh' := by
  obtain ⟨L, hn⟩ := k_n_pow hS
  have htn := tn_eq hS
  unfold fxCenter
  rw [← hl]
  show ((walk (fxArith S t) t.n tg fun j => hh.getD j 0).centers t.n).getD hh.length
      (fxArith S t).zero =
    ((walk (fxArith S t) t.n tg fun j => hh'.getD j 0).centers t.n).getD hh.length
      (fxArith S t).zero
  unfold WalkOut.centers
  have hd : (fxArith S t).zero = (⟨0, 0, (fxArith S t).zero⟩ : Visit ℤ).center := rfl
  rw [hd, List.getD_map, List.getD_map,
    walk_visit_pair (fxArith S t) L t.n (by rw [htn]; exact hn) tg _ _ hh.length
      (by rw [htn]; exact hlt) hag]

theorem leaf_pos (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (i : ℕ) :
    (isigmaBounds (degOf n)).1 ≤ t.leaves.getD (stepSlot t.n i) 0 ∧
      t.leaves.getD (stepSlot t.n i) 0 ≤ (isigmaBounds (degOf n)).2 ∧
      0 < (isigmaBounds (degOf n)).1 := by
  have htn := tn_eq hS
  have hn2 : 2 ≤ n := by rcases hS.key.deg with rfl | rfl <;> norm_num
  have hb := Math.StreamWalk.inRange_leaf t hS.guarantee.in_range (stepSlot t.n i)
    (stepSlot_lt_all _ _ (by rw [htn]; exact hn2))
  rw [← degOf_eq hS] at hb
  refine ⟨hb.1, hb.2, ?_⟩
  unfold degOf; cases Storage.degreeOf (KeyDomain.logn n) <;> norm_num [isigmaBounds]

/-- The policy of a block is admitted. -/
theorem polOf_admitted (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (H : List ℤ) : PolicyAdmitted (degOf n) (polOf S t tg H) := by
  intro prev
  unfold polOf
  split_ifs
  · obtain ⟨h1, h2, -⟩ := leaf_pos hS (H.length + prev.length)
    exact ⟨h1, h2, Math.StreamWalk.centerFrac_lt _, Math.StreamWalk.centerFrac_lt _⟩
  · rw [degOf_eq hS]
    refine ⟨le_rfl, ?_, by norm_num, by norm_num⟩
    cases Storage.degreeOf t.logn <;> norm_num [isigmaBounds]

/-- The draw parameters of the policy are those of the candidate. -/
theorem polOf_params (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (H prev : List ℤ) (hH : H.length % 2 = 0) (hlt : H.length + prev.length < 2 * t.n) :
    drawParams (polOf S t tg H) prev = (t.leaves.getD (stepSlot t.n (H.length + prev.length)) 0,
      (fxCenter S t tg (H ++ liftZ S t tg H prev) % 2 ^ 64).toNat) := by
  have htn := tn_eq hS
  have hev : t.n % 2 = 0 := by rw [htn]; rcases hS.key.deg with rfl | rfl <;> norm_num
  set ℓ := prev.length with hℓ
  have htl : (prev.take (ℓ - ℓ % 2)).length = ℓ - ℓ % 2 := by simp; omega
  unfold drawParams
  dsimp only
  rw [← hℓ]
  unfold polOf
  rw [ite_eq_left (by rw [htl]; omega), htl]
  dsimp only
  have hslot : stepSlot t.n (H.length + (ℓ - ℓ % 2)) = stepSlot t.n (H.length + ℓ) := by
    rw [← stepSlot_pair t.n (H.length + ℓ) hev]; congr 1; omega
  rw [hslot]
  congr 1
  by_cases hp : ℓ % 2 = 0
  · rw [ite_eq_left hp, show ℓ - ℓ % 2 = ℓ by omega, hℓ, List.take_length]
  · rw [ite_eq_right hp]
    congr 2
    have hlen : (liftZ S t tg H prev).length = ℓ := liftL_length _ _ _
    have hlen' : (liftZ S t tg H (prev.take (ℓ - ℓ % 2))).length = ℓ - ℓ % 2 := by
      rw [liftZ, liftL_length, htl]
    refine fxCenter_pair hS tg _ _
      (by simp only [List.length_append, hlen, hlen', List.length_singleton]; omega)
      (by simp only [List.length_append, hlen', List.length_singleton]; rw [← htn]; omega)
      fun j hj => ?_
    simp only [List.length_append, hlen', List.length_singleton] at hj
    rw [show liftZ S t tg H (prev.take (ℓ - ℓ % 2)) = (liftZ S t tg H prev).take (ℓ - ℓ % 2) from
      liftL_take _ _ _ _]
    exact getD_append_take H (liftZ S t tg H prev) [0] (ℓ - ℓ % 2) j (by omega) (by omega)

/-! ### Supports and finiteness -/

theorem frac_lt (c : ℤ) : (c % 2 ^ 64).toNat < 2 ^ 64 := by
  simpa [FalconQ64.Spec.H] using Math.StreamWalk.centerFrac_lt c

/-- The outputs of one draw are `⌊c⌋ + [-18, 19]` (`oneCore_out_mem`). -/
theorem K_out_mem (deg : Degree) (hp : ℕ × ℕ) (k : ℕ) (hc : hp.2 < 2 ^ 64) (zk : ℤ × ℕ)
    (hz : zk ∈ (K deg hp k).support) : -18 ≤ zk.1 ∧ zk.1 ≤ 19 := by
  unfold K at hz
  split_ifs at hz
  · rw [PMF.support_map] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact oneCore_out_mem _ _ _ _ _ _ hc
  · rw [PMF.support_map] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact oneCore_out_mem _ _ _ _ _ _ hc

/-- The remaining reserve count never increases. -/
theorem K_snd_le (deg : Degree) (hp : ℕ × ℕ) (k : ℕ) (zk : ℤ × ℕ) (hz : zk ∈ (K deg hp k).support) :
    zk.2 ≤ k := by
  unfold K at hz
  split_ifs at hz
  · rw [PMF.support_map] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact Nat.zero_le _
  · rw [PMF.support_map] at hz
    obtain ⟨x, -, rfl⟩ := hz
    dsimp only
    split_ifs <;> omega

theorem K_finite (deg : Degree) (hp : ℕ × ℕ) (k : ℕ) (hc : hp.2 < 2 ^ 64) :
    (K deg hp k).support.Finite := by
  refine ((Finset.Icc (-18 : ℤ) 19 ×ˢ Finset.range (k + 1)).finite_toSet).subset fun zk hz => ?_
  have h1 := K_out_mem deg hp k hc zk hz
  have h2 := K_snd_le deg hp k zk hz
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc, Finset.mem_range]
  exact ⟨h1, by omega⟩

theorem drawParams_lt (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) (prev : List ℤ) :
    (drawParams π prev).2 < 2 ^ 64 := by
  unfold drawParams
  dsimp only
  split_ifs
  · exact (hπ _).2.2.1
  · exact (hπ _).2.2.2

theorem qKernel_finite (S : Tables) (t : Storage.ExpandedKey) (tg : Target) (pre : List (ℤ × ℕ)) :
    (directQKernel S t tg pre).support.Finite := by
  unfold directQKernel; dsimp only; rw [PMF.support_map]; exact (K_finite _ _ _ (frac_lt _)).image _

theorem qBlock_finite (S : Tables) (t : Storage.ExpandedKey) (tg : Target) (cs : List (List ℤ)) :
    (qBlock S t tg cs).support.Finite := by
  unfold qBlock; rw [PMF.support_map]
  exact (k4_seqDist_finite _ (qKernel_finite S t tg) _ _).image _

theorem qBlock_length (S : Tables) (t : Storage.ExpandedKey) (tg : Target) (cs : List (List ℤ))
    (x : List ℤ) (hx : x ∈ (qBlock S t tg cs).support) : x.length = positions := by
  unfold qBlock at hx; rw [PMF.support_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [List.length_map]; exact seqDist_length _ _ _ _ hy

theorem distQd_finite (S : Tables) (t : Storage.ExpandedKey) (tg : Target) :
    (distQd S t tg).support.Finite := by
  unfold distQd; rw [PMF.support_map]
  exact (k4_seqDist_finite _ (qKernel_finite S t tg) _ _).image _

theorem attQd_finite (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget) :
    (attQd S t st).support.Finite := by
  unfold attQd; rw [PMF.support_map]; exact (distQd_finite S t st.tg).image _

theorem blockDist_finite (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π) :
    (blockDist deg π).support.Finite := by
  unfold blockDist; rw [PMF.support_map]
  exact (k4_seqDist_finite _ (fun _ => K_finite _ _ _ (drawParams_lt deg π hπ _)) _ _).image _

theorem gaussKernel_full (deg : Degree) (π : Policy) (hπ : PolicyAdmitted deg π)
    (hV : 0 < (isigmaBounds deg).1) (prev : List ℤ) (z : ℤ) :
    z ∈ (gaussKernel π prev).support := by
  unfold gaussKernel
  dsimp only
  apply k4_gaussPMF_support
  have h1 : (isigmaBounds deg).1 ≤ (drawParams π prev).1 := (hπ _).1
  exact div_ne_zero (by exact_mod_cast (lt_of_lt_of_le hV h1).ne') (by positivity)

theorem gKernel_v (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (i : ℕ) :
    1 / storedSigma t i = ((t.leaves.getD (stepSlot t.n i) 0 : ℕ) : ℝ) / 2 ^ 64 ∧
      ((t.leaves.getD (stepSlot t.n i) 0 : ℕ) : ℝ) / 2 ^ 64 ≠ 0 := by
  obtain ⟨h1, -, h0⟩ := leaf_pos hS i
  refine ⟨by unfold storedSigma; rw [one_div_div], ?_⟩
  exact div_ne_zero (by exact_mod_cast (lt_of_lt_of_le h0 h1).ne') (by positivity)

theorem gKernel_full (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (pre : List ℤ) (z : ℤ) : z ∈ (gKernel S t tg pre).support := by
  unfold gKernel
  apply k4_gaussPMF_support
  rw [(gKernel_v hS pre.length).1]
  exact (gKernel_v hS pre.length).2

theorem gKernel_dens (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (pre : List ℤ) (z : ℤ) : dens (gKernel S t tg pre) z =
      discreteGaussian ((fxCenter S t tg pre : ℝ) / 2 ^ 64) (1 / storedSigma t pre.length) z := by
  unfold gKernel
  rw [gaussPMF_dens]
  rw [(gKernel_v hS pre.length).1]
  exact (gKernel_v hS pre.length).2

/-! ### One block of the candidate is the block distribution of `polOf` -/

/-- Kernel correspondence for `Q_direct` inside a block. -/
theorem qKernel_corr (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (Y : List ℤ) (hY : Y.length % positions = 0) (hlt : Y.length + positions ≤ 2 * t.n)
    (apre : List (ℤ × ℕ)) (hl : apre.length < positions) :
    directQKernel S t tg (Y.map (fun z => (z, suffixCount)) ++
        liftL (stepQ S t tg) (Y.map (fun z => (z, suffixCount))) apre) =
      (blockKernel (Storage.degreeOf t.logn) (polOf S t tg Y) apre).map
        (stepQ S t tg (Y.map (fun z => (z, suffixCount)) ++
        liftL (stepQ S t tg) (Y.map (fun z => (z, suffixCount))) apre)) := by
  have hpos : positions = 128 := rfl
  have hY' := hY
  have hlt' := hlt
  have hl' := hl
  rw [hpos] at hY' hlt' hl'
  set Hp := Y.map (fun z => (z, suffixCount)) with hHp
  have hHpf : Hp.map Prod.fst = Y := by simp [Hp, Function.comp_def]
  set bpre := Hp ++ liftL (stepQ S t tg) Hp apre with hb
  have hfst : bpre.map Prod.fst = Y ++ liftZ S t tg Y (apre.map Prod.fst) := by
    rw [hb, List.map_append, liftQ_fst, hHpf]
  have hlen : bpre.length = Y.length + apre.length := by
    simp [hb, Hp, liftL_length]
  have hpar := polOf_params hS tg Y (apre.map Prod.fst) (by omega)
    (by rw [List.length_map]; omega)
  have hk : (if bpre.length % positions = 0 then suffixCount
      else (bpre.getLast?.map Prod.snd).getD suffixCount) =
      (apre.getLast?.map Prod.snd).getD suffixCount := by
    by_cases h0 : apre = []
    · subst h0
      rw [ite_eq_left (by rw [hlen]; simpa using hY)]
      rfl
    · have h1 := List.length_pos_iff.2 h0
      rw [ite_eq_right (by rw [hlen, hpos]; omega)]
      rw [← List.getLast?_map, ← List.getLast?_map, hb, List.map_append, liftQ_snd,
        getLast?_append_ne_nil _ _ (by simpa using h0)]
  unfold directQKernel blockKernel
  dsimp only
  rw [hk, hpar, ← hfst, List.length_map, ← hlen]
  rfl

/-- **One block of `Q_direct`** (hidden count reset, earlier outputs `Y`) is the push-forward of
`DirectGroup.blockDist deg (polOf Y)` under the lift `liftZ Y`. -/
theorem qBlock_eq (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (Y : List ℤ) (hY : Y.length % positions = 0) (hlt : Y.length + positions ≤ 2 * t.n) :
    (seqDist (directQKernel S t tg) positions (Y.map fun z => (z, suffixCount))).map
        (List.map Prod.fst) =
      (blockDist (Storage.degreeOf t.logn) (polOf S t tg Y)).map (liftZ S t tg Y) := by
  have hlift := seqDist_lift (blockKernel (Storage.degreeOf t.logn) (polOf S t tg Y))
    (directQKernel S t tg) (stepQ S t tg)
    (fun apre bpre => bpre = Y.map (fun z => (z, suffixCount)) ++
      liftL (stepQ S t tg) (Y.map fun z => (z, suffixCount)) apre) positions
    (fun apre bpre a hr _ _ => by rw [hr, liftL_append, List.append_assoc])
    (fun apre bpre hr hl => by rw [hr]; exact qKernel_corr hS tg Y hY hlt apre hl)
    positions [] (Y.map fun z => (z, suffixCount)) (by simp [liftL]) (by simp)
  unfold blockDist
  rw [PMF.map_comp, ← hlift, PMF.map_comp]
  congr 1
  funext apre
  simp only [Function.comp]
  rw [liftQ_fst]
  simp [Function.comp_def]

/-- Kernel correspondence for `G` inside a block (translation invariance, `k5_gauss_shift`). -/
theorem gKernel_corr (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (Y : List ℤ) (hY : Y.length % positions = 0) (hlt : Y.length + positions ≤ 2 * t.n)
    (apre : List ℤ) (hl : apre.length < positions) :
    gKernel S t tg (Y ++ liftZ S t tg Y apre) =
      (gaussKernel (polOf S t tg Y) apre).map (stepZ S t tg (Y ++ liftZ S t tg Y apre)) := by
  have hpos : positions = 128 := rfl
  rw [hpos] at hY hlt hl
  have hlen : (Y ++ liftZ S t tg Y apre).length = Y.length + apre.length := by
    simp [liftZ, liftL_length]
  have hpar := polOf_params hS tg Y apre (by omega) (by omega)
  obtain ⟨hσ, hv⟩ := gKernel_v hS (Y.length + apre.length)
  unfold gKernel gaussKernel
  dsimp only
  rw [hpar, hlen, hσ]
  dsimp only
  apply dens_ext
  intro z
  rw [gaussPMF_dens _ _ hv, show stepZ S t tg (Y ++ liftZ S t tg Y apre) =
    (fun r => fxCenter S t tg (Y ++ liftZ S t tg Y apre) / 2 ^ 64 + r) from rfl, dens_map_add,
    gaussPMF_dens _ _ hv]
  have e := k5_gauss_shift (fxCenter S t tg (Y ++ liftZ S t tg Y apre))
    (((t.leaves.getD (stepSlot t.n (Y.length + apre.length)) 0 : ℕ) : ℝ) / 2 ^ 64)
    (z - fxCenter S t tg (Y ++ liftZ S t tg Y apre) / 2 ^ 64)
  rw [show fxCenter S t tg (Y ++ liftZ S t tg Y apre) / 2 ^ 64 +
    (z - fxCenter S t tg (Y ++ liftZ S t tg Y apre) / 2 ^ 64) = z by ring] at e
  rw [e]
  have hH : ((FalconQ64.Spec.H : ℕ) : ℝ) = 2 ^ 64 := by norm_num [FalconQ64.Spec.H]
  rw [hH]

/-- One block of `G` is the push-forward of `gaussBlockDist (polOf Y)` under `liftZ Y`. -/
theorem gBlock_eq (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (Y : List ℤ) (hY : Y.length % positions = 0) (hlt : Y.length + positions ≤ 2 * t.n) :
    seqDist (gKernel S t tg) positions Y = (gaussBlockDist (polOf S t tg Y)).map (liftZ S t tg Y) := by
  unfold gaussBlockDist liftZ
  exact (seqDist_lift (gaussKernel (polOf S t tg Y)) (gKernel S t tg) (stepZ S t tg)
    (fun apre bpre => bpre = Y ++ liftL (stepZ S t tg) Y apre) positions
    (fun apre bpre a hr _ _ => by rw [hr, liftL_append, List.append_assoc])
    (fun apre bpre hr hl => by rw [hr]; exact gKernel_corr hS tg Y hY hlt apre hl)
    positions [] Y (by simp [liftL]) (by simp)).symm

/-! ### The block moment -/

/-- **Per-block moment** from `block_moment_bound`: conditionally on the earlier blocks,
`E_G[(Q/G)^β] ≤ exp((β-1) · 128 log(1+δ))`. -/
theorem block_moment (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (β δ : ℝ) (hβ : 1 < β) (hδ : 0 ≤ δ) (hblock : block_moment_bound (degOf n) β δ)
    (cs : List (List ℤ)) (hcs : ∀ c ∈ cs, c.length = positions)
    (hlt : cs.flatten.length + positions ≤ 2 * t.n) :
    likMoment β (dens (qBlock S t tg cs)) (dens (gBlock S t tg cs)) ≤
      Real.exp ((β - 1) * (positions * Real.log (1 + δ))) := by
  have hβ0 : (0 : ℝ) < β := by linarith
  have hY : cs.flatten.length % positions = 0 := by
    rw [flatten_length_of_blocks positions cs hcs]; simp
  have hq : qBlock S t tg cs = (blockDist (Storage.degreeOf t.logn) (polOf S t tg cs.flatten)).map
      (liftZ S t tg cs.flatten) :=
    qBlock_eq hS tg cs.flatten hY hlt
  have hg : gBlock S t tg cs =
      (gaussBlockDist (polOf S t tg cs.flatten)).map (liftZ S t tg cs.flatten) :=
    gBlock_eq hS tg cs.flatten hY hlt
  set π := polOf S t tg cs.flatten with hπ
  have hadm := polOf_admitted hS tg cs.flatten
  have hV := (leaf_pos hS 0).2.2
  rw [degOf_eq hS] at hblock hadm hV
  have hsupp : (blockDist (Storage.degreeOf t.logn) π).support ⊆ (gaussBlockDist π).support := by
    intro x hx
    unfold blockDist at hx; rw [PMF.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact seqDist_full_support _ (gaussKernel_full _ π hadm hV) _ _ _
      (by rw [List.length_map]; exact seqDist_length _ _ _ _ hy)
  have hs := k4_summable_of_finite (blockDist (Storage.degreeOf t.logn) π) (gaussBlockDist π)
    (blockDist_finite _ π hadm) hβ0
  rw [hq, hg, dens_map, dens_map]
  refine (likMoment_pushR_le hβ _ _ _ (dens_isProb _).nonneg (dens_isProb _).nonneg
    (dens_isProb _).summable (dens_isProb _).summable (absCont_of_support _ _ hsupp) hs).trans ?_
  have hpos := likMoment_pos hβ _ _ (dens_isProb _) (dens_isProb _).nonneg
    (absCont_of_support _ _ hsupp) hs
  refine moment_le_of_renyiNatT hβ _ _ hpos ?_
  have hb := hblock π hadm
  have hp : (0 : ℝ) < (positions : ℝ) := by norm_num [positions]
  have hlog : renyiNatPMF β (blockDist (Storage.degreeOf t.logn) π) (gaussBlockDist π) / positions <
      Real.log (1 + δ) :=
    (Real.lt_log_iff_exp_lt (by linarith)).2 (by linarith)
  rw [div_lt_iff₀ hp] at hlog
  show renyiNatPMF β (blockDist (Storage.degreeOf t.logn) π) (gaussBlockDist π) ≤ _
  linarith

/-! ### One candidate -/

theorem distQd_blocks (S : Tables) (t : Storage.ExpandedKey) (tg : Target) (B : ℕ)
    (hB : 2 * t.n = positions * B) :
    distQd S t tg = (seqDist (qBlock S t tg) B []).map List.flatten := by
  have hbl := seqDist_blocks (directQKernel S t tg) positions B []
  simp only [List.flatten_nil] at hbl
  unfold distQd
  rw [hB, hbl, PMF.map_comp,
    show (List.map Prod.fst ∘ List.flatten) =
      (List.flatten ∘ List.map (List.map Prod.fst) : List (List (ℤ × ℕ)) → List ℤ) from
      funext fun l => by simp [List.map_flatten], ← PMF.map_comp,
    seqDist_map_map (fun cs => seqDist (directQKernel S t tg) positions cs.flatten) (qBlock S t tg)
      (List.map Prod.fst) (fun cs => ∀ c ∈ cs, c.length = positions) ?_ ?_ B [] (by simp)]
  · rfl
  · intro cs a hcs ha c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hcs c hc
    · rw [List.mem_singleton] at hc
      subst hc
      exact seqDist_length _ _ _ _ ha
  · intro cs hcs
    unfold qBlock
    congr 1
    apply seqDist_prefix_congr
    intro p
    apply qKernel_congr
    · simp [List.map_flatten, List.map_map, Function.comp_def]
    · rw [flatten_length_of_blocks positions cs hcs]; simp

theorem gPath_blocks (S : Tables) (t : Storage.ExpandedKey) (tg : Target) (B : ℕ)
    (hB : 2 * t.n = positions * B) :
    gPath S t tg = (seqDist (gBlock S t tg) B []).map List.flatten := by
  have hbl := seqDist_blocks (gKernel S t tg) positions B []
  simp only [List.flatten_nil] at hbl
  unfold gPath gBlock
  rw [hB, hbl]

/-- Paths of `Q_direct` have length `2n` and each output lies in the forty integers of its prefix
(the 37 direct cells, `directOffsets_subset`). -/
theorem distQd_support (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (p : List ℤ) (hp : p ∈ (distQd S t tg).support) :
    p.length = 2 * n ∧
      ∀ i (hi : i < p.length), p[i] ∈ (directTreeData S t f g F G tg).S (p.take i) := by
  unfold distQd at hp
  rw [PMF.support_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hql := seqDist_length _ _ _ _ hq
  have hqs := seqDist_supported _ _ _ _ hq
  refine ⟨by rw [List.length_map, hql, tn_eq hS], fun i hi => ?_⟩
  have hi' : i < q.length := by simpa using hi
  have hm := hqs i hi'
  simp only [List.nil_append] at hm
  unfold directQKernel at hm
  dsimp only at hm
  rw [PMF.support_map] at hm
  obtain ⟨zk, hzk, he⟩ := hm
  have hb := K_out_mem _ _ _ (frac_lt _) zk hzk
  have e1 : (List.map Prod.fst q)[i] =
      fxCenter S t tg ((q.take i).map Prod.fst) / 2 ^ 64 + zk.1 := by
    rw [List.getElem_map, ← he]
  have e2 : (List.map Prod.fst q).take i = (q.take i).map Prod.fst := by rw [List.map_take]
  rw [e1]
  show _ ∈ offsets.image (fun x => baseInt S t tg ((List.map Prod.fst q).take i) + x)
  rw [e2]
  exact Finset.mem_image.2 ⟨zk.1, by simp only [offsets, Finset.mem_Icc]; omega, rfl⟩

theorem seqDens_pos {α : Type} (k : List α → α → ℝ) :
    ∀ (m : ℕ) (pre p : List α), p.length = m →
      (∀ i (hi : i < p.length), 0 < k (pre ++ p.take i) p[i]) → 0 < seqDens k m pre p
  | 0, _, [], _, _ => by simp [seqDens]
  | 0, _, _ :: _, hl, _ => by simp at hl
  | m + 1, _, [], hl, _ => by simp at hl
  | m + 1, pre, z :: zs, hl, hp => by
    rw [seqDens_succ_cons]
    have h0 := hp 0 (by simp)
    simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at h0
    refine mul_pos h0 (seqDens_pos k m (pre ++ [z]) zs (by simpa using hl) fun i hi => ?_)
    have := hp (i + 1) (by simp; omega)
    simpa [List.take_succ_cons, List.append_assoc] using this

/-- `Q_direct ≪ V1`. -/
theorem distQd_sub_V1 (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target) :
    (distQd S t tg).support ⊆ (distV1 S t f g F G tg).support := by
  intro p hp
  obtain ⟨hl, hsup⟩ := distQd_support hS tg p hp
  rw [← dens_ne_zero_iff, DirectTree.distV1_dens hS tg]
  refine ne_of_gt (seqDens_pos _ _ _ _ hl fun i hi => ?_)
  simp only [List.nil_append]
  obtain ⟨-, -, hin, hpos⟩ := DirectTree.vWeight_unit hS tg (p.take i) (by simp; omega)
  exact div_pos (hin _ (hsup i hi)).2 hpos

/-- **`Q_direct → V1`, one candidate**: `D_β(Q_direct‖V1) ≤ 2n δ` nats, from the block bound. -/
theorem candidate_direct_renyi (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (β δ : ℝ) (hβ : 1 < β) (hδ : 0 ≤ δ)
    (hblock : block_moment_bound (degOf n) β δ) :
    renyiNatPMF β (distQd S t tg) (distV1 S t f g F G tg) ≤ 2 * n * δ := by
  have htn := tn_eq hS
  have hβ0 : (0 : ℝ) < β := by linarith
  have hB : 2 * t.n = positions * (n / 64) := by
    rw [htn]; rcases hS.key.deg with rfl | rfl <;> rfl
  set B := n / 64 with hBdef
  set X : ℝ := positions * Real.log (1 + δ) with hXdef
  have hX : 0 ≤ X := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  -- blocks
  have h1 : renyiNatPMF β (seqDist (qBlock S t tg) B []) (seqDist (gBlock S t tg) B []) ≤ B * X := by
    refine renyiNatPMF_seqDist_le hβ hX _ _ B []
      (fun hh => k4_summable_of_finite _ _ (qBlock_finite S t tg hh) hβ0) ?_
    intro hh hl hsupp
    simp only [List.nil_append]
    have hcs : ∀ c ∈ hh, c.length = positions := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have := hsupp i hi
      simp only [List.nil_append] at this
      exact qBlock_length S t tg _ _ this
    refine block_moment hS tg β δ hβ hδ hblock hh hcs ?_
    rw [flatten_length_of_blocks positions hh hcs, hB]
    have : hh.length + 1 ≤ B := hl
    nlinarith
  -- flattening
  have hsuppQG : (seqDist (qBlock S t tg) B []).support ⊆ (seqDist (gBlock S t tg) B []).support :=
    k4_seqDist_support_mono _ _ _ _ fun hh _ x hx =>
      seqDist_full_support _ (gKernel_full hS tg) _ _ _ (qBlock_length S t tg hh x hx)
  have h2 : renyiNatPMF β (distQd S t tg) (gPath S t tg) ≤ B * X := by
    rw [distQd_blocks S t tg B hB, gPath_blocks S t tg B hB]
    exact (renyiNatPMF_map_le hβ _ _ _ hsuppQG (k4_summable_of_finite _ _
      (k4_seqDist_finite _ (qBlock_finite S t tg) _ _) hβ0)).trans h1
  -- `V1 ≥ G` on the support of `Q_direct`
  have hfinQ := distQd_finite S t tg
  have hsQV := k4_summable_of_finite (distQd S t tg) (distV1 S t f g F G tg) hfinQ hβ0
  have hsQG := k4_summable_of_finite (distQd S t tg) (gPath S t tg) hfinQ hβ0
  have hacG : (distQd S t tg).support ⊆ (gPath S t tg).support := fun p hp =>
    seqDist_full_support _ (gKernel_full hS tg) _ _ _ (by rw [htn]; exact (distQd_support hS tg p hp).1)
  have hGV : ∀ p ∈ (distQd S t tg).support,
      dens (gPath S t tg) p ≤ dens (distV1 S t f g F G tg) p := by
    intro p hp
    obtain ⟨hl, hsup⟩ := distQd_support hS tg p hp
    unfold gPath
    rw [seqDist_toReal, DirectTree.distV1_dens hS tg, htn]
    refine seqDens_mono _ _
      (fun hh z => hh.length < 2 * n ∧ z ∈ (directTreeData S t f g F G tg).S hh)
      (fun _ _ => ENNReal.toReal_nonneg) ?_ (2 * n) [] p ?_
    · rintro hh z ⟨hhl, hz⟩
      obtain ⟨-, -, hin, hpos⟩ := DirectTree.vWeight_unit hS tg hh hhl
      have hσ := (k_sigma_le hS hh.length hhl).1
      have hv : (1 / storedSigma t hh.length) ≠ 0 := (one_div_pos.2 hσ).ne'
      have hle1 : ∑ y ∈ (directTreeData S t f g F G tg).S hh,
          (directTreeData S t f g F G tg).vWeight hh y ≤ 1 := by
        rw [Finset.sum_congr rfl fun y hy => (hin y hy).1]
        calc _ ≤ ∑' y, discreteGaussian ((fxCenter S t tg hh : ℝ) / 2 ^ 64)
              (1 / storedSigma t hh.length) y :=
              (discreteGaussian_summable hv).sum_le_tsum _
                (fun y _ => (discreteGaussian_pos hv y).le)
          _ = 1 := discreteGaussian_tsum hv
      show dens (gKernel S t tg hh) z ≤ (directTreeData S t f g F G tg).vWeight hh z /
        ∑ y ∈ (directTreeData S t f g F G tg).S hh, (directTreeData S t f g F G tg).vWeight hh y
      rw [gKernel_dens hS tg hh z, ← (hin z hz).1]
      exact le_div_self (hin z hz).2.le hpos hle1
    · intro i hi
      simp only [List.nil_append]
      exact ⟨by simp; omega, hsup i hi⟩
  have hmom : likMoment β (dens (distQd S t tg)) (dens (distV1 S t f g F G tg)) ≤
      likMoment β (dens (distQd S t tg)) (dens (gPath S t tg)) := by
    unfold likMoment
    refine hsQV.tsum_le_tsum (fun p => ?_) hsQG
    by_cases hp : p ∈ (distQd S t tg).support
    · apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      have hG0 : 0 < dens (gPath S t tg) p :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ((dens_ne_zero_iff _ _).2 (hacG hp)))
      exact Real.rpow_le_rpow_of_nonpos hG0 (hGV p hp) (by linarith)
    · have h0 : dens (distQd S t tg) p = 0 := by
        unfold dens; rw [(PMF.apply_eq_zero_iff _ _).2 hp]; rfl
      rw [h0, Real.zero_rpow hβ0.ne', zero_mul, zero_mul]
  have hposG := likMoment_pos hβ _ _ (dens_isProb _) (dens_isProb _).nonneg
    (absCont_of_support _ _ hacG) hsQG
  have hm2 := moment_le_of_renyiNatT hβ _ _ hposG h2
  have h3 : renyiNatPMF β (distQd S t tg) (distV1 S t f g F G tg) ≤ B * X :=
    renyiNatT_le_of_moment hβ (mul_nonneg (Nat.cast_nonneg _) hX) _ _ (dens_isProb _).nonneg
      (dens_isProb _).nonneg (hmom.trans hm2)
  refine h3.trans ?_
  have hlog : Real.log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + δ); linarith
  have hBn : (B : ℝ) * positions = 2 * n := by
    have := congrArg (fun m : ℕ => (m : ℝ)) hB
    push_cast at this
    rw [htn] at this
    linarith
  calc (B : ℝ) * X = ((B : ℝ) * positions) * Real.log (1 + δ) := by rw [hXdef]; ring
    _ = 2 * n * Real.log (1 + δ) := by rw [hBn]
    _ ≤ 2 * n * δ := mul_le_mul_of_nonneg_left hlog (by positivity)

/-! ### Transcript (`theorem5_direct_rust` (3), first bound) -/

/-- `Q_direct ≪ V1` for the candidate outcomes. -/
theorem attQd_sub_V1 (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) : (attQd S t st).support ⊆ (attV1 S t f g F G st).support := by
  unfold attQd attV1
  rw [PMF.support_map, PMF.support_map]
  exact Set.image_mono (distQd_sub_V1 hS st.tg)

/-- `D_β(attQd‖attV1) ≤ 2n δ` nats at every signing target. -/
theorem attQd_renyi (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (β δ : ℝ) (hβ : 1 < β) (hδ : 0 ≤ δ) (hblock : block_moment_bound (degOf n) β δ)
    (st : SignTarget) : renyiNatPMF β (attQd S t st) (attV1 S t f g F G st) ≤ 2 * n * δ := by
  have hβ0 : (0 : ℝ) < β := by linarith
  unfold attQd attV1
  exact (renyiNatPMF_map_le hβ _ _ _ (distQd_sub_V1 hS st.tg)
    (k4_summable_of_finite _ _ (distQd_finite S t st.tg) hβ0)).trans
    (candidate_direct_renyi hS st.tg β δ hβ hδ hblock)

/-- **`D_β(Q_direct^N‖V1^N) ≤ N · 2n · δ / ln 2` bits** for salted attempts (`saltAtt` on both
sides), every request rule with call contexts and every padding. -/
theorem direct_transcript_QdV1 (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (β δ : ℝ) (hβ : 1 < β) (hδ : 0 ≤ δ) (hblock : block_moment_bound (degOf n) β δ)
    (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome) (N : ℕ) :
    renyiBitPMF β (transcriptDist req (saltAtt (attQd S t)) pad N)
        (transcriptDist req (saltAtt (attV1 S t f g F G)) pad N) ≤
      N * (2 * n) * δ / Real.log 2 := by
  have hX : 0 ≤ 2 * (n : ℝ) * δ := by positivity
  exact (DirectRetry.transcript_saltAtt_renyiBit_le (attQd S t) (attV1 S t f g F G) hβ hX
    (attQd_sub_V1 hS) (attQd_finite S t) (attQd_renyi hS β δ hβ hδ hblock) req pad N).trans_eq
    (by ring)

theorem directBeta_gt (d : Degree) : 1 < directBeta d := by
  cases d <;> norm_num [directBeta]

theorem directDelta_nonneg (d : Degree) : 0 ≤ directDelta d := by
  cases d <;> exact Real.rpow_nonneg (by norm_num) _

theorem directGamma_gt (d : Degree) : (1 : ℝ) < directGamma d := by
  cases d <;> norm_num [directGamma]

/-- The instance of `theorem5_direct_rust` (3): `D_β(Q_direct^N‖V1^N) ≤ B = directB n N` bits at
`β = directBeta` for salted attempts, given `block_moment_bound` at `δ = directDelta`
(`2^-78.769` / `2^-79.873`). -/
theorem direct_transcript_QdV1_target (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (hblock : block_moment_bound (degOf n) (directBeta (degOf n)) (directDelta (degOf n)))
    (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome) (N : ℕ) :
    renyiBitPMF (directBeta (degOf n)) (transcriptDist req (saltAtt (attQd S t)) pad N)
        (transcriptDist req (saltAtt (attV1 S t f g F G)) pad N) ≤ directB n N :=
  direct_transcript_QdV1 hS _ _ (directBeta_gt _) (directDelta_nonneg _) hblock req pad N

end Proofs

/-! ### (b) The two-step Hölder transfer with the integer-reconstruction exception -/

/-- **Abstract forgery transfer** (`Math.forgery_transfer_integer` and the exponent algebra): with
`D_γ(V‖P) ≤ T`, `D_β(Q‖V) ≤ B` bits on every environment's transcript, the ideal and integer
attempts within `ε` in total variation, and the ideal forgery bound `2^-λ` for the
integer-reconstruction experiment, the implemented forgery probability is at most `2^{-(λ - L)}`,
`L = (1-ab)λ + abT + bB + ab N 2^λ ε / ln 2` (`a = (γ-1)/γ`, `b = (β-1)/β`), the first three
terms being `Math.lossL γ β λ T B`. -/
theorem direct_forgery_transfer_abstract {Ω T O : Type} (μ : PMF Ω)
    (req : Ω → List O → Option T) (attQ attV attP attInt : Ω → T → PMF O) (pad : O) (N : ℕ)
    (F : Set (Ω × List O)) {γ β lam Tb Bb ε : ℝ} (hγ : 1 < γ) (hβ : 1 < β) (hε : 0 ≤ ε)
    (hVP : ∀ ω, renyiBitPMF γ (transcriptDist (req ω) (attV ω) pad N)
      (transcriptDist (req ω) (attP ω) pad N) ≤ Tb)
    (hQV : ∀ ω, renyiBitPMF β (transcriptDist (req ω) (attQ ω) pad N)
      (transcriptDist (req ω) (attV ω) pad N) ≤ Bb)
    (hacVP : ∀ ω, (transcriptDist (req ω) (attV ω) pad N).support ⊆
      (transcriptDist (req ω) (attP ω) pad N).support)
    (hacQV : ∀ ω, (transcriptDist (req ω) (attQ ω) pad N).support ⊆
      (transcriptDist (req ω) (attV ω) pad N).support)
    (hsVP : ∀ ω, Summable fun t => dens (transcriptDist (req ω) (attV ω) pad N) t ^ γ *
      dens (transcriptDist (req ω) (attP ω) pad N) t ^ (1 - γ))
    (hsQV : ∀ ω, Summable fun t => dens (transcriptDist (req ω) (attQ ω) pad N) t ^ β *
      dens (transcriptDist (req ω) (attV ω) pad N) t ^ (1 - β))
    (hatt : ∀ ω tg, tvPMF (attP ω tg) (attInt ω tg) ≤ ε)
    (hideal : prob (experiment μ fun ω => transcriptDist (req ω) (attInt ω) pad N) F ≤
      (2 : ℝ) ^ (-lam)) :
    prob (experiment μ fun ω => transcriptDist (req ω) (attQ ω) pad N) F ≤
      (2 : ℝ) ^ (-(lam - (lossL γ β lam Tb Bb +
        ((γ - 1) / γ) * ((β - 1) / β) * N * (2 : ℝ) ^ lam * ε / Real.log 2))) := by
  have h := forgery_transfer_integer μ req attQ attV attP attInt pad N F
    hγ hβ hε hVP hQV hacVP hacQV hsVP hsQV hatt hideal
  refine h.trans ?_
  have hβ0 : 0 < β := by linarith
  have hγ0 : 0 < γ := by linarith
  have hγne : γ ≠ 0 := hγ0.ne'
  have hβne : β ≠ 0 := hβ0.ne'
  have ha0 : 0 ≤ (1 - 1 / γ) * (1 - 1 / β) := by
    have : 1 / β ≤ 1 := by rw [div_le_one hβ0]; linarith
    have : 1 / γ ≤ 1 := by rw [div_le_one hγ0]; linarith
    exact mul_nonneg (by linarith) (by linarith)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 ≤ (N : ℝ) * (2 : ℝ) ^ lam * ε := by positivity
  have e1 : (2 : ℝ) ^ (-lam) * (2 : ℝ) ^ lam = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have e2 : (2 : ℝ) ^ ((N : ℝ) * (2 : ℝ) ^ lam * ε / Real.log 2) =
      Real.exp ((N : ℝ) * (2 : ℝ) ^ lam * ε) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; field_simp
  have hsum : (2 : ℝ) ^ (-lam) + N * ε ≤
      (2 : ℝ) ^ (-lam) * (2 : ℝ) ^ ((N : ℝ) * (2 : ℝ) ^ lam * ε / Real.log 2) := by
    rw [e2]
    have hx : (2 : ℝ) ^ (-lam) * ((N : ℝ) * (2 : ℝ) ^ lam * ε) = N * ε := by
      calc _ = (N : ℝ) * ε * ((2 : ℝ) ^ (-lam) * (2 : ℝ) ^ lam) := by ring
        _ = _ := by rw [e1, mul_one]
    calc (2 : ℝ) ^ (-lam) + N * ε = (2 : ℝ) ^ (-lam) * (1 + (N : ℝ) * (2 : ℝ) ^ lam * ε) := by
          rw [mul_add, mul_one, hx]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp ((N : ℝ) * (2 : ℝ) ^ lam * ε)]) (by positivity)
  have hpow : ((2 : ℝ) ^ (-lam) + N * ε) ^ ((1 - 1 / γ) * (1 - 1 / β)) ≤
      (2 : ℝ) ^ ((-lam + (N : ℝ) * (2 : ℝ) ^ lam * ε / Real.log 2) *
        ((1 - 1 / γ) * (1 - 1 / β))) := by
    calc _ ≤ ((2 : ℝ) ^ (-lam) * (2 : ℝ) ^ ((N : ℝ) * (2 : ℝ) ^ lam * ε / Real.log 2)) ^
          ((1 - 1 / γ) * (1 - 1 / β)) :=
          Real.rpow_le_rpow (add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hε)) hsum ha0
      _ = _ := by rw [← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]
  calc _ ≤ (2 : ℝ) ^ ((1 - 1 / β) * Bb + (1 - 1 / β) * (1 - 1 / γ) * Tb) *
        (2 : ℝ) ^ ((-lam + (N : ℝ) * (2 : ℝ) ^ lam * ε / Real.log 2) *
          ((1 - 1 / γ) * (1 - 1 / β))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        unfold lossL lossL0
        field_simp
        ring

/-- **Forgery bound for the direct signer** (salted attempts): for any environment distribution `μ`
over returned keys and adversary coins, and any request rule with call contexts (the adversary sees
every attempt outcome: signatures, failures, attempt counts), an ideal forgery bound `2^-λ` for the
integer-reconstruction experiment with the same fresh-salt rule (`saltAtt` of
`Math.IntegerReference.attInt`: the exact Gaussian path distribution `P` with integer reconstruction on
signing targets) gives `2^{-(λ - directLoss n N)}` for the implemented direct signer
(`saltAtt (attQd …)`), given the block bound. `ε = directEps n` enters through
`Math.IntegerReference.attP_attInt_tv` per target, lifted to attempts by
`DirectRetry.saltAtt_tv_le`. -/
theorem direct_forgery_transfer (n : ℕ) {Ω : Type} (μ : PMF Ω) (key : Ω → ForgeryBound.ReturnedKey n)
    (req : Ω → List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome) (N : ℕ)
    (F : Set (Ω × List CandidateOutcome))
    (hblock : block_moment_bound (degOf n) (directBeta (degOf n)) (directDelta (degOf n)))
    (lam : ℝ)
    (hideal : prob (experiment μ fun ω => transcriptDist (req ω)
        (saltAtt (IntegerReference.attInt (key ω).S (key ω).t (key ω).f (key ω).g (key ω).F
          (key ω).G)) pad N) F ≤ (2 : ℝ) ^ (-lam)) :
    prob (experiment μ fun ω => transcriptDist (req ω) (saltAtt (attQd (key ω).S (key ω).t)) pad N)
        F ≤ (2 : ℝ) ^ (-(lam - directLossAt n N lam)) := by
  have hβ := directBeta_gt (degOf n)
  have hβ0 : (0 : ℝ) < directBeta (degOf n) := by linarith
  have hε : 0 ≤ directEps n := by unfold directEps; split_ifs <;> positivity
  have hγ := directGamma_gt (degOf n)
  have hγ0 : (0 : ℝ) < directGamma (degOf n) := by linarith
  refine (direct_forgery_transfer_abstract μ req
    (fun ω => saltAtt (attQd (key ω).S (key ω).t))
    (fun ω => saltAtt (attV1 (key ω).S (key ω).t (key ω).f (key ω).g (key ω).F (key ω).G))
    (fun ω => saltAtt (Theorem5.attP (key ω).S (key ω).t (key ω).f (key ω).g (key ω).F (key ω).G))
    (fun ω => saltAtt
      (IntegerReference.attInt (key ω).S (key ω).t (key ω).f (key ω).g (key ω).F (key ω).G))
    pad N F (Tb := directT n N) (Bb := directB n N) (ε := directEps n) hγ hβ hε
    (fun ω => DirectTree.direct_transcript_V1P (key ω).setup (req ω) pad N)
    (fun ω => direct_transcript_QdV1_target (key ω).setup hblock (req ω) pad N)
    (fun ω => Theorem5.k4_transcript_mono _ _ _ pad N fun ctx =>
      DirectRetry.saltAtt_support_mono _ _ (DirectTree.attV1_support (key ω).setup) ctx)
    (fun ω => Theorem5.k4_transcript_mono _ _ _ pad N fun ctx =>
      DirectRetry.saltAtt_support_mono _ _ (attQd_sub_V1 (key ω).setup) ctx)
    (fun ω => k4_summable_of_finite _ _ (k4_seqDist_finite _
      (Theorem5.k4_attemptKernel_finite _ _ pad fun ctx =>
        DirectRetry.saltAtt_finite _ (DirectTree.attV1_finite _ _ _ _ _ _) ctx) _ _) hγ0)
    (fun ω => k4_summable_of_finite _ _ (k4_seqDist_finite _
      (Theorem5.k4_attemptKernel_finite _ _ pad fun ctx =>
        DirectRetry.saltAtt_finite _ (attQd_finite _ _) ctx) _ _) hβ0)
    (fun ω ctx => DirectRetry.saltAtt_tv_le _ _ hε
      (fun st => IntegerReference.attP_attInt_tv (key ω).setup st) ctx)
    hideal).trans_eq ?_
  unfold directLossAt
  rfl

/-- The coefficient of `λ` in `lossL` is `1/α + (1 - 1/α)/β > 0`, so `lossL` increases in `λ`. -/
theorem lossL_mono_lam {α β d df lam lam' : ℝ} (hα : 1 < α) (hβ : 1 < β) (h : lam ≤ lam') :
    lossL α β lam d df ≤ lossL α β lam' d df := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have key : lossL α β lam' d df - lossL α β lam d df =
      (lam' - lam) * (1 / α + (1 - 1 / α) / β) := by
    unfold lossL lossL0
    field_simp
    ring
  have hinv : 1 / α ≤ 1 := by rw [div_le_one hα0]; linarith
  have hc : 0 ≤ 1 / α + (1 - 1 / α) / β :=
    add_nonneg (by positivity) (div_nonneg (by linarith) hβ0.le)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hc]

/-- **The loss increases in the security level**: `directLossAt n N` is monotone in `λ` (the term
`(1-ab)λ` and the term `ab N 2^λ ε / ln 2` increase, `T` and `B` do not depend on `λ`). -/
theorem directLossAt_mono (n N : ℕ) {lam lam' : ℝ} (h : lam ≤ lam') :
    directLossAt n N lam ≤ directLossAt n N lam' := by
  have hβ := directBeta_gt (degOf n)
  have hγ := directGamma_gt (degOf n)
  have hβ0 : (0 : ℝ) < directBeta (degOf n) := by linarith
  have hγ0 : (0 : ℝ) < directGamma (degOf n) := by linarith
  have hε : 0 ≤ directEps n := by unfold directEps; split_ifs <;> positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := lossL_mono_lam (d := directT n N) (df := directB n N) hγ hβ h
  have h2 : (2 : ℝ) ^ lam ≤ (2 : ℝ) ^ lam' := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have hc : 0 ≤ ((directGamma (degOf n) : ℝ) - 1) / (directGamma (degOf n) : ℝ) *
      ((directBeta (degOf n) - 1) / directBeta (degOf n)) * (N : ℝ) :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) hγ0.le) (div_nonneg (by linarith) hβ0.le))
      (Nat.cast_nonneg _)
  have h3 : ((directGamma (degOf n) : ℝ) - 1) / (directGamma (degOf n) : ℝ) *
        ((directBeta (degOf n) - 1) / directBeta (degOf n)) * (N : ℝ) * (2 : ℝ) ^ lam * directEps n /
        Real.log 2 ≤
      ((directGamma (degOf n) : ℝ) - 1) / (directGamma (degOf n) : ℝ) *
        ((directBeta (degOf n) - 1) / directBeta (degOf n)) * (N : ℝ) * (2 : ℝ) ^ lam' * directEps n /
        Real.log 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc) hε) hl.le
  unfold directLossAt
  linarith

/-- With the loss numbers (`direct_loss_numbers`) and `N ≤ 2^64` attempts: for every security level
`λ ≤ 128` (Falcon-512) / `λ ≤ 256` (Falcon-1024), the implemented forgery probability is at most
`2^{-(λ - 0.171)}` / `2^{-(λ - 0.448)}`, from the single ideal-security hypothesis `hideal` on the
integer-reconstruction experiment with the same fresh-salt rule. The loss at `λ` is at most the loss at
`lamTable n` (`directLossAt_mono`). -/
theorem direct_forgery_transfer_numbers (n : ℕ) (hn : n = 512 ∨ n = 1024) {Ω : Type} (μ : PMF Ω)
    (key : Ω → ForgeryBound.ReturnedKey n) (req : Ω → List CandidateOutcome → Option AttemptCtx)
    (pad : CandidateOutcome) (N : ℕ) (hN : N ≤ 2 ^ 64) (F : Set (Ω × List CandidateOutcome))
    (hblock : block_moment_bound (degOf n) (directBeta (degOf n)) (directDelta (degOf n)))
    (hnum : direct_loss_numbers) (lam : ℝ) (hlam : lam ≤ ForgeryBound.lamTable n)
    (hideal : prob (experiment μ fun ω => transcriptDist (req ω)
        (saltAtt (IntegerReference.attInt (key ω).S (key ω).t (key ω).f (key ω).g (key ω).F
          (key ω).G)) pad N) F ≤ (2 : ℝ) ^ (-lam)) :
    prob (experiment μ fun ω => transcriptDist (req ω) (saltAtt (attQd (key ω).S (key ω).t)) pad N)
        F ≤ (2 : ℝ) ^ (-(lam - directLossLimit n)) := by
  have hL : directLossAt n N lam ≤ directLoss n N := by
    rw [directLoss_eq_at]; exact directLossAt_mono n N hlam
  exact (direct_forgery_transfer n μ key req pad N F hblock lam hideal).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hnum n N hn hN]))

end FalconQ64.Math.DirectTransfer
