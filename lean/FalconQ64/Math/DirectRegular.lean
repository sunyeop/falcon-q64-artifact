/-
The probability of an exceptional sampled coordinate in the SamplerZAC experiment.
The event is measured on the candidate path before mapping it to the observable outcome.
-/
import FalconQ64.Math.DirectCandidate
import FalconQ64.Math.DirectBlockClosed
import FalconQ64.Cert.DirectLoss

set_option autoImplicit false

namespace FalconQ64.Math.DirectRegular

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Math.CandidateDist (degOf degOf_512 degOf_1024 distP tn_eq k4_summable_of_finite)
open FalconQ64.Math.GateEvents (signTargetOf signTargetOf_tg coeffList targetOf)
open scoped ENNReal

variable {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

private theorem prob_map {α β : Type} (μ : PMF α) (f : α → β) (A : Set β) :
    prob (μ.map f) A = prob μ (f ⁻¹' A) := by
  simp only [prob, PMF.toOuterMeasure_map_apply]

private theorem prob_bind_le {α β : Type} (μ : PMF α) (κ : α → PMF β) (A : Set β)
    (u : ℝ) (h : ∀ x ∈ μ.support, prob (κ x) A ≤ u) : prob (μ.bind κ) A ≤ u := by
  classical
  have hμ := dens_isProb μ
  have hfinite (x : α) : (κ x).toOuterMeasure A ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum fun y =>
        Set.indicator_le_self' (fun _ _ => zero_le) y).trans (PMF.tsum_coe _).le)
  have hsum : Summable (fun x => dens μ x * prob (κ x) A) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hμ.nonneg _) (prob_nonneg _ _))
      (fun x => by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (prob_le_one (κ x) A) (hμ.nonneg x)) hμ.summable
  have he : prob (μ.bind κ) A = ∑' x, dens μ x * prob (κ x) A := by
    unfold prob dens
    rw [PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq]
    · exact tsum_congr fun x => ENNReal.toReal_mul
    · exact fun x => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hfinite x)
  rw [he, ← mul_one u, ← hμ.tsum_one, ← tsum_mul_left]
  apply hsum.tsum_le_tsum _ (hμ.summable.mul_left u)
  intro x
  rw [mul_comm u]
  by_cases hx : x ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (h x hx) (hμ.nonneg x)
  · simp [dens, (PMF.apply_eq_zero_iff _ _).2 hx]

private theorem event_pow_bound {α : Type} {order lam loss bound : ℝ} (Q P : PMF α) (E : Set α)
    (ho : 1 < order) (hs : Q.support.Finite) (hac : Q.support ⊆ P.support)
    (hd : renyiBitPMF order Q P ≤ loss) (hp : prob P E ≤ (2 : ℝ) ^ (-lam))
    (hb : bound ≤ (lam - loss) * (1 - 1 / order)) : prob Q E ≤ (2 : ℝ) ^ (-bound) := by
  have ho0 : 0 < order := by linarith
  have ha : 0 ≤ 1 - 1 / order := by
    have : 1 / order ≤ 1 := by rw [div_le_one ho0]; linarith
    linarith
  calc
    _ ≤ ((2 : ℝ) ^ loss * prob P E) ^ (1 - 1 / order) :=
      event_transfer_pmf ho Q P hac (k4_summable_of_finite Q P hs ho0) hd E
    _ ≤ ((2 : ℝ) ^ loss * (2 : ℝ) ^ (-lam)) ^ (1 - 1 / order) :=
      Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (prob_nonneg _ _))
        (mul_le_mul_of_nonneg_left hp (by positivity)) ha
    _ ≤ (2 : ℝ) ^ (-bound) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith

private theorem directT_one_le (hn : n = 512 ∨ n = 1024) : directT n 1 ≤ 1 := by
  have hl := Real.log_two_gt_d9
  unfold directT
  apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).2
  rcases hn with rfl | rfl <;> norm_num [degOf_512, degOf_1024, directXNum] at * <;> linarith

private theorem directB_one_le (hn : n = 512 ∨ n = 1024) : directB n 1 ≤ 1 := by
  have hl := Real.log_two_gt_d9
  unfold directB
  apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).2
  rcases hn with rfl | rfl
  · rw [degOf_512]
    have h := mul_le_mul_of_nonneg_left Cert.DirectLoss.directDelta_le_512
      (by norm_num : (0 : ℝ) ≤ 2 * 512)
    norm_num [Cert.DirectLoss.deltaUp512] at h ⊢
    linarith
  · rw [degOf_1024]
    have h := mul_le_mul_of_nonneg_left Cert.DirectLoss.directDelta_le_1024
      (by norm_num : (0 : ℝ) ≤ 2 * 1024)
    norm_num [Cert.DirectLoss.deltaUp1024] at h ⊢
    linarith

/-- The probability of any exceptional coordinate in one candidate at a signing target. -/
theorem distQd_irregular_le (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (distQd S t (signTargetOf t salt c).tg) {zs | ¬ NoReconException t.n zs} ≤
      (2 : ℝ) ^ (-(1783 : ℝ)) := by
  let tg := (signTargetOf t salt c).tg
  let β := directBeta (degOf n)
  let γ : ℝ := directGamma (degOf n)
  have hβ := DirectTransfer.directBeta_gt (degOf n)
  have hγ := DirectTransfer.directGamma_gt (degOf n)
  have hn := hS.key.deg
  have hn' := tn_eq hS
  have hideal : prob (distP f g F G tg) {zs | ¬ NoReconException t.n zs} ≤ (2 : ℝ) ^ (-(1788 : ℝ)) := by
    rw [show tg = targetOf f F c from signTargetOf_tg hS salt c, hn']
    simpa only [NoReconException, not_forall, not_and_or, not_lt] using
      IntegerReference.distP_irregular_le hS.key c
  let k := Cert.DirectTreeBound.consts (degOf n)
  obtain ⟨hsmall, _, hupper⟩ := Cert.DirectTreeBound.tree_certificate n hn
  have hk := Cert.DirectTreeBound.geometry n hn
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htree : renyiBitPMF γ (distV1 S t f g F G tg) (distP f g F G tg) ≤ directT n 1 := by
    unfold renyiBitPMF directT
    apply div_le_div_of_nonneg_right _ hlog.le
    simp only [Nat.cast_one, one_mul]
    exact (DirectTree.candidate_tree_renyi_unit hS tg k hk le_rfl hsmall).trans hupper
  have hblock : renyiBitPMF β (distQd S t tg) (distV1 S t f g F G tg) ≤ directB n 1 := by
    unfold renyiBitPMF directB
    apply div_le_div_of_nonneg_right _ hlog.le
    simp only [Nat.cast_one, one_mul]
    exact DirectTransfer.candidate_direct_renyi hS tg β _ hβ (DirectTransfer.directDelta_nonneg _)
      (DirectBlockClosed.block_moment_target_holds _)
  have hstep1 : (1785 : ℝ) ≤ (1788 - 1) * (1 - 1 / γ) := by
    dsimp [γ]; rcases hn with h | h <;> rw [h] <;> norm_num [degOf_512, degOf_1024, directGamma]
  have hstep2 : (1783 : ℝ) ≤ (1785 - 1) * (1 - 1 / β) := by
    dsimp [β]; rcases hn with h | h <;> rw [h] <;> norm_num [degOf_512, degOf_1024, directBeta]
  have hv := event_pow_bound (distV1 S t f g F G tg) (distP f g F G tg) _ hγ
    (DirectTree.distV1_finite S t f g F G tg) (DirectTree.distV1_support hS tg)
    (htree.trans (directT_one_le hn)) hideal hstep1
  exact event_pow_bound (distQd S t tg) (distV1 S t f g F G tg) _ hβ
    (DirectTransfer.distQd_finite S t tg) (DirectTransfer.distQd_sub_V1 hS tg)
    (hblock.trans (directB_one_le hn)) hv hstep2

private theorem streamRegular_iff (hn : t.n = 512 ∨ t.n = 1024) (st : SignTarget)
    (u rest : List ℕ) (hu : u.length = directStreamLen t.n) :
    directStreamRegular S t st (u ++ rest) ↔ NoReconException t.n (DirectCandidate.candPath S t st.tg u) := by
  obtain ⟨out, s, hd, _⟩ := DirectCandidate.directStreamAttempt_path S t hn st u rest hu
  constructor
  · exact fun h => h _ _ _ hd
  · intro h o zs s' hd'
    rw [hd] at hd'
    cases hd'
    exact h

/-- A context of the code only returns signing targets of the key. -/
theorem attemptTarget_signTargetOf (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (X : List ℕ → ℕ → ℕ) (K : ℕ) (I : SignLoop.SignInput) (salt : List ℕ) (st : SignTarget)
    (hs : attemptTarget X t K I salt = some st) : ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c := by
  unfold attemptTarget at hs
  cases he : SignLoop.hashToPoint t.n K (X (salt ++ I.mu X)) with
  | none => simp [he] at hs
  | some xs =>
    have ⟨hlen, hb⟩ := SignLoop.hashToPoint_range _ _ _ _ he
    have hlen' : xs.length = n := hlen.trans (tn_eq hS)
    let get (i : Fin n) : ℕ := xs[i.val]'(hlen' ▸ i.isLt)
    let c (i : Fin n) : Fin 12289 := ⟨get i, hb _ (List.getElem_mem _)⟩
    have hc : coeffList c = xs := by
      apply List.ext_getElem
      · simp [coeffList, hlen']
      · intro i hi hj
        simp [coeffList, c, get]
    simp only [he, Option.map_some, Option.some.injEq] at hs
    refine ⟨c, ?_⟩
    rw [← hs]
    unfold signTargetAt signTargetOf
    rw [hc]

private theorem prob_congr_support {α : Type} (μ : PMF α) (A B : Set α)
    (h : ∀ x ∈ μ.support, x ∈ A ↔ x ∈ B) : prob μ A = prob μ B := by
  classical
  unfold prob
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  congr 1
  apply tsum_congr
  intro x
  by_cases hx : x ∈ μ.support
  · by_cases hA : x ∈ A
    · simp [Set.indicator_of_mem, hA, (h x hx).mp hA]
    · have hB : x ∉ B := fun hB => hA ((h x hx).mpr hB)
      simp [Set.indicator_of_notMem, hA, hB]
  · simp [(PMF.apply_eq_zero_iff _ _).2 hx, Set.indicator_apply]

/-- An exceptional coordinate in an attempt with a modelled signing target. -/
def AttemptIrregular (S : Tables) (t : Storage.ExpandedKey) (ctx : AttemptCtx) (z : List ℕ) : Prop :=
  ∃ st, ctx (z.take saltLen) = some st ∧ ¬ directStreamRegular S t st (z.drop saltLen)

private theorem sampler_stream_irregular_le (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) (r : ℕ) :
    prob (streamDist (directStreamLen t.n + r))
      {v | ¬ directStreamRegular S t (signTargetOf t salt c) v} ≤ (2 : ℝ) ^ (-(1783 : ℝ)) := by
  let st := signTargetOf t salt c
  let A : Set (List ℤ) := {zs | ¬ NoReconException t.n zs}
  have hn : t.n = 512 ∨ t.n = 1024 := by rw [tn_eq hS]; exact hS.key.deg
  let C := directStreamLen t.n
  have htake : (streamDist (C + r)).map (List.take C) = streamDist C := by
    rw [DirectCandidate.streamDist_add, PMF.map_bind]
    conv_rhs => rw [← PMF.bind_pure (streamDist C)]
    apply bind_congr_support
    intro u hu
    have hlen := (StreamWalk.streamDist_support_length _ _ hu).1
    rw [PMF.map_comp, show List.take C ∘ (u ++ ·) = fun _ => u from
      funext fun v => List.take_left' hlen]
    exact StreamWalk.map_const' _ _
  calc
    _ = prob (streamDist (C + r)) ((DirectCandidate.candPath S t st.tg ∘ List.take C) ⁻¹' A) := by
      apply prob_congr_support
      intro v hv
      have hlen := (StreamWalk.streamDist_support_length _ _ hv).1
      have htake' : (v.take C).length = C := by rw [List.length_take, hlen]; omega
      have h := streamRegular_iff (S := S) hn st (v.take C) (v.drop C) htake'
      rw [List.take_append_drop] at h
      exact not_congr h
    _ = prob (distQd S t st.tg) A := by
      rw [← prob_map, ← PMF.map_comp, htake, DirectCandidate.candPath_dist hS]
    _ ≤ _ := distQd_irregular_le hS salt c

private theorem attempt_irregular_le (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (ctx : AttemptCtx) (r : ℕ)
    (htarget : ∀ salt st, ctx salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c) :
    prob (streamDist (saltLen + directStreamLen t.n + r)) {z | AttemptIrregular S t ctx z} ≤
      (2 : ℝ) ^ (-(1783 : ℝ)) := by
  rw [Nat.add_assoc, DirectCandidate.streamDist_add]
  apply prob_bind_le
  intro salt hs
  have hlen := (StreamWalk.streamDist_support_length _ _ hs).1
  rw [prob_map]
  cases he : ctx salt with
  | none =>
    have hA : (salt ++ ·) ⁻¹' {z | AttemptIrregular S t ctx z} = ∅ := by
      ext v
      simp [AttemptIrregular, List.take_left' hlen, he]
    rw [hA]
    simp [prob]
  | some st =>
    obtain ⟨c, rfl⟩ := htarget salt st he
    have hA : (salt ++ ·) ⁻¹' {z | AttemptIrregular S t ctx z} =
        {v | ¬ directStreamRegular S t (signTargetOf t salt c) v} := by
      ext v
      simp [AttemptIrregular, List.take_left' hlen, List.drop_left' hlen, he]
    rw [hA]
    exact sampler_stream_irregular_le hS salt c r

/-- At least one exceptional coordinate in the next `N` attempts, following the spec transcript. -/
def IrregularStreams (S : Tables) (t : Storage.ExpandedKey) (req : List CandidateOutcome → AttemptCtx) :
    ℕ → List CandidateOutcome → List (List ℕ) → Prop
  | 0, _, _ => False
  | N + 1, hist, tps =>
    AttemptIrregular S t (req hist) (tps.headD []) ∨
      IrregularStreams S t req N (hist ++ [DirectCandidate.attemptOut S t (req hist) (tps.headD [])]) tps.tail

private theorem callStreams_succ (L N : ℕ) :
    Theorem5.callStreams (N + 1) L = (streamDist L).bind fun z =>
      (Theorem5.callStreams N L).map (List.cons z) := by
  unfold Theorem5.callStreams
  rw [seqDist]
  congr 1
  funext z
  rw [Theorem5.k4_seqDist_const (streamDist L) N ([] ++ [z]) []]

/-- The union bound applies to any finite number of candidate attempts. -/
theorem irregularStreams_le_count (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → AttemptCtx) (r : ℕ)
    (htarget : ∀ hist salt st, req hist salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c) :
    ∀ N hist, prob (Theorem5.callStreams N (saltLen + directStreamLen t.n + r))
      {tps | IrregularStreams S t req N hist tps} ≤ N * (2 : ℝ) ^ (-(1783 : ℝ)) := by
  let L := saltLen + directStreamLen t.n + r
  intro N
  induction N with
  | zero =>
    intro hist
    have hA : {tps | IrregularStreams S t req 0 hist tps} = ∅ := rfl
    rw [hA]
    simp [prob]
  | succ N ih =>
    intro hist
    let ctx := req hist
    let A : Set (List (List ℕ)) := {tps | AttemptIrregular S t ctx (tps.headD [])}
    let B : Set (List (List ℕ)) := {tps | IrregularStreams S t req N
      (hist ++ [DirectCandidate.attemptOut S t ctx (tps.headD [])]) tps.tail}
    change prob (Theorem5.callStreams (N + 1) L) (A ∪ B) ≤ _
    have ha : prob (Theorem5.callStreams (N + 1) L) A ≤ (2 : ℝ) ^ (-(1783 : ℝ)) := by
      have he : (Theorem5.callStreams (N + 1) L).map (fun tps => tps.headD []) = streamDist L := by
        rw [callStreams_succ, PMF.map_bind]
        conv_rhs => rw [← PMF.bind_pure (streamDist L)]
        congr 1
        funext z
        rw [PMF.map_comp]
        exact StreamWalk.map_const' _ _
      change prob (Theorem5.callStreams (N + 1) L)
        ((fun tps : List (List ℕ) => tps.headD []) ⁻¹' {z | AttemptIrregular S t ctx z}) ≤ _
      rw [← prob_map, he]
      exact attempt_irregular_le hS ctx r (htarget hist)
    have hb : prob (Theorem5.callStreams (N + 1) L) B ≤ N * (2 : ℝ) ^ (-(1783 : ℝ)) := by
      rw [callStreams_succ]
      apply prob_bind_le
      intro z _
      rw [prob_map]
      exact ih (hist ++ [DirectCandidate.attemptOut S t ctx z])
    have hsum := TargetCoset.a6_prob_union (Theorem5.callStreams (N + 1) L) A B
    push_cast
    linarith

theorem irregular_count_le (N : ℕ) (hN : N ≤ 2 ^ 64) :
    (N : ℝ) * (2 : ℝ) ^ (-(1783 : ℝ)) ≤ (2 : ℝ) ^ (-(1719 : ℝ)) := by
  have hpow : (2 : ℝ) ^ (-(1719 : ℝ)) = (2 : ℝ) ^ (64 : ℕ) * (2 : ℝ) ^ (-(1783 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1
    norm_num
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)

/-- The direct experiment has an irregular attempt with probability at most `2^-1719` for either degree. -/
theorem irregularStreams_le (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → AttemptCtx) (r N : ℕ) (hN : N ≤ 2 ^ 64)
    (htarget : ∀ hist salt st, req hist salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c) :
    prob (Theorem5.callStreams N (saltLen + directStreamLen t.n + r))
      {tps | IrregularStreams S t req N [] tps} ≤ (2 : ℝ) ^ (-(1719 : ℝ)) :=
  (irregularStreams_le_count hS req r htarget N []).trans (irregular_count_le N hN)

/-- On streams outside `IrregularStreams`, every candidate in a defined transcript is regular. -/
theorem attemptsRegular_of_not_irregular (hn : t.n = 512 ∨ t.n = 1024)
    (req : List CandidateOutcome → AttemptCtx) (r N : ℕ) (tps : List (List ℕ))
    (hlen : N ≤ tps.length) (hstreams : ∀ z ∈ tps, z.length = saltLen + directStreamLen t.n + r)
    (os : List CandidateOutcome)
    (hos : directAttemptTranscript S t (some ∘ req) .retry none N [] tps = some os)
    (hgood : ¬ IrregularStreams S t req N [] tps) : AttemptsRegular S t (some ∘ req) tps os := by
  have aux : ∀ (N : ℕ) (hist : List CandidateOutcome) (tps : List (List ℕ)) (os : List CandidateOutcome),
      N ≤ tps.length → (∀ z ∈ tps, z.length = saltLen + directStreamLen t.n + r) →
      directAttemptTranscript S t (some ∘ req) .retry none N hist tps = some os →
      ¬ IrregularStreams S t req N hist tps →
      ∀ p, p < os.length → ∀ z, tps[p]? = some z → ∀ st,
        req (hist ++ os.take p) (z.take saltLen) = some st →
        directStreamRegular S t st (z.drop saltLen) := by
    intro N
    induction N with
    | zero =>
      intro hist tps os _ _ hos _ p hp
      have hnil : os = [] := (Option.some.inj hos).symm
      subst os
      simp at hp
    | succ N ih =>
      intro hist tps os hlen hstreams hos hgood
      cases tps with
      | nil => simp at hlen
      | cons z zs =>
        let ctx := req hist
        change ¬ (AttemptIrregular S t ctx z ∨
          IrregularStreams S t req N (hist ++ [DirectCandidate.attemptOut S t ctx z]) zs) at hgood
        obtain ⟨hfirst, hrest⟩ := not_or.mp hgood
        cases he : ctx (z.take saltLen) with
        | none => simp [directAttemptTranscript, Function.comp_apply, show req hist = ctx from rfl, he] at hos
        | some st =>
          let u := (z.drop saltLen).take (directStreamLen t.n)
          let rest := (z.drop saltLen).drop (directStreamLen t.n)
          have huz : u.length = directStreamLen t.n := by
            dsimp [u]
            rw [List.length_take, List.length_drop, hstreams z (by simp)]
            omega
          have hd := DirectCandidate.directStreamAttempt_eval S t hn st u rest huz
          have hsplits : u ++ rest = z.drop saltLen := List.take_append_drop _ _
          rw [hsplits] at hd
          have ho : DirectCandidate.attemptOut S t ctx z = DirectCandidate.evalCandidate S t st u := by
            simp [DirectCandidate.attemptOut, he, hd, DirectCandidate.attemptOutcome]
          simp only [directAttemptTranscript, Function.comp_apply, show req hist = ctx from rfl,
            List.headD_cons, List.tail_cons, he, hd, ← ho, Option.map_eq_some_iff] at hos
          obtain ⟨os', hos', rfl⟩ := hos
          intro p hp v hv st' hst'
          cases p with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
            subst v
            simp only [List.take_zero, List.append_nil] at hst'
            by_contra hnot
            exact hfirst ⟨st', hst', hnot⟩
          | succ p =>
            have hlen' : N ≤ zs.length := by simp only [List.length_cons] at hlen; omega
            have hstreams' : ∀ v ∈ zs, v.length = saltLen + directStreamLen t.n + r :=
              fun v hv => hstreams v (List.mem_cons_of_mem _ hv)
            refine ih (hist ++ [DirectCandidate.attemptOut S t ctx z]) zs os' hlen' hstreams'
              hos' hrest p (by simpa using hp) v hv st' ?_
            simpa only [List.take_succ_cons, List.append_assoc, List.singleton_append] using hst'
  intro p hp z hz ctx hctx st hst
  have he : req (os.take p) = ctx := Option.some.inj hctx
  exact aux N [] tps os hlen hstreams hos hgood p hp z hz st (by simpa [he] using hst)
private theorem transcript_of_defined (req : List CandidateOutcome → Option AttemptCtx)
    (pad : CandidateOutcome) (miss : CandidateOutcome) :
    ∀ N hist tps os, directAttemptTranscript S t req pad none N hist tps = some os →
      directAttemptTranscript S t req pad (some miss) N hist tps = some os := by
  intro N
  induction N with
  | zero => intro hist tps os h; exact h
  | succ N ih =>
    intro hist tps os h
    cases hr : req hist with
    | none =>
      simp only [directAttemptTranscript, hr, Option.map_eq_some_iff] at h ⊢
      obtain ⟨tail, ht, ho⟩ := h
      exact ⟨tail, ih _ _ _ ht, ho⟩
    | some ctx =>
      cases hc : ctx ((tps.headD []).take saltLen) with
      | none => simp only [directAttemptTranscript, hr, hc] at h; cases h
      | some st =>
        cases hd : directStreamAttempt S t st ((tps.headD []).drop saltLen) with
        | done o rest =>
          simp only [directAttemptTranscript, hr, hc, hd, Option.map_eq_some_iff] at h ⊢
          obtain ⟨tail, ht, ho⟩ := h
          exact ⟨tail, ih _ _ _ ht, ho⟩
        | stop => simp only [directAttemptTranscript, hr, hc, hd] at h; cases h
        | stuck => simp only [directAttemptTranscript, hr, hc, hd] at h; cases h

/-- For any finite transcript, only irregular attempts can break the coupling. -/
theorem transcript_tv_of_agrees_count (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → AttemptCtx) (r N : ℕ)
    (htarget : ∀ hist salt st, req hist salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c)
    (observe : List (List ℕ) → List CandidateOutcome)
    (hagrees : ∀ tps ∈ (Theorem5.callStreams N (saltLen + directStreamLen t.n + r)).support,
      ¬ IrregularStreams S t req N [] tps →
      directAttemptTranscript S t (some ∘ req) .retry none N [] tps = some (observe tps)) :
    tvPMF ((Theorem5.callStreams N (saltLen + directStreamLen t.n + r)).map observe)
      (transcriptDist (some ∘ req) (saltAtt (attQd S t)) .retry N) ≤ N * (2 : ℝ) ^ (-(1783 : ℝ)) := by
  let μ := Theorem5.callStreams N (saltLen + directStreamLen t.n + r)
  let M := transcriptDist (some ∘ req) (saltAtt (attQd S t)) .retry N
  let model tps := directAttemptTranscript S t (some ∘ req) .retry (some .retry) N [] tps
  let spec tps := (model tps).getD []
  let bad : Set (List (List ℕ)) := {tps | IrregularStreams S t req N [] tps}
  let good := μ.support ∩ badᶜ
  have he : μ.map spec = M := by
    have hd : μ.map model = M.map some := DirectCandidate.transcript_clause2 hS (some ∘ req) N r
    have h := congrArg (fun p : PMF (Option (List CandidateOutcome)) => p.map (fun x => x.getD [])) hd
    rw [PMF.map_comp, PMF.map_comp] at h
    exact h.trans (PMF.map_id M)
  have hgood : ∀ tps ∈ good, observe tps = spec tps := by
    intro tps hs
    have h := transcript_of_defined (some ∘ req) .retry .retry N [] tps _
      (hagrees tps hs.1 hs.2)
    show observe tps = (model tps).getD []
    rw [show model tps = _ from h]
    rfl
  have hprob : prob μ goodᶜ = prob μ bad := by
    apply prob_congr_support
    intro tps hs
    simp [good, hs]
  change tvPMF (μ.map observe) M ≤ _
  rw [← he, tvPMF, dens_map, dens_map]
  refine (tvDist_pushR_disagree observe spec (dens μ) (dens_isProb μ) good hgood).trans ?_
  rw [← prob_eq_massOn, hprob]
  exact irregularStreams_le_count hS req r htarget N []

/-- For at most `2^64` attempts the coupling costs at most `2^-1719`. -/
theorem transcript_tv_of_agrees (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → AttemptCtx) (r N : ℕ) (hN : N ≤ 2 ^ 64)
    (htarget : ∀ hist salt st, req hist salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c)
    (observe : List (List ℕ) → List CandidateOutcome)
    (hagrees : ∀ tps ∈ (Theorem5.callStreams N (saltLen + directStreamLen t.n + r)).support,
      ¬ IrregularStreams S t req N [] tps →
      directAttemptTranscript S t (some ∘ req) .retry none N [] tps = some (observe tps)) :
    tvPMF ((Theorem5.callStreams N (saltLen + directStreamLen t.n + r)).map observe)
      (transcriptDist (some ∘ req) (saltAtt (attQd S t)) .retry N) ≤ (2 : ℝ) ^ (-(1719 : ℝ)) :=
  (transcript_tv_of_agrees_count hS req r N htarget observe hagrees).trans (irregular_count_le N hN)

end FalconQ64.Math.DirectRegular
