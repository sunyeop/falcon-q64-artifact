/-
Translated attempts and adaptive transcripts. The agreement obligation is
deterministic on the supported tapes outside the exceptional-coordinate
event. The law of those tapes and the event bound are proved here for both
sampler configurations.
-/
import FalconQ64.Math.FullTransferLaw
import FalconQ64.Math.FullRetryComparison

set_option autoImplicit false

namespace FalconQ64.Math.FullRegular

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.DirectSigner (NoReconException AttemptCtx saltLen saltAtt)
open FalconQ64.Math.CandidateDist (tn_eq)
open FalconQ64.Math.GateEvents (signTargetOf)
open FalconQ64.Cert.FullQueryLoss (window)

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- The comparison for one specified sampler and the tables used in this
attempt. In the Rust applications this is supplied by the selected
feature. The statements quantified over both variants use `law_V`. -/
def PathComparison (v : Variant) (n : ℕ) (S : Tables) (t : Storage.ExpandedKey) : Prop :=
  ∀ tg, FullTransfer.Comparison (FullLeaf.betaN (CandidateDist.degOf n) : ℝ)
    (2 * (n : ℝ) * FullLeaf.delta (CandidateDist.degOf n))
    (law v S t tg) (FullGaussian.distV S t tg)

/-- Probability of a large coordinate before reconstruction. The two
probability-preservation steps use the full integer intermediate law. -/
theorem PathComparison.irregular_at_target {v : Variant} (hQ : PathComparison v n S t)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (law v S t (signTargetOf t salt c).tg) {zs | ¬ NoReconException t.n zs} ≤
      (2 : ℝ) ^ (-(1783 : ℝ)) := by
  let k : ForgeryBound.ReturnedKey n := ⟨xof, tabs, Pw, S, compact, raw, f, g, F, G, h, t, hS⟩
  exact FullRetry.irregular_at_target_of_comparisons k (law v S t) hQ
    (FullTransfer.candidate_V_P hS) salt c

theorem irregular_at_target (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (law v S t (signTargetOf t salt c).tg) {zs | ¬ NoReconException t.n zs} ≤
      (2 : ℝ) ^ (-(1783 : ℝ)) :=
  PathComparison.irregular_at_target (v := v) (law_V v hS) hS salt c

/-- The sampler may receive extra bytes after its fixed-length input.
They are immaterial for the exceptional event. -/
theorem sampler_stream_irregular_eq (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) (r : ℕ) :
    prob (streamDist (bytes v t.n + r)) {z | ¬ regular v S t (signTargetOf t salt c) z} =
      prob (law v S t (signTargetOf t salt c).tg) {zs | ¬ NoReconException t.n zs} := by
  let st := signTargetOf t salt c
  let A : Set (List ℤ) := {zs | ¬ NoReconException t.n zs}
  have hn : t.n = 512 ∨ t.n = 1024 := by rw [tn_eq hS]; exact hS.key.deg
  let C := bytes v t.n
  have htake : (streamDist (C + r)).map (List.take C) = streamDist C := by
    rw [DirectCandidate.streamDist_add, PMF.map_bind]
    conv_rhs => rw [← PMF.bind_pure (streamDist C)]
    apply bind_congr_support
    intro u hu
    have hlen := (StreamWalk.streamDist_support_length _ _ hu).1
    rw [PMF.map_comp, show List.take C ∘ (u ++ ·) = fun _ => u from
      funext fun z => List.take_left' hlen]
    exact StreamWalk.map_const' _ _
  calc
    _ = prob (streamDist (C + r)) ((path v S t st.tg ∘ List.take C) ⁻¹' A) := by
      apply prob_congr_support
      intro z hz
      have hlen := (StreamWalk.streamDist_support_length _ _ hz).1
      have htake' : (z.take C).length = C := by rw [List.length_take, hlen]; omega
      have hr := stream_regular_iff v S t hn st (z.take C) (z.drop C) htake'
      rw [List.take_append_drop] at hr
      exact not_congr hr
    _ = prob (law v S t st.tg) A := by
      rw [← prob_map, ← PMF.map_comp, htake, path_dist v hS]

theorem PathComparison.sampler_stream_irregular_le {v : Variant} (hQ : PathComparison v n S t)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) (r : ℕ) :
    prob (streamDist (bytes v t.n + r))
      {z | ¬ regular v S t (signTargetOf t salt c) z} ≤ (2 : ℝ) ^ (-(1783 : ℝ)) :=
  (sampler_stream_irregular_eq v hS salt c r).trans_le (hQ.irregular_at_target hS salt c)

theorem sampler_stream_irregular_le (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) (r : ℕ) :
    prob (streamDist (bytes v t.n + r))
      {z | ¬ regular v S t (signTargetOf t salt c) z} ≤ (2 : ℝ) ^ (-(1783 : ℝ)) :=
  PathComparison.sampler_stream_irregular_le (v := v) (law_V v hS) hS salt c r

/-- A fresh salt followed by fresh sampler bytes. The target can depend on
the salt. A missing target is handled by the retry rule. -/
theorem attempt_irregular_of_stream (v : Variant) (S : Tables)
    (ctx : AttemptCtx) (r : ℕ)
    (htarget : ∀ salt st, ctx salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c)
    {p : ℝ} (hp : 0 ≤ p)
    (hstream : ∀ salt (c : Fin n → Fin 12289),
      prob (streamDist (bytes v t.n + r)) {z | ¬ regular v S t (signTargetOf t salt c) z} ≤ p) :
    prob (streamDist (saltLen + bytes v t.n + r)) {z | AttemptIrregular v S t ctx z} ≤ p := by
  rw [Nat.add_assoc, DirectCandidate.streamDist_add]
  apply prob_bind_le
  intro salt hs
  have hlen := (StreamWalk.streamDist_support_length _ _ hs).1
  rw [prob_map]
  cases he : ctx salt with
  | none =>
    have hA : (salt ++ ·) ⁻¹' {z | AttemptIrregular v S t ctx z} = ∅ := by
      ext z
      simp [AttemptIrregular, List.take_left' hlen, he]
    rw [hA]
    simpa [prob] using hp
  | some st =>
    obtain ⟨c, rfl⟩ := htarget salt st he
    have hA : (salt ++ ·) ⁻¹' {z | AttemptIrregular v S t ctx z} =
        {z | ¬ regular v S t (signTargetOf t salt c) z} := by
      ext z
      simp [AttemptIrregular, List.take_left' hlen, List.drop_left' hlen, he]
    rw [hA]
    exact hstream salt c

theorem PathComparison.attempt_irregular_le {v : Variant} (hQ : PathComparison v n S t)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (ctx : AttemptCtx) (r : ℕ)
    (htarget : ∀ salt st, ctx salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c) :
    prob (streamDist (saltLen + bytes v t.n + r)) {z | AttemptIrregular v S t ctx z} ≤
      (2 : ℝ) ^ (-(1783 : ℝ)) :=
  attempt_irregular_of_stream v S ctx r htarget (by positivity)
    (fun salt c => hQ.sampler_stream_irregular_le hS salt c r)

theorem attempt_irregular_le (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (ctx : AttemptCtx) (r : ℕ)
    (htarget : ∀ salt st, ctx salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c) :
    prob (streamDist (saltLen + bytes v t.n + r)) {z | AttemptIrregular v S t ctx z} ≤
      (2 : ℝ) ^ (-(1783 : ℝ)) :=
  PathComparison.attempt_irregular_le (v := v) (law_V v hS) hS ctx r htarget

/-- Any adaptive policy with genuine targets. Every retry is counted as a
new attempt. The initial history need not be empty. -/
theorem irregularStreams_le_count (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → AttemptCtx) (r : ℕ)
    (htarget : ∀ hist salt st, req hist salt = some st →
      ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c) (N : ℕ) (hist : List CandidateOutcome) :
    prob (Theorem5.callStreams N (saltLen + bytes v t.n + r))
      {tps | IrregularStreams v S t req N hist tps} ≤ N * (2 : ℝ) ^ (-(1783 : ℝ)) :=
  anyHit_le (fun h => AttemptIrregular v S t (req h)) (fun h => attemptOut v S t (req h))
    (streamDist (saltLen + bytes v t.n + r)) ((2 : ℝ) ^ (-(1783 : ℝ)))
    (fun h => attempt_irregular_le v hS (req h) r (htarget h)) N hist []

/-- Entire attempt window used to cover at most 2^64 signing queries. -/
theorem irregularStreams_le_window (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → AttemptCtx) (r : ℕ)
    (htarget : ∀ hist salt st, req hist salt = some st →
      ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c) :
    prob (Theorem5.callStreams window (saltLen + bytes v t.n + r))
      {tps | IrregularStreams v S t req window [] tps} ≤ (2 : ℝ) ^ (-(1718 : ℝ)) :=
  (irregularStreams_le_count v hS req r htarget window []).trans irregular_le

/-- The fixed-target coupling, retaining the unconsumed suffix. This
covers the operational sampler before salt generation is averaged in. -/
theorem run_tv_of_agrees (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) (r : ℕ)
    (observe : List ℕ → SignLoop.Attempt (List ℕ))
    (hagrees : ∀ z ∈ (streamDist (bytes v t.n + r)).support,
      regular v S t (signTargetOf t salt c) z → observe z = run v S t (signTargetOf t salt c) z) :
    tvPMF ((streamDist (bytes v t.n + r)).map observe)
      ((attQd v S t (signTargetOf t salt c)).bind fun o =>
        (streamDist r).map (SignLoop.Attempt.done o)) ≤ (2 : ℝ) ^ (-(1783 : ℝ)) := by
  rw [← run_dist v hS (signTargetOf t salt c) r]
  refine (tv_of_agrees _ _ _ {z | ¬ regular v S t (signTargetOf t salt c) z} ?_).trans
    (sampler_stream_irregular_le v hS salt c r)
  intro z hz hg
  exact hagrees z hz (not_not.mp hg)

/-- The single-attempt total-variation allowance. It remains valid before
applying a retry counter or post-processing the observed outcome. -/
theorem PathComparison.attempt_tv_of_agrees {v : Variant} (hQ : PathComparison v n S t)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (ctx : AttemptCtx) (r : ℕ)
    (htarget : ∀ salt st, ctx salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c)
    (observe : List ℕ → CandidateOutcome)
    (hagrees : ∀ z ∈ (streamDist (saltLen + bytes v t.n + r)).support,
      ¬ AttemptIrregular v S t ctx z → observe z = attemptOut v S t ctx z) :
    tvPMF ((streamDist (saltLen + bytes v t.n + r)).map observe) (saltAtt (attQd v S t) ctx) ≤
      (2 : ℝ) ^ (-(1783 : ℝ)) := by
  rw [← attemptOut_dist v hS ctx r]
  exact (tv_of_agrees _ _ _ {z | AttemptIrregular v S t ctx z} hagrees).trans
    (hQ.attempt_irregular_le hS ctx r htarget)

theorem attempt_tv_of_agrees (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (ctx : AttemptCtx) (r : ℕ)
    (htarget : ∀ salt st, ctx salt = some st → ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c)
    (observe : List ℕ → CandidateOutcome)
    (hagrees : ∀ z ∈ (streamDist (saltLen + bytes v t.n + r)).support,
      ¬ AttemptIrregular v S t ctx z → observe z = attemptOut v S t ctx z) :
    tvPMF ((streamDist (saltLen + bytes v t.n + r)).map observe) (saltAtt (attQd v S t) ctx) ≤
      (2 : ℝ) ^ (-(1783 : ℝ)) :=
  PathComparison.attempt_tv_of_agrees (v := v) (law_V v hS) hS ctx r htarget observe hagrees

/-- A deterministic operational transcript agrees with the strict model
away from exceptional coordinates. Its total variation from the padded
distribution is bounded for any finite number of attempts. -/
theorem transcript_tv_of_agrees_count (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → AttemptCtx) (r N : ℕ)
    (htarget : ∀ hist salt st, req hist salt = some st →
      ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c)
    (observe : List (List ℕ) → List CandidateOutcome)
    (hagrees : ∀ tps ∈ (Theorem5.callStreams N (saltLen + bytes v t.n + r)).support,
      ¬ IrregularStreams v S t req N [] tps →
      trace v S t (some ∘ req) .retry none N [] tps = some (observe tps)) :
    tvPMF ((Theorem5.callStreams N (saltLen + bytes v t.n + r)).map observe)
      (transcriptDist (some ∘ req) (saltAtt (attQd v S t)) .retry N) ≤
        N * (2 : ℝ) ^ (-(1783 : ℝ)) := by
  let μ := Theorem5.callStreams N (saltLen + bytes v t.n + r)
  let M := transcriptDist (some ∘ req) (saltAtt (attQd v S t)) .retry N
  let model := trace v S t (some ∘ req) .retry (some .retry) N []
  let spec tps := (model tps).getD []
  have he : μ.map spec = M := by
    have hd : μ.map model = M.map some := trace_dist v hS (some ∘ req) N r
    have hm := congrArg (fun p : PMF (Option (List CandidateOutcome)) => p.map (fun x => x.getD [])) hd
    rw [PMF.map_comp, PMF.map_comp] at hm
    exact hm.trans (PMF.map_id M)
  change tvPMF (μ.map observe) M ≤ _
  rw [← he]
  refine (tv_of_agrees μ observe spec {tps | IrregularStreams v S t req N [] tps} ?_).trans
    (irregularStreams_le_count v hS req r htarget N [])
  intro tps hs hg
  have hh := trace_of_defined v S t req N [] tps _ (hagrees tps hs hg)
  show observe tps = (model tps).getD []
  rw [show model tps = _ from hh]
  rfl

/-- Total variation over the complete attempt window, before mapping
attempts to the replies and public retry counts of completed calls. -/
theorem transcript_tv_of_agrees_window (v : Variant)
    (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → AttemptCtx) (r : ℕ)
    (htarget : ∀ hist salt st, req hist salt = some st →
      ∃ c : Fin n → Fin 12289, st = signTargetOf t salt c)
    (observe : List (List ℕ) → List CandidateOutcome)
    (hagrees : ∀ tps ∈ (Theorem5.callStreams window (saltLen + bytes v t.n + r)).support,
      ¬ IrregularStreams v S t req window [] tps →
      trace v S t (some ∘ req) .retry none window [] tps = some (observe tps)) :
    tvPMF ((Theorem5.callStreams window (saltLen + bytes v t.n + r)).map observe)
      (transcriptDist (some ∘ req) (saltAtt (attQd v S t)) .retry window) ≤
        (2 : ℝ) ^ (-(1718 : ℝ)) :=
  (transcript_tv_of_agrees_count v hS req r window htarget observe hagrees).trans irregular_le

end FalconQ64.Math.FullRegular
