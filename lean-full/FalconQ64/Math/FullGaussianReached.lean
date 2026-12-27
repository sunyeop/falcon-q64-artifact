/-
The hash-termination condition need only hold at reachable histories.
The Q and integer reference histories can differ. No termination premise
is needed at the auxiliary Gaussian V and P histories.
-/
import FalconQ64.Math.FullGaussianTapes

set_option autoImplicit false

namespace FalconQ64.Math.FullGaussian

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.DirectSigner (AttemptCtx directGamma saltAtt saltLen)
open FalconQ64.Math.CandidateDist (degOf)
open FalconQ64.Math.ForgeryBound (ReturnedKey)
open FalconQ64.Math.IntegerReference (attInt)
open FalconQ64.Math.FullRegular (Variant bytes run trace attQd attemptOut)
open FalconQ64.Math.FullLeaf (betaN delta)
open FalconQ64.Math.FullTransfer (Comparison beta_gt gamma_gt)
open FalconQ64.Cert.FullQueryLoss (omegaT omegaB)

variable {n : ℕ} {Ω : Type}

/-- After i attempts, all supported salts at each live request must lead
to a target. No condition on a stopped request or an impossible history. -/
def ReachedTargets (req : List CandidateOutcome → Option AttemptCtx)
    (att : SignTarget → PMF CandidateOutcome) (N : ℕ) : Prop :=
  ∀ i < N, ∀ hist ∈ (transcriptDist req (saltAtt att) .retry i).support,
    ∀ ctx, req hist = some ctx → ∀ salt ∈ (streamDist saltLen).support, ∃ st, ctx salt = some st

/-- Translate reachability into unbounded HashToPoint termination on
each called salt. The finite witness can depend on the particular call. -/
theorem reached_hash_iff (k : ReturnedKey n) (X : List ℕ → ℕ → ℕ)
    (msg : List CandidateOutcome → Option (List ℕ))
    (att : SignTarget → PMF CandidateOutcome) (N : ℕ) :
    let req := fun hist => (msg hist).map (QueryHash.context k X)
    ReachedTargets req att N ↔
      ∀ i < N, ∀ hist ∈ (transcriptDist req (saltAtt att) .retry i).support,
        ∀ M, msg hist = some M → ∀ salt ∈ (streamDist saltLen).support,
          SignLoop.HashTerminates k.t.n (X (salt ++ M)) := by
  intro req
  constructor
  · intro ht i hi hist hh M hm s hs
    obtain ⟨st,hst⟩ := ht i hi hist hh _ (show req hist = some (QueryHash.context k X M) by
      simp only [req,hm,Option.map_some]) s hs
    rw [QueryHash.context, Option.map_eq_some_iff] at hst
    obtain ⟨cs,hc,_⟩ := hst
    obtain ⟨m,hm'⟩ := SignLoop.hashToPointUnbounded_some_iff.mp hc
    exact ⟨m,cs,hm'⟩
  · intro ht i hi hist hh ctx hc s hs
    obtain ⟨M,hm,rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨m,cs,hd⟩ := ht i hi hist hh M hm s hs
    rw [QueryHash.context, SignLoop.hashToPointUnbounded_eq_of_some hd]
    exact ⟨_,rfl⟩

private theorem extend_history {α : Type} (κ : Kernel α) (i : ℕ) (pre hist : List α)
    (o : α) (hh : hist ∈ (seqDist κ i pre).support)
    (ho : o ∈ (κ (pre ++ hist)).support) :
    hist ++ [o] ∈ (seqDist κ (i+1) pre).support := by
  induction i generalizing pre hist with
  | zero =>
    simp only [seqDist, PMF.support_pure, Set.mem_singleton_iff] at hh
    subst hist
    rw [seqDist]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨o, by simpa only [List.append_nil] using ho,
      by simp [seqDist]⟩
  | succ i ih =>
    rw [seqDist] at hh
    obtain ⟨x,hx,hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
    rw [PMF.support_map] at hrest
    obtain ⟨tail,ht,rfl⟩ := hrest
    rw [seqDist]
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨x,hx,?_⟩
    rw [PMF.support_map]
    exact ⟨tail ++ [o],ih (pre ++ [x]) tail ht (by simpa using ho),rfl⟩

private theorem extend_transcript (req : List CandidateOutcome → Option AttemptCtx)
    (att : SignTarget → PMF CandidateOutcome) {i : ℕ} {hist : List CandidateOutcome}
    (hh : hist ∈ (transcriptDist req (saltAtt att) .retry i).support) (o : CandidateOutcome)
    (ho : o ∈ (attemptKernel req (saltAtt att) .retry hist).support) :
    hist ++ [o] ∈ (transcriptDist req (saltAtt att) .retry (i+1)).support :=
  extend_history _ i [] hist o hh ho

/-- Any completion of the partial hash rule yields the same distribution
if the calls made before the horizon terminate. -/
noncomputable def fillSalt (att : SignTarget → PMF CandidateOutcome)
    (fill : AttemptCtx → List ℕ → PMF CandidateOutcome) (ctx : AttemptCtx) : PMF CandidateOutcome :=
  (streamDist saltLen).bind fun s =>
    match ctx s with
    | some st => att st
    | none => fill ctx s

theorem fill_independent (req : List CandidateOutcome → Option AttemptCtx)
    (att : SignTarget → PMF CandidateOutcome) (N : ℕ) (ht : ReachedTargets req att N)
    (fill : AttemptCtx → List ℕ → PMF CandidateOutcome) :
    transcriptDist req (fillSalt att fill) .retry N = transcriptDist req (saltAtt att) .retry N := by
  have aux : ∀ m i, i + m ≤ N → ∀ hist ∈ (transcriptDist req (saltAtt att) .retry i).support,
      seqDist (attemptKernel req (fillSalt att fill) .retry) m hist =
        seqDist (attemptKernel req (saltAtt att) .retry) m hist := by
    intro m
    induction m with
    | zero => intro i _ hist _; rfl
    | succ m ih =>
      intro i hi hist hh
      have he : attemptKernel req (fillSalt att fill) .retry hist =
          attemptKernel req (saltAtt att) .retry hist := by
        cases hr : req hist with
        | none => simp only [attemptKernel,hr]
        | some ctx =>
          simp only [attemptKernel,hr,fillSalt,saltAtt]
          apply bind_congr_support
          intro s hs
          obtain ⟨st,hst⟩ := ht i (by omega) hist hh ctx hr s hs
          rw [hst]
      rw [seqDist,seqDist,he]
      apply bind_congr_support
      intro o ho
      rw [ih (i+1) (by omega) _ (extend_transcript req att hh o ho)]
  exact aux N 0 (by omega) [] (by simp [transcriptDist,seqDist])

private theorem take_salt (L : ℕ) {z : List ℕ}
    (hz : z ∈ (streamDist (saltLen + L)).support) :
    z.take saltLen ∈ (streamDist saltLen).support := by
  obtain ⟨hlen,hb⟩ := StreamWalk.streamDist_support_length _ _ hz
  rw [PMF.mem_support_iff,streamDist_apply,ite_eq_left
    ⟨by simp [hlen], fun b h => hb b (List.mem_of_mem_take h)⟩]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))

private theorem strict_step (v : Variant) (k : ReturnedKey n)
    (req : List CandidateOutcome → Option AttemptCtx)
    (miss : Option CandidateOutcome) (m : ℕ) (hist : List CandidateOutcome)
    (z : List ℕ) (rest : List (List ℕ)) (ctx : AttemptCtx) (st : SignTarget)
    (hr : req hist = some ctx) (hs : ctx (z.take saltLen) = some st) :
    trace v k.S k.t req .retry miss (m+1) hist (z :: rest) =
      match run v k.S k.t st (z.drop saltLen) with
      | .done o _ => (trace v k.S k.t req .retry miss m (hist ++ [o]) rest).map (o :: ·)
      | _ => none := by
  cases v
  · simp only [trace,run,DirectSigner.directAttemptTranscript,hr,List.headD_cons,List.tail_cons,hs]
    cases DirectSigner.directStreamAttempt k.S k.t st (z.drop saltLen) <;> rfl
  · simp only [trace,run,IndependentSigner.directAttemptTranscript,hr,List.headD_cons,List.tail_cons,hs]
    cases IndependentSigner.directStreamAttempt k.S k.t st (z.drop saltLen) <;> rfl

/-- The strict evaluator and the retry completion agree pointwise on the
supported tapes. Rejection and failure remain distinct observations. -/
theorem strict_trace_on_reached (v : Variant) (k : ReturnedKey n)
    (req : List CandidateOutcome → Option AttemptCtx) (N r : ℕ)
    (ht : ReachedTargets req (attQd v k.S k.t) N)
    (tps : List (List ℕ)) (hs : tps ∈
      (Theorem5.callStreams N (saltLen + bytes v k.t.n + r)).support) :
    trace v k.S k.t req .retry none N [] tps = trace v k.S k.t req .retry (some .retry) N [] tps := by
  let A := attQd v k.S k.t
  let L := saltLen + bytes v k.t.n + r
  have aux : ∀ m i, i + m ≤ N → ∀ hist ∈ (transcriptDist req (saltAtt A) .retry i).support,
      ∀ M, m ≤ M → ∀ pre ts, ts ∈ (seqDist (fun _ => streamDist L) M pre).support →
        trace v k.S k.t req .retry none m hist ts =
          trace v k.S k.t req .retry (some .retry) m hist ts := by
    intro m
    induction m with
    | zero => intro i _ hist _ M _ pre ts _; cases v <;> rfl
    | succ m ih =>
      intro i hi hist hh M hm pre ts hts
      cases hr : req hist with
      | none =>
        have hnext := extend_transcript req A hh .retry (by simp [attemptKernel,hr])
        have he := ih (i+1) (by omega) _ hnext M (by omega) pre ts hts
        apply congrArg (Option.map (CandidateOutcome.retry :: ·)) at he
        cases v <;>
          simpa only [trace,DirectSigner.directAttemptTranscript,
            IndependentSigner.directAttemptTranscript,hr] using he
      | some ctx =>
        cases M with
        | zero => omega
        | succ M =>
          rw [seqDist] at hts
          obtain ⟨z,hz,hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hts
          rw [PMF.support_map] at hrest
          obtain ⟨rest,hrest,rfl⟩ := hrest
          obtain ⟨st,hst⟩ := ht i (by omega) hist hh ctx hr _
            (take_salt (bytes v k.t.n + r) (z := z) (by rw [← Nat.add_assoc]; exact hz))
          rw [strict_step v k req _ _ _ _ _ ctx st hr hst,
            strict_step v k req _ _ _ _ _ ctx st hr hst]
          cases hd : run v k.S k.t st (z.drop saltLen) with
          | stop | stuck => rfl
          | done o suff =>
            have ho : o ∈ (attemptKernel req (saltAtt A) .retry hist).support := by
              simp only [attemptKernel,hr,A]
              rw [← FullRegular.attemptOut_dist v k.setup ctx r,PMF.support_map]
              exact ⟨z,hz, by simp only [attemptOut,CandidateStream.attemptOut,hst,hd,
                DirectCandidate.attemptOutcome]⟩
            exact congrArg (Option.map (o :: ·)) (ih (i+1) (by omega) _
              (extend_transcript req A hh o ho) M (by omega) (pre ++ [z]) rest hrest)
  exact aux N 0 (by omega) [] (by simp [transcriptDist,seqDist]) N le_rfl [] tps hs

/-- No fallback is taken on the byte evaluator. Even an adaptive stopped
policy does not need a salt at the padding slots. -/
theorem strict_trace_dist_reached (v : Variant) (k : ReturnedKey n)
    (req : List CandidateOutcome → Option AttemptCtx) (N r : ℕ)
    (ht : ReachedTargets req (attQd v k.S k.t) N) :
    (Theorem5.callStreams N (saltLen + bytes v k.t.n + r)).map
      (trace v k.S k.t req .retry none N []) =
      (transcriptDist req (saltAtt (attQd v k.S k.t)) .retry N).map some := by
  rw [← FullRegular.trace_dist v k.setup req N r]
  simp only [← PMF.bind_pure_comp]
  exact bind_congr_support _ _ _ fun tps hs =>
    congrArg PMF.pure (strict_trace_on_reached v k req N r ht tps hs)

/-- A missing hash in the ideal experiment gives no transcript. Retry,
arithmetic failure and signatures are possible transcript entries. -/
noncomputable def strictLaw (req : List CandidateOutcome → Option AttemptCtx)
    (att : SignTarget → PMF CandidateOutcome) :
    ℕ → List CandidateOutcome → PMF (Option (List CandidateOutcome))
  | 0, _ => PMF.pure (some [])
  | m+1, hist =>
    let next := fun o =>
      (strictLaw req att m (hist ++ [o])).map (Option.map (o :: ·))
    match req hist with
    | none => next .retry
    | some ctx =>
      (streamDist saltLen).bind fun s =>
        match ctx s with
        | some st => (att st).bind next
        | none => PMF.pure none

theorem strict_law_reached (req : List CandidateOutcome → Option AttemptCtx)
    (att : SignTarget → PMF CandidateOutcome) (N : ℕ) (ht : ReachedTargets req att N) :
    strictLaw req att N [] = (transcriptDist req (saltAtt att) .retry N).map some := by
  have aux : ∀ m i, i + m ≤ N → ∀ hist ∈ (transcriptDist req (saltAtt att) .retry i).support,
      strictLaw req att m hist = (seqDist (attemptKernel req (saltAtt att) .retry) m hist).map some := by
    intro m
    induction m with
    | zero => intro i _ hist _; simp [seqDist,strictLaw,PMF.pure_map]
    | succ m ih =>
      intro i hi hist hh
      have hi' : i+1+m ≤ N := by omega
      have he : strictLaw req att (m+1) hist =
          (attemptKernel req (saltAtt att) .retry hist).bind fun o =>
            (strictLaw req att m (hist ++ [o])).map (Option.map (o :: ·)) := by
        cases hr : req hist with
        | none => simp [strictLaw,attemptKernel,hr]
        | some ctx =>
          simp only [strictLaw,attemptKernel,hr,saltAtt,PMF.bind_bind]
          apply bind_congr_support
          intro s hs
          obtain ⟨st,hst⟩ := ht i (by omega) hist hh ctx hr s hs
          rw [hst]
      rw [he,seqDist,PMF.map_bind]
      apply bind_congr_support
      intro o ho
      rw [ih (i+1) hi' _ (extend_transcript req att hh o ho),PMF.map_comp,PMF.map_comp]
      rfl
  exact aux N 0 (by omega) [] (by simp [transcriptDist,seqDist])

/-- Joint law on environments and possibly missing transcripts. -/
noncomputable def strictExperiment (μ : PMF Ω)
    (f : Ω → PMF (Option (List CandidateOutcome))) :
    PMF (Ω × Option (List CandidateOutcome)) :=
  μ.bind fun w => (f w).map (Prod.mk w)

private theorem strict_experiment_eq (μ : PMF Ω)
    (f : Ω → PMF (Option (List CandidateOutcome))) (g : Ω → PMF (List CandidateOutcome))
    (he : ∀ w ∈ μ.support, f w = (g w).map some) :
    strictExperiment μ f = (experiment μ g).map (fun p => (p.1,some p.2)) := by
  rw [strictExperiment,experiment,PMF.map_bind]
  apply bind_congr_support
  intro w hw
  rw [he w hw,PMF.map_comp,PMF.map_comp]
  rfl

/-- Comparison of the strict uniform-byte evaluator to the strict integer
reference. The target calls are assumed to terminate only at supported
environments, reachable histories of each signer, and fresh supported salts.
There is no assumption about calls made only by the intermediate laws. -/
theorem joint_event_reached (v : Variant) (μ : PMF Ω) (key : Ω → ReturnedKey n)
    (req : Ω → List CandidateOutcome → Option AttemptCtx) (N r : ℕ)
    (hQ : ∀ w ∈ μ.support, ReachedTargets (req w) (attQd v (key w).S (key w).t) N)
    (hI : ∀ w ∈ μ.support, ReachedTargets (req w)
      (attInt (key w).S (key w).t (key w).f (key w).g (key w).F (key w).G) N)
    (E : Set (Ω × Option (List CandidateOutcome))) :
    let Q := strictExperiment μ fun w =>
      (Theorem5.callStreams N (saltLen + bytes v (key w).t.n + r)).map
        (trace v (key w).S (key w).t (req w) .retry none N [])
    let I := strictExperiment μ fun w => strictLaw (req w)
      (attInt (key w).S (key w).t (key w).f (key w).g (key w).F (key w).G) N []
    let β : ℝ := betaN (degOf n)
    let γ : ℝ := directGamma (degOf n)
    let T := N * xHat (degOf n) / Real.log 2
    let B := (N:ℝ) * (2 * n) * delta (degOf n) / Real.log 2
    prob Q E ≤ (2:ℝ) ^ (omegaT γ β * T + omegaB β * B) *
      (prob I E + N * exceptionBound n) ^ omegaT γ β := by
  let q := fun w => transcriptDist (req w) (saltAtt (attQd v (key w).S (key w).t)) .retry N
  let g := fun w => transcriptDist (req w) (saltAtt (attV (key w).S (key w).t)) .retry N
  let p := fun w => transcriptDist (req w)
    (saltAtt (Theorem5.attP (key w).S (key w).t (key w).f (key w).g (key w).F (key w).G)) .retry N
  let i := fun w => transcriptDist (req w)
    (saltAtt (attInt (key w).S (key w).t (key w).f (key w).g (key w).F (key w).G)) .retry N
  let e := (fun z : Ω × List CandidateOutcome => (z.1,some z.2)) ⁻¹' E
  have hδ := FullTransfer.delta_nonneg (degOf n)
  have hX := FullTransfer.xHat_nonneg (degOf n)
  have hq : Comparison (betaN (degOf n)) ((N:ℝ) * (2 * n) * delta (degOf n))
      (experiment μ q) (experiment μ g) := Comparison.joint (beta_gt _) (by positivity) μ q g fun w =>
    FullTransfer.transcript_Q_V (FullRegular.att_V v (key w).setup) (req w) .retry N
  have hp : Comparison (directGamma (degOf n)) (N * xHat (degOf n)) (experiment μ g)
      (experiment μ p) := Comparison.joint (gamma_gt _) (by positivity) μ g p fun w =>
    FullTransfer.transcript (gamma_gt _) hX (FullTransfer.attV_P (key w).setup) (req w) .retry N
  have hr := (adaptive_reconstruction μ key req .retry N e).1
  have h := FullSigningQueries.probability_preservation_bits (gamma_gt _) (beta_gt _)
    hp.support hq.support hp.summable hq.summable hp.bits hq.bits e hr
  dsimp only
  rw [strict_experiment_eq μ _ q (fun w hw =>
        strict_trace_dist_reached v (key w) (req w) N r (hQ w hw)),
      strict_experiment_eq μ _ i (fun w hw => strict_law_reached (req w) _ N (hI w hw)),
      FullRegular.prob_map, FullRegular.prob_map]
  refine h.trans_eq ?_
  simp only [omegaT,omegaB]
  rw [add_comm, mul_comm (1 - 1 / (betaN (degOf n) : ℝ))
    (1 - 1 / (directGamma (degOf n) : ℝ))]

end FalconQ64.Math.FullGaussian
