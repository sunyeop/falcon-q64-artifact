/-
The Rust forgery experiment with the sampler SHAKE source modeled by independent pseudorandom
streams. The observer records the outcome of each translated attempt, including retries.
-/
import FalconQ64.Refine.Theorem5Direct
import FalconQ64.Spec.UnboundedHash

set_option autoImplicit false

namespace FalconQ64.Refine.RustForgery

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.DirectSigner FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open DirectOutput (BufOK sampleAttemptWithStream sample_attempt_with_stream_refines attemptTranscript_steps)
open FalconQ64.Refine.DirectOutput (codeOutcome ivals)

/-- A completed call exposes its signature (or failure) and the total number of attempts
through that completion, including all retries. -/
structure CallObservation where
  result : Option (List ℕ)
  totalAttempts : ℕ
  deriving DecidableEq, Repr

private def observeCompleted : CandidateOutcome × ℕ → Option CallObservation
  | (.retry, _) => none
  | (.accept sig, i) => some ⟨some sig, i⟩
  | (.arithmeticFailure, i) => some ⟨none, i⟩

/-- The observations available when choosing a call. Trailing retries belong to a call whose
input has already been chosen; their cost becomes visible at its completion. -/
def callObservations (hist : List CandidateOutcome) : List CallObservation :=
  (hist.zipIdx 1).filterMap observeCompleted

theorem callObservations_results (hist : List CandidateOutcome) :
    (callObservations hist).map CallObservation.result = callResults hist := by
  unfold callObservations
  generalize 1 = i
  induction hist generalizing i with
  | nil => rfl
  | cons o hist ih =>
    cases o <;> simp [List.filterMap_cons, observeCompleted, callResults, ih]

@[simp] theorem callObservations_append_accept (hist : List CandidateOutcome) (sig : List ℕ) :
    callObservations (hist ++ [.accept sig]) =
      callObservations hist ++ [⟨some sig, hist.length + 1⟩] := by
  simp [callObservations, List.zipIdx_append, observeCompleted, Nat.add_comm]

@[simp] theorem callObservations_append_failure (hist : List CandidateOutcome) :
    callObservations (hist ++ [.arithmeticFailure]) =
      callObservations hist ++ [⟨none, hist.length + 1⟩] := by
  simp [callObservations, List.zipIdx_append, observeCompleted, Nat.add_comm]

@[simp] theorem callObservations_append_retry (hist : List CandidateOutcome) :
    callObservations (hist ++ [.retry]) = callObservations hist := by
  simp [callObservations, List.zipIdx_append, observeCompleted]

@[simp] theorem callObservations_append_retries (hist : List CandidateOutcome) (r : ℕ) :
    callObservations (hist ++ List.replicate r .retry) = callObservations hist := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.replicate_succ', ← List.append_assoc, callObservations_append_retry, ih]

/-- The context and message can depend arbitrarily on the completed calls and their cumulative
attempt counts. Entropy is indexed by the call number. -/
structure ObservedAdversary where
  next : List CallObservation → List ℕ × List ℕ
  ent : ℕ → List ℕ

/-- The signing input selected by the observations at the start of the current call. -/
def observedCallInput (t : Storage.ExpandedKey) (domain : List ℕ) (adv : ObservedAdversary)
    (hist : List CandidateOutcome) : SignLoop.SignInput :=
  let obs := callObservations hist
  let (ctx, msg) := adv.next obs
  ⟨t.hashPub, t.seed, ctx, msg, adv.ent obs.length, domain⟩

@[simp] theorem observedCallInput_append_retries (t : Storage.ExpandedKey) (domain : List ℕ)
    (adv : ObservedAdversary) (hist : List CandidateOutcome) (r : ℕ) :
    observedCallInput t domain adv (hist ++ List.replicate r .retry) =
      observedCallInput t domain adv hist := by
  simp [observedCallInput]

/-- The same observation-dependent request rule is used in both experiments. -/
def observedCodeReq (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (domain : List ℕ)
    (adv : ObservedAdversary) (K : ℕ) (hist : List CandidateOutcome) : Option AttemptCtx :=
  some (attemptTarget X t K (observedCallInput t domain adv hist))

@[simp] theorem observedCodeReq_append_retries (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (domain : List ℕ) (adv : ObservedAdversary) (K : ℕ) (hist : List CandidateOutcome) (r : ℕ) :
    observedCodeReq X t domain adv K (hist ++ List.replicate r .retry) =
      observedCodeReq X t domain adv K hist := by
  simp [observedCodeReq]

/-- Hash the salt and the message representative using the finite prefix ending at the
last accepted word, if such a prefix exists. -/
noncomputable def attemptTargetUnbounded (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : SignLoop.SignInput) (salt : List ℕ) : Option SignAttempt.SignTarget :=
  (SignLoop.hashToPointUnbounded t.n (X (salt ++ I.mu X))).map (signTargetAt t salt)

/-- The unbounded request rule used by the ideal experiment. -/
noncomputable def observedCodeReqUnbounded (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (domain : List ℕ) (adv : ObservedAdversary) (hist : List CandidateOutcome) : Option AttemptCtx :=
  some (attemptTargetUnbounded X t (observedCallInput t domain adv hist))

@[simp] theorem observedCodeReqUnbounded_append_retries (X : List ℕ → ℕ → ℕ)
    (t : Storage.ExpandedKey) (domain : List ℕ) (adv : ObservedAdversary)
    (hist : List CandidateOutcome) (r : ℕ) :
    observedCodeReqUnbounded X t domain adv (hist ++ List.replicate r .retry) =
      observedCodeReqUnbounded X t domain adv hist := by
  simp [observedCodeReqUnbounded]

/-- The hash of each reached attempt terminates on its actual salt and message representative.
The next history is the direct sampler outcome on that tape. If a reached hash fails to
terminate, the conjunction is already false at that attempt. -/
def HashCallsTerminate (S : Walk.Tables) (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : List CandidateOutcome → SignLoop.SignInput) :
    List CandidateOutcome → List (List ℕ) → Prop
  | _, [] => True
  | hist, z :: zs =>
    SignLoop.HashTerminates t.n (X (z.take saltLen ++ (I hist).mu X)) ∧
      HashCallsTerminate S X t I
        (hist ++ [Math.DirectCandidate.attemptOut S t (attemptTargetUnbounded X t (I hist)) z]) zs

/-- A good hash oracle that terminates at every finite input meets the reached-call condition,
even when the message representative is chosen adaptively using that oracle. -/
theorem hashCallsTerminate_of_all (S : Walk.Tables) (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : List CandidateOutcome → SignLoop.SignInput)
    (hX : ∀ input : List ℕ, SignLoop.HashTerminates t.n (X input))
    (hist : List CandidateOutcome) (tps : List (List ℕ)) :
    HashCallsTerminate S X t I hist tps := by
  induction tps generalizing hist with
  | nil => trivial
  | cons z zs ih => exact ⟨hX _, ih _⟩

theorem attemptTargetUnbounded_witness (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : SignLoop.SignInput) (salt : List ℕ) (st : SignAttempt.SignTarget)
    (h : attemptTargetUnbounded X t I salt = some st) :
    ∃ k, attemptTarget X t k I salt = some st := by
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨k, hk⟩ := SignLoop.hashToPointUnbounded_some_iff.mp hc
  exact ⟨k, by simp [attemptTarget, hk]⟩

theorem transcript_defined_of_hashCallsTerminate (S : Walk.Tables) (X : List ℕ → ℕ → ℕ)
    (t : Storage.ExpandedKey) (hn : t.n = 512 ∨ t.n = 1024)
    (I : List CandidateOutcome → SignLoop.SignInput) (r : ℕ)
    (hist : List CandidateOutcome) (tps : List (List ℕ))
    (hlen : ∀ z ∈ tps, z.length = saltLen + directStreamLen t.n + r)
    (hterm : HashCallsTerminate S X t I hist tps) :
    ∃ os, directAttemptTranscript S t (some ∘ fun hist => attemptTargetUnbounded X t (I hist))
      .retry none tps.length hist tps = some os := by
  induction tps generalizing hist with
  | nil => exact ⟨[], rfl⟩
  | cons z zs ih =>
    obtain ⟨⟨k, c, hc⟩, htail⟩ := hterm
    let st := signTargetAt t (z.take saltLen) c
    have hst : attemptTargetUnbounded X t (I hist) (z.take saltLen) = some st := by
      simp [attemptTargetUnbounded, SignLoop.hashToPointUnbounded_eq_of_some hc, st]
    let u := (z.drop saltLen).take (directStreamLen t.n)
    let rest := (z.drop saltLen).drop (directStreamLen t.n)
    have hu : u.length = directStreamLen t.n := by
      dsimp [u]
      rw [List.length_take, List.length_drop, hlen z (by simp)]
      omega
    have hd := Math.DirectCandidate.directStreamAttempt_eval S t hn st u rest hu
    rw [show u ++ rest = z.drop saltLen from List.take_append_drop _ _] at hd
    let o := Math.DirectCandidate.evalCandidate S t st u
    have ho : Math.DirectCandidate.attemptOut S t (attemptTargetUnbounded X t (I hist)) z = o := by
      simp [Math.DirectCandidate.attemptOut, hst, hd, Math.DirectCandidate.attemptOutcome, o]
    rw [ho] at htail
    obtain ⟨os, hos⟩ := ih (hist ++ [o]) (fun v hv => hlen v (List.mem_cons_of_mem _ hv)) htail
    refine ⟨o :: os, ?_⟩
    simp only [List.length_cons, directAttemptTranscript, Function.comp_apply, List.headD_cons,
      hst, List.tail_cons, hd]
    change (directAttemptTranscript S t (some ∘ fun hist => attemptTargetUnbounded X t (I hist))
      .retry none zs.length (hist ++ [o]) zs).map (o :: ·) = some (o :: os)
    simp only [hos, Option.map_some]

private def countAdversary : ObservedAdversary where
  next obs := ([], (obs.getLast?.map CallObservation.totalAttempts).toList)
  ent _ := []

-- The same signature after one or three attempts can lead to different messages for the next call.
example (t : Storage.ExpandedKey) (domain sig : List ℕ) :
    callResults [.accept sig] = callResults [.retry, .retry, .accept sig] ∧
      (observedCallInput t domain countAdversary [.accept sig]).msg ≠
        (observedCallInput t domain countAdversary [.retry, .retry, .accept sig]).msg := by
  refine ⟨rfl, ?_⟩
  change ([1] : List ℕ) ≠ [3]
  decide

/-- The extracted signing key and its corresponding mathematical key. -/
structure PreparedKey (n : ℕ) where
  mathKey : ReturnedKey n
  runtimeKey : signing.SigningKey
  tables : mathKey.S = directCodeTables
  view : KeyView runtimeKey mathKey.t
  rawFG : RawFG runtimeKey mathKey.t

/-- Preparation and parsing of an admitted encoding give a key for the Rust experiment. -/
theorem prepare_key_for_forgery (X : List ℕ → ℕ → ℕ) (hP : ShakeRefines (prepXof X))
    (raw : Slice Std.U8) {n : ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
    (hE : KeyDomain.Encoded n (bytesOf raw.val) f g F) (hM : KeyDomain.Matching n f g h)
    (hK : KeyDomain.KeyCond n f g F G)
    (hH : KeyDomain.storedHash n (bytesOf raw.val) =
      prepXof X (KeyDomain.encodePublic (KeyDomain.logn n) (List.ofFn h)) 64) :
    ∃ v, ∃ key : PreparedKey n, preparation.prepare_key_q64 raw = ok (some v) ∧
      bytesOf v.val = Storage.encode key.mathKey.t ∧
      (∀ s : Slice Std.U8, s.val = v.val → signing.SigningKey.from_prepared s = ok (some key.runtimeKey)) ∧
      key.mathKey.f = f ∧ key.mathKey.g = g ∧ key.mathKey.F = F ∧ key.mathKey.G = G := by
  obtain ⟨v, t, runtime, hp, hv, hf, hk, hraw, hS⟩ :=
    DirectSetup.prepare_signerSetup_key (prepXof X) hP raw hE hM hK hH
  exact ⟨v, ⟨⟨_, _, _, _, _, _, f, g, F, G, h, t, hS⟩, runtime, rfl, hk, hraw⟩,
    hp, hv, hf, rfl, rfl, rfl, rfl⟩

/-- The encoded key and its admission hypotheses, including the stored public-key hash. -/
structure EncodedKey (n : ℕ) (X : List ℕ → ℕ → ℕ) where
  raw : Slice Std.U8
  f : KeyDomain.Poly n
  g : KeyDomain.Poly n
  F : KeyDomain.Poly n
  G : KeyDomain.Poly n
  h : Fin n → ℕ
  encoded : KeyDomain.Encoded n (bytesOf raw.val) f g F
  matching : KeyDomain.Matching n f g h
  admitted : KeyDomain.KeyCond n f g F G
  storedHash : KeyDomain.storedHash n (bytesOf raw.val) =
    prepXof X (KeyDomain.encodePublic (KeyDomain.logn n) (List.ofFn h)) 64

/-- The key actually returned by the translated preparation and parsing entry points. -/
noncomputable def preparedKey {n : ℕ} {X : List ℕ → ℕ → ℕ} (hP : ShakeRefines (prepXof X))
    (input : EncodedKey n X) : PreparedKey n :=
  let h := prepare_key_for_forgery X hP input.raw input.encoded input.matching input.admitted input.storedHash
  h.choose_spec.choose

theorem preparedKey_spec {n : ℕ} {X : List ℕ → ℕ → ℕ} (hP : ShakeRefines (prepXof X))
    (input : EncodedKey n X) :
    ∃ v, preparation.prepare_key_q64 input.raw = ok (some v) ∧
      bytesOf v.val = Storage.encode (preparedKey hP input).mathKey.t ∧
      (∀ s : Slice Std.U8, s.val = v.val →
        signing.SigningKey.from_prepared s = ok (some (preparedKey hP input).runtimeKey)) ∧
      (preparedKey hP input).mathKey.f = input.f ∧ (preparedKey hP input).mathKey.g = input.g ∧
      (preparedKey hP input).mathKey.F = input.F ∧ (preparedKey hP input).mathKey.G = input.G := by
  let h := prepare_key_for_forgery X hP input.raw input.encoded input.matching input.admitted input.storedHash
  exact ⟨h.choose, h.choose_spec.choose_spec⟩

/-- One execution of the translated attempt with its sampler reader supplied. A Rust evaluation
error is observed as a failure. The outcome on a successful evaluation is the same gate and
encoding observation as in the extracted attempt loop and call-output refinement. -/
noncomputable def observeAttempt (key : signing.SigningKey) (logn : ℕ) (mu : Std.Array Std.U8 64#usize)
    (b : signing.AttemptBuffers) (reader : shake.Shake256Reader) : CandidateOutcome := by
  classical
  let run := sampleAttemptWithStream key mu b (shake.Shake256Reader.read reader b.salt)
  exact if h : ∃ result, run = ok result then
    codeOutcome logn (bytesOf h.choose.2.1.salt.val) h.choose.1 (ivals h.choose.2.1.z1)
  else .arithmeticFailure

/-- Observe every translated attempt in order. Retries remain in the list, so it records both
completed call results and attempt counts, including retries at the end of the observation window.
The message representative is that of the next call according to the prior observations. -/
noncomputable def observeTranscript {n : ℕ} (key : PreparedKey n)
    (mu : List CandidateOutcome → Std.Array Std.U8 64#usize)
    (buffers : List (List ℕ) → List CandidateOutcome → signing.AttemptBuffers)
    (reader : List ℕ → shake.Shake256Reader) (tps : List (List ℕ)) : List CandidateOutcome :=
  tps.foldl (fun hist z => hist ++
    [observeAttempt key.runtimeKey key.mathKey.t.logn (mu hist) (buffers tps hist) (reader z)]) []

private theorem observeAttempt_eq {n : ℕ} (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hclear : ClearOk) (I : SignLoop.SignInput)
    (mu : Std.Array Std.U8 64#usize) (hmu : bytesOf mu.val = I.mu X)
    (b : signing.AttemptBuffers) (hb : BufOK key.mathKey.t.n b)
    (K : ℕ) (z : List ℕ) (hz : saltLen ≤ z.length) (reader : shake.Shake256Reader)
    (hreader : streamDelivers reader z) (st : SignAttempt.SignTarget)
    (hst : attemptTarget X key.mathKey.t K I (z.take saltLen) = some st) (o : CandidateOutcome)
    (rest : List ℕ)
    (hd : directStreamAttempt directCodeTables key.mathKey.t st (z.drop saltLen) = .done o rest)
    (hreg : directStreamRegular directCodeTables key.mathKey.t st (z.drop saltLen)) :
    observeAttempt key.runtimeKey key.mathKey.t.logn mu b reader = o := by
  have hS := key.mathKey.setup
  rw [key.tables] at hS
  obtain ⟨r, salt, hr, hlen, hsalt, htail⟩ := streamDelivers_read hreader b.salt (by rwa [hb.1])
  rw [show b.salt.length = saltLen from hb.1] at hsalt htail
  obtain ⟨v, b', back, he, hbytes, ho, _, _⟩ := sample_attempt_with_stream_refines
    DirectWalkInst.direct_walk_refines_supported_holds X hX hclear _ _ key.view key.rawFG hS
    mu I hmu b hb K z _ r salt hr (hlen.trans hb.1) hsalt htail st hst o rest hd hreg
  unfold observeAttempt
  dsimp only
  rw [dite_eq_left ⟨_, he⟩]
  have hchosen := (show ∃ result, sampleAttemptWithStream key.runtimeKey mu b
    (shake.Shake256Reader.read reader b.salt) = ok result from ⟨_, he⟩).choose_spec
  have hresult := Result.ok_injective (hchosen.symm.trans he)
  rw [hresult]
  dsimp only
  change codeOutcome key.mathKey.t.logn (Spec.DirectSigner.bytesOf b'.salt.val) v (ivals b'.z1) = o
  rw [hbytes]
  exact ho

private theorem foldl_observe_eq {α β : Type} (step : List β → α → β) (zs : List α) (os : List β)
    (hlen : zs.length = os.length)
    (h : ∀ (i : ℕ) (hi : i < os.length) (z : α), zs[i]? = some z → step (os.take i) z = os[i]) :
    zs.foldl (fun hist z => hist ++ [step hist z]) [] = os := by
  have hprefix : ∀ i ≤ os.length, (zs.take i).foldl (fun hist z => hist ++ [step hist z]) [] = os.take i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hio : i < os.length := by omega
      have hiz : i < zs.length := by omega
      rw [List.take_succ_eq_append_getElem hiz, List.foldl_append, ih hio.le,
        List.take_succ_eq_append_getElem hio]
      simp only [List.foldl_cons, List.foldl_nil, h i hio zs[i] (List.getElem?_eq_getElem hiz)]
  simpa [List.take_of_length_le hlen.le] using hprefix os.length le_rfl

set_option maxHeartbeats 1000000 in
/-- For any finite number of attempts, an event on the translated Rust transcript can exceed
its probability under the fixed-point specification only by the irregular-stream bound. -/
theorem rust_event_bound_for_input (n : ℕ) (hn : n = 512 ∨ n = 1024) {Ω : Type} (μ : PMF Ω)
    (key : Ω → PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : ClearOk)
    (I : Ω → List CandidateOutcome → SignLoop.SignInput)
    (req : Ω → List CandidateOutcome → AttemptCtx)
    (hrefines : ∀ ω hist salt st, req ω hist salt = some st →
      ∃ k, attemptTarget X (key ω).mathKey.t k (I ω hist) salt = some st)
    (N r : ℕ)
    (mu : Ω → List CandidateOutcome → Std.Array Std.U8 64#usize)
    (buffers : Ω → List (List ℕ) → List CandidateOutcome → signing.AttemptBuffers)
    (reader : List ℕ → shake.Shake256Reader)
    (hmu : ∀ ω hist, bytesOf (mu ω hist).val = (I ω hist).mu X)
    (hbuf : ∀ ω tps hist, BufOK (key ω).mathKey.t.n (buffers ω tps hist))
    (hreader : ∀ ω z, z ∈ (streamDist (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      streamDelivers (reader z) z)
    (hdefined : ∀ ω tps,
      tps ∈ (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      ∃ os, directAttemptTranscript directCodeTables (key ω).mathKey.t
        (some ∘ req ω) .retry none N [] tps = some os)
    (Fset : Set (Ω × List CandidateOutcome)) :
    let spec ω := transcriptDist (some ∘ req ω) (saltAtt (attQd (key ω).mathKey.S (key ω).mathKey.t)) .retry N
    let rust ω := (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).map
      (observeTranscript (key ω) (mu ω) (buffers ω) reader)
    prob (experiment μ rust) Fset ≤ prob (experiment μ spec) Fset + (N : ℝ) * (2 : ℝ) ^ (-(1783 : ℝ)) := by
  dsimp only
  apply Math.prob_experiment_le_add
  intro ω
  let k := key ω
  let t := k.mathKey.t
  have hS := k.mathKey.setup
  rw [show (key ω).mathKey.S = directCodeTables from k.tables]
  rw [k.tables] at hS
  refine Math.DirectRegular.transcript_tv_of_agrees_count hS (req ω) r N ?_ _ ?_
  · intro hist salt st hs
    obtain ⟨K, hK⟩ := hrefines ω hist salt st hs
    exact Math.DirectRegular.attemptTarget_signTargetOf hS X K (I ω hist) salt st hK
  intro tps hs hgood
  obtain ⟨os, hos⟩ := hdefined ω tps hs
  change directAttemptTranscript directCodeTables t (some ∘ req ω) .retry none N [] tps = some os at hos
  have htps := seqDist_length _ _ _ _ hs
  have hzstream (z : List ℕ) (hz : z ∈ tps) :
      z ∈ (streamDist (saltLen + directStreamLen t.n + r)).support := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    exact seqDist_supported _ _ _ _ hs i hi
  have hlength : ∀ z ∈ tps, z.length = saltLen + directStreamLen t.n + r := fun z hz =>
    (Math.StreamWalk.streamDist_support_length _ _ (hzstream z hz)).1
  have hdegree : t.n = 512 ∨ t.n = 1024 := by rw [Math.CandidateDist.tn_eq hS]; exact hn
  have hregular := Math.DirectRegular.attemptsRegular_of_not_irregular hdegree (req ω) r N tps htps.ge
    hlength os hos hgood
  obtain ⟨hlen, hsteps⟩ := attemptTranscript_steps directCodeTables t (some ∘ req ω)
    (fun hist => ⟨req ω hist, rfl⟩) N [] tps os hos
  have hrun : observeTranscript k (mu ω) (buffers ω) reader tps = os := by
    unfold observeTranscript
    apply foldl_observe_eq _ tps os (htps.trans hlen.symm)
    intro i hi z hz
    obtain ⟨z', hz', ctx, hctx, st, hst, rest, hd⟩ := hsteps i hi
    have he : z' = z := Option.some.inj (hz'.symm.trans hz)
    subst z'
    have hc : ctx = req ω (os.take i) := (Option.some.inj hctx).symm
    subst ctx
    have hmem := List.mem_of_getElem? hz
    obtain ⟨K, hK⟩ := hrefines ω (os.take i) (z.take saltLen) st hst
    exact observeAttempt_eq k X hX hclear (I ω (os.take i)) (mu ω _) (hmu ω _)
      _ (hbuf ω _ _) K z (by have := hlength z hmem; omega) (reader z) (hreader ω z (hzstream z hmem))
      st hK os[i] rest hd (hregular i hi z hz _ rfl st hst)
  rw [hrun]
  exact hos

set_option maxHeartbeats 1000000 in
/-- Transfer the bound for a request rule whose successful targets have finite hash witnesses. -/
private theorem rust_forgery_bound_for_input (n : ℕ) (hn : n = 512 ∨ n = 1024) {Ω : Type} (μ : PMF Ω)
    (key : Ω → PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : ClearOk)
    (I : Ω → List CandidateOutcome → SignLoop.SignInput)
    (req : Ω → List CandidateOutcome → AttemptCtx)
    (hrefines : ∀ ω hist salt st, req ω hist salt = some st →
      ∃ k, attemptTarget X (key ω).mathKey.t k (I ω hist) salt = some st)
    (N r : ℕ) (hN : N < 2 ^ 64)
    (mu : Ω → List CandidateOutcome → Std.Array Std.U8 64#usize)
    (buffers : Ω → List (List ℕ) → List CandidateOutcome → signing.AttemptBuffers)
    (reader : List ℕ → shake.Shake256Reader)
    (hmu : ∀ ω hist, bytesOf (mu ω hist).val = (I ω hist).mu X)
    (hbuf : ∀ ω tps hist, BufOK (key ω).mathKey.t.n (buffers ω tps hist))
    (hreader : ∀ ω z, z ∈ (streamDist (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      streamDelivers (reader z) z)
    (hdefined : ∀ ω tps,
      tps ∈ (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      ∃ os, directAttemptTranscript directCodeTables (key ω).mathKey.t
        (some ∘ req ω) .retry none N [] tps = some os)
    (Fset : Set (Ω × List CandidateOutcome)) (lam : ℝ) (hlam : lam ≤ lamTable n) :
    let ideal ω := transcriptDist (some ∘ req ω) (saltAtt (Math.IntegerReference.attInt
      (key ω).mathKey.S (key ω).mathKey.t (key ω).mathKey.f (key ω).mathKey.g
      (key ω).mathKey.F (key ω).mathKey.G)) .retry N
    let rust ω := (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).map
      (observeTranscript (key ω) (mu ω) (buffers ω) reader)
    prob (experiment μ ideal) Fset ≤ (2 : ℝ) ^ (-lam) →
    prob (experiment μ rust) Fset ≤ (2 : ℝ) ^ (-(lam - directLossLimit n)) := by
  dsimp only
  intro hideal
  apply Theorem5Direct.direct_forgery_bound_with_exception n hn μ (fun ω => (key ω).mathKey) _
    .retry N hN Fset lam hlam hideal
  exact (rust_event_bound_for_input n hn μ key X hX hclear I req hrefines N r mu buffers reader
    hmu hbuf hreader hdefined Fset).trans (add_le_add_right (Math.DirectRegular.irregular_count_le N hN.le) _)

/-- The prepared-key specialization for adversaries that use only call results. -/
theorem rust_forgery_bound_prepared (n : ℕ) (hn : n = 512 ∨ n = 1024) {Ω : Type} (μ : PMF Ω)
    (key : Ω → PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : ClearOk)
    (domain : Ω → Std.Array Std.U8 8#usize) (adv : Ω → Adversary)
    (K N r : ℕ) (hN : N < 2 ^ 64)
    (mu : Ω → List CandidateOutcome → Std.Array Std.U8 64#usize)
    (buffers : Ω → List (List ℕ) → List CandidateOutcome → signing.AttemptBuffers)
    (reader : List ℕ → shake.Shake256Reader)
    (hmu : ∀ ω hist, bytesOf (mu ω hist).val =
      (callInput (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω) (callResults hist)).mu X)
    (hbuf : ∀ ω tps hist, BufOK (key ω).mathKey.t.n (buffers ω tps hist))
    (hreader : ∀ ω z, z ∈ (streamDist (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      streamDelivers (reader z) z)
    (hdefined : ∀ ω tps,
      tps ∈ (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      ∃ os, directAttemptTranscript directCodeTables (key ω).mathKey.t
        (codeReq X (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω) K) .retry none N [] tps = some os)
    (Fset : Set (Ω × List CandidateOutcome)) (lam : ℝ) (hlam : lam ≤ lamTable n) :
    let req ω := codeReq X (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω) K
    let ideal ω := transcriptDist (req ω) (saltAtt (Math.IntegerReference.attInt
      (key ω).mathKey.S (key ω).mathKey.t (key ω).mathKey.f (key ω).mathKey.g
      (key ω).mathKey.F (key ω).mathKey.G)) .retry N
    let rust ω := (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).map
      (observeTranscript (key ω) (mu ω) (buffers ω) reader)
    prob (experiment μ ideal) Fset ≤ (2 : ℝ) ^ (-lam) →
    prob (experiment μ rust) Fset ≤ (2 : ℝ) ^ (-(lam - directLossLimit n)) :=
  rust_forgery_bound_for_input n hn μ key X hX hclear
    (fun ω hist => callInput (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω) (callResults hist))
    (fun ω hist => attemptTarget X (key ω).mathKey.t K
      (callInput (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω) (callResults hist)))
    (fun _ _ _ _ h => ⟨K, h⟩) N r hN mu buffers reader hmu hbuf hreader hdefined Fset lam hlam

/-- The end-to-end specialization for adversaries that use only call results. -/
theorem rust_forgery_bound_call_results (n : ℕ) (hn : n = 512 ∨ n = 1024) {Ω : Type} (μ : PMF Ω)
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : Ω → EncodedKey n X)
    (domain : Ω → Std.Array Std.U8 8#usize) (adv : Ω → Adversary)
    (_hctx : ∀ ω outs, ((adv ω).next outs).1.length < 256)
    (K N r : ℕ) (hN : N < 2 ^ 64)
    (mu : Ω → List CandidateOutcome → Std.Array Std.U8 64#usize)
    (buffers : Ω → List (List ℕ) → List CandidateOutcome → signing.AttemptBuffers)
    (reader : List ℕ → shake.Shake256Reader) :
    let key ω := preparedKey hP (input ω)
    ∀ (_hmu : ∀ ω hist, bytesOf (mu ω hist).val =
      (callInput (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω) (callResults hist)).mu X)
    (_hbuf : ∀ ω tps hist, BufOK (key ω).mathKey.t.n (buffers ω tps hist))
    (_hreader : ∀ ω z, z ∈ (streamDist (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      streamDelivers (reader z) z)
    (_hdefined : ∀ ω tps,
      tps ∈ (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      ∃ os, directAttemptTranscript directCodeTables (key ω).mathKey.t
        (codeReq X (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω) K) .retry none N [] tps = some os)
    (Fset : Set (Ω × List CandidateOutcome)) (lam : ℝ) (_hlam : lam ≤ lamTable n),
    let req ω := codeReq X (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω) K
    let ideal ω := transcriptDist (req ω) (saltAtt (Math.IntegerReference.attInt
      (key ω).mathKey.S (key ω).mathKey.t (key ω).mathKey.f (key ω).mathKey.g
      (key ω).mathKey.F (key ω).mathKey.G)) .retry N
    let rust ω := (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).map
      (observeTranscript (key ω) (mu ω) (buffers ω) reader)
    prob (experiment μ ideal) Fset ≤ (2 : ℝ) ^ (-lam) →
    prob (experiment μ rust) Fset ≤ (2 : ℝ) ^ (-(lam - directLossLimit n)) := by
  dsimp only
  intro hmu hbuf hreader hdefined Fset lam hlam
  exact rust_forgery_bound_prepared n hn μ (fun ω => preparedKey hP (input ω)) X hX hclear
    domain adv K N r hN mu buffers reader hmu hbuf hreader hdefined Fset lam hlam

/-- End-to-end forgery bound from an admitted encoding in the independent sampler-stream
experiment. After each completed call the adversary may use the signature or failure and the
cumulative attempt count to select the next request. Retries within a call preserve its input.
`hreader` specifies delivery of the sampled streams. `hdefined` requires that the bounded
HashToPoint model defines the spec transcript on supported draws. -/
theorem rust_forgery_bound_bounded (n : ℕ) (hn : n = 512 ∨ n = 1024) {Ω : Type} (μ : PMF Ω)
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : Ω → EncodedKey n X)
    (domain : Ω → Std.Array Std.U8 8#usize) (adv : Ω → ObservedAdversary)
    (_hctx : ∀ ω obs, ((adv ω).next obs).1.length < 256)
    (K N r : ℕ) (hN : N < 2 ^ 64)
    (mu : Ω → List CandidateOutcome → Std.Array Std.U8 64#usize)
    (buffers : Ω → List (List ℕ) → List CandidateOutcome → signing.AttemptBuffers)
    (reader : List ℕ → shake.Shake256Reader) :
    let key ω := preparedKey hP (input ω)
    ∀ (_hmu : ∀ ω hist, bytesOf (mu ω hist).val =
      (observedCallInput (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω) hist).mu X)
    (_hbuf : ∀ ω tps hist, BufOK (key ω).mathKey.t.n (buffers ω tps hist))
    (_hreader : ∀ ω z, z ∈ (streamDist (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      streamDelivers (reader z) z)
    (_hdefined : ∀ ω tps,
      tps ∈ (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      ∃ os, directAttemptTranscript directCodeTables (key ω).mathKey.t
        (observedCodeReq X (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω) K)
        .retry none N [] tps = some os)
    (Fset : Set (Ω × List CandidateOutcome)) (lam : ℝ) (_hlam : lam ≤ lamTable n),
    let req ω := observedCodeReq X (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω) K
    let ideal ω := transcriptDist (req ω) (saltAtt (Math.IntegerReference.attInt
      (key ω).mathKey.S (key ω).mathKey.t (key ω).mathKey.f (key ω).mathKey.g
      (key ω).mathKey.F (key ω).mathKey.G)) .retry N
    let rust ω := (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).map
      (observeTranscript (key ω) (mu ω) (buffers ω) reader)
    prob (experiment μ ideal) Fset ≤ (2 : ℝ) ^ (-lam) →
    prob (experiment μ rust) Fset ≤ (2 : ℝ) ^ (-(lam - directLossLimit n)) := by
  dsimp only
  intro hmu hbuf hreader hdefined Fset lam hlam
  exact rust_forgery_bound_for_input n hn μ (fun ω => preparedKey hP (input ω)) X hX hclear
    (fun ω => observedCallInput (preparedKey hP (input ω)).mathKey.t (bytesOf (domain ω).val) (adv ω))
    (fun ω hist => attemptTarget X (preparedKey hP (input ω)).mathKey.t K
      (observedCallInput (preparedKey hP (input ω)).mathKey.t (bytesOf (domain ω).val) (adv ω) hist))
    (fun _ _ _ _ h => ⟨K, h⟩) N r hN mu buffers reader hmu hbuf hreader hdefined Fset lam hlam

/-- End-to-end forgery bound in the independent sampler-stream experiment, with no HashToPoint
word limit. Only the hash streams reached on supported draws must have a terminating prefix.
The adversary can use signatures, failures and cumulative attempt counts.
In the ideal probability kernel, `saltAtt` records a retry if the request has no target.
On an oracle terminating at every input this fallback is never used for a hash. -/
theorem rust_forgery_bound (n : ℕ) (hn : n = 512 ∨ n = 1024) {Ω : Type} (μ : PMF Ω)
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : Ω → EncodedKey n X)
    (domain : Ω → Std.Array Std.U8 8#usize) (adv : Ω → ObservedAdversary)
    (_hctx : ∀ ω obs, ((adv ω).next obs).1.length < 256)
    (N r : ℕ) (hN : N < 2 ^ 64)
    (mu : Ω → List CandidateOutcome → Std.Array Std.U8 64#usize)
    (buffers : Ω → List (List ℕ) → List CandidateOutcome → signing.AttemptBuffers)
    (reader : List ℕ → shake.Shake256Reader) :
    let key ω := preparedKey hP (input ω)
    let I ω := observedCallInput (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω)
    ∀ (_hmu : ∀ ω hist, bytesOf (mu ω hist).val = (I ω hist).mu X)
    (_hbuf : ∀ ω tps hist, BufOK (key ω).mathKey.t.n (buffers ω tps hist))
    (_hreader : ∀ ω z, z ∈ (streamDist (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      streamDelivers (reader z) z)
    (_hterm : ∀ ω tps,
      tps ∈ (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      HashCallsTerminate directCodeTables X (key ω).mathKey.t (I ω) [] tps)
    (Fset : Set (Ω × List CandidateOutcome)) (lam : ℝ) (_hlam : lam ≤ lamTable n),
    let req ω := observedCodeReqUnbounded X (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω)
    let ideal ω := transcriptDist (req ω) (saltAtt (Math.IntegerReference.attInt
      (key ω).mathKey.S (key ω).mathKey.t (key ω).mathKey.f (key ω).mathKey.g
      (key ω).mathKey.F (key ω).mathKey.G)) .retry N
    let rust ω := (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).map
      (observeTranscript (key ω) (mu ω) (buffers ω) reader)
    prob (experiment μ ideal) Fset ≤ (2 : ℝ) ^ (-lam) →
    prob (experiment μ rust) Fset ≤ (2 : ℝ) ^ (-(lam - directLossLimit n)) := by
  dsimp only
  intro hmu hbuf hreader hterm Fset lam hlam
  let key ω := preparedKey hP (input ω)
  let I ω := observedCallInput (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω)
  refine rust_forgery_bound_for_input n hn μ key X hX hclear I
    (fun ω hist => attemptTargetUnbounded X (key ω).mathKey.t (I ω hist))
    (fun ω hist => attemptTargetUnbounded_witness X (key ω).mathKey.t (I ω hist))
    N r hN mu buffers reader hmu hbuf hreader ?_ Fset lam hlam
  intro ω tps hs
  let t := (key ω).mathKey.t
  have ht := Math.CandidateDist.tn_eq (key ω).mathKey.setup
  have hdegree : t.n = 512 ∨ t.n = 1024 := by
    change (key ω).mathKey.t.n = 512 ∨ (key ω).mathKey.t.n = 1024
    simpa only [ht] using hn
  have hlen : ∀ z ∈ tps, z.length = saltLen + directStreamLen t.n + r := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    exact (Math.StreamWalk.streamDist_support_length _ _ (seqDist_supported _ _ _ _ hs i hi)).1
  simpa only [seqDist_length _ _ _ _ hs] using
    transcript_defined_of_hashCallsTerminate directCodeTables X t hdegree (I ω) r [] tps hlen (hterm ω tps hs)

/-- The forgery bound on the good-oracle event: all queries to the degree-`n` hash terminate,
including queries on histories reached only by the ideal experiment. -/
theorem rust_forgery_bound_of_hash_terminates (n : ℕ) (hn : n = 512 ∨ n = 1024)
    {Ω : Type} (μ : PMF Ω) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hterm : ∀ query : List ℕ, SignLoop.HashTerminates n (X query))
    (hclear : ClearOk) (hP : ShakeRefines (prepXof X)) (input : Ω → EncodedKey n X)
    (domain : Ω → Std.Array Std.U8 8#usize) (adv : Ω → ObservedAdversary)
    (hctx : ∀ ω obs, ((adv ω).next obs).1.length < 256)
    (N r : ℕ) (hN : N < 2 ^ 64)
    (mu : Ω → List CandidateOutcome → Std.Array Std.U8 64#usize)
    (buffers : Ω → List (List ℕ) → List CandidateOutcome → signing.AttemptBuffers)
    (reader : List ℕ → shake.Shake256Reader) :
    let key ω := preparedKey hP (input ω)
    ∀ (_hmu : ∀ ω hist, bytesOf (mu ω hist).val =
      (observedCallInput (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω) hist).mu X)
    (_hbuf : ∀ ω tps hist, BufOK (key ω).mathKey.t.n (buffers ω tps hist))
    (_hreader : ∀ ω z, z ∈ (streamDist (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      streamDelivers (reader z) z)
    (Fset : Set (Ω × List CandidateOutcome)) (lam : ℝ) (_hlam : lam ≤ lamTable n),
    let req ω := observedCodeReqUnbounded X (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω)
    let ideal ω := transcriptDist (req ω) (saltAtt (Math.IntegerReference.attInt
      (key ω).mathKey.S (key ω).mathKey.t (key ω).mathKey.f (key ω).mathKey.g
      (key ω).mathKey.F (key ω).mathKey.G)) .retry N
    let rust ω := (Math.Theorem5.callStreams N (saltLen + directStreamLen (key ω).mathKey.t.n + r)).map
      (observeTranscript (key ω) (mu ω) (buffers ω) reader)
    prob (experiment μ ideal) Fset ≤ (2 : ℝ) ^ (-lam) →
    prob (experiment μ rust) Fset ≤ (2 : ℝ) ^ (-(lam - directLossLimit n)) := by
  dsimp only
  intro hmu hbuf hreader
  refine rust_forgery_bound n hn μ X hX hclear hP input domain adv hctx N r hN mu buffers reader
    hmu hbuf hreader ?_
  intro ω tps _
  apply hashCallsTerminate_of_all
  intro query
  rw [Math.CandidateDist.tn_eq (preparedKey hP (input ω)).mathKey.setup]
  exact hterm query

end FalconQ64.Refine.RustForgery
