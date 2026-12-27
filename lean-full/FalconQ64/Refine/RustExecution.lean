/-
The Rust forgery experiment with the sampler SHAKE source modeled by independent pseudorandom
streams. The observer records the outcome of each translated attempt, including retries.
-/
import FalconQ64.Refine.DirectOutput
import FalconQ64.Refine.ProfileCandidate
import FalconQ64.Spec.DirectSignerCommon
import FalconQ64.Spec.UnboundedHash
import FalconQ64.Math.QueryReplies

set_option autoImplicit false

namespace FalconQ64.Refine.RustForgery

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (callResults AttemptCtx attemptTarget saltLen signTargetAt
  XofStreams ClearOk prepXof ShakeRefines KeyView directCodeTables streamDelivers streamDelivers_read)
open FalconQ64.Spec.WalkSampler (directStreamLen directStreamAttempt directStreamRegular
  directAttemptTranscript)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open DirectOutput (BufOK sampleAttemptWithStream sample_attempt_with_stream_refines attemptTranscript_steps)
open FalconQ64.Refine.DirectOutput (codeOutcome ivals)

theorem callObservations_results (hist : List CandidateOutcome) :
    (callObservations hist).map CallObservation.result = callResults hist := by
  unfold callObservations
  generalize 1 = i
  induction hist generalizing i with
  | nil => rfl
  | cons o hist ih =>
    cases o <;> simp [List.filterMap_cons, observeCompleted, callResults, ih]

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
        (hist ++ [ProfileCandidate.attemptOut S t (attemptTargetUnbounded X t (I hist)) z]) zs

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
    have hd := ProfileCandidate.directStreamAttempt_eval S t hn st u rest hu
    rw [show u ++ rest = z.drop saltLen from List.take_append_drop _ _] at hd
    let o := ProfileCandidate.evalCandidate S t st u
    have ho : ProfileCandidate.attemptOut S t (attemptTargetUnbounded X t (I hist)) z = o := by
      simp [ProfileCandidate.attemptOut, hst, hd, ProfileCandidate.attemptOutcome, o]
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

theorem observeAttempt_eq {n : ℕ} (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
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

theorem foldl_observe_eq {α β : Type} (step : List β → α → β) (zs : List α) (os : List β)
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

end FalconQ64.Refine.RustForgery

namespace FalconQ64.Refine.RustQueries

open RustForgery

/-- Each request depends only on completed replies. Entropy is indexed by call. -/
structure AdversaryWithRetries where
  next : List Reply → List ℕ × List ℕ
  ent : ℕ → List ℕ

def AdversaryWithRetries.observed (A : AdversaryWithRetries) : ObservedAdversary :=
  ⟨A.next ∘ repliesFrom 0, A.ent⟩

end FalconQ64.Refine.RustQueries
