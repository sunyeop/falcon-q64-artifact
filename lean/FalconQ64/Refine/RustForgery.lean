/-
The Rust forgery experiment with the sampler SHAKE source modeled by independent pseudorandom
streams. The observer records the outcome of each translated attempt, including retries.
-/
import FalconQ64.Refine.Theorem5Direct

set_option autoImplicit false

namespace FalconQ64.Refine.RustForgery

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.DirectSigner FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open DirectOutput (BufOK sampleAttemptWithStream sample_attempt_with_stream_refines attemptTranscript_steps)
open FalconQ64.Refine.DirectOutput (codeOutcome ivals)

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
/-- The Rust transcript in the independent sampler-stream experiment satisfies the forgery
bound. The extra model assumptions specify which readers deliver the independent bytes, and
require that the bounded HashToPoint model is defined on the sampled transcript. -/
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
    prob (experiment μ rust) Fset ≤ (2 : ℝ) ^ (-(lam - directLossLimit n)) := by
  dsimp only
  intro hideal
  apply Theorem5Direct.direct_forgery_bound_with_exception n hn μ (fun ω => (key ω).mathKey) _
    .retry N hN Fset lam hlam hideal
  apply Math.prob_experiment_le_add
  intro ω
  let k := key ω
  let t := k.mathKey.t
  let I hist := callInput t (bytesOf (domain ω).val) (adv ω) (callResults hist)
  let req hist := attemptTarget X t K (I hist)
  have hS := k.mathKey.setup
  rw [show (key ω).mathKey.S = directCodeTables from k.tables]
  rw [k.tables] at hS
  refine Math.DirectRegular.transcript_tv_of_agrees hS req r N hN.le
    (fun hist salt st hs => Math.DirectRegular.attemptTarget_signTargetOf hS X K (I hist) salt st hs) _ ?_
  intro tps hs hgood
  obtain ⟨os, hos⟩ := hdefined ω tps hs
  change directAttemptTranscript directCodeTables t (some ∘ req) .retry none N [] tps = some os at hos
  have htps := seqDist_length _ _ _ _ hs
  have hzstream (z : List ℕ) (hz : z ∈ tps) :
      z ∈ (streamDist (saltLen + directStreamLen t.n + r)).support := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    exact seqDist_supported _ _ _ _ hs i hi
  have hlength : ∀ z ∈ tps, z.length = saltLen + directStreamLen t.n + r := fun z hz =>
    (Math.StreamWalk.streamDist_support_length _ _ (hzstream z hz)).1
  have hdegree : t.n = 512 ∨ t.n = 1024 := by rw [Math.CandidateDist.tn_eq hS]; exact hn
  have hregular := Math.DirectRegular.attemptsRegular_of_not_irregular hdegree req r N tps htps.ge
    hlength os hos hgood
  obtain ⟨hlen, hsteps⟩ := attemptTranscript_steps directCodeTables t (some ∘ req)
    (fun hist => ⟨req hist, rfl⟩) N [] tps os hos
  have hrun : observeTranscript k (mu ω) (buffers ω) reader tps = os := by
    unfold observeTranscript
    apply foldl_observe_eq _ tps os (htps.trans hlen.symm)
    intro i hi z hz
    obtain ⟨z', hz', ctx, hctx, st, hst, rest, hd⟩ := hsteps i hi
    have he : z' = z := Option.some.inj (hz'.symm.trans hz)
    subst z'
    have hc : ctx = req (os.take i) := (Option.some.inj hctx).symm
    subst ctx
    have hmem := List.mem_of_getElem? hz
    exact observeAttempt_eq k X hX hclear (I (os.take i)) (mu ω _) (hmu ω _)
      _ (hbuf ω _ _) K z (by have := hlength z hmem; omega) (reader z) (hreader ω z (hzstream z hmem))
      st hst os[i] rest hd (hregular i hi z hz _ rfl st hst)
  rw [hrun]
  exact hos

/-- End-to-end forgery bound from an admitted encoding in the independent sampler-stream experiment.
`reader` supplies the fresh stream to the original Rust attempt continuation, as guaranteed by
`hreader`. `hdefined` requires that the hash-to-point model defines the spec transcript on the
supported draws. Attempts need not satisfy a regularity hypothesis. -/
theorem rust_forgery_bound (n : ℕ) (hn : n = 512 ∨ n = 1024) {Ω : Type} (μ : PMF Ω)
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

end FalconQ64.Refine.RustForgery
