/-
The Rust forgery experiment with the sampler SHAKE source modeled by independent pseudorandom
streams. The observer records the outcome of each translated attempt, including retries.
-/
import FalconQ64.Refine.Theorem5Direct
import FalconQ64.Refine.RustExecution

set_option autoImplicit false

namespace FalconQ64.Refine.RustForgery

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.DirectSigner FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open DirectOutput (BufOK sampleAttemptWithStream sample_attempt_with_stream_refines attemptTranscript_steps)
open FalconQ64.Refine.DirectOutput (codeOutcome ivals)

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
