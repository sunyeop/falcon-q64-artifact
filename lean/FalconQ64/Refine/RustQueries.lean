/-
Signing-query security for the translated Rust attempts. At each completion
the adversary learns the signature or failure and the retry count for that call.
The event on the finite transcript counts every unresolved run as a forgery.
-/
import FalconQ64.Refine.RustForgery
import FalconQ64.Math.SigningQueries

set_option autoImplicit false

namespace FalconQ64.Refine.RustQueries

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.DirectSigner FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.ForgeryBound (ReturnedKey lamTable)
open DirectOutput (BufOK sampleAttemptWithStream sample_attempt_with_stream_refines attemptTranscript_steps)
open FalconQ64.Refine.DirectOutput (codeOutcome ivals)

open RustForgery
open FalconQ64.Math.SigningQueries
open FalconQ64.Cert.QueryLoss

abbrev Reply := Option (List ℕ) × ℕ

/-- The cumulative index increases by one plus the retry count. -/
def repliesFrom (i : ℕ) : List CallObservation → List Reply
  | [] => []
  | o :: os => (o.result, o.totalAttempts - i - 1) :: repliesFrom o.totalAttempts os

/-- The completed calls, each paired with its own retry count. -/
def replies (hist : List CandidateOutcome) := repliesFrom 0 (callObservations hist)

/-- Each request depends only on completed replies. Entropy is indexed by call. -/
structure AdversaryWithRetries where
  next : List Reply → List ℕ × List ℕ
  ent : ℕ → List ℕ

def AdversaryWithRetries.observed (A : AdversaryWithRetries) : ObservedAdversary :=
  ⟨A.next ∘ repliesFrom 0, A.ent⟩

theorem replies_append_retries (hist : List CandidateOutcome) (r : ℕ) :
    replies (hist ++ List.replicate r .retry) = replies hist := by
  simp [replies]

private def lastIndex (i : ℕ) : List CallObservation → ℕ
  | [] => i
  | o :: os => lastIndex o.totalAttempts os

private theorem repliesFrom_append (i : ℕ) (os : List CallObservation) (o : CallObservation) :
    lastIndex i (os ++ [o]) = o.totalAttempts ∧
    repliesFrom i (os ++ [o]) = repliesFrom i os ++
      [(o.result, o.totalAttempts - lastIndex i os - 1)] := by
  induction os generalizing i with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨h, e⟩ := ih x.totalAttempts
    exact ⟨h, by simp only [List.cons_append, repliesFrom, lastIndex, e]⟩

/-- At a call boundary, r retries followed by either kind of reply disclose
exactly r, including zero on first-attempt success. -/
theorem replies_append_call (hist : List CandidateOutcome)
    (boundary : hist = [] ∨ ∃ xs o, hist = xs ++ [o] ∧ o ≠ .retry)
    (r : ℕ) (result : Option (List ℕ)) :
    replies ((hist ++ List.replicate r .retry) ++
      [result.elim .arithmeticFailure CandidateOutcome.accept]) =
      replies hist ++ [(result, r)] := by
  have hb : lastIndex 0 (callObservations hist) = hist.length := by
    rcases boundary with rfl | ⟨xs, o, rfl, ho⟩
    · rfl
    cases o with
    | retry => exact False.elim (ho rfl)
    | accept sig =>
      rw [callObservations_append_accept, (repliesFrom_append ..).1]
      simp
    | arithmeticFailure =>
      rw [callObservations_append_failure, (repliesFrom_append ..).1]
      simp
  cases result <;> simp [-List.append_assoc, Option.elim, replies, (repliesFrom_append ..).2, hb] <;> omega

private theorem salt_supported {z : List ℕ} {L r : ℕ}
    (hz : z ∈ (streamDist (saltLen + L + r)).support) :
    z.take saltLen ∈ (streamDist saltLen).support := by
  rw [Nat.add_assoc, Math.DirectCandidate.streamDist_add, PMF.support_bind] at hz
  obtain ⟨u, hu, hz⟩ := Set.mem_iUnion₂.mp hz
  rw [PMF.support_map] at hz
  obtain ⟨v, _, rfl⟩ := hz
  rw [List.take_left' (Math.StreamWalk.streamDist_support_length _ _ hu).1]
  exact hu

/-- The adversary chooses the next message and context from the completed
replies only. F can be any event on the common input and these replies.
The ideal premise need only hold for timely forgeries. The Rust bound
also charges prefixes that could reach counter exhaustion or leave a call
pending at the analysis horizon. -/
theorem rust_query_forgery_bound (n : ℕ) (hn : n = 512 ∨ n = 1024) {Ω : Type} (μ : PMF Ω)
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : Ω → EncodedKey n X)
    (domain : Ω → Std.Array Std.U8 8#usize) (adv : Ω → AdversaryWithRetries)
    (_hctx : ∀ ω obs, ((adv ω).next obs).1.length < 256)
    (r : ℕ)
    (mu : Ω → List CandidateOutcome → Std.Array Std.U8 64#usize)
    (buffers : Ω → List (List ℕ) → List CandidateOutcome → signing.AttemptBuffers)
    (reader : List ℕ → shake.Shake256Reader) :
    let key ω := preparedKey hP (input ω)
    let I ω := observedCallInput (key ω).mathKey.t (bytesOf (domain ω).val) (adv ω).observed
    ∀ (_hmu : ∀ ω hist, bytesOf (mu ω hist).val = (I ω hist).mu X)
    (_hbuf : ∀ ω tps hist, BufOK (key ω).mathKey.t.n (buffers ω tps hist))
    (_hreader : ∀ ω z, z ∈ (streamDist (saltLen + directStreamLen (key ω).mathKey.t.n + r)).support →
      streamDelivers (reader z) z)
    (_hterm : ∀ ω hist, Math.QueryHash.Terminates (key ω).mathKey X ((I ω hist).mu X))
    (_hprf : ∀ ω hist, Math.QueryHash.OneQueryBound (key ω).mathKey X ((I ω hist).mu X))
    (F : Set (Ω × List Reply)) (lam : ℝ) (_hlam : lam ≤ lamTable n),
    let E : Set (Ω × List CandidateOutcome) := {x | (x.1, replies x.2) ∈ F}
    let req ω hist := attemptTargetUnbounded X (key ω).mathKey.t (I ω hist)
    let rust ω := (Math.Theorem5.callStreams attemptLimit
      (saltLen + directStreamLen (key ω).mathKey.t.n + r)).map
      (observeTranscript (key ω) (mu ω) (buffers ω) reader)
    prob (attemptExperiment μ req (fun ω => idealAttempt (key ω).mathKey) attemptLimit)
      (timelyEvent E) ≤ (2 : ℝ) ^ (-lam) →
    prob (experiment μ rust) (withLimitEvents E) ≤ (2 : ℝ) ^ (-(lam - directLossLimit n)) := by
  intro key I hmu hbuf hreader hterm hprf F lam hlam E req rust hideal
  have hlevel : lam ≤ 256 := hlam.trans (by unfold lamTable; split <;> norm_num)
  have hspec := query_forgery_bound_with_margin n hn μ (fun ω => (key ω).mathKey) req (by
    intro ω hist ctx he
    cases Option.some.inj he
    exact retry_comparison _ X _ (hterm ω hist) (hprf ω hist)) 0 E lam hlam hideal
  apply absorb_irregular n lam _ hlevel
  refine le_trans (rust_event_bound_for_input n hn μ key X hX hclear I req
    (fun ω hist => attemptTargetUnbounded_witness X (key ω).mathKey.t (I ω hist))
    attemptLimit r mu buffers reader hmu hbuf hreader ?_ (withLimitEvents E))
    (add_le_add hspec irregular_le)
  intro ω tps hs
  let t := (key ω).mathKey.t
  have ht := Math.CandidateDist.tn_eq (key ω).mathKey.setup
  have hdegree : t.n = 512 ∨ t.n = 1024 := by
    change (key ω).mathKey.t.n = 512 ∨ (key ω).mathKey.t.n = 1024
    simpa only [ht] using hn
  have hsup : ∀ z ∈ tps, z ∈ (streamDist (saltLen + directStreamLen t.n + r)).support := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    exact seqDist_supported _ _ _ _ hs i hi
  have hlen : ∀ z ∈ tps, z.length = saltLen + directStreamLen t.n + r :=
    fun z hz => (Math.StreamWalk.streamDist_support_length _ _ (hsup z hz)).1
  have hcalls : HashCallsTerminate directCodeTables X t (I ω) [] tps := by
    suffices ∀ hist, HashCallsTerminate directCodeTables X t (I ω) hist tps from this []
    clear hlen hs
    induction tps with
    | nil => exact fun _ => trivial
    | cons z zs ih =>
      intro hist
      exact ⟨hterm ω hist _ (salt_supported (hsup _ List.mem_cons_self)),
        ih (fun v hv => hsup v (List.mem_cons_of_mem _ hv)) _⟩
  simpa only [seqDist_length _ _ _ _ hs] using
    transcript_defined_of_hashCallsTerminate directCodeTables X t hdegree (I ω) r [] tps hlen hcalls

end FalconQ64.Refine.RustQueries
