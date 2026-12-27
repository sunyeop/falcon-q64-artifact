/-
From an adaptive transcript to the extracted public signer.
The sampler tapes must be prefixes of the actual labeled SHAKE streams
for this deterministic realization. Their statistical law is separate.
-/
import FalconQ64.Refine.CheckedOutput

set_option autoImplicit false

namespace FalconQ64.Refine.CheckedOutput

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk ShakeRefines prepXof directCodeTables
  attemptStreamPrefix attemptIndex AttemptCtx saltLen streamDelivers)
open FalconQ64.Spec.WalkSampler (directStreamAttempt directStreamRegular
  directAttemptTranscript AttemptsRegular)
open FalconQ64.Math.CheckedCalls
open FalconQ64.Math.SigningQueries (queryLimit throughCalls limitReached)
open RustForgery (attemptTargetUnbounded attemptTargetUnbounded_witness EncodedKey PreparedKey
  preparedKey preparedKey_spec)
open RustQueries (Reply replies replies_append_retries)

/-- Requests can depend on all previously completed pairs, including
the retry count of the last call. -/
noncomputable def targets (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (adv : List Reply → Request) (hist : List CandidateOutcome) : Option AttemptCtx :=
  some (attemptTargetUnbounded X t ((adv (replies hist)).input t))

/-- A mathematical transcript with actual labeled SHAKE streams. No
global bound is imposed on the number of attempts. -/
structure Transcript (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (adv : List Reply → Request)
    (L : ℕ) (tps : List (List ℕ)) (os : List CandidateOutcome) : Prop where
  path : directAttemptTranscript directCodeTables t (targets X t adv) .retry none
    tps.length [] tps = some os
  streams : ∀ p, p < os.length → ∀ z, tps[p]? = some z →
    attemptStreamPrefix X ((adv (replies (os.take p))).input t) (attemptIndex (os.take p)) L = z
  regular : AttemptsRegular directCodeTables t (targets X t adv) tps os

section Transcript

variable {X : List ℕ → ℕ → ℕ} {t : Storage.ExpandedKey} {adv : List Reply → Request}
  {L : ℕ} {tps : List (List ℕ)} {os : List CandidateOutcome}

theorem Transcript.steps (tr : Transcript X t adv L tps os) :
    os.length = tps.length ∧
    ∀ p (hp : p < os.length), ∃ z, tps[p]? = some z ∧
      attemptStreamPrefix X ((adv (replies (os.take p))).input t) (attemptIndex (os.take p)) L = z ∧
      ∃ st, attemptTargetUnbounded X t ((adv (replies (os.take p))).input t) (z.take saltLen) =
        some st ∧
        (∃ rest, directStreamAttempt directCodeTables t st (z.drop saltLen) = .done os[p] rest) ∧
        directStreamRegular directCodeTables t st (z.drop saltLen) := by
  obtain ⟨hl, hs⟩ := DirectOutput.attemptTranscript_steps directCodeTables t
    (targets X t adv) (fun _ => ⟨_, rfl⟩) tps.length [] tps os tr.path
  refine ⟨hl, ?_⟩
  intro p hp
  obtain ⟨z, hz, ctx, hc, st, hst, rest, hd⟩ := hs p hp
  rw [List.nil_append] at hc
  have hreg := tr.regular p hp z hz ctx hc st hst
  have he : attemptTargetUnbounded X t ((adv (replies (os.take p))).input t) = ctx :=
    Option.some.inj hc
  rw [← he] at hst
  exact ⟨z, hz, tr.streams p hp z hz, st, hst, ⟨rest, hd⟩, hreg⟩

/-- Recover each attempt of one complete call, using exactly its own
label, request and unbounded hash on the salt. -/
theorem Transcript.run (tr : Transcript X t adv L tps os)
    (A B : List CandidateOutcome) (hA : Boundary A) (m : ℕ) (o : CandidateOutcome)
    (hsplit : os = A ++ (List.replicate m .retry ++ o :: B))
    (hm : m + 1 ≤ 2 ^ 64) (hs : m + 1 < 2 ^ 64 → o ≠ .retry) :
    Run X t ((adv (replies A)).input t) L m o := by
  have hi : attemptIndex A = 0 := by
    rcases hA with rfl | ⟨a, x, rfl, hx⟩
    · rfl
    · exact DirectOutput.attemptIndex_snoc_ne a x hx
  refine ⟨hm, hs, ?_⟩
  intro k hk
  have hp : A.length + k < os.length := by
    rw [hsplit]
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega
  obtain ⟨z, _, hz, st, hst, ⟨rest, hd⟩, hreg⟩ := tr.steps.2 (A.length + k) hp
  have ht : os.take (A.length + k) = A ++ List.replicate k .retry := by
    rw [hsplit]
    exact DirectOutput.take_split A .retry m o B k hk
  have hg : os[A.length + k] = if k < m then .retry else o := by
    have e := DirectOutput.get_split A CandidateOutcome.retry m o B k hk
    rw [← hsplit, List.getElem?_eq_getElem hp] at e
    exact Option.some.inj e
  rw [ht, replies_append_retries, DirectOutput.attemptIndex_append_replicate A hi] at hz
  rw [ht, replies_append_retries] at hst
  rw [hg] at hd
  subst z
  exact ⟨st, hst, ⟨rest, hd⟩, hreg⟩

/-- All q completed calls are realizable as mathematical checked runs;
no bound on the length of the full attempt transcript is used. -/
theorem Transcript.calls (tr : Transcript X t adv L tps os)
    (q : ℕ) (hq : q ≤ queryLimit) (ht : ¬limitReached os) :
    (replies (throughCalls q os)).length = q ∧
    ∀ (pre : List Reply) (p : Reply) (post : List Reply),
      replies (throughCalls q os) = pre ++ p :: post →
      p.2 + 1 < 2 ^ 64 ∧ Run X t ((adv pre).input t) L p.2 (terminal p.1) := by
  obtain ⟨hlen, h⟩ := timely_split os q hq ht
  refine ⟨hlen, ?_⟩
  intro pre p post he
  obtain ⟨hm, A, B, hs, ha, hr⟩ := h pre p post he
  rw [← hr]
  exact ⟨hm, tr.run A B ha p.2 (terminal p.1) hs hm.le (fun _ => terminal_ne _)⟩

end Transcript

/-- The same translated attempt observer used in the security experiment,
instantiated with the extracted message hash and suitable fresh buffers. -/
noncomputable def observed {n : ℕ} (key : PreparedKey n) (adv : List Reply → Request)
    (reader : List ℕ → shake.Shake256Reader) (tps : List (List ℕ)) : List CandidateOutcome :=
  RustForgery.observeTranscript key
    (fun hist => FullRust.representative key.runtimeKey (adv (replies hist)).raw)
    (fun _ _ => FullRust.initialBuffers key.mathKey.t.n) reader tps

/-- SHAKE stream delivery for each tape suffices for agreement of
the actual attempt observations and every mathematical outcome. -/
theorem observed_eq {n : ℕ} (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hclear : ClearOk) (adv : List Reply → Request)
    (reader : List ℕ → shake.Shake256Reader) (tps : List (List ℕ))
    (hreader : ∀ z ∈ tps, streamDelivers (reader z) z)
    {L : ℕ} {os : List CandidateOutcome} (tr : Transcript X key.mathKey.t adv L tps os) :
    observed key adv reader tps = os := by
  have hn := DirectOutput.inRange_n _ key.mathKey.setup.guarantee.in_range
  have hb : DirectOutput.BufOK key.mathKey.t.n (FullRust.initialBuffers key.mathKey.t.n) :=
    FullRust.initial_lengths _ hn
  let step := fun hist z => RustForgery.observeAttempt key.runtimeKey key.mathKey.t.logn
    (FullRust.representative key.runtimeKey (adv (replies hist)).raw)
    (FullRust.initialBuffers key.mathKey.t.n) (reader z)
  refine RustForgery.foldl_observe_eq step tps os tr.steps.1.symm ?_
  intro i hi z hz
  obtain ⟨z', hz', _, st, hst, ⟨rest, hd⟩, hreg⟩ := tr.steps.2 i hi
  have he : z' = z := Option.some.inj (hz'.symm.trans hz)
  rw [he] at hst hd hreg
  have hs : saltLen ≤ z.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at hd
    exact DirectOutput.directStreamAttempt_nil_ne_done _ _ _ _ _ hd
  obtain ⟨K, hK⟩ := attemptTargetUnbounded_witness _ _ _ _ _ hst
  have hmu := (FullRust.hashRequest_spec X hX _ _ key.view
    (adv (replies (os.take i))).raw SignEntry.domain).2
  exact RustForgery.observeAttempt_eq key X hX hclear ((adv (replies (os.take i))).input _) _
    hmu _ hb K z hs _ (hreader z (List.mem_of_getElem? hz)) st hK _ rest hd hreg

/-- Disclosing a pair means that the public Rust function returns its
byte vector or failure and the first terminal attempt has the stated
index. The retry count is public in the experiment, not an extra field
of the Rust return value. -/
def PublicReplies {n : ℕ} (X : List ℕ → ℕ → ℕ) (key : PreparedKey n) (adv : List Reply → Request)
    (L : ℕ) (v : alloc.vec.Vec Std.U8) (ys : List Reply) : Prop :=
  signing.SigningKey.from_prepared v.slice = ok (some key.runtimeKey) ∧
  ∀ (pre : List Reply) (p : Reply) (post : List Reply), ys = pre ++ p :: post →
    let a := adv pre
    p.2 + 1 < 2 ^ 64 ∧ Measured key a p.2 ∧
      firstStop (outcomes X key.mathKey.t (a.input key.mathKey.t) L) = p.2 ∧
      ∃ r, signing.sign_prepared v.slice a.ctx a.msg a.seed = ok r ∧
        r.map (fun b => Spec.DirectSigner.bytesOf b.val) = p.1

/-- A key admitted by the paper's hypotheses and a timely, regular
adaptive transcript give correct public Rust outputs through any number
of queries up to 2^64. The transcript itself may contain more attempts. -/
theorem public_replies {n : ℕ} (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hclear : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : EncodedKey n X) (adv : List Reply → Request)
    {L : ℕ} {tps : List (List ℕ)} {os : List CandidateOutcome}
    (tr : Transcript X (preparedKey hP input).mathKey.t adv L tps os)
    (ht : ¬limitReached os) :
    let t := (preparedKey hP input).mathKey.t
    ∃ v, preparation.prepare_key_q64 input.raw = ok (some v) ∧
      Spec.DirectSigner.bytesOf v.val = Storage.encode t ∧
      ∀ q ≤ queryLimit, (replies (throughCalls q os)).length = q ∧
        PublicReplies X (preparedKey hP input) adv L v (replies (throughCalls q os)) := by
  intro t
  obtain ⟨v, hv, henc, hf, _⟩ := preparedKey_spec hP input
  refine ⟨v, hv, henc, ?_⟩
  intro q hq
  obtain ⟨hlen, hc⟩ := tr.calls q hq ht
  refine ⟨hlen, hf v.slice rfl, ?_⟩
  intro pre p post he
  obtain ⟨hm, hrun⟩ := hc pre p post he
  have hcount := congrArg Prod.snd hrun.reply_eq
  obtain ⟨r, hsign, hres⟩ := sign_of_run (preparedKey hP input) X hX hclear (adv pre) hrun
  exact ⟨hm, Run.measured (preparedKey hP input) X hX hclear (adv pre) hrun, hcount, r, (SignEntry.sign_prepared_eq _ _ _ _ _ (hf v.slice rfl)).trans hsign,
    hres.trans (returned_terminal _ hm _)⟩

/-- The very same claim with the transcript of translated attempts as
the source of the public replies. The statistical model for independent
tapes and the deterministic stream realization are held separate. -/
theorem observed_public_replies {n : ℕ} (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hclear : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : EncodedKey n X) (adv : List Reply → Request)
    (reader : List ℕ → shake.Shake256Reader) (tps : List (List ℕ))
    (hreader : ∀ z ∈ tps, streamDelivers (reader z) z)
    {L : ℕ} {os : List CandidateOutcome}
    (tr : Transcript X (preparedKey hP input).mathKey.t adv L tps os) :
    let key := preparedKey hP input
    let xs := observed key adv reader tps
    ¬limitReached xs →
    ∃ v, preparation.prepare_key_q64 input.raw = ok (some v) ∧
      Spec.DirectSigner.bytesOf v.val = Storage.encode key.mathKey.t ∧
      ∀ q ≤ queryLimit, (replies (throughCalls q xs)).length = q ∧
        PublicReplies X key adv L v (replies (throughCalls q xs)) := by
  dsimp only
  rw [observed_eq _ X hX hclear adv reader tps hreader tr]
  exact public_replies X hX hclear hP input adv tr

end FalconQ64.Refine.CheckedOutput
