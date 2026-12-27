/-
A checked, completed Rust call, with its public entry points. The model
consumes one prefix per attempt and uses the unbounded hash only on salts
that are reached. The counter is local to a call. The mathematical stopping
rule and retry disclosure are in Math.CheckedCalls.
-/
import FalconQ64.Math.CheckedCalls
import FalconQ64.Refine.FullRustInput
import FalconQ64.Refine.RustExecution

set_option autoImplicit false

namespace FalconQ64.Refine.CheckedOutput

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignLoop (SignInput HashTerminates)
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk ShakeRefines prepXof directCodeTables
  attemptStreamPrefix attemptIndex callResults saltLen signTargetAt callOut)
open FalconQ64.Spec.WalkSampler (directStreamAttempt directStreamLen directStreamRegular
  directAttemptTranscript AttemptsRegular)
open FalconQ64.Math.CheckedCalls
open FalconQ64.Math.SigningQueries (queryLimit throughCalls limitReached)
open RustForgery (attemptTargetUnbounded attemptTargetUnbounded_witness EncodedKey PreparedKey
  preparedKey preparedKey_spec)
open RustQueries (Reply replies replies_append_retries)

/-- Inputs of the public Rust API, including the context length condition
of the signing algorithm. -/
structure Request where
  ctx : Slice Std.U8
  msg : Slice Std.U8
  seed : Std.Array Std.U8 40#usize
  valid : ctx.length < 256

def Request.raw (a : Request) : FullRust.Request :=
  ⟨a.ctx, a.msg, Std.Array.to_slice a.seed, a.valid⟩

def Request.input (a : Request) (t : Storage.ExpandedKey) : SignInput :=
  a.raw.input t SignEntry.domain

theorem Request.input_eq (a : Request) (t : Storage.ExpandedKey) :
    a.input t = DirectOutput.signInput t a.ctx a.msg (Std.Array.to_slice a.seed) SignEntry.domain :=
  rfl

/-- The mathematical candidates for one call. All reached hashes will be
shown to have a target before using their corresponding outcome. -/
noncomputable def outcomes (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : SignInput) (L k : ℕ) : CandidateOutcome :=
  ProfileCandidate.attemptOut directCodeTables t (attemptTargetUnbounded X t I)
    (attemptStreamPrefix X I k L)

/-- Conditions on the mathematical path only, through its first terminal
attempt. There is no prescribed finite uniform hash budget. -/
def Reached (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (I : SignInput) (L : ℕ) : Prop :=
  ∀ k, k < 2 ^ 64 → (∀ j < k, outcomes X t I L j = .retry) →
    let z := attemptStreamPrefix X I k L
    HashTerminates t.n (X (z.take saltLen ++ I.mu X)) ∧
    ∀ st, attemptTargetUnbounded X t I (z.take saltLen) = some st →
      directStreamRegular directCodeTables t st (z.drop saltLen)

/-- An execution certificate in the mathematical model. In the last
counter slot the extracted loop will return failure for every outcome. -/
structure Run (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (I : SignInput) (L m : ℕ)
    (o : CandidateOutcome) : Prop where
  bound : m + 1 ≤ 2 ^ 64
  stop : m + 1 < 2 ^ 64 → o ≠ .retry
  step : ∀ k ≤ m,
    let z := attemptStreamPrefix X I k L
    ∃ st, attemptTargetUnbounded X t I (z.take saltLen) = some st ∧
      (∃ rest, directStreamAttempt directCodeTables t st (z.drop saltLen) =
        .done (if k < m then .retry else o) rest) ∧
      directStreamRegular directCodeTables t st (z.drop saltLen)

/-- A sufficiently long sampler prefix always finishes the mathematical
candidate. Hash termination and regularity are needed only along the path. -/
theorem run_of_reached (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (hn : t.n = 512 ∨ t.n = 1024) (I : SignInput) (L : ℕ)
    (hl : saltLen + directStreamLen t.n ≤ L) (h : Reached X t I L) :
    let f := outcomes X t I L
    Run X t I L (firstStop f) (f (firstStop f)) := by
  let f := outcomes X t I L
  let m := firstStop f
  obtain ⟨hm, hs, hr⟩ := firstStop_spec f
  refine ⟨hm, hs, ?_⟩
  intro k hk
  let z := attemptStreamPrefix X I k L
  have hkm : k ≤ m := hk
  have hkl : k < 2 ^ 64 := lt_of_le_of_lt hk (Nat.lt_of_succ_le hm)
  obtain ⟨⟨K, c, hc⟩, hreg⟩ := h k hkl (fun j hj => hr j (hj.trans_le hk))
  let st := signTargetAt t (z.take saltLen) c
  have hst : attemptTargetUnbounded X t I (z.take saltLen) = some st := by
    simp only [attemptTargetUnbounded, z, SignLoop.hashToPointUnbounded_eq_of_some hc,
      Option.map_some, st]
  let u := (z.drop saltLen).take (directStreamLen t.n)
  let rest := (z.drop saltLen).drop (directStreamLen t.n)
  have hu : u.length = directStreamLen t.n := by
    simp only [u, z, List.length_take, List.length_drop, attemptStreamPrefix,
      SignLoop.prefixBytes_length]
    omega
  have hd := ProfileCandidate.directStreamAttempt_eval directCodeTables t hn st u rest hu
  rw [show u ++ rest = z.drop saltLen from List.take_append_drop _ _] at hd
  have ho : f k = ProfileCandidate.evalCandidate directCodeTables t st u := by
    change ProfileCandidate.attemptOut directCodeTables t (attemptTargetUnbounded X t I) z = _
    simp only [ProfileCandidate.attemptOut, hst, hd, ProfileCandidate.attemptOutcome]
  refine ⟨st, hst, ⟨rest, ?_⟩, hreg st hst⟩
  change directStreamAttempt directCodeTables t st (z.drop saltLen) =
    .done (if k < m then .retry else f m) rest
  rw [hd, ← ho]
  rcases lt_or_eq_of_le hkm with hlt | he
  · rw [ite_eq_left hlt, hr k hlt]
  · rw [he, ite_eq_right (Nat.lt_irrefl m)]

/-- The checked stopping index is unique, including exhaustion. -/
theorem Run.reply_eq {X : List ℕ → ℕ → ℕ} {t : Storage.ExpandedKey} {I : SignInput}
    {L m : ℕ} {o : CandidateOutcome} (h : Run X t I L m o) :
    reply (outcomes X t I L) = (returned m o, m) := by
  have he : ∀ k ≤ m, outcomes X t I L k = if k < m then .retry else o := by
    intro k hk
    obtain ⟨st, hst, ⟨rest, hd⟩, _⟩ := h.step k hk
    simp only [outcomes, ProfileCandidate.attemptOut, hst, hd, ProfileCandidate.attemptOutcome]
  have hend : outcomes X t I L m = o := (he m le_rfl).trans (ite_eq_right (Nat.lt_irrefl m))
  have hm := firstStop_eq (outcomes X t I L) m h.bound
    (by rw [hend]; exact h.stop) (fun k hk => (he k hk.le).trans (ite_eq_left hk))
  unfold reply
  rw [hm, hend]

/-- The four SHAKE parts used for the hedged seed in sign_in_domain. -/
def hedgeParts (key : signing.SigningKey) (a : Request) (mu : Std.Array Std.U8 64#usize) :
    Slice (Slice Std.U8) :=
  (Array.make 4#usize [SignEntry.domain.to_slice, key.hashed_fg.to_slice,
    mu.to_slice, a.seed.to_slice]).to_slice

noncomputable def hedge (key : signing.SigningKey) (a : Request)
    (mu : Std.Array Std.U8 64#usize) : Result (Std.Array Std.U8 40#usize) := do
  let sr ← signing.xof (hedgeParts key a mu)
  let buf := Array.repeat 40#usize 0#u8
  let (_, out) ← shake.Shake256Reader.read sr buf.to_slice
  ok (buf.from_slice out)

theorem hedge_spec {n : ℕ} (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (a : Request) (mu : Std.Array Std.U8 64#usize)
    (hmu : Spec.DirectSigner.bytesOf mu.val = (a.input key.mathKey.t).mu X) :
    ∃ he, hedge key.runtimeKey a mu = ok he ∧
      Spec.DirectSigner.bytesOf he.val = (a.input key.mathKey.t).hedged X := by
  obtain ⟨_, _, _, _, _, _, _, _, hf⟩ := key.view
  have hseed : Spec.DirectSigner.bytesOf key.runtimeKey.hashed_fg.val = key.mathKey.t.seed := hf
  let I := a.input key.mathKey.t
  obtain ⟨sr, hx, hs⟩ := hX (hedgeParts key.runtimeKey a mu)
  have e : ((hedgeParts key.runtimeKey a mu).val.flatMap fun p => Spec.DirectSigner.bytesOf p.val) =
      I.domain ++ I.hashFg ++ I.mu X ++ I.entropy := by
    simp only [hedgeParts, Array.to_slice, Array.make, Array.from_val, Slice.from_val,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hmu, hseed]
    simp only [I, Request.input, Request.raw, FullRust.Request.input, Array.to_slice, Slice.from_val,
      List.append_assoc]
  rw [e] at hs
  let buf := Array.repeat 40#usize 0#u8
  obtain ⟨_, out, hr, hl, hb, _⟩ := hs 1 buf.to_slice
  have hlen : out.val.length = 40 := by simpa [buf, Array.to_slice] using hl
  refine ⟨buf.from_slice out, ?_, ?_⟩
  · unfold hedge
    rw [hx]
    simp only [bind_ok]
    rw [hr, bind_ok]
    rfl
  · rw [Array.from_slice_val _ _ (by simp [hlen])]
    simpa [buf, Array.to_slice, SignInput.hedged, I] using hb

/-- A retry count read from the translated body itself, with the message
and hedged hashes of the public API. All buffers of the prescribed lengths
give the same count, including those obtained by sign_buffers. -/
def Measured {n : ℕ} (key : PreparedKey n) (a : Request) (m : ℕ) : Prop :=
  ∃ mu he, FullRust.hashRequest key.runtimeKey a.raw = ok mu ∧
    hedge key.runtimeKey a mu = ok he ∧
    ∀ b, DirectOutput.BufOK key.mathKey.t.n b →
      DirectOutput.RetryCount key.runtimeKey mu he DirectOutput.bufferViews b 0#u64 m

theorem Measured.unique {n : ℕ} {key : PreparedKey n} {a : Request} {m m' : ℕ}
    (h : Measured key a m) (h' : Measured key a m') : m = m' := by
  obtain ⟨mu, he, hmu, hhe, hc⟩ := h
  obtain ⟨mu', he', hmu', hhe', hc'⟩ := h'
  have em := Result.ok_injective (hmu.symm.trans hmu')
  subst mu'
  have eh := Result.ok_injective (hhe.symm.trans hhe')
  subst he'
  have hn := DirectOutput.inRange_n _ key.mathKey.setup.guarantee.in_range
  have hb : DirectOutput.BufOK key.mathKey.t.n (FullRust.initialBuffers key.mathKey.t.n) :=
    FullRust.initial_lengths _ hn
  exact (hc _ hb).unique (hc' _ hb)

/-- Obtain both the return value of the translated call loop and its
operational retry count from one mathematical run. -/
theorem Run.loop {n : ℕ} (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hclear : ClearOk) {I : SignInput} {L m : ℕ} {o : CandidateOutcome}
    (h : Run X key.mathKey.t I L m o)
    (mu : Std.Array Std.U8 64#usize) (he : Std.Array Std.U8 40#usize)
    (hmu : Spec.DirectSigner.bytesOf mu.val = I.mu X) (hhe : Spec.DirectSigner.bytesOf he.val = I.hedged X)
    (b : signing.AttemptBuffers) (hb : DirectOutput.BufOK key.mathKey.t.n b) :
    (signing.attempt_loop key.runtimeKey mu he 0#u64 b ⦃ res =>
      (∀ x, res.2.2 x = x) ∧ DirectOutput.BufOK key.mathKey.t.n res.2.1 ∧
      (res.1 = true → DirectOutput.finalResult key.mathKey.t.logn res.2.1 = returned m o) ∧
      (res.1 = false → returned m o = none) ⦄) ∧
    DirectOutput.RetryCount key.runtimeKey mu he DirectOutput.bufferViews b 0#u64 m := by
  have hS := key.mathKey.setup
  rw [key.tables] at hS
  have hstop : m + 1 < 2 ^ 64 → o ≠ .retry ∧ callResults [o] = [returned m o] := by
    intro hlt
    have hne := h.stop hlt
    refine ⟨hne, ?_⟩
    unfold returned
    rw [ite_eq_left hlt]
    cases o with
    | retry => exact False.elim (hne rfl)
    | arithmeticFailure | accept => rfl
  exact DirectOutput.attempt_loop_checked_spec DirectWalkInst.direct_walk_refines_supported_holds
    X hX hclear _ _ key.view key.rawFG hS mu he I hmu hhe L o _ m h.bound hstop
    (fun hlim => returned_at_limit m hlim o)
    (fun k hk => by
      obtain ⟨st, hst, hd, hreg⟩ := h.step k hk
      obtain ⟨K, hK⟩ := attemptTargetUnbounded_witness _ _ _ _ _ hst
      exact ⟨K, st, hK, hd, hreg⟩) b hb

theorem Run.measured {n : ℕ} (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hclear : ClearOk) (a : Request)
    {L m : ℕ} {o : CandidateOutcome} (h : Run X key.mathKey.t (a.input key.mathKey.t) L m o) :
    Measured key a m := by
  obtain ⟨hmu, hm⟩ := FullRust.hashRequest_spec X hX _ _ key.view a.raw SignEntry.domain
  obtain ⟨he, hhe, hh⟩ := hedge_spec key X hX a _ hm
  exact ⟨_, he, hmu, hhe, fun b hb => (Run.loop key X hX hclear h _ he hm hh b hb).2⟩

/-- The extracted signing call, including the unchanged suffix of an
oversized output buffer and the zeroed signature area on failure. -/
theorem sign_in_domain_of_run {n : ℕ} (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hclear : ClearOk)
    (ctx msg seed : Slice Std.U8) (domain : Std.Array Std.U8 8#usize) (hctx : ctx.length < 256)
    (out : Slice Std.U8) (work : signing.SignWorkspace)
    (hout : Output.sigLength (Storage.degreeOf key.mathKey.t.logn) ≤ out.length)
    (hww : work.words.val.length = 2 * key.mathKey.t.n)
    (hwc : work.coefficients.val.length = 6 * key.mathKey.t.n)
    {L m : ℕ} {o : CandidateOutcome}
    (h : Run X key.mathKey.t (DirectOutput.signInput key.mathKey.t ctx msg seed domain) L m o) :
    ∃ r out' work', signing.SigningKey.sign_in_domain key.runtimeKey ctx msg seed domain
      0#u64 out work = ok (r, out', work') ∧
      callOut (Output.sigLength (Storage.degreeOf key.mathKey.t.logn)) (returned m o) r
        (Spec.DirectSigner.bytesOf out.val) (Spec.DirectSigner.bytesOf out'.val) := by
  have hin := key.mathKey.setup.guarantee.in_range
  have ht := DirectOutput.sid_triple X hX key.runtimeKey _ key.view hin ctx msg seed domain hctx
    out work hout hww hwc (returned m o)
    (fun mu he sig coeff words hmu hhe hsl hcl hwl =>
      DirectOutput.sign_buffers_spec _ _ key.view hin mu he sig coeff words hsl hcl hwl _
        (fun b hb => (Run.loop key X hX hclear h mu he hmu hhe b hb).1))
  obtain ⟨⟨r, out', work'⟩, hr, hres⟩ := exists_ok_of_spec ht
  exact ⟨r, out', work', hr, hres⟩

/-- The public buffer API specializes the domain and entropy format. -/
theorem sign_into_of_run {n : ℕ} (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hclear : ClearOk) (a : Request)
    (out : Slice Std.U8) (work : signing.SignWorkspace)
    (hout : Output.sigLength (Storage.degreeOf key.mathKey.t.logn) ≤ out.length)
    (hww : work.words.val.length = 2 * key.mathKey.t.n)
    (hwc : work.coefficients.val.length = 6 * key.mathKey.t.n)
    {L m : ℕ} {o : CandidateOutcome} (h : Run X key.mathKey.t (a.input key.mathKey.t) L m o) :
    ∃ r out' work', signing.SigningKey.sign_into key.runtimeKey a.ctx a.msg a.seed
      out work = ok (r, out', work') ∧
      callOut (Output.sigLength (Storage.degreeOf key.mathKey.t.logn)) (returned m o) r
        (Spec.DirectSigner.bytesOf out.val) (Spec.DirectSigner.bytesOf out'.val) := by
  simp only [SignEntry.sign_into_eq]
  exact sign_in_domain_of_run key X hX hclear _ _ _ _ a.valid out work hout hww hwc h

theorem allocated (len : ℕ) (r : Option Std.Usize) (out out' : Slice Std.U8)
    (hlen : out.length = len) (expected : Option (List ℕ))
    (h : callOut len expected r (Spec.DirectSigner.bytesOf out.val) (Spec.DirectSigner.bytesOf out'.val)) :
    r.map (fun _ => out'.val.map (·.val)) = expected := by
  obtain ⟨ht, h⟩ := h
  have hl : (Spec.DirectSigner.bytesOf out.val).length = len := by simpa [Spec.DirectSigner.bytesOf, Slice.length] using hlen
  rw [List.drop_eq_nil_of_le hl.le] at ht
  have hb : (Spec.DirectSigner.bytesOf out'.val).take len = Spec.DirectSigner.bytesOf out'.val := by
    have he := List.take_append_drop len (Spec.DirectSigner.bytesOf out'.val)
    rwa [ht, List.append_nil] at he
  cases expected with
  | none =>
    obtain ⟨hr, _⟩ := h
    rw [hr]
    rfl
  | some sig =>
    obtain ⟨hr, hs⟩ := h
    rw [hb] at hs
    cases r with
    | none => cases hr
    | some x => exact congrArg some hs

/-- The allocating public Rust signer returns exactly the mathematical
signature vector or failure. No workspace or output buffer is supplied. -/
theorem sign_of_run {n : ℕ} (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hclear : ClearOk) (a : Request)
    {L m : ℕ} {o : CandidateOutcome} (h : Run X key.mathKey.t (a.input key.mathKey.t) L m o) :
    ∃ v, signing.SigningKey.sign key.runtimeKey a.ctx a.msg a.seed = ok v ∧
      v.map (fun b => Spec.DirectSigner.bytesOf b.val) = returned m o := by
  have hin := key.mathKey.setup.guarantee.in_range
  have hvl := key.view.1
  obtain ⟨_, h9, h10⟩ := DirectOutput.sigLength_val _ hin
  have hsl : ∃ len : Std.Usize, signing.signature_len key.runtimeKey.logn = ok (some len) ∧
      len.val = Output.sigLength (Storage.degreeOf key.mathKey.t.logn) := by
    unfold signing.signature_len
    rcases hin.1 with h' | h'
    · refine ⟨666#usize, ?_, by rw [h9 h']; rfl⟩
      rw [hvl, h']; rfl
    · refine ⟨1280#usize, ?_, by rw [h10 h']; rfl⟩
      rw [hvl, h']; rfl
  obtain ⟨len, hlen, hv⟩ := hsl
  apply SignEntry.sign_of_sign_into key.runtimeKey a.ctx a.msg a.seed len
    (by rw [hvl]; exact hin.1) hlen (returned m o)
  intro out work hout hww hwc
  rw [hv] at hout
  rw [hvl] at hww hwc
  obtain ⟨r, out', work', hr, hres⟩ :=
    sign_into_of_run key X hX hclear a out work hout.ge hww hwc h
  exact ⟨r, out', work', hr, allocated _ _ _ _ hout _ hres⟩

/-- From a key-domain encoding to the top-level translated Rust function.
Termination of the hash and regular reconstruction are required only for
reached attempts. A complete call requires no assumed retry limit below
the actual checked counter. -/
theorem sign_prepared_of_reached {n : ℕ} (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hclear : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : EncodedKey n X) (a : Request) (L : ℕ) :
    let t := (preparedKey hP input).mathKey.t
    saltLen + directStreamLen t.n ≤ L →
    Reached X t (a.input t) L →
    ∃ v r, preparation.prepare_key_q64 input.raw = ok (some v) ∧
      Spec.DirectSigner.bytesOf v.val = Storage.encode t ∧
      signing.sign_prepared v.slice a.ctx a.msg a.seed = ok r ∧
      Measured (preparedKey hP input) a (reply (outcomes X t (a.input t) L)).2 ∧
      r.map (fun b => Spec.DirectSigner.bytesOf b.val) = (reply (outcomes X t (a.input t) L)).1 := by
  intro t hl h
  obtain ⟨v, hv, henc, hf, _⟩ := preparedKey_spec hP input
  have hn := DirectOutput.inRange_n t (preparedKey hP input).mathKey.setup.guarantee.in_range
  have hr := run_of_reached X t hn (a.input t) L hl h
  obtain ⟨r, hsign, hres⟩ := sign_of_run (preparedKey hP input) X hX hclear a hr
  exact ⟨v, r, hv, henc, (SignEntry.sign_prepared_eq _ _ _ _ _ (hf v.slice rfl)).trans hsign,
    Run.measured (preparedKey hP input) X hX hclear a hr, hres⟩

end FalconQ64.Refine.CheckedOutput
