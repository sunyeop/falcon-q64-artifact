/-
Exact checked-error event of the translated signing attempt.
The deterministic statement includes pseudorandom_stream. Probability
bounds are for independent uniform attempt tapes delivered by the reader.
-/
import FalconQ64.Refine.ReconstructionSafety
import FalconQ64.Math.ReconstructionError

set_option autoImplicit false

namespace FalconQ64.Refine.ReconstructionError

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk directCodeTables attemptTarget saltLen
  streamDelivers streamDelivers_read attemptStreamPrefix)
open FalconQ64.Spec.WalkSampler (directStreamLen)
open FalconQ64.Math
open FalconQ64.Refine.DirectOutput (BufOK sampleAttemptWithStream codeOutcome ivals)
open FalconQ64.Refine.ReconstructionStream (streamFits)
open RustForgery (PreparedKey attemptTargetUnbounded)
open FullRust

variable {n : ℕ}

/-- An event on the mathematical tape alone, independent of scratch
storage, the reader representation, and how the bytes were obtained. -/
def overflow (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (I : SignLoop.SignInput) :
    Set (List ℕ) :=
  {z | ∃ st, attemptTargetUnbounded X k.mathKey.t I (z.take saltLen) = some st ∧
    ¬ streamFits directCodeTables k.mathKey.t st (z.drop saltLen)}

theorem overflow_subset_exceptional (k : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (I : SignLoop.SignInput) : overflow k X I ⊆ exceptional k X I := by
  rintro z ⟨st, hst, hbad⟩
  refine ⟨st, hst, ?_⟩
  intro hreg
  obtain ⟨c, rfl⟩ := FullRetry.valid_context k.mathKey X (I.mu X) _ _ hst
  obtain ⟨_, hc, hnc⟩ := GateEvents.signTargetOf_spec k.mathKey.setup (z.take saltLen) c
  exact hbad (ReconstructionStream.streamFits_of_regular _ _ _ _
    (by rw [hc, List.length_ofFn, CandidateDist.tn_eq k.mathKey.setup])
    (by rw [hnc, List.length_ofFn, CandidateDist.tn_eq k.mathKey.setup]) hreg)

/-- The status of one completed attempt for an arbitrary source that
delivers the salt and the remaining sampler bytes. -/
theorem source_status (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (domain : Std.Array Std.U8 8#usize) (s : State n)
    (z : List ℕ) (hl : saltLen + directStreamLen k.mathKey.t.n ≤ z.length)
    (ht : SignLoop.HashTerminates k.mathKey.t.n
      (X (z.take saltLen ++ (a.input k.mathKey.t domain).mu X)))
    (source : Result (shake.Shake256Reader × Slice Std.U8))
    (r : shake.Shake256Reader) (salt : Slice Std.U8)
    (he : source = ok (r, salt)) (hlen : salt.length = 40)
    (hsalt : Spec.DirectSigner.bytesOf salt.val = z.take saltLen)
    (htail : streamDelivers r (z.drop saltLen)) :
    let I := a.input k.mathKey.t domain
    let run := sampleAttemptWithStream k.runtimeKey (representative k.runtimeKey a) s.val source
    (z ∉ overflow k X I → CorrectReturn n k.mathKey.t.logn (expected k X I z) run) ∧
    (z ∈ overflow k X I → run = fail .integerOverflow) := by
  intro I run
  obtain ⟨K, st, rest, hK, hd⟩ := complete_witness k X I z hl ht
  have hu : attemptTargetUnbounded X k.mathKey.t I (z.take saltLen) = some st := by
    unfold attemptTarget at hK
    cases heq : SignLoop.hashToPoint k.mathKey.t.n K (X (z.take saltLen ++ I.mu X)) with
    | none => simp [heq] at hK
    | some c =>
      rw [heq] at hK
      unfold attemptTargetUnbounded
      rw [SignLoop.hashToPointUnbounded_eq_of_some heq]
      exact hK
  have hbad : z ∈ overflow k X I ↔
      ¬ streamFits directCodeTables k.mathKey.t st (z.drop saltLen) := by
    simp [overflow, hu]
  have hS := k.mathKey.setup
  rw [k.tables] at hS
  have hb : BufOK k.mathKey.t.n s.val := by
    rw [CandidateDist.tn_eq hS]
    exact s.property
  obtain ⟨hok, hf⟩ := sample_attempt_with_stream_status
    X hX hc _ _ k.view k.rawFG hS _ I (hashRequest_spec X hX _ _ k.view a domain).2
    s.val hb K z _ r salt he hlen hsalt htail st hK _ rest hd
  refine ⟨fun hg => ?_, fun h => hf (hbad.mp h)⟩
  obtain ⟨v, b', back, hv, hbytes, ho, hb', hback⟩ := hok (not_not.mp (mt hbad.mpr hg))
  rw [CandidateDist.tn_eq hS] at hb'
  refine ⟨(v, b', back), hv, hb', hback, ?_⟩
  change codeOutcome k.mathKey.t.logn (Spec.DirectSigner.bytesOf b'.salt.val) v (ivals b'.z1) = _
  rw [hbytes]
  exact ho

/-- The original deterministic Rust attempt as extracted by Aeneas.
There is no random-tape hypothesis here and no regularity premise. -/
theorem sample_attempt_status (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (domain : Std.Array Std.U8 8#usize)
    (hedged : Std.Array Std.U8 40#usize)
    (hhe : bytesOf hedged.val = (a.input k.mathKey.t domain).hedged X)
    (counter : Std.U64) (s : State n) (L : ℕ) (hL : saltLen + directStreamLen k.mathKey.t.n ≤ L) :
    let I := a.input k.mathKey.t domain
    let z := attemptStreamPrefix X I counter.val L
    let run := signing.sample_attempt k.runtimeKey (representative k.runtimeKey a) hedged counter s.val
    SignLoop.HashTerminates k.mathKey.t.n (X (z.take saltLen ++ I.mu X)) →
    (z ∉ overflow k X I → CorrectReturn n k.mathKey.t.logn (expected k X I z) run) ∧
    (z ∈ overflow k X I → run = fail .integerOverflow) := by
  intro I z run ht
  have hb := s.property
  have hlen : z.length = L := SignLoop.prefixBytes_length _ _
  obtain ⟨⟨r, salt⟩, hsrc, hsl, hsalt, hstream⟩ := exists_ok_of_spec
    (DirectOutput.pseudorandom_stream_spec X hX hedged counter s.val.salt)
  change Spec.DirectSigner.bytesOf hedged.val = I.hedged X at hhe
  rw [hhe, hb.1] at hsalt hstream
  have hpre : Spec.DirectSigner.bytesOf salt.val = z.take saltLen := by
    rw [hsalt, show z = attemptStreamPrefix X I counter.val L from rfl, attemptStreamPrefix,
      DirectOutput.prefixBytes_take, Nat.min_eq_left (by omega)]
    rfl
  have hr : streamDelivers r (z.drop saltLen) := by
    unfold z attemptStreamPrefix
    rw [DirectOutput.prefixBytes_drop]
    exact Spec.DirectSigner.streams_streamDelivers hstream _
  exact source_status k X hX hc a domain s z (by omega) ht _ r salt hsrc
    (hsl.trans hb.1) hpre hr

/-- The error event is the same for every well-sized saved state. -/
theorem rawTrial_overflow_iff (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (domain : Std.Array Std.U8 8#usize)
    (ht : QueryHash.Terminates k.mathKey X (message X k domain a))
    (s : State n) (z : List ℕ) (hz : z ∈ (tapes k 0).support)
    (reader : shake.Shake256Reader) (hr : streamDelivers reader z) :
    rawTrial k a s reader = fail .integerOverflow ↔ z ∈ overflow k X (a.input k.mathKey.t domain) := by
  have hb := s.property
  have hl := (StreamWalk.streamDist_support_length _ _ hz).1
  change z.length = saltLen + directStreamLen k.mathKey.t.n + 0 at hl
  obtain ⟨r, salt, he, hlen, hsalt, htail⟩ := streamDelivers_read hr s.val.salt
    (by rw [hb.1]; unfold saltLen at hl; omega)
  rw [show s.val.salt.length = saltLen from hb.1] at hsalt htail
  obtain ⟨hok, hf⟩ := source_status k X hX hc a domain s z (by omega)
    (ht _ (salt_supported k hz)) _ r salt he (hlen.trans hb.1) hsalt htail
  refine ⟨fun herr => ?_, hf⟩
  by_contra hg
  obtain ⟨v, hv, _⟩ := hok hg
  change rawTrial k a s reader = ok v at hv
  simp [herr] at hv

theorem rawTrial_overflow_exceptional (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (domain : Std.Array Std.U8 8#usize)
    (ht : QueryHash.Terminates k.mathKey X (message X k domain a))
    (s : State n) (z : List ℕ) (hz : z ∈ (tapes k 0).support)
    (reader : shake.Shake256Reader) (hr : streamDelivers reader z)
    (hfail : rawTrial k a s reader = fail .integerOverflow) :
    z ∈ exceptional k X (a.input k.mathKey.t domain) :=
  overflow_subset_exceptional _ _ _
    ((rawTrial_overflow_iff k X hX hc a domain ht s z hz reader hr).mp hfail)

/-- On supported tapes there are no independent sources of error. In
particular the projection used for the public observation cannot silently
mask a second event on which the attempt returned a different value. -/
theorem rawTrial_error_iff (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (domain : Std.Array Std.U8 8#usize)
    (ht : QueryHash.Terminates k.mathKey X (message X k domain a))
    (s : State n) (z : List ℕ) (hz : z ∈ (tapes k 0).support)
    (reader : shake.Shake256Reader) (hr : streamDelivers reader z) :
    ¬ CorrectReturn n k.mathKey.t.logn (expected k X (a.input k.mathKey.t domain) z)
      (rawTrial k a s reader) ↔ rawTrial k a s reader = fail .integerOverflow := by
  constructor
  · intro h
    rcases rawTrial_status k X hX hc a domain ht z hz reader hr with hok | hf
    · exact (h (hok s)).elim
    · exact hf s
  · rintro hf ⟨v, hv, _⟩
    simp [hf] at hv

/-- Upper bound on the mathematical checked-error set, with neither a
reader hypothesis nor a hash termination assumption. -/
theorem overflow_le (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (I : SignLoop.SignInput) :
    prob (tapes k 0) (overflow k X I) ≤ (2 : ℝ)^(-Math.ReconstructionError.exponent n) := by
  have hS := k.mathKey.setup
  rw [k.tables] at hS
  refine (TargetCoset.a6_prob_mono _ (overflow_subset_exceptional k X I)).trans ?_
  exact Math.ReconstructionError.attempt_limit_of_comparison (selected_code_comparison k) hS
    (attemptTargetUnbounded X k.mathKey.t I) (FullRetry.valid_context k.mathKey X (I.mu X))

/-- Exact error probability for the translated fresh-byte experiment.
The mathematical set accounts simultaneously for all possible private
states, including those that may be retained after previous attempts. -/
theorem rawTrial_uniform_overflow (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (domain : Std.Array Std.U8 8#usize)
    (ht : QueryHash.Terminates k.mathKey X (message X k domain a))
    (read : List ℕ → shake.Shake256Reader) (hr : Delivers k 0 read) :
    let I := a.input k.mathKey.t domain
    prob (tapes k 0) {z | ∃ s : State n, rawTrial k a s (read z) = fail .integerOverflow} =
      prob (tapes k 0) (overflow k X I) ∧
    prob (tapes k 0) (overflow k X I) ≤ (2 : ℝ)^(-Math.ReconstructionError.exponent n) := by
  intro I
  refine ⟨?_, overflow_le k X I⟩
  apply FullRegular.prob_congr_support
  intro z hz
  constructor
  · rintro ⟨s, hf⟩
    exact (rawTrial_overflow_iff k X hX hc a domain ht s z hz _ (hr z hz)).mp hf
  · intro h
    exact ⟨start n k.mathKey.setup.key.deg,
      (rawTrial_overflow_iff k X hX hc a domain ht _ z hz _ (hr z hz)).mpr h⟩

theorem rawTrial_uniform_error (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (domain : Std.Array Std.U8 8#usize)
    (ht : QueryHash.Terminates k.mathKey X (message X k domain a))
    (read : List ℕ → shake.Shake256Reader) (hr : Delivers k 0 read) :
    prob (tapes k 0) {z | ¬ ∀ s : State n, CorrectReturn n k.mathKey.t.logn
      (expected k X (a.input k.mathKey.t domain) z) (rawTrial k a s (read z))} ≤
      (2 : ℝ)^(-Math.ReconstructionError.exponent n) := by
  obtain ⟨he, hle⟩ := rawTrial_uniform_overflow k X hX hc a domain ht read hr
  refine le_trans (le_of_eq ?_) (he.trans_le hle)
  apply FullRegular.prob_congr_support
  intro z hz
  simp only [Set.mem_ofPred_eq, not_forall]
  exact exists_congr fun s => rawTrial_error_iff k X hX hc a domain ht s z hz _ (hr z hz)

open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Math.GateEvents (signTargetOf)

/-- Condition on the salt and hash without assuming a hash distribution.
At any such target the extracted candidate has exactly the mathematical
checked-error probability for the selected sampler. -/
theorem candidate_overflow
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : Spec.DirectSigner.KeyView key t)
    (hraw : FalconQ64.Refine.RawFG key t) {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (b : signing.AttemptBuffers) (hb : BufOK t.n b) (salt : List ℕ) (c : Fin n → Fin 12289)
    (hst : (⟨salt, ivals b.target, ivals b.cf, ivals b.ncf⟩ : SignTarget) = signTargetOf t salt c)
    (read : List ℕ → shake.Shake256Reader)
    (hsrc : ∀ z ∈ (streamDist (directStreamLen t.n)).support, streamDelivers (read z) z) :
    let μ := streamDist (directStreamLen t.n)
    let outside := {z | ¬ streamFits directCodeTables t (signTargetOf t salt c) z}
    prob μ {z | signing.sample_candidate key b (read z) = fail .integerOverflow} =
      prob μ outside ∧
    prob μ outside ≤ (2 : ℝ)^(-Math.ReconstructionError.exponent n) := by
  constructor
  · apply FullRegular.prob_congr_support
    intro z hz
    have hl := (StreamWalk.streamDist_support_length _ _ hz).1
    obtain ⟨hok, hf⟩ := ReconstructionStream.candidate_tape_status
      key t hv hraw hS b hb salt c hst (read z) z (hsrc z hz) hl.ge
    refine ⟨fun h hv => ?_, hf⟩
    obtain ⟨_, _, _, _, hr, _⟩ := hok hv
    change signing.sample_candidate key b (read z) = fail .integerOverflow at h
    simp [h] at hr
  · have hle := Math.ReconstructionError.stream_limit active hS salt c
    rw [active_bytes, active_regular] at hle
    refine (TargetCoset.a6_prob_mono _ ?_).trans hle
    intro z hz hreg
    obtain ⟨_, hc, hnc⟩ := GateEvents.signTargetOf_spec hS salt c
    exact hz (ReconstructionStream.streamFits_of_regular _ _ _ _
      (by rw [hc, List.length_ofFn, CandidateDist.tn_eq hS])
      (by rw [hnc, List.length_ofFn, CandidateDist.tn_eq hS]) hreg)

end FalconQ64.Refine.ReconstructionError
