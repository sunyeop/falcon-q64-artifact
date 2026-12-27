/-
The full paper's one-attempt experiment, specialized to the selected
Charon/Aeneas extraction. We supply the independent attempt stream at
the output of the pseudorandom stream initializer. HashToPoint still
uses the modelled SHAKE function at the actual salt and representative.
-/
import FalconQ64.Refine.RustExecution
import FalconQ64.Refine.ActiveSampler
import FalconQ64.Refine.WalkComparison
import FalconQ64.Math.FullTransferRegular
import FalconQ64.Math.FullRetry

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.DirectSigner (saltLen saltAtt streamDelivers directCodeTables XofStreams ClearOk
  signTargetAt attemptTarget)
open FalconQ64.Spec.WalkSampler (directStreamLen directStreamAttempt directStreamRegular distQd)
open FalconQ64.Math FalconQ64.Refine.RustForgery
open DirectOutput (BufOK)

variable {n : ℕ}

theorem sampler_comparison (k : ForgeryBound.ReturnedKey n) :
    FullRetry.SamplerComparison k (distQd k.S k.t) :=
  WalkComparison.selectedComparison k

/-- Instantiate the path bound with the distribution of the feature
compiled for this target and the tables read by the translated code. -/
theorem selected_code_comparison (k : PreparedKey n) :
    FullRegular.PathComparison active n directCodeTables k.mathKey.t := by
  rw [← k.tables]
  exact sampler_comparison k.mathKey

/-- The probability space for a fresh observation. The first 40 bytes
are the actual salt. The rest is read by the selected sampler. -/
noncomputable def tapes (k : PreparedKey n) (extra : ℕ) : PMF (List ℕ) :=
  streamDist (saltLen + directStreamLen k.mathKey.t.n + extra)

/-- A supply of readers for uniform tapes. The delivery condition
constrains only supported tapes and reads contained within each tape. -/
def Delivers (k : PreparedKey n) (extra : ℕ) (read : List ℕ → shake.Shake256Reader) : Prop :=
  ∀ z ∈ (tapes k extra).support, streamDelivers (read z) z

/-- Observable law obtained by running the translated attempt continuation
on the fresh reader. It calls the generated hash, NTT, center, candidate,
and clearing operations. An evaluation error counts as failure. -/
noncomputable def rustAttempt (k : PreparedKey n) (extra : ℕ)
    (mu : Std.Array Std.U8 64#usize) (b : signing.AttemptBuffers)
    (read : List ℕ → shake.Shake256Reader) : PMF CandidateOutcome :=
  (tapes k extra).map fun z =>
    observeAttempt k.runtimeKey k.mathKey.t.logn mu b (read z)

theorem salt_supported (k : PreparedKey n) {r : ℕ} {z : List ℕ} (hz : z ∈ (tapes k r).support) :
    z.take saltLen ∈ (streamDist saltLen).support := by
  rw [tapes, Nat.add_assoc, DirectCandidate.streamDist_add, PMF.support_bind] at hz
  obtain ⟨u, hu, hz⟩ := Set.mem_iUnion₂.mp hz
  rw [PMF.support_map] at hz
  obtain ⟨v, _, rfl⟩ := hz
  rw [List.take_left' (StreamWalk.streamDist_support_length _ _ hu).1]
  exact hu

/-- One finite hash witness for the current tape, without choosing a
global upper bound on the number of hash blocks. -/
theorem regular_witness (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (I : SignLoop.SignInput)
    (z : List ℕ) (hlen : saltLen + directStreamLen k.mathKey.t.n ≤ z.length)
    (ht : SignLoop.HashTerminates k.mathKey.t.n (X (z.take saltLen ++ I.mu X)))
    (hg : ¬ FullRegular.AttemptIrregular active directCodeTables k.mathKey.t
      (attemptTargetUnbounded X k.mathKey.t I) z) :
    ∃ K st rest,
      attemptTarget X k.mathKey.t K I (z.take saltLen) = some st ∧
      directStreamAttempt directCodeTables k.mathKey.t st (z.drop saltLen) =
        .done (FullRegular.attemptOut active directCodeTables k.mathKey.t
          (attemptTargetUnbounded X k.mathKey.t I) z) rest ∧
      directStreamRegular directCodeTables k.mathKey.t st (z.drop saltLen) := by
  let t := k.mathKey.t
  obtain ⟨K, c, hc⟩ := ht
  change SignLoop.hashToPoint t.n K (X (z.take saltLen ++ I.mu X)) = some c at hc
  let st := signTargetAt t (z.take saltLen) c
  have hst : attemptTargetUnbounded X t I (z.take saltLen) = some st := by
    simp only [attemptTargetUnbounded, SignLoop.hashToPointUnbounded_eq_of_some hc,
      Option.map_some, st]
  have hK : attemptTarget X t K I (z.take saltLen) = some st := by
    simp only [attemptTarget, hc, Option.map_some, st]
  have hreg : directStreamRegular directCodeTables t st (z.drop saltLen) := by
    by_contra h
    exact hg ⟨st, hst, h⟩
  let u := (z.drop saltLen).take (directStreamLen t.n)
  let rest := (z.drop saltLen).drop (directStreamLen t.n)
  have hu : u.length = directStreamLen t.n := by
    change saltLen + directStreamLen t.n ≤ z.length at hlen
    simp only [u, List.length_take, List.length_drop]
    omega
  have hn : t.n = 512 ∨ t.n = 1024 := by
    change k.mathKey.t.n = 512 ∨ k.mathKey.t.n = 1024
    rw [CandidateDist.tn_eq k.mathKey.setup]
    exact k.mathKey.setup.key.deg
  have hd := ProfileCandidate.directStreamAttempt_eval directCodeTables t hn st u rest hu
  rw [show u ++ rest = z.drop saltLen from List.take_append_drop _ _] at hd
  refine ⟨K, st, rest, hK, ?_, hreg⟩
  change directStreamAttempt directCodeTables t st (z.drop saltLen) =
    .done (CandidateStream.attemptOut (directStreamAttempt directCodeTables t)
      (attemptTargetUnbounded X t I) z) rest
  simp only [CandidateStream.attemptOut, hst, hd, DirectCandidate.attemptOutcome]

/-- Pointwise execution, before any probability argument. A finite
hash witness is chosen separately for each tape. The tail after the
sampler may have any length, including zero. -/
theorem attempt_agrees (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hclear : ClearOk) (I : SignLoop.SignInput) (ht : QueryHash.Terminates k.mathKey X (I.mu X))
    (mu : Std.Array Std.U8 64#usize) (hmu : bytesOf mu.val = I.mu X)
    (b : signing.AttemptBuffers) (hb : BufOK k.mathKey.t.n b)
    (r : ℕ) (z : List ℕ) (hz : z ∈ (tapes k r).support)
    (reader : shake.Shake256Reader) (hr : streamDelivers reader z)
    (hg : ¬ FullRegular.AttemptIrregular active directCodeTables k.mathKey.t
      (attemptTargetUnbounded X k.mathKey.t I) z) :
    observeAttempt k.runtimeKey k.mathKey.t.logn mu b reader =
      FullRegular.attemptOut active directCodeTables k.mathKey.t
        (attemptTargetUnbounded X k.mathKey.t I) z := by
  have hl := (StreamWalk.streamDist_support_length _ _ hz).1
  change z.length = saltLen + directStreamLen k.mathKey.t.n + r at hl
  obtain ⟨K, st, rest, hK, hd, hreg⟩ :=
    regular_witness k X I z (by omega) (ht _ (salt_supported k hz)) hg
  exact observeAttempt_eq k X hX hclear I mu hmu b hb K z (by omega) reader hr st hK _ rest hd hreg

/-- One translated attempt and the corresponding mathematical specification
are coupled using exactly the same uniform tape. -/
theorem rustAttempt_tv (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hclear : ClearOk) (I : SignLoop.SignInput) (ht : QueryHash.Terminates k.mathKey X (I.mu X))
    (mu : Std.Array Std.U8 64#usize) (hmu : bytesOf mu.val = I.mu X)
    (b : signing.AttemptBuffers) (hb : BufOK k.mathKey.t.n b)
    (r : ℕ) (read : List ℕ → shake.Shake256Reader) (hr : Delivers k r read) :
    tvPMF (rustAttempt k r mu b read)
      (saltAtt (FullRetry.attempt k.mathKey (distQd k.mathKey.S k.mathKey.t))
        (QueryHash.context k.mathKey X (I.mu X))) ≤ (2 : ℝ)^(-(1783 : ℝ)) := by
  have hS := k.mathKey.setup
  let ctx := attemptTargetUnbounded X k.mathKey.t I
  change tvPMF (rustAttempt k r mu b read)
    (saltAtt (FullRegular.attQd active k.mathKey.S k.mathKey.t) ctx) ≤ _
  rw [k.tables] at hS ⊢
  refine (selected_code_comparison k).attempt_tv_of_agrees hS ctx r ?_
    (fun z => observeAttempt k.runtimeKey k.mathKey.t.logn mu b (read z)) ?_
  · exact FullRetry.valid_context k.mathKey X (I.mu X)
  · intro z hz hg
    exact attempt_agrees k X hX hclear I ht mu hmu b hb r z hz (read z) (hr z hz) hg

/-- Proposition 3 instantiated on the generated attempt in the fresh-stream
model, with the 64-bit counter check and arithmetic failures included. -/
theorem rust_signing_success (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hclear : ClearOk) (I : SignLoop.SignInput) (ht : QueryHash.Terminates k.mathKey X (I.mu X))
    (hp : FullRetry.OneQueryBound k.mathKey (distQd k.mathKey.S k.mathKey.t) X (I.mu X))
    (mu : Std.Array Std.U8 64#usize) (hmu : bytesOf mu.val = I.mu X)
    (b : signing.AttemptBuffers) (hb : BufOK k.mathKey.t.n b)
    (r : ℕ) (read : List ℕ → shake.Shake256Reader) (hr : Delivers k r read) :
    FullRetry.SigningSuccess n
      (saltAtt (IntegerReference.attInt k.mathKey.S k.mathKey.t k.mathKey.f k.mathKey.g
        k.mathKey.F k.mathKey.G) (QueryHash.context k.mathKey X (I.mu X)))
      (rustAttempt k r mu b read) :=
  FullRetry.signing_success_of_tv k.mathKey _ (sampler_comparison k.mathKey) X _ ht hp _
    (rustAttempt_tv k X hX hclear I ht mu hmu b hb r read hr)

end FalconQ64.Refine.FullRust
