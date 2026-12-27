/-
A mathematical call over a finite prefix for each u64 attempt label.
The checked arithmetic error is distinguished from a reported signing
failure. Hash termination is required only through the reached attempts.
-/
import FalconQ64.Refine.CheckedSupport
import FalconQ64.Refine.ReconstructionError
import FalconQ64.Refine.WithSourceMeasured

set_option autoImplicit false

namespace FalconQ64.Refine.CheckedExact

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.DirectSigner (directCodeTables attemptStreamPrefix saltLen
  streamDelivers streamDelivers_read XofStreams ClearOk)
open FalconQ64.Math.CheckedCalls
open RustForgery (PreparedKey attemptTargetUnbounded)
open RustQueries (Reply)
open CheckedOutput (Request need)
open WithSource (Source StepAt FaultStep)
open FullRust (State expected representative CorrectReturn)

variable {n : ℕ}
open scoped Classical

abbrev Tapes := ℕ → List ℕ

def labels (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (I : SignLoop.SignInput) : Tapes :=
  fun i => attemptStreamPrefix X I i (need t)

/-- Exactly the mathematical reduction that can raise integerOverflow.
The larger regularity exception is not used in this specification. -/
def fault (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (I : SignLoop.SignInput)
    (z : List ℕ) : Prop :=
  ∃ st, attemptTargetUnbounded X t I (z.take saltLen) = some st ∧
    ¬ ReconstructionStream.streamFits directCodeTables t st (z.drop saltLen)

/-- For locating the first stop, both kinds of failure are terminal. -/
noncomputable def trial (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : SignLoop.SignInput) (zs : Tapes) (i : ℕ) : CandidateOutcome :=
  if fault X t I (zs i) then .arithmeticFailure
  else ProfileCandidate.attemptOut directCodeTables t (attemptTargetUnbounded X t I) (zs i)

noncomputable def count (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : SignLoop.SignInput) (zs : Tapes) : ℕ :=
  firstStop (trial X t I zs)

/-- Distinguish failure of the arithmetic evaluation (outer none) from
a completed call returning no signature (inner none). -/
noncomputable def response (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : SignLoop.SignInput) (zs : Tapes) : Option Reply :=
  if fault X t I (zs (count X t I zs)) then none else some (reply (trial X t I zs))

def Hashes (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : SignLoop.SignInput) (zs : Tapes) : Prop :=
  ∀ i ≤ count X t I zs,
    SignLoop.HashTerminates t.n (X ((zs i).take saltLen ++ I.mu X))

theorem count_lt (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : SignLoop.SignInput) (zs : Tapes) : count X t I zs < 2^64 :=
  Nat.lt_of_succ_le (firstStop_spec _).1

theorem response_none (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : SignLoop.SignInput) (zs : Tapes) :
    response X t I zs = none ↔ fault X t I (zs (count X t I zs)) := by
  unfold response
  split <;> simp_all

/-- Per-attempt implementation contract. Each of the two sources below
is proved to satisfy it from the external reader model. -/
def Evaluates (src : Source) (k : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (a : Request) (zs : Tapes) : Prop :=
  let I := a.input k.mathKey.t
  ∀ (he : Std.Array Std.U8 40#usize), Spec.DirectSigner.bytesOf he.val = I.hedged X →
    ∀ i ≤ count X k.mathKey.t I zs, ∀ u : Std.U64, u.val = i → ∀ s : State n,
      let v := WithSource.sample_attempt src k.runtimeKey (representative k.runtimeKey a.raw)
        he u s.val
      (¬ fault X k.mathKey.t I (zs i) →
        CorrectReturn n k.mathKey.t.logn (expected k X I (zs i)) v) ∧
      (fault X k.mathKey.t I (zs i) → v = fail .integerOverflow)

variable {src : Source} {k : PreparedKey n} {X : List ℕ → ℕ → ℕ} {a : Request} {zs : Tapes}

private theorem Evaluates.branches (e : Evaluates src k X a zs) (hX : XofStreams X)
    (mu : Std.Array Std.U8 64#usize) (he : Std.Array Std.U8 40#usize)
    (hm : Spec.DirectSigner.bytesOf mu.val = (a.input k.mathKey.t).mu X)
    (hh : Spec.DirectSigner.bytesOf he.val = (a.input k.mathKey.t).hedged X)
    (i : ℕ) (hi : i ≤ count X k.mathKey.t (a.input k.mathKey.t) zs) :
    let I := a.input k.mathKey.t
    (¬ fault X k.mathKey.t I (zs i) →
      StepAt src k.runtimeKey k.mathKey.t mu he i (trial X k.mathKey.t I zs i)) ∧
    (fault X k.mathKey.t I (zs i) → FaultStep src k.runtimeKey k.mathKey.t mu he i) := by
  intro I
  have em : mu = representative k.runtimeKey a.raw := by
    apply Aeneas.Std.Array.ext
    exact FullRust.Public.bytes_injective _ _ (hm.trans
      (FullRust.hashRequest_spec X hX _ _ k.view a.raw SignEntry.domain).2.symm)
  have hn := Math.CandidateDist.tn_eq k.mathKey.setup
  rw [em]
  constructor
  · intro h u hu b hb
    rw [hn] at hb
    rw [trial, ite_eq_right h, hn]
    exact (e he hh i hi u hu ⟨b, hb⟩).1 h
  · intro h u hu b hb
    rw [hn] at hb
    exact (e he hh i hi u hu ⟨b, hb⟩).2 h

/-- One proof for all suppliers. The emitted error is an actual Aeneas
failure at sign_prepared, with an operational count of prior retries. -/
theorem Evaluates.result (e : Evaluates src k X a zs) (hX : XofStreams X)
    (raw : Slice Std.U8) (v : alloc.vec.Vec Std.U8)
    (hv : preparation.prepare_key_q64 raw = ok (some v))
    (hk : signing.SigningKey.from_prepared v.slice = ok (some k.runtimeKey)) :
    let t := k.mathKey.t
    let I := a.input t
    WithSource.execute src raw a = response X t I zs ∧
    (response X t I zs = none → WithSource.FaultAt src raw a (count X t I zs)) := by
  intro t I
  let m := count X t I zs
  have hbound : m < 2^64 := count_lt _ _ _ _
  obtain ⟨hbm, hstop, hprev⟩ := firstStop_spec (trial X t I zs)
  have earlier (i : ℕ) (hi : i < m) : ¬ fault X t I (zs i) := by
    intro hf
    have hr := hprev i hi
    rw [trial, ite_eq_left hf] at hr
    cases hr
  by_cases hf : fault X t I (zs m)
  · have path : WithSource.FailedPath src k X a m := by
      refine ⟨hbound, ?_⟩
      intro mu he hm hh
      refine ⟨?_, (e.branches hX mu he hm hh m le_rfl).2 hf⟩
      intro i hi
      rw [← hprev i hi]
      exact (e.branches hX mu he hm hh i hi.le).1 (earlier i hi)
    have fact := path.fault hX v hv hk
    exact ⟨fact.noreply.trans ((response_none X t I zs).mpr hf).symm, fun _ => fact⟩
  · have path : WithSource.Path src k X a m (trial X t I zs m) := by
      refine ⟨hbm, hstop, ?_⟩
      intro mu he hm hh i hi
      by_cases hi' : i < m
      · rw [ite_eq_left hi', ← hprev i hi']
        exact (e.branches hX mu he hm hh i hi).1 (earlier i hi')
      · rw [ite_eq_right hi', show i = m by omega]
        exact (e.branches hX mu he hm hh m le_rfl).1 hf
    have hne : response X t I zs ≠ none := mt (response_none X t I zs).mp hf
    refine ⟨?_, fun h => (hne h).elim⟩
    rw [response, ite_eq_right hf]
    exact path.execute_eq hX raw v hv hk

/-- The unmodified deterministic stream. Only termination of the reached
salted hashes is needed. In particular, no PRF or regularity premise
enters this pointwise identity. -/
theorem original (key : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) :
    let t := key.mathKey.t
    let I := a.input t
    Hashes X t I (labels X t I) →
      Evaluates signing.pseudorandom_stream key X a (labels X t I) := by
  intro t I hh he hhe i hi u hu s
  have h := ReconstructionError.sample_attempt_status key X hX hc a.raw SignEntry.domain
    he hhe u s (need t) le_rfl
  dsimp only at h
  rw [hu] at h
  exact h (hh i hi)

/-- A row of readers delivering exactly the reached finite tapes.
Unreached entries of this row are unrestricted. -/
theorem supplied (key : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (read : List ℕ → shake.Shake256Reader)
    (row : List (List ℕ)) (zs : Tapes) :
    let t := key.mathKey.t
    let I := a.input t
    Hashes X t I zs →
    (∀ i ≤ count X t I zs, row[i]? = some (zs i) ∧
      need t ≤ (zs i).length ∧ streamDelivers (read (zs i)) (zs i)) →
    Evaluates (WithSource.fromRow read row) key X a zs := by
  intro t I hh hr he _ i hi u hu s
  obtain ⟨heq, hl, hd⟩ := hr i hi
  obtain ⟨r, salt, he', hlen, hsalt, htail⟩ := streamDelivers_read hd s.val.salt
    (s.property.1.le.trans ((show 40 ≤ need t from Nat.le_add_right _ _).trans hl))
  rw [show s.val.salt.length = saltLen from s.property.1] at hsalt htail
  have hb := ReconstructionError.source_status key X hX hc a.raw SignEntry.domain s
    (zs i) hl (hh i hi) _ r salt he' (hlen.trans s.property.1) hsalt htail
  dsimp only
  rw [WithSource.sample_attempt_eq, WithSource.fromRow_at read row he u s.val.salt
    (zs i) (by rw [hu]; exact heq)]
  exact hb

end FalconQ64.Refine.CheckedExact
