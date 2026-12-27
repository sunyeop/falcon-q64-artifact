/-
A response defined just from the extracted preparation and signing
entry points and the number of continuations of the extracted loop body.
The outer option distinguishes an evaluation without a witness of
completion from an actual returned failure.
-/
import FalconQ64.Refine.CheckedTranscript
import FalconQ64.Math.CheckedExecution

set_option autoImplicit false

namespace FalconQ64.Refine.CheckedOutput

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk ShakeRefines prepXof saltLen)
open FalconQ64.Spec.WalkSampler (directStreamLen)
open FalconQ64.Math.CheckedCalls
open RustForgery (EncodedKey PreparedKey preparedKey preparedKey_spec)
open RustQueries (Reply)

/-- The initial buffers are fixed to measure the retry count. Refinement
proves the same count for all permitted initial contents. -/
def Operational (raw : Slice Std.U8) (a : Request) (p : Reply) : Prop :=
  ∃ v key mu he r,
    preparation.prepare_key_q64 raw = ok (some v) ∧
    signing.SigningKey.from_prepared v.slice = ok (some key) ∧
    FullRust.hashRequest key a.raw = ok mu ∧ hedge key a mu = ok he ∧
    DirectOutput.RetryCount key mu he DirectOutput.bufferViews
      (FullRust.initialBuffers (2 ^ key.logn.val)) 0#u64 p.2 ∧
    signing.sign_prepared v.slice a.ctx a.msg a.seed = ok r ∧
    r.map (fun b => Spec.DirectSigner.bytesOf b.val) = p.1

theorem Operational.unique {raw : Slice Std.U8} {a : Request} {p p' : Reply}
    (h : Operational raw a p) (h' : Operational raw a p') : p = p' := by
  obtain ⟨v, key, mu, he, r, hv, hk, hm, hh, hc, hr, hb⟩ := h
  obtain ⟨v', key', mu', he', r', hv', hk', hm', hh', hc', hr', hb'⟩ := h'
  have ev := Option.some.inj (Result.ok_injective (hv.symm.trans hv'))
  subst v'
  have ek := Option.some.inj (Result.ok_injective (hk.symm.trans hk'))
  subst key'
  have em := Result.ok_injective (hm.symm.trans hm')
  subst mu'
  have eh := Result.ok_injective (hh.symm.trans hh')
  subst he'
  have er := Result.ok_injective (hr.symm.trans hr')
  subst r'
  exact Prod.ext (hb.symm.trans hb') (hc.unique hc')

/-- The inner option distinguishes a signature and a returned failure. -/
noncomputable def execute (raw : Slice Std.U8) (a : Request) : Option Reply := by
  classical
  exact if h : ∃ p, Operational raw a p then some h.choose else none

theorem execute_eq_some {raw : Slice Std.U8} {a : Request} {p : Reply} :
    execute raw a = some p ↔ Operational raw a p := by
  classical
  unfold execute
  constructor
  · intro he
    split at he
    · rename_i h
      cases Option.some.inj he
      exact h.choose_spec
    · contradiction
  · intro h
    have hw : ∃ p, Operational raw a p := ⟨_, h⟩
    rw [dite_eq_left hw, hw.choose_spec.unique h]

theorem operational_of_measured {n : ℕ} (key : PreparedKey n) (a : Request) (p : Reply)
    (raw : Slice Std.U8) (v : alloc.vec.Vec Std.U8) (r : Option (alloc.vec.Vec Std.U8))
    (hv : preparation.prepare_key_q64 raw = ok (some v))
    (hk : signing.SigningKey.from_prepared v.slice = ok (some key.runtimeKey))
    (hm : Measured key a p.2)
    (hr : signing.sign_prepared v.slice a.ctx a.msg a.seed = ok r)
    (hb : r.map (fun b => Spec.DirectSigner.bytesOf b.val) = p.1) : Operational raw a p := by
  obtain ⟨mu, he, hmu, hhe, hc⟩ := hm
  refine ⟨v, key.runtimeKey, mu, he, r, hv, hk, hmu, hhe, ?_, hr, hb⟩
  rw [key.view.1]
  have hn := DirectOutput.inRange_n _ key.mathKey.setup.guarantee.in_range
  exact hc _ (FullRust.initial_lengths _ hn)

/-- Given the actual preparation and parsing outputs, a run implies a
unique operational result with its own retry count. -/
theorem execute_of_run {n : ℕ} (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hclear : ClearOk)
    (raw : Slice Std.U8) (v : alloc.vec.Vec Std.U8)
    (hv : preparation.prepare_key_q64 raw = ok (some v))
    (hk : signing.SigningKey.from_prepared v.slice = ok (some key.runtimeKey))
    (a : Request) {L m : ℕ} {o : Output.CandidateOutcome}
    (h : Run X key.mathKey.t (a.input key.mathKey.t) L m o) :
    execute raw a = some (returned m o, m) := by
  obtain ⟨r, hr, hb⟩ := sign_of_run key X hX hclear a h
  apply execute_eq_some.mpr
  exact operational_of_measured key a _ raw v r hv hk (Run.measured key X hX hclear a h)
    ((SignEntry.sign_prepared_eq _ _ _ _ _ hk).trans hr) hb

/-- A call on a valid encoded key requires hash termination and regular
reconstruction only through the reached attempts. -/
theorem execute_of_reached {n : ℕ} (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hclear : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : EncodedKey n X) (a : Request) (L : ℕ) :
    let t := (preparedKey hP input).mathKey.t
    saltLen + directStreamLen t.n ≤ L →
    Reached X t (a.input t) L →
    execute input.raw a = some (reply (outcomes X t (a.input t) L)) := by
  intro t hl h
  obtain ⟨v, hv, _, hf, _⟩ := preparedKey_spec hP input
  have hn := DirectOutput.inRange_n t (preparedKey hP input).mathKey.setup.guarantee.in_range
  have hr := run_of_reached X t hn (a.input t) L hl h
  exact execute_of_run (preparedKey hP input) X hX hclear input.raw v hv (hf v.slice rfl) a hr

/-- Every disclosed pair is also the unique result of the independently
defined execution on the public request selected at that prefix. -/
theorem PublicReplies.execute_at {n : ℕ} {X : List ℕ → ℕ → ℕ} {key : PreparedKey n}
    {adv : List Reply → Request} {L : ℕ} {v : alloc.vec.Vec Std.U8} {ys : List Reply}
    (h : PublicReplies X key adv L v ys) (raw : Slice Std.U8)
    (hv : preparation.prepare_key_q64 raw = ok (some v))
    (pre : List Reply) (p : Reply) (post : List Reply) (hy : ys = pre ++ p :: post) :
    execute raw (adv pre) = some p := by
  obtain ⟨_, hm, _, r, hr, hb⟩ := h.2 pre p post hy
  exact execute_eq_some.mpr (operational_of_measured key _ _ _ _ r hv h.1 hm hr hb)

end FalconQ64.Refine.CheckedOutput
