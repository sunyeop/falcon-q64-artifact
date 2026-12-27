/-
A public execution uses raw key preparation, key parsing, the public
input hash and hedge, operational retry counting, and sign_prepared.
Both the deterministic implementation and the independent sampler
experiment are instances of this definition.
-/
import FalconQ64.Refine.CheckedExecution
import FalconQ64.Refine.WithSourceLoop

set_option autoImplicit false

namespace FalconQ64.Refine.WithSource

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (XofStreams callResults callOut)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math.CheckedCalls
open RustForgery (PreparedKey)
open RustQueries (Reply)
open CheckedOutput (Request hedge hedge_spec allocated)

/-- The initial buffers are fixed to measure the retry count. Refinement
proves the same count for all permitted initial contents. -/
def Operational (src : Source) (raw : Slice Std.U8) (a : Request) (p : Reply) : Prop :=
  ∃ v key mu he r,
    preparation.prepare_key_q64 raw = ok (some v) ∧
    signing.SigningKey.from_prepared v.slice = ok (some key) ∧
    FullRust.hashRequest key a.raw = ok mu ∧ hedge key a mu = ok he ∧
    RetryCount src key mu he DirectOutput.bufferViews
      (FullRust.initialBuffers (2 ^ key.logn.val)) 0#u64 p.2 ∧
    sign_prepared src v.slice a.ctx a.msg a.seed = ok r ∧
    r.map (fun b => Spec.DirectSigner.bytesOf b.val) = p.1

theorem Operational.unique {src : Source} {raw : Slice Std.U8} {a : Request} {p p' : Reply}
    (h : Operational src raw a p) (h' : Operational src raw a p') : p = p' := by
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
noncomputable def execute (src : Source) (raw : Slice Std.U8) (a : Request) : Option Reply := by
  classical
  exact if h : ∃ p, Operational src raw a p then some h.choose else none

theorem execute_eq_some {src : Source} {raw : Slice Std.U8} {a : Request} {p : Reply} :
    execute src raw a = some p ↔ Operational src raw a p := by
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
    have hw : ∃ p, Operational src raw a p := ⟨_, h⟩
    rw [dite_eq_left hw, hw.choose_spec.unique h]

theorem operational_original (raw : Slice Std.U8) (a : Request) (p : Reply) :
    Operational signing.pseudorandom_stream raw a p ↔ CheckedOutput.Operational raw a p := by
  simp only [Operational, CheckedOutput.Operational, retryCount_original, sign_prepared_original]

/-- The original deterministic implementation includes the same retry
observation, even on inputs without an execution witness. -/
theorem execute_original (raw : Slice Std.U8) (a : Request) :
    execute signing.pseudorandom_stream raw a = CheckedOutput.execute raw a := by
  have he : ∀ p, execute signing.pseudorandom_stream raw a = some p ↔
      CheckedOutput.execute raw a = some p :=
    fun p => execute_eq_some.trans ((operational_original raw a p).trans
      CheckedOutput.execute_eq_some.symm)
  cases h : execute signing.pseudorandom_stream raw a with
  | some p => exact ((he p).mp h).symm
  | none =>
    cases h' : CheckedOutput.execute raw a with
    | none => rfl
    | some p => exact h.symm.trans ((he p).mpr h')

variable {n : ℕ}

/-- A path states only the single-attempt contract at reached counters.
The checked loop, byte encoding and return value follow below. -/
structure Path (src : Source) (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (a : Request) (m : ℕ) (o : CandidateOutcome) : Prop where
  bound : m + 1 ≤ 2 ^ 64
  stop : m + 1 < 2 ^ 64 → o ≠ .retry
  step : ∀ (mu : Std.Array Std.U8 64#usize) (he : Std.Array Std.U8 40#usize),
    Spec.DirectSigner.bytesOf mu.val = (a.input key.mathKey.t).mu X →
    Spec.DirectSigner.bytesOf he.val = (a.input key.mathKey.t).hedged X →
    ∀ i ≤ m, StepAt src key.runtimeKey key.mathKey.t mu he i (if i < m then .retry else o)

theorem Path.loop {src : Source} {key : PreparedKey n} {X : List ℕ → ℕ → ℕ}
    {a : Request} {m : ℕ} {o : CandidateOutcome} (h : Path src key X a m o)
    (mu : Std.Array Std.U8 64#usize) (he : Std.Array Std.U8 40#usize)
    (hmu : Spec.DirectSigner.bytesOf mu.val = (a.input key.mathKey.t).mu X)
    (hhe : Spec.DirectSigner.bytesOf he.val = (a.input key.mathKey.t).hedged X)
    (b : signing.AttemptBuffers) (hb : DirectOutput.BufOK key.mathKey.t.n b) :
    (attempt_loop src key.runtimeKey mu he 0#u64 b ⦃ res =>
      (∀ x, res.2.2 x = x) ∧ DirectOutput.BufOK key.mathKey.t.n res.2.1 ∧
      (res.1 = true → DirectOutput.finalResult key.mathKey.t.logn res.2.1 = returned m o) ∧
      (res.1 = false → returned m o = none) ⦄) ∧
    RetryCount src key.runtimeKey mu he DirectOutput.bufferViews b 0#u64 m := by
  have hstop : m + 1 < 2 ^ 64 → o ≠ .retry ∧ callResults [o] = [returned m o] := by
    intro hlt
    have hne := h.stop hlt
    refine ⟨hne, ?_⟩
    unfold returned
    rw [ite_eq_left hlt]
    cases o with
    | retry => exact False.elim (hne rfl)
    | arithmeticFailure | accept => rfl
  exact loop_spec src key.runtimeKey key.mathKey.t mu he o _ m h.bound hstop
    (fun hlim => returned_at_limit m hlim o) (h.step mu he hmu hhe) b hb

/-- The public signer computes the output vector from the final candidate
using the translated encoder and the exact Rust length checks. -/
theorem Path.sign_result {src : Source} {key : PreparedKey n} {X : List ℕ → ℕ → ℕ}
    {a : Request} {m : ℕ} {o : CandidateOutcome}
    (h : Path src key X a m o) (hX : XofStreams X) :
    ∃ v, sign src key.runtimeKey a.ctx a.msg a.seed = ok v ∧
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
  apply sign_of_sign_into src key.runtimeKey a.ctx a.msg a.seed len
    (by rw [hvl]; exact hin.1) hlen (returned m o)
  intro out work hout hww hwc
  rw [hv] at hout
  rw [hvl] at hww hwc
  have ht := sid_triple src X hX key.runtimeKey _ key.view hin a.ctx a.msg a.seed.to_slice
    SignEntry.domain a.valid out work hout.ge hww hwc (returned m o)
    (fun mu he sig coeff words hmu hhe hsl hcl hwl =>
      sign_buffers_spec src _ _ key.view hin mu he sig coeff words hsl hcl hwl _
        (fun b hb => (h.loop mu he hmu hhe b hb).1))
  obtain ⟨⟨r, out', work'⟩, hr, hres⟩ := exists_ok_of_spec ht
  simp only [sign_into_eq]
  exact ⟨r, out', work', hr, allocated _ _ _ _ hout _ hres⟩

/-- The observed retry index and the public return value are determined
by the same sequence of actual calls to the parameterized body. -/
theorem Path.execute_eq {src : Source} {key : PreparedKey n} {X : List ℕ → ℕ → ℕ}
    {a : Request} {m : ℕ} {o : CandidateOutcome}
    (h : Path src key X a m o) (hX : XofStreams X)
    (raw : Slice Std.U8) (v : alloc.vec.Vec Std.U8)
    (hv : preparation.prepare_key_q64 raw = ok (some v))
    (hk : signing.SigningKey.from_prepared v.slice = ok (some key.runtimeKey)) :
    execute src raw a = some (returned m o, m) := by
  obtain ⟨hmu, hm⟩ := FullRust.hashRequest_spec X hX _ _ key.view a.raw SignEntry.domain
  obtain ⟨he, hhe, hh⟩ := hedge_spec key X hX a _ hm
  obtain ⟨r, hr, hb⟩ := h.sign_result hX
  apply execute_eq_some.mpr
  refine ⟨v, key.runtimeKey, _, he, r, hv, hk, hmu, hhe, ?_,
    (sign_prepared_eq src _ _ _ _ _ hk).trans hr, hb⟩
  rw [key.view.1]
  have hn := DirectOutput.inRange_n _ key.mathKey.setup.guarantee.in_range
  exact (h.loop _ he hm hh _ (FullRust.initial_lengths _ hn)).2

end FalconQ64.Refine.WithSource
