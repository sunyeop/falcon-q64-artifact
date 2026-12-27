/-
Measure J from the translated attempt loop, including an attempt that
raised an error. The successful vector and the explicitly returned
failure retain distinct observations. An execution error can be charged
as a non-signature without replacing it by a fictitious ok result.
-/
import FalconQ64.Refine.WithSourceFault
import FalconQ64.Refine.WithSourceFailure

set_option autoImplicit false

namespace FalconQ64.Refine.WithSource

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (XofStreams)
open FalconQ64.Math
open FalconQ64.Math.FullRetry (Reply)
open CheckedCalls (terminal)
open RustForgery (PreparedKey)
open CheckedOutput (Request hedge hedge_spec)

variable {src : Source} {raw : Slice Std.U8} {a : Request} {i j : ℕ} {n : ℕ}

def FaultAt (src : Source) (raw : Slice Std.U8) (a : Request) (m : ℕ) : Prop :=
  ∃ v key mu he,
    preparation.prepare_key_q64 raw = ok (some v) ∧
    signing.SigningKey.from_prepared v.slice = ok (some key) ∧
    FullRust.hashRequest key a.raw = ok mu ∧ hedge key a mu = ok he ∧
    FaultCount src key mu he DirectOutput.bufferViews
      (FullRust.initialBuffers (2 ^ key.logn.val)) 0#u64 m ∧
    sign_prepared src v.slice a.ctx a.msg a.seed = fail .integerOverflow

theorem FaultAt.unique (h : FaultAt src raw a i) (h' : FaultAt src raw a j) : i = j := by
  obtain ⟨v, key, mu, he, hv, hk, hm, hh, hc, _⟩ := h
  obtain ⟨v', key', mu', he', hv', hk', hm', hh', hc', _⟩ := h'
  have ev := Option.some.inj (Result.ok_injective (hv.symm.trans hv'))
  subst v'
  have ek := Option.some.inj (Result.ok_injective (hk.symm.trans hk'))
  subst key'
  have em := Result.ok_injective (hm.symm.trans hm')
  subst mu'
  have eh := Result.ok_injective (hh.symm.trans hh')
  subst he'
  exact hc.unique hc'

theorem FaultAt.disjoint {y : RustQueries.Reply}
    (h : FaultAt src raw a i) (ho : Operational src raw a y) : False := by
  obtain ⟨v, _, _, _, hv, _, _, _, _, hf⟩ := h
  obtain ⟨v', _, _, _, _, hv', _, _, _, _, hok, _⟩ := ho
  have ev := Option.some.inj (Result.ok_injective (hv.symm.trans hv'))
  subst v'
  exact vis_not_ok (hf.symm.trans hok)

theorem FaultAt.noreply (h : FaultAt src raw a i) : execute src raw a = none := by
  cases he : execute src raw a with
  | none => rfl
  | some y => exact (h.disjoint (execute_eq_some.mp he)).elim

/-- This relation retains the evaluated Rust branch. In particular an
overflow observation requires an actual error equation for sign_prepared. -/
inductive Measured (src : Source) (raw : Slice Std.U8) (a : Request) : Reply → Prop
  | returned {y : RustQueries.Reply} (h : Operational src raw a y) :
      Measured src raw a (y.2, terminal y.1)
  | overflow {m : ℕ} (h : FaultAt src raw a m) :
      Measured src raw a (m, .arithmeticFailure)

theorem Measured.unique {x y : Reply} (hx : Measured src raw a x) (hy : Measured src raw a y) :
    x = y := by
  cases hx with
  | returned h =>
    cases hy with
    | returned h' => rw [h.unique h']
    | overflow h' => exact (h'.disjoint h).elim
  | overflow h =>
    cases hy with
    | returned h' => exact (h.disjoint h').elim
    | overflow h' => rw [h.unique h']

/-- Total observation function. A supported input has a measurement
witness, so the default is never used in the probability experiment. -/
noncomputable def measurement (src : Source) (raw : Slice Std.U8) (a : Request) : Reply := by
  classical
  exact if h : ∃ x, Measured src raw a x then h.choose else (0, .arithmeticFailure)

theorem Measured.eq {x : Reply} (h : Measured src raw a x) : measurement src raw a = x := by
  have hw : ∃ y, Measured src raw a y := ⟨_, h⟩
  unfold measurement
  rw [dite_eq_left hw]
  exact hw.choose_spec.unique h

theorem Measured.bound {x : Reply} (h : Measured src raw a x) : x.1 < 2^64 := by
  cases h with
  | returned hy => exact count_bound (execute_eq_some.mpr hy)
  | overflow hy =>
    obtain ⟨_, _, _, _, _, _, _, _, hc, _⟩ := hy
    simpa using hc.bound

/-- The path preceding a reconstruction error. The error may occur on
the final counter value, before the increment would be tested. -/
structure FailedPath (src : Source) (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (a : Request) (m : ℕ) : Prop where
  bound : m < 2^64
  step : ∀ (mu : Std.Array Std.U8 64#usize) (he : Std.Array Std.U8 40#usize),
    Spec.DirectSigner.bytesOf mu.val = (a.input key.mathKey.t).mu X →
    Spec.DirectSigner.bytesOf he.val = (a.input key.mathKey.t).hedged X →
    (∀ i < m, StepAt src key.runtimeKey key.mathKey.t mu he i .retry) ∧
    FaultStep src key.runtimeKey key.mathKey.t mu he m

theorem FailedPath.fault {key : PreparedKey n} {X : List ℕ → ℕ → ℕ} {m : ℕ}
    (h : FailedPath src key X a m) (hX : XofStreams X) (v : alloc.vec.Vec Std.U8)
    (hv : preparation.prepare_key_q64 raw = ok (some v))
    (hk : signing.SigningKey.from_prepared v.slice = ok (some key.runtimeKey)) :
    FaultAt src raw a m := by
  have loop (mu : Std.Array Std.U8 64#usize) (he : Std.Array Std.U8 40#usize)
      (hm : Spec.DirectSigner.bytesOf mu.val = (a.input key.mathKey.t).mu X)
      (hh : Spec.DirectSigner.bytesOf he.val = (a.input key.mathKey.t).hedged X)
      (b : signing.AttemptBuffers) (hb : DirectOutput.BufOK key.mathKey.t.n b) :
      FaultCount src key.runtimeKey mu he DirectOutput.bufferViews b 0#u64 m := by
    obtain ⟨hs, hf⟩ := h.step _ _ hm hh
    exact fault_run src _ _ _ _ _ _ _ _ hb (by simpa using h.bound)
      (fun i hi => by simpa using hs i hi) (by simpa using hf)
  obtain ⟨hmu, hm⟩ := FullRust.hashRequest_spec X hX _ _ key.view a.raw SignEntry.domain
  obtain ⟨he, hhe, hh⟩ := hedge_spec key X hX a _ hm
  refine ⟨v, key.runtimeKey, _, he, hv, hk, hmu, hhe, ?_,
    sign_prepared_failure src key X hX a v hk
      (fun u w hu hw b hb => (loop u w hu hw b hb).wrapper)⟩
  rw [key.view.1]
  have hn := DirectOutput.inRange_n _ key.mathKey.setup.guarantee.in_range
  exact loop _ he hm hh _ (FullRust.initial_lengths _ hn)

end FalconQ64.Refine.WithSource
