/- The retry count is defined from the extracted loop body for each
stream source. Specialization gives exactly the original trace. -/
import FalconQ64.Refine.WithSourceEntry
import FalconQ64.Refine.LoopTrace

set_option autoImplicit false

namespace FalconQ64.Refine.WithSource

open Aeneas Aeneas.Std Result falcon_scalar
open DirectOutput (BackT bufferViews)

/-- Count a retry precisely when the translated body returns a continuation.
A checked failure at the final counter is a terminal iteration. -/
inductive RetryCount (src : Source) (key : signing.SigningKey) (mu : Std.Array Std.U8 64#usize)
    (hedged : Std.Array Std.U8 40#usize) :
    BackT → signing.AttemptBuffers → Std.U64 → ℕ → Prop
  | done {back b a result}
      (h : body src key.degree key.logn key.h key.f key.big_f key.root
        key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
        ok (.done result)) :
      RetryCount src key mu hedged back b a 0
  | cont {back b a back' b' a' m}
      (h : body src key.degree key.logn key.h key.f key.big_f key.root
        key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
        ok (.cont (back', b', a')))
      (tail : RetryCount src key mu hedged back' b' a' m) :
      RetryCount src key mu hedged back b a (m + 1)

variable {src : Source} {key : signing.SigningKey} {mu : Std.Array Std.U8 64#usize}
  {hedged : Std.Array Std.U8 40#usize} {back : BackT} {b : signing.AttemptBuffers}
  {a : Std.U64} {m m' : ℕ}

theorem RetryCount.unique (h : RetryCount src key mu hedged back b a m)
    (h' : RetryCount src key mu hedged back b a m') : m = m' := by
  induction h generalizing m' with
  | done he =>
    cases h' with
    | done => rfl
    | cont he' _ => cases Result.ok_injective (he.symm.trans he')
  | cont he _ ih =>
    cases h' with
    | done he' => cases Result.ok_injective (he.symm.trans he')
    | cont he' ht =>
      cases Result.ok_injective (he.symm.trans he')
      exact congrArg Nat.succ (ih ht)

/-- A counted execution witnesses actual termination of the extracted
loop without adding fuel or replacing its control flow. -/
theorem RetryCount.terminates (h : RetryCount src key mu hedged back b a m) :
    ∃ res, attempt_loop_loop src back key.degree key.logn key.h key.f key.big_f key.root
      key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged b a = ok res := by
  induction h with
  | done he =>
    unfold attempt_loop_loop
    rw [StreamAux.loop_done _ _ _ he]
    exact ⟨_, rfl⟩
  | cont he _ ih =>
    unfold attempt_loop_loop
    rw [StreamAux.loop_cont _ _ _ he]
    exact ih

theorem retryCount_original :
    RetryCount signing.pseudorandom_stream key mu hedged back b a m ↔
      DirectOutput.RetryCount key mu hedged back b a m := by
  constructor
  · intro h
    induction h with
    | done he => exact .done he
    | cont he _ ih => exact .cont he ih
  · intro h
    induction h with
    | done he => exact .done he
    | cont he _ ih => exact .cont he ih

end FalconQ64.Refine.WithSource
