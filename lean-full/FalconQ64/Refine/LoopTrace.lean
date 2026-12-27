/-
Operational retry counts. Every continuation and termination is an equation
of the actual Aeneas loop body, including the checked final increment.
-/
import FalconQ64.Refine.StreamAux

set_option autoImplicit false

namespace FalconQ64.Refine.DirectOutput

open Aeneas Aeneas.Std Result falcon_scalar

/-- The eight borrowed slices threaded through the extracted loop. -/
abbrev BackT : Type :=
  signing.AttemptBuffers → (Slice Std.U8 × Slice Std.I16 × Slice Std.I16 × Slice Std.I16 ×
    Slice Std.I16 × Slice Std.I16 × Slice Std.I16 × Slice signing.fixed.TreeWord)

def bufferViews : BackT := fun b =>
  (b.salt, b.z0, b.z1, b.target, b.cf, b.ncf, b.scratch, b.words)

/-- Count a retry precisely when the translated body returns a continuation.
A checked failure at the final counter is a terminal iteration. -/
inductive RetryCount (key : signing.SigningKey) (mu : Std.Array Std.U8 64#usize)
    (hedged : Std.Array Std.U8 40#usize) :
    BackT → signing.AttemptBuffers → Std.U64 → ℕ → Prop
  | done {back b a result}
      (h : signing.attempt_loop_loop.body key.degree key.logn key.h key.f key.big_f key.root
        key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
        ok (.done result)) :
      RetryCount key mu hedged back b a 0
  | cont {back b a back' b' a' m}
      (h : signing.attempt_loop_loop.body key.degree key.logn key.h key.f key.big_f key.root
        key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
        ok (.cont (back', b', a')))
      (tail : RetryCount key mu hedged back' b' a' m) :
      RetryCount key mu hedged back b a (m + 1)

variable {key : signing.SigningKey} {mu : Std.Array Std.U8 64#usize}
  {hedged : Std.Array Std.U8 40#usize} {back : BackT} {b : signing.AttemptBuffers}
  {a : Std.U64} {m m' : ℕ}

theorem RetryCount.unique (h : RetryCount key mu hedged back b a m)
    (h' : RetryCount key mu hedged back b a m') : m = m' := by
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
theorem RetryCount.terminates (h : RetryCount key mu hedged back b a m) :
    ∃ res, signing.attempt_loop_loop back key.degree key.logn key.h key.f key.big_f key.root
      key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged b a = ok res := by
  induction h with
  | done he =>
    unfold signing.attempt_loop_loop
    rw [StreamAux.loop_done _ _ _ he]
    exact ⟨_, rfl⟩
  | cont he _ ih =>
    unfold signing.attempt_loop_loop
    rw [StreamAux.loop_cont _ _ _ he]
    exact ih

end FalconQ64.Refine.DirectOutput
