/-
An arithmetic error and a returned failure have distinct traces. Count
the continuations before the failing evaluation of the translated loop
body. No regularity premise or response postselection is used.
-/
import FalconQ64.Refine.WithSourceCounter

set_option autoImplicit false

namespace FalconQ64.Refine.WithSource

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open DirectOutput (BackT BufOK bufferViews u64_checked_succ codeOutcome_true_ne_retry codeOutcome ivals)

inductive FaultCount (src : Source) (key : signing.SigningKey) (mu : Std.Array Std.U8 64#usize)
    (hedged : Std.Array Std.U8 40#usize) :
    BackT → signing.AttemptBuffers → Std.U64 → ℕ → Prop
  | done {back b a}
      (h : body src key.degree key.logn key.h key.f key.big_f key.root
        key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
        fail .integerOverflow) :
      FaultCount src key mu hedged back b a 0
  | cont {back b a back' b' a' m}
      (h : body src key.degree key.logn key.h key.f key.big_f key.root
        key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
        ok (.cont (back', b', a')))
      (tail : FaultCount src key mu hedged back' b' a' m) :
      FaultCount src key mu hedged back b a (m + 1)

variable {src : Source} {key : signing.SigningKey} {mu : Std.Array Std.U8 64#usize}
  {hedged : Std.Array Std.U8 40#usize} {back : BackT} {b : signing.AttemptBuffers}
  {a : Std.U64} {m m' : ℕ}

theorem FaultCount.unique (h : FaultCount src key mu hedged back b a m)
    (h' : FaultCount src key mu hedged back b a m') : m = m' := by
  induction h generalizing m' with
  | done he =>
    cases h' with
    | done => rfl
    | cont he' _ => exact (vis_not_ok (he.symm.trans he')).elim
  | cont he _ ih =>
    cases h' with
    | done he' => exact (vis_not_ok (he'.symm.trans he)).elim
    | cont he' ht =>
      cases Result.ok_injective (he.symm.trans he')
      exact congrArg Nat.succ (ih ht)

theorem FaultCount.bound (h : FaultCount src key mu hedged back b a m) :
    a.val + m < 2^64 := by
  induction h with
  | done =>
    simp only [Nat.add_zero]
    scalar_tac
  | cont h _ ih =>
    have heq := continuation_increments h
    omega

private theorem loop_error {α β : Type} (f : α → Result (ControlFlow α β)) (x : α)
    (h : f x = fail .integerOverflow) : loop f x = fail .integerOverflow := by
  rw [loop.eq_1, h, bind_fail]

theorem FaultCount.fails (h : FaultCount src key mu hedged back b a m) :
    attempt_loop_loop src back key.degree key.logn key.h key.f key.big_f key.root
      key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged b a = fail .integerOverflow := by
  induction h with
  | done he =>
    unfold attempt_loop_loop
    exact loop_error _ _ he
  | cont he _ ih =>
    unfold attempt_loop_loop
    rw [StreamAux.loop_cont _ _ _ he]
    exact ih

theorem FaultCount.no_return (h : FaultCount src key mu hedged back b a m)
    (hr : RetryCount src key mu hedged back b a m') : False := by
  obtain ⟨v, hv⟩ := hr.terminates
  exact vis_not_ok (h.fails.symm.trans hv)

theorem FaultCount.wrapper (h : FaultCount src key mu hedged bufferViews b a m) :
    attempt_loop src key mu hedged a b = fail .integerOverflow := by
  unfold attempt_loop
  have he := h.fails
  unfold bufferViews at he
  rw [he, bind_fail]

/-- If the last reached sample raises an error, all earlier attempts
must have returned a retry before this error is propagated. -/
def FaultStep (src : Source) (key : signing.SigningKey) (t : Storage.ExpandedKey)
    (mu : Std.Array Std.U8 64#usize) (hedged : Std.Array Std.U8 40#usize)
    (i : ℕ) : Prop :=
  ∀ a : Std.U64, a.val = i → ∀ b, BufOK t.n b →
    sample_attempt src key mu hedged a b = fail .integerOverflow

theorem fault_run (src : Source) (key : signing.SigningKey) (t : Storage.ExpandedKey)
    (mu : Std.Array Std.U8 64#usize) (hedged : Std.Array Std.U8 40#usize) :
    ∀ (m : ℕ) (back : BackT) (b : signing.AttemptBuffers) (a : Std.U64),
      BufOK t.n b → a.val + m < 2 ^ 64 →
      (∀ k < m, StepAt src key t mu hedged (a.val + k) .retry) →
      FaultStep src key t mu hedged (a.val + m) →
      FaultCount src key mu hedged back b a m := by
  intro m
  induction m with
  | zero =>
    intro back b a hb _ _ hend
    apply FaultCount.done
    have he := hend a rfl b hb
    cases key
    unfold body
    dsimp only
    rw [he, bind_fail]
  | succ m ih =>
    intro back b a hb hlt hk hend
    obtain ⟨⟨r, b', sab⟩, hsa, hb', _, hout⟩ := hk 0 (by omega) a rfl b hb
    change codeOutcome t.logn (Spec.DirectSigner.bytesOf b'.salt.val) r (ivals b'.z1) =
      .retry at hout
    obtain ⟨a1, ha1, ha1v⟩ := u64_checked_succ a (by omega)
    cases r with
    | none => cases hout
    | some acc =>
      cases acc with
      | true => exact absurd hout (codeOutcome_true_ne_retry _ _ _)
      | false =>
        refine FaultCount.cont (back' := fun ab => back (sab ab)) (b' := b') (a' := a1) ?_
          (ih _ _ _ hb' (by omega) ?_ ?_)
        · cases key
          unfold body
          dsimp only
          rw [hsa]
          simp only [bind_ok, lift, ha1]
          rfl
        · intro i hi
          rw [show a1.val + i = a.val + (i + 1) by omega]
          exact hk _ (by omega)
        · rwa [show a1.val + m = a.val + (m + 1) by omega]

end FalconQ64.Refine.WithSource
