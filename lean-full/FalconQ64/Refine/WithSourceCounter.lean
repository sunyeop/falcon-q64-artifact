/-
Bounds that follow from the translated control flow alone, without
uniformity, salt validity, hash termination or a regularity hypothesis.
-/
import FalconQ64.Refine.FullRustPublic

set_option autoImplicit false

namespace FalconQ64.Refine.WithSource

open Aeneas Aeneas.Std Result falcon_scalar
open DirectOutput (BackT)
open FalconQ64.Refine.RustQueries (Reply)

variable {src : Source} {key : signing.SigningKey} {mu : Std.Array Std.U8 64#usize}
  {he : Std.Array Std.U8 40#usize} {back back' : BackT} {b b' : signing.AttemptBuffers}
  {a a' : Std.U64} {m : ℕ}

private theorem of_bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind x f = ok y) : ∃ z, f z = ok y := by
  cases x with
  | ret z => exact ⟨z, (bind_ok z f).symm.trans h⟩
  | vis i k => rw [bind_vis] at h; exact (vis_not_ok h).elim
  | div => rw [bind_div] at h; exact (div_not_ok h).elim

theorem continuation_increments
    (h : body src key.degree key.logn key.h key.f key.big_f key.root key.leaves
      key.nodes key.hashed_public key.hashed_fg mu he back b a = ok (.cont (back', b', a'))) :
    a'.val = a.val + 1 := by
  unfold body at h
  obtain ⟨⟨o, buf, sab⟩, hout⟩ := of_bind_ok h
  cases o with
  | none => cases Result.ok_injective hout
  | some acc =>
    have hs := U64.checked_add_bv_spec a 1#u64
    cases ha : U64.checked_add a 1#u64 with
    | none =>
      simp only [lift, ha, bind_ok] at hout
      cases Result.ok_injective hout
    | some next =>
      rw [ha] at hs
      cases acc with
      | true =>
        simp only [lift, ha, bind_ok] at hout
        cases Result.ok_injective hout
      | false =>
        simp only [lift, ha, bind_ok] at hout
        cases Result.ok_injective hout
        simpa using hs.2.1

theorem RetryCount.bound (h : RetryCount src key mu he back b a m) :
    a.val + m < 2^64 := by
  induction h with
  | done =>
    simp only [Nat.add_zero]
    scalar_tac
  | cont h _ ih =>
    have heq := continuation_increments h
    omega

theorem count_bound {raw : Slice Std.U8} {a : CheckedOutput.Request} {r : Reply}
    (h : execute src raw a = some r) : r.2 < 2^64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hc, _, _⟩ := execute_eq_some.mp h
  simpa using hc.bound

end FalconQ64.Refine.WithSource
