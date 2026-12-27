/-
Operational meaning of the disclosed count. Every continuation is one
sampled retry. A terminal false candidate is possible only at the last
u64 label. These implications require only that the loop returned.
-/
import FalconQ64.Refine.WithSourceCounter

set_option autoImplicit false

namespace FalconQ64.Refine.WithSource

open Aeneas Aeneas.Std Result falcon_scalar
open DirectOutput (BackT)

variable {src : Source} {key : signing.SigningKey} {mu : Std.Array Std.U8 64#usize}
  {he : Std.Array Std.U8 40#usize} {back back' : BackT} {b b' : signing.AttemptBuffers}
  {a a' : Std.U64} {m : ℕ}

private theorem bind_returns {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind x f = ok y) : ∃ z, x = ok z ∧ f z = ok y := by
  cases x with
  | ret z => exact ⟨z, rfl, (bind_ok z f).symm.trans h⟩
  | vis i k => rw [bind_vis] at h; exact (vis_not_ok h).elim
  | div => rw [bind_div] at h; exact (div_not_ok h).elim

/-- A continuation is possible only if the extracted sample_attempt
returned some false and the retained buffers are exactly its outputs. -/
theorem continued_sample
    (h : body src key.degree key.logn key.h key.f key.big_f key.root key.leaves
      key.nodes key.hashed_public key.hashed_fg mu he back b a = ok (.cont (back', b', a'))) :
    ∃ sab, sample_attempt src key mu he a b = ok (some false, b', sab) := by
  unfold body at h
  obtain ⟨⟨o, buf, sab⟩, hs, hout⟩ := bind_returns h
  cases o with
  | none => cases Result.ok_injective hout
  | some acc =>
    cases ha : U64.checked_add a 1#u64 with
    | none =>
      simp only [lift, ha, bind_ok] at hout
      cases Result.ok_injective hout
    | some next =>
      cases acc with
      | true =>
        simp only [lift, ha, bind_ok] at hout
        cases Result.ok_injective hout
      | false =>
        simp only [lift, ha, bind_ok] at hout
        cases Result.ok_injective hout
        exact ⟨sab, hs⟩

/-- At a nonfinal counter the loop cannot stop on some false. It can
still legitimately return a checked failure. -/
theorem finished_sample {result : Bool × signing.AttemptBuffers × BackT}
    (h : body src key.degree key.logn key.h key.f key.big_f key.root key.leaves
      key.nodes key.hashed_public key.hashed_fg mu he back b a = ok (.done result)) :
    ∃ r c sab, sample_attempt src key mu he a b = ok (r, c, sab) ∧
      (r = some false → a.val + 1 = 2^64) := by
  unfold body at h
  obtain ⟨⟨o, buf, sab⟩, hs, hout⟩ := bind_returns h
  refine ⟨o, buf, sab, hs, ?_⟩
  rintro rfl
  by_contra hn
  have hb : a.val < 2^64 := by scalar_tac
  obtain ⟨_, had, _⟩ := DirectOutput.u64_checked_succ a (by omega)
  simp only [lift, had, bind_ok] at hout
  cases Result.ok_injective hout

/-- The m+1 sampled labels form the whole interval from the initial
counter a through a+m. In particular they are all distinct within a call. -/
theorem RetryCount.sample_at (h : RetryCount src key mu he back b a m) :
    ∀ i ≤ m, ∃ u : Std.U64, ∃ d r c sab, u.val = a.val + i ∧
      sample_attempt src key mu he u d = ok (r, c, sab) ∧
      (i < m → r = some false) ∧ (i = m → r = some false → u.val + 1 = 2^64) := by
  induction h with
  | @done back b a result hb =>
    intro i hi
    have hi' : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    obtain ⟨r, c, sab, hs, hend⟩ := finished_sample hb
    exact ⟨a, b, r, c, sab, rfl, hs, (fun h => (Nat.lt_irrefl _ h).elim), fun _ => hend⟩
  | @cont back b a back' b' a' m hb _ ih =>
    intro i hi
    cases i with
    | zero =>
      obtain ⟨sab, hs⟩ := continued_sample hb
      exact ⟨a, b, some false, b', sab, rfl, hs, (fun _ => rfl),
        fun h => (Nat.zero_ne_add_one _ h).elim⟩
    | succ i =>
      obtain ⟨u, d, r, c, sab, hu, hs, hprev, hend⟩ := ih i (by omega)
      have hinc := continuation_increments hb
      exact ⟨u, d, r, c, sab, by omega, hs,
        fun h => hprev (by omega), fun h => hend (by omega)⟩

end FalconQ64.Refine.WithSource

namespace FalconQ64.Refine.DirectOutput

open Aeneas Aeneas.Std Result falcon_scalar

/-- Specialization to the original extracted body and sample_attempt. -/
theorem RetryCount.sample_at {key : signing.SigningKey} {mu : Std.Array Std.U8 64#usize}
    {he : Std.Array Std.U8 40#usize} {back : BackT} {b : signing.AttemptBuffers}
    {a : Std.U64} {m : ℕ} (h : RetryCount key mu he back b a m) :
    ∀ i ≤ m, ∃ u : Std.U64, ∃ d r c sab, u.val = a.val + i ∧
      signing.sample_attempt key mu he u d = ok (r, c, sab) ∧
      (i < m → r = some false) ∧ (i = m → r = some false → u.val + 1 = 2^64) :=
  (WithSource.retryCount_original.mpr h).sample_at

end FalconQ64.Refine.DirectOutput
