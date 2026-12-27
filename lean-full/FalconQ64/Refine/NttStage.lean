/-
Shared control-flow and table access lemmas for the four stages in
`mq.rs` and `mq2.rs`. The generated branches for short widths call the same
stage as the fallback. Only the butterfly and the twiddle table differ.
-/
import FalconQ64.Generated.Funs

open Aeneas Aeneas.Std Result ControlFlow falcon_scalar

namespace FalconQ64.Refine.NttStage

theorem dispatch {α : Type} (f : Std.Usize → α) (w : Std.Usize) :
    (match w.val with
     | 1 => f 1#usize
     | 2 => f 2#usize
     | 4 => f 4#usize
     | 8 => f 8#usize
     | _ => f w) = f w := by
  split <;> first | rfl | apply congrArg f; apply UScalar.eq_of_val_eq; simp; omega

theorem mq2_fwd_body (d : Slice Std.I16) (t m : Std.Usize) :
    mq2.int_to_ntt_loop.body d t m = (do
      if m < Slice.len d then
        let ht ← t >>> 1#i32
        let d1 ← mq2.ntt_stage d ht m
        let m1 ← m <<< 1#i32
        ok (cont (d1, ht, m1))
      else ok (done d)) := by
  unfold mq2.int_to_ntt_loop.body
  dsimp only
  split
  · congr 1
    funext ht
    congr 1
    exact dispatch (fun w => mq2.ntt_stage d w m) ht
  · rfl

theorem mq_fwd_body (d : Slice Std.I16) (t m : Std.Usize) :
    mq.int_to_ntt_loop.body d t m = (do
      if m < Slice.len d then
        let ht ← t >>> 1#i32
        let d1 ← mq.ntt_stage d ht m
        let m1 ← m <<< 1#i32
        ok (cont (d1, ht, m1))
      else ok (done d)) := by
  unfold mq.int_to_ntt_loop.body
  dsimp only
  split
  · congr 1
    funext ht
    congr 1
    exact dispatch (fun w => mq.ntt_stage d w m) ht
  · rfl

theorem mq2_inv_body (d : Slice Std.I16) (t m : Std.Usize) :
    mq2.ntt_to_int_loop.body d t m = (do
      if m != 0#usize then
        let d1 ← mq2.intt_stage d t m
        let dt ← t <<< 1#i32
        let m1 ← m >>> 1#i32
        ok (cont (d1, dt, m1))
      else ok (done d)) := by
  unfold mq2.ntt_to_int_loop.body
  split
  · congr 1
    exact dispatch (fun w => mq2.intt_stage d w m) t
  · rfl

theorem mq_inv_body (d : Slice Std.I16) (t m : Std.Usize) :
    mq.ntt_to_int_loop.body d t m = (do
      if m != 0#usize then
        let d1 ← mq.intt_stage d t m
        let dt ← t <<< 1#i32
        let m1 ← m >>> 1#i32
        ok (cont (d1, dt, m1))
      else ok (done d)) := by
  unfold mq.ntt_to_int_loop.body
  split
  · congr 1
    exact dispatch (fun w => mq.intt_stage d w m) t
  · rfl

/-- The slice used by one stage has exactly `m` entries, starting at `m`.
The full group width `t` is reconstructed from the half-width `w` without
machine-word wraparound. -/
theorem stage_spec (tbl : Array Std.U16 1024#usize)
    (groups : core.ops.range.Range Std.Usize → Slice Std.I16 → Std.Usize → Std.Usize →
      Std.Usize → Slice Std.U16 → Result (Slice Std.I16))
    (d : Slice Std.I16) (w m : Std.Usize) (hw : 2 * w.val ≤ 1024) (hm : 2 * m.val ≤ 1024)
    {P : Slice Std.I16 → Prop}
    (h : ∀ t : Std.Usize, t.val = 2 * w.val → ∀ gs : Slice Std.U16, gs.length = m.val →
      (∀ i < m.val, gs.val.getD i 0#u16 = tbl.val.getD (m.val + i) 0#u16) →
      groups { start := 0#usize, «end» := m } d w t 0#usize gs ⦃ P ⦄) :
    (do
      let t ← w <<< 1#i32
      let i ← 2#usize * m
      let gs ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)) tbl
        { start := m, «end» := i }
      groups { start := 0#usize, «end» := m } d w t 0#usize gs) ⦃ P ⦄ := by
  step as ⟨t, ht, _⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have ht2 : t.val = 2 * w.val := by
    have hsz : w.val * 2 < Usize.size := by
      have : 2048 < Usize.size := by scalar_tac
      omega
    rw [ht, Nat.shiftLeft_eq, pow_one, Nat.mod_eq_of_lt hsz, Nat.mul_comm]
  step as ⟨i1, hi1⟩
  step as ⟨gs, hgsv, hgsl⟩
  have hi1v : i1.val = 2 * m.val := by scalar_tac
  apply h t ht2 gs (by rw [hgsl, hi1v]; omega)
  intro i hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hgsv, List.slice,
    List.getElem?_take, ite_eq_left (by rw [hi1v]; omega), List.getElem?_drop]
  simp [Array.to_slice]

end FalconQ64.Refine.NttStage
