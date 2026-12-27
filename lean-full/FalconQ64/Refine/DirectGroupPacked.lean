/-
One threshold comparison for both extracted samplers. This contracts the
actual endpoint and neighbor calls into one strict integer comparison,
including the case in which all low bits shift away.
-/
import FalconQ64.Refine.DirectGroupCommon

set_option autoImplicit false
open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.DirectGroup

open falcon_scalar FalconQ64.Spec.DirectGroup

/-- The chosen precision is read from the compiled Rust feature. -/
theorem prefix_precision :
    direct_group.PREFIX_BITS.val = 20 ∨ direct_group.PREFIX_BITS.val = 16 := by
  unfold direct_group.PREFIX_BITS
  decide

/-- The actual comparison is lexicographic in the two input words. -/
theorem uses_neighbor_word (r h l s : Std.U64) :
    direct_group.uses_neighbor r h l s =
      ok (decide (2 ^ 64 * r.val + s.val < 2 ^ 64 * h.val + l.val)) := by
  obtain ⟨b, hb, hv⟩ := FalconQ64.Refine.exists_ok_of_spec (uses_neighbor_spec r h l s)
  have hr : decide (r < h) = decide (r.val < h.val) := decide_eq_decide.2 (UScalar.lt_equiv _ _)
  have he : decide (r = h) = decide (r.val = h.val) :=
    decide_eq_decide.2 ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩
  have hs : decide (s < l) = decide (s.val < l.val) := decide_eq_decide.2 (UScalar.lt_equiv _ _)
  have hs64 : s.val < 2 ^ 64 := by scalar_tac
  have hl64 : l.val < 2 ^ 64 := by scalar_tac
  rw [hb, hv, hr, he, hs]
  apply congrArg
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The floor at precision 20 (shared) or 16 (independent80). -/
def packedCutoff (bits d ss sc : ℕ) : ℕ :=
  let y := highProduct (highProduct d d) ss
  endpointMass y sc * 2 ^ bits / 2 ^ (y / 2 ^ 52)

theorem endpoint_word (d ss sc : Std.U64) :
    ∃ (z : Std.U64 × Std.U64), direct_group.endpoint d ss sc = ok z ∧
      2 ^ 64 * z.1.val + z.2.val =
        packedCutoff direct_group.PREFIX_BITS.val d.val ss.val sc.val := by
  have hb : direct_group.PREFIX_BITS.val < 64 := by rcases prefix_precision with h | h <;> omega
  obtain ⟨z, hz, hh, hl⟩ := FalconQ64.Refine.exists_ok_of_spec (endpointAt_spec _ rfl hb d ss sc)
  refine ⟨z, hz, ?_⟩
  rw [hh, hl]
  exact splitCutoff_word _ _ _ hb.le (endpointMass_lt _ _ (by scalar_tac))

/-- No assumptions on the input words or the observed reserve value. -/
theorem endpoint_choice (d ss sc row suffix : Std.U64) :
    (do let z ← direct_group.endpoint d ss sc
        direct_group.uses_neighbor row z.1 z.2 suffix) =
      ok (decide (2 ^ 64 * row.val + suffix.val <
        packedCutoff direct_group.PREFIX_BITS.val d.val ss.val sc.val)) := by
  obtain ⟨z, hz, hv⟩ := endpoint_word d ss sc
  rw [hz, bind_ok, uses_neighbor_word, hv]

end FalconQ64.Refine.DirectGroup
