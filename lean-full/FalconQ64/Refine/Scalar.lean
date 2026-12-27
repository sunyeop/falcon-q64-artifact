/-
For a successful scalar operation, first prove the Hoare triple
`f args ⦃ r => P r ⦄` with Aeneas. Then `exists_ok_of_spec` gives
`∃ r, f args = ok r ∧ P r`. The postcondition relates the returned word
to the corresponding integer in `FalconQ64.Spec`.
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.Degree

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine
open falcon_scalar

/-- A Hoare triple on `Result` means the program returns `ok` with a value
satisfying the postcondition (`Result` has no other outcome satisfying `spec`). -/
theorem exists_ok_of_spec {α : Type _} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ v, m = ok v ∧ p v := by
  cases m using Result.cases with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

end FalconQ64.Refine
