/-
The common proof pattern of the `Refine` files.

Each refinement theorem says that an extracted function returns `ok` and that its result is the
value of the corresponding definition in `FalconQ64.Spec`:
  * the statement names the extracted function exactly as in `Generated/Funs.lean`;
  * the conclusion is `∃ r, f args = ok r ∧ <r in terms of Spec>`;
  * hypotheses are the admitted input ranges and nothing else;
  * `Generated/*.lean` is never edited to make a proof go through.

Proof pattern: prove a Hoare triple `f args ⦃ r => P r ⦄`
with `unfold f; simp only [lift]; step ...`, then turn it into `∃ r, f args = ok r ∧ P r`
with `exists_ok_of_spec`.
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
