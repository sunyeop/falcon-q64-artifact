/-
The rotation table `preparation.strict_spectrum.TWIDDLE126` defined in
`Generated/FunsExternal.lean` from one packed natural number.

* `TWIDDLE126_eq` names the table and `TWIDDLE126_table_get` says that entry
  `(i, j)` is `TWIDDLE126_word (2 i + j)`. Use these instead of unfolding
  `TWIDDLE126`: letting `simp`/`step`/`grind` see the unfolded `List.ofFn` of 512
  rows exhausts memory (observed: over 18 GB).
* The `example`s check ten words against `preparation/twiddle126.rs`
  in the kernel (`decide +kernel`, no extra axiom). All 1024 words are checked by
  `python3 scripts/twiddle126.py --check`, which decodes the stored literal with
  the same formula as `TWIDDLE126_word`.
-/
import FalconQ64.Generated.FunsExternal

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine
open preparation.strict_spectrum

/-- The value returned by `TWIDDLE126`. -/
@[irreducible] def TWIDDLE126_table : Std.Array (Std.Array Std.I128 2#usize) 512#usize :=
  Array.make 512#usize (List.ofFn fun i : Fin 512 =>
      Array.make 2#usize (List.ofFn fun j : Fin 2 => TWIDDLE126_word (2 * i.val + j.val))
        (by rw [List.length_ofFn]; rfl)) (by rw [List.length_ofFn]; rfl)

theorem TWIDDLE126_eq : TWIDDLE126 = ok TWIDDLE126_table := by
  unfold TWIDDLE126_table; rfl

/-- Entry `(i, j)` of the table is word `2 i + j` of the packed number. -/
theorem TWIDDLE126_table_get (i j : Nat) (hi : i < 512) (hj : j < 2) :
    ∃ (h1 : i < TWIDDLE126_table.val.length) (h2 : j < (TWIDDLE126_table.val[i]'h1).val.length),
      (TWIDDLE126_table.val[i]'h1).val[j]'h2 = TWIDDLE126_word (2 * i + j) := by
  unfold TWIDDLE126_table
  simp only [Array.make_val, List.length_ofFn, List.getElem_ofFn]
  exact ⟨hi, hj, trivial⟩

-- Spot checks against twiddle126.rs (row i, column j is word 2 i + j).
example : (TWIDDLE126_word 0).val = 0 := by decide +kernel
example : (TWIDDLE126_word 2).val = 60153992292001127886258443119406264231 := by decide +kernel
example : (TWIDDLE126_word 3).val = 60153992292001127886258443119406264231 := by decide +kernel
example : (TWIDDLE126_word 6).val = -32555106036655403880339071844407556999 := by decide +kernel
example : (TWIDDLE126_word 7).val = 78594978518187694043992111500493281376 := by decide +kernel
example : (TWIDDLE126_word 257).val = 521983337892034238911977465758510093 := by decide +kernel
example : (TWIDDLE126_word 512).val = 85070191371830465612694800586935316087 := by decide +kernel
example : (TWIDDLE126_word 777).val = 33756860434006499662377317613937413084 := by decide +kernel
example : (TWIDDLE126_word 1022).val = -85066988527207182771120759586835622930 := by decide +kernel
example : (TWIDDLE126_word 1023).val = 782968865449805364289848273122998745 := by decide +kernel

end FalconQ64.Refine
