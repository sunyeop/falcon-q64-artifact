/-
The signing transforms store zero as the modulus. Equality of the residues
of two canonical vectors thus implies equality of their stored words.
-/
import FalconQ64.Math.Output

namespace FalconQ64.Math.NttRoundTrip

open FalconQ64.Spec.Output FalconQ64.Math.Output.Aux

theorem canonical_injective (q : ℕ) {a b : List ℤ} (ha : Canon q a) (hb : Canon q b)
    (hl : a.length = b.length) (he : rz q a = rz q b) : a = b := by
  apply List.ext_getElem hl
  intro i hi hj
  have h1 := ha _ (List.getElem_mem hi)
  have h2 := hb _ (List.getElem_mem hj)
  have heq := congrFun he i
  unfold rz at heq
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] at heq
  have hshift : ((a[i] - 1 : ℤ) : ZMod q) = ((b[i] - 1 : ℤ) : ZMod q) := by
    rw [Int.cast_sub, Int.cast_sub, heq]
  rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at hshift
  omega

/-- Exact word equality for the forward transform followed by its inverse.
The initial vector uses the canonical representation in `[1, M.Q]`. -/
theorem nttToInt_intToNtt (M : Modulus) (hM : M = modQ ∨ M = modP) (d : ℕ)
    (hd1 : 1 ≤ d) (hd : d ≤ 10) (a : List ℤ) (hl : a.length = 2 ^ d) (hc : Canon M.Q a) :
    nttToInt M (intToNtt M a) = a := by
  let y : Fin (2 ^ d) → ZMod M.Q := fun i => rz M.Q a i.val
  have hy : rz M.Q a = FalconQ64.Math.Output.Aux.ext y := by
    funext p
    unfold FalconQ64.Math.Output.Aux.ext
    split
    · rfl
    · exact rz_of_ge _ _ _ (by omega)
  obtain ⟨hfl, hfc, hfv⟩ := fwd_of M hM d hd a hl hc y hy
  obtain ⟨hil, hic, hiv⟩ := inv_of M hM d hd1 hd _ hfl hfc y hfv
  exact canonical_injective _ hic hc (hil.trans hl.symm) (hiv.trans hy.symm)

/-- The opposite direction starts with any canonical slot vector. Slot
surjectivity supplies a coefficient polynomial for the two transform lemmas. -/
theorem intToNtt_nttToInt (M : Modulus) (hM : M = modQ ∨ M = modP) (d : ℕ)
    (hd1 : 1 ≤ d) (hd : d ≤ 10) (a : List ℤ) (hl : a.length = 2 ^ d) (hc : Canon M.Q a) :
    intToNtt M (nttToInt M a) = a := by
  obtain ⟨y, hy⟩ := evS_surj M hM d hd (fun i => rz M.Q a i.val)
  have hslots (p : ℕ) :
      rz M.Q a p = if p < 2 ^ d then evS (M.root : ZMod M.Q) d y p else 0 := by
    split
    · rename_i hp
      exact (hy ⟨p, hp⟩).symm
    · exact rz_of_ge _ _ _ (by omega)
  obtain ⟨hil, hic, hiv⟩ := inv_of M hM d hd1 hd a hl hc y hslots
  obtain ⟨hfl, hfc, hfv⟩ := fwd_of M hM d hd _ hil hic y hiv
  exact canonical_injective _ hfc hc (hfl.trans hl.symm)
    (funext fun p => (hfv p).trans (hslots p).symm)

end FalconQ64.Math.NttRoundTrip
