/-
The full paper assumes that f is a unit modulo q and gives no public-key
parameter to the expansion routine.  Evaluate the modular product and use
injectivity to relate this condition to the NTT test and to reconstruct h.
-/
import FalconQ64.Math.Gram

set_option autoImplicit false

namespace FalconQ64.Math.Gram

open FalconQ64.Spec FalconQ64.Spec.Gram FalconQ64.Spec.KeyDomain

/-- The key computed from f and g meets all three fields of Matching. -/
theorem matching_publicKey {n : ℕ} (f g : Poly n) (hu : FUnit n f) :
    Matching n f g (publicKey n f g) := by
  have : Fact (Nat.Prime 12289) := fact_prime_Q
  refine ⟨fun i => ZMod.val_lt _, hu, fun i => ?_⟩
  unfold publicKey
  rw [ZMod.natCast_zmod_val, mul_comm (nttSlot n (castQ f) i), mul_assoc,
    inv_mul_cancel₀ (hu i), mul_one]

end FalconQ64.Math.Gram

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.Gram FalconQ64.Spec.KeyDomain
open FalconQ64.Math.Gram

/-- Invertibility in (ℤ/qℤ)[X]/(Xⁿ+1), using the negacyclic product on coefficients. -/
def UnitModQ {n : ℕ} (f : Poly n) : Prop :=
  ∃ v : Fin n → ZMod 12289, negMul (castQ f) v = fun i => if i.val = 0 then 1 else 0

private def liftQ {n : ℕ} (a : Fin n → ZMod 12289) : Poly n := fun i => (a i).val

private theorem cast_liftQ {n : ℕ} (a : Fin n → ZMod 12289) : castQ (liftQ a) = a := by
  funext i
  simp [liftQ, castQ]

private theorem cast_negMul {n : ℕ} (a b : Poly n) :
    castQ (negMul a b) = negMul (castQ a) (castQ b) := by
  funext k
  simp only [castQ, negMul, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

private theorem slots_mul {d : ℕ} (hd : d ≤ 10) (a b : Fin (2 ^ d) → ZMod 12289)
    (i : Fin (2 ^ d)) :
    nttSlot (2 ^ d) (negMul a b) i =
      nttSlot (2 ^ d) a i * nttSlot (2 ^ d) b i := by
  have e : ∀ k < 2 ^ d,
      ofFin (negMul (liftQ a) (liftQ b)) k =
        negaMul (2 ^ d) (ofFin (liftQ a)) (ofFin (liftQ b)) k := by
    intro k hk
    exact (ofFin_val _ ⟨k, hk⟩).trans (negaMul_ofFin _ _ ⟨k, hk⟩).symm
  have s := slotEval_congr Q qRoot d _ _ e i
  rw [slotEval_negaMul _ _ _ hd qRoot_pow _ _ _ i.isLt,
    slotEval_eq_nttSlot d hd, slotEval_eq_nttSlot d hd, slotEval_eq_nttSlot d hd,
    cast_negMul, cast_liftQ, cast_liftQ] at s
  exact s

private theorem slots_injective {d : ℕ} (hd : d ≤ 10) :
    Function.Injective (nttSlot (2 ^ d)) := by
  intro a b h
  have s : ∀ i < 2 ^ d, slotEval Q qRoot d (ofFin (liftQ a)) i =
      slotEval Q qRoot d (ofFin (liftQ b)) i := by
    intro i hi
    rw [slotEval_eq_nttSlot d hd _ ⟨i, hi⟩, slotEval_eq_nttSlot d hd _ ⟨i, hi⟩,
      cast_liftQ, cast_liftQ, h]
  funext k
  have e := slotEval_injective_q d hd _ _ s k k.isLt
  rw [ofFin_val, ofFin_val] at e
  change castQ (liftQ a) k = castQ (liftQ b) k at e
  rwa [cast_liftQ, cast_liftQ] at e

private theorem slots_one (n : ℕ) (i : Fin n) :
    nttSlot n (fun k => if k.val = 0 then 1 else 0) i = 1 := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold nttSlot
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro k _ hk
    simp [show k.val ≠ 0 from fun e => hk (Fin.ext e)]
  · simp

private theorem unit_iff_slots_pow {d : ℕ} (hd : d ≤ 10) (f : Poly (2 ^ d)) :
    UnitModQ f ↔ FUnit (2 ^ d) f := by
  have : Fact (Nat.Prime 12289) := fact_prime_Q
  constructor
  · rintro ⟨v, hv⟩ i hz
    have e := slots_mul hd (castQ f) v i
    rw [hv, slots_one, hz, zero_mul] at e
    exact one_ne_zero e
  · intro hu
    have hs := Finite.surjective_of_injective (slots_injective hd)
    obtain ⟨v, hv⟩ := hs (fun i => (nttSlot (2 ^ d) (castQ f) i)⁻¹)
    refine ⟨v, slots_injective hd ?_⟩
    funext i
    rw [slots_mul hd, slots_one, hv]
    exact mul_inv_cancel₀ (hu i)

/-- On both degrees, the unit condition of Theorem 1 is exactly the NTT slot test. -/
theorem unit_iff_slots {n : ℕ} (hn : n = 512 ∨ n = 1024) (f : Poly n) :
    UnitModQ f ↔ FUnit n f := by
  rcases hn with rfl | rfl
  · exact unit_iff_slots_pow (d := 9) (by decide) f
  · exact unit_iff_slots_pow (d := 10) (by decide) f

/-- The public key required by the older interface exists and is unique. -/
theorem matching_iff {n : ℕ} (hn : n = 512 ∨ n = 1024) (f g : Poly n) :
    UnitModQ f ↔ ∃! h, Matching n f g h := by
  rw [unit_iff_slots hn]
  exact ⟨fun h => ⟨publicKey n f g, matching_publicKey f g h,
    fun u hu => matching_eq_publicKey n f g u hu⟩, fun ⟨_, h, _⟩ => h.f_unit⟩

end FalconQ64.Math.FullExpansion
