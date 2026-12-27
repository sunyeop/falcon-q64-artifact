/-
A lower certificate for the weight passing both caps and the length test.
The existing integer atom lower bounds are packed in the same radix as in
ProductGrid. Keep the low digits directly to certify the acceptance sum.
-/
import FalconQ64.Cert.ProductGrid

set_option autoImplicit false

namespace FalconQ64.Math.FullUniform

open FalconQ64.Spec (Degree)
open FalconQ64.Cert.ProductGrid

noncomputable section

/-- Cap on both halves, extra digit budget only on the second half. -/
def passSum {A : Type*} [CommSemiring A] (n K : ℕ) (a : ℤ → A) :=
  (∑ i : Fin 1681, a (atom i)) ^ n *
    ∑ x : Word n, if digits (decode n x) ≤ K then listWeight a (decode n x) else 0

/-- Integer lower weights for all atoms. -/
def loAtom (d : Degree) (a : ℤ) := atomN d false a.natAbs

def passNum (d : Degree) :=
  total d false ^ (2 ^ logN d) *
    (binaryPower (radix d ^ (boundDigit d + 1)) (packedBase d false) (logN d) % (radix d - 1))

def floorNum : Degree → ℕ | .n512 => 99959531 | .n1024 => 99782728

/-- Each integer comparison is checked by kernel reduction. -/
theorem passNum_floor (d : Degree) :
    floorNum d * scaleN ^ (2 * 2 ^ logN d) ≤ passNum d * 10 ^ 8 := by
  cases d <;> decide +kernel

private theorem word_packing (a : ℤ→ℕ) (R : ℕ) (xs : List ℤ) :
    listWeight (fun z => a z*R^(z.natAbs/128)) xs=listWeight a xs*R^(digits xs) := by
  induction xs with
  | nil => simp [listWeight,digits]
  | cons k xs ih =>
    change a k*R^(k.natAbs/128)*listWeight _ xs=_
    rw [ih]; simp [listWeight,digits,pow_add]; ring

theorem passNum_eq (d : Degree) :
    passNum d = passSum (2 ^ logN d) (boundDigit d) (loAtom d) := by
  let n := 2 ^ logN d
  let w (x : Word n) := listWeight (loAtom d) (decode _ x)
  let deg (x : Word n) := digits (decode _ x)
  have r : (∑ x, w x) + 1 < radix d := by
    rw [← summing_all (loAtom d) n]
    unfold loAtom
    rw [atom_sum_aux]
    exact room d false
  have p := packed_low w deg (radix d) (boundDigit d) r
  have v := summing_all (fun z => loAtom d z * radix d ^ (z.natAbs/128)) n
  simp_rw [word_packing] at v
  have hpack : (∑ i : Fin 1681, loAtom d (atom i) * radix d ^ ((atom i).natAbs/128)) =
      packedBase d false := atom_weighted d false _
  rw [hpack] at v
  have htotal : (∑ i : Fin 1681, loAtom d (atom i)) = total d false := atom_sum_aux d false
  rw [passNum, passSum, htotal, binary_power, v, p]

private theorem word_mono (lo hi : ℤ→ℝ) (xs : List ℤ)
    (low : ∀ z ∈ xs,0≤lo z) (upper : ∀ z ∈ xs,lo z≤hi z) :
    listWeight lo xs≤listWeight hi xs := by
  induction xs with
  | nil => simp [listWeight]
  | cons x xs ih =>
    apply mul_le_mul (upper _ (by simp)) (ih (fun z h => low z (by simp [h])) (fun z h => upper z (by simp [h])))
    · exact List.prod_nonneg (by simpa using fun z hz => low z (by simp [hz]))
    · exact (low _ (by simp)).trans (upper _ (by simp))

theorem passSum_mono (n K : ℕ) (a b : ℤ → ℝ)
    (ha : ∀ z, 0 ≤ a z) (hle : ∀ z, z.natAbs ≤ 840 → a z ≤ b z) :
    passSum n K a ≤ passSum n K b := by
  have hb : (∑ i : Fin 1681, a (atom i)) ≤ ∑ i : Fin 1681, b (atom i) :=
    Finset.sum_le_sum fun i _ => hle _ (atom_capped i)
  have hp : 0 ≤ ∑ i : Fin 1681, a (atom i) := Finset.sum_nonneg fun i _ => ha _
  have mono (x : Word n) : listWeight a (decode n x) ≤ listWeight b (decode n x) := by
    have hcap : ∀ z ∈ decode n x, z.natAbs ≤ 840 := by
      simpa [withinCap, List.all_eq_true] using (decode_spec n x).2
    exact word_mono a b _ (fun z _ => ha z) (fun z h => hle z (hcap z h))
  unfold passSum
  refine mul_le_mul (pow_le_pow_left₀ hp hb _) ?_ ?_ (pow_nonneg (hp.trans hb) _)
  · refine Finset.sum_le_sum fun x _ => ?_
    split
    · exact mono _
    · rfl
  · refine Finset.sum_nonneg fun x _ => ?_
    split
    · exact List.prod_nonneg (by simp [ha])
    · rfl

private theorem word_scale (a : ℤ→ℕ) (xs : List ℤ) (u : ℝ) :
    listWeight (fun z => (a z:ℝ)/u) xs=((listWeight a xs:ℕ):ℝ)/u^xs.length := by
  induction xs with
  | nil => simp [listWeight]
  | cons x xs ih =>
    change (a x:ℝ)/u*listWeight _ xs=_
    rw [ih,List.length_cons,pow_succ']
    change _=((a x*listWeight a xs:ℕ):ℝ)/_
    push_cast; ring

theorem passSum_scaled (n K : ℕ) (a : ℤ → ℕ) (u : ℝ) :
    passSum n K (fun z => (a z : ℝ) / u) = ((passSum n K a : ℕ) : ℝ) / u ^ (2*n) := by
  have h :
      (∑ x : Word n, if digits (decode n x) ≤ K then
        listWeight (fun z => (a z : ℝ) / u) (decode n x) else 0) =
      (↑(∑ x : Word n, if digits (decode n x) ≤ K then listWeight a (decode n x) else 0) : ℝ)
        / u^n := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Nat.cast_ite, Nat.cast_zero, word_scale a, (decode_spec _ _).1]
    split <;> simp
  rw [passSum, passSum, h, ← Finset.sum_div, div_pow, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sum, Nat.cast_sum, two_mul, pow_add, div_mul_div_comm]

/-- Common monotonicity argument for the two exact integer counts. -/
theorem passSum_scaled_lower (d : Degree) (a : ℤ → ℝ)
    (hle : ∀ z, z.natAbs ≤ 840 → (atomLoN d z.natAbs : ℝ) / scaleN ≤ a z) :
    ((passSum (2 ^ logN d) (boundDigit d) (loAtom d) : ℕ) : ℝ) / (scaleN : ℝ) ^ (2 * 2 ^ logN d) ≤
      passSum (2 ^ logN d) (boundDigit d) a := by
  rw [← passSum_scaled]
  exact passSum_mono _ _ _ _ (fun z => by positivity) hle

theorem passSum_lower (d : Degree) (a : ℤ → ℝ)
    (hle : ∀ z, z.natAbs ≤ 840 → (atomLoN d z.natAbs : ℝ) / scaleN ≤ a z) :
    (floorNum d : ℝ) / 10^8 ≤ passSum (2 ^ logN d) (boundDigit d) a := by
  have hm := passSum_scaled_lower d a hle
  rw [← passNum_eq] at hm
  refine le_trans ?_ hm
  have hp : (0 : ℝ) < scaleN := by norm_num [scaleN]
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast passNum_floor d

end

end FalconQ64.Math.FullUniform
