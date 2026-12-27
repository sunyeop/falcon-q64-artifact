/-
The compact secret input of Appendix A.7. The threshold count fits the
signed fields at both degrees. A constructive little-endian encoding gives
the input domain of Theorem 1, including the copied 64-byte hash.
-/
import FalconQ64.Math.FullExpansionAdmission
import FalconQ64.Math.FullExpansionGenerator

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Secret

open FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.Storage (leBytes twos)
open FalconQ64.Math.Storage (leBytes_length pow256 twos_lt signExtend_twos)
open FalconQ64.Math.Theorem1 (t1_getD_lt t1_field_take)

variable {n : ℕ}

def Encodable (z : Poly n) : Prop :=
  ∀ i, -(2 : ℤ) ^ (secretBits n - 1) ≤ z i ∧ z i < 2 ^ (secretBits n - 1)

/-- The signed value of a count of crossed thresholds. -/
def draw (thresholds : List ℕ) (w : ℕ) (neg : Bool) : ℤ :=
  let k : ℤ := (thresholds.filter (fun a => decide (a ≤ w))).length
  if neg then -k else k

def Thresholds (z : Poly n) : Prop :=
  ∀ i, ∃ thresholds w neg, thresholds.length ≤ (if n = 512 then 17 else 12) ∧
    z i = draw thresholds w neg

theorem thresholds_fit {z : Poly n} (hz : Thresholds z) : Encodable z := by
  intro i
  obtain ⟨l, w, neg, hl, he⟩ := hz i
  have hk := (List.length_filter_le (fun a => decide (a ≤ w)) l).trans hl
  rw [he]
  simp only [draw, secretBits]
  split_ifs at * <;> omega

def pack (b : ℕ) : List ℤ → ℕ
  | [] => 0
  | z :: zs => twos b z + 2 ^ b * pack b zs

theorem pack_digit (b : ℕ) (z : List ℤ) (i : ℕ) (hi : i < z.length) :
    pack b z / 2 ^ (i * b) % 2 ^ b = twos b z[i] := by
  induction z generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := twos_lt b a
    cases i with
    | zero =>
      simp only [pack, Nat.zero_mul, pow_zero, Nat.div_one, List.getElem_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have hh : (twos b a + 2 ^ b * pack b l) / 2 ^ b = pack b l := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
      rw [pack, Nat.succ_mul, add_comm (i * b), pow_add, ← Nat.div_div_eq_div_mul, hh,
        List.getElem_cons_succ, ih _ hi']

private theorem bit_at (k x j : ℕ) (hj : j < 8 * k) :
    bitAt (leBytes k x) j = x / 2 ^ j % 2 := by
  unfold bitAt
  rw [t1_getD_lt _ _ _ (by rw [leBytes_length]; omega)]
  simp only [leBytes, List.getElem_map, List.getElem_range]
  have h256 : (256 : ℕ) = 2 ^ (j % 8) * 2 ^ (8 - j % 8) := by
    rw [← pow_add, show j % 8 + (8 - j % 8) = 8 by omega]
    norm_num
  rw [pow256, h256, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), Nat.div_div_eq_div_mul, ← pow_add,
    show 8 * (j / 8) + j % 8 = j by omega]

private theorem bits_sum (x b : ℕ) :
    ∑ i ∈ Finset.range b, x / 2 ^ i % 2 * 2 ^ i = x % 2 ^ b := by
  induction b with
  | zero => simp [Nat.mod_one]
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]
    ring

theorem field_bytes (k x b i : ℕ) (hi : (i + 1) * b ≤ 8 * k) :
    field (leBytes k x) b i = x / 2 ^ (i * b) % 2 ^ b := by
  rw [← bits_sum]
  unfold field
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Nat.add_mul, one_mul] at hi
  rw [bit_at _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add]

def small (z : Poly n) : List ℕ := leBytes (fieldLen n) (pack (secretBits n) (List.ofFn z))

theorem small_length (z : Poly n) : (small z).length = fieldLen n := leBytes_length _ _

theorem small_bytes (z : Poly n) : ∀ x ∈ small z, x < 256 := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ (by norm_num)

theorem small_decode (hn : n = 512 ∨ n = 1024) {z : Poly n} (hz : Encodable z)
    (tail : List ℕ) (i : Fin n) :
    z i = toSigned (secretBits n) (field (small z ++ tail) (secretBits n) i) := by
  have h8 : n * secretBits n = 8 * fieldLen n := by rcases hn with rfl | rfl <;> decide +kernel
  have hi : (i.val + 1) * secretBits n ≤ 8 * fieldLen n := by
    rw [← h8]; exact Nat.mul_le_mul_right _ i.isLt
  rw [← t1_field_take _ _ _ _ hi, ← small_length z, List.take_left]
  unfold small
  rw [field_bytes _ _ _ _ hi, pack_digit _ _ _ (by simp), List.getElem_ofFn]
  exact (signExtend_twos _ (by unfold secretBits; split <;> decide) _ (hz i)).symm

def large (F : Poly n) : List ℕ := List.ofFn fun i => twos 8 (F i)

def encode (f g F : Poly n) (hash : List ℕ) : List ℕ :=
  (80 + logn n) :: (small f ++ (small g ++ (large F ++ hash)))

theorem encoded {f g F : Poly n} {hash : List ℕ}
    (hn : n = 512 ∨ n = 1024) (hf : Encodable f) (hg : Encodable g)
    (hF : ∀ i, |F i| ≤ 127) (hh : hash.length = 64) (hb : ∀ x ∈ hash, x < 256) :
    Encoded n (encode f g F hash) f g F := by
  have hL : (large F).length = n := by simp [large]
  refine ⟨hn, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [encode, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h1 | h2 | h3 | h4
    · rcases hn with rfl | rfl <;> decide +kernel
    · exact small_bytes f x h1
    · exact small_bytes g x h2
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h3
      exact twos_lt 8 _
    · exact hb _ h4
  · simp only [encode, List.length_cons, List.length_append, small_length, hh, hL]
    omega
  · intro i
    exact small_decode hn hf _ i
  · intro i
    rw [show 1 + fieldLen n = (small f).length + 1 by rw [small_length]; omega,
      encode, List.drop_succ_cons, List.drop_left]
    exact small_decode hn hg _ i
  · intro i
    have he : 1 + 2 * fieldLen n + i.val = (small f).length + ((small g).length + i.val) + 1 := by
      rw [small_length, small_length]; omega
    rw [he, encode, List.getD_cons_succ, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hL]; exact i.isLt),
      List.getElem?_eq_getElem (by rw [hL]; exact i.isLt), Option.getD_some]
    simp only [large, List.getElem_ofFn]
    have hr := abs_le.mp (hF i)
    exact (signExtend_twos 8 (by decide) _ (by omega)).symm

theorem hash_eq (f g F : Poly n) (hash : List ℕ) :
    storedHash n (encode f g F hash) = hash := by
  have hL : (large F).length = n := by simp [large]
  have he : 1 + 2 * fieldLen n + n = (small f ++ small g ++ large F).length + 1 := by
    simp only [List.length_append, small_length, hL]
    omega
  rw [storedHash, he, encode, List.drop_succ_cons, ← List.append_assoc, ← List.append_assoc,
    List.drop_left]

end FalconQ64.Math.FullExpansion.Secret
