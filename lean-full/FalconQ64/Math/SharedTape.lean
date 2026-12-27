/-
The shared layout on an entire sampler tape. The two positions of a pair
take opposite halves of a five-byte value. The low address depends on the
number of requests, stays within this block, and vanishes on exhaustion.
The uniform product below describes physical reserve locations, not one
independent low word per draw.
-/
import FalconQ64.Math.SharedCandidateHistory

set_option autoImplicit false

namespace FalconQ64.Math.SharedTape

open FalconQ64.Spec FalconQ64.Spec.DirectGroup
open FalconQ64.Math.DirectCandidate (blockAt)
open FalconQ64.Math.SharedCandidateHistory (pos pairAt current)
open FalconQ64.Math.DirectBlockDist (uniformPMF_apply uniformPMF_map_equiv decode_bijective)
open scoped ENNReal

def highStart (i : ℕ) : ℕ := blockBytes * (i / positions) + pairAt i * 5

def lowStart (i j : ℕ) : ℕ := blockBytes * (i / positions) + prefixBytes + 8 * j

def leAt (u : List ℕ) (off len : ℕ) : ℕ :=
  Storage.leValue ((List.range len).map fun j => u.getD (off+j) 0 % 256)

def high (u : List ℕ) (i : ℕ) : ℕ :=
  let g := leAt u (highStart i) 5
  if i % 2 = 0 then g % 2 ^ 20 else g / 2 ^ 20

def low (u : List ℕ) (i j : ℕ) : ℕ :=
  if j < suffixCount then leAt u (lowStart i j) 8 else reserveSentinel

theorem input_in_tape {B i j : ℕ} (hi : i < positions * B) (hj : j < suffixCount) :
    highStart i + 5 ≤ lowStart i j ∧ lowStart i j + 8 ≤ blockBytes * B := by
  simp only [highStart, lowStart, positions, blockBytes, prefixBytes, suffixCount, pairAt] at *
  omega

theorem byte_blockAt (u : List ℕ) (b j : ℕ) (hj : j < blockBytes) :
    (blockAt u b).byte j = u.getD (blockBytes * b + j) 0 % 256 := by
  unfold Block376.byte
  rw [dite_eq_left (show j < 376 from hj)]
  simp only [blockAt, Block376.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem low_on_tape (u : List ℕ) (i j : ℕ) : reserve (current i u) j = low u i j := by
  unfold reserve low
  split
  · rename_i hj
    unfold current Block376.suffixWord Block376.le leAt
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have := List.mem_range.mp ht
    rw [byte_blockAt _ _ _ (by unfold blockBytes prefixBytes; unfold suffixCount at hj; omega)]
    simp only [lowStart, Nat.add_assoc]
  · rfl

theorem pair_on_tape (u : List ℕ) (i : ℕ) :
    (current i u).prefixGroup (pairAt i) = leAt u (highStart i) 5 := by
  unfold current Block376.prefixGroup Block376.le leAt
  have h := SharedCandidateHistory.pairAt_lt i
  rw [Nat.mod_eq_of_lt h]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have := List.mem_range.mp ht
  rw [byte_blockAt _ _ _ (by unfold blockBytes; omega)]
  simp only [highStart, Nat.add_assoc]

theorem prefix_on_tape (u : List ℕ) (i : ℕ) :
    prefixOf (current i u) (pos i).val = high u i := by
  have hi : (pos i).val % 2 = i % 2 := by simp only [pos]; omega
  have hp : (pos i).val / 2 = pairAt i := rfl
  rw [prefixOf, hi, hp, pair_on_tape]
  rfl

/-- Partition a complete sampler tape into the concrete 376-byte arrays. -/
def splitTape (B : ℕ) (v : CandidateStream.Block (blockBytes * B)) : Fin B → Block376 :=
  fun b j => v ⟨blockBytes * b.val + j.val, by unfold blockBytes; omega⟩

theorem splitTape_bijective (B : ℕ) : Function.Bijective (splitTape B) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · intro x y h
    funext i
    have hi : i.val < 376 * B := i.isLt
    let b : Fin B := ⟨i.val / 376, by omega⟩
    let j : Fin 376 := ⟨i.val % 376, by omega⟩
    have hj := congrFun (congrFun h b) j
    have he : (⟨blockBytes * b.val + j.val, by unfold blockBytes; omega⟩ :
        Fin (blockBytes * B)) = i := by
      apply Fin.ext
      exact Nat.div_add_mod i.val 376
    unfold splitTape at hj
    rwa [he] at hj
  · change Fintype.card (Fin (376 * B) → Fin 256) = Fintype.card (Fin B → Fin 376 → Fin 256)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun]
    simp only [Fintype.card_fin, pow_mul]

theorem splitTape_read (B : ℕ) (u : List ℕ) (b : Fin B) :
    splitTape B (CandidateStream.readBytes (blockBytes * B) u) b = blockAt u b := by
  funext j
  apply Fin.ext
  simp only [splitTape, CandidateStream.readBytes, blockAt, Block376.ofList,
    List.getD_eq_getElem?_getD, List.getElem?_drop]

def tape (B : ℕ) (u : List ℕ) (b : Fin B) : Prefixes128 × Suffixes7 :=
  decodeBlock (blockAt u b)

theorem tape_uniform (B : ℕ) :
    (streamDist (blockBytes * B)).map (tape B) = uniformPMF (Fin B → Prefixes128 × Suffixes7) := by
  let e₁ := Equiv.ofBijective _ (splitTape_bijective B)
  let e₂ := Equiv.ofBijective _ decode_bijective
  let e := e₁.trans (Equiv.arrowCongr (Equiv.refl (Fin B)) e₂)
  have he : tape B = e ∘ CandidateStream.readBytes (blockBytes * B) := by
    funext u b
    change decodeBlock (blockAt u b) =
      decodeBlock (splitTape B (CandidateStream.readBytes (blockBytes * B) u) b)
    rw [splitTape_read]
  rw [he, ← PMF.map_comp, CandidateStream.streamDist_block, uniformPMF_map_equiv]

theorem tape_product (B : ℕ) (x : Fin B → Prefixes128 × Suffixes7) :
    (streamDist (blockBytes * B)).map (tape B) x =
      ∏ b : Fin B, (∏ j : Fin 128, uniformPMF (Fin (2^20)) ((x b).1 j)) *
        (∏ k : Fin 7, uniformPMF (Fin (2^64)) ((x b).2 k)) := by
  rw [tape_uniform]
  simp only [uniformPMF_apply, Prefixes128, Suffixes7, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, Finset.prod_const, Finset.card_univ, ENNReal.inv_pow]
  rw [ENNReal.mul_inv (Or.inr (by finiteness)) (Or.inl (by finiteness))]
  simp only [ENNReal.inv_pow]

end FalconQ64.Math.SharedTape
