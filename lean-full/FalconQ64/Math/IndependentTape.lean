/-
The independent80 input of an entire candidate. The 16 high bits and
64 low bits for each position occupy disjoint byte ranges. Splitting the
whole uniform stream and packing the digits is a bijection, so all 2n
inputs have the product law, including positions in different blocks.
-/
import FalconQ64.Math.CandidateStream
import FalconQ64.Math.IndependentBlockDist

set_option autoImplicit false

namespace FalconQ64.Math.IndependentCandidate

open FalconQ64.Spec (streamDist)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.DirectGroup (uniformPMF)
open FalconQ64.Math.DirectBlockDist (uniformPMF_apply uniformPMF_map_equiv)
open scoped ENNReal

/-- Block number `b` begins at byte `640 * b`. -/
def blockAt (u : List ℕ) (b : ℕ) : Block640 := Block640.ofList (u.drop (blockBytes * b))

def highStart (i : ℕ) : ℕ := blockBytes * (i / positions) + 2 * (i % positions)

def lowStart (i : ℕ) : ℕ :=
  blockBytes * (i / positions) + prefixBytes + 8 * (i % positions)

/-- All ten bytes are inside the declared sampler stream. -/
theorem input_in_tape {B i : ℕ} (hi : i < positions * B) :
    highStart i + 2 ≤ lowStart i ∧ lowStart i + 8 ≤ blockBytes * B := by
  simp only [highStart, lowStart, positions, blockBytes, prefixBytes] at *
  omega

/-- Different inputs share no byte, even across a refill. -/
theorem input_disjoint {i j : ℕ} (h : i ≠ j) :
    (∀ a < 2, ∀ b < 2, highStart i + a ≠ highStart j + b) ∧
    (∀ a < 8, ∀ b < 8, lowStart i + a ≠ lowStart j + b) ∧
    (∀ a < 2, ∀ b < 8, highStart i + a ≠ lowStart j + b) := by
  simp only [highStart, lowStart, positions, blockBytes, prefixBytes]
  exact ⟨fun a ha b hb => by omega, fun a ha b hb => by omega, fun a ha b hb => by omega⟩

theorem byte_blockAt (u : List ℕ) (b j : ℕ) (hj : j < blockBytes) :
    (blockAt u b).byte j = u.getD (blockBytes * b + j) 0 % 256 := by
  unfold Block640.byte
  rw [dite_eq_left (show j < 640 from hj)]
  simp only [blockAt, Block640.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Address of the low word, expressed before the stream has been sliced. -/
theorem lowWord_on_tape (u : List ℕ) (i : ℕ) :
    lowWord (blockAt u (i / positions)) (i % positions) =
      FalconQ64.Spec.Storage.leValue
        ((List.range 8).map fun j => u.getD (lowStart i + j) 0 % 256) := by
  unfold lowWord Block640.le
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have h := List.mem_range.mp hj
  rw [byte_blockAt _ _ _ (by simp only [positions, blockBytes, prefixBytes]; omega)]
  simp only [lowStart, Nat.add_assoc]

/-- Address of the high word in the same input. -/
theorem prefix_on_tape (u : List ℕ) (i : ℕ) :
    prefixOf (blockAt u (i / positions)) (i % positions) =
      FalconQ64.Spec.Storage.leValue
        ((List.range 2).map fun j => u.getD (highStart i + j) 0 % 256) := by
  unfold prefixOf Block640.le
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have h := List.mem_range.mp hj
  rw [byte_blockAt _ _ _ (by simp only [positions, blockBytes]; omega)]
  simp only [highStart, Nat.add_assoc]

/-- Partition a tape into blocks without changing the byte order. -/
def splitTape (B : ℕ) (v : CandidateStream.Block (blockBytes * B)) : Fin B → Block640 :=
  fun b j => v ⟨blockBytes * b.val + j.val, by unfold blockBytes; omega⟩

theorem splitTape_bijective (B : ℕ) : Function.Bijective (splitTape B) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · intro x y h
    funext i
    have hi : i.val < 640 * B := i.isLt
    let b : Fin B := ⟨i.val / 640, by omega⟩
    let j : Fin 640 := ⟨i.val % 640, by omega⟩
    have hj := congrFun (congrFun h b) j
    have he : (⟨blockBytes * b.val + j.val, by unfold blockBytes; omega⟩ :
        Fin (blockBytes * B)) = i := by
      apply Fin.ext
      exact Nat.div_add_mod i.val 640
    unfold splitTape at hj
    rwa [he] at hj
  · simp only [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact congrArg (fun n : ℕ => (256 ^ n) ^ B) (show blockBytes = 640 from rfl)

theorem splitTape_read (B : ℕ) (u : List ℕ) (b : Fin B) :
    splitTape B (CandidateStream.readBytes (blockBytes * B) u) b = blockAt u b := by
  funext j
  apply Fin.ext
  simp only [splitTape, CandidateStream.readBytes, blockAt, Block640.ofList,
    List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Each coordinate has one packed input of exactly 80 bits. -/
def tape80 (B : ℕ) (u : List ℕ) (b : Fin B) (j : Fin 64) : Fin (2 ^ 80) :=
  pack80 (decodeBlock (blockAt u b) j)

/-- Uniform bytes give a uniform array of independent 80-bit inputs. -/
theorem tape80_uniform (B : ℕ) :
    (streamDist (blockBytes * B)).map (tape80 B) = uniformPMF (Fin B → Fin 64 → Fin (2 ^ 80)) := by
  let e₁ := Equiv.ofBijective _ (splitTape_bijective B)
  let e₂ := Equiv.ofBijective _ IndependentBlockDist.decode_bijective
  let e₃ := Equiv.arrowCongr (Equiv.refl (Fin 64)) pack80
  let e := e₁.trans (Equiv.arrowCongr (Equiv.refl (Fin B)) (e₂.trans e₃))
  have h : tape80 B = e ∘ CandidateStream.readBytes (blockBytes * B) := by
    funext u b j
    change pack80 (decodeBlock (blockAt u b) j) =
      pack80 (decodeBlock (splitTape B (CandidateStream.readBytes (blockBytes * B) u) b) j)
    rw [splitTape_read]
  rw [h, ← PMF.map_comp, CandidateStream.streamDist_block, uniformPMF_map_equiv]

/-- Joint mass of an arbitrary assignment, factored into individual masses. -/
theorem tape80_product (B : ℕ) (x : Fin B → Fin 64 → Fin (2 ^ 80)) :
    (streamDist (blockBytes * B)).map (tape80 B) x =
      ∏ b : Fin B, ∏ j : Fin 64, uniformPMF (Fin (2 ^ 80)) (x b j) := by
  rw [tape80_uniform]
  simp only [uniformPMF_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Finset.prod_const, Finset.card_univ, ENNReal.inv_pow]

/-- A complete candidate's 80-bit array in physical draw order. -/
def linearTape80 (N : ℕ) (u : List ℕ) (i : Fin N) : Fin (2 ^ 80) :=
  pack80 (decodeBlock (blockAt u (i.val / positions))
    ⟨i.val % positions, Nat.mod_lt _ (by decide : 0 < positions)⟩)

def linearize (B : ℕ) (x : Fin B → Fin 64 → Fin (2 ^ 80))
    (i : Fin (positions * B)) : Fin (2 ^ 80) :=
  x ⟨i.val / positions, by have h := i.isLt; unfold positions at h ⊢; omega⟩
    ⟨i.val % positions, Nat.mod_lt _ (by decide : 0 < positions)⟩

theorem linearize_bijective (B : ℕ) : Function.Bijective (linearize B) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · intro x y h
    funext b j
    let i : Fin (positions * B) := ⟨64 * b.val + j.val, by unfold positions; omega⟩
    let q : Fin B := ⟨i.val / positions, by dsimp [i, positions]; omega⟩
    let r : Fin 64 := ⟨i.val % positions, Nat.mod_lt _ (by decide : 0 < positions)⟩
    have e : x q r = y q r := congrFun h i
    have eq : q = b := by apply Fin.ext; dsimp [q, i, positions]; omega
    have er : r = j := by apply Fin.ext; dsimp [r, i, positions]; omega
    rwa [eq, er] at e
  · simp only [Fintype.card_fun, Fintype.card_fin, pow_mul]
    rfl

theorem linearTape80_uniform {N B : ℕ} (h : N = positions * B) :
    (streamDist (blockBytes * B)).map (linearTape80 N) = uniformPMF (Fin N → Fin (2 ^ 80)) := by
  subst N
  let e := Equiv.ofBijective _ (linearize_bijective B)
  change (streamDist _).map (e ∘ tape80 B) = _
  rw [← PMF.map_comp, tape80_uniform, uniformPMF_map_equiv]

/-- In particular, taking `N = 2 * n`, the product contains one factor per
physical draw with no leftover partial block. -/
theorem linearTape80_product {N B : ℕ} (h : N = positions * B) (x : Fin N → Fin (2 ^ 80)) :
    (streamDist (blockBytes * B)).map (linearTape80 N) x =
      ∏ i : Fin N, uniformPMF (Fin (2 ^ 80)) (x i) := by
  rw [linearTape80_uniform h]
  simp only [uniformPMF_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Finset.prod_const, Finset.card_univ, ENNReal.inv_pow]

end FalconQ64.Math.IndependentCandidate
