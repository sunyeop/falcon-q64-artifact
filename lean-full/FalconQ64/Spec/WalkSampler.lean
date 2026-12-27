/-
The shared-reserve configuration of the traversal. The proof of two oracle
steps per leaf keeps the actual reserve counter, even after exhaustion.
-/
import FalconQ64.Spec.DirectCode

set_option autoImplicit false

namespace FalconQ64.Spec.WalkSampler

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec.Walk
open DirectGroup (Block376 prefixOf pair one_used)
export DirectSigner (DirectState directStart directDraw directDraw_count CellsDecoded
  directStreamLen directStreamAttempt directStreamRegular AttemptsRegular directAttemptTranscript
  directQKernel distQd attQd direct_walk_refines_supported)
export DirectGroup (positions blockBytes one oneCore_out_mem groupDraw)

abbrev WalkBlock := DirectGroup.Block376
abbrev blockOfArray := DirectGroup.Block376.ofArray
abbrev blockOfList := DirectGroup.Block376.ofList
abbrev pairsPerBlock : ℕ := 64
abbrev slotBits : ℕ := 6
abbrev pairMask : Std.Usize := 63#usize

/-- Exact sampler-only byte counts for one candidate, before any retry. -/
theorem tape_sizes : positions = 128 ∧ blockBytes = 376 ∧
    directStreamLen 512 = 3008 ∧ directStreamLen 1024 = 6016 := by
  decide

def initialGroup (logn : Std.Usize) : signing.LeafGroup :=
  ⟨Std.Array.repeat 376#usize 0#u8, Std.Array.repeat 128#usize 0#u32, 0#u32, logn⟩

abbrev groupCounter (g : signing.LeafGroup) : ℕ := g.used.val
abbrev oracleCounter (s : DirectState) : ℕ := s.used

theorem groupDraw_out (deg : Degree) (b : Block376) (u : ℕ) (f : Block376) (w c0 c1 slot : ℕ)
    (h0 : c0 < 2 ^ 64) (h1 : c1 < 2 ^ 64) :
    (-18 ≤ (groupDraw deg b u f w c0 c1 slot).1.1 ∧ (groupDraw deg b u f w c0 c1 slot).1.1 ≤ 19) ∧
    (-18 ≤ (groupDraw deg b u f w c0 c1 slot).1.2 ∧ (groupDraw deg b u f w c0 c1 slot).1.2 ≤ 19) := by
  simp only [groupDraw, pair, one]
  exact ⟨oneCore_out_mem _ _ _ _ _ _ h0, oneCore_out_mem _ _ _ _ _ _ h1⟩

theorem one_one_used (deg : Degree) (c0 p0 a0 b0 c1 p1 a1 b1 : ℕ) (blk : Block376) (u : ℕ) :
    (one deg c1 p1 a1 b1 blk (one deg c0 p0 a0 b0 blk u).2).2 ≤ u + 2 := by
  have h1 := (one_used deg c0 p0 a0 b0 blk u).2
  have h2 := (one_used deg c1 p1 a1 b1 blk (one deg c0 p0 a0 b0 blk u).2).2
  omega

/-- Two draws of the oracle at one leaf are one `LeafGroup::draw` at the pair slot `ps`
(`count mod 128 = 2 ps`). -/
theorem directDraw_two (deg : Degree) (leaves : List ℕ) (s s1 s2 : DirectState) (slot ps : ℕ)
    (c0 c1 z0 z1 : ℤ)
    (h0 : directDraw deg leaves s slot c0 = .ok z0 s1) (h1 : directDraw deg leaves s1 slot c1 = .ok z1 s2)
    (hps : s.count % positions = 2 * ps) (b : Block376) (u : ℕ)
    (hbu : s.count % positions ≠ 0 → b = s.block ∧ u = s.used) :
    z0 = c0 / 2 ^ 64 + (groupDraw deg b u (Block376.ofList (s.stream.take blockBytes)) (leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).1.1 ∧
    z1 = c1 / 2 ^ 64 + (groupDraw deg b u (Block376.ofList (s.stream.take blockBytes)) (leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).1.2 ∧
    s2.block = (groupDraw deg b u (Block376.ofList (s.stream.take blockBytes)) (leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).2.1 ∧
    s2.used = (groupDraw deg b u (Block376.ofList (s.stream.take blockBytes)) (leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).2.2 ∧
    s2.stream = (if ps = 0 then s.stream.drop blockBytes else s.stream) ∧ s2.count = s.count + 2 ∧
    (ps = 0 → blockBytes ≤ s.stream.length) ∧
    s2.used ≤ (if ps = 0 then 0 else u) + 2 := by
  have hpos : positions = 128 := rfl
  rw [hpos] at hps hbu
  unfold directDraw at h0 h1
  simp only [hpos] at h0 h1
  have hps' : ps < 64 := by have := Nat.mod_lt s.count (show 128 > 0 by decide); omega
  by_cases hp0 : ps = 0
  · subst hp0
    have hf : s.count % 128 = 0 := by omega
    have hshort : ¬ s.stream.length < blockBytes := by
      intro hs; rw [ite_eq_left ⟨hf, hs⟩] at h0; cases h0
    rw [ite_eq_right (fun h => hshort h.2), ite_eq_left hf, ite_eq_left hf, ite_eq_left hf, hf] at h0
    simp only [Draw.ok.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    have hf1 : ¬ (s.count + 1) % 128 = 0 := by omega
    try dsimp only at h1
    rw [ite_eq_right (fun h => hf1 h.1), ite_eq_right hf1, ite_eq_right hf1, ite_eq_right hf1,
      show (s.count + 1) % 128 = 1 by omega] at h1
    simp only [Draw.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have p0 : ∀ B : Block376, prefixOf B 0 = B.prefixGroup 0 % 2 ^ 20 := fun B => by simp [prefixOf]
    have p1 : ∀ B : Block376, prefixOf B 1 = B.prefixGroup 0 / 2 ^ 20 := fun B => by simp [prefixOf]
    simp only [groupDraw, pair, p0, p1, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | exact True.intro | (intro _; omega) | exact one_one_used _ _ _ _ _ _ _ _ _ _ _
  · have hf : ¬ s.count % 128 = 0 := by omega
    obtain ⟨hb, hu⟩ := hbu hf
    rw [ite_eq_right (fun h => hf h.1), ite_eq_right hf, ite_eq_right hf, ite_eq_right hf, hps] at h0
    simp only [Draw.ok.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    have hf1 : ¬ (s.count + 1) % 128 = 0 := by omega
    try dsimp only at h1
    rw [ite_eq_right (fun h => hf1 h.1), ite_eq_right hf1, ite_eq_right hf1, ite_eq_right hf1,
      show (s.count + 1) % 128 = 2 * ps + 1 by omega] at h1
    simp only [Draw.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    subst hb hu
    simp only [groupDraw, pair, ite_eq_right hp0, Nat.mod_eq_of_lt hps']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | exact True.intro | (intro h; exact absurd h hp0) | exact one_one_used _ _ _ _ _ _ _ _ _ _ _

end FalconQ64.Spec.WalkSampler
