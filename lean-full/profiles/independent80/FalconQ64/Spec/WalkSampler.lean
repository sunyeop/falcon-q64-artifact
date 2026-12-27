/-
The 640-byte / 64-draw configuration of the traversal. All names on the
specification side refer to the independent oracle and its actual 640-byte
blocks. The common walk invariant projects a reserve counter. Here both
projections are zero, since no count is stored by either side.
-/
import FalconQ64.Spec.IndependentModel
import FalconQ64.Spec.IndependentCode

set_option autoImplicit false

namespace FalconQ64.Spec.IndependentSigner

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec.Walk
open FalconQ64.Spec.SignAttempt (rangeFails)
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.DirectSigner (KeyView resOf streamDelivers directCodeTables)

/-- **`direct_walk_refines_supported`**: `sample_pair` against the virtual traversal driven by the
independent 80-bit oracle of the key's degree on the reader's stream: `None` when some integer-part check
failed and `Some ()` otherwise, the machine integers at the traversal coordinates, the reader read
on to the oracle's unread stream. -/
def direct_walk_refines_supported : Prop :=
  ∀ (key : signing.SigningKey) (et : Storage.ExpandedKey), KeyView key et →
  ∀ {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {compact : Bool} {n : ℕ}
    {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ},
    Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h et →
  ∀ (z0 z1 : Slice Std.I16), z0.length = et.n → z1.length = et.n →
    (∀ j, |resOf z0 j| ≤ 6144 ∧ |resOf z1 j| ≤ 6144) →
  ∀ (buffers : Slice signing.fixed.TreeWord), buffers.length = 2 * et.n →
  ∀ (rng : shake.Shake256Reader) (tape : List ℕ), streamDelivers rng tape →
  ∀ (out : WalkOut ℤ) (zs : List ℤ) (s' : DirectState),
    drive (fxArith directCodeTables et) et.n ⟨resOf z0, resOf z1⟩
      (directDraw (Storage.degreeOf et.logn) et.leaves) (directStart tape) = .ok out zs s' →
    ∃ z0' z1' buf' rng',
      signing.sample_pair key z0 z1 buffers rng =
        ok ((if rangeFails (out.visits et.n) then none else some ()), z0', z1', buf', rng') ∧
      streamDelivers rng' s'.stream ∧ buf'.length = buffers.length ∧ z0'.length = z0.length ∧
      z1'.length = z1.length ∧
      ∀ i < 2 * et.n,
        (if i < et.n then (z1'.val.getD (stepCoord et.n i - et.n) 0#i16).val
          else (z0'.val.getD (stepCoord et.n i) 0#i16).val) =
          machineZ ((out.centers et.n).getD i 0) (zs.getD i 0)

end FalconQ64.Spec.IndependentSigner

namespace FalconQ64.Spec.WalkSampler

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec.Walk
export IndependentSigner (DirectState directStart directDraw directDraw_count CellsDecoded
  directStreamLen directStreamAttempt directStreamRegular AttemptsRegular directAttemptTranscript
  directQKernel distQd attQd direct_walk_refines_supported)
export IndependentGroup (positions blockBytes one oneCore_out_mem)

abbrev WalkBlock := IndependentGroup.Block640
abbrev blockOfArray := IndependentGroup.Block640.ofArray
abbrev blockOfList := IndependentGroup.Block640.ofList
abbrev pairsPerBlock : ℕ := 32
abbrev slotBits : ℕ := 5
abbrev pairMask : Std.Usize := 31#usize

/-- Exact sampler-only byte counts for one candidate, before any retry. -/
theorem tape_sizes : positions = 64 ∧ blockBytes = 640 ∧
    directStreamLen 512 = 10240 ∧ directStreamLen 1024 = 20480 := by
  decide

def initialGroup (logn : Std.Usize) : signing.LeafGroup :=
  ⟨Std.Array.repeat 640#usize 0#u8, Std.Array.repeat 64#usize 0#u32, logn⟩

abbrev groupCounter (_ : signing.LeafGroup) : ℕ := 0
abbrev oracleCounter (_ : DirectState) : ℕ := 0

/-- The dummy counter carries no information. The output and block come
directly from the independent pair, which reads two distinct 64-bit words. -/
abbrev groupDraw (deg : Degree) (b : WalkBlock) (_ : ℕ) (fresh : WalkBlock)
    (w c0 c1 slot : ℕ) : (ℤ × ℤ) × WalkBlock × ℕ :=
  let r := IndependentGroup.groupDraw deg b fresh w c0 c1 slot
  (r.1, r.2, 0)

theorem groupDraw_out (deg : Degree) (b : WalkBlock) (u : ℕ) (f : WalkBlock) (w c0 c1 slot : ℕ)
    (h0 : c0 < 2 ^ 64) (h1 : c1 < 2 ^ 64) :
    (-18 ≤ (groupDraw deg b u f w c0 c1 slot).1.1 ∧ (groupDraw deg b u f w c0 c1 slot).1.1 ≤ 19) ∧
    (-18 ≤ (groupDraw deg b u f w c0 c1 slot).1.2 ∧ (groupDraw deg b u f w c0 c1 slot).1.2 ≤ 19) := by
  simp only [IndependentGroup.groupDraw, IndependentGroup.pair, one]
  exact ⟨oneCore_out_mem _ _ _ _ _ _ h0, oneCore_out_mem _ _ _ _ _ _ h1⟩

/-- Two consecutive draws use positions `2 * ps` and `2 * ps + 1`.
A new 640-byte block is read exactly at the first slot. -/
theorem directDraw_two (deg : Degree) (leaves : List ℕ) (s s1 s2 : DirectState) (slot ps : ℕ)
    (c0 c1 z0 z1 : ℤ)
    (h0 : directDraw deg leaves s slot c0 = .ok z0 s1) (h1 : directDraw deg leaves s1 slot c1 = .ok z1 s2)
    (hps : s.count % positions = 2 * ps) (b : WalkBlock) (u : ℕ)
    (hbu : s.count % positions ≠ 0 → b = s.block ∧ u = oracleCounter s) :
    z0 = c0 / 2 ^ 64 + (groupDraw deg b u (blockOfList (s.stream.take blockBytes)) (leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).1.1 ∧
    z1 = c1 / 2 ^ 64 + (groupDraw deg b u (blockOfList (s.stream.take blockBytes)) (leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).1.2 ∧
    s2.block = (groupDraw deg b u (blockOfList (s.stream.take blockBytes)) (leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).2.1 ∧
    oracleCounter s2 = (groupDraw deg b u (blockOfList (s.stream.take blockBytes)) (leaves.getD slot 0)
      (c0 % 2 ^ 64).toNat (c1 % 2 ^ 64).toNat ps).2.2 ∧
    s2.stream = (if ps = 0 then s.stream.drop blockBytes else s.stream) ∧ s2.count = s.count + 2 ∧
    (ps = 0 → blockBytes ≤ s.stream.length) ∧
    oracleCounter s2 ≤ (if ps = 0 then 0 else u) + 2 := by
  have hpos : positions = 64 := rfl
  rw [hpos] at hps hbu
  unfold directDraw at h0 h1
  simp only [hpos] at h0 h1
  have hps' : ps < 32 := by have := Nat.mod_lt s.count (show 64 > 0 by decide); omega
  by_cases hp0 : ps = 0
  · subst hp0
    have hf : s.count % 64 = 0 := by omega
    have hshort : ¬ s.stream.length < blockBytes := by
      intro hs; rw [ite_eq_left ⟨hf, hs⟩] at h0; cases h0
    rw [ite_eq_right (fun h => hshort h.2), ite_eq_left hf, ite_eq_left hf, hf] at h0
    simp only [Draw.ok.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    have hf1 : ¬ (s.count + 1) % 64 = 0 := by omega
    try dsimp only at h1
    rw [ite_eq_right (fun h => hf1 h.1), ite_eq_right hf1, ite_eq_right hf1,
      show (s.count + 1) % 64 = 1 by omega] at h1
    simp only [Draw.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [IndependentGroup.groupDraw, IndependentGroup.pair, oracleCounter]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => Nat.le_of_not_lt hshort, Nat.zero_le _⟩
    all_goals trivial
  · have hf : ¬ s.count % 64 = 0 := by omega
    obtain ⟨hb, -⟩ := hbu hf
    rw [ite_eq_right (fun h => hf h.1), ite_eq_right hf, ite_eq_right hf, hps] at h0
    simp only [Draw.ok.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    have hf1 : ¬ (s.count + 1) % 64 = 0 := by omega
    try dsimp only at h1
    rw [ite_eq_right (fun h => hf1 h.1), ite_eq_right hf1, ite_eq_right hf1,
      show (s.count + 1) % 64 = 2 * ps + 1 by omega] at h1
    simp only [Draw.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    subst hb
    simp only [IndependentGroup.groupDraw, IndependentGroup.pair, ite_eq_right hp0,
      Nat.mod_eq_of_lt hps', oracleCounter]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h hp0, Nat.zero_le _⟩
    all_goals trivial

end FalconQ64.Spec.WalkSampler
