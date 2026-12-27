/-
Kernel evaluation of the integer margins in Appendix B.3 on the extracted
TWIDDLE126, PROJECTION, SLOPE and SIN constants.  A slot of the signing
routine uses two quarter-wave words and, for an odd slot, a sign change.
-/
import FalconQ64.Cert.FullProjection
import FalconQ64.Math.FullProjection
import FalconQ64.Refine.FixedLimb
import FalconQ64.Refine.Spectrum

set_option autoImplicit false

-- These raw reads precede both the tree range proof and the signing tables.
namespace FalconQ64.Refine.Tree

open Aeneas Aeneas.Std falcon_scalar

/-- The certified Q96 projection words `point_table::PROJECTION` as integers. -/
def projectionTable (i : ℕ) : ℤ := (preparation.point_table.PROJECTION.val.getD i 0#i128).val

/-- The online slope words `signing::fixed::SLOPE` (96-bit little-endian, Q64 units; Rust
`slope_word(j) = le96(&SLOPE[12 j..])`), which select the axis of each projection factor. -/
def slopeTable (i : ℕ) : ℤ :=
  Spec.Storage.signExtend 96
    (Spec.Storage.leValue (((signing.fixed.SLOPE.val.map (·.val)).drop (12 * i)).take 12))

end FalconQ64.Refine.Tree

namespace FalconQ64.Refine.DirectTables

open falcon_scalar
open FalconQ64.Spec.Storage (leValue)

/-- The first `k` little-endian 8-byte words of a byte list. -/
def chunkWords : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | k + 1, l => leValue (l.take 8) :: chunkWords k (l.drop 8)

theorem chunkWords_getD (k : ℕ) (l : List ℕ) (i : ℕ) (hi : i < k) :
    (chunkWords k l).getD i 0 = leValue ((l.drop (8 * i)).take 8) := by
  induction k generalizing i l with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [chunkWords]
    | succ i =>
      simp only [chunkWords, List.getD_cons_succ]
      rw [ih (l.drop 8) i (by omega), List.drop_drop]
      have e : 8 * (i + 1) = 8 + 8 * i := by ring
      rw [e]

/-- The 512 sine words of the code, read once. -/
def sineWords : List ℕ := chunkWords 512 (signing.fixed.SIN.val.map (·.val))

theorem sineWords_get (i : ℕ) (hi : i < 512) :
    sineWords.getD i 0 = Refine.FixedLimb.sineTable i := by
  rw [sineWords, chunkWords_getD 512 _ i hi]; rfl

end FalconQ64.Refine.DirectTables

namespace FalconQ64.Refine.FullProjection

open FalconQ64.Cert.FullProjection
open FalconQ64.Refine.Spectrum (twiddleTable)
open FalconQ64.Refine.Tree (projectionTable slopeTable)
open FalconQ64.Refine.DirectTables (sineWords)

private def check (i : ℕ) : Bool :=
  rowOk twiddleTable projectionTable slopeTable i &&
  rotationOk twiddleTable (fun j => sineWords.getD j 0) i

private def rows (start count : ℕ) : Bool :=
  (List.range count).all fun j => check (start + j)

set_option maxRecDepth 200000

private theorem block0 : rows 1 64 = true := by decide +kernel
private theorem block1 : rows 65 64 = true := by decide +kernel
private theorem block2 : rows 129 64 = true := by decide +kernel
private theorem block3 : rows 193 64 = true := by decide +kernel
private theorem block4 : rows 257 64 = true := by decide +kernel
private theorem block5 : rows 321 64 = true := by decide +kernel
private theorem block6 : rows 385 64 = true := by decide +kernel
private theorem block7 : rows 449 63 = true := by decide +kernel

private theorem at_range {i a l : ℕ} (h : rows a l = true) (h₁ : a ≤ i) (h₂ : i < a+l) :
    check i = true := by
  have hr := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le h₁] using hr

private theorem checked (i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 512) : check i = true := by
  by_cases h0 : i < 65
  · exact at_range block0 (by omega) (by omega)
  by_cases h1 : i < 129
  · exact at_range block1 (by omega) (by omega)
  by_cases h2 : i < 193
  · exact at_range block2 (by omega) (by omega)
  by_cases h3 : i < 257
  · exact at_range block3 (by omega) (by omega)
  by_cases h4 : i < 321
  · exact at_range block4 (by omega) (by omega)
  by_cases h5 : i < 385
  · exact at_range block5 (by omega) (by omega)
  by_cases h6 : i < 449
  · exact at_range block6 (by omega) (by omega)
  exact at_range block7 (by omega) (by omega)

theorem code_row (i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 512) :
    rowOk twiddleTable projectionTable slopeTable i = true :=
  (Bool.and_eq_true_iff.mp (checked i h₁ h₂)).1

theorem code_rotation_cached (i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 512) :
    rotationOk twiddleTable (fun j => sineWords.getD j 0) i = true :=
  (Bool.and_eq_true_iff.mp (checked i h₁ h₂)).2

theorem code_rotation (i : ℕ) (h₁ : 1 ≤ i) (h₂ : i < 512) :
    rotationOk twiddleTable Refine.FixedLimb.sineTable i = true := by
  have h := code_rotation_cached i h₁ h₂
  have hk : 2 ^ Nat.log2 i ≤ 256 := by
    change 2 ^ Nat.log2 i ≤ 2 ^ 8
    apply Nat.pow_le_pow_right (by norm_num : 0 < 2)
    exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr h₂)
  have hkl := Nat.log2_self_le (by omega : i ≠ 0)
  have hku := Nat.lt_log2_self (n := i)
  rw [pow_succ] at hku
  let k := 2 ^ Nat.log2 i
  let j := i - k
  let r := (j - j % 2) / 2
  have hc : 2 * k - 1 - r < 512 := by unfold k; omega
  have hs : k + r < 512 := by unfold r j k; omega
  unfold rotationOk rotation at h ⊢
  dsimp only at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  rw [DirectTables.sineWords_get _ hc, DirectTables.sineWords_get _ hs] at h
  exact h

end FalconQ64.Refine.FullProjection
