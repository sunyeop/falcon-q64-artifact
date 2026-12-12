/-
The table fields of `Math.SignerSetup` for the code's
online tables `Refine.FixedLimb.codeTables` (= `Spec.DirectSigner.directCodeTables`, by `rfl`).

The table definitions come from `Refine/FixedLimb.lean` (`sineTable`, `slopeTable`, `codeTables`;
the slope words are `Refine.Tree.slopeTable`). Contents: the projection witness
`codeTables_projection` (the chunked kernel run `proj_chunk0..7` of `Refine/Tree.lean`), the
rotation certificate (`chunkWords`, `sineWords`, `rotCheck_words`, `codeTables_rotation`) and the
slope facts `codeTables_slope_one`, `codeTables_slope_words`.

Rust: `signing/fixed.rs::{SIN, SLOPE, sine, slope_word}` (`sin.bin`, `slope.bin`),
`preparation/point_table.rs::PROJECTION`.
-/
import FalconQ64.Refine.FixedLimb
import FalconQ64.Refine.Tree
import FalconQ64.Cert.Online
import FalconQ64.Cert.Projection

namespace FalconQ64.Refine.DirectTables

open falcon_scalar
open FalconQ64.Spec.Storage (leValue)

/-- The slope component of the code's tables is `Refine.Tree.slopeTable`. -/
theorem codeTables_slope : Refine.FixedLimb.codeTables.slope = Refine.Tree.slopeTable := rfl

/-! ### Projection witness -/

/-- The projection witness (`Cert.Projection`) for the code's slope table (the chunked kernel run
`Refine.Tree.proj_chunk0..7`, `projRowsOk_of_chunks`, `projCheck_sound`). -/
theorem codeTables_projection :
    Cert.Projection.ProjectionWitness Refine.Tree.projectionTable
      Refine.FixedLimb.codeTables.slope := by
  rw [codeTables_slope]
  exact
  Cert.Projection.projCheck_sound _ _
    (Cert.Projection.projRowsOk_of_chunks _ _ Refine.Tree.proj_chunk0 Refine.Tree.proj_chunk1
      Refine.Tree.proj_chunk2 Refine.Tree.proj_chunk3 Refine.Tree.proj_chunk4 Refine.Tree.proj_chunk5
      Refine.Tree.proj_chunk6 Refine.Tree.proj_chunk7)

/-! ### Rotation certificate -/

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
      have e' : 8 * (i + 1) = 8 * i + 8 := by ring
      first | rw [e] | rw [e']

/-- The 512 sine words of the code, read once. -/
def sineWords : List ℕ := chunkWords 512 (signing.fixed.SIN.val.map (·.val))

theorem sineWords_get (i : ℕ) (hi : i < 512) :
    sineWords.getD i 0 = Refine.FixedLimb.sineTable i := by
  rw [sineWords, chunkWords_getD 512 _ i hi]; rfl

set_option maxRecDepth 200000 in
theorem rotCheck_words : Cert.Online.rotCheck (fun i => sineWords.getD i 0) = true := by
  decide +kernel

theorem rotPairs_lt (lm : ℕ) (h2 : lm ≤ 10) (p : ℕ × ℕ) (hp : p ∈ Cert.Online.rotPairs lm) :
    p.1 < 512 ∧ p.2 < 512 := by
  have hpow : 2 ^ lm ≤ 1024 := by
    calc 2 ^ lm ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) h2
      _ = 1024 := by norm_num
  unfold Cert.Online.rotPairs at hp
  split_ifs at hp
  · simp at hp; subst hp; omega
  · simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    constructor <;> dsimp only <;> omega

/-- The code's sine table satisfies `RotationClose`. -/
theorem codeTables_rotation : Cert.Online.RotationClose Refine.FixedLimb.codeTables.sine := by
  have h := Cert.Online.rotCheck_sound _ rotCheck_words
  intro lm h1 h2 p hp
  obtain ⟨hp1, hp2⟩ := rotPairs_lt lm h2 p hp
  have := h lm h1 h2 p hp
  have e : ∀ j, j < 512 → Cert.Online.sinErr (fun i => sineWords.getD i 0) j =
      Cert.Online.sinErr Refine.FixedLimb.codeTables.sine j := by
    intro j hj
    unfold Cert.Online.sinErr
    dsimp only
    rw [sineWords_get j hj]; rfl
  rwa [e _ hp1, e _ hp2] at this

/-- The code's slope word of slot 1 (degree four) is `−1`
(the field `slope_one` of `Math.SignerSetup` for the code's tables). -/
theorem codeTables_slope_one : Refine.FixedLimb.codeTables.slope 1 = -2 ^ 64 :=
  Refine.FixedLimb.codeTables_slope_one

/-- Every slope word is a 96-bit word (`FixedLimb.codeTables_words`). -/
theorem codeTables_slope_words : ∀ j, Spec.Fixed.InWord (Refine.FixedLimb.codeTables.slope j) :=
  Refine.FixedLimb.codeTables_words.2

end FalconQ64.Refine.DirectTables
