/-
Integer specification of the independent80 configuration of direct_group.rs.
A block contains 64 disjoint 16-bit prefixes, then 64 disjoint 64-bit words.
Each path through the sampler uses the same two byte ranges for position i,
including draws whose prefix already decides the comparison.

The interval layout and the Q64 arithmetic are common to the two implementations.
The independent cutoff is the 84-bit cutoff divided by 16, rounded down.
-/
import FalconQ64.Spec.DirectCutoff

set_option autoImplicit false

namespace FalconQ64.Spec.IndependentGroup

open DirectGroup (starts highProduct scaledSquareOf scaleOf squareFive)

def prefixBytes : ℕ := 128
def blockBytes : ℕ := 640
def positions : ℕ := 64

abbrev Block640 := Fin 640 → Fin 256

namespace Block640

def byte (b : Block640) (i : ℕ) : ℕ :=
  if h : i < 640 then (b ⟨i, h⟩ : ℕ) else 0

def ofList (l : List ℕ) : Block640 :=
  fun i => ⟨l.getD i 0 % 256, Nat.mod_lt _ (by norm_num)⟩

def le (b : Block640) (start len : ℕ) : ℕ :=
  Storage.leValue ((List.range len).map fun j => b.byte (start + j))

end Block640

/-- The two header bytes at draw index `j`, least significant first. -/
def prefixOf (b : Block640) (j : ℕ) : ℕ := b.le (2 * j) 2

/-- The eight bytes reserved for the single draw at index `j`. -/
def lowWord (b : Block640) (j : ℕ) : ℕ := b.le (prefixBytes + 8 * j) 8

theorem byte_lt (b : Block640) (i : ℕ) : b.byte i < 256 := by
  unfold Block640.byte
  split_ifs
  · exact (b _).isLt
  · norm_num

theorem le_lt (b : Block640) (start len : ℕ) : b.le start len < 256 ^ len := by
  have h := DirectGroup.leValue_lt ((List.range len).map fun j => b.byte (start + j)) (by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact byte_lt b _)
  simpa [Block640.le] using h

theorem prefixOf_lt (b : Block640) (j : ℕ) : prefixOf b j < 2 ^ 16 :=
  le_lt b (2 * j) 2

theorem lowWord_lt (b : Block640) (j : ℕ) : lowWord b j < 2 ^ 64 :=
  le_lt b (prefixBytes + 8 * j) 8

/-- The 14-bit cell of the 16-bit prefix has the same index as in the shared layout. -/
def cellIndex (deg : Degree) (p : ℕ) : ℕ := DirectGroup.cellIndex deg (p * 16)

def cellRow (deg : Degree) (p : ℕ) : ℕ := p - 4 * starts deg (cellIndex deg p)

def endpoint (distance ss sc : ℕ) : ℕ × ℕ := DirectGroup.endpointAt 16 distance ss sc

theorem endpoint_div16 (d ss sc : ℕ) (hsc : sc < 2 ^ 64) :
    2 ^ 64 * (endpoint d ss sc).1 + (endpoint d ss sc).2 =
      (2 ^ 64 * (DirectGroup.endpoint d ss sc).1 + (DirectGroup.endpoint d ss sc).2) / 16 :=
  DirectGroup.endpointAt_16_word d ss sc hsc

theorem scaleOf_lt (w : ℕ) (hw : w < 2 ^ 64) : scaleOf w < 2 ^ 64 := by
  unfold scaleOf highProduct
  calc
    _ ≤ 2 ^ 64 * DirectGroup.scaleConst / 2 ^ 64 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ hw.le)
    _ = DirectGroup.scaleConst := Nat.mul_div_cancel_left _ (by norm_num)
    _ < 2 ^ 64 := by norm_num [DirectGroup.scaleConst]

/-- One 80-bit input. The strict comparison includes equality with the high word
only when the corresponding low word is strictly below the low cutoff. -/
def oneCore (deg : Degree) (center «prefix» scaledSquare scale suffix : ℕ) : ℤ :=
  let flip : ℕ := center / 2 ^ 63
  let d : ℕ := if flip ≠ 0 then (2 ^ 64 - center) % 2 ^ 64 else center
  let index : ℕ := cellIndex deg «prefix»
  let radius : ℕ := 18 - index / 2
  let near : ℕ := index % 2
  let delta : ℕ := d / 2 ^ 6
  let distance : ℕ :=
    (radius * 2 ^ 58 + (if near ≠ 0 then (2 ^ 64 - delta) % 2 ^ 64 else delta)) % 2 ^ 64
  let ep : ℕ × ℕ := endpoint distance scaledSquare scale
  let hi : ℕ := ep.1
  let lo : ℕ := ep.2
  let rel : ℕ := cellRow deg «prefix»
  let take := decide (rel < hi) || (decide (rel = hi) && decide (suffix < lo))
  let offset : ℕ := if take then radius else 0
  (flip : ℤ) + (1 - 2 * ((flip ^^^ (1 - near) : ℕ) : ℤ)) * (offset : ℤ)

def one (deg : Degree) (center «prefix» ss sc : ℕ) (b : Block640) (index : ℕ) : ℤ :=
  oneCore deg center «prefix» ss sc (lowWord b index)

def pair (deg : Degree) (width c0 c1 slot : ℕ) (b : Block640) : ℤ × ℤ :=
  let i := 2 * (slot % 32)
  (one deg c0 (prefixOf b i) (scaledSquareOf width) (scaleOf width) b i,
   one deg c1 (prefixOf b (i + 1)) (scaledSquareOf width) (scaleOf width) b (i + 1))

def groupDraw (deg : Degree) (b fresh : Block640) (width c0 c1 slot : ℕ) :
    (ℤ × ℤ) × Block640 :=
  let b' := if slot = 0 then fresh else b
  (pair deg width c0 c1 slot b', b')

theorem oneCore_out_mem (deg : Degree) (center «prefix» ss sc suffix : ℕ) (hc : center < 2 ^ 64) :
    -18 ≤ oneCore deg center «prefix» ss sc suffix ∧
      oneCore deg center «prefix» ss sc suffix ≤ 19 := by
  have hflip : center / 2 ^ 63 ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]; omega
  dsimp only [oneCore]
  refine DirectGroup.out_formula_mem _ _ _ hflip (by omega) ?_
  split_ifs <;> omega

/-- All ten input bytes of a draw are in range and the two regions are disjoint. -/
theorem input_ranges {i : ℕ} (hi : i < positions) :
    2 * i + 2 ≤ prefixBytes ∧ prefixBytes + 8 * i + 8 ≤ blockBytes := by
  unfold positions at hi
  unfold prefixBytes blockBytes
  omega

/-- No two different positions can use the same low byte. -/
theorem low_bytes_disjoint {i j a b : ℕ} (hne : i ≠ j) (ha : a < 8) (hb : b < 8) :
    prefixBytes + 8 * i + a ≠ prefixBytes + 8 * j + b := by omega

theorem lowWord_congr {x y : Block640} {i : ℕ}
    (h : ∀ j < 8, x.byte (prefixBytes + 8 * i + j) = y.byte (prefixBytes + 8 * i + j)) :
    lowWord x i = lowWord y i := by
  unfold lowWord Block640.le
  congr 1
  exact List.map_congr_left fun _ hj => h _ (List.mem_range.mp hj)

/-- A change in any other low word cannot affect this draw. -/
theorem one_congr {x y : Block640} {i : ℕ} (deg : Degree) (center p ss sc : ℕ)
    (h : ∀ j < 8, x.byte (prefixBytes + 8 * i + j) = y.byte (prefixBytes + 8 * i + j)) :
    one deg center p ss sc x i = one deg center p ss sc y i := by
  simp only [one, lowWord_congr h]

end FalconQ64.Spec.IndependentGroup
