/-
The SamplerZAC leaf sampler with a 128-prefix block (Algorithm `alg:group`): the integer
specification of `implementation/rust/src/direct_group.rs` and the exact probability kernel of a
block of 128 draws. The refinement of `decode_block` / `draw_pair` (`Refine/DirectGroup.lean`), the block distribution
and moments (`Math/DirectBlockDist.lean`, `Math/DirectBlockMoment.lean`) and the walk
(`Refine/DirectWalk.lean`) are statements about exactly these definitions. No Rust declaration is
referenced here; the link to the extracted constants is in `Refine/DirectGroup.lean`.

Rust (`direct_group.rs`): `STARTS_512`, `STARTS_1024`, `high_product`, `descriptor`, `decode_block`,
`endpoint`, `reserve`, `uses_neighbor`, `draw_one`, `draw_pair`; `signing/mod.rs`: `LeafGroup::draw`
(at slot 0: read 376 bytes, `decode_block`, `used := 0`).

The draw. A block holds 128 prefixes of 20 bits (five bytes per pair) and seven 64-bit reserve
words. The cell of a prefix is its high 14 bits; interval `j < 36` (degree-dependent layout
`starts`) holds the values of the uniform integer `U` that return the integer at signed offset
`±(18 - j/2)` from the nearest integer `m` of the center (far side for even `j`, near side for odd
`j`). The 84-bit uniform integer of a draw is `U = 2^64 · row + suffix`, `row` the prefix inside
its interval and `suffix` the next unused reserve word (the all-ones word `2^64 - 1` once the seven
are spent); the draw moves to the noncentral integer iff `U < W = 2^64 hi + lo`, the endpoint of
the interval, and returns `m` otherwise. `U` is compared lexicographically
(`row < hi ∨ (row = hi ∧ suffix < lo)`), and a reserve word is spent exactly on `row = hi`.

Conventions.
* All words are natural numbers (`ℕ`); `u64` wrapping operations are written with `% 2^64`
  exactly where Rust wraps (`wrapping_neg`, `wrapping_shl`), everything else is the plain integer
  operation; the refinement shows that no checked operation overflows.
* Masks and shifts by a public amount are written as `/ 2^k`, `% 2^k`, `if … then … else 0`.
* The cell descriptor of `decode_block` (row in bits 0-19, signed offset byte in bits 24-31) is
  represented here by its two fields, the interval index `cellIndex` and the row
  `prefix - 64 · starts (cellIndex)`; `Refine/DirectGroup.lean` shows that the packed word decodes to
  them and that `draw_one`'s byte arithmetic gives the distance and output below.
* The draw counter `used` is a natural number that keeps increasing after the seventh boundary prefix (the Rust
  `u32` never wraps within a block: at most 128 draws). The probability model only sees the
  saturated number of remaining reserve words `remaining used = 7 - min used 7`.

Kernel representation (see `K`): a `PMF (ℤ × ℕ)` defined operationally as the push-forward of a
uniform 20-bit prefix (and, when a reserve word remains, an independent uniform 64-bit word) under
`oneCore`. Hence `uniform_block_dist` is a pure counting statement, the explicit cell masses
(`W_z / 2^84`, `hi / 2^20`, the center takes the rest) are lemmas of `Math/DirectCellMass.lean` on top
of the layout certificate `Cert.DirectDecoder`, and the block distribution is `PathDist.seqDist`.
-/
import FalconQ64.Spec.Storage
import FalconQ64.Spec.Degree
import FalconQ64.Spec.PathDist
import Mathlib.Probability.Distributions.Uniform

set_option autoImplicit false

namespace FalconQ64.Spec.DirectGroup

/-! ### Constants -/

/-- `PREFIX_BYTES`: 64 groups of five bytes, two 20-bit prefixes each. -/
def prefixBytes : ℕ := 320

/-- `BLOCK_BYTES`: the prefix area and seven 8-byte reserve words. -/
def blockBytes : ℕ := 376

/-- The exhausted reserve word `u64::MAX` (`reserve`'s initial value). -/
def reserveSentinel : ℕ := 2 ^ 64 - 1

/-- Number of reserve words of a block (`reserve`'s loop `0..7`). -/
def suffixCount : ℕ := 7

/-- Draws per block (`BLOCK_DRAWS`, 64 pairs). -/
def positions : ℕ := 128

/-- `13306513097844322492 = round(2^64 / (2 ln 2))` (`draw_pair`, scaled square). -/
def squareConst : ℕ := 13306513097844322492

/-- `7359186146747302452 = round(2^64 / √(2π))` (`draw_pair`, scale). -/
def scaleConst : ℕ := 7359186146747302452

/-! ### The interval layouts -/

/-- `STARTS_512` / `STARTS_1024`: interval `j` covers the cells `starts j … starts (j+1) - 1` of
64 prefixes each (`starts j = j` for `j ≤ 22`; the last interval ends at cell `16383`). -/
def startsList : Degree → List ℕ
  | .n512 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
      24, 28, 39, 66, 129, 266, 540, 1045, 1904, 3250, 5194, 7837, 11603]
  | .n1024 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
      24, 29, 42, 73, 144, 294, 587, 1116, 2001, 3369, 5322, 7965, 11708]

/-- Start cell of interval `j` (`16384`, the end of the cell range, for `j = 36`). -/
def starts (deg : Degree) (j : ℕ) : ℕ := (startsList deg).getD j 16384

/-- Number of cells of interval `j < 36`. -/
def cellCount (deg : Degree) (j : ℕ) : ℕ := starts deg (j + 1) - starts deg j

/-- The interval of a 20-bit prefix as `descriptor` computes it: `min(cell, 22)` plus the number of
`i ∈ [23, 36)` with `starts i ≤ cell`, `cell = prefix / 64`. (`Cert.DirectDecoder`: this is the
largest `j` with `64 · starts j ≤ prefix`.) -/
def cellIndex (deg : Degree) («prefix» : ℕ) : ℕ :=
  min («prefix» / 64) 22 + ((List.range 13).filter fun i => starts deg (23 + i) ≤ «prefix» / 64).length

/-- The row of a prefix inside its interval (descriptor bits 0-19). -/
def cellRow (deg : Degree) («prefix» : ℕ) : ℕ := «prefix» - 64 * starts deg (cellIndex deg «prefix»)

/-! ### Blocks -/

/-- One public block of sampler bytes. -/
abbrev Block376 := Fin 376 → Fin 256

namespace Block376

/-- Byte `i` of the block (`0` past the end). -/
def byte (b : Block376) (i : ℕ) : ℕ := if h : i < 376 then (b ⟨i, h⟩ : ℕ) else 0

/-- The first 376 bytes of a byte stream (missing bytes read as `0`, bytes taken mod 256). -/
def ofList (l : List ℕ) : Block376 := fun i => ⟨l.getD i 0 % 256, Nat.mod_lt _ (by norm_num)⟩

/-- Little-endian value of the `len` bytes starting at `start` (`u64::from_le_bytes`). -/
def le (b : Block376) (start len : ℕ) : ℕ :=
  Storage.leValue ((List.range len).map fun j => b.byte (start + j))

/-- The five-byte prefix group of pair slot `slot` (`decode_block`: bytes `5 slot … 5 slot + 4`). -/
def prefixGroup (b : Block376) (slot : ℕ) : ℕ := b.le (slot % 64 * 5) 5

/-- Reserve word `i < 7` (`reserve`: `PREFIX_BYTES + 8 i`, all 64 bits). -/
def suffixWord (b : Block376) (i : ℕ) : ℕ := b.le (prefixBytes + 8 * i) 8

end Block376

/-- Little-endian values of byte lists are below `256^length`. -/
theorem leValue_lt : ∀ l : List ℕ, (∀ x ∈ l, x < 256) → Storage.leValue l < 256 ^ l.length
  | [], _ => by simp [Storage.leValue]
  | x :: xs, h => by
    have hx := h x (by simp)
    have ih := leValue_lt xs fun y hy => h y (by simp [hy])
    simp only [Storage.leValue, List.length_cons, pow_succ]
    generalize 256 ^ xs.length = P at ih ⊢
    omega

theorem byte_lt (b : Block376) (i : ℕ) : b.byte i < 256 := by
  unfold Block376.byte; split_ifs
  · exact (b _).isLt
  · norm_num

theorem le_lt (b : Block376) (start len : ℕ) : b.le start len < 256 ^ len := by
  have h := leValue_lt ((List.range len).map fun j => b.byte (start + j)) (by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact byte_lt b _)
  simpa [Block376.le] using h

theorem prefixGroup_lt (b : Block376) (slot : ℕ) : b.prefixGroup slot < 2 ^ 40 := by
  have := le_lt b (slot % 64 * 5) 5
  unfold Block376.prefixGroup; norm_num at this ⊢; omega

theorem suffixWord_lt (b : Block376) (i : ℕ) : b.suffixWord i < 2 ^ 64 := by
  have := le_lt b (prefixBytes + 8 * i) 8
  unfold Block376.suffixWord; norm_num at this ⊢; omega

/-- Prefixes of the 128 draws and the seven reserve words. -/
abbrev Prefixes128 := Fin 128 → Fin (2 ^ 20)
abbrev Suffixes7 := Fin 7 → Fin (2 ^ 64)

/-- Prefix of draw `j < 128`: the low (even `j`) or high (odd `j`) 20 bits of group `j / 2`
(`decode_block`: `prefixes & 0xfffff`, `prefixes >> 20`). -/
def prefixOf (b : Block376) (j : ℕ) : ℕ :=
  if j % 2 = 0 then b.prefixGroup (j / 2) % 2 ^ 20 else b.prefixGroup (j / 2) / 2 ^ 20

theorem prefixOf_lt (b : Block376) (j : ℕ) : prefixOf b j < 2 ^ 20 := by
  unfold prefixOf; split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · have := prefixGroup_lt b (j / 2)
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; norm_num at this ⊢; omega

/-- **The decoder.** 5-byte little-endian groups give two 20-bit prefixes (low, then high); the
following seven 8-byte words are the reserve words. -/
def decodeBlock (b : Block376) : Prefixes128 × Suffixes7 :=
  (fun j => ⟨prefixOf b j, prefixOf_lt b j⟩, fun i => ⟨b.suffixWord i, suffixWord_lt b i⟩)

/-! ### Integer specification of `direct_group.rs` -/

/-- `high_product(a, b) = ⌊a b / 2^64⌋`. -/
def highProduct (a b : ℕ) : ℕ := a * b / 2 ^ 64

/-- Five Q64 squarings (`weight = high_product(weight, weight)` five times). -/
def squareFive (w : ℕ) : ℕ :=
  let w1 := highProduct w w
  let w2 := highProduct w1 w1
  let w3 := highProduct w2 w2
  let w4 := highProduct w3 w3
  highProduct w4 w4

/-- `endpoint(distance, scaled_square, scale)`: the 84-bit endpoint `W = 2^64 hi + lo` of the
interval of the noncentral integer at `distance` (units `2^-58`). `y` (Q52) has integer part
`power` and fraction `t`; `weight ≈ 2^64 · 2^-t` (degree-5 polynomial for `2^(-t/32)`, five
squarings); `mass = ⌊scale · weight / 2^64⌋`; `W = ⌊mass · 2^(20 - power)⌋`: `hi` = wrapping shift by
`power + 44` masked to `power < 20`, `lo` = wrapping shift left by `20 - power` (`power < 20`) or
right by `power - 20`, masked to `power < 84`; the code's `mass` is a `u64`, so the reduction
`% 2^64` of `lo` is the identity on its values. -/
def endpoint (distance scaledSquare scale : ℕ) : ℕ × ℕ :=
  let y := highProduct (highProduct distance distance) scaledSquare
  let power := y / 2 ^ 52
  let fraction := y * 2 ^ 12 % 2 ^ 64
  let q0 := 18446744073709550324 - highProduct fraction 399572145162490215
  let q2 := 4327536027821671 - highProduct fraction 31246030782652
  let q4 := 169195038448 - highProduct fraction 725120990
  let square := highProduct fraction fraction
  let weight := q0 + highProduct square (q2 + highProduct square q4)
  let mass := highProduct scale (squareFive weight)
  let hi := if power < 20 then mass / 2 ^ (power + 44) else 0
  let lo := if power < 20 then mass * 2 ^ (20 - power) % 2 ^ 64
    else if power < 84 then mass / 2 ^ (power - 20) % 2 ^ 64 else 0
  (hi, lo)

/-- `reserve(bytes, used)`: reserve word number `used`; the all-ones word `2^64 - 1` once the seven
words are spent. -/
def reserve (b : Block376) (used : ℕ) : ℕ :=
  if used < suffixCount then b.suffixWord used else reserveSentinel

/-- Common parameters of a pair (`draw_pair`). -/
def scaledSquareOf (width : ℕ) : ℕ := highProduct (highProduct width width) squareConst

def scaleOf (width : ℕ) : ℕ := highProduct width scaleConst

/-- **One draw for a given reserve value** (`draw_one` with `suffix` = the value of `reserve`): the
returned `i32` and whether the prefix hit the endpoint row exactly (`row == hi`, the boundary prefix that
spends a reserve word). The center word `center` is the fractional part of the center
(`c = center / 2^64`); `flip` is the nearest integer `m` (ties up). An accepted offset gives
`m ± radius` (toward the center if `near`); otherwise the draw returns `m`. -/
def oneCore (deg : Degree) (center «prefix» scaledSquare scale suffix : ℕ) : ℤ × Bool :=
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
  ((flip : ℤ) + (1 - 2 * ((flip ^^^ (1 - near) : ℕ) : ℤ)) * (offset : ℤ), decide (rel = hi))

/-- **`draw_one`**: output and the updated counter `used + [row = hi]` (also when `lo = 0`, and also
after the seventh boundary prefix). -/
def one (deg : Degree) (center «prefix» scaledSquare scale : ℕ) (b : Block376) (used : ℕ) : ℤ × ℕ :=
  let r := oneCore deg center «prefix» scaledSquare scale (reserve b used)
  (r.1, used + if r.2 then 1 else 0)

/-- **`draw_pair`**: the two outputs and the counter after both draws (prefixes `2 slot`,
`2 slot + 1` of the block, through their descriptors). -/
def pair (deg : Degree) (width c0 c1 slot : ℕ) (b : Block376) (used : ℕ) : (ℤ × ℤ) × ℕ :=
  let r0 := one deg c0 (prefixOf b (2 * (slot % 64))) (scaledSquareOf width) (scaleOf width) b used
  let r1 := one deg c1 (prefixOf b (2 * (slot % 64) + 1)) (scaledSquareOf width) (scaleOf width) b r0.2
  ((r0.1, r1.1), r1.2)

/-- **`LeafGroup::draw`** on the block `fresh` read at slot 0: the block and counter after the
call, and the two outputs. -/
def groupDraw (deg : Degree) (b : Block376) (used : ℕ) (fresh : Block376) (width c0 c1 slot : ℕ) :
    (ℤ × ℤ) × Block376 × ℕ :=
  let b' := if slot = 0 then fresh else b
  let u := if slot = 0 then 0 else used
  let r := pair deg width c0 c1 slot b' u
  (r.1, b', r.2)

/-! ### A block under an adaptive policy -/

/-- Public inputs of one pair: the stored isigma word (`inv`, leaf word) and the two center
words (fractional parts, Q64). -/
structure PairInput where
  isigma : ℕ
  c0 : ℕ
  c1 : ℕ

/-- An in-block policy: the inputs of pair `t` as a function of the `2t` outputs of the block so
far (the earlier blocks and the key are fixed parameters of the policy). -/
abbrev Policy := List ℤ → PairInput

/-- `t` pairs of a block from a zero counter: outputs in draw order and the counter. -/
def runSteps (deg : Degree) (π : Policy) (b : Block376) : ℕ → List ℤ × ℕ
  | 0 => ([], 0)
  | t + 1 =>
    let s := runSteps deg π b t
    let p := π s.1
    let r := pair deg p.isigma p.c0 p.c1 t b s.2
    (s.1 ++ [r.1.1, r.1.2], r.2)

/-- **The 128 outputs of a block** (slots `0 … 63`, counter reset at slot 0). -/
def runBlock (deg : Degree) (π : Policy) (b : Block376) : List ℤ := (runSteps deg π b 64).1

theorem runSteps_length (deg : Degree) (π : Policy) (b : Block376) :
    ∀ t, (runSteps deg π b t).1.length = 2 * t
  | 0 => rfl
  | t + 1 => by
    simp only [runSteps, List.length_append, runSteps_length deg π b t, List.length_cons,
      List.length_nil]
    ring

theorem runBlock_length (deg : Degree) (π : Policy) (b : Block376) :
    (runBlock deg π b).length = 128 := by
  simp [runBlock, runSteps_length]

/-! ### The exact kernel -/

/-- Number of fresh reserve words left after `used` boundary prefixes (saturated). -/
def remaining (used : ℕ) : ℕ := suffixCount - min used suffixCount

/-- Isigma word and center word of the draw that follows the outputs `prev` (draw number
`prev.length`): the pair's inputs are fixed by the outputs before the pair. -/
def drawParams (π : Policy) (prev : List ℤ) : ℕ × ℕ :=
  let p := π (prev.take (prev.length - prev.length % 2))
  (p.isigma, if prev.length % 2 = 0 then p.c0 else p.c1)

instance : NeZero (2 ^ 20 : ℕ) := ⟨by norm_num⟩
instance : NeZero (2 ^ 64 : ℕ) := ⟨by norm_num⟩

open scoped ENNReal in
/-- The uniform distribution on a finite nonempty type. -/
noncomputable def uniformPMF (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => ((Fintype.card α : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _))

/-- **The kernel `K deg (h, k)`** of one draw with parameters `h = (isigma, center word)` and `k`
remaining reserve words: the distribution of (output, remaining words afterwards).
* `k = 0`: a uniform 20-bit prefix; the reserve value is the all-ones word; `k` stays `0`.
* `k > 0`: a uniform prefix and an independent uniform 64-bit reserve word (revealed only if
  used); `k` decreases exactly on a boundary prefix `row = hi`. -/
noncomputable def K (deg : Degree) (h : ℕ × ℕ) (k : ℕ) : PMF (ℤ × ℕ) :=
  if k = 0 then
    (uniformPMF (Fin (2 ^ 20))).map fun p =>
      ((oneCore deg h.2 p (scaledSquareOf h.1) (scaleOf h.1) reserveSentinel).1, 0)
  else
    (uniformPMF (Fin (2 ^ 20) × Fin (2 ^ 64))).map fun ps =>
      let r := oneCore deg h.2 ps.1 (scaledSquareOf h.1) (scaleOf h.1) ps.2
      (r.1, if r.2 then k - 1 else k)

/-- Hidden-state kernel on paths of (output, remaining words): parameters from the outputs so
far, `k` from the last step (`7` at the start of the block). -/
noncomputable def blockKernel (deg : Degree) (π : Policy) : PathDist.Kernel (ℤ × ℕ) := fun pre =>
  K deg (drawParams π (pre.map Prod.fst)) ((pre.getLast?.map Prod.snd).getD suffixCount)

/-- **The block distribution**: 128-step sequential composition of `K` with the hidden `k` forgotten. -/
noncomputable def blockDist (deg : Degree) (π : Policy) : PMF (List ℤ) :=
  (PathDist.seqDist (blockKernel deg π) positions []).map (List.map Prod.fst)

/-- Uniform distribution of a block of sampler bytes. -/
noncomputable def uniformBlock : PMF Block376 := uniformPMF Block376

/-! ### Sanity lemmas -/

theorem out_formula_mem (flip near offset : ℕ) (hf : flip ≤ 1) (hn : near ≤ 1) (ho : offset ≤ 18) :
    -18 ≤ (flip : ℤ) + (1 - 2 * ((flip ^^^ (1 - near) : ℕ) : ℤ)) * (offset : ℤ) ∧
      (flip : ℤ) + (1 - 2 * ((flip ^^^ (1 - near) : ℕ) : ℤ)) * (offset : ℤ) ≤ 19 := by
  interval_cases flip <;> interval_cases near <;> simp <;> omega

/-- The 37 possible outputs of a draw lie in `[-18, 19]` (inside the forty offsets `[-19, 20]`). -/
theorem oneCore_out_mem (deg : Degree) (center «prefix» ss sc suffix : ℕ) (hc : center < 2 ^ 64) :
    -18 ≤ (oneCore deg center «prefix» ss sc suffix).1 ∧
      (oneCore deg center «prefix» ss sc suffix).1 ≤ 19 := by
  have hflip : center / 2 ^ 63 ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]; omega
  dsimp only [oneCore]
  refine out_formula_mem _ _ _ hflip (by omega) ?_
  split_ifs <;> omega

theorem one_used (deg : Degree) (center «prefix» ss sc : ℕ) (b : Block376) (used : ℕ) :
    used ≤ (one deg center «prefix» ss sc b used).2 ∧
      (one deg center «prefix» ss sc b used).2 ≤ used + 1 := by
  simp only [one]; split_ifs <;> omega

end FalconQ64.Spec.DirectGroup
