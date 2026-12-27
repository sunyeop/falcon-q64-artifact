/-
The independent algorithm in the full paper, for a signed Q64 center.
The input is a single integer U in [0, 2^80).  The proof connects the
paper's interval, neighbor, distance and cutoff to the two-word kernel.
-/
import FalconQ64.Math.IndependentCellRounding
import FalconQ64.Math.DirectEndpoint
import FalconQ64.Math.InjectiveDivergence

set_option autoImplicit false

namespace FalconQ64.Math.IndependentLeafAlgorithm

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.DirectGroup (uniformPMF starts highProduct scaledSquareOf scaleOf endpointMass)
open FalconQ64.Cert.DirectDecoder (cellIdx cellIdx_spec starts_mono)
open FalconQ64.Math.DirectCellMass (centreOf flip_le dOf distOf cellOut cellOut_formula)
open FalconQ64.Math.IndependentCellMass (cellEnd80 cellW80)

def intPart (c : ℤ) := c / 2 ^ 64
def fraction (c : ℤ) := (c % 2 ^ 64).toNat
def nearest (c : ℤ) := (c + 2 ^ 63) / 2 ^ 64

theorem fraction_lt (c : ℤ) : fraction c < 2 ^ 64 := by
  unfold fraction
  omega

theorem nearest_floor (c : ℤ) : ⌊(c : ℝ) / 2 ^ 64 + 1 / 2⌋ = nearest c := by
  have hl : nearest c * 2 ^ 64 ≤ c + 2 ^ 63 := by unfold nearest; omega
  have hu : c + 2 ^ 63 < (nearest c + 1) * 2 ^ 64 := by unfold nearest; omega
  have hl' : (nearest c : ℝ) * 2 ^ 64 ≤ (c : ℝ) + 2 ^ 63 := by exact_mod_cast hl
  have hu' : (c : ℝ) + 2 ^ 63 < ((nearest c : ℝ) + 1) * 2 ^ 64 := by exact_mod_cast hu
  rw [Int.floor_eq_iff]
  constructor <;> linarith only [hl', hu']

theorem nearest_eq (c : ℤ) : nearest c = intPart c + centreOf (fraction c) := by
  unfold nearest intPart centreOf fraction
  omega

theorem orientation (c : ℤ) : 2 ^ 64 * nearest c ≤ c ↔ fraction c / 2 ^ 63 = 0 := by
  unfold nearest fraction
  omega

/-- The algorithm's interval index, recovered from the upper 14 bits of P. -/
def interval (deg : Degree) (p : ℕ) := cellIdx deg (p / 4)

theorem interval_max (deg : Degree) (p : ℕ) (hp : p < 2 ^ 16) :
    IsGreatest {i : ℕ | i < 36 ∧ starts deg i ≤ p / 4} (interval deg p) := by
  obtain ⟨hi, hlo, hhi⟩ := cellIdx_spec deg (p / 4) (by omega)
  refine ⟨⟨hi, hlo⟩, ?_⟩
  intro i h
  by_contra! hgt
  have hm := starts_mono deg (show interval deg p + 1 ≤ i from hgt) (le_of_lt h.1)
  exact hhi.not_ge (hm.trans h.2)

theorem interval_eq (deg : Degree) (p : ℕ) : interval deg p = cellIndex deg p := by
  unfold interval cellIndex
  rw [Cert.DirectDecoder.cellIndex_eq, show p * 16 / 64 = p / 4 by omega]

/-- Displacement before reflection around the rounded center. -/
def signedStep (j : ℕ) : ℤ := (-1 : ℤ) ^ (j + 1) * ((18 - j / 2 : ℕ) : ℤ)

def neighbor (c : ℤ) (j : ℕ) : ℤ :=
  if 2 ^ 64 * nearest c ≤ c then nearest c + signedStep j else nearest c - signedStep j

theorem signedStep_eq (j : ℕ) : signedStep j =
    if j % 2 = 0 then -((18 - j / 2 : ℕ) : ℤ) else ((18 - j / 2 : ℕ) : ℤ) := by
  unfold signedStep
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have hp : (-1 : ℤ) ^ (j + 1) = -1 := Odd.neg_one_pow ⟨j / 2, by omega⟩
    simp [h, hp]
  · have hp : (-1 : ℤ) ^ (j + 1) = 1 := Even.neg_one_pow ⟨j / 2 + 1, by omega⟩
    simp [h, hp]

theorem neighbor_eq (c : ℤ) (j : ℕ) :
    neighbor c j = intPart c + cellOut (fraction c) j := by
  have hf := flip_le _ (fraction_lt c)
  rw [neighbor, if_congr (orientation c) rfl rfl, nearest_eq, signedStep_eq,
    cellOut_formula _ _ hf]
  split_ifs <;> omega

/-- Algorithm Weight, lines 1 and 2, specialized to the signed Q64 scale. -/
def distance (c z : ℤ) : ℕ :=
  let m := nearest c
  let d := if 2 ^ 64 * m ≤ c then z - m else m - z
  let c₀ := (c - 2 ^ 64 * m).natAbs
  (2 ^ 58 * d - ((c₀ / 2 ^ 6 : ℕ) : ℤ)).natAbs

theorem distance_eq (c : ℤ) (j : ℕ) (hj : j < 36) :
    distance c (neighbor c j) = distOf (fraction c) j := by
  have hc : (c - 2 ^ 64 * nearest c).natAbs = dOf (fraction c) := by
    unfold dOf fraction nearest
    split_ifs <;> omega
  have hd : (if 2 ^ 64 * nearest c ≤ c then neighbor c j - nearest c
      else nearest c - neighbor c j) = signedStep j := by
    unfold neighbor
    split_ifs <;> omega
  simp only [distance, hd, hc, signedStep_eq]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have he := DirectEndpoint.distOf_far _ _ (fraction_lt c) hj h
    rw [ite_eq_left h]
    omega
  · have he := DirectEndpoint.distOf_near _ _ (fraction_lt c) hj h
    rw [ite_eq_right (by omega)]
    omega

/-- The unbounded natural-number floor of the shifted Q64 mass. -/
def weight16 (w : ℕ) (c z : ℤ) : ℕ :=
  let d := distance c z
  let x := highProduct (highProduct d d) (scaledSquareOf w)
  endpointMass x (scaleOf w) * 2 ^ 16 / 2 ^ (x / 2 ^ 52)

theorem weight16_eq (w : ℕ) (c : ℤ) (j : ℕ) (hj : j < 36) (hw : w < 2 ^ 64) :
    weight16 w c (neighbor c j) = cellW80 w (fraction c) j := by
  simp only [weight16, distance_eq c j hj]
  exact (DirectGroup.splitCutoff_word 16 _ _ (by norm_num)
    (DirectGroup.endpointMass_lt _ _ (scaleOf_lt w hw))).symm

/-- The independent 80-bit algorithm, using a signed center c/2^64. -/
def draw80 (deg : Degree) (w : ℕ) (c : ℤ) (u : Fin (2 ^ 80)) : ℤ :=
  let p := u.val / 2 ^ 64
  let r := u.val % 2 ^ 64
  let j := interval deg p
  let rel := p - 4 * starts deg j
  let z := neighbor c j
  let W := weight16 w c z
  let t := W / 2 ^ 64
  let s := W % 2 ^ 64
  if rel < t ∨ (rel = t ∧ r < s) then z else nearest c

theorem draw80_pack (deg : Degree) (w : ℕ) (c : ℤ) (x : Input80) (hw : w < 2 ^ 64) :
    draw80 deg w c (pack80 x) = intPart c + drawInput deg (w, fraction c) x := by
  have hp : (pack80 x).val / 2 ^ 64 = x.1.val := by rw [pack80_val]; omega
  have hr : (pack80 x).val % 2 ^ 64 = x.2.val := by rw [pack80_val]; omega
  have hj : cellIndex deg x.1.val < 36 := DirectCellMass.cellIndex_lt _ _
  let j := cellIndex deg x.1.val
  let ep := cellEnd80 w (fraction c) j
  have hlo : ep.2 < 2 ^ 64 := DirectGroup.endpointAt_lo_lt 16 _ _ _
  have ht : cellW80 w (fraction c) j / 2 ^ 64 = ep.1 := by
    change (2 ^ 64 * ep.1 + ep.2) / 2 ^ 64 = ep.1
    omega
  have hs : cellW80 w (fraction c) j % 2 ^ 64 = ep.2 := by
    change (2 ^ 64 * ep.1 + ep.2) % 2 ^ 64 = ep.2
    omega
  simp only [draw80, hp, hr, interval_eq, weight16_eq w c _ hj hw]
  rw [ht, hs, neighbor_eq, nearest_eq, IndependentCellMass.drawInput_eq]
  simp only [IndependentCellMass.hit, cellRow, ep, j]
  split_ifs with h
  · exact congrArg (fun z => intPart c + z) (ite_eq_left h).symm
  · exact congrArg (fun z => intPart c + z) (ite_eq_right h).symm

noncomputable def inputLaw (deg : Degree) (w : ℕ) (c : ℤ) : PMF ℤ :=
  (uniformPMF (Fin (2 ^ 80))).map (draw80 deg w c)

private theorem packed_map {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) (f : β → ℤ) (g : α → ℤ) (shift : ℤ → ℤ) (h : ∀ x, f (e x) = shift (g x)) :
    (uniformPMF β).map f = ((uniformPMF α).map g).map shift := by
  rw [← DirectBlockDist.uniformPMF_map_equiv e, PMF.map_comp, PMF.map_comp]
  exact congrArg (fun k => (uniformPMF α).map k) (show f ∘ e = shift ∘ g from funext h)

/-- Marginalizing the uniform packed input gives the same law as the two-word
implementation followed by adding the integer part of the center. -/
theorem inputLaw_eq (deg : Degree) (w : ℕ) (c : ℤ) (hw : w < 2 ^ 64) :
    inputLaw deg w c = (K deg (w, fraction c)).map (fun z => intPart c + z) := by
  exact packed_map pack80 (draw80 deg w c) (drawInput deg (w, fraction c))
    (fun z => intPart c + z) (fun x => draw80_pack deg w c x hw)

end FalconQ64.Math.IndependentLeafAlgorithm
