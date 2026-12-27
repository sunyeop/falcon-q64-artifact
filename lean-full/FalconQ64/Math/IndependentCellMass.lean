/-
Exact masses of the independent 80-bit sampler.
Packing the input sends each noncentral output's preimage to a single
half-open interval. Its length is the shared 84-bit cutoff divided by 16,
rounded down. The center takes the remaining probability.
-/
import FalconQ64.Spec.IndependentDist
import FalconQ64.Math.DirectCellMass

set_option autoImplicit false

namespace FalconQ64.Math.IndependentCellMass

open FalconQ64.Spec FalconQ64.Spec.IndependentGroup FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectGroup (starts cellCount scaledSquareOf scaleOf)
open FalconQ64.Math.DirectCellMass (centreOf distOf cellOut cellIdx cellW Wz EndpointFits
  cellOut_spec cellIdx_spec cellOut_inj cellIndex_lt cell_end_le dens_map_uniform sum_cell)
open FalconQ64.Cert.DirectDecoder (cellIndex_eq_iff starts_lt_succ)

/-- The first packed input in interval i. -/
def start80 (deg : Degree) (i : ℕ) : ℕ := 2 ^ 66 * starts deg i

/-- The physical word pair representing the independent cutoff. -/
def cellEnd80 (w C i : ℕ) : ℕ × ℕ := endpoint (distOf C i) (scaledSquareOf w) (scaleOf w)

def cellW80 (w C i : ℕ) : ℕ := 2 ^ 64 * (cellEnd80 w C i).1 + (cellEnd80 w C i).2

theorem cellW80_eq (w C i : ℕ) (hw : w < 2 ^ 64) :
    cellW80 w C i = cellW w C i / 16 :=
  DirectGroup.endpointAt_16_word _ _ _ (scaleOf_lt w hw)

def hit (w C i rel s : ℕ) : Prop :=
  rel < (cellEnd80 w C i).1 ∨ (rel = (cellEnd80 w C i).1 ∧ s < (cellEnd80 w C i).2)

instance (w C i rel s : ℕ) : Decidable (hit w C i rel s) := by
  unfold hit
  infer_instance

theorem drawInput_eq (deg : Degree) (w C : ℕ) (x : Input80) :
    drawInput deg (w, C) x =
      if hit w C (cellIndex deg x.1) (cellRow deg x.1) x.2
      then cellOut C (cellIndex deg x.1) else centreOf C := by
  let j := cellIndex deg x.1
  let r := cellRow deg x.1
  let ep := cellEnd80 w C j
  change centreOf C +
      (1 - 2 * (((C / 2 ^ 63) ^^^ (1 - j % 2) : ℕ) : ℤ)) *
      ((if (decide (r < ep.1) || (decide (r = ep.1) && decide (x.2.val < ep.2))) = true
          then 18 - j / 2 else 0 : ℕ) : ℤ) = _
  by_cases h : hit w C j r x.2
  · rw [ite_eq_left h]
    have hb : (decide (r < ep.1) || (decide (r = ep.1) && decide (x.2.val < ep.2))) = true := by
      simpa only [hit, ep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h
    rw [ite_eq_left hb]
    rfl
  · rw [ite_eq_right h]
    have hb : ¬ (decide (r < ep.1) || (decide (r = ep.1) && decide (x.2.val < ep.2))) = true := by
      simpa only [hit, ep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h
    rw [ite_eq_right hb]
    simp

/-- A lexicographic comparison is exactly a half-open interval of packed inputs.
The endpoint may equal the capacity. In that case its low word is zero. -/
theorem lex_interval (a b p s hi lo : ℕ) (hs : s < 2 ^ 64) (hlo : lo < 2 ^ 64)
    (hfit : 2 ^ 66 * a + (2 ^ 64 * hi + lo) ≤ 2 ^ 66 * b) :
    (64 * a ≤ p * 16 ∧ p * 16 < 64 * b) ∧
      (p - 4 * a < hi ∨ (p - 4 * a = hi ∧ s < lo)) ↔
    2 ^ 66 * a ≤ 2 ^ 64 * p + s ∧ 2 ^ 64 * p + s < 2 ^ 66 * a + (2 ^ 64 * hi + lo) := by
  omega

theorem fits80 (deg : Degree) (w C i : ℕ) (hi : i < 36) (hw : w < 2 ^ 64)
    (hfit : EndpointFits deg w C) :
    start80 deg i + cellW80 w C i ≤ start80 deg (i + 1) ∧ start80 deg (i + 1) ≤ 2 ^ 80 := by
  have hW := hfit i hi
  have hm := starts_lt_succ deg i hi
  have hend := cell_end_le deg i hi
  unfold cellCount at hW hend
  rw [cellW80_eq _ _ _ hw]
  unfold start80
  omega

theorem drawInput_iff (deg : Degree) (w C i : ℕ) (x : Input80) (hC : C < 2 ^ 64)
    (hi : i < 36) :
    drawInput deg (w, C) x = cellOut C i ↔
      (64 * starts deg i ≤ x.1.val * 16 ∧ x.1.val * 16 < 64 * starts deg (i + 1)) ∧
      hit w C i (x.1.val - 4 * starts deg i) x.2.val := by
  have hidx : cellIndex deg x.1 = i ↔
      64 * starts deg i ≤ x.1.val * 16 ∧ x.1.val * 16 < 64 * starts deg (i + 1) :=
    cellIndex_eq_iff deg _ i (by have := x.1.isLt; omega) hi
  have hj : cellIndex deg x.1 < 36 := cellIndex_lt _ _
  rw [drawInput_eq, ← hidx]
  unfold cellRow
  generalize cellIndex deg x.1 = j at hj
  split_ifs with ht
  · constructor
    · intro he
      have hji := cellOut_inj C hC hj hi he
      subst hji
      exact ⟨rfl, ht⟩
    · rintro ⟨rfl, -⟩
      rfl
  · constructor
    · exact fun he => absurd he.symm (cellOut_spec C i hC hi).1
    · rintro ⟨rfl, h⟩
      exact absurd h ht

/-- For every noncentral integer the preimage is a contiguous range. -/
theorem packed_iff (deg : Degree) (w C i : ℕ) (x : Input80) (hC : C < 2 ^ 64)
    (hi : i < 36) (hw : w < 2 ^ 64) (hfit : EndpointFits deg w C) :
    drawInput deg (w, C) x = cellOut C i ↔
      start80 deg i ≤ (pack80 x).val ∧ (pack80 x).val < start80 deg i + cellW80 w C i := by
  rw [drawInput_iff deg w C i x hC hi, pack80_val]
  exact lex_interval (starts deg i) (starts deg (i + 1)) _ _ (cellEnd80 w C i).1
    (cellEnd80 w C i).2 x.2.isLt (DirectGroup.endpointAt_lo_lt 16 _ _ _)
    (fits80 deg w C i hi hw hfit).1

theorem count_interval (a L : ℕ) (h : a + L ≤ 2 ^ 80) :
    (∑ x : Input80, if a ≤ (pack80 x).val ∧ (pack80 x).val < a + L then 1 else 0) = L := by
  let f (t : ℕ) := if a ≤ t ∧ t < a + L then 1 else 0
  calc
    _ = ∑ y : Fin (2 ^ 80), f y.val := Equiv.sum_comp pack80 (fun y => f y.val)
    _ = ∑ y ∈ Finset.range (2 ^ 80), f y := Fin.sum_univ_eq_sum_range f _
    _ = ∑ _ ∈ Finset.range L, (1 : ℕ) := sum_cell a L (2 ^ 80) h (fun _ => 1)
    _ = L := by simp

theorem count_cell (deg : Degree) (w C i : ℕ) (hC : C < 2 ^ 64)
    (hi : i < 36) (hw : w < 2 ^ 64) (hfit : EndpointFits deg w C) :
    (∑ x : Input80, if drawInput deg (w, C) x = cellOut C i then 1 else 0) = cellW80 w C i := by
  obtain ⟨h1, h2⟩ := fits80 deg w C i hi hw hfit
  refine Eq.trans ?_ (count_interval _ _ (h1.trans h2))
  exact Finset.sum_congr rfl fun x _ =>
    if_congr (packed_iff deg w C i x hC hi hw hfit) rfl rfl

/-- The law at each noncentral output is a multiple of 2⁻⁸⁰. -/
theorem mass_idx (deg : Degree) (w C i : ℕ) (hC : C < 2 ^ 64)
    (hi : i < 36) (hw : w < 2 ^ 64) (hfit : EndpointFits deg w C) :
    dens (K deg (w, C)) (cellOut C i) = (cellW80 w C i : ℝ) / 2 ^ 80 := by
  rw [K, dens_map_uniform, count_cell deg w C i hC hi hw hfit]
  simp only [Fintype.card_prod, Fintype.card_fin]
  norm_num

theorem mass (deg : Degree) (w C : ℕ) (hC : C < 2 ^ 64)
    (hw : w < 2 ^ 64) (hfit : EndpointFits deg w C)
    (z : ℤ) (h0 : z ≠ centreOf C) (h1 : centreOf C - 18 ≤ z) (h2 : z ≤ centreOf C + 18) :
    dens (K deg (w, C)) z = ((Wz w C z / 16 : ℕ) : ℝ) / 2 ^ 80 := by
  obtain ⟨hi, hz⟩ := cellIdx_spec C hC z h0 h1 h2
  have hm := mass_idx deg w C _ hC hi hw hfit
  rw [hz, cellW80_eq _ _ _ hw] at hm
  exact hm

theorem drawInput_range (deg : Degree) (w C : ℕ) (x : Input80) (hC : C < 2 ^ 64) :
    centreOf C - 18 ≤ drawInput deg (w, C) x ∧ drawInput deg (w, C) x ≤ centreOf C + 18 := by
  rw [drawInput_eq]
  split
  · have h := cellOut_spec C (cellIndex deg x.1) hC (cellIndex_lt _ _)
    exact ⟨h.2.1, h.2.2.1⟩
  · omega

end FalconQ64.Math.IndependentCellMass
