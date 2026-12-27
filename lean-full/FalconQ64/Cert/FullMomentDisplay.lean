/-
Appendix C.4 and check80.py. A terminal rectangle has a real upper
bound for the centered moment, before any interval rounding. The largest
such bound divided by β - 1 and expressed in units of 2^(-81) nats
lies strictly inside the claimed six-place rounding interval.

The lower witness concerns that analytic upper bound on a rectangle.
It does not give a lower bound on sampling error.
-/
import FalconQ64.Cert.FullMoment

set_option autoImplicit false

namespace FalconQ64.Cert.FullMoment.Display

open FalconQ64.Spec FalconQ64.Math.FullLeaf
open FalconQ64.Cert.Online (boxScale)
open DirectMoment (In Tree boxScale_posR)
open Circuit

noncomputable section

def corners (n : ℕ) : Tree → ℕ → ℕ → ℕ → ℕ → List In
  | .leaf, vl, vh, dl, dh => [⟨n, envelopeLimit, vl, vh, dl, dh⟩]
  | .splitV l r, vl, vh, dl, dh =>
    corners n l vl ((vl+vh)/2) dl dh ++ corners n r ((vl+vh)/2) vh dl dh
  | .splitD l r, vl, vh, dl, dh =>
    corners n l vl vh dl ((dl+dh)/2) ++ corners n r vl vh ((dl+dh)/2) dh

def windows (deg : Degree) (t : Tree) : List In :=
  corners (betaN deg) t ((isigmaBounds deg).1 * 2 ^ 26)
    ((isigmaBounds deg).2 * 2 ^ 26) 0 (2 ^ 39)

/-- The real expression in the leaf-box inequality divided by β−1.
One unit of the display is 2^(-81) nats. -/
def value (bits : ℕ) (p : In) : ℝ := total p.n bits (toWindow p) * 2 ^ 81 / (p.n - 1 : ℝ)

def upper (bits c : ℕ) (p : In) : Bool :=
  valid p && (decide (p.n < 2 ^ 12) &&
  ((gapB p bits).valid && (decide (0 < (gapB p bits).low) &&
  ((totalB p bits).valid &&
    decide ((totalB p bits).high * 2 ^ 81 * 1000000 < (p.n - 1) * c * boxScale)))))

def lower (bits c : ℕ) (p : In) : Bool :=
  decide ((p.n - 1) * (c - 1) * boxScale < (totalB p bits).low * 2 ^ 81 * 1000000)

def checkDisplay (deg : Degree) (bits c : ℕ) (t : Tree) : Bool :=
  (windows deg t).all (upper bits c) && (windows deg t).any (lower bits c)

/-- Use the same integer inequality for the printed ceiling and for
the divergence bound in Proposition 2 or in the active reserve step. -/
theorem upper_check {bits c d : ℕ} {p : In} (h : upper bits c p = true)
    (hc : c ≤ d * 1000000) : check bits d p = true := by
  simp only [upper, check, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨h₁, h₂, h₃, h₄, h₅, ?_⟩
  have hk : (p.n - 1) * c * boxScale ≤ (p.n - 1) * d * boxScale * 1000000 := by
    calc
      _ ≤ (p.n - 1) * (d * 1000000) * boxScale :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right (h₆.trans_le hk)

private theorem tree_check {bits c d : ℕ} (hc : c ≤ d * 1000000) (n : ℕ)
    (t : Tree) (vl vh dl dh : ℕ)
    (h : (corners n t vl vh dl dh).all (upper bits c) = true) :
    checkTree n bits d t vl vh dl dh = true := by
  induction t generalizing vl vh dl dh with
  | leaf =>
    simp only [corners, List.all_cons, List.all_nil, Bool.and_true] at h
    exact upper_check h hc
  | splitV l r il ir =>
    simp only [corners, List.all_append, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨il _ _ _ _ h.1, ir _ _ _ _ h.2⟩
  | splitD l r il ir =>
    simp only [corners, List.all_append, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨il _ _ _ _ h.1, ir _ _ _ _ h.2⟩

theorem root_of_display {deg : Degree} {bits c d : ℕ} {t : Tree}
    (h : checkDisplay deg bits c t = true) (hc : c ≤ d * 1000000) :
    root deg bits d t = true :=
  tree_check hc _ _ _ _ _ _ (Bool.and_eq_true_iff.mp h).1

theorem value_upper {bits c : ℕ} {p : In} (h : upper bits c p = true) :
    value bits p < (c : ℝ) / 1000000 := by
  simp only [upper, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, hn, _, _, tv, hm⟩ := h
  have hw := (valid_sound p hv).1
  have hn₂ := hw.n2
  have hp : (0 : ℝ) < p.n - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < p.n by omega))
  have hc : ((totalB p bits).high : ℝ) * 2 ^ 81 * 1000000 <
      ((p.n - 1 : ℕ) : ℝ) * c * boxScale := by exact_mod_cast hm
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hc
  rw [value, ← total_val p bits hw hn, div_lt_div_iff₀ hp (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((totalB p bits).encloses tv).2 (by positivity))
    (by positivity)).trans_lt ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ boxScale_posR]
  linarith only [hc]

theorem value_lower {bits c : ℕ} {p : In} (hc : 0 < c) (h : upper bits c p = true)
    (hl : lower bits c p = true) : ((c : ℝ) - 1) / 1000000 < value bits p := by
  simp only [upper, lower, Bool.and_eq_true, decide_eq_true_eq] at h hl
  obtain ⟨hv, hn, _, _, tv, _⟩ := h
  have hw := (valid_sound p hv).1
  have hn₂ := hw.n2
  have hp : (0 : ℝ) < p.n - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < p.n by omega))
  have hm : ((p.n - 1 : ℕ) : ℝ) * ((c - 1 : ℕ) : ℝ) * boxScale <
      ((totalB p bits).low : ℝ) * 2 ^ 81 * 1000000 := by exact_mod_cast hl
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hm
  rw [value, ← total_val p bits hw hn, div_lt_div_iff₀ (by positivity) hp]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((totalB p bits).encloses tv).1 (by positivity)) (by positivity))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ boxScale_posR]
  linarith only [hm]

/-- The maximum is realized by a terminal rectangle. This checks both
directions of the strict six-decimal test in the numerical script. -/
def Rounded (deg : Degree) (bits c : ℕ) (t : Tree) : Prop :=
  ∃ p ∈ windows deg t, (∀ x ∈ windows deg t, value bits x ≤ value bits p) ∧
    ((c : ℝ) - 1) / 1000000 < value bits p ∧ value bits p < (c : ℝ) / 1000000

theorem rounded {deg : Degree} {bits c : ℕ} {t : Tree}
    (h : checkDisplay deg bits c t = true) (hc : 0 < c) : Rounded deg bits c t := by
  classical
  simp only [checkDisplay, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨ha, p, hp, hl⟩ := h
  have he : (windows deg t).toFinset.Nonempty := ⟨p, List.mem_toFinset.mpr hp⟩
  obtain ⟨x, hx, hm⟩ := Finset.exists_max_image _ (value bits) he
  have hx' := List.mem_toFinset.mp hx
  exact ⟨x, hx', fun y hy => hm y (List.mem_toFinset.mpr hy),
    (value_lower hc (ha p hp) hl).trans_le (hm p (List.mem_toFinset.mpr hp)),
    value_upper (ha x hx')⟩

end
end FalconQ64.Cert.FullMoment.Display
