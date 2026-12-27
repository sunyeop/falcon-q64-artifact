/-
The scalar squared-norm test in Appendix A.7. The order of accumulation
is arbitrary. Each nonnegative square and each addition has its own
round-to-nearest error, including the gradual-underflow allowance.
-/
import FalconQ64.Math.FullExpansionFloat

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Binary64
noncomputable section

open Q32 (Vec length length_sq)

variable {m : ℕ}

abbrev Coord (m : ℕ) := (Fin m × Bool) × Bool

def component (x : Vec m) (i : Coord m) : ℝ :=
  if i.2 then (x i.1).re else (x i.1).im

/-- Nonnegative results record sign preservation by elementary operations
on nonnegative arguments. The list is in reverse order of execution. -/
inductive Sum (x : Vec m) : List (Coord m) → ℝ → Prop where
  | nil : Sum x [] 0
  | add {l s i a t} : Sum x l s → Round (component x i ^ 2) a → 0 ≤ a →
      Round (s + a) t → 0 ≤ t → Sum x (i :: l) t

theorem Sum.nonneg {x : Vec m} {l : List (Coord m)} {s : ℝ} (h : Sum x l s) : 0 ≤ s := by
  cases h with
  | nil => exact le_rfl
  | add _ _ _ _ ht => exact ht

def energy (x : Vec m) (l : List (Coord m)) : ℝ :=
  (l.map fun i => component x i ^ 2).sum

theorem energy_nonneg (x : Vec m) (l : List (Coord m)) : 0 ≤ energy x l := by
  induction l with
  | nil => simp [energy]
  | cons i l ih =>
    change 0 ≤ component x i ^ 2 + energy x l
    exact add_nonneg (sq_nonneg _) ih

theorem Sum.lower {x : Vec m} {l : List (Coord m)} {s : ℝ} (h : Sum x l s) :
    (1 - 2 * l.length * u) * energy x l - 2 * l.length * tiny ≤ s := by
  induction h with
  | nil => simp [energy]
  | @add l s i a t hs ha h0 ht ht0 ih =>
    have hu := u_pos
    have hm : 0 ≤ 1 - u := by norm_num [u]
    have hn := tiny_pos
    unfold Round at ha ht
    rw [abs_of_nonneg (sq_nonneg (component x i))] at ha
    rw [abs_of_nonneg (add_nonneg hs.nonneg h0)] at ht
    have h1 := mul_le_mul_of_nonneg_left ih hm
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hm
    have he := energy_nonneg x l
    have h3 : 0 ≤ (l.length : ℝ) * u ^ 2 * energy x l := by positivity
    have h4 : 0 ≤ (l.length : ℝ) * u * tiny := by positivity
    have h5 : 0 ≤ u ^ 2 * component x i ^ 2 := by positivity
    have h6 : 0 ≤ (l.length : ℝ) * u * component x i ^ 2 := by positivity
    have h7 : 0 ≤ u * energy x l := by positivity
    rw [List.length_cons, show energy x (i :: l) = component x i ^ 2 + energy x l by rfl]
    push_cast
    linarith [(abs_le.mp ht).1, mul_nonneg hu.le hn.le]

def SquaredNorm (x : Vec m) (s : ℝ) : Prop :=
  ∃ l, l.Nodup ∧ (∀ i, i ∈ l) ∧ Sum x l s

theorem energy_all (x : Vec m) (l : List (Coord m)) (hn : l.Nodup) (hl : ∀ i, i ∈ l) :
    energy x l = length x ^ 2 ∧ l.length = 4 * m := by
  have hall : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (hl i))
  constructor
  · unfold energy
    rw [← List.sum_toFinset _ hn, hall, Fintype.sum_prod_type, length_sq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [component, sq]
  · rw [← List.toFinset_card_of_nodup hn, hall, Finset.card_univ]
    simp [Coord]
    ring

theorem SquaredNorm.lower {x : Vec m} {s : ℝ} (h : SquaredNorm x s) (hm : m ≤ 512) :
    (1 - 1 / 2 ^ 41) * length x ^ 2 - 4096 * tiny ≤ s := by
  obtain ⟨l, hn, hl, hs⟩ := h
  obtain ⟨h1, h2⟩ := energy_all x l hn hl
  have h3 := hs.lower
  rw [h1] at h3
  have h4 : (l.length : ℝ) ≤ 2048 := by exact_mod_cast (show l.length ≤ 2048 by omega)
  have h5 := mul_le_mul_of_nonneg_right h4 tiny_pos.le
  have h6 := mul_le_mul_of_nonneg_right h4 (mul_nonneg u_pos.le (sq_nonneg (length x)))
  unfold u at h3 h6
  linarith

end
end FalconQ64.Math.FullExpansion.Binary64
