/-
One request under a conditional distribution on the 376-byte model.
The observation can include the entire output history and the exact
number of requests so far, including requests beyond the seventh.
-/
import FalconQ64.Math.FullLeafRequests

set_option autoImplicit false

namespace FalconQ64.Math.FullLeafHistory

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.PathDist
open FullLeafRequests

def index (t : ℕ) (second : Bool) : ℕ := 2 * t + if second then 1 else 0

def input (deg : Degree) (π : Policy) (t : ℕ) (second : Bool) (b : Block376) : ℕ × ℕ :=
  let a := π (runSteps deg π b t).1
  (a.isigma, if second then a.c1 else a.c0)

/-- The first draw of pair t. -/
def firstDraw (deg : Degree) (π : Policy) (t : ℕ) (b : Block376) : ℤ × ℕ :=
  let s := runSteps deg π b t
  let a := π s.1
  one deg a.c0 (prefixOf b (2 * t)) (scaledSquareOf a.isigma) (scaleOf a.isigma) b s.2

def before (deg : Degree) (π : Policy) (t : ℕ) (second : Bool) (b : Block376) :
    List ℤ × ℕ :=
  let s := runSteps deg π b t
  let r := firstDraw deg π t b
  if second then (s.1 ++ [r.1], r.2) else s

def nextCount (deg : Degree) (π : Policy) (t : ℕ) (second : Bool) (b : Block376) : ℕ :=
  if second then (runSteps deg π b (t + 1)).2 else (firstDraw deg π t b).2

def requested (deg : Degree) (π : Policy) (t : ℕ) (second : Bool) (b : Block376) : Bool :=
  decide (nextCount deg π t second b = (before deg π t second b).2 + 1)

theorem count_step (deg : Degree) (π : Policy) (t : ℕ) (ht : t < 64)
    (second : Bool) (b : Block376) :
    nextCount deg π t second b = (before deg π t second b).2 +
      hit deg (input deg π t second b) (prefixOf b (index t second)) := by
  cases second <;> simp only [nextCount, before, input, index, firstDraw, Bool.false_eq_true,
    ite_false, ite_true, add_zero, runSteps, pair, Nat.mod_eq_of_lt ht, one_count]

theorem before_unchanged (deg : Degree) (π : Policy) (t : ℕ) (second : Bool)
    (j : Fin 128) (hj : j.val = index t second) (b : Block376) (x : Prefix) :
    before deg π t second (replace j b x) = before deg π t second b := by
  cases second
  · have he : (j : ℕ) = 2 * t := by simpa [index] using hj
    simp only [before, Bool.false_eq_true, ite_false, past deg π j b x t he.ge]
  · have he : (j : ℕ) = 2 * t + 1 := by simpa [index] using hj
    simp only [before, ite_true, firstDraw, past deg π j b x t (by omega),
      prefix_earlier j b x (2 * t) (by omega), one, reserve_replace]

noncomputable section
def weight (e : Block376 → Bool) (b : Block376) : ℝ := if e b then 1 else 0

theorem uniform_true (e : Block376 → Bool) :
    dens (uniformBlock.map e) true =
      (∑ b, weight e b) / (Fintype.card Block376 : ℝ) := by
  rw [uniformBlock, DirectCellMass.dens_map_uniform, Nat.cast_sum]
  refine congrArg (fun a : ℝ => a / (Fintype.card Block376 : ℝ)) ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : e b = true <;> simp [weight, h]

/-- A conditional inequality for every event on histories. It holds
also when the conditioning event has probability zero. -/
theorem joint (deg : Degree) (π : Policy) (t : ℕ) (ht : t < 64) (second : Bool)
    (event : List ℤ × ℕ → Bool) :
    let e := event ∘ before deg π t second
    dens (uniformBlock.map (fun b => e b && requested deg π t second b)) true ≤
      p * dens (uniformBlock.map e) true := by
  let e := event ∘ before deg π t second
  let j : Fin 128 := ⟨index t second, by unfold index; split <;> omega⟩
  have htj : 2 * t ≤ (j : ℕ) := Nat.le_add_right _ _
  have hw : ∀ b, 0 ≤ weight e b := by intro b; unfold weight; split <;> norm_num
  have hb := weighted_hit deg j (input deg π t second) (weight e) hw
    (by intro b x; simp only [input, past deg π j b x t htj])
    (by intro b x; simp only [weight, e, Function.comp_apply, before_unchanged deg π t second j rfl])
  have he : ∀ b, weight (fun b => e b && requested deg π t second b) b =
      weight e b * (hit deg (input deg π t second b) (prefixOf b j) : ℝ) := by
    intro b
    cases h : e b
    · simp [weight, h]
    · simp only [weight, h, Bool.true_and, ite_true, one_mul, requested,
        count_step deg π t ht, decide_eq_true_eq, add_right_inj, j]
      unfold hit
      split <;> norm_num
  dsimp only
  rw [uniform_true, uniform_true, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hb)
    (Nat.cast_nonneg _)
  exact fun b _ => he b

/-- For every possible observed state the conditional probability of
a request is at most 36/2^20. -/
theorem given_state (deg : Degree) (π : Policy) (t : ℕ) (ht : t < 64) (second : Bool)
    (state : List ℤ × ℕ)
    (hpos : 0 < dens (uniformBlock.map (fun b => decide (before deg π t second b = state))) true) :
    dens (uniformBlock.map (fun b => decide (before deg π t second b = state) &&
      requested deg π t second b)) true /
      dens (uniformBlock.map (fun b => decide (before deg π t second b = state))) true ≤
    36 / 2 ^ 20 :=
  (div_le_iff₀ hpos).mpr (joint deg π t ht second (fun s => decide (s = state)))

end
end FalconQ64.Math.FullLeafHistory
