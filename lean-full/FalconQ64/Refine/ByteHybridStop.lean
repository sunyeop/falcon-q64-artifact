/-
A hybrid includes unused rows so that it has a fixed input type. Its
probability difference can only come from paths that reach the challenge.
-/
import FalconQ64.Refine.ByteHybrid

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.TargetCoset (a6_prob_mono a6_prob_union a6_prob_null)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

/-- The jth query, counting from zero, is made. Each earlier call
finished with a reply, which may itself report a signing failure.
An evaluation error or a stop before j rules the challenge out. -/
def ByteChallenged (ω : Ω) : ℕ → List Reply → List ByteRow → Prop
  | _, _, [] => False
  | 0, obs, _ :: _ => p.stop ω obs = false
  | j+1, obs, row :: rows =>
      p.stop ω obs = false ∧ ∃ y, p.byteReply ω obs row = some y ∧
        ByteChallenged ω j (obs ++ [y]) rows

theorem feedback_challenge_unused (src dst : ByteChallenge Ω) (ω : Ω)
    (j : ℕ) (obs : List Reply) (rows : List ByteRow)
    (h : ¬p.ByteChallenged ω j obs rows) :
    feedback (p.byteReply ω) (p.stop ω) obs (p.byteChallengeRows src ω j obs rows) =
    feedback (p.byteReply ω) (p.stop ω) obs (p.byteChallengeRows dst ω j obs rows) := by
  induction rows generalizing j obs with
  | nil => simp only [byteChallengeRows]
  | cons row rows ih =>
    cases j with
    | zero =>
      have hs : p.stop ω obs = true := by
        cases hs : p.stop ω obs with
        | false => exact (h (by simpa only [ByteChallenged] using hs)).elim
        | true => rfl
      simp only [byteChallengeRows, feedback, hs, ite_true]
    | succ j =>
      cases hs : p.stop ω obs with
      | true => simp only [byteChallengeRows, feedback, hs, ite_true]
      | false =>
        cases hr : p.byteReply ω obs row with
        | none => simp only [byteChallengeRows, feedback, hs, Bool.false_eq_true, ite_false, hr]
        | some y =>
          have hn : p.byteNext ω obs row = y := by simp only [byteNext, hr, Option.getD_some]
          simp only [byteChallengeRows, feedback, hs, Bool.false_eq_true, ite_false, hr, hn]
          apply ih
          intro hh
          rw [ByteChallenged] at h
          exact h ⟨hs, y, hr, hh⟩

theorem byteObservation_challenge_unused (src dst : ByteChallenge Ω) (ω : Ω)
    (j : ℕ) (rows : List ByteRow) (h : ¬p.ByteChallenged ω j [] rows) :
    p.byteObservation (ω, p.byteChallengeRows src ω j [] rows) =
    p.byteObservation (ω, p.byteChallengeRows dst ω j [] rows) :=
  congrArg (Option.map (Prod.mk ω)) (p.feedback_challenge_unused src dst ω j [] rows h)

/-- The probability is computed under the independent prefix of the
hybrid. It depends on the actual stopping policy and on numeric errors. -/
theorem byteSingleAdvantage_le_reach (q j : ℕ) (E : Set (Option (Ω × List Reply))) :
    p.byteSingleAdvantage q j E ≤
      prob (p.experiment.environments q) {x | p.ByteChallenged x.1 j [] x.2} := by
  let μ := p.experiment.environments q
  let C := {x : Ω × List ByteRow | p.ByteChallenged x.1 j [] x.2}
  let A (s : ByteChallenge Ω) :=
    {x : Ω × List ByteRow | p.byteObservation (x.1, p.byteChallengeRows s x.1 j [] x.2) ∈ E}
  have le (s t : ByteChallenge Ω) : prob μ (A s) ≤ prob μ (A t) + prob μ C := by
    refine (a6_prob_mono μ ?_).trans (a6_prob_union μ (A t) C)
    intro x hx
    by_cases h : p.ByteChallenged x.1 j [] x.2
    · exact Or.inr h
    · left
      change p.byteObservation (x.1, p.byteChallengeRows t x.1 j [] x.2) ∈ E
      rw [← p.byteObservation_challenge_unused s t x.1 j x.2 h]
      exact hx
  rw [byteSingleAdvantage, byteRowGap, byteHybridLaw, byteHybridLaw,
    FullRegular.prob_map, FullRegular.prob_map]
  change |prob μ (A p.labeledRow) - prob μ (A uniformRow)| ≤ prob μ C
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (le _ _), sub_le_iff_le_add'.mpr (le _ _)⟩

theorem byteSingleAdvantage_unused (q j : ℕ) (E : Set (Option (Ω × List Reply)))
    (h : ∀ x ∈ (p.experiment.environments q).support, ¬p.ByteChallenged x.1 j [] x.2) :
    p.byteSingleAdvantage q j E = 0 := by
  refine le_antisymm ((p.byteSingleAdvantage_le_reach q j E).trans ?_) (abs_nonneg _)
  exact (a6_prob_null _ _ fun x hx => by
    by_contra hn
    exact h x ((PMF.mem_support_iff _ _).mpr hn) hx).le

/-- If no supported path consults a row numbered m or higher, no
distinguishing assumption is needed for those padded rows. -/
theorem byteAdvantage_le_prefix_sum (q m : ℕ) (hm : m ≤ q)
    (E : Set (Option (Ω × List Reply)))
    (hs : ∀ x ∈ (p.experiment.environments q).support, ∀ j, m ≤ j → j < q →
      ¬p.ByteChallenged x.1 j [] x.2) :
    p.byteAdvantage q E ≤ ∑ j ∈ Finset.range m, p.byteSingleAdvantage q j E := by
  refine (p.byteAdvantage_le_sum q E).trans_eq ?_
  symm
  refine Finset.sum_subset (Finset.range_mono hm) ?_
  intro j hj hnj
  exact p.byteSingleAdvantage_unused q j E fun x hx =>
    hs x hx j (le_of_not_gt (fun hjm => hnj (Finset.mem_range.mpr hjm))) (Finset.mem_range.mp hj)

theorem byteAdvantage_le_prefix_mul (q m : ℕ) (hm : m ≤ q)
    (E : Set (Option (Ω × List Reply)))
    (hs : ∀ x ∈ (p.experiment.environments q).support, ∀ j, m ≤ j → j < q →
      ¬p.ByteChallenged x.1 j [] x.2)
    (ε : ℝ) (he : ∀ j < m, p.byteSingleAdvantage q j E ≤ ε) :
    p.byteAdvantage q E ≤ (m : ℝ) * ε := by
  refine (p.byteAdvantage_le_prefix_sum q m hm E hs).trans ?_
  have h := Finset.sum_le_sum (s := Finset.range m)
    (fun j hj => he j (Finset.mem_range.mp hj))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

/-- An immediate stop is exact even with an arbitrarily large budget. -/
theorem byteAdvantage_stop (q : ℕ) (E : Set (Option (Ω × List Reply)))
    (hs : ∀ x ∈ (p.experiment.environments q).support, p.stop x.1 [] = true) :
    p.byteAdvantage q E = 0 := by
  refine le_antisymm ((p.byteAdvantage_le_prefix_sum q 0 (Nat.zero_le _) E ?_).trans ?_)
    (abs_nonneg _)
  · intro x hx j _ _
    cases j <;> cases x.2 <;> simp only [ByteChallenged, hs x hx, Bool.true_eq_false,
      false_and, not_false_eq_true]
  · simp

end FalconQ64.Refine.FullRust.Public
