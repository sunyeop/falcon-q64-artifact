/-
The uniform stream distribution: `streamDist n` (`Spec/Stream.lean`) is the uniform distribution on byte lists of length
`n` (`streamDist_apply`), with the unfolding `streamDist_succ`, the byte distribution `byteDist_apply` and the
PMF helper `bind_congr_support`. The SamplerZAC signer reads its salt and sampler blocks from such
pseudorandom streams (`Math.DirectCandidate`, `Math.Theorem5.callStreams`).
Paper: `construction.tex` (independent uniform salt and sampler bytes for each attempt).
Rust: none (probability model).
-/
import FalconQ64.Spec.Stream
import FalconQ64.Spec.Degree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import FalconQ64.Cert.ExpPoly
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecificLimits.Basic

namespace FalconQ64.Math
open FalconQ64.Spec Filter
open scoped ENNReal Topology

/-! ### Generic PMF helpers -/

theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).2 ha)]

theorem streamDist_succ (n : ℕ) : streamDist (n + 1) = byteDist.bind fun a => (streamDist n).map (a :: ·) :=
  rfl

/-! ### The model -/

theorem byteDist_apply (b : ℕ) : byteDist b = if b < 256 then (256 : ℝ≥0∞)⁻¹ else 0 := by
  unfold byteDist
  rw [PMF.map_apply]
  simp only [PMF.ofFintype_apply]
  split_ifs with hb
  · rw [tsum_eq_single (⟨b, hb⟩ : Fin 256)]
    · simp
    · intro i hi
      rw [ite_eq_right]
      intro h
      apply hi
      ext
      simp [h]
  · refine tsum_eq_zero_iff.2 fun i => ?_
    rw [ite_eq_right]
    intro h
    exact hb (h ▸ i.isLt)

/-- `streamDist n` is the uniform distribution on byte lists of length `n`. -/
theorem streamDist_apply (n : ℕ) (l : List ℕ) :
    streamDist n l = if l.length = n ∧ ∀ b ∈ l, b < 256 then ((256 : ℝ≥0∞) ^ n)⁻¹ else 0 := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [streamDist]
    | cons b l => simp [streamDist, PMF.pure_apply]
  | succ n ih =>
    rw [streamDist_succ, PMF.bind_apply]
    cases l with
    | nil =>
      simp only [List.length_nil, List.not_mem_nil]
      refine tsum_eq_zero_iff.2 fun a => ?_
      rw [PMF.map_apply]
      simp
    | cons b l =>
      have hmap : ∀ a, ((streamDist n).map (a :: ·)) (b :: l) = if a = b then streamDist n l else 0 := by
        intro a
        rw [PMF.map_apply]
        by_cases hab : a = b
        · subst hab
          rw [tsum_eq_single l]
          · simp
          · intro t ht
            simp [Ne.symm ht]
        · simp [hab, Ne.symm hab]
      simp_rw [hmap, mul_ite, mul_zero]
      rw [tsum_ite_eq b (fun a => byteDist a * streamDist n l), byteDist_apply, ih]
      have h256 : (256 : ℝ≥0∞)⁻¹ * ((256 : ℝ≥0∞) ^ n)⁻¹ = ((256 : ℝ≥0∞) ^ (n + 1))⁻¹ := by
        rw [pow_succ, ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp)), mul_comm]
      by_cases hb : b < 256 <;> by_cases hl : l.length = n ∧ ∀ x ∈ l, x < 256
      · rw [ite_eq_left hb, ite_eq_left hl, ite_eq_left ⟨by simp [hl.1], List.forall_mem_cons.2 ⟨hb, hl.2⟩⟩, h256]
      · rw [ite_eq_left hb, ite_eq_right hl, mul_zero, ite_eq_right]
        rintro ⟨h1, h2⟩
        exact hl ⟨by simpa using h1, fun x hx => h2 x (by simp [hx])⟩
      · rw [ite_eq_right hb, zero_mul, ite_eq_right]
        rintro ⟨-, h2⟩
        exact hb (h2 b (by simp))
      · rw [ite_eq_right hb, zero_mul, ite_eq_right]
        rintro ⟨-, h2⟩
        exact hb (h2 b (by simp))

end FalconQ64.Math
