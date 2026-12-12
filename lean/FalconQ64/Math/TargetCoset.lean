/-
Small facts used by the integer-reconstruction exception (`Math/IntegerReference.lean`):
event probabilities under a `PMF` (`a6_prob_mono`, `a6_prob_union`, `a6_prob_null`), the length
of the histories of `distP` (`a6_distP_length`), the range of `cent 12289` (`a6_cent_bound`) and
the congruences of the target residues `a0 ≡ −cF`, `a1 ≡ cf (mod q)` (`a6_a0_cong`,
`a6_a1_cong`).

Paper: `gates.tex` §`sec:output-map-coupling` (`b𝓑 ≡ (c, 0) mod Λ`, `X = (z − b)𝓑` integral).
Rust: none (pure facts about the key and the target).
-/
import FalconQ64.Math.GateEvents
import FalconQ64.Math.Output
import FalconQ64.Math.Walk

set_option autoImplicit false

namespace FalconQ64.Math.TargetCoset

open FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly negMul qConst KeyCond Matching)
open FalconQ64.Spec.Output (signaturePoint)
open FalconQ64.Math.GateEvents
open FalconQ64.Spec.PathDist

variable {n : ℕ}

/-! ### PMF event helpers (used downstream) -/

theorem a6_prob_mono {α : Type} (μ : PMF α) {A B : Set α} (h : A ⊆ B) : prob μ A ≤ prob μ B := by
  have hμ := dens_isProb μ
  rw [prob_eq_massOn, prob_eq_massOn]
  exact (hμ.summable.indicator A).tsum_le_tsum
    (fun i => Set.indicator_le_indicator_of_subset h (fun j => hμ.nonneg j) i)
    (hμ.summable.indicator B)

theorem a6_prob_union {α : Type} (μ : PMF α) (A B : Set α) :
    prob μ (A ∪ B) ≤ prob μ A + prob μ B := by
  classical
  have hμ := dens_isProb μ
  rw [prob_eq_massOn, prob_eq_massOn, prob_eq_massOn]
  unfold massOn
  rw [← (hμ.summable.indicator A).tsum_add (hμ.summable.indicator B)]
  refine (hμ.summable.indicator _).tsum_le_tsum (fun i => ?_)
    ((hμ.summable.indicator A).add (hμ.summable.indicator B))
  have h0 := hμ.nonneg i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, ha, hb, h0]

theorem a6_prob_null {α : Type} (μ : PMF α) (A : Set α) (h : ∀ a ∈ A, μ a = 0) :
    prob μ A = 0 := by
  unfold prob
  rw [(PMF.toOuterMeasure_apply_eq_zero_iff μ A).2 ?_, ENNReal.toReal_zero]
  rw [Set.disjoint_left]
  intro a ha hA
  exact (PMF.mem_support_iff μ a).1 ha (h a hA)

/-- Histories outside length `2n` carry no mass under `distP`. -/
theorem a6_distP_length {n : ℕ} (f g F G : Poly n) (tg : Target) (zs : List ℤ)
    (hzs : zs ∈ (CandidateDist.distP f g F G tg).support) : zs.length = 2 * n :=
  seqDist_length _ _ _ _ hzs

/-! ### Residues of the target -/

theorem a6_cent_bound (x : ℤ) : -6144 ≤ Spec.Output.cent 12289 x ∧ Spec.Output.cent 12289 x ≤ 6144 := by
  have h1 := Int.emod_nonneg x (by norm_num : (12289 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 12289)
  unfold Spec.Output.cent; push_cast; split_ifs <;> omega

theorem a6_a0_cong (F : Poly n) (c : Fin n → Fin 12289) (k : Fin n) :
    a0Of F c k ≡ -negMul (cPoly c) F k [ZMOD 12289] := by
  unfold a0Of
  exact (ZMod.intCast_eq_intCast_iff' _ _ _).1 (Math.Output.Aux.cent_cast 12289 _)

theorem a6_a1_cong (f : Poly n) (c : Fin n → Fin 12289) (k : Fin n) :
    a1Of f c k ≡ negMul (cPoly c) f k [ZMOD 12289] := by
  unfold a1Of
  exact (ZMod.intCast_eq_intCast_iff' _ _ _).1 (Math.Output.Aux.cent_cast 12289 _)

end FalconQ64.Math.TargetCoset
