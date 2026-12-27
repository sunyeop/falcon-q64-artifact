/-
b4413e1, "A uniform hashed point": identify the mass passing the first
two gates exactly, then remove at most the mass excluded by the norm.
-/
import FalconQ64.Math.FullUniformInteger
import FalconQ64.Math.FullUniformNorm

set_option autoImplicit false

noncomputable section

namespace FalconQ64.Math.FullUniform

open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Output (degreeN normLimit Kn)
open FalconQ64.Cert.ProductGrid
open FalconQ64.Math.GateEvents (prodDist capFail digitFail normFail gateFail gateFail_eq)
open FalconQ64.Math.GateNumbers (capped prob_seq_capped sigmaSig_range normHi
  wordSum wordSum_eq_finite wordSum_append wordSum_congr digits_eq)

def capLengthPass (n : ℕ) (d : Degree) : Set (List ℤ) :=
  {x | x ∉ capFail ∧ x ∉ digitFail n d}

theorem wordSum_weight {s : ℝ} (hs : 0 < s) (n : ℕ) (f : List ℤ → ℝ) :
    wordSum (atomWeight s) n f =
      massRatio s ^ n * wordSum (discreteGaussian 0 (1/s)) n f := by
  rw [wordSum_eq_finite, wordSum_eq_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change weight s (decode n x) * f (decode n x) = _
  rw [weight_eq hs, (decode_spec _ _).1, mul_assoc]
  rfl

theorem capLengthPass_sub (n : ℕ) (d : Degree) : capLengthPass n d ⊆ capped := by
  intro x hx z hz
  exact le_of_not_gt fun h => hx.1 ⟨z, hz, h⟩

theorem append_mem (d : Degree) (x y : List ℤ) (hx : x.length = degreeN d)
    (hx' : x ∈ capped) (hy' : y ∈ capped) :
    x ++ y ∈ capLengthPass (degreeN d) d ↔ digits y ≤ boundDigit d := by
  have hc : x ++ y ∉ capFail := by
    rintro ⟨z, hz, hz'⟩
    rcases List.mem_append.mp hz with h | h
    · exact (hx' z h).not_gt hz'
    · exact (hy' z h).not_gt hz'
  simp only [capLengthPass, Set.mem_ofPred_eq, hc, not_false_eq_true, true_and, digitFail]
  rw [List.drop_left' hx, digits_eq, Kn_eq]
  omega

/-- The two cap tests and the strict extra bit budget have total weight A_n.
The factor from the first block is the entire capped mass to the power n. -/
theorem A_eq_mass (d : Degree) {s : ℝ} (hs : 0 < s) :
    A d s = mass (degreeN d) s (capLengthPass (degreeN d) d) := by
  classical
  let n := degreeN d
  let E := capLengthPass n d
  let S := ∑ y : Word n, if digits (decode n y) ≤ boundDigit d then
    listWeight (atomWeight s) (decode n y) else 0
  have hinner (x : List ℤ) (hx : x.length = n) (hc : x ∈ capped) :
      wordSum (atomWeight s) n (fun y => E.indicator (fun _ => (1 : ℝ)) (x ++ y)) = S := by
    rw [wordSum_eq_finite]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hy : decode n y ∈ capped := by
      simpa [capped, withinCap, List.all_eq_true] using (decode_spec n y).2
    have hE : x ++ decode n y ∈ E ↔ digits (decode n y) ≤ boundDigit d :=
      append_mem d x (decode n y) hx hc hy
    by_cases hv : digits (decode n y) ≤ boundDigit d
    · rw [Set.indicator_of_mem (hE.mpr hv), ite_eq_left hv, mul_one]
    · rw [Set.indicator_of_notMem (mt hE.mp hv), ite_eq_right hv, mul_zero]
  rw [mass_eq _ hs, prodDist, prob_seq_capped s hs _ [] _ (capLengthPass_sub _ _),
    ← wordSum_weight hs, two_mul, wordSum_append, A_eq_passSum, passSum]
  rw [wordSum_congr _ _ _ (fun _ => S) hinner, wordSum_eq_finite, summing_all, Finset.sum_mul]

/-- Adding back the discarded norm event covers all words counted by A_n. -/
theorem A_le_mass_add_norm (d : Degree) {s : ℝ} (hs : 0 < s) :
    A d s ≤ mass (degreeN d) s (gateFail (degreeN d) d)ᶜ +
      mass (degreeN d) s (normFail d) := by
  classical
  let n := degreeN d
  have hsum := density_summable n hs
  rw [A_eq_mass d hs, mass, mass, mass,
    ← (hsum.indicator (gateFail n d)ᶜ).tsum_add (hsum.indicator (normFail d))]
  refine (hsum.indicator _).tsum_le_tsum (fun x => ?_)
    ((hsum.indicator _).add (hsum.indicator _))
  have ha := Set.indicator_nonneg (s := (gateFail n d)ᶜ) (f := density n s)
    (fun y _ => density_nonneg n hs y) x
  have hb := Set.indicator_nonneg (s := normFail d) (f := density n s)
    (fun y _ => density_nonneg n hs y) x
  by_cases he : x ∈ capLengthPass n d
  · rw [Set.indicator_of_mem he]
    by_cases hl : x.length = 2*n
    · by_cases h : x ∈ normFail d
      · rw [Set.indicator_of_mem h]
        exact le_add_of_nonneg_left ha
      · have hA : x ∈ (gateFail n d)ᶜ := by
          intro hh
          rcases (gateFail_eq n d rfl x hl).mp hh with h1 | h2 | h3
          · exact he.1 h1
          · exact h h2
          · exact he.2 h3.2
        rw [Set.indicator_of_mem hA]
        exact le_add_of_nonneg_right hb
    · have heq : density n s x = 0 := by rw [density, ite_eq_right hl]
      rw [heq]
      exact add_nonneg ha hb
  · rw [Set.indicator_of_notMem he]
    exact add_nonneg ha hb

/-- The manuscript acceptance lower bound, prior to averaging over the
uniform hashed target. -/
theorem acceptance_lower (d : Degree) :
    A d (sigmaSig (degreeN d)) -
      normTerm (degreeN d) (tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d))) ≤
      mass (degreeN d) (sigmaSig (degreeN d)) (gateFail (degreeN d) d)ᶜ := by
  have hp : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  exact sub_le_iff_le_add.mpr
    ((A_le_mass_add_norm d hp).trans (add_le_add le_rfl (mass_norm_le d)))

private theorem numerical_limit (d : Degree) :
    1 - (floorNum d : ℝ) / 10^8 + (normHi d : ℝ) <
      (if degreeN d = 512 then 454 / 1000000 else 2173 / 1000000) := by
  cases d <;> norm_num [degreeN, floorNum, normHi]

theorem numerical_bound (d : Degree) :
    1 - A d (sigmaSig (degreeN d)) +
      normTerm (degreeN d) (tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d))) <
      (if degreeN d = 512 then 454 / 1000000 else 2173 / 1000000) := by
  exact lt_of_le_of_lt (add_le_add (sub_le_sub_left (A_lower d) _) (normTerm_bound d))
    (numerical_limit d)

/-- Independent check using the coefficient recursion for both
the real polynomial and the integer lower weights. -/
theorem numerical_recurrence (d : Degree) :
    1 - byDerivativeMass d (sigmaSig (degreeN d)) +
      normTerm (degreeN d) (tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d))) <
      (if degreeN d = 512 then 454 / 1000000 else 2173 / 1000000) := by
  exact lt_of_le_of_lt (add_le_add (sub_le_sub_left (byDerivativeMass_lower d) _) (normTerm_bound d))
    (numerical_limit d)

/-- The real expressions are equal, and so are the exact integer
lower counts before the common normalization. -/
theorem numerical_agreement (d : Degree) :
    (1 - byDerivativeMass d (sigmaSig (degreeN d)) +
       normTerm (degreeN d) (tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d)))) =
      1 - A d (sigmaSig (degreeN d)) +
        normTerm (degreeN d) (tilt (degreeN d) (normLimit d) (sigmaSig (degreeN d))) ∧
    derivativeCount d = passNum d :=
  ⟨by rw [byDerivativeMass_eq d (by linarith [(sigmaSig_range d).1])], derivativeCount_eq d⟩

end FalconQ64.Math.FullUniform
