/-
Full version b4413e1, equation (uniform-rejection). For every matching
key, average over all q^n targets. Lower-bound acceptance before passing
to rejection. The salt only affects successful integer outputs.
-/
import FalconQ64.Math.FullUniformCheck

set_option autoImplicit false

namespace FalconQ64.Math.FullUniform

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly KeyCond Matching)
open FalconQ64.Spec.Output (normLimit degreeN)
open FalconQ64.Math.GateEvents FalconQ64.Math.CandidateDist FalconQ64.Math.Theorem5
open FalconQ64.Math.IntegerReference FalconQ64.Math.TargetCoset

variable {n : ℕ}

/-- The uniform-target probability of each point (b-z)B is at least the
unnormalized product weight. This also covers points outside every gate. -/
theorem uniform_point_lower (f g F G : Poly n) (h : Fin n → ℕ)
    (hk : KeyCond n f g F G) (hm : Matching n f g h) (x : List ℤ) (hx : x.length = 2*n) :
    weight (sigmaSig n) x ≤
      (∑ c : Fin n → Fin 12289,
        prob (distP f g F G (targetOf f F c)) {zs | paperList f g F G c zs = x}) /
        (12289 : ℝ) ^ n := by
  classical
  have hw : mass n (sigmaSig n) {x.map Neg.neg} = weight (sigmaSig n) x := by
    rw [mass, tsum_eq_single (x.map Neg.neg)]
    · rw [Set.indicator_of_mem (Set.mem_singleton _), density, List.length_map,
        ite_eq_left hx, weight_neg]
    · intro y hy
      exact Set.indicator_of_notMem hy _
  rw [← hw]
  refine le_trans (mass_le_average f g F G h hk hm _) (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  ext zs
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, paperList_eq]
  constructor
  · intro he
    simp [he]
  · intro he
    simp [← he]

private theorem prob_preimage_compl (μ : PMF (List ℤ)) (u : List ℤ → List ℤ)
    (E : Set (List ℤ)) :
    prob μ {zs | u zs ∈ E} + prob μ {zs | u zs ∈ Eᶜ} = 1 := by
  classical
  have hp := dens_isProb μ
  rw [prob_eq_massOn, prob_eq_massOn, massOn, massOn,
    ← (hp.summable.indicator _).tsum_add (hp.summable.indicator _), ← hp.tsum_one]
  refine tsum_congr fun zs => ?_
  by_cases h : u zs ∈ E <;> simp [h]

/-- Uniform probability of a successful candidate, under the ideal integer law. -/
theorem uniform_acceptance_lower (f g F G : Poly n) (h : Fin n → ℕ)
    (hk : KeyCond n f g F G) (hm : Matching n f g h)
    (d : Degree) (hd : degreeN d = n) :
    A d (sigmaSig n) - normTerm n (tilt n (normLimit d) (sigmaSig n)) ≤
      (∑ c : Fin n → Fin 12289, prob (distP f g F G (targetOf f F c))
        {zs | xList f g F G c zs ∈ (gateFail n d)ᶜ}) / (12289 : ℝ)^n := by
  have hw := acceptance_lower d
  rw [hd] at hw
  exact hw.trans (mass_le_average f g F G h hk hm _)

/-- Equation (uniform-rejection), retaining the exact symbolic expression. -/
theorem uniform_rejection (f g F G : Poly n) (h : Fin n → ℕ)
    (hk : KeyCond n f g F G) (hm : Matching n f g h)
    (d : Degree) (hd : degreeN d = n) :
    (∑ c : Fin n → Fin 12289, prob (distP f g F G (targetOf f F c))
        {zs | xList f g F G c zs ∈ gateFail n d}) / (12289 : ℝ)^n ≤
      1 - A d (sigmaSig n) + normTerm n (tilt n (normLimit d) (sigmaSig n)) := by
  have ha := uniform_acceptance_lower f g F G h hk hm d hd
  have hb := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun c (_ : c ∈ Finset.univ) => prob_preimage_compl (distP f g F G (targetOf f F c))
      (xList f g F G c) (gateFail n d))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
    Nat.cast_ofNat] at hb
  have hq : (12289 : ℝ)^n ≠ 0 := by positivity
  have hc := congrArg (fun z => z / (12289 : ℝ)^n) hb
  simp only [add_div, div_self hq] at hc
  linarith

variable {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- The displayed twelve-place analytic bound also bounds the actual
mean of the ideal integer retry event.  Only the upper endpoint is
used for the probability. -/
theorem uniform_retry_rounded (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) :
    (∑ c : Fin n → Fin 12289, prob (attInt S t f g F G (signTargetOf t salt c)) {.retry}) /
        (12289 : ℝ) ^ n < (Display.rounded (degOf n) : ℝ) / 10^12 := by
  have hd := degreeN_degOf n hS.key.deg
  have hnum := (Display.rejection_interval (degOf n)).2
  rw [hd] at hnum
  simp_rw [QueryUniform.retry_eq_gate hS salt]
  exact (uniform_rejection f g F G h hS.key hS.matching (degOf n) hd).trans_lt
    ((lt_div_iff₀ (by norm_num)).mpr hnum)

/-- Full-version degree-specific numerical bound at the integer attempt API. -/
theorem uniform_retry_by_degree (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) :
    (∑ c : Fin n → Fin 12289, prob (attInt S t f g F G (signTargetOf t salt c)) {.retry}) /
        (12289 : ℝ) ^ n < (if n = 512 then 454 / 1000000 else 2173 / 1000000) := by
  have hd := degreeN_degOf n hS.key.deg
  have hnum := numerical_bound (degOf n)
  rw [hd] at hnum
  simp_rw [QueryUniform.retry_eq_gate hS salt]
  exact (uniform_rejection f g F G h hS.key hS.matching (degOf n) hd).trans_lt hnum

end FalconQ64.Math.FullUniform
