/-
Appendix F.3 of the full paper. The likelihood ratio is defined on the
support of the denominator. Absolute continuity makes its value elsewhere
irrelevant. Finite partial sums give the countable Jensen and Cauchy–Schwarz
bounds, including convergence of the quadratic moment.
-/
import FalconQ64.Math.RenyiPath

set_option autoImplicit false

namespace FalconQ64.Math.FullVariation

open FalconQ64.Spec.PathDist

variable {ι : Type*} {P Q : ι → ℝ} {α : ℝ}

/-- On the support of Q, L = P/Q. The product with Q is P everywhere. -/
private theorem mul_ratio (hac : AbsCont P Q) (i : ι) : Q i * (P i / Q i) = P i := by
  by_cases h : Q i = 0
  · simp [h, hac i h]
  exact mul_div_cancel₀ _ h

/-- The order-α likelihood moment is the expectation of L^(α−1) under P. -/
private theorem ratio_rpow (hp : IsProb P) (hq : IsProb Q) (ha : 2 ≤ α) (i : ι) :
    P i * (P i / Q i) ^ (α-1) = P i ^ α * Q i ^ (1-α) := by
  have h : P i * P i ^ (α-1) = P i ^ α := by
    have he := Real.rpow_add_of_nonneg (hp.nonneg i) (by norm_num : (0:ℝ) ≤ 1)
      (by linarith : 0 ≤ α-1)
    rw [show 1 + (α-1) = α by ring, Real.rpow_one] at he
    exact he.symm
  rw [Real.div_rpow (hp.nonneg i) (hq.nonneg i), ← mul_div_assoc, h,
    show 1-α = -(α-1) by ring, Real.rpow_neg (hq.nonneg i), div_eq_mul_inv]

/-- Jensen for L under P. Give any mass omitted from a finite partial
sum the value zero, so the weights for Jensen still sum to one. -/
theorem jensen (hp : IsProb P) (hq : IsProb Q) (ha : 2 ≤ α)
    (hs : Summable fun i => P i ^ α * Q i ^ (1-α)) :
    Summable (fun i => P i * (P i / Q i)) ∧
      ∑' i, P i * (P i / Q i) ≤ likMoment α P Q ^ (1 / (α-1)) := by
  have ha' : 1 ≤ α-1 := by linarith
  have ha0 : 0 < α-1 := by linarith
  have hn (i : ι) : 0 ≤ P i * (P i / Q i) :=
    mul_nonneg (hp.nonneg _) (div_nonneg (hp.nonneg _) (hq.nonneg _))
  have hm (i : ι) : 0 ≤ P i ^ α * Q i ^ (1-α) :=
    mul_nonneg (Real.rpow_nonneg (hp.nonneg _) _) (Real.rpow_nonneg (hq.nonneg _) _)
  have hm0 : 0 ≤ likMoment α P Q := tsum_nonneg hm
  have part (s : Finset ι) :
      ∑ i ∈ s, P i * (P i / Q i) ≤ likMoment α P Q ^ (1 / (α-1)) := by
    let w : Option ι → ℝ := fun i => i.elim (1 - ∑ j ∈ s, P j) P
    let L : Option ι → ℝ := fun i => i.elim 0 (fun j => P j / Q j)
    have hw : ∀ i ∈ s.insertNone, 0 ≤ w i := by
      rintro (_ | i) _
      · exact sub_nonneg.mpr ((hp.summable.sum_le_tsum s (fun i _ => hp.nonneg i)).trans_eq
          hp.tsum_one)
      · exact hp.nonneg i
    have hw1 : ∑ i ∈ s.insertNone, w i = 1 := by
      rw [Finset.sum_insertNone]
      exact sub_add_cancel _ _
    have hL : ∀ i ∈ s.insertNone, 0 ≤ L i := by
      rintro (_ | i) _
      · exact le_rfl
      · exact div_nonneg (hp.nonneg i) (hq.nonneg i)
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow s.insertNone w L hw hw1 hL ha'
    rw [Finset.sum_insertNone,Finset.sum_insertNone] at hj
    simp only [w, L, Option.elim_none, Option.elim_some, mul_zero, zero_add,
      Real.zero_rpow ha0.ne', ratio_rpow hp hq ha] at hj
    apply (Real.rpow_le_rpow_iff (Finset.sum_nonneg (fun i _ => hn i))
      (Real.rpow_nonneg hm0 _) ha0).mp
    rw [← Real.rpow_mul hm0, one_div, inv_mul_cancel₀ ha0.ne', Real.rpow_one]
    exact hj.trans (hs.sum_le_tsum s (fun i _ => hm i))
  exact ⟨summable_of_sum_le hn part, Real.tsum_le_of_sum_le hn part⟩

/-- Cauchy–Schwarz under Q and the identity
E_Q[(L−1)²] = E_P[L] − 1. No finite-support assumption on P or Q. -/
theorem cauchy_schwarz (hp : IsProb P) (hq : IsProb Q) (hac : AbsCont P Q)
    (hs : Summable fun i => P i * (P i / Q i)) :
    4 * tvDist P Q ^ 2 ≤ ∑' i, Q i * (P i / Q i - 1)^2 ∧
    ∑' i, Q i * (P i / Q i - 1)^2 = (∑' i, P i * (P i / Q i)) - 1 := by
  let L (i : ι) := P i / Q i
  let G (i : ι) := Q i * (L i - 1)^2
  have hL (i : ι) : Q i * L i = P i := mul_ratio hac i
  have point (i : ι) : G i = P i * L i - 2 * P i + Q i := by
    unfold G
    linear_combination (L i - 2) * hL i
  have hg : Summable G :=
    ((hs.sub (hp.summable.mul_left 2)).add hq.summable).congr fun i => (point i).symm
  have gn (i : ι) : 0 ≤ G i := mul_nonneg (hq.nonneg i) (sq_nonneg _)
  change 4 * tvDist P Q ^ 2 ≤ ∑' i, G i ∧ ∑' i, G i = (∑' i, P i * L i) - 1
  constructor
  · let f (i : ι) := Real.sqrt (Q i)
    let g (i : ι) := f i * |L i - 1|
    have hf (i : ι) : f i ^ 2 = Q i := Real.sq_sqrt (hq.nonneg i)
    have hg2 (i : ι) : g i ^ 2 = G i := by
      unfold g G
      rw [mul_pow, hf, sq_abs]
    have hfg (i : ι) : f i * g i = |P i - Q i| := by
      unfold g
      rw [← mul_assoc, ← sq, hf]
      have e : Q i * (L i - 1) = P i - Q i := by rw [mul_sub, hL, mul_one]
      rw [← e, abs_mul, abs_of_nonneg (hq.nonneg i)]
    have part (s : Finset ι) : (∑ i ∈ s, |P i - Q i|)^2 ≤ ∑' i, G i := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s f g
      simp only [hfg,hf,hg2] at h
      refine h.trans ?_
      have hq1 := (hq.summable.sum_le_tsum s (fun i _ => hq.nonneg i)).trans_eq hq.tsum_one
      exact (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => gn i) hq1).trans
        (hg.sum_le_tsum s fun i _ => gn i)
    have hup : ∑' i, |P i - Q i| ≤ Real.sqrt (∑' i, G i) :=
      Real.tsum_le_of_sum_le (fun i => abs_nonneg _) fun s => Real.le_sqrt_of_sq_le (part s)
    have ht := pow_le_pow_left₀ (tsum_nonneg fun i => abs_nonneg (P i - Q i)) hup 2
    rw [Real.sq_sqrt (tsum_nonneg gn)] at ht
    unfold tvDist
    linarith only [ht]
  · rw [tsum_congr point, (hs.sub (hp.summable.mul_left 2)).tsum_add hq.summable,
      hs.tsum_sub (hp.summable.mul_left 2), tsum_mul_left, hp.tsum_one, hq.tsum_one]
    dsimp [L]
    ring

/-- Appendix F.3, the full inequality before estimating the exponential.
The divergence and the exponential use natural logarithms. -/
theorem tv_sq_le (hp : IsProb P) (hq : IsProb Q) (hac : AbsCont P Q) (ha : 2 ≤ α)
    (hs : Summable fun i => P i ^ α * Q i ^ (1-α)) :
    4 * tvDist P Q ^ 2 ≤ Real.exp (renyiNatT α P Q) - 1 := by
  obtain ⟨hL, hj⟩ := jensen hp hq ha hs
  obtain ⟨hcs, he⟩ := cauchy_schwarz hp hq hac hL
  have hpos := likMoment_pos (by linarith : 1 < α) P Q hp hq.nonneg hac hs
  rw [he] at hcs
  rw [Real.rpow_def_of_pos hpos, ← mul_div_assoc, mul_one] at hj
  exact hcs.trans (sub_le_sub hj le_rfl)

/-- On the entire interval used in the paper, convexity bounds the
exponential by the chord between 0 and 1. -/
theorem exp_sub_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : Real.exp x - 1 ≤ 2*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (sub_nonneg.mpr hx1) hx (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  linarith only [h, mul_le_mul_of_nonneg_left
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) hx]

/-- For a divergence bound B in [0,1] nats, TV is at most √(B/2).
This applies to both path comparisons, including the unbounded Gaussian
source. The order is unrestricted above two. -/
theorem tv_of_renyi {ι : Type} (P Q : PMF ι) (α B : ℝ)
    (ha : 2 ≤ α) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hs : Summable fun i => dens P i ^ α * dens Q i ^ (1-α))
    (hac : P.support ⊆ Q.support) (hD : renyiNatPMF α P Q ≤ B) :
    tvPMF P Q ≤ Real.sqrt (B / 2) := by
  have h := tv_sq_le (dens_isProb P) (dens_isProb Q) (absCont_of_support P Q hac) ha hs
  have he : Real.exp (renyiNatT α (dens P) (dens Q)) ≤ Real.exp B :=
    Real.exp_le_exp.mpr hD
  unfold tvPMF
  apply Real.le_sqrt_of_sq_le
  linarith only [h, he, exp_sub_one hB hB1]

end FalconQ64.Math.FullVariation
