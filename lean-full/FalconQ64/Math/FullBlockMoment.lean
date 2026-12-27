/-
Appendix C.5. An output can arise with or without a reserve request.
`F_mixture` conditions on the next output and bounds the moment of the
remaining draws by convexity. `F_induction` then propagates the bound
uniformly over output histories and remaining reserve sizes.
-/
import FalconQ64.Cert.FullReserve
import FalconQ64.Math.ReserveMixture
import FalconQ64.Math.DirectBlockMoment
import FalconQ64.Math.DirectRetry

set_option autoImplicit false

namespace FalconQ64.Math.FullBlock

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.PathDist FalconQ64.Cert.FullReserve
open DirectBlockDist DirectBlockMoment
open scoped ENNReal

/-- The auxiliary potential with no words left pays at most B per draw. -/
theorem exhausted (β : ℝ) (k : ℕ) : reserveF (A β) h B k 0 = B^k := by
  induction k with
  | zero => simp [reserveF]
  | succ k ih => rw [reserveF, ih, pow_succ, mul_comm]

/-- The exact two-branch potential used in the existing one-step estimate is
dominated by the relative-excess recurrence of the full paper. -/
theorem reserve_potential {β : ℝ} (hβ : 1 < β) (k r : ℕ) :
    reserveF (A β) h B k r ≤ A β ^ k * (1 + E k r) := by
  have ha := A_one hβ
  have hap : 0 ≤ A β := zero_le_one.trans ha
  have hha : h ≤ A β := (by norm_num [h] : h ≤ (1 : ℝ)).trans ha
  induction k generalizing r with
  | zero => simp [reserveF]
  | succ k ih =>
    cases r with
    | zero =>
      rw [exhausted, E_empty, add_sub_cancel]
      exact le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans B_one) _) (one_le_pow₀ ha)
    | succ r =>
      have hf : A β ^ k ≤ A β ^ k * (1 + E k (r+1)) :=
        le_mul_of_one_le_right (pow_nonneg hap _) (le_add_of_nonneg_right (E_nonneg _ _))
      rw [reserveF]
      calc
        _ ≤ (A β - h) * (A β ^ k * (1 + E k (r+1))) +
            h * (A β ^ k * (1 + E k r)) := by
              linarith only [mul_le_mul_of_nonneg_left (ih (r+1)) (sub_nonneg.mpr hha),
                mul_le_mul_of_nonneg_left (ih r) h_nonneg]
        _ ≤ A β ^ k * (A β * (1 + E k (r+1)) + h * E k r) := by
              linarith only [mul_le_mul_of_nonneg_left hf h_nonneg]
        _ ≤ A β ^ (k+1) * (1 + E (k+1) (r+1)) := by
              rw [pow_succ, mul_assoc]
              exact mul_le_mul_of_nonneg_left (step_le hβ _ _) (pow_nonneg hap _)

variable (deg : Degree) (π : Policy)

/-- Observable tail starting from any labelled history. The last label is r.
At the start of a block this defaults to seven. -/
noncomputable def Q (k : ℕ) (pre : List (ℤ × ℕ)) : PMF (List ℤ) :=
  (seqDist (blockKernel deg π) k pre).map (List.map Prod.fst)

noncomputable def G (k : ℕ) (pre : List ℤ) : PMF (List ℤ) :=
  seqDist (gaussKernel π) k pre

noncomputable def F (β : ℝ) (k : ℕ) (pre : List (ℤ × ℕ)) : ℝ :=
  likMoment β (dens (Q deg π k pre)) (dens (G π k (pre.map Prod.fst)))

theorem kernel_finite (pre : List (ℤ × ℕ)) : (blockKernel deg π pre).support.Finite := by
  rw [blockKernel_eq, K]
  split <;> rw [PMF.support_map] <;> apply Set.Finite.image
  · change ((uniformPMF (Fin (2 ^ 20))).bind fun p => PMF.pure p.val).support.Finite
    rw [PMF.support_bind]
    refine (Set.toFinite _).biUnion fun a _ => ?_
    rw [PMF.support_pure]
    exact Set.finite_singleton _
  · exact (Set.finite_univ : (Set.univ : Set (Fin (2 ^ 20) × Fin (2 ^ 64))).Finite).subset
      (Set.subset_univ _)

theorem Q_finite (k : ℕ) (pre : List (ℤ × ℕ)) : (Q deg π k pre).support.Finite := by
  rw [Q, PMF.support_map]
  exact (CandidateDist.k4_seqDist_finite _ (kernel_finite deg π) k pre).image _

theorem kernel_ac (hπ : PolicyAdmitted deg π) (pre : List (ℤ × ℕ)) :
    (blockKernel deg π pre).support ⊆ (hiddenGaussKernel deg π pre).support := by
  intro a ha
  have hw := (isigmaBounds_pos deg).trans_le (drawParams_admitted hπ (pre.map Prod.fst)).1
  rw [PMF.mem_support_iff, blockKernel_eq] at ha
  rw [PMF.mem_support_iff, hiddenGaussKernel_eq]
  exact hiddenAt_ne_zero _ _ _ a (gaussAt_ne_zero _ hw a.1) ha

theorem Q_ac (hπ : PolicyAdmitted deg π) (k : ℕ) (pre : List (ℤ × ℕ)) :
    (Q deg π k pre).support ⊆ (G π k (pre.map Prod.fst)).support := by
  rw [G, ← seqDist_map_fst _ _ (hiddenGaussKernel_map_fst deg π) k pre, Q,
    PMF.support_map, PMF.support_map]
  apply Set.image_mono
  exact CandidateDist.k4_seqDist_support_mono _ _ k pre (fun h' _ => kernel_ac deg π hπ h')

theorem F_positive {β : ℝ} (hβ : 1 < β) (hπ : PolicyAdmitted deg π)
    (k : ℕ) (pre : List (ℤ × ℕ)) : 0 < F deg π β k pre :=
  likMoment_pos hβ _ _ (dens_isProb _) (dens_isProb _).nonneg
    (absCont_of_support _ _ (Q_ac deg π hπ k pre))
    (CandidateDist.k4_summable_of_finite _ _ (Q_finite deg π k pre) (by linarith))

theorem F_eq_exp {β : ℝ} (hβ : 1 < β) (hπ : PolicyAdmitted deg π)
    (k : ℕ) (pre : List (ℤ × ℕ)) :
    F deg π β k pre = Real.exp ((β - 1) *
      renyiNatPMF β (Q deg π k pre) (G π k (pre.map Prod.fst))) := by
  unfold renyiNatPMF renyiNatT
  rw [mul_div_cancel₀ _ (by linarith : β - 1 ≠ 0)]
  exact (Real.exp_log (F_positive deg π hβ hπ k pre)).symm

theorem Q_succ (k : ℕ) (pre : List (ℤ × ℕ)) :
    Q deg π (k+1) pre = (blockKernel deg π pre).bind fun a =>
      (Q deg π k (pre ++ [a])).map (List.cons a.1) := by
  simp only [Q, seqDist, PMF.map_bind, PMF.map_comp]
  rfl

/-- Conditional mixture inequality before rewriting the first-step
likelihood. Only the first hidden transition is retained in the sum. -/
theorem F_mixture {β : ℝ} (hβ : 1 < β) (hπ : PolicyAdmitted deg π)
    (k : ℕ) (pre : List (ℤ × ℕ)) :
    F deg π β (k+1) pre ≤
      ∑ a ∈ (kernel_finite deg π pre).toFinset,
        dens (blockKernel deg π pre) a ^ β * dens (hiddenGaussKernel deg π pre) a ^ (1-β) *
          F deg π β k (pre ++ [a]) := by
  have ht : ∀ a : ℤ × ℕ, (Q deg π k (pre ++ [a])).support ⊆
      (G π k (pre.map Prod.fst ++ [a.1])).support := by
    intro a
    simpa only [List.map_append, List.map_cons, List.map_nil] using Q_ac deg π hπ k (pre ++ [a])
  have hm := ReserveMixture.conditional_moment_le hβ (blockKernel deg π pre)
    (hiddenGaussKernel deg π pre) Prod.fst (fun a => Q deg π k (pre ++ [a]))
    (fun z => G π k (pre.map Prod.fst ++ [z])) (kernel_finite deg π pre)
    (fun a => Q_finite deg π k _) (kernel_ac deg π hπ pre) ht
  rw [hiddenGaussKernel_map_fst] at hm
  simp only [F, Q_succ, List.map_append, List.map_cons, List.map_nil]
  exact hm

/-- The sampler expectation in C.5. The two factors in parentheses are
(p_r(x)/g(x))^(β-1) even when p_r(x) is zero. -/
theorem F_expectation {β : ℝ} (hβ : 1 < β) (hπ : PolicyAdmitted deg π)
    (k : ℕ) (pre : List (ℤ × ℕ)) :
    let hp := drawParams π (pre.map Prod.fst)
    F deg π β (k+1) pre ≤
      ∑ a ∈ (kernel_finite deg π pre).toFinset, dens (blockKernel deg π pre) a *
        (dens (outDist deg hp (lastK pre)) a.1 ^ (β-1) * dens (gaussAt hp) a.1 ^ (1-β)) *
          F deg π β k (pre ++ [a]) := by
  dsimp only
  refine (F_mixture deg π hβ hπ k pre).trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro a _
  have hw := (isigmaBounds_pos deg).trans_le (drawParams_admitted hπ (pre.map Prod.fst)).1
  rw [blockKernel_eq, hiddenGaussKernel_eq, term_eq _ _ _ _ hβ a (gaussAt_ne_zero _ hw a.1)]

/-- Exactly the three local inequalities used in Appendix C.5. -/
def LocalBounds (β : ℝ) : Prop :=
  ∀ w c : ℕ, (isigmaBounds deg).1 ≤ w → w ≤ (isigmaBounds deg).2 → c < 2 ^ 64 →
    stepMoment deg β (w,c) 1 ≤ A β ∧ boundaryMoment deg β (w,c) 1 ≤ h ∧
      stepMoment deg β (w,c) 0 ≤ B

theorem F_zero {β : ℝ} (hβ : 1 < β) (pre : List (ℤ × ℕ)) :
    F deg π β 0 pre = 1 := by
  simp only [F, Q, G, seqDist, PMF.pure_map, List.map_nil]
  exact (DirectRetry.likMoment_self (by linarith : β ≠ 0) _).2

/-- Induct on the observable tail. The next state in the induction
hypothesis ranges over all transitions compatible with a given output. -/
theorem F_potential {β : ℝ} (hβ : 1 < β) (hab : A β ≤ B) (hb : LocalBounds deg β)
    (hπ : PolicyAdmitted deg π) (k : ℕ) (pre : List (ℤ × ℕ)) :
    F deg π β k pre ≤ reserveF (A β) h B k (lastK pre) := by
  induction k generalizing pre with
  | zero => rw [F_zero deg π hβ, reserveF]
  | succ k ih =>
    have hh := drawParams_admitted hπ (pre.map Prod.fst)
    obtain ⟨ha, ht, he⟩ := hb _ _ hh.1 hh.2.1 hh.2.2
    have hha : h ≤ A β := (by norm_num [h] : h ≤ (1 : ℝ)).trans (A_one hβ)
    have hw := (isigmaBounds_pos deg).trans_le hh.1
    refine (F_mixture deg π hβ hπ k pre).trans ?_
    calc
      _ ≤ ∑ a ∈ (kernel_finite deg π pre).toFinset,
            dens (blockKernel deg π pre) a ^ β * dens (hiddenGaussKernel deg π pre) a ^ (1-β) *
              reserveF (A β) h B k a.2 := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
              (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          simpa only [lastK_append] using ih (pre ++ [a])
      _ ≤ _ := step_bound hβ h_nonneg hha hab deg (drawParams π (pre.map Prod.fst))
        (lastK pre) hh.2.2 (gaussAt_ne_zero _ hw) ha ht he k _


/-- A transition weighted by the observable likelihood ratio. -/
noncomputable def weight (β : ℝ) (p : ℕ × ℕ) (r : ℕ) (a : ℤ × ℕ) : ℝ :=
  dens (K deg p r) a *
    (dens (outDist deg p r) a.1 ^ (β - 1) * dens (gaussAt p) a.1 ^ (1 - β))

theorem weight_nonneg (β : ℝ) (p : ℕ × ℕ) (r : ℕ) (a : ℤ × ℕ) :
    0 ≤ weight deg β p r a :=
  mul_nonneg ENNReal.toReal_nonneg (mul_nonneg
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))

/-- No word can remain after a draw starting from an empty reserve.
The exhausted bound is B^k without the extra active factor A^k. -/
theorem F_empty {β : ℝ} (hβ : 1 < β) (hb : LocalBounds deg β) (hπ : PolicyAdmitted deg π)
    (k : ℕ) (pre : List (ℤ × ℕ)) (hempty : lastK pre = 0) :
    F deg π β k pre ≤ B ^ k := by
  induction k generalizing pre with
  | zero => simp only [F_zero deg π hβ, pow_zero, le_refl]
  | succ k ih =>
    let p := drawParams π (pre.map Prod.fst)
    let s := (kernel_finite deg π pre).toFinset
    have hh := drawParams_admitted hπ (pre.map Prod.fst)
    have he : stepMoment deg β p 0 ≤ B := (hb _ _ hh.1 hh.2.1 hh.2.2).2.2
    have hmoment : ∑ a ∈ s, weight deg β p 0 a ≤ B :=
      (step_sum_le hβ deg p 0 hh.2.2 s).trans he
    have hf := F_expectation deg π hβ hπ k pre
    dsimp only at hf
    change F deg π β (k + 1) pre ≤
      ∑ a ∈ s, weight deg β p (lastK pre) a * F deg π β k (pre ++ [a]) at hf
    rw [hempty] at hf
    refine hf.trans ?_
    change ∑ a ∈ s, weight deg β p 0 a * F deg π β k (pre ++ [a]) ≤ _
    calc
      _ ≤ ∑ a ∈ s, weight deg β p 0 a * B ^ k := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases hzero : dens (K deg p 0) a = 0
        · simp [weight, hzero]
        have h0 : a.2 = 0 := by rcases K_snd deg p 0 a hzero with he | he <;> omega
        exact mul_le_mul_of_nonneg_left (ih _ (by rw [lastK_append,h0])) (weight_nonneg ..)
      _ ≤ B ^ (k + 1) := by
        rw [← Finset.sum_mul, pow_succ']
        exact mul_le_mul_of_nonneg_right hmoment (pow_nonneg (zero_le_one.trans B_one) _)

/-- Charge the common excess on every draw. Only a request needs a
second term. This is valid even when both transitions give the same output. -/
theorem active_sum {β : ℝ} (hβ : 1 < β) (hb : LocalBounds deg β)
    (p : ℕ × ℕ) (hh : (isigmaBounds deg).1 ≤ p.1 ∧ p.1 ≤ (isigmaBounds deg).2 ∧
        p.2 < 2 ^ 64)
    (s : Finset (ℤ × ℕ)) (k r : ℕ) :
    ∑ a ∈ s, weight deg β p (r + 1) a * (1 + E k a.2) ≤
      A β * (1 + E k (r + 1)) + h * E k r := by
  classical
  obtain ⟨ha,hreq,_⟩ := hb p.1 p.2 hh.1 hh.2.1 hh.2.2
  let L := weight deg β p (r + 1)
  have ht : ∑ a ∈ s, L a ≤ A β :=
    (step_sum_le hβ deg p (r + 1) hh.2.2 s).trans (by rw [stepMoment_succ]; exact ha)
  have ht' : ∑ a ∈ s.filter (fun a => a.2 = r), L a ≤ h :=
    (request_sum_le β deg p r hh.2.2 s).trans (by rw [boundaryMoment_succ]; exact hreq)
  calc
    _ ≤ ∑ a ∈ s, (L a * (1 + E k (r + 1)) + (if a.2 = r then L a else 0) * E k r) := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hzero : dens (K deg p (r + 1)) a = 0
      · simp [L, weight, hzero]
      change L a * (1 + E k a.2) ≤ _
      rcases K_snd deg p (r + 1) a hzero with ha' | ha'
      · rw [ha', ite_eq_right (by omega)]
        simp
      · have heq : a.2 = r := by omega
        rw [heq, ite_eq_left rfl]
        have hx : 0 ≤ L a * E k (r + 1) :=
          mul_nonneg (weight_nonneg ..) (E_nonneg ..)
        linarith only [hx]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter]
      exact add_le_add (mul_le_mul_of_nonneg_right ht (add_nonneg zero_le_one (E_nonneg ..)))
        (mul_le_mul_of_nonneg_right ht' (E_nonneg ..))

/-- Direct induction from the conditional mixture. The proof needs just
A ≥ 1, the local moment bounds, and nonnegative relative excess. -/
theorem F_induction {β : ℝ} (hβ : 1 < β) (hb : LocalBounds deg β)
    (hπ : PolicyAdmitted deg π) (k : ℕ) (pre : List (ℤ × ℕ)) :
    F deg π β k pre ≤ A β ^ k * (1 + E k (lastK pre)) := by
  have ha := A_one hβ
  have ha0 : 0 ≤ A β := zero_le_one.trans ha
  induction k generalizing pre with
  | zero => simp [F_zero deg π hβ]
  | succ k ih =>
    cases hr : lastK pre with
    | zero =>
      rw [E_empty, add_sub_cancel]
      exact (F_empty deg π hβ hb hπ _ pre hr).trans
        (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans B_one) _) (one_le_pow₀ ha))
    | succ r =>
      let p := drawParams π (pre.map Prod.fst)
      let s := (kernel_finite deg π pre).toFinset
      let L := weight deg β p (r + 1)
      have hmix := F_expectation deg π hβ hπ k pre
      dsimp only at hmix
      change F deg π β (k + 1) pre ≤
        ∑ a ∈ s, weight deg β p (lastK pre) a * F deg π β k (pre ++ [a]) at hmix
      rw [hr] at hmix
      refine hmix.trans ?_
      change ∑ a ∈ s, L a * F deg π β k (pre ++ [a]) ≤ _
      calc
        _ ≤ ∑ a ∈ s, A β ^ k * (L a * (1 + E k a.2)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have ht := ih (pre ++ [a])
          rw [lastK_append] at ht
          rw [mul_left_comm (A β ^ k)]
          exact mul_le_mul_of_nonneg_left ht (weight_nonneg ..)
        _ ≤ A β ^ k * (A β * (1 + E k (r + 1)) + h * E k r) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (active_sum deg hβ hb p (drawParams_admitted hπ _) s k r) (pow_nonneg ha0 _)
        _ ≤ _ := by
          rw [E_step, pow_succ, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha0 _)
          have hx := le_mul_of_one_le_left (mul_nonneg h_nonneg (E_nonneg k r)) ha
          linarith only [hx]

theorem F_bound {β : ℝ} (hβ : 1 < β) (_hab : A β ≤ B) (hb : LocalBounds deg β)
    (hπ : PolicyAdmitted deg π) (k : ℕ) (pre : List (ℤ × ℕ)) :
    F deg π β k pre ≤ A β ^ k * (1 + E k (lastK pre)) :=
  F_induction deg π hβ hb hπ k pre

theorem block_divergence_of_bounds {β : ℝ} (hβ : 2680 ≤ β) (hab : A β ≤ B)
    (hb : LocalBounds deg β) (hπ : PolicyAdmitted deg π) :
    renyiNatPMF β (blockDist deg π) (gaussBlockDist π) < 128 * (7 / 2^81) := by
  have hβ1 : 1 < β := by linarith
  have hF := F_bound deg π hβ1 hab hb hπ 128 []
  have hp := F_positive deg π hβ1 hπ 128 []
  have hlog := Real.log_le_log hp hF
  exact (div_le_div_of_nonneg_right hlog (sub_nonneg.mpr hβ1.le)).trans_lt (log_bound hβ)

end FalconQ64.Math.FullBlock
