import FalconQ64.Math.Sensitivity

/-! Per-level control of signed-ratio perturbations by the log-diagonal error. -/

namespace FalconQ64.Math.Sensitivity

open FalconQ64.Math (idealLevel te_idealLevel_pos)

/-- The two log-child coordinates are nonexpansive in the Euclidean norm. -/
private theorem log_children_contract {x y x' y' : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y') :
    (Real.log (arith x' y') - Real.log (arith x y)) ^ 2 +
        (Real.log (harm x' y') - Real.log (harm x y)) ^ 2 ≤
      (Real.log x' - Real.log x) ^ 2 + (Real.log y' - Real.log y) ^ 2 := by
  have hlip := ip_lip ip_hasDerivAt_lc (M := 1) (fun u => by
    rw [abs_div, abs_of_pos (Real.cosh_pos u), div_le_one (Real.cosh_pos u)]
    exact (abs_le.2 ⟨by linarith [Real.cosh_add_sinh u, Real.exp_pos u],
      by linarith [Real.cosh_sub_sinh u, Real.exp_pos (-u)]⟩))
    ((Real.log x' - Real.log y') / 2) ((Real.log x - Real.log y) / 2)
  simp only [one_mul] at hlip
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
  rw [sq_abs, sq_abs] at hsq
  rw [ip_log_arith hx hy, ip_log_arith hx' hy', ip_log_harm hx hy, ip_log_harm hx' hy']
  nlinarith [hsq]

private theorem sinh_abs_bound (h : ℝ) : |Real.sinh h| ≤ Real.exp |h| * |h| := by
  let I := Set.Icc (-|h|) |h|
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith [abs_nonneg h], abs_nonneg h⟩
  have hh : h ∈ I := ⟨neg_abs_le h, le_abs_self h⟩
  have hb : ∀ x ∈ I, ‖Real.cosh x‖ ≤ Real.exp |h| := by
    intro x hx
    have hxh := abs_le.2 hx
    have hc := ip_cosh_le x 0
    rw [sub_zero, Real.cosh_zero, mul_one] at hc
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos x)]
    exact hc.trans (Real.exp_le_exp.2 hxh)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sinh)
    (f' := Real.cosh) (s := I) (fun x _ => (ip_hasDerivAt_sinh x).hasDerivWithinAt) hb
    (convex_Icc _ _) h0 hh
  simpa only [Real.norm_eq_abs, Real.sinh_zero, sub_zero] using hm

/-- Multiplication by the ideal weight's square root cancels its denominator. -/
private theorem weighted_ratio_delta (d r : ℝ) :
    |Real.sinh r / Real.cosh r - Real.sinh d / Real.cosh d| * Real.cosh d ≤
      Real.exp |r - d| * |r - d| := by
  have hc : (Real.sinh r / Real.cosh r - Real.sinh d / Real.cosh d) * Real.cosh d =
      Real.sinh (r - d) / Real.cosh r := by
    rw [Real.sinh_sub]
    field_simp [(Real.cosh_pos d).ne', (Real.cosh_pos r).ne']
  calc _ = |Real.sinh (r - d) / Real.cosh r| := by
              rw [← hc, abs_mul, abs_of_pos (Real.cosh_pos d)]
       _ ≤ |Real.sinh (r - d)| := by
              rw [abs_div, abs_of_pos (Real.cosh_pos r)]
              exact div_le_self (abs_nonneg _) (by nlinarith [Real.cosh_sq r, sq_nonneg (Real.sinh r), Real.cosh_pos r])
       _ ≤ _ := sinh_abs_bound _

private noncomputable def levelLogSq (a : ℕ → ℝ) (R : ℕ → ℕ → ℝ) (N d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (Real.log (R d i) - Real.log (idealLevel a N d i)) ^ 2

private theorem level_log_contract (L : ℕ) (a : ℕ → ℝ) (ha : ∀ i < 2 ^ L, 0 < a i)
    (R : ℕ → ℕ → ℝ) (d : ℕ) (hd : d < L) (hRd : ∀ i < 2 ^ L, 0 < R d i) :
    ∑ i ∈ Finset.range (2 ^ L), (Real.log (childStep (R d) (2 ^ L) d i) -
        Real.log (childStep (idealLevel a (2 ^ L) d) (2 ^ L) d i)) ^ 2 ≤
      levelLogSq a R (2 ^ L) d := by
  have hI := te_idealLevel_pos a L ha d hd.le
  have e1 := childStep_sum2 (R d) (idealLevel a (2 ^ L) d) L d hd
    (fun u v => (Real.log u - Real.log v) ^ 2)
  have e2 := sum_pairs_pow (fun i => (Real.log (R d i) - Real.log (idealLevel a (2 ^ L) d i)) ^ 2)
    L (by omega)
  unfold levelLogSq
  beta_reduce at e1 e2
  rw [e1, e2]
  apply Finset.sum_le_sum
  intro k hk
  have hi := pair_index_lt L k (Finset.mem_range.1 hk)
  exact log_children_contract (hI (2 * k) (by omega)) (hI _ hi) (hRd (2 * k) (by omega)) (hRd _ hi)

/-- Per level, the weighted squared signed-ratio error is at most half the squared
log-diagonal error times the relative-error exponential. Summing the uniform bound
over the levels gives the factor `L`. Only positivity of the ideal root is used. -/
theorem level_input_part (L : ℕ) (a : ℕ → ℝ) (hR : RootMeans a L) (R : ℕ → ℕ → ℝ) (eta bLog beta : ℝ)
    (_heta0 : 0 ≤ eta) (heta1 : eta < 1 / 2) (hb : 0 ≤ bLog) (hbeta : 0 ≤ beta)
    (hRpos : ∀ d ≤ L, ∀ i < 2 ^ L, 0 < R d i)
    (hclose : ∀ d < L, ∀ i < 2 ^ L,
      |R d i / idealLevel a (2 ^ L) d i - 1| ≤ eta)
    (hroot : Real.sqrt (∑ i ∈ Finset.range (2 ^ L),
      (Real.log (R 0 i) - Real.log (a i)) ^ 2) ≤ bLog)
    (hstep : ∀ d < L, Real.sqrt (∑ i ∈ Finset.range (2 ^ L),
      (Real.log (R (d + 1) i) - Real.log (childStep (R d) (2 ^ L) d i)) ^ 2) ≤ beta) :
    pairJ a (2 ^ L)
        (fun d k => signedRatio (R d (2 * k)) (R d (2 * k + 1)) -
          signedRatio (pairX a (2 ^ L) d k) (pairY a (2 ^ L) d k)) ≤
      (L : ℝ) * (Real.exp (2 * eta / (1 - eta)) * (bLog + L * beta) ^ 2 / 2) := by
  let N := 2 ^ L
  let e := fun d i => Real.log (R d i) - Real.log (idealLevel a N d i)
  let W := Real.exp (2 * eta / (1 - eta))
  have hw : 0 ≤ W := (Real.exp_pos _).le
  have hnorm : ∀ d ≤ L, Real.sqrt (levelLogSq a R N d) ≤ bLog + d * beta := by
    intro d
    induction d with
    | zero => intro _; simpa [levelLogSq, N, idealLevel] using hroot
    | succ d ih =>
      intro hd
      have hd' : d < L := by omega
      have hcon := Real.sqrt_le_sqrt (level_log_contract L a hR.pos R d hd' (hRpos d hd'.le))
      have hm := ip_mink_const (Finset.range N)
        (fun i => Real.log (R (d + 1) i) - Real.log (childStep (R d) N d i))
        (fun i => Real.log (childStep (R d) N d i) - Real.log (childStep (idealLevel a N d) N d i)) 0 le_rfl
      simp only [add_zero, sub_add_sub_cancel] at hm
      have h1 : Real.sqrt (levelLogSq a R N (d + 1)) ≤ _ := hm
      have hi := ih hd'.le
      have hl := hstep d hd'
      change Real.sqrt (levelLogSq a R N (d + 1)) ≤ bLog + (↑(d + 1) : ℝ) * beta
      push_cast
      change Real.sqrt _ ≤ Real.sqrt (levelLogSq a R N d) at hcon
      change Real.sqrt (∑ i ∈ Finset.range N,
        (Real.log (R (d + 1) i) - Real.log (childStep (R d) N d i)) ^ 2) ≤ beta at hl
      linarith
  have hp : ∀ d < L, ∀ k < N / 2,
      (signedRatio (R d (2 * k)) (R d (2 * k + 1)) -
          signedRatio (pairX a N d k) (pairY a N d k)) ^ 2 * ratioAH (pairX a N d k) (pairY a N d k) ≤
        W / 2 * (e d (2 * k) ^ 2 + e d (2 * k + 1) ^ 2) := by
    intro d hd k hk
    have hi := pair_index_lt L k hk
    have hj : 2 * k < 2 ^ L := by omega
    have px : 0 < pairX a N d k := te_idealLevel_pos a L hR.pos _ hd.le _ hj
    have py : 0 < pairY a N d k := te_idealLevel_pos a L hR.pos _ hd.le _ hi
    have px' := hRpos d hd.le _ hj
    have py' := hRpos d hd.le _ hi
    obtain ⟨-, -, sr, wt⟩ := ip_pair_param px py
    obtain ⟨-, -, sr', -⟩ := ip_pair_param px' py'
    rw [sr, sr', wt]
    let δ := (Real.log (pairX a N d k) - Real.log (pairY a N d k)) / 2
    let δ' := (Real.log (R d (2 * k)) - Real.log (R d (2 * k + 1))) / 2
    have changeδ : δ' - δ = (e d (2 * k) - e d (2 * k + 1)) / 2 := by
      dsimp [δ, δ', e, pairX, pairY]; ring
    have hentry : ∀ i < N, |e d i| ≤ eta / (1 - eta) := by
      intro i hi
      have pi := te_idealLevel_pos a L hR.pos _ hd.le i hi
      have pi' := hRpos d hd.le i hi
      dsimp [e]
      rw [← Real.log_div pi'.ne' pi.ne']
      exact ip_abs_log_le (div_pos pi' pi) (by linarith) (hclose d hd i hi)
    have hδ : |δ' - δ| ≤ eta / (1 - eta) := by
      rw [changeδ, abs_div, abs_two, div_le_iff₀ (by norm_num)]
      linarith [abs_sub (e d (2*k)) (e d (2*k+1)), hentry _ hj, hentry _ hi]
    have hexp : Real.exp |δ' - δ| ^ 2 ≤ W := by
      rw [sq, ← Real.exp_add]; apply Real.exp_le_exp.2
      rw [mul_div_assoc]; linarith
    have hpairSq : (δ' - δ) ^ 2 ≤ (e d (2*k) ^ 2 + e d (2*k+1) ^ 2) / 2 := by
      rw [changeδ]; nlinarith [sq_nonneg (e d (2*k) + e d (2*k+1))]
    have hwt := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.cosh_pos δ).le)
      (weighted_ratio_delta δ δ') 2
    rw [mul_pow, mul_pow, sq_abs, sq_abs] at hwt
    exact hwt.trans ((mul_le_mul hexp hpairSq (sq_nonneg _) hw).trans_eq (by ring))
  unfold pairJ
  rw [Nat.log2_two_pow]
  calc _ ≤ ∑ d ∈ Finset.range L, W * (bLog + L * beta) ^ 2 / 2 := by
            apply Finset.sum_le_sum
            intro d hd
            have hd' := Finset.mem_range.1 hd
            have he := sum_pairs_pow (fun i => e d i ^ 2) L (by omega)
            have hs := (Real.sqrt_le_left (by positivity : 0 ≤ bLog + L * beta)).mp
              ((hnorm d hd'.le).trans (by gcongr))
            calc _ ≤ ∑ k ∈ Finset.range (N / 2), W / 2 * (e d (2*k)^2 + e d (2*k+1)^2) := by
                      apply Finset.sum_le_sum
                      intro k hk
                      exact hp d hd' k (Finset.mem_range.1 hk)
                 _ = W / 2 * levelLogSq a R N d := by
                      rw [← Finset.mul_sum, ← he]; rfl
                 _ ≤ _ := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ W / 2)).trans_eq (by ring)
       _ = _ := by simp [W]

end FalconQ64.Math.Sensitivity
