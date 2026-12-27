import FalconQ64.Math.BoundedPathSupport
import FalconQ64.Math.BoundedPrefix
import FalconQ64.Math.BoundedResidual

/-! This earlier argument restricts each conditional support to a finite set.
Use `FullGaussian.sequential_gaussians` in `FullGaussianPath.lean` for
Theorem 4 on entire integer paths. -/

namespace FalconQ64.Math.Adaptive

open FalconQ64.Spec.PathDist

/-- With nonempty finite conditional supports and positive transition masses there,
the likelihood moment used in the comparison is a genuine positive finite sum.
This also covers the single empty path when the number of draws is zero. -/
theorem bounded_moment_well_defined (X : PrefixData) (m : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (hSne : ∀ h : List ℤ, h.length < m → Supported X.supp [] h → (X.S h).Nonempty)
    (hV : ∀ h : List ℤ, h.length < m → Supported X.supp [] h → ∀ z ∈ X.S h, 0 < X.vKernel h z)
    (hP : ∀ h : List ℤ, h.length < m → Supported X.supp [] h → ∀ z, 0 < X.pKernel h z) :
    Summable (fun l => seqDens X.vKernel m [] l ^ γ * seqDens X.pKernel m [] l ^ (1-γ)) ∧
      0 < likMoment γ (seqDens X.vKernel m []) (seqDens X.pKernel m []) := by
  classical
  have hnil : Supported X.supp [] [] := fun i hi => by simp at hi
  have hex : ∀ n (h : List ℤ), h.length+n=m → Supported X.supp [] h →
      (pathsOf X.S n h).Nonempty := by
    intro n
    induction n with
    | zero => intro h hl hh; simp [pathsOf]
    | succ n ih =>
      intro h hl hh
      obtain ⟨z,hz⟩ := hSne h (by omega) hh
      obtain ⟨l,hl'⟩ := ih (h++[z]) (by simp; omega) (extend_mem X hh hz)
      exact ⟨z::l, Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr ⟨l,hl',rfl⟩⟩⟩
  have hout (l : List ℤ) (hl : l ∉ pathsOf X.S m []) :
      seqDens X.vKernel m [] l ^ γ * seqDens X.pKernel m [] l ^ (1-γ) = 0 := by
    have hzero : seqDens X.vKernel m [] l = 0 := by
      by_contra hn
      exact hl (mem_pathsOf X.vKernel X.S (fun h z hz => by
        by_contra hz'; exact hz (vKernel_zero X h z hz')) m [] l hn)
    simp [hzero,Real.zero_rpow hγ]
  refine ⟨summable_of_ne_finset_zero (s := pathsOf X.S m []) hout, ?_⟩
  unfold likMoment
  rw [tsum_eq_sum hout]
  apply Finset.sum_pos _ (hex m [] (by simp) hnil)
  intro l hl
  have ht := tilt_path_factor X m γ (fun h z => X.vKernel h z^γ * X.pKernel h z^(1-γ))
    (fun _ => 1) hV hP (fun _ _ _ _ _ => (mul_one _).symm) m [] l hnil (by simp) hl
  exact mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos ht.2.1 _)

/-- Comparison with finite conditional supports. The support bound controls only
the exponential remainder and the shift under the conditional likelihood tilt.
The leading term uses the conditional second moment of the residual. -/
theorem bounded_adaptive_moment (k : Consts) (X : PrefixData) (m : ℕ) (a : ℕ → ℝ) (M : ℝ)
    (hγ : 1 < k.γ) (hτ0 : 0 ≤ k.τ) (hτ1 : k.τ < 1)
    (hK : Real.exp (k.γ * k.ℓ) / (1 - k.τ) ≤ k.K)
    (_hb : 0 ≤ k.b) (ha : ∀ i, 0 ≤ a i) (hA : ∑ i ∈ Finset.range m, a i ≤ k.A)
    (hD : 0 < k.D) (_hM : 0 ≤ M)
    (hsmall : (k.γ*(k.γ-1)/2)*k.boundedY m (k.boundedU M)<1)
    (htail : ∀ h : List ℤ, h.length < m → Supported X.supp [] h →
      Real.exp (-k.tStar) ≤ ∑ z ∈ X.S h, X.pKernel h z)
    (hw : ∀ h : List ℤ, h.length < m → Supported X.supp [] h →
      ∀ z ∈ X.S h, Real.exp (-k.ℓ) ≤ X.w h z ∧ X.w h z ≤ 1)
    (hs : ∀ h : List ℤ, h.length < m → Supported X.supp [] h → 0 < X.s h)
    (hR : ∀ h : List ℤ, h.length < m → Supported X.supp [] h → |X.R h - 1| ≤ k.ε)
    (hsigma : ∀ h : List ℤ, h.length < m → Supported X.supp [] h →
      ∀ v : ℝ, 0 ≤ v → v ≤ k.γ → 5 / 4 ≤ X.t h / Real.sqrt (mixD (X.t h) (X.s h) v))
    (htilt : ∀ h : List ℤ, h.length < m → Supported X.supp [] h →
      ∀ v : ℝ, 0 ≤ v → v ≤ k.γ → 1 - k.τ ≤ ∑ z ∈ X.S h, X.mixGauss h v z)
    (hW : ∀ l : List ℤ, l.length = m → Supported X.supp [] l → X.W l ≤ k.b + X.quad a l)
    (hres : ∀ h : List ℤ, h.length < m → Supported X.supp [] h →
      ∀ z ∈ X.S h, |X.x h z| ≤ M) :
    renyiNatT k.γ (seqDens X.vKernel m []) (seqDens X.pKernel m []) ≤ k.boundedBound m M := by
  classical
  have hγ0 : k.γ ≠ 0 := by linarith
  have hden : 0 < 1-(k.γ*(k.γ-1)/2)*k.boundedY m (k.boundedU M) := by linarith
  let P := pathsOf X.S m []
  have hoff (l : List ℤ) (hl : l ∉ P) : seqDens X.vKernel m [] l = 0 := by
    by_contra hn
    exact hl (mem_pathsOf X.vKernel X.S (fun h z hz => by
      by_contra hz'; exact hz (vKernel_zero X h z hz')) m [] l hn)
  have hfinite : likMoment k.γ (seqDens X.vKernel m []) (seqDens X.pKernel m []) =
      ∑ l ∈ P, seqDens X.vKernel m [] l ^ k.γ * seqDens X.pKernel m [] l ^ (1-k.γ) := by
    exact tsum_eq_sum (s := P) fun l hl => by simp [hoff l hl, Real.zero_rpow hγ0]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    unfold renyiNatT
    rw [hfinite]
    simp only [P,pathsOf, Finset.sum_singleton,seqDens,Real.one_rpow,mul_one,Real.log_one,zero_div]
    unfold Consts.boundedBound
    simp only [Nat.cast_zero,zero_mul,zero_add]
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hden.le
  have hnil : Supported X.supp [] [] := fun i hi => by simp at hi
  have hSne h (hl : h.length < m) (hh : Supported X.supp [] h) : (X.S h).Nonempty := by
    by_contra hne
    have h := htail h hl hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at h
    linarith [Real.exp_pos (-k.tStar)]
  have hTpos h (hl : h.length<m) (hh : Supported X.supp [] h) : 0 < X.t h :=
    lt_of_lt_of_le (by norm_num) (t_ge_of_sigma X h hγ (hsigma _ hl hh))
  have hV h (hl : h.length<m) (hh : Supported X.supp [] h) (z) (hz : z ∈ X.S h) :
      0 < X.vKernel h z := vKernel_pos X h (hTpos _ hl hh) (hSne _ hl hh)
        (fun z hz => (Real.exp_pos _).trans_le (hw _ hl hh z hz).1) z hz
  have hP h (hl : h.length<m) (hh : Supported X.supp [] h) (z : ℤ) : 0 < X.pKernel h z :=
    discreteGaussian_pos (one_div_ne_zero (hs _ hl hh).ne') z
  let mass := fun h z => X.vKernel h z ^ k.γ * X.pKernel h z ^ (1-k.γ)
  let E := fun h => ∑ z ∈ X.S h, mass h z
  let T := fun h z => max 0 (mass h z / E h)
  have hE h (hl : h.length<m) (hh : Supported X.supp [] h) : 0 < E h :=
    Finset.sum_pos (fun z hz => mul_pos (Real.rpow_pos_of_pos (hV _ hl hh z hz) _)
      (Real.rpow_pos_of_pos (hP _ hl hh z) _)) (hSne _ hl hh)
  have hTr h (hl : h.length<m) (hh : Supported X.supp [] h) (z) (hz : z ∈ X.S h) :
      T h z = mass h z / E h := max_eq_right (div_nonneg
        (mul_nonneg (Real.rpow_nonneg (hV _ hl hh z hz).le _) (Real.rpow_nonneg (hP _ hl hh z).le _))
        (hE _ hl hh).le)
  have hT0 h z : 0 ≤ T h z := le_max_left _ _
  have hT1 h (hl : h.length<m) (hh : Supported X.supp [] h) : ∑ z ∈ X.S h, T h z=1 := by
    calc ∑ z ∈ X.S h, T h z = ∑ z ∈ X.S h, mass h z / E h :=
          Finset.sum_congr rfl (hTr _ hl hh)
      _ = 1 := by rw [← Finset.sum_div]; exact div_self (hE _ hl hh).ne'
  let t := seqDens T m []
  have ht l : 0 ≤ t l := seqDens_nonneg T hT0 _ _ _
  have ht1 : ∑ l ∈ P, t l = 1 := by
    simpa only [pathAvg,mul_one] using (avg_one X T m hT1 m [] hnil (by simp))
  have hpath l (hl : l ∈ P) : l.length=m ∧ Supported X.supp [] l := sup_path m [] l hl
  have h0 l : 0 ≤ X.W l := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hU l (hl : l ∈ P) := path_W_bounded k X a M m ha hA hW hres l (hpath l hl).1 (hpath l hl).2
  have hd := prefix_delta_bounded k X a M m ha hA hW hres hSne
  let C := (Real.sqrt (k.K * gaussC2 / k.D) +
    (k.γ-1)*(1+k.ε)*Real.sqrt (k.boundedU M)/k.D)^2
  have hCT h (hl : h.length<m) (hh : Supported X.supp [] h) :
      ∑ z ∈ X.S h, T h z * X.x h z^2 ≤ C := by
    calc ∑ z ∈ X.S h, T h z * X.x h z^2 =
        ∑ z ∈ X.S h, (mass h z / E h) * X.x h z^2 :=
          Finset.sum_congr rfl fun z hz => by rw [hTr h hl hh z hz]
      _ ≤ _ := bounded_residual_second k X h hγ hτ1 hK hD (hSne _ hl hh) (hw _ hl hh)
        (hs _ hl hh) (hR _ hl hh) (hTpos _ hl hh) (hsigma _ hl hh _ (by linarith) le_rfl)
        (htilt _ hl hh _ (by linarith) le_rfl) (hd _ hl hh)
  have hB : ∑ l ∈ P, t l * X.W l ≤ k.boundedB M := by
    have hq := avg_quad X a m T C ha hT0 hT1 hCT m [] hnil (by simp)
    simp only [pathAvg, List.nil_append, PrefixData.quad, List.length_nil, Finset.range_zero,
      Finset.sum_empty, zero_add] at hq
    calc ∑ l ∈ P, t l * X.W l ≤ ∑ l ∈ P, t l*(k.b+X.quad a l) :=
          Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
            (hW l (hpath l hl).1 (hpath l hl).2) (ht l)
      _ = k.b + ∑ l ∈ P, t l*X.quad a l := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,ht1,one_mul]
      _ ≤ k.b + C * k.A := add_le_add_right (hq.trans (mul_le_mul_of_nonneg_left hA (sq_nonneg _))) _
      _ = _ := by unfold Consts.boundedB; dsimp [C]; ring
  have hBP : 0 ≤ k.boundedP := Real.sqrt_nonneg _
  have hBQ : 0 ≤ k.boundedQ := by
    have he := (abs_nonneg _).trans (hR [] hm hnil)
    obtain ⟨z,hz⟩ := hSne [] hm hnil
    have h := (hw [] hm hnil z hz).1.trans (hw [] hm hnil z hz).2
    have hn := Real.exp_le_one_iff.mp h
    have hl : 0 ≤ k.ℓ := by linarith
    unfold Consts.boundedQ; positivity
  let kk := k.γ*(k.γ-1)/2
  have hk : 0 ≤ kk := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hproduct l (hl : l ∈ P) : prodAlong (fun h _ => E h) [] l ≤
      Real.exp ((k.γ-1)*m*k.tStar + kk*k.boundedY m (X.W l)) := by
    obtain ⟨hlen,hsup⟩ := hpath _ hl
    rw [prodAlong_eq_prod,hlen]; simp only [List.nil_append]
    let g := fun i => (k.boundedP * |X.Δ (l.take i)|+k.boundedQ)^2
    have hp i (hi : i ∈ Finset.range m) : (l.take i).length<m ∧ Supported X.supp [] (l.take i) :=
      ⟨by simp [hlen, Nat.min_eq_left (Finset.mem_range.mp hi).le,Finset.mem_range.mp hi],
       supported_take _ _ _ hsup i⟩
    calc ∏ i ∈ Finset.range m, E (l.take i) ≤
        ∏ i ∈ Finset.range m, Real.exp (kk*g i + (k.γ-1)*k.tStar) := by
          apply Finset.prod_le_prod₀ (fun i hi => (hE _ (hp _ hi).1 (hp _ hi).2).le)
          intro i hi
          obtain ⟨hj,hh⟩ := hp _ hi
          exact prefix_moment_bounded k X (l.take i) hγ hτ0 hτ1 hK hD
            (htail _ hj hh) (hw _ hj hh) (hs _ hj hh) (hR _ hj hh) (hsigma _ hj hh) (htilt _ hj hh)
      _ ≤ _ := by
          rw [← Real.exp_sum, Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
            Finset.card_range,nsmul_eq_mul]
          have hc := path_curvature k X l hBP hBQ
          rw [hlen] at hc
          apply Real.exp_le_exp.2
          linarith [mul_le_mul_of_nonneg_left (show ∑ i ∈ Finset.range m, g i ≤ _ from hc) hk]
  have hfac := tilt_path_factor X m k.γ T E hV hP (fun h hl hh z hz => by
    rw [hTr _ hl hh _ hz,div_mul_cancel₀ _ (hE _ hl hh).ne'])
  have hmoment : likMoment k.γ (seqDens X.vKernel m []) (seqDens X.pKernel m []) ≤
      Real.exp ((k.γ-1)*k.boundedBound m M) := by
    rw [hfinite]
    calc _ ≤ ∑ l ∈ P, Real.exp ((k.γ-1)*m*k.tStar) * (t l * Real.exp (kk*k.boundedY m (X.W l))) := by
          apply Finset.sum_le_sum
          intro l hl
          rw [(hfac m [] l hnil (by simp) hl).2.2]
          have hle := mul_le_mul_of_nonneg_left (hproduct l hl) (ht l)
          rw [Real.exp_add] at hle
          exact hle.trans_eq (by ring)
      _ ≤ Real.exp ((k.γ-1)*m*k.tStar) * Real.exp
          (kk*k.boundedY m (k.boundedB M)/(1-kk*k.boundedY m (k.boundedU M))) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (finite_remainder P t X.W hBP (mul_nonneg hBQ (Real.sqrt_nonneg _)) hk
              (fun l _ => ht l) ht1 (fun l _ => h0 l) hU hB hsmall) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; unfold Consts.boundedBound; dsimp [kk]; ring
  have hpos := (bounded_moment_well_defined X m hγ0 hSne hV hP).2
  unfold renyiNatT
  apply (div_le_iff₀ (by linarith : 0 < k.γ-1)).2
  have hlog := Real.log_le_log hpos hmoment
  simpa [Real.log_exp,mul_comm] using hlog

/-- The zero tilt is the reference Gaussian. A common omitted probability τ
therefore gives the exact logarithmic reference cost at each prefix. -/
theorem prefix_tail_of_zero_tilt (X : PrefixData) (h : List ℤ) {τ tStar : ℝ}
    (ht : 0 < X.t h) (hs : 0 < X.s h) (hτ : τ < 1)
    (hcost : -Real.log (1 - τ) ≤ tStar)
    (hmass : 1 - τ ≤ ∑ z ∈ X.S h, X.mixGauss h 0 z) :
    Real.exp (-tStar) ≤ ∑ z ∈ X.S h, X.pKernel h z := by
  obtain ⟨_, hc, hv⟩ := mix_at_zero (X.c h) (X.c0 h) (X.t h) (X.s h) ht hs
  simp only [PrefixData.mixGauss, hc, hv] at hmass
  calc Real.exp (-tStar) ≤ Real.exp (Real.log (1 - τ)) := Real.exp_le_exp.2 (by linarith)
       _ = 1 - τ := Real.exp_log (sub_pos.mpr hτ)
       _ ≤ _ := hmass

/-- Finite-support comparison with one omitted-mass hypothesis, valid also at tilt zero.
Taking `k.tStar = -log (1-k.τ)` gives the paper's exact logarithmic bound. -/
theorem bounded_adaptive_moment_common_tail (k : Consts) (X : PrefixData) (m : ℕ) (a : ℕ → ℝ) (M : ℝ)
    (hγ : 1 < k.γ) (hτ0 : 0 ≤ k.τ) (hτ1 : k.τ < 1)
    (hK : Real.exp (k.γ * k.ℓ) / (1 - k.τ) ≤ k.K)
    (hb : 0 ≤ k.b) (ha : ∀ i, 0 ≤ a i) (hA : ∑ i ∈ Finset.range m, a i ≤ k.A)
    (hD : 0 < k.D) (hM : 0 ≤ M)
    (hsmall : (k.γ*(k.γ-1)/2)*k.boundedY m (k.boundedU M)<1)
    (hcommon : -Real.log (1 - k.τ) ≤ k.tStar)
    (hw : ∀ h : List ℤ, h.length < m → Supported X.supp [] h →
      ∀ z ∈ X.S h, Real.exp (-k.ℓ) ≤ X.w h z ∧ X.w h z ≤ 1)
    (hs : ∀ h : List ℤ, h.length < m → Supported X.supp [] h → 0 < X.s h)
    (hR : ∀ h : List ℤ, h.length < m → Supported X.supp [] h → |X.R h - 1| ≤ k.ε)
    (hsigma : ∀ h : List ℤ, h.length < m → Supported X.supp [] h →
      ∀ v : ℝ, 0 ≤ v → v ≤ k.γ → 5 / 4 ≤ X.t h / Real.sqrt (mixD (X.t h) (X.s h) v))
    (htilt : ∀ h : List ℤ, h.length < m → Supported X.supp [] h →
      ∀ v : ℝ, 0 ≤ v → v ≤ k.γ → 1 - k.τ ≤ ∑ z ∈ X.S h, X.mixGauss h v z)
    (hW : ∀ l : List ℤ, l.length = m → Supported X.supp [] l → X.W l ≤ k.b + X.quad a l)
    (hres : ∀ h : List ℤ, h.length < m → Supported X.supp [] h →
      ∀ z ∈ X.S h, |X.x h z| ≤ M) :
    renyiNatT k.γ (seqDens X.vKernel m []) (seqDens X.pKernel m []) ≤ k.boundedBound m M := by
  apply bounded_adaptive_moment k X m a M hγ hτ0 hτ1 hK hb ha hA hD hM hsmall
    _ hw hs hR hsigma htilt hW hres
  intro h hl hh
  exact prefix_tail_of_zero_tilt X h
    (lt_of_lt_of_le (by norm_num) (t_ge_of_sigma X h hγ (hsigma h hl hh)))
    (hs h hl hh) hτ1 hcommon (htilt h hl hh 0 le_rfl (by linarith))

end FalconQ64.Math.Adaptive
