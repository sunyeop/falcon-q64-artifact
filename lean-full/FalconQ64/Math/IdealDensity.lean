/-
Moment generating function and tails of `⟨u, X⟩` under the ideal law
`distP f g F G tg` on histories of length `2n`. Here `X = (z − b)𝓑`
is the negative of the candidate in Appendix F.1. The two signs give
the same absolute-value tail bound.

Paper: `gates.tex`, paragraph "Exceptional paths": each Gaussian step has
`E e^{t(Z−c)} = e^{t²σ²/2} Z(c + tσ²)/Z(c) ≤ e^{t²σ²/2}(1+δ_θ)/(1−δ_θ)` (by `gaussNorm_bounds`,
`σ ≥ 5/4`), and `Σ_j σ_j²⟨u, V_j⟩² = s²‖u‖²` (`IdealGeometry.parseval`); applied backwards from the
last leaf this gives `E e^{λ⟨u,X⟩} ≤ c₊ e^{λ²s²‖u‖²/2}`, and Markov's inequality gives the tails.
Rust: none. Python: the one-step MGF, a toy-degree Monte Carlo of the path MGF, and the tail
numbers of `ε_n`.

Hypotheses: only `KeyCond` (no `SignerSetup`): the ideal distribution and its standard deviations depend on the key only.
Proofs: `distP_mgf` by the tower lemma `i2_seqDist_tower` for `seqDist` in `ℝ≥0∞` (Tonelli, no
summability side conditions), with `X = Σ_j r_j V_j` (`residual_identity`), so
`⟨u, X⟩ = Σ_j ⟨u, V_j⟩ r_j` with key-only coefficients, and `parseval`; `stepSigma_ge` gives
`σ ≥ 5/4`, `CandidateDist.k_center_prefix` identifies the kernel's center on the prefix with the
center on the full history; the tails by Markov's inequality on `prob`.
-/
import FalconQ64.Math.IdealGeometry
import FalconQ64.Math.CandidateDist
import FalconQ64.Math.GaussianNormalizer

namespace FalconQ64.Math.IdealDensity

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.IdealGeometry
open FalconQ64.Math.CandidateDist (distP)
open scoped ENNReal

/-- A list history as a history function (the convention of `walkKernel` and `histVec`). -/
def histFn (zs : List ℤ) : History := fun j => zs.getD j 0

/-- The real lattice point `X = (z − b)𝓑` of a list history. -/
noncomputable def xOf {n : ℕ} (f g F G : Poly n) (tg : Target) (zs : List ℤ) : Vec2 n :=
  sigPointR f g F G tg (histFn zs)

/-- The MGF prefactor `((1 + δ_θ)/(1 − δ_θ))^{2n}` (about `1 + 2^-30` at `n = 1024`). -/
noncomputable def mgfFactor (n : ℕ) : ℝ := ((1 + deltaTheta) / (1 - deltaTheta)) ^ (2 * n)

/-! ### Helpers -/

/-- The tower lemma for sequential distributions in `ℝ≥0∞`: if every one-step weighted mass after a prefix
of length `< N` is at most `B (length)`, the expected product of the step weights along `m` draws
after `pre` is at most the product of the bounds (Tonelli; no finiteness of the kernels). -/
theorem i2_seqDist_tower {β : Type} (κ : PathDist.Kernel β) (d : β) (φ : List β → β → ℝ≥0∞)
    (B : ℕ → ℝ≥0∞) (N : ℕ) (hφ : ∀ h : List β, h.length < N → ∑' z, κ h z * φ h z ≤ B h.length) :
    ∀ (m : ℕ) (pre : List β), pre.length + m ≤ N →
      ∑' p, seqDist κ m pre p * ∏ i ∈ Finset.range m, φ (pre ++ p.take i) (p.getD i d) ≤
        ∏ i ∈ Finset.range m, B (pre.length + i)
  | 0, pre, _ => by
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    exact (PMF.tsum_coe _).le
  | m + 1, pre, hm => by
    have hinj : Function.Injective (fun x : β × List β => x.1 :: x.2) := by
      intro a b h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    have hsupp : Function.support (fun p => seqDist κ (m + 1) pre p *
        ∏ i ∈ Finset.range (m + 1), φ (pre ++ p.take i) (p.getD i d)) ⊆
        Set.range (fun x : β × List β => x.1 :: x.2) := by
      intro p hp
      cases p with
      | nil =>
        rw [Function.mem_support] at hp
        exact (hp (by rw [seqDist_nil, zero_mul])).elim
      | cons z zs => exact ⟨(z, zs), rfl⟩
    rw [← hinj.tsum_eq hsupp]
    have hstep : ∀ x : β × List β, seqDist κ (m + 1) pre (x.1 :: x.2) *
        ∏ i ∈ Finset.range (m + 1), φ (pre ++ (x.1 :: x.2).take i) ((x.1 :: x.2).getD i d) =
        (κ pre x.1 * φ pre x.1) * (seqDist κ m (pre ++ [x.1]) x.2 *
          ∏ i ∈ Finset.range m, φ (pre ++ [x.1] ++ x.2.take i) (x.2.getD i d)) := by
      intro x
      rw [seqDist_apply, Finset.prod_range_succ']
      simp only [List.take_succ_cons, List.getD_cons_succ, List.take_zero, List.append_nil,
        List.getD_cons_zero, List.append_assoc, List.singleton_append]
      ring
    have hIH := i2_seqDist_tower κ d φ B N hφ m
    calc ∑' x : β × List β, seqDist κ (m + 1) pre (x.1 :: x.2) *
          ∏ i ∈ Finset.range (m + 1), φ (pre ++ (x.1 :: x.2).take i) ((x.1 :: x.2).getD i d)
        = ∑' x : β × List β, (κ pre x.1 * φ pre x.1) * (seqDist κ m (pre ++ [x.1]) x.2 *
          ∏ i ∈ Finset.range m, φ (pre ++ [x.1] ++ x.2.take i) (x.2.getD i d)) :=
          tsum_congr hstep
      _ = ∑' z, ∑' zs, (κ pre z * φ pre z) * (seqDist κ m (pre ++ [z]) zs *
          ∏ i ∈ Finset.range m, φ (pre ++ [z] ++ zs.take i) (zs.getD i d)) :=
          tsum_prod (f := fun (z : β) (zs : List β) => (κ pre z * φ pre z) *
            (seqDist κ m (pre ++ [z]) zs *
              ∏ i ∈ Finset.range m, φ (pre ++ [z] ++ zs.take i) (zs.getD i d)))
      _ = ∑' z, (κ pre z * φ pre z) * ∑' zs, seqDist κ m (pre ++ [z]) zs *
          ∏ i ∈ Finset.range m, φ (pre ++ [z] ++ zs.take i) (zs.getD i d) := by
          refine tsum_congr fun z => ?_
          rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' z, (κ pre z * φ pre z) * ∏ i ∈ Finset.range m, B (pre.length + 1 + i) := by
          refine tsum_le_tsum fun z => ?_
          gcongr
          have := hIH (pre ++ [z]) (by simp only [List.length_append, List.length_singleton]; omega)
          simpa only [List.length_append, List.length_singleton] using this
      _ = (∑' z, κ pre z * φ pre z) * ∏ i ∈ Finset.range m, B (pre.length + 1 + i) :=
          ENNReal.tsum_mul_right
      _ ≤ B pre.length * ∏ i ∈ Finset.range m, B (pre.length + 1 + i) := by
          gcongr
          exact hφ pre (by omega)
      _ = ∏ i ∈ Finset.range (m + 1), B (pre.length + i) := by
          rw [Finset.prod_range_succ', mul_comm]
          simp only [add_zero]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1
          omega

variable {n : ℕ} {f g F G : Poly n}

theorem i2_n_pow (hK : KeyCond n f g F G) : ∃ L, n = 2 ^ (L + 1) := by
  rcases hK.deg with h | h
  · exact ⟨8, by rw [h]; norm_num⟩
  · exact ⟨9, by rw [h]; norm_num⟩

theorem i2_sigmaSig_pos (hK : KeyCond n f g F G) : 0 < sigmaSig n := by
  have hn : (1 : ℝ) ≤ n := by
    rcases hK.deg with h | h <;> rw [h] <;> norm_num
  unfold sigmaSig
  have h4 : (1 : ℝ) < 4 * (n : ℝ) * (1 + Real.sqrt ((n : ℝ) / 4 * 2 ^ 64)) := by
    have := Real.sqrt_nonneg ((n : ℝ) / 4 * 2 ^ 64)
    nlinarith
  have := Real.log_pos h4
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 12289 by norm_num)
  have := Real.sqrt_pos.2 (show 0 < Real.log (4 * (n : ℝ) * (1 + Real.sqrt ((n : ℝ) / 4 * 2 ^ 64))) /
    (2 * Real.pi ^ 2) by positivity)
  positivity

theorem i2_sigma_pos (hK : KeyCond n f g F G) (j : ℕ) (hj : j < 2 * n) : 0 < stepSigma f g j := by
  have := stepSigma_ge hK j hj
  linarith

theorem i2_deltaTheta : 0 ≤ deltaTheta ∧ deltaTheta < 1 := by
  unfold deltaTheta poissonQ0
  constructor <;> norm_num

theorem i2_gaussPMF_apply (c v : ℝ) (hv : v ≠ 0) (z : ℤ) :
    CandidateDist.gaussPMF c v z = ENNReal.ofReal (discreteGaussian c v z) := by
  rw [← CandidateDist.gaussPMF_dens c v hv z, dens, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- The center used by `distP`'s kernel after the prefix `h`. -/
noncomputable def i2KC (f g F G : Poly n) (tg : Target) (h : List ℤ) : ℝ :=
  ((walk (idealArith (Math.Walk.idealTreeOf f g F G) n) n tg (fun j => h.getD j 0)).centers n).getD
    h.length 0

theorem i2_kernel_apply (hK : KeyCond n f g F G) (tg : Target) (h : List ℤ) (hh : h.length < 2 * n)
    (z : ℤ) :
    WalkDist.walkKernel (idealArith (Math.Walk.idealTreeOf f g F G) n) n tg
        (CandidateDist.pLeaf (Math.Spectrum.slotDiag f g) n) h z =
      ENNReal.ofReal (discreteGaussian (i2KC f g F G tg h) (1 / stepSigma f g h.length) z) :=
  i2_gaussPMF_apply _ _ (one_div_ne_zero (i2_sigma_pos hK _ hh).ne') z

theorem i2KC_take (hK : KeyCond n f g F G) (tg : Target) (zs : List ℤ) (i : ℕ) (hi : i < 2 * n)
    (hil : i ≤ zs.length) :
    i2KC f g F G tg (zs.take i) = (idealCenters f g F G tg (histFn zs)).getD i 0 := by
  obtain ⟨L, hL⟩ := i2_n_pow hK
  have hlen : (zs.take i).length = i := by simp only [List.length_take]; omega
  unfold i2KC
  rw [hlen]
  exact CandidateDist.k_center_prefix _ L n hL tg zs i hi

theorem i2_distP_apply (tg : Target) (zs : List ℤ) :
    distP f g F G tg zs =
      if zs.length = 2 * n then ∏ i ∈ Finset.range (2 * n),
        WalkDist.walkKernel (idealArith (Math.Walk.idealTreeOf f g F G) n) n tg
          (CandidateDist.pLeaf (Math.Spectrum.slotDiag f g) n) (zs.take i) (zs.getD i 0)
      else 0 := by
  unfold distP
  rw [CandidateDist.k3_seqDist_prod _ 0]
  simp only [List.nil_append]

theorem i2_dot2_add (u x y : Vec2 n) : dot2 u (x + y) = dot2 u x + dot2 u y := by
  unfold dot2
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem i2_dot2_smul (u x : Vec2 n) (r : ℝ) : dot2 u (r • x) = r * dot2 u x := by
  unfold dot2
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring

theorem i2_dot2_zero (u : Vec2 n) : dot2 u 0 = 0 := by
  unfold dot2
  simp

theorem i2_dot2_sum (u : Vec2 n) (m : ℕ) (r : ℕ → ℝ) (V : ℕ → Vec2 n) :
    dot2 u (∑ j ∈ Finset.range m, r j • V j) = ∑ j ∈ Finset.range m, r j * dot2 u (V j) := by
  induction m with
  | zero => simp [i2_dot2_zero]
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, i2_dot2_add, i2_dot2_smul, ih]

theorem i2_dens_summable {α : Type} (μ : PMF α) : Summable (fun x => dens μ x) :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

theorem i2_prob_eq {α : Type} (μ : PMF α) (E : Set α) :
    prob μ E = ∑' x, E.indicator (fun x => dens μ x) x := by
  unfold prob
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun x => ?_
    by_cases hx : x ∈ E <;> simp [hx, dens]
  · intro x
    by_cases hx : x ∈ E <;> simp [hx, PMF.apply_ne_top]

/-- From an `ℝ≥0∞` bound on `Σ ofReal F` to summability and the real bound. -/
theorem i2_real_of_ennreal {α : Type} (F : α → ℝ) (hF : ∀ x, 0 ≤ F x) (b : ℝ) (hb : 0 ≤ b)
    (h : ∑' x, ENNReal.ofReal (F x) ≤ ENNReal.ofReal b) : Summable F ∧ ∑' x, F x ≤ b := by
  have hne : ∑' x, ENNReal.ofReal (F x) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable (fun x => (ENNReal.ofReal (F x)).toReal) := ENNReal.summable_toReal hne
  have hF' : (fun x => (ENNReal.ofReal (F x)).toReal) = F := funext fun x => ENNReal.toReal_ofReal (hF x)
  rw [hF'] at hs
  refine ⟨hs, ?_⟩
  calc ∑' x, F x = (∑' x, ENNReal.ofReal (F x)).toReal := by
        rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), hF']
    _ ≤ (ENNReal.ofReal b).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = b := ENNReal.toReal_ofReal hb

/-! ### The density of `distP` -/

/-- `distP` lives on histories of length `2n`. -/
theorem distP_dens_length (tg : Target) (zs : List ℤ) (hl : zs.length ≠ 2 * n) :
    dens (distP f g F G tg) zs = 0 := by
  unfold dens
  rw [i2_distP_apply, ite_eq_right hl, ENNReal.toReal_zero]

/-! ### The sequential MGF -/

/-- One Gaussian step: `E e^{t(Z−c)} ≤ ((1+δ_θ)/(1−δ_θ)) e^{t²σ²/2}` for `Z ∼ D_{ℤ,σ,c}`,
`σ ≥ 5/4`, every real `c` and `t` (`= e^{t²σ²/2} Z(c+tσ²)/Z(c)`). -/
theorem gauss_mgf_le (c σ t : ℝ) (hσ : 5 / 4 ≤ σ) :
    Summable (fun z : ℤ => discreteGaussian c (1 / σ) z * Real.exp (t * ((z : ℝ) - c))) ∧
      ∑' z : ℤ, discreteGaussian c (1 / σ) z * Real.exp (t * ((z : ℝ) - c)) ≤
        (1 + deltaTheta) / (1 - deltaTheta) * Real.exp (t ^ 2 * σ ^ 2 / 2) := by
  have hσ0 : 0 < σ := by linarith
  have hv : (1 / σ) ≠ 0 := one_div_ne_zero hσ0.ne'
  have hZ := gaussNorm_pos (c := c) hv
  have hterm : ∀ z : ℤ, discreteGaussian c (1 / σ) z * Real.exp (t * ((z : ℝ) - c)) =
      Real.exp (t ^ 2 * σ ^ 2 / 2) / gaussNorm c (1 / σ) * gaussWeight (c + t * σ ^ 2) (1 / σ) z := by
    intro z
    unfold discreteGaussian
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (Real.exp (t ^ 2 * σ ^ 2 / 2))]
    congr 1
    simp only [gaussWeight]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hfun : (fun z : ℤ => discreteGaussian c (1 / σ) z * Real.exp (t * ((z : ℝ) - c))) =
      fun z => Real.exp (t ^ 2 * σ ^ 2 / 2) / gaussNorm c (1 / σ) *
        gaussWeight (c + t * σ ^ 2) (1 / σ) z := funext hterm
  rw [hfun]
  have hsum := (gaussWeight_summable (c := c + t * σ ^ 2) hv).mul_left
    (Real.exp (t ^ 2 * σ ^ 2 / 2) / gaussNorm c (1 / σ))
  refine ⟨hsum, ?_⟩
  rw [tsum_mul_left]
  change Real.exp (t ^ 2 * σ ^ 2 / 2) / gaussNorm c (1 / σ) * gaussNorm (c + t * σ ^ 2) (1 / σ) ≤ _
  obtain ⟨hd0, hd1⟩ := i2_deltaTheta
  have hA : 0 < Real.sqrt (2 * Real.pi) * σ := by positivity
  have hlo := (gaussNorm_bounds c σ hσ).1
  have hup := (gaussNorm_bounds (c + t * σ ^ 2) σ hσ).2
  have hratio : gaussNorm (c + t * σ ^ 2) (1 / σ) / gaussNorm c (1 / σ) ≤
      (1 + deltaTheta) / (1 - deltaTheta) := by
    rw [div_le_div_iff₀ hZ (by linarith)]
    have h1 : gaussNorm (c + t * σ ^ 2) (1 / σ) * (1 - deltaTheta) ≤
        (1 + deltaTheta) * (Real.sqrt (2 * Real.pi) * σ) * (1 - deltaTheta) :=
      mul_le_mul_of_nonneg_right hup (by linarith)
    have h2 : (1 + deltaTheta) * ((1 - deltaTheta) * (Real.sqrt (2 * Real.pi) * σ)) ≤
        (1 + deltaTheta) * gaussNorm c (1 / σ) :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    nlinarith
  have hE := Real.exp_pos (t ^ 2 * σ ^ 2 / 2)
  calc Real.exp (t ^ 2 * σ ^ 2 / 2) / gaussNorm c (1 / σ) * gaussNorm (c + t * σ ^ 2) (1 / σ)
      = Real.exp (t ^ 2 * σ ^ 2 / 2) *
          (gaussNorm (c + t * σ ^ 2) (1 / σ) / gaussNorm c (1 / σ)) := by ring
    _ ≤ Real.exp (t ^ 2 * σ ^ 2 / 2) * ((1 + deltaTheta) / (1 - deltaTheta)) :=
        mul_le_mul_of_nonneg_left hratio hE.le
    _ = _ := by ring

/-- **Sequential MGF of `⟨u, X⟩` under `distP`**: for every target, `u ∈ ℝ^{2n}`, `λ ∈ ℝ`,
`E_P e^{λ⟨u,X⟩} ≤ ((1+δ_θ)/(1−δ_θ))^{2n} e^{λ² s² ‖u‖²/2}` (and the expectation converges). -/
theorem distP_mgf (hK : KeyCond n f g F G) (tg : Target) (u : Vec2 n) (lam : ℝ) :
    Summable (fun zs : List ℤ => dens (distP f g F G tg) zs * Real.exp (lam * dot2 u (xOf f g F G tg zs))) ∧
      ∑' zs : List ℤ, dens (distP f g F G tg) zs * Real.exp (lam * dot2 u (xOf f g F G tg zs)) ≤
        mgfFactor n * Real.exp (lam ^ 2 * sigmaSig n ^ 2 * sq2 u / 2) := by
  have hs := i2_sigmaSig_pos hK
  obtain ⟨hd0, hd1⟩ := i2_deltaTheta
  have hρ : 0 ≤ (1 + deltaTheta) / (1 - deltaTheta) := div_nonneg (by linarith) (by linarith)
  -- the step weights and their bounds
  have htower := i2_seqDist_tower
    (WalkDist.walkKernel (idealArith (Math.Walk.idealTreeOf f g F G) n) n tg
      (CandidateDist.pLeaf (Math.Spectrum.slotDiag f g) n)) 0
    (fun h z => ENNReal.ofReal (Real.exp (lam * dot2 u (gsVec f g F G h.length) *
      ((z : ℝ) - i2KC f g F G tg h))))
    (fun j => ENNReal.ofReal ((1 + deltaTheta) / (1 - deltaTheta) *
      Real.exp ((lam * dot2 u (gsVec f g F G j)) ^ 2 * stepSigma f g j ^ 2 / 2)))
    (2 * n) (by
      intro h hh
      obtain ⟨hsum, hle⟩ := gauss_mgf_le (i2KC f g F G tg h) (stepSigma f g h.length)
        (lam * dot2 u (gsVec f g F G h.length)) (stepSigma_ge hK h.length hh)
      have hnn : ∀ z : ℤ, 0 ≤ discreteGaussian (i2KC f g F G tg h) (1 / stepSigma f g h.length) z :=
        fun z => (discreteGaussian_pos (one_div_ne_zero (i2_sigma_pos hK _ hh).ne') z).le
      simp only [i2_kernel_apply hK tg h hh]
      rw [tsum_congr fun z => (ENNReal.ofReal_mul (hnn z)).symm,
        ← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (hnn z) (Real.exp_pos _).le) hsum]
      exact ENNReal.ofReal_le_ofReal hle) (2 * n) [] (by simp)
  -- pointwise identification of the summand
  have hpt : ∀ p : List ℤ,
      ENNReal.ofReal (dens (distP f g F G tg) p * Real.exp (lam * dot2 u (xOf f g F G tg p))) =
        seqDist (WalkDist.walkKernel (idealArith (Math.Walk.idealTreeOf f g F G) n) n tg
          (CandidateDist.pLeaf (Math.Spectrum.slotDiag f g) n)) (2 * n) [] p *
        ∏ i ∈ Finset.range (2 * n), ENNReal.ofReal (Real.exp (lam *
          dot2 u (gsVec f g F G ([] ++ p.take i).length) *
            (((p.getD i 0 : ℤ) : ℝ) - i2KC f g F G tg ([] ++ p.take i)))) := by
    intro p
    have hlaw : seqDist (WalkDist.walkKernel (idealArith (Math.Walk.idealTreeOf f g F G) n) n tg
        (CandidateDist.pLeaf (Math.Spectrum.slotDiag f g) n)) (2 * n) [] p = distP f g F G tg p := rfl
    rw [hlaw]
    by_cases hp : p.length = 2 * n
    · rw [ENNReal.ofReal_mul (show 0 ≤ dens (distP f g F G tg) p from ENNReal.toReal_nonneg), dens, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      congr 1
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
      congr 2
      rw [show xOf f g F G tg p = sigPointR f g F G tg (histFn p) from rfl,
        residual_identity hK tg (histFn p), i2_dot2_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have hlen : ([] ++ p.take i).length = i := by
        simp only [List.nil_append, List.length_take]; omega
      rw [hlen, List.nil_append, i2KC_take hK tg p i hi' (by omega)]
      unfold resid histFn
      ring
    · rw [show dens (distP f g F G tg) p = 0 from distP_dens_length tg p hp, zero_mul,
        ENNReal.ofReal_zero, i2_distP_apply, ite_eq_right hp, zero_mul]
  -- the product of the step bounds
  have hB : ∏ i ∈ Finset.range (2 * n), ENNReal.ofReal ((1 + deltaTheta) / (1 - deltaTheta) *
      Real.exp ((lam * dot2 u (gsVec f g F G (([] : List ℤ).length + i))) ^ 2 *
        stepSigma f g (([] : List ℤ).length + i) ^ 2 / 2)) =
      ENNReal.ofReal (mgfFactor n * Real.exp (lam ^ 2 * sigmaSig n ^ 2 * sq2 u / 2)) := by
    simp only [List.length_nil, zero_add]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => mul_nonneg hρ (Real.exp_pos _).le),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum]
    unfold mgfFactor
    congr 3
    rw [parseval hK u, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [hB] at htower
  refine i2_real_of_ennreal _ (fun p => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) _
    (mul_nonneg (pow_nonneg hρ _) (Real.exp_pos _).le) ?_
  exact (tsum_congr hpt).trans_le htower

/-- Two-sided Chernoff tail of `⟨u, X⟩` under `distP` (λ = T/(s²‖u‖²) in `distP_mgf`). -/
theorem distP_tail (hK : KeyCond n f g F G) (tg : Target) (u : Vec2 n) (hu : 0 < sq2 u) (T : ℝ)
    (hT : 0 ≤ T) :
    prob (distP f g F G tg) {zs | T ≤ |dot2 u (xOf f g F G tg zs)|} ≤
      2 * mgfFactor n * Real.exp (-T ^ 2 / (2 * sigmaSig n ^ 2 * sq2 u)) := by
  have hs := i2_sigmaSig_pos hK
  set lam := T / (sigmaSig n ^ 2 * sq2 u) with hlam
  have hlam0 : 0 ≤ lam := div_nonneg hT (by positivity)
  obtain ⟨hS1, hB1⟩ := distP_mgf hK tg u lam
  obtain ⟨hS2, hB2⟩ := distP_mgf hK tg u (-lam)
  rw [neg_sq] at hB2
  have he : 0 < Real.exp (lam * T) := Real.exp_pos _
  rw [i2_prob_eq]
  have hpt : ∀ zs, {zs | T ≤ |dot2 u (xOf f g F G tg zs)|}.indicator
      (fun x => dens (distP f g F G tg) x) zs ≤
      dens (distP f g F G tg) zs * Real.exp (lam * dot2 u (xOf f g F G tg zs)) / Real.exp (lam * T) +
      dens (distP f g F G tg) zs * Real.exp (-lam * dot2 u (xOf f g F G tg zs)) /
        Real.exp (lam * T) := by
    intro zs
    have hd : 0 ≤ dens (distP f g F G tg) zs := ENNReal.toReal_nonneg
    have h1 : 0 ≤ dens (distP f g F G tg) zs * Real.exp (lam * dot2 u (xOf f g F G tg zs)) /
        Real.exp (lam * T) := by positivity
    have h2 : 0 ≤ dens (distP f g F G tg) zs * Real.exp (-lam * dot2 u (xOf f g F G tg zs)) /
        Real.exp (lam * T) := by positivity
    by_cases hz : T ≤ |dot2 u (xOf f g F G tg zs)|
    · rw [Set.indicator_of_mem (show zs ∈ {zs | T ≤ |dot2 u (xOf f g F G tg zs)|} from hz)]
      rcases le_abs.1 hz with h | h
      · have : dens (distP f g F G tg) zs ≤
            dens (distP f g F G tg) zs * Real.exp (lam * dot2 u (xOf f g F G tg zs)) /
              Real.exp (lam * T) := by
          rw [mul_div_assoc]
          refine le_mul_of_one_le_right hd ((one_le_div he).2 (Real.exp_le_exp.2 ?_))
          exact mul_le_mul_of_nonneg_left h hlam0
        linarith
      · have : dens (distP f g F G tg) zs ≤
            dens (distP f g F G tg) zs * Real.exp (-lam * dot2 u (xOf f g F G tg zs)) /
              Real.exp (lam * T) := by
          rw [mul_div_assoc]
          refine le_mul_of_one_le_right hd ((one_le_div he).2 (Real.exp_le_exp.2 ?_))
          have := mul_le_mul_of_nonneg_left h hlam0
          linarith
        linarith
    · rw [Set.indicator_of_notMem hz]
      linarith
  have hind : Summable (fun zs => {zs | T ≤ |dot2 u (xOf f g F G tg zs)|}.indicator
      (fun x => dens (distP f g F G tg) x) zs) :=
    Summable.of_nonneg_of_le
      (fun zs => Set.indicator_nonneg (fun x _ => ENNReal.toReal_nonneg) zs)
      (fun zs => Set.indicator_le_self' (fun x _ => ENNReal.toReal_nonneg) zs)
      (i2_dens_summable _)
  have hR : Summable (fun zs =>
      dens (distP f g F G tg) zs * Real.exp (lam * dot2 u (xOf f g F G tg zs)) / Real.exp (lam * T) +
      dens (distP f g F G tg) zs * Real.exp (-lam * dot2 u (xOf f g F G tg zs)) /
        Real.exp (lam * T)) :=
    (hS1.div_const _).add (hS2.div_const _)
  have hexp : Real.exp (lam ^ 2 * sigmaSig n ^ 2 * sq2 u / 2) / Real.exp (lam * T) =
      Real.exp (-T ^ 2 / (2 * sigmaSig n ^ 2 * sq2 u)) := by
    rw [← Real.exp_sub]
    congr 1
    rw [hlam]
    field_simp
    ring
  calc ∑' zs, {zs | T ≤ |dot2 u (xOf f g F G tg zs)|}.indicator
        (fun x => dens (distP f g F G tg) x) zs
      ≤ ∑' zs, (dens (distP f g F G tg) zs * Real.exp (lam * dot2 u (xOf f g F G tg zs)) /
          Real.exp (lam * T) +
        dens (distP f g F G tg) zs * Real.exp (-lam * dot2 u (xOf f g F G tg zs)) /
          Real.exp (lam * T)) := Summable.tsum_le_tsum hpt hind hR
    _ = (∑' zs, dens (distP f g F G tg) zs * Real.exp (lam * dot2 u (xOf f g F G tg zs))) /
          Real.exp (lam * T) +
        (∑' zs, dens (distP f g F G tg) zs * Real.exp (-lam * dot2 u (xOf f g F G tg zs))) /
          Real.exp (lam * T) := by
        rw [(hS1.div_const _).tsum_add (hS2.div_const _), tsum_div_const, tsum_div_const]
    _ ≤ mgfFactor n * Real.exp (lam ^ 2 * sigmaSig n ^ 2 * sq2 u / 2) / Real.exp (lam * T) +
        mgfFactor n * Real.exp (lam ^ 2 * sigmaSig n ^ 2 * sq2 u / 2) / Real.exp (lam * T) :=
        add_le_add (div_le_div_of_nonneg_right hB1 he.le) (div_le_div_of_nonneg_right hB2 he.le)
    _ = 2 * mgfFactor n * Real.exp (-T ^ 2 / (2 * sigmaSig n ^ 2 * sq2 u)) := by
        rw [mul_div_assoc, hexp]
        ring

/-- Coordinate tails of `X` (u = a unit vector): `P(|X_{b,k}| ≥ T) ≤ 2 ρ e^{−T²/2s²}`. -/
theorem distP_coord_tail (hK : KeyCond n f g F G) (tg : Target) (k : Fin n) (T : ℝ) (hT : 0 ≤ T) :
    prob (distP f g F G tg) {zs | T ≤ |(xOf f g F G tg zs).1 k|} ≤
        2 * mgfFactor n * Real.exp (-T ^ 2 / (2 * sigmaSig n ^ 2)) ∧
      prob (distP f g F G tg) {zs | T ≤ |(xOf f g F G tg zs).2 k|} ≤
        2 * mgfFactor n * Real.exp (-T ^ 2 / (2 * sigmaSig n ^ 2)) := by
  have hd1 : ∀ x : Vec2 n, dot2 ((Pi.single k 1, 0) : Vec2 n) x = x.1 k := by
    intro x
    unfold dot2
    simp [Pi.single_apply]
  have hd2 : ∀ x : Vec2 n, dot2 ((0, Pi.single k 1) : Vec2 n) x = x.2 k := by
    intro x
    unfold dot2
    simp [Pi.single_apply]
  have hq1 : sq2 ((Pi.single k 1, 0) : Vec2 n) = 1 := by
    unfold sq2
    rw [hd1]
    simp
  have hq2 : sq2 ((0, Pi.single k 1) : Vec2 n) = 1 := by
    unfold sq2
    rw [hd2]
    simp
  constructor
  · have h := distP_tail hK tg ((Pi.single k 1, 0) : Vec2 n) (by rw [hq1]; norm_num) T hT
    simp only [hd1, hq1, mul_one] at h
    exact h
  · have h := distP_tail hK tg ((0, Pi.single k 1) : Vec2 n) (by rw [hq2]; norm_num) T hT
    simp only [hd2, hq2, mul_one] at h
    exact h

end FalconQ64.Math.IdealDensity
