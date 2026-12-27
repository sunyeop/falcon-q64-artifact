/-
Gaussian normalizer and moments in the full paper (b4413e1).
The existing Poisson bound controls the two tilted normalizers. The estimates
below apply to the infinite sum on ℤ for every real center, including half-integers.
-/
import FalconQ64.Math.GaussianMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

namespace FalconQ64.Math.FullGaussian

noncomputable section

/-- The cost factor for the sequential comparison. -/
def C : ℝ := 1 + 1 / 2 ^ 8

/-- Largest tilt used in the exponential residual estimate. -/
def u₀ : ℝ := 1 / 2 ^ 10

/-- Standardized integer draw. -/
def nu (c s : ℝ) (z : ℤ) : ℝ := ((z : ℝ) - c) / s

/-- Linear and quadratic combination of a standardized draw. -/
def quadratic (a b x : ℝ) : ℝ := a * x + b * x ^ 2

private def K : ℝ := (1 + deltaTheta) / (1 - deltaTheta)

theorem C_pos : 0 < C := by norm_num [C]
theorem u₀_pos : 0 < u₀ := by norm_num [u₀]
private theorem K_pos : 0 < K := by norm_num [K, deltaTheta, poissonQ0]

/-- The explicit normalizer error in the full paper. -/
theorem normalizer_error (c s : ℝ) (hs : 5/4 ≤ s) :
    |gaussNorm c (1/s) / (Real.sqrt (2 * Real.pi) * s) - 1| ≤ 2 / (2 ^ 43 - 1) := by
  have he : deltaTheta = 2 / (2 ^ 43 - 1) := by norm_num [deltaTheta, poissonQ0]
  obtain ⟨hl, hu⟩ := gaussNorm_bounds c s hs
  have hs0 : 0 < s := by linarith
  have hp : 0 < Real.sqrt (2 * Real.pi) * s := by positivity
  rw [← he, abs_le]
  constructor <;> linarith [(le_div_iff₀ hp).2 hl, (div_le_iff₀ hp).2 hu]

private theorem norm_ratio (c c' s d : ℝ) (hs : 63/50 ≤ s)
    (hd : 0 < d) (hd' : d ≤ 1 + 2 * u₀) :
    gaussNorm c' (1 / (s / Real.sqrt d)) / gaussNorm c (1/s) ≤ K / Real.sqrt d := by
  have hs0 : 0 < s := by linarith
  have hd0 := Real.sqrt_pos.2 hd
  have hd1 : Real.sqrt d ≤ 126 / 125 := by
    apply Real.sqrt_le_iff.2
    exact ⟨by norm_num, hd'.trans (by norm_num [u₀])⟩
  have hs' : 5/4 ≤ s / Real.sqrt d := by rw [le_div_iff₀ hd0]; linarith
  have hl := (gaussNorm_bounds c s (by linarith)).1
  have hr := (gaussNorm_bounds c' _ hs').2
  have hn := gaussNorm_pos (c := c) (show (1:ℝ)/s ≠ 0 by positivity)
  have hdθ : 0 < 1 - deltaTheta := by norm_num [deltaTheta, poissonQ0]
  rw [div_le_iff₀ hn]
  refine hr.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl
    (div_nonneg K_pos.le hd0.le)))
  unfold K
  field_simp

private theorem complete (a b t x d : ℝ) (hd : d = 1 - 2*t*b) (hd0 : 0 < d) :
    t * quadratic a b x - x ^ 2 / 2 =
      (t*a) ^ 2 / (2*d) - d * (x - t*a/d) ^ 2 / 2 := by
  unfold quadratic
  field_simp
  rw [hd]
  ring

/-- Exponential tilting of a linear and quadratic combination of an integer
Gaussian, with a bound uniform in its original and tilted centers. -/
private theorem quadratic_tilt (c s a b t d : ℝ) (hs : 63/50 ≤ s)
    (hd : d = 1 - 2*t*b) (hd0 : 0 < d) (hd1 : d ≤ 1 + 2*u₀) :
    Summable (fun z => Real.exp (t * quadratic a b (nu c s z)) * discreteGaussian c (1/s) z) ∧
    ∑' z, Real.exp (t * quadratic a b (nu c s z)) * discreteGaussian c (1/s) z ≤
      Real.exp ((t*a)^2 / (2*d)) * (K / Real.sqrt d) := by
  let c' := c + t*a*s/d
  let s' := s / Real.sqrt d
  have hs0 : 0 < s := by linarith
  have hs' : 0 < s' := by dsimp [s']; positivity
  have point (z : ℤ) :
      Real.exp (t * quadratic a b (nu c s z)) * discreteGaussian c (1/s) z =
        Real.exp ((t*a)^2 / (2*d)) * (gaussWeight c' (1/s') z / gaussNorm c (1/s)) := by
    have hsigma : (1 / s') ^ 2 = d / s ^ 2 := by
      dsimp [s']; rw [one_div_div, div_pow, Real.sq_sqrt hd0.le]
    unfold discreteGaussian gaussWeight
    rw [hsigma, ← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
    have hleft : -((1 / s) ^ 2 * ((z : ℝ) - c) ^ 2) / 2 = -(nu c s z ^ 2 / 2) := by
      unfold nu; ring
    have hright : -(d / s ^ 2 * ((z : ℝ) - c') ^ 2) / 2 =
        -(d * (nu c s z - t*a/d) ^ 2 / 2) := by
      unfold nu
      dsimp [c']
      field_simp
      ring
    rw [hleft, hright, ← sub_eq_add_neg, ← sub_eq_add_neg, complete a b t _ d hd hd0]
  simp_rw [point]
  constructor
  · exact ((gaussWeight_summable (show (1:ℝ)/s' ≠ 0 by positivity)).div_const _).mul_left _
  · rw [tsum_mul_left, tsum_div_const]
    exact mul_le_mul_of_nonneg_left (norm_ratio c c' s d hs hd0 hd1) (Real.exp_pos _).le

/-- Appendix E. After removing the linear term of the logarithm series,
each coefficient of the remaining powers is at most one half. -/
theorem log_remainder (x : ℝ) (hx : |x| < 1) :
    -Real.log (1 - x) - x ≤ x^2 / (2 * (1 - |x|)) := by
  let f (n : ℕ) := x^(n+1) / ((n:ℝ)+1)
  have hf : HasSum f (-Real.log (1 - x)) := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have ht : Summable (fun n : ℕ => f (n+1)) := (summable_nat_add_iff 1).2 hf.summable
  have hg := summable_geometric_of_lt_one (abs_nonneg x) hx
  have term (n : ℕ) : f (n+1) ≤ (x^2 / 2) * |x|^n := by
    unfold f
    push_cast
    calc
      _ ≤ |x|^(n+1+1) / ((n:ℝ)+1+1) := by
        rw [← abs_pow]
        exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |x|^(n+1+1) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = _ := by rw [show n+1+1 = n+2 by rfl, pow_add, sq_abs]; ring
  rw [← hf.tsum_eq, hf.summable.tsum_eq_zero_add, show f 0 = x by simp [f],
    add_sub_cancel_left]
  refine (ht.tsum_le_tsum term (hg.mul_left _)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg x) hx,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

private theorem tilt_cost (a b t d : ℝ) (hab : a^2 + 2*b^2 = 1)
    (ht : |t| = u₀) (hd : d = 1 - 2*t*b) (hsmall : |2*t*b| ≤ 2*u₀) :
    -t*b + (t*a)^2 / (2*d) - Real.log d / 2 ≤ u₀^2 / (2*(1-2*u₀)) := by
  have ht2 : t^2 = u₀^2 := by rw [← ht, sq_abs]
  have hl := (log_remainder _ (hsmall.trans_lt (by norm_num [u₀] : 2*u₀ < 1))).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num [u₀] : 0 < 2*(1-2*u₀))
      (by linarith))
  have hd' : 1 - 2*u₀ ≤ d := by linarith [(abs_le.mp hsmall).2]
  have hb : (t*a)^2 / (2*d) ≤ (t*a)^2 / (2*(1-2*u₀)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num [u₀]) (by linarith)
  rw [← hd] at hl
  rw [show (2*t*b)^2 = 4 * u₀^2 * b^2 by rw [← ht2]; ring] at hl
  rw [mul_pow, ht2] at hb ⊢
  norm_num [u₀] at hb hl ⊢
  linarith

/-- The two endpoint tilts of the centered polynomial with a² + 2b² = 1. -/
private theorem unit_tilt (c s a b t : ℝ) (hs : 63/50 ≤ s)
    (hab : a^2 + 2*b^2 = 1) (ht : |t| = u₀) :
    Summable (fun z => Real.exp (t * (quadratic a b (nu c s z) - b)) *
      discreteGaussian c (1/s) z) ∧
    ∑' z, Real.exp (t * (quadratic a b (nu c s z) - b)) * discreteGaussian c (1/s) z ≤
      K * Real.exp (u₀^2 / (2*(1-2*u₀))) := by
  have hb : |b| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg (b+1), sq_nonneg (b-1)]
  have hu : |2*t*b| ≤ 2*u₀ := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), ht]
    exact mul_le_of_le_one_right (by have := u₀_pos; positivity) hb
  let d := 1 - 2*t*b
  have hd0 : 0 < d := by
    dsimp [d]; linarith [(abs_le.mp hu).2, show 2*u₀ < 1 by norm_num [u₀]]
  have hd1 : d ≤ 1 + 2*u₀ := by dsimp [d]; linarith [(abs_le.mp hu).1]
  obtain ⟨hsm,hupper⟩ := quadratic_tilt c s a b t d hs rfl hd0 hd1
  have point (z : ℤ) : Real.exp (t * (quadratic a b (nu c s z) - b)) *
      discreteGaussian c (1/s) z = Real.exp (-t*b) *
        (Real.exp (t * quadratic a b (nu c s z)) * discreteGaussian c (1/s) z) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [point]
  refine ⟨hsm.mul_left _, ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hupper (Real.exp_pos _).le).trans ?_
  have hroot : (Real.sqrt d)⁻¹ = Real.exp (-(Real.log d / 2)) := by
    rw [Real.exp_neg, ← Real.log_sqrt hd0.le, Real.exp_log (Real.sqrt_pos.mpr hd0)]
  let x := u₀^2 / (2*(1-2*u₀))
  calc
    _ = K * Real.exp (-t*b + (t*a)^2 / (2*d) - Real.log d / 2) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, ← hroot]
      ring
    _ ≤ K * Real.exp x := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (tilt_cost a b t d hab ht rfl hu)) K_pos.le

/-- The two endpoint tilts give this uniform bound on the centered second
moment at a² + 2b² = 1. Appendix E uses the strict numerical inequality
before extending the result by homogeneity. -/
def unitSquareBound : ℝ :=
  2 / u₀^2 * ((1 + deltaTheta) / (1 - deltaTheta) *
    Real.exp (u₀^2 / (2*(1-2*u₀))) - 1)

theorem unitSquareBound_lt : unitSquareBound < 1003 / 1000 := by
  let x := u₀^2 / (2*(1-2*u₀))
  have he : Real.exp x ≤ 1 / (1-x) := Real.exp_bound_div_one_sub_of_interval
    (by norm_num [x, u₀]) (by norm_num [x, u₀])
  calc
    unitSquareBound ≤ 2 / u₀^2 * (K * (1 / (1-x)) - 1) :=
      mul_le_mul_of_nonneg_left
        (sub_le_sub (mul_le_mul_of_nonneg_left he K_pos.le) le_rfl)
        (by norm_num [u₀])
    _ < _ := by norm_num [K, deltaTheta, poissonQ0, x, u₀]

private theorem square_exp (x : ℝ) : x^2 ≤ Real.exp x + Real.exp (-x) - 2 := by
  have lower : ∀ y : ℝ, 0 ≤ y → y ≤ Real.sinh y := by
    have der (y : ℝ) : HasDerivAt (fun u => Real.sinh u - u) (Real.cosh y - 1) y := by
      apply HasDerivAt.sub _ (hasDerivAt_id y)
      rw [show Real.sinh = (fun u => (Real.exp u - Real.exp (-u))/2) from funext Real.sinh_eq,
        Real.cosh_eq]
      exact (((Real.hasDerivAt_exp y).sub (hasDerivAt_neg y).exp).div_const 2).congr_deriv (by ring)
    have mono : Monotone (fun t => Real.sinh t - t) :=
      monotone_of_deriv_nonneg (fun y => (der y).differentiableAt) (fun y => by
        rw [(der y).deriv]
        nlinarith [Real.cosh_pos y, Real.cosh_sq y, sq_nonneg (Real.sinh y)])
    intro y hy; simpa using mono hy
  have h : (x/2)^2 ≤ (Real.sinh (x/2))^2 := by
    rcases le_total 0 (x/2) with hp | hn
    · exact pow_le_pow_left₀ hp (lower _ hp) 2
    · have hh := neg_nonneg.mpr hn
      simpa only [Real.sinh_neg, neg_sq] using pow_le_pow_left₀ hh (lower _ hh) 2
  have hdouble := Real.cosh_two_mul (x/2)
  rw [show 2*(x/2)=x by ring, Real.cosh_sq, Real.cosh_eq] at hdouble
  linarith

/-- Combine the two signs before evaluating the uniform constant. -/
theorem unit_square (c s a b : ℝ) (hs : 63/50 ≤ s) (hab : a^2 + 2*b^2 = 1) :
    Summable (fun z => (quadratic a b (nu c s z) - b)^2 * discreteGaussian c (1/s) z) ∧
    ∑' z, (quadratic a b (nu c s z) - b)^2 * discreteGaussian c (1/s) z ≤ unitSquareBound := by
  let Y (z : ℤ) := quadratic a b (nu c s z) - b
  let G := discreteGaussian c (1/s)
  have hs0 : 0 < s := by linarith
  have hv : (1:ℝ)/s ≠ 0 := by positivity
  have hG (z : ℤ) : 0 < G z := discreteGaussian_pos hv z
  have sg : Summable G := discreteGaussian_summable hv
  have gm : ∑' z, G z = 1 := discreteGaussian_tsum hv
  obtain ⟨sp, hp⟩ := unit_tilt c s a b u₀ hs hab (abs_of_pos u₀_pos)
  obtain ⟨sm, hm⟩ := unit_tilt c s a b (-u₀) hs hab (by rw [abs_neg, abs_of_pos u₀_pos])
  have point (z : ℤ) :
      u₀^2 * (Y z^2 * G z) ≤ Real.exp (u₀ * Y z) * G z + Real.exp (-u₀ * Y z) * G z - 2 * G z := by
    have ht := mul_le_mul_of_nonneg_right (square_exp (u₀ * Y z)) (hG z).le
    rw [neg_mul]
    nlinarith only [ht]
  have hsm := Summable.of_nonneg_of_le
    (fun z => mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hG z).le)) point
    ((sp.add sm).sub (sg.mul_left 2))
  constructor
  · exact (hsm.div_const (u₀^2)).congr fun z => by
      change u₀^2 * (Y z^2 * G z) / u₀^2 = Y z^2 * G z
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ u₀_pos.ne')
  · have he := hsm.tsum_le_tsum point ((sp.add sm).sub (sg.mul_left 2))
    rw [tsum_mul_left, (sp.add sm).tsum_sub (sg.mul_left 2), sp.tsum_add sm, tsum_mul_left, gm] at he
    change ∑' z, Y z^2 * G z ≤ _
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos u₀_pos)
    change _ ≤ u₀^2 * (2 / u₀^2 * (K * Real.exp (u₀^2 / (2*(1-2*u₀))) - 1))
    rw [← mul_assoc, show u₀^2 * (2 / u₀^2) = 2 by norm_num [u₀]]
    exact he.trans (by linarith only [hp,hm])

/-- The normalized centered second moment is strictly below 1.003. -/
theorem unit_square_strict (c s a b : ℝ) (hs : 63/50 ≤ s) (hab : a^2 + 2*b^2 = 1) :
    Summable (fun z => (quadratic a b (nu c s z) - b)^2 * discreteGaussian c (1/s) z) ∧
    ∑' z, (quadratic a b (nu c s z) - b)^2 * discreteGaussian c (1/s) z < 1003 / 1000 := by
  obtain ⟨sm, h⟩ := unit_square c s a b hs hab
  exact ⟨sm, h.trans_lt unitSquareBound_lt⟩

/-- The centered second moment bound used in the proof of the variance
estimate. The centering constant is b, so no symmetry of the integer lattice
around c is required. -/
theorem centered_square (c s a b : ℝ) (hs : 63/50 ≤ s) :
    Summable (fun z => (quadratic a b (nu c s z) - b)^2 * discreteGaussian c (1/s) z) ∧
    ∑' z, (quadratic a b (nu c s z) - b)^2 * discreteGaussian c (1/s) z ≤
      1003 / 1000 * (a^2 + 2*b^2) := by
  by_cases h : a^2 + 2*b^2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb, quadratic]
  let d := Real.sqrt (a^2 + 2*b^2)
  have hd : 0 < d := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm h))
  have hd2 : d^2 = a^2 + 2*b^2 := Real.sq_sqrt (by positivity)
  have hab : (a/d)^2 + 2*(b/d)^2 = 1 := by
    field_simp
    linarith
  obtain ⟨hsm,hlt⟩ := unit_square_strict c s (a/d) (b/d) hs hab
  have point (z : ℤ) :
      (quadratic a b (nu c s z) - b)^2 * discreteGaussian c (1/s) z =
        d^2 * ((quadratic (a/d) (b/d) (nu c s z) - b/d)^2 * discreteGaussian c (1/s) z) := by
    rw [← mul_assoc, ← mul_pow]
    have eq : d * (quadratic (a/d) (b/d) (nu c s z) - b/d) = quadratic a b (nu c s z) - b := by
      unfold quadratic; field_simp
    rw [eq]
  simp_rw [point]
  refine ⟨hsm.mul_left _, ?_⟩
  rw [tsum_mul_left, ← hd2, mul_comm (1003/1000 : ℝ)]
  exact mul_le_mul_of_nonneg_left hlt.le (sq_nonneg _)

/-- For any law on a countable space, a bound on the second moment about
a fixed center also bounds the variance. The proof includes integrability. -/
theorem variance_le_of_centered {ι : Type*} (p f : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (sp : Summable p) (h1 : ∑' i, p i = 1) (b : ℝ)
    (hs : Summable (fun i => (f i - b)^2 * p i)) :
    Summable (fun i => f i * p i) ∧ Summable (fun i => f i^2 * p i) ∧
    (∑' i, f i^2 * p i) - (∑' i, f i * p i)^2 ≤ ∑' i, (f i - b)^2 * p i := by
  have hsq : Summable (fun i => f i^2 * p i) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (hp i)) ?_
      ((hs.mul_left 2).add (sp.mul_left (2*b^2)))
    intro i
    exact (mul_le_mul_of_nonneg_right
      (show f i^2 ≤ 2 * (f i - b)^2 + 2*b^2 by nlinarith [sq_nonneg (f i - 2*b)]) (hp i)).trans_eq
      (by ring)
  have hlin : Summable (fun i => f i * p i) := by
    refine (hsq.add sp).of_norm_bounded (fun i => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp i)]
    exact (mul_le_mul_of_nonneg_right
      (show |f i| ≤ f i^2 + 1 by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f i + 1), sq_nonneg (f i - 1)]) (hp i)).trans_eq
      (by ring)
  refine ⟨hlin, hsq, ?_⟩
  have ep (i : ι) : (f i-b)^2 * p i =
      f i^2 * p i - (2*b) * (f i * p i) + b^2 * p i := by ring
  rw [tsum_congr ep, (hsq.sub (hlin.mul_left (2*b))).tsum_add (sp.mul_left (b^2)),
    hsq.tsum_sub (hlin.mul_left (2*b)), tsum_mul_left, tsum_mul_left, h1]
  nlinarith [sq_nonneg ((∑' i, f i * p i) - b)]

/-- Lemma on the variance of a combination of a standardized Gaussian and
its square, over all integer outcomes. -/
theorem quadratic_variance (c s a b : ℝ) (hs : 63/50 ≤ s) :
    let G := discreteGaussian c (1/s)
    let f := fun z => quadratic a b (nu c s z)
    Summable (fun z => f z * G z) ∧ Summable (fun z => f z^2 * G z) ∧
    (∑' z, f z^2 * G z) - (∑' z, f z * G z)^2 ≤ 1003 / 1000 * (a^2 + 2*b^2) := by
  have hs0 : 0 < s := by linarith
  have hv : (1:ℝ)/s ≠ 0 := by positivity
  obtain ⟨sm, upper⟩ := centered_square c s a b hs
  obtain ⟨s1,s2,h⟩ := variance_le_of_centered (discreteGaussian c (1/s))
    (fun z => quadratic a b (nu c s z)) (fun z => (discreteGaussian_pos hv z).le)
    (discreteGaussian_summable hv) (discreteGaussian_tsum hv) b sm
  exact ⟨s1,s2,h.trans upper⟩

private theorem square_endpoint (c s : ℝ) (hs : 63/50 ≤ s) :
    Summable (fun z => Real.exp (u₀ * nu c s z ^ 2) * discreteGaussian c (1/s) z) ∧
    ∑' z, Real.exp (u₀ * nu c s z ^ 2) * discreteGaussian c (1/s) z ≤ 1 + C*u₀ := by
  let d := 1 - 2*u₀
  have hd : 0 < d := by norm_num [d,u₀]
  have h := quadratic_tilt c s 0 1 u₀ d hs (by simp [d]) hd (by norm_num [d,u₀])
  simp only [quadratic, zero_mul, one_mul, zero_add, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, Real.exp_zero] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hd)]
  apply le_of_sq_le_sq _ (by have := u₀_pos; have := C_pos; positivity)
  rw [mul_pow, Real.sq_sqrt hd.le]
  norm_num [d, u₀, C, K, deltaTheta, poissonQ0]

/-- Interpolation between the exact mass at zero tilt and the bound at u₀.
The affine majorant already has slope at most C. -/
theorem square_exp_moment (c s t : ℝ) (hs : 63/50 ≤ s) (ht : 0 ≤ t) (htu : t ≤ u₀) :
    Summable (fun z => Real.exp (t * nu c s z ^ 2) * discreteGaussian c (1/s) z) ∧
    ∑' z, Real.exp (t * nu c s z ^ 2) * discreteGaussian c (1/s) z ≤ Real.exp (C*t) := by
  let r := t / u₀
  have hs0 : 0 < s := by linarith
  have hv : (1:ℝ)/s ≠ 0 := by positivity
  let G := discreteGaussian c (1/s)
  let Z (z : ℤ) := Real.exp (u₀ * nu c s z ^ 2) * G z
  have hg : Summable G := discreteGaussian_summable hv
  have gm : ∑' z, G z = 1 := discreteGaussian_tsum hv
  obtain ⟨hz,zm⟩ : Summable Z ∧ ∑' z, Z z ≤ 1 + C*u₀ := square_endpoint c s hs
  have hr : 0 ≤ r := div_nonneg ht u₀_pos.le
  have hr' : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one u₀_pos).2 htu)
  have heq : r * u₀ = t := div_mul_cancel₀ _ u₀_pos.ne'
  have point (z : ℤ) : Real.exp (t * nu c s z ^ 2) * G z ≤ (1-r) * G z + r * Z z := by
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (u₀ * nu c s z ^ 2))
      hr' hr (by ring)
    rw [smul_eq_mul, mul_zero, zero_add, smul_eq_mul, ← mul_assoc, heq, smul_eq_mul,
      smul_eq_mul, Real.exp_zero, mul_one] at h
    exact (mul_le_mul_of_nonneg_right h (show 0 ≤ G z from (discreteGaussian_pos hv z).le)).trans_eq
      (by unfold Z; ring)
  have upper := (hg.mul_left (1-r)).add (hz.mul_left r)
  have sm := Summable.of_nonneg_of_le
    (fun z => mul_nonneg (Real.exp_pos _).le (show 0 ≤ G z from (discreteGaussian_pos hv z).le))
    point upper
  refine ⟨sm, (sm.tsum_le_tsum point upper).trans ?_⟩
  rw [(hg.mul_left (1-r)).tsum_add (hz.mul_left r), tsum_mul_left, tsum_mul_left, gm]
  refine le_trans ?_ (Real.add_one_le_exp (C*t))
  exact (add_le_add_right (mul_le_mul_of_nonneg_left zm hr) _).trans_eq (by rw [← heq]; ring)

/-- Logarithmic form of the residual estimate. -/
theorem square_log_moment (c s t : ℝ) (hs : 63/50 ≤ s) (ht : 0 ≤ t) (htu : t ≤ u₀) :
    Real.log (∑' z, Real.exp (t * nu c s z ^ 2) * discreteGaussian c (1/s) z) ≤ C*t := by
  obtain ⟨sm,upper⟩ := square_exp_moment c s t hs ht htu
  have hs0 : 0 < s := by linarith
  have pos (z : ℤ) : 0 < Real.exp (t * nu c s z ^ 2) * discreteGaussian c (1/s) z :=
    mul_pos (Real.exp_pos _) (discreteGaussian_pos (by positivity) z)
  exact (Real.log_le_iff_le_exp (sm.tsum_pos (fun z => (pos z).le) 0 (pos 0))).2 upper

end

end FalconQ64.Math.FullGaussian
