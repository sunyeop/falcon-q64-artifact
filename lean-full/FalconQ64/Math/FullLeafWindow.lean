/-
Appendix C.4. Sharp real Gaussian envelopes for a rectangle of reciprocal
standard deviations and nonnegative offsets from the nearest integer.
The Fourier series uses ratio h^3, while both omitted tails use exp(-38a).
-/
import FalconQ64.Math.FullLeaf

set_option autoImplicit false

namespace FalconQ64.Math.FullLeaf

open DirectLeafMoment Finset

noncomputable section

/-- The entire real rectangle, with no sampled or rounded real parameters. -/
structure Window where
  vl : ℝ
  vh : ℝ
  dl : ℝ
  dh : ℝ

namespace Window

/-- For j ≥ 1, j² ≥ 1 + 3(j - 1). -/
private theorem mode {A h : ℝ} (hA : 0 < A) (hscale : Real.exp (-A) ≤ h) (i : ℕ) :
    Real.exp (-A * ((i : ℝ) + 1)^2) ≤ h * (h^3)^i := by
  have hi : (i : ℝ) ≤ (i : ℝ) * i := by exact_mod_cast Nat.le_mul_self i
  calc
    _ ≤ Real.exp (-A * (1 + 3 * (i : ℝ))) := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by nlinarith only [hi]) (neg_nonpos.mpr hA.le))
    _ = (Real.exp (-A))^(1 + 3 * i) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ h^(1 + 3 * i) := pow_le_pow_left₀ (Real.exp_pos _).le hscale _
    _ = _ := by rw [pow_add, pow_one, pow_mul]

/-- Paired positive and negative Fourier modes, with the common ratio h³. -/
theorem fourier_tail_cube (A c h : ℝ) (A0 : 0<A) (scale : Real.exp (-A)≤h) (h1 : h<1) :
    |GaussianTheta.theta A c-1|≤2*h/(1-h^3) := by
  let f (n : ℤ) := Real.exp (-A*(n:ℝ)^2)*Real.cos (2*Real.pi*n*c)
  have h0 := (Real.exp_pos _).le.trans scale
  have envelope (n : ℤ) : ‖f n‖≤Real.exp (-A*(n:ℝ)^2) := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq (mul_one _)
  have hf : Summable f := (GaussianTheta.summable_decay A A0).of_norm_bounded envelope
  have sp : Summable (fun n : ℕ => f n) := hf.comp_injective (by intro a b he; exact_mod_cast he)
  have sn : Summable (fun n : ℕ => f (-(n+1))) := hf.comp_injective (by intro a b he; simpa using he)
  have sp2 : Summable (fun n : ℕ => f ((n:ℤ)+1)) := hf.comp_injective (by intro a b he; simpa using he)
  have split := (tsum_nat_add_neg_add_one hf).symm
  rw [sp.tsum_add sn,sp.tsum_eq_zero_add] at split
  have same : GaussianTheta.theta A c-1=∑' n : ℕ, (f (n+1)+f (-(n+1))) := by
    change (∑' z, f z)-1=_
    rw [split,sp2.tsum_add sn]
    have zero : f 0=1 := by simp [f]
    push_cast; rw [zero]; ring
  rw [same,←Real.norm_eq_abs]
  have h30 : 0 ≤ h ^ 3 := pow_nonneg h0 _
  have h31 : h ^ 3 < 1 := pow_lt_one₀ h0 h1 (by decide)
  have geo := (summable_geometric_of_lt_one h30 h31).mul_left (2*h)
  have term (n : ℕ) : ‖f (n+1)+f (-(n+1))‖≤(2*h)*(h^3)^n := by
    have pos := envelope ((n:ℤ)+1)
    have neg := envelope (-((n:ℤ)+1))
    push_cast at pos neg; rw [neg_sq] at neg
    have m := mode A0 scale n
    exact (norm_add_le ..).trans (by linarith only [m,pos,neg])
  have summ := geo.of_norm_bounded term
  apply (norm_tsum_le_tsum_norm summ.norm).trans ((summ.norm.tsum_le_tsum term geo).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one h30 h31,div_eq_mul_inv]


/-- Poisson normalization in C.4 with the first nonzero mode bounded by h. -/
theorem gaussNorm_bounds_cube (c σ h : ℝ) (hσ : 0 < σ)
    (hleak : Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2)) ≤ h) (h1 : h < 1) :
    (1 - 2 * h / (1 - h ^ 3)) * (Real.sqrt (2 * Real.pi) * σ) ≤ gaussNorm c (1 / σ) ∧
    gaussNorm c (1 / σ) ≤ (1 + 2 * h / (1 - h ^ 3)) * (Real.sqrt (2 * Real.pi) * σ) := by
  have hA : 0 < 2 * Real.pi ^ 2 * σ ^ 2 := by positivity
  have f := fourier_tail_cube _ c h hA hleak h1
  rw [← normalizer_eq_gaussNorm σ c hσ, GateDensity.normalizer_fourier σ c hσ]
  unfold GateDensity.unitScale
  have sc : 0 ≤ Real.sqrt (2 * Real.pi) * σ := by positivity
  obtain ⟨l, u⟩ := abs_le.mp f
  rw [mul_comm (Real.sqrt (2 * Real.pi) * σ)]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) sc, mul_le_mul_of_nonneg_right (by linarith) sc⟩

def hh (C : Window) : ℝ := Real.exp (-(2 * Real.pi ^ 2 * (1 / C.vh) ^ 2))
def th (C : Window) : ℝ := 2 * C.hh / (1 - C.hh ^ 3)
def pos (C : Window) : ℝ := C.th + (1 + C.th) * weightEps
def low (C : Window) : ℝ := C.vl / (Real.sqrt (2 * Real.pi) * (1 + C.th))
def high (C : Window) : ℝ := C.vh / (Real.sqrt (2 * Real.pi) * (1 - C.th))

/-- The closest and farthest endpoints, on each of the two arms. -/
def nr (C : Window) (b : Bool) : ℝ := if b then -C.dl else C.dh
def fr (C : Window) (b : Bool) : ℝ := if b then -C.dh else C.dl

def hiK (C : Window) (b : Bool) (k : ℕ) : ℝ :=
  C.high * Real.exp (-(C.vl ^ 2 / 2 * ((k : ℝ) - C.nr b) ^ 2))
def loK (C : Window) (b : Bool) (k : ℕ) : ℝ :=
  C.low * Real.exp (-(C.vh ^ 2 / 2 * ((k : ℝ) - C.fr b) ^ 2))
def p0 (C : Window) : ℝ := C.low * Real.exp (-(C.vh ^ 2 / 2 * C.dh ^ 2))
def ratio (C : Window) : ℝ := Real.exp (-(C.vl ^ 2 / 2 * 38))
def tail (C : Window) (b : Bool) : ℝ := C.hiK b 19 / (1 - C.ratio)

/-- Only elementary sign and range conditions remain to be checked. -/
structure Valid (n : ℕ) (C : Window) : Prop where
  n2 : 2 ≤ n
  vl0 : 0 < C.vl
  vlh : C.vl ≤ C.vh
  dl0 : 0 ≤ C.dl
  dlh : C.dl ≤ C.dh
  dh1 : C.dh ≤ 1 / 2
  th1 : C.th < 1
  pos1 : C.pos < 1
  p01 : C.p0 ≤ 1

theorem hh_lt_one {C : Window} (h : 0 < C.vh) : C.hh < 1 := by
  rw [hh, Real.exp_lt_one_iff, neg_lt_zero]
  positivity

theorem th_nonneg_of {C : Window} (h : 0 < C.vh) : 0 ≤ C.th := by
  have he : 0 ≤ C.hh := (Real.exp_pos _).le
  have hc : C.hh ^ 3 < 1 := pow_lt_one₀ he (hh_lt_one h) (by decide)
  exact div_nonneg (by positivity) (sub_nonneg.mpr hc.le)

theorem ratio_lt_one {C : Window} (h : 0 < C.vl) : C.ratio < 1 := by
  rw [ratio, Real.exp_lt_one_iff, neg_lt_zero]
  positivity

variable {n : ℕ} {C : Window}

theorem Valid.low0 (h : C.Valid n) : 0 < C.low := by
  have := th_nonneg_of (h.vl0.trans_le h.vlh)
  exact div_pos h.vl0 (by positivity)

theorem Valid.pos0 (h : C.Valid n) : 0 < C.pos := by
  have ht := th_nonneg_of (h.vl0.trans_le h.vlh)
  have he : 0 < weightEps := by unfold weightEps; positivity
  exact add_pos_of_nonneg_of_pos ht (by positivity)

theorem Valid.high0 (h : C.Valid n) : 0 < C.high := by
  have hd := sub_pos.mpr h.th1
  exact div_pos (h.vl0.trans_le h.vlh) (by positivity)

theorem Valid.tail0 (h : C.Valid n) (b : Bool) : 0 < C.tail b :=
  div_pos (mul_pos h.high0 (Real.exp_pos _)) (sub_pos.mpr (ratio_lt_one h.vl0))

theorem Valid.p00 (h : C.Valid n) : 0 < C.p0 := mul_pos h.low0 (Real.exp_pos _)

theorem Valid.p0 (_ : C.Valid n) :
    C.p0 ≤ C.low * Real.exp (-(C.vh ^ 2 / 2 * C.dh ^ 2)) := le_rfl

theorem Valid.hiK (_ : C.Valid n) (b : Bool) (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ 18) :
    C.high * Real.exp (-(C.vl ^ 2 / 2 * ((k : ℝ) - C.nr b) ^ 2)) ≤ C.hiK b k := le_rfl

theorem Valid.loK0 (h : C.Valid n) (b : Bool) (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ 18) :
    0 < C.loK b k := mul_pos h.low0 (Real.exp_pos _)

theorem Valid.loK (_ : C.Valid n) (b : Bool) (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ 18) :
    C.loK b k ≤ C.low * Real.exp (-(C.vh ^ 2 / 2 * ((k : ℝ) - C.fr b) ^ 2)) := le_rfl

section Point

variable (hC : C.Valid n) {c v : ℝ} {m : ℤ}
  (hv : C.vl ≤ v ∧ v ≤ C.vh) (hd : C.dl ≤ c - m ∧ c - m ≤ C.dh)
include hC hv

theorem v_pos : 0 < v := hC.vl0.trans_le hv.1

theorem th_nonneg : 0 ≤ C.th := th_nonneg_of ((v_pos hC hv).trans_le hv.2)

theorem norm_bounds :
    (1 - C.th) * (Real.sqrt (2 * Real.pi) / v) ≤ gaussNorm c v ∧
      gaussNorm c v ≤ (1 + C.th) * (Real.sqrt (2 * Real.pi) / v) := by
  have v0 := v_pos hC hv
  have hσ : 0 < 1 / v := by positivity
  have hleak : Real.exp (-(2 * Real.pi ^ 2 * (1 / v) ^ 2)) ≤ C.hh := by
    apply Real.exp_le_exp.2
    have h1 : 1 / C.vh ≤ 1 / v := one_div_le_one_div_of_le v0 hv.2
    have h2 : (1 / C.vh) ^ 2 ≤ (1 / v) ^ 2 := pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith [hC.vl0, hC.vlh])) h1 2
    have hp : 0 ≤ 2 * Real.pi ^ 2 := by positivity
    nlinarith
  have h := gaussNorm_bounds_cube c (1 / v) C.hh hσ hleak (hh_lt_one (v0.trans_le hv.2))
  rw [one_div_one_div] at h
  have e : Real.sqrt (2 * Real.pi) * (1 / v) = Real.sqrt (2 * Real.pi) / v := by ring
  rw [e] at h
  exact h

theorem norm_pos : 0 < gaussNorm c v := gaussNorm_pos (v_pos hC hv).ne'

/-- `g ≤ v w / (√(2π)(1-θ))`. -/
theorem g_le_w (z : ℤ) :
    discreteGaussian c v z ≤ v / (Real.sqrt (2 * Real.pi) * (1 - C.th)) * gaussWeight c v z := by
  have v0 := v_pos hC hv
  have hZ := (norm_bounds (c := c) hC hv).1
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h1 : 0 < 1 - C.th := by linarith [hC.th1]
  have hw := gaussWeight_pos c v z
  unfold discreteGaussian
  rw [div_le_iff₀ (norm_pos hC hv)]
  calc gaussWeight c v z = v / (Real.sqrt (2 * Real.pi) * (1 - C.th)) * gaussWeight c v z *
        ((1 - C.th) * (Real.sqrt (2 * Real.pi) / v)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)

/-- `v w / (√(2π)(1+θ)) ≤ g`. -/
theorem w_le_g (z : ℤ) :
    v / (Real.sqrt (2 * Real.pi) * (1 + C.th)) * gaussWeight c v z ≤ discreteGaussian c v z := by
  have v0 := v_pos hC hv
  have hZ := (norm_bounds (c := c) hC hv).2
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h1 : 0 < 1 + C.th := by linarith [th_nonneg hC hv]
  have hw := gaussWeight_pos c v z
  unfold discreteGaussian
  rw [le_div_iff₀ (norm_pos hC hv)]
  calc v / (Real.sqrt (2 * Real.pi) * (1 + C.th)) * gaussWeight c v z * gaussNorm c v
      ≤ v / (Real.sqrt (2 * Real.pi) * (1 + C.th)) * gaussWeight c v z *
        ((1 + C.th) * (Real.sqrt (2 * Real.pi) / v)) := mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = gaussWeight c v z := by field_simp

theorem f_le_g (z : ℤ) : cellDensity c v z ≤ (1 + C.th) * discreteGaussian c v z := by
  have h := w_le_g (c := c) hC hv z
  have h1 : 0 < 1 + C.th := by linarith [th_nonneg hC hv]
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  unfold cellDensity
  calc v / Real.sqrt (2 * Real.pi) * gaussWeight c v z =
        (1 + C.th) * (v / (Real.sqrt (2 * Real.pi) * (1 + C.th)) * gaussWeight c v z) := by
          field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h h1.le

theorem g_le_f (z : ℤ) : (1 - C.th) * discreteGaussian c v z ≤ cellDensity c v z := by
  have h := g_le_w (c := c) hC hv z
  have h1 : 0 < 1 - C.th := by linarith [hC.th1]
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  unfold cellDensity
  calc (1 - C.th) * discreteGaussian c v z ≤
        (1 - C.th) * (v / (Real.sqrt (2 * Real.pi) * (1 - C.th)) * gaussWeight c v z) :=
          mul_le_mul_of_nonneg_left h h1.le
    _ = _ := by field_simp

/-- Upper bound at distance `≥ t`: `g z ≤ high · exp(-(vl²/2) t²)`. -/
theorem g_upper (z : ℤ) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ |(z : ℝ) - c|) :
    discreteGaussian c v z ≤ C.high * Real.exp (-(C.vl ^ 2 / 2 * t ^ 2)) := by
  have v0 := v_pos hC hv
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h1 : 0 < 1 - C.th := by linarith [hC.th1]
  refine (g_le_w hC hv z).trans ?_
  have hw : gaussWeight c v z ≤ Real.exp (-(C.vl ^ 2 / 2 * t ^ 2)) := by
    unfold gaussWeight
    apply Real.exp_le_exp.2
    have ht2 : t ^ 2 ≤ ((z : ℝ) - c) ^ 2 := by
      rw [← sq_abs ((z : ℝ) - c)]; exact pow_le_pow_left₀ ht0 ht 2
    have hv2 : C.vl ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hC.vl0.le hv.1 2
    have := mul_le_mul hv2 ht2 (sq_nonneg t) (sq_nonneg v)
    linarith
  have hvh : v / (Real.sqrt (2 * Real.pi) * (1 - C.th)) ≤ C.high :=
    div_le_div_of_nonneg_right hv.2 (by positivity)
  exact mul_le_mul hvh hw (gaussWeight_pos c v z).le
    (le_trans (by positivity) hvh)

/-- Lower bound at distance `≤ t`: `low · exp(-(vh²/2) t²) ≤ g z`. -/
theorem g_lower (z : ℤ) (t : ℝ) (ht : |(z : ℝ) - c| ≤ t) :
    C.low * Real.exp (-(C.vh ^ 2 / 2 * t ^ 2)) ≤ discreteGaussian c v z := by
  have v0 := v_pos hC hv
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h1 : 0 < 1 + C.th := by linarith [th_nonneg hC hv]
  refine le_trans ?_ (w_le_g hC hv z)
  have hw : Real.exp (-(C.vh ^ 2 / 2 * t ^ 2)) ≤ gaussWeight c v z := by
    unfold gaussWeight
    apply Real.exp_le_exp.2
    have ht2 : ((z : ℝ) - c) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs ((z : ℝ) - c)]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hv2 : v ^ 2 ≤ C.vh ^ 2 := pow_le_pow_left₀ v0.le hv.2 2
    have := mul_le_mul hv2 ht2 (sq_nonneg _) (sq_nonneg C.vh)
    linarith
  have hvl : C.low ≤ v / (Real.sqrt (2 * Real.pi) * (1 + C.th)) :=
    div_le_div_of_nonneg_right hv.1 (by positivity)
  exact mul_le_mul hvl hw (Real.exp_pos _).le (le_trans hC.low0.le hvl)


omit hv in
/-- Distances of the cells: `k - nr ≤ |z - c| ≤ k - fr`, `0 ≤ k - nr`. -/
theorem arm_dist (_ : C.vl ≤ v ∧ v ≤ C.vh) (hd : C.dl ≤ c - m ∧ c - m ≤ C.dh)
    (b : Bool) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ (k : ℝ) - C.nr b ∧ (k : ℝ) - C.nr b ≤ |((armZ m b k : ℤ) : ℝ) - c| ∧
      |((armZ m b k : ℤ) : ℝ) - c| ≤ (k : ℝ) - C.fr b := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := hC.dh1; have := hC.dl0; have := hC.dlh
  cases b
  · simp only [armZ, Window.nr, Window.fr, Bool.false_eq_true, ite_false]
    push_cast
    have e : (m : ℝ) + k - c = k - (c - m) := by ring
    rw [e, abs_of_nonneg (by linarith [hd.2])]
    refine ⟨by linarith, by linarith [hd.2], by linarith [hd.1]⟩
  · simp only [armZ, Window.nr, Window.fr, ite_true]
    push_cast
    have e : (m : ℝ) - k - c = -(k + (c - m)) := by ring
    rw [e, abs_neg, abs_of_nonneg (by linarith [hd.1])]
    refine ⟨by linarith, by linarith [hd.1], by linarith [hd.2]⟩

omit hv in
theorem pos_nonneg (_ : C.vl ≤ v ∧ v ≤ C.vh) (_ : C.dl ≤ c - m ∧ c - m ≤ C.dh) :
    0 ≤ C.pos := hC.pos0.le

omit hv in
theorem high_pos (_ : C.vl ≤ v ∧ v ≤ C.vh) (_ : C.dl ≤ c - m ∧ c - m ≤ C.dh) :
    0 < C.high := hC.high0

omit hv in
theorem nr_le (_ : C.vl ≤ v ∧ v ≤ C.vh) (_ : C.dl ≤ c - m ∧ c - m ≤ C.dh) (b : Bool) : C.nr b ≤ 1 / 2 := by
  cases b <;> simp only [Window.nr, Bool.false_eq_true, ite_false, ite_true]
  · exact hC.dh1
  · linarith [hC.dl0]


include hd

/-- On either side of the center, successive upper bounds after k = 19
have ratio at most exp(-38a). -/
theorem arm_tail (b : Bool) (i : ℕ) :
    discreteGaussian c v (armZ m b (19 + i)) ≤ C.hiK b 19 * C.ratio ^ i := by
  obtain ⟨hd0, hd1, -⟩ := arm_dist hC hv hd b (19 + i) (by omega)
  have hr : Real.exp (-(C.vl ^ 2 / 2 * (39 - 2 * C.nr b))) ≤ C.ratio := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [nr_le hC hv hd b]) (by positivity))
  refine (g_upper hC hv _ _ hd0 hd1).trans ?_
  rw [hiK, Nat.cast_ofNat, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((geo_step _ _ (by positivity) i).trans ?_) (high_pos hC hv hd).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hr i) (Real.exp_pos _).le

/-- **Omitted mass**: `1 - G(m ± 18) ≤ tail_false + tail_true`. -/
theorem tail_le :
    1 - ∑ z ∈ leafSupport m, discreteGaussian c v z ≤ C.tail false + C.tail true := by
  have v0 := v_pos hC hv
  set g := discreteGaussian c v with hgdef
  have hg : Summable g := discreteGaussian_summable v0.ne'
  have hg0 : ∀ z, 0 ≤ g z := fun z => (discreteGaussian_pos v0.ne' z).le
  set S := leafSupport m with hS
  obtain ⟨T, hT⟩ : ∃ T : ℤ → ℝ, T = fun z => if z ∈ S then 0 else g z := ⟨_, rfl⟩
  have hT0 : ∀ z, 0 ≤ T z := fun z => by
    simp only [hT]; split_ifs
    · exact le_rfl
    · exact hg0 z
  have hTg : ∀ z, T z ≤ g z := fun z => by
    simp only [hT]; split_ifs
    · exact hg0 z
    · exact le_rfl
  have hTs : Summable T := Summable.of_nonneg_of_le hT0 hTg hg
  have hsplit : 1 - ∑ z ∈ S, g z = ∑' z, T z := by
    have h2 : Summable (fun z => if z ∈ S then g z else 0) :=
      summable_of_ne_finset_zero (s := S) (fun z hz => by simp [hz])
    have h1 : ∑' z, (if z ∈ S then g z else 0) = ∑ z ∈ S, g z := by
      rw [tsum_eq_sum (s := S) (fun z hz => by simp [hz])]
      exact Finset.sum_congr rfl fun z hz => by simp [hz]
    have h3 : (1 : ℝ) = ∑' z, ((if z ∈ S then g z else 0) + T z) := by
      rw [← discreteGaussian_tsum (c := c) v0.ne']
      congr 1; funext z
      simp only [hT]; split_ifs <;> simp [hgdef]
    rw [h3, h2.tsum_add hTs, h1]; ring
  rw [hsplit, ← (Equiv.addRight m).tsum_eq T]
  set F : ℤ → ℝ := fun z => T (z + m) with hF
  have hFs : Summable F := hTs.comp_injective (Equiv.addRight m).injective
  have hneg_inj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := fun a b h => by simpa using h
  have hpos_s : Summable (fun n : ℕ => F n) := hFs.comp_injective Nat.cast_injective
  have hneg_s : Summable (fun n : ℕ => F (-(n + 1))) := hFs.comp_injective hneg_inj
  change ∑' z, F z ≤ _
  rw [tsum_of_nat_of_neg_add_one hpos_s hneg_s]
  have hr0 : 0 ≤ C.ratio := (Real.exp_pos _).le
  have hr1 : C.ratio < 1 := ratio_lt_one hC.vl0
  have hgeo (b : Bool) : ∑' i : ℕ, C.hiK b 19 * C.ratio ^ i ≤ C.tail b := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv]
    exact le_rfl
  have hsum (b : Bool) : Summable fun i : ℕ => C.hiK b 19 * C.ratio ^ i :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hpos : ∑' n : ℕ, F n ≤ C.tail false := by
    rw [← hpos_s.sum_add_tsum_nat_add 19]
    have hz : ∑ i ∈ Finset.range 19, F (i : ℤ) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : (i : ℤ) + m ∈ S := by
        simp only [Finset.mem_range] at hi
        simp only [hS, leafSupport, Finset.mem_Icc]; omega
      simp only [hF, hT, ite_eq_left hi']
    rw [hz, zero_add]
    have hs19 : Summable (fun i : ℕ => F ((i + 19 : ℕ) : ℤ)) :=
      (summable_nat_add_iff (f := fun n : ℕ => F (n : ℤ)) 19).2 hpos_s
    refine le_trans (Summable.tsum_le_tsum (fun i => ?_) hs19 (hsum false)) (hgeo false)
    refine (hTg _).trans ?_
    have e : ((i + 19 : ℕ) : ℤ) + m = armZ m false (19 + i) := by
      simp only [armZ, Bool.false_eq_true, ite_false]; push_cast; ring
    rw [e]
    exact arm_tail hC hv hd false i
  have hneg : ∑' n : ℕ, F (-(n + 1)) ≤ C.tail true := by
    rw [← hneg_s.sum_add_tsum_nat_add 18]
    have hz : ∑ i ∈ Finset.range 18, F (-((i : ℤ) + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : -((i : ℤ) + 1) + m ∈ S := by
        simp only [Finset.mem_range] at hi
        simp only [hS, leafSupport, Finset.mem_Icc]; omega
      simp only [hF, hT, ite_eq_left hi']
    rw [hz, zero_add]
    have hs18 : Summable (fun i : ℕ => F (-(((i + 18 : ℕ) : ℤ) + 1))) :=
      (summable_nat_add_iff (f := fun n : ℕ => F (-((n : ℤ) + 1))) 18).2 hneg_s
    refine le_trans (Summable.tsum_le_tsum (fun i => ?_) hs18 (hsum true)) (hgeo true)
    refine (hTg _).trans ?_
    have e : -(((i + 18 : ℕ) : ℤ) + 1) + m = armZ m true (19 + i) := by
      simp only [armZ, ite_true]; push_cast; ring
    rw [e]
    exact arm_tail hC hv hd true i
  linarith

end Point
end Window
end
end FalconQ64.Math.FullLeaf
