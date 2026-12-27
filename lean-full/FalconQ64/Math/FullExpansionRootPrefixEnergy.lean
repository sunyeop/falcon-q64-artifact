/-
Appendix A.3, the cross term.  At height e the recursion has
2^(k-e) disjoint subtransforms of 2^e lanes.  Their combined
Euclidean norm is the norm of the entire FFT stage.
-/
import FalconQ64.Math.FullExpansionRootBudget

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Root.Prefix

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Math.Spectrum
open FalconQ64.Spec.Spectrum (Table126 fftDepth)
open FalconQ64.Cert.Twiddle (TwiddleClose)

noncomputable section

variable {n e : ℕ}

/-- The stride is also the number of starting offsets at this height. -/
def stride (n e : ℕ) := 2 ^ (stages n - e)

abbrev Lanes := ℕ → ℕ → ℂ

def size (n e : ℕ) (v : Lanes) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.range (stride n e), ∑ j ∈ Finset.range (2 ^ e), ‖v i j‖ ^ 2)

def exactStage (n e : ℕ) (p : ℕ → ℤ) : Lanes :=
  fun i => ideal omega (omega 1) p e i (stride n e)

def perturbed (T : Table126) (n e : ℕ) (p : ℕ → ℤ) : Lanes :=
  fun i => ideal (omegaHat T) (omegaFirst T) p e i (stride n e)

def computed (T : Table126) (n e : ℕ) (p : ℕ → ℤ) : Lanes :=
  fun i j => toC ((compLevel T p e i (stride n e)).getD j (0, 0))

theorem lane_count (hn : n = 512 ∨ n = 1024) (he : e ≤ stages n) :
    stride n e * 2 ^ e = halfN n := by
  obtain ⟨hk, hN, _⟩ := stages_eq n hn
  rw [stride, ← pow_add, Nat.sub_add_cancel he, hk, hN, halfN]

theorem coeff_count (hn : n = 512 ∨ n = 1024) (he : e ≤ stages n) :
    stride n e * 2 ^ (e + 1) = n := by
  rw [pow_succ, ← mul_assoc, lane_count hn he, halfN]
  omega

/-- Splitting each input progression into even and odd terms preserves
the total coefficient energy, including at the small base transforms. -/
theorem split_sum (p : ℕ → ℤ) (e r : ℕ) :
    ∑ i ∈ Finset.range (2 ^ r), sqSum p e i (2 ^ r) = sqSum p (e + r) 0 1 := by
  induction r generalizing e with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib,
      show e + r.succ = e + 1 + r by omega, ← ih (e + 1)]
    apply Finset.sum_congr rfl
    intro i _
    rw [sqSum_split, two_mul, Nat.add_comm (2 ^ r) i]

/-- Parseval on the entire stage, as the union of all its subtransforms. -/
theorem stage_parseval (hn : n = 512 ∨ n = 1024) (p : Poly n)
    (he1 : 1 ≤ e) (he : e ≤ stages n) :
    size n e (exactStage n e (extend p)) = Real.sqrt (2 ^ e * (sqNorm p : ℝ)) := by
  have h := coeff_count hn (le_refl (stages n))
  simp only [stride, Nat.sub_self, pow_zero, one_mul] at h
  unfold size exactStage
  simp_rw [ideal_parseval (extend p) e he1]
  rw [← Finset.mul_sum, stride, split_sum, Nat.add_sub_of_le he]
  simp only [sqSum, h, mul_one, zero_add, sq_extend]

private def row (e : ℕ) (v : Lanes) (i : ℕ) :=
  Real.sqrt (∑ j ∈ Finset.range (2 ^ e), ‖v i j‖ ^ 2)

private theorem row_sq (e : ℕ) (v : Lanes) (i : ℕ) :
    row e v i ^ 2 = ∑ j ∈ Finset.range (2 ^ e), ‖v i j‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Minkowski, first over lanes and then over the starting offsets. -/
theorem size_tri (n e : ℕ) (x a b : Lanes)
    (h : ∀ i j, ‖x i j‖ ≤ ‖a i j‖ + ‖b i j‖) :
    size n e x ≤ size n e a + size n e b := by
  have hr (i : ℕ) : row e x i ≤ row e a i + row e b i :=
    sqrt_sum_tri (Finset.range (2 ^ e)) (fun j => ‖a i j‖) (fun j => ‖b i j‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun j => ‖x i j‖)
      (fun j _ => h i j) (fun _ => norm_nonneg _)
  have ht := sqrt_sum_tri (Finset.range (stride n e)) (row e a) (row e b)
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) (row e x)
    (fun i _ => hr i) (fun _ => Real.sqrt_nonneg _)
  simpa only [row_sq, size] using ht

theorem perturbation (T : Table126) (ht : TwiddleClose T) (p : ℕ → ℤ)
    (n : ℕ) (he1 : 1 ≤ e) (he9 : e ≤ 9) :
    size n e (perturbed T n e p - exactStage n e p) ≤
      tErr e * size n e (exactStage n e p) := by
  unfold size
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (tErr_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := (Real.sqrt_le_iff.mp (ideal_perturb_l2 T ht p e he1 he9 i (stride n e))).2
  rw [mul_pow, Real.sq_sqrt (by unfold sqSum; positivity)] at hi
  unfold exactStage
  rw [ideal_parseval p e he1]
  exact hi

/-- The factor sqrt(N) counts all lanes at this stage.  The factor fTwo
has e−1 rounded stages since the first products are exact on the grid. -/
theorem rounding (T : Table126) (ht : TwiddleClose T) (p : ℕ → ℤ)
    (hp : ∀ i, |p i| < 2 ^ 63) (hn : n = 512 ∨ n = 1024)
    (he1 : 1 ≤ e) (he : e ≤ stages n) :
    size n e (computed T n e p - perturbed T n e p) ≤ Real.sqrt (halfN n) * fTwo e := by
  obtain ⟨hk, _, hd⟩ := stages_eq n hn
  rw [size, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (fTwo_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine le_trans (b := ∑ _i ∈ Finset.range (stride n e), (2 : ℝ) ^ e * fTwo e ^ 2) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    have hi := (Real.sqrt_le_iff.mp (comp_err_l2 T ht p hp e he1 (by omega) i (stride n e))).2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hi
    exact hi
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← lane_count hn he]
    push_cast
    exact le_rfl

theorem tErr_mono (he : e ≤ stages n) : tErr e ≤ tErr (stages n) :=
  sub_le_sub (pow_le_pow_right₀ (le_add_of_nonneg_right tau_nonneg) he) le_rfl

theorem fTwo_mono (he : e ≤ stages n) : fTwo e ≤ fTwo (stages n) := by
  unfold fTwo
  refine mul_le_mul_of_nonneg_left ?_ (by unfold Spectrum.u; positivity)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le_sub_right he 1))
  intro i _ _
  have := tau_nonneg
  positivity

end

end FalconQ64.Math.FullExpansion.Root.Prefix
