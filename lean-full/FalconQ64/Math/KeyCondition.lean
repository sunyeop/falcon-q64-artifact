/-
Consequences of the key condition used by the key-expansion proofs.

Paper:
* `preparation.tex` §"Input conditions and bounds on the exact diagonals": with the usual transform
  convention Parseval gives `S = ‖(f,g)‖²`, and the NTRU equation implies `a_j > 0`.
* `preparation.tex` §`sec:gram-recovery`: every coefficient of fG − gF and of
  `B = Ff* + Gg*` has magnitude at most `2·1024·128² = 2^25`; since `2·2^25 < q²`, centering
  modulo `q²` recovers `B` exactly.
* `preparation.tex` proof of Theorem `thm:admission`: "Parseval gives ‖(F(ζ_j),G(ζ_j))‖ ≤ 127n, so the
  determinant implies √a_j ≥ q/(127n)".
* `preparation.tex` eq. `tree-diagonal-interval` at the root (m = n):
  `2q²/(nS_*) ≤ d ≤ nS_*/2`; root diagonals strictly between 16 and 2^24.
* Second diagonal: at each frequency the Gram matrix `[[a, B̄],[B, c]]` has determinant
  `|fG − gF|² = q²`, so `c − |B|²/a = q²/a` (implementation.tex "paired inputs q²/x, q²/y").

Users: (b) `Smean_le`, `rootMean_recip_le`, `diag_pos`, `second_diag`, `root_diag_two_sided`,
`root_diag_range` feed the spectral invariant (`Math/SpectralInvariant.lean`) and the root range
(`Math/Spectrum.lean`); (c) `cross_coeff_*`, `encoded_*_range` feed the exact lift
(`Math/Gram.lean`).  The recovery of `G` and the NTT algebra are in `Math/Gram.lean`.

No Rust function (pure math).
-/
import FalconQ64.Spec.KeyDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace FalconQ64.Math.KeyCondition

open FalconQ64.Spec.KeyDomain

/-! ### Fourier evaluation -/

/-- The angle `θ_j = π(2j+1)/n` of `ζ_j`. -/
noncomputable def theta (n j : ℕ) : ℝ := Real.pi * (2 * j + 1) / n

theorem zeta_eq (n j : ℕ) : zeta n j = Complex.exp ((theta n j : ℂ) * Complex.I) := rfl

theorem zeta_pow (n j i : ℕ) :
    zeta n j ^ i = Complex.exp (((i * theta n j : ℝ) : ℂ) * Complex.I) := by
  rw [zeta_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem zeta_pow_re (n j i : ℕ) : (zeta n j ^ i).re = Real.cos (i * theta n j) := by
  rw [zeta_pow, Complex.exp_ofReal_mul_I_re]

theorem zeta_pow_im (n j i : ℕ) : (zeta n j ^ i).im = Real.sin (i * theta n j) := by
  rw [zeta_pow, Complex.exp_ofReal_mul_I_im]

/-- `ζ_j^n = −1`. -/
theorem zeta_pow_n (n j : ℕ) (hn : 0 < n) : zeta n j ^ n = -1 := by
  rw [zeta_pow]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (n : ℝ) * theta n j = ((2 * j + 1 : ℕ) : ℝ) * Real.pi := by
    unfold theta; field_simp; push_cast; ring
  rw [e]
  have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_nat_mul_pi, hodd]; simp
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_nat_mul_pi]; simp

/-- `|ζ_j| = 1`. -/
theorem norm_zeta (n j : ℕ) : ‖zeta n j‖ = 1 := by
  rw [zeta_eq]; exact Complex.norm_exp_ofReal_mul_I _

theorem eval_add {n : ℕ} (a b : Poly n) (z : ℂ) : eval (a + b) z = eval a z + eval b z := by
  unfold eval
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem eval_sub {n : ℕ} (a b : Poly n) (z : ℂ) : eval (a - b) z = eval a z - eval b z := by
  unfold eval
  simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem eval_qConst {n : ℕ} (hn : 0 < n) (z : ℂ) : eval (qConst n) z = (q : ℂ) := by
  unfold eval qConst
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

/-- `z^m = −z^(m−n)` for `m ≥ n` when `z^n = −1`. -/
theorem pow_of_le {n : ℕ} (z : ℂ) (hz : z ^ n = -1) (m : ℕ) (hm : n ≤ m) :
    z ^ m = -z ^ (m - n) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, hz, Nat.add_sub_cancel_left]; ring

/-- The sum over `k` in the expansion of `eval (negMul a b) z` has one term. -/
theorem negMul_sum_k {n : ℕ} (i j : Fin n) (c z : ℂ) (hz : z ^ n = -1) :
    ∑ k : Fin n, (if i.val + j.val = k.val then c * z ^ (k : ℕ)
      else if i.val + j.val = k.val + n then -(c * z ^ (k : ℕ)) else 0)
      = c * z ^ (i.val + j.val) := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val + j.val < n
  · rw [Finset.sum_eq_single ⟨i.val + j.val, h⟩]
    · simp
    · intro b _ hb
      have hb' : b.val ≠ i.val + j.val := fun e => hb (Fin.ext e)
      have := b.isLt
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp
  · rw [Finset.sum_eq_single ⟨i.val + j.val - n, by omega⟩]
    · dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), pow_of_le z hz (i.val + j.val) (by omega)]
      ring
    · intro b _ hb
      have hb' : b.val ≠ i.val + j.val - n := fun e => hb (Fin.ext e)
      have := b.isLt
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp

/-- Evaluation at a root of `X^n+1` is a ring homomorphism on `R_n`. -/
theorem eval_negMul {n : ℕ} (a b : Poly n) (z : ℂ) (hz : z ^ n = -1) :
    eval (negMul a b) z = eval a z * eval b z := by
  unfold eval negMul
  rw [Finset.sum_mul_sum]
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_neg, Int.cast_mul, Int.cast_zero,
    Finset.sum_mul, ite_mul, neg_mul, zero_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [negMul_sum_k i j _ z hz, pow_add]
  ring

/-- The index map `k ↦ −k mod n` of the adjoint (an involution of `Fin n`). -/
def negIdx {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val = 0 then i else ⟨n - i.val, by have := i.isLt; omega⟩

theorem negIdx_invol {n : ℕ} : Function.Involutive (negIdx (n := n)) := by
  intro i
  have hi := i.isLt
  unfold negIdx
  by_cases h : i.val = 0
  · simp [h]
  · have h1 : n - i.val ≠ 0 := by omega
    simp only [h, dite_false, h1]
    ext; simp; omega

theorem adj_negIdx {n : ℕ} (a : Poly n) (i : Fin n) (h : i.val ≠ 0) :
    adj a (negIdx i) = -a i := by
  have hi := i.isLt
  unfold adj negIdx
  have h1 : n - i.val ≠ 0 := by omega
  simp only [h, dite_false, h1]
  congr 2; ext; simp; omega

/-- The adjoint evaluates to the complex conjugate on the unit circle. -/
theorem eval_adj {n : ℕ} (a : Poly n) (z : ℂ) (hz : z ^ n = -1) (h1 : ‖z‖ = 1) :
    eval (adj a) z = (starRingEnd ℂ) (eval a z) := by
  have hcz : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  unfold eval
  rw [map_sum, ← Equiv.sum_comp (negIdx_invol.toPerm _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Function.Involutive.coe_toPerm, map_mul, map_pow, map_intCast]
  by_cases h : i.val = 0
  · have e : negIdx i = i := by unfold negIdx; simp [h]
    rw [e, h]
    simp only [pow_zero, mul_one]
    unfold adj; simp [h]
  · rw [adj_negIdx a i h]
    have hv : (negIdx i).val = n - i.val := by unfold negIdx; simp [h]
    rw [hv]
    have hp : z ^ (n - i.val) * z ^ i.val = -1 := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt i.isLt), hz]
    have : (starRingEnd ℂ) z ^ i.val = -z ^ (n - i.val) := by
      calc (starRingEnd ℂ) z ^ i.val
          = (starRingEnd ℂ) z ^ i.val * (-(z ^ (n - i.val) * z ^ i.val)) := by rw [hp]; ring
        _ = -z ^ (n - i.val) * ((starRingEnd ℂ) z * z) ^ i.val := by ring
        _ = -z ^ (n - i.val) := by rw [hcz]; ring
    rw [this]; push_cast; ring

theorem eval_re {n : ℕ} (a : Poly n) (j : ℕ) :
    (eval a (zeta n j)).re = ∑ i : Fin n, (a i : ℝ) * Real.cos (i * theta n j) := by
  unfold eval; rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Complex.mul_re, zeta_pow_re, zeta_pow_im]

theorem eval_im {n : ℕ} (a : Poly n) (j : ℕ) :
    (eval a (zeta n j)).im = ∑ i : Fin n, (a i : ℝ) * Real.sin (i * theta n j) := by
  unfold eval; rw [Complex.im_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Complex.mul_im, zeta_pow_re, zeta_pow_im]

theorem normSq_eval {n : ℕ} (a : Poly n) (j : ℕ) :
    Complex.normSq (eval a (zeta n j)) =
      ∑ i : Fin n, ∑ k : Fin n, (a i : ℝ) * a k * Real.cos (((i : ℝ) - k) * theta n j) := by
  rw [Complex.normSq_apply, eval_re, eval_im, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [sub_mul, Real.cos_sub]; ring

/-- Telescoping: `(Σ_{j<N} cos((2j+1)φ))·2 sin φ = sin(2Nφ)`. -/
theorem cos_odd_sum (N : ℕ) (φ : ℝ) :
    (∑ j ∈ Finset.range N, Real.cos ((2 * j + 1) * φ)) * (2 * Real.sin φ)
      = Real.sin (2 * N * φ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have e1 : 2 * ((N + 1 : ℕ) : ℝ) * φ = (2 * N + 1) * φ + φ := by push_cast; ring
    have e2 : 2 * (N : ℝ) * φ = (2 * N + 1) * φ - φ := by ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]; ring

/-- Orthogonality over one root per conjugate pair. -/
theorem cos_sum_fin {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) (i k : Fin n) :
    ∑ j : Fin (n / 2), Real.cos (((i : ℝ) - k) * theta n j)
      = if i = k then ((n / 2 : ℕ) : ℝ) else 0 := by
  split_ifs with hik
  · subst hik; simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    set φ : ℝ := Real.pi * ((i : ℝ) - k) / n with hφ
    have hsum : ∑ j : Fin (n / 2), Real.cos (((i : ℝ) - k) * theta n j)
        = ∑ j ∈ Finset.range (n / 2), Real.cos ((2 * j + 1) * φ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => Real.cos ((2 * (j : ℝ) + 1) * φ))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 1; unfold theta; rw [hφ]; ring
    rw [hsum]
    have hN : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = n := by
      have := Nat.mul_div_cancel' h2
      exact_mod_cast this
    have hsinN : Real.sin (2 * ((n / 2 : ℕ) : ℝ) * φ) = 0 := by
      rw [hN, hφ]
      have : (n : ℝ) * (Real.pi * ((i : ℝ) - k) / n) = (((i : ℤ) - k : ℤ) : ℝ) * Real.pi := by
        field_simp; push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    have hsin : Real.sin φ ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨m, hm⟩ := h0
      have hm' : (m : ℝ) * n = (((i : ℤ) - k : ℤ) : ℝ) := by
        rw [hφ] at hm
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp at hm
        push_cast
        nlinarith [hm, Real.pi_pos]
      have hz : m * (n : ℤ) = (i : ℤ) - k := by exact_mod_cast hm'
      have hik' : (i : ℤ) ≠ k := fun e => hik (Fin.ext (by exact_mod_cast e))
      have hi := i.isLt
      have hk := k.isLt
      rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
      · nlinarith
      · subst hm0; simp at hz; exact hik' (by linarith)
      · nlinarith
    have := cos_odd_sum (n / 2) φ
    rw [hsinN] at this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (by linarith : Real.sin φ = 0) hsin

/-- Parseval over one root from each conjugate pair:
`Σ_{j<n/2} |a(ζ_j)|² = (n/2)·Σ_i a_i²`. -/
theorem parseval {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) (a : Poly n) :
    ∑ j : Fin (n / 2), Complex.normSq (eval a (zeta n j))
      = ((n / 2 : ℕ) : ℝ) * (sqNorm a : ℝ) := by
  simp_rw [normSq_eval]
  rw [Finset.sum_comm]
  have step : ∀ i : Fin n, ∑ j : Fin (n / 2), ∑ k : Fin n,
      (a i : ℝ) * a k * Real.cos (((i : ℝ) - k) * theta n j)
      = ∑ k : Fin n, (a i : ℝ) * a k * (if i = k then ((n / 2 : ℕ) : ℝ) else 0) := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.mul_sum, cos_sum_fin hn h2]
  rw [Finset.sum_congr rfl (fun i _ => step i)]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold sqNorm
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-! ### (b) Root diagonal: means, positivity, second diagonal, two-sided range -/

theorem keyCond_n_pos {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) : 0 < n := by
  rcases hK.deg with h | h <;> omega

theorem deg_two_dvd {n : ℕ} (hn : n = 512 ∨ n = 1024) : 2 ∣ n := by
  rcases hn with rfl | rfl <;> norm_num

theorem diag_nonneg (n : ℕ) (f g : Poly n) (j : ℕ) : 0 ≤ diag n f g j :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- `Σ_{j<N} a_j = N·(‖f‖² + ‖g‖²)`. -/
theorem diag_sum {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) (f g : Poly n) :
    ∑ j : Fin (n / 2), diag n f g j = ((n / 2 : ℕ) : ℝ) * ((sqNorm f : ℝ) + sqNorm g) := by
  unfold diag
  rw [Finset.sum_add_distrib, parseval hn h2, parseval hn h2]; ring

/-- `S = N⁻¹ Σ_j a_j = ‖(f,g)‖²` (Parseval). -/
theorem Smean_eq {n : ℕ} (hn : n = 512 ∨ n = 1024) (f g : Poly n) :
    Smean n f g = ((sqNorm f + sqNorm g : ℤ) : ℝ) := by
  have hpos : 0 < n := by rcases hn with h | h <;> omega
  unfold Smean
  rw [diag_sum hpos (deg_two_dvd hn)]
  have hN : ((n / 2 : ℕ) : ℝ) ≠ 0 := by rcases hn with rfl | rfl <;> norm_num
  push_cast
  field_simp

/-- `(1/N) Σ_j a_j ≤ S_*`. -/
theorem Smean_le {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) :
    Smean n f g ≤ (Sstar : ℝ) := by
  rw [Smean_eq hK.deg]
  exact_mod_cast hK.norm_le

/-- Upper bound on the reciprocal spectral mean. -/
theorem rootMean_recip_le {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) :
    Tmean n f g ≤ (Tstar : ℝ) :=
  hK.T_le

/-- `B(ζ_j) = F(ζ_j)·conj f(ζ_j) + G(ζ_j)·conj g(ζ_j)`. -/
theorem eval_crossPoly {n : ℕ} (hn : 0 < n) (f g F G : Poly n) (j : ℕ) :
    eval (crossPoly f g F G) (zeta n j)
      = eval F (zeta n j) * (starRingEnd ℂ) (eval f (zeta n j))
        + eval G (zeta n j) * (starRingEnd ℂ) (eval g (zeta n j)) := by
  unfold crossPoly
  rw [eval_add, eval_negMul _ _ _ (zeta_pow_n n j hn), eval_negMul _ _ _ (zeta_pow_n n j hn),
    eval_adj _ _ (zeta_pow_n n j hn) (norm_zeta n j),
    eval_adj _ _ (zeta_pow_n n j hn) (norm_zeta n j)]

/-- Lagrange's identity in `ℂ²`. -/
theorem lagrange (x y u v : ℂ) :
    Complex.normSq (u * (starRingEnd ℂ) x + v * (starRingEnd ℂ) y)
      = (Complex.normSq x + Complex.normSq y) * (Complex.normSq u + Complex.normSq v)
        - Complex.normSq (x * v - y * u) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

/-- Gram determinant at a root (Lagrange identity + NTRU equation):
`a_j c_j − |B(ζ_j)|² = q²` with `c_j = |F(ζ_j)|² + |G(ζ_j)|²`, `B = Ff* + Gg*`. -/
theorem gram_det {n : ℕ} (hn : 0 < n) {f g F G : Poly n}
    (hntru : negMul f G - negMul g F = qConst n) (j : ℕ) :
    diag n f g j * diag n F G j
      - Complex.normSq (eval (crossPoly f g F G) (zeta n j))
      = (q : ℝ) ^ 2 := by
  have hz := zeta_pow_n n j hn
  have hdet : eval f (zeta n j) * eval G (zeta n j) - eval g (zeta n j) * eval F (zeta n j)
      = (q : ℂ) := by
    have this : eval (negMul f G - negMul g F) (zeta n j) = eval (qConst n) (zeta n j) := by
      rw [hntru]
    rwa [eval_sub, eval_negMul _ _ _ hz, eval_negMul _ _ _ hz, eval_qConst hn] at this
  rw [eval_crossPoly hn, lagrange, hdet]
  unfold diag
  simp [Complex.normSq_apply]
  ring

/-- `q² ≤ a_j c_j` (Cauchy–Schwarz on `fG − gF = q` at `ζ_j`). -/
theorem diag_mul_ge {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (j : ℕ) :
    (q : ℝ) ^ 2 ≤ diag n f g j * diag n F G j := by
  have := gram_det (keyCond_n_pos hK) hK.ntru j
  have := Complex.normSq_nonneg (eval (crossPoly f g F G) (zeta n j))
  linarith

/-- `a_j > 0`. -/
theorem diag_pos {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (j : ℕ) :
    0 < diag n f g j := by
  rcases (diag_nonneg n f g j).lt_or_eq with h | h
  · exact h
  · have := diag_mul_ge hK j
    rw [← h, zero_mul] at this
    have : (0 : ℝ) < (q : ℝ) ^ 2 := by unfold q; norm_num
    linarith

/-! ### (c) Coefficient bounds for the exact lift -/

/-- For fixed `i, k` at most one `j` contributes to `(ab)_k`. -/
theorem inner_abs_le {n : ℕ} (i k : Fin n) (x : Fin n → ℤ) (M : ℤ) (hx : ∀ j, |x j| ≤ M) :
    |∑ j : Fin n, (if i.val + j.val = k.val then x j
      else if i.val + j.val = k.val + n then -x j else 0)| ≤ M := by
  have hi := i.isLt
  have hk := k.isLt
  by_cases h : i.val ≤ k.val
  · rw [Finset.sum_eq_single ⟨k.val - i.val, by omega⟩]
    · dsimp only; rw [ite_eq_left (by omega)]; exact hx _
    · intro b _ hb
      have hb' : b.val ≠ k.val - i.val := fun e => hb (Fin.ext e)
      have := b.isLt
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp
  · rw [Finset.sum_eq_single ⟨k.val + n - i.val, by omega⟩]
    · dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega), abs_neg]; exact hx _
    · intro b _ hb
      have hb' : b.val ≠ k.val + n - i.val := fun e => hb (Fin.ext e)
      have := b.isLt
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp

/-- `|(ab)_k| ≤ n·A·B` when `|a_i| ≤ A`, `|b_j| ≤ B`. -/
theorem negMul_abs_le {n : ℕ} (a b : Poly n) (A B : ℤ) (hA : ∀ i, |a i| ≤ A)
    (hB : ∀ j, |b j| ≤ B) (k : Fin n) : |negMul a b k| ≤ n * (A * B) := by
  unfold negMul
  calc |∑ i : Fin n, ∑ j : Fin n, (if i.val + j.val = k.val then a i * b j
          else if i.val + j.val = k.val + n then -(a i * b j) else 0)|
      ≤ ∑ i : Fin n, |∑ j : Fin n, (if i.val + j.val = k.val then a i * b j
          else if i.val + j.val = k.val + n then -(a i * b j) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, A * B := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact inner_abs_le i k (fun j => a i * b j) (A * B) (fun j => by
          rw [abs_mul]
          exact mul_le_mul (hA i) (hB j) (abs_nonneg _) (le_trans (abs_nonneg _) (hA i)))
    _ = n * (A * B) := by simp

theorem adj_abs_le {n : ℕ} (a : Poly n) (M : ℤ) (h : ∀ i, |a i| ≤ M) (i : Fin n) :
    |adj a i| ≤ M := by
  unfold adj
  split_ifs
  · exact h _
  · rw [abs_neg]; exact h _

/-- Every coefficient of `f`, `g` satisfies `f_i² ≤ S_*` (so `|f_i| ≤ 129`). -/
theorem f_coeff_sq_le {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (i : Fin n) :
    f i ^ 2 ≤ (Sstar : ℤ) ∧ g i ^ 2 ≤ (Sstar : ℤ) := by
  have hf : f i ^ 2 ≤ sqNorm f :=
    Finset.single_le_sum (f := fun j => f j ^ 2) (fun j _ => sq_nonneg (f j)) (Finset.mem_univ i)
  have hg : g i ^ 2 ≤ sqNorm g :=
    Finset.single_le_sum (f := fun j => g j ^ 2) (fun j _ => sq_nonneg (g j)) (Finset.mem_univ i)
  have hf0 : 0 ≤ sqNorm f := Finset.sum_nonneg (fun j _ => sq_nonneg (f j))
  have hg0 : 0 ≤ sqNorm g := Finset.sum_nonneg (fun j _ => sq_nonneg (g j))
  have := hK.norm_le
  constructor <;> linarith

theorem f_abs_le {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (i : Fin n) :
    |f i| ≤ 129 ∧ |g i| ≤ 129 := by
  obtain ⟨hf, hg⟩ := f_coeff_sq_le hK i
  unfold Sstar at hf hg
  push_cast at hf hg
  constructor
  · rw [abs_le]; constructor <;> by_contra h <;> push Not at h <;> nlinarith
  · rw [abs_le]; constructor <;> by_contra h <;> push Not at h <;> nlinarith

/-- `|B_k| ≤ 2^25` for `B = Ff* + Gg*` (here `2n·127·129 ≤ 2^25`; the paper uses
`2·1024·128² = 2^25`). -/
theorem cross_coeff_abs_le {n : ℕ} {f g F G : Poly n} (hK : KeyCond n f g F G) (k : Fin n) :
    |crossPoly f g F G k| ≤ 2 ^ 25 := by
  have hf : ∀ i, |adj f i| ≤ 129 := adj_abs_le f 129 (fun i => (f_abs_le hK i).1)
  have hg : ∀ i, |adj g i| ≤ 129 := adj_abs_le g 129 (fun i => (f_abs_le hK i).2)
  have h1 := negMul_abs_le F (adj f) 127 129 hK.F_small hf k
  have h2 := negMul_abs_le G (adj g) 127 129 hK.G_small hg k
  have hn : (n : ℤ) ≤ 1024 := by rcases hK.deg with h | h <;> rw [h] <;> norm_num
  unfold crossPoly
  rw [Pi.add_apply]
  calc |negMul F (adj f) k + negMul G (adj g) k|
      ≤ |negMul F (adj f) k| + |negMul G (adj g) k| := abs_add_le _ _
    _ ≤ 2 ^ 25 := by nlinarith

/-- A sum of bits weighted by powers of two is below `2^B`. -/
theorem sum_bits_lt (c : ℕ → ℕ) (hc : ∀ b, c b ≤ 1) (B : ℕ) :
    ∑ b ∈ Finset.range B, c b * 2 ^ b < 2 ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : c B * 2 ^ B ≤ 1 * 2 ^ B := Nat.mul_le_mul_right _ (hc B)
    omega

theorem field_lt (data : List ℕ) (bits i : ℕ) : field data bits i < 2 ^ bits :=
  sum_bits_lt (fun b => bitAt data (i * bits + b))
    (fun _ => Nat.lt_succ_iff.mp (Nat.mod_lt _ two_pos)) bits

theorem toSigned_range (bits w : ℕ) (hb : 1 ≤ bits) (hw : w < 2 ^ bits) :
    -(2 : ℤ) ^ (bits - 1) ≤ toSigned bits w ∧ toSigned bits w < 2 ^ (bits - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, bits = c + 1 := ⟨bits - 1, by omega⟩
  have hw' : (w : ℤ) < 2 ^ (c + 1) := by exact_mod_cast hw
  have h2 : (2 : ℤ) ^ (c + 1) = 2 * 2 ^ c := by ring
  have hp : (0 : ℤ) < 2 ^ c := by positivity
  simp only [Nat.add_sub_cancel, toSigned]
  split_ifs with h
  · have h' : (w : ℤ) < 2 ^ c := by exact_mod_cast h
    constructor <;> linarith
  · have h' : (2 : ℤ) ^ c ≤ w := by exact_mod_cast (not_lt.mp h)
    constructor <;> linarith

theorem secretBits_ge {n : ℕ} : 1 ≤ secretBits n := by
  unfold secretBits; split_ifs <;> norm_num

/-- Decoded `f`, `g` lie in the signed field range: `[-32, 31]` (n = 512),
`[-16, 15]` (n = 1024). -/
theorem encoded_fg_range {n : ℕ} {raw : List ℕ}
    {f g F : Poly n} (hE : Encoded n raw f g F) (i : Fin n) :
    -(2 : ℤ) ^ (secretBits n - 1) ≤ f i ∧ f i < 2 ^ (secretBits n - 1) ∧
      -(2 : ℤ) ^ (secretBits n - 1) ≤ g i ∧ g i < 2 ^ (secretBits n - 1) := by
  rw [hE.f_dec i, hE.g_dec i]
  obtain ⟨a1, a2⟩ := toSigned_range _ _ secretBits_ge (field_lt (raw.drop 1) (secretBits n) i)
  obtain ⟨b1, b2⟩ := toSigned_range _ _ secretBits_ge
    (field_lt (raw.drop (1 + fieldLen n)) (secretBits n) i)
  exact ⟨a1, a2, b1, b2⟩

end FalconQ64.Math.KeyCondition
