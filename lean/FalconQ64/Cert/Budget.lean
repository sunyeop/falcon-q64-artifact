/-
Directed dyadic arithmetic and the constants of the adaptive discrete Gaussian comparison
(Theorem `thm:adaptive-moment`) for the tree comparison of the SamplerZAC signer.

The printed bounds on the center displacement (`b`, `A`), the standard-deviation error `δ` and the weight
allowance `e` are rounded outwards on a 2^-256 grid (Part E). Interval operations use a 2^-180
grid. Part B adds the exponential, `π` and the maximum to the Box arithmetic of `Cert.Online`;
Part C is the evaluation circuit `Eval` of the constants of Theorem `thm:adaptive-moment` from these inputs.
`Cert.DirectTreeBound` evaluates the bounded-residual bound with this circuit at the order of the
signer; the omitted-support constants it uses are in `Cert.CommonTail`.
-/
import FalconQ64.Math.GaussianTail
import FalconQ64.Math.LogBound
import FalconQ64.Cert.ExpPoly
import FalconQ64.Math.AdaptiveComparison
import FalconQ64.Cert.Online
import FalconQ64.Math.TreeError
import FalconQ64.Math.CenterError
import FalconQ64.Spec.Degree
import FalconQ64.Spec.Output
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace FalconQ64.Cert.Budget

open FalconQ64.Spec
open FalconQ64.Spec.Output (degreeN)
open FalconQ64.Cert.Online (Box boxScale)

/-! ## Part A. The real quantities -/

/-! Lemma `lem:gaussian-moments` constants: `Math.gaussC2 = 1 + 2^-20`, `Math.gaussC4 = 3 + 2^-17`
(`Math/GaussianMoments.lean`). -/

/-! `Z_* = Math.zStar` (`√(2π)(1 − 2q₀/(1−q₀))`, `q₀ = Math.poissonQ0 = 2^-43`) is defined in
`Math/GaussianNormalizer.lean`, the omitted-mass bound `Math.commonTail` in
`Math/GaussianTail.lean`. -/

/-- `K̂ = [(1−γe)(1−τ)]⁻¹`, `ℓ̂ = e/(1−e)`. -/
noncomputable def kHat (γ e τ : ℝ) : ℝ := 1 / ((1 - γ * e) * (1 - τ))
noncomputable def ellHat (e : ℝ) : ℝ := e / (1 - e)

/-- `K = e^{γℓ}/(1−τ) ≤ K̂` for `ℓ = −log(1−e)` (Bernoulli `1 − γe ≤ (1−e)^γ`). -/
theorem kHat_ge {γ e τ : ℝ} (hγ : 1 ≤ γ) (he : 0 ≤ e) (hγe : γ * e < 1) (hτ0 : 0 ≤ τ) (hτ : τ < 1) :
    Real.exp (γ * -Real.log (1 - e)) / (1 - τ) ≤ kHat γ e τ := by
  have he1 : e < 1 := by nlinarith
  have hpos : 0 < 1 - e := by linarith
  have hB : 1 - γ * e ≤ (1 - e) ^ γ := by
    have := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ -e by linarith) hγ
    simpa [sub_eq_add_neg, mul_neg] using this
  have hexp : Real.exp (γ * -Real.log (1 - e)) = ((1 - e) ^ γ)⁻¹ := by
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_neg]; ring_nf
  have h1 : 0 < 1 - γ * e := by linarith
  have h2 : 0 < 1 - τ := by linarith
  rw [hexp]
  unfold kHat
  calc ((1 - e) ^ γ)⁻¹ / (1 - τ) ≤ (1 - γ * e)⁻¹ / (1 - τ) := by
        apply div_le_div_of_nonneg_right _ h2.le
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le h1 hB
    _ = 1 / ((1 - γ * e) * (1 - τ)) := by field_simp

/-- `ℓ = −log(1−e) ≤ ℓ̂ = e/(1−e)`. -/
theorem ell_le {e : ℝ} (he : 0 ≤ e) (he1 : e < 1) : -Real.log (1 - e) ≤ ellHat e :=
  Math.neg_log_one_sub_le he1

/-! ## Part B. Additional Box operations and their enclosure proofs -/

namespace BoxX

/-- Taylor terms and halving exponent of `expBox`. -/
def expN : ℕ := 24
def expK : ℕ := 10

/-- Lower Taylor sum `Σ_{j<N} y^j/j!` at scale `2^180`, floor rounding, `r` terms left. -/
def taylorLo (y : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | r + 1, term, acc => taylorLo y r (term * y / (boxScale * (expN - r))) (acc + term)

/-- Upper Taylor sum, ceiling rounding; the final `2·term` bounds the remainder for `y ≤ 2^180`. -/
def taylorHi (y : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, term, acc => acc + 2 * term
  | r + 1, term, acc =>
      taylorHi y r ((term * y + boxScale * (expN - r) - 1) / (boxScale * (expN - r))) (acc + term)

/-- `k` squarings with floor / ceiling (`x ↦ x²/2^180`). -/
def sqLo (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => sqLo (x * x / boxScale) k
def sqHi (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => sqHi (x * x / boxScale + 1) k

def expLoN (lo : ℕ) : ℕ := sqLo (taylorLo (lo / 2 ^ expK) expN boxScale 0) expK
def expHiN (hi : ℕ) : ℕ := sqHi (taylorHi ((hi + 2 ^ expK - 1) / 2 ^ expK) expN boxScale 0) expK

theorem boxScale_posR : (0 : ℝ) < boxScale := by
  unfold boxScale; positivity

theorem floor_div_le' (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem le_ceil_div' (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le |>.trans (by rw [mul_comm])

theorem bmax_encloses (a b : Box) (ok : (a.valid && b.valid) = true) :
    ((max a.low b.low : ℕ) : ℝ) / boxScale ≤ max a.val b.val ∧
      max a.val b.val ≤ ((max a.high b.high : ℕ) : ℝ) / boxScale := by
  obtain ⟨av, bv⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨al, ah⟩ := a.encloses av
  obtain ⟨bl, bh⟩ := b.encloses bv
  have hS := boxScale_posR
  constructor
  · rcases le_total a.low b.low with h | h
    · rw [max_eq_right h]; exact bl.trans (le_max_right _ _)
    · rw [max_eq_left h]; exact al.trans (le_max_left _ _)
  · apply max_le
    · exact ah.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) hS.le)
    · exact bh.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hS.le)

theorem pi_encloses :
    ((314159265358979323846 * boxScale / 10 ^ 20 : ℕ) : ℝ) / boxScale ≤ Real.pi ∧
      Real.pi ≤ ((314159265358979323847 * boxScale / 10 ^ 20 + 1 : ℕ) : ℝ) / boxScale := by
  have hS := boxScale_posR
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor
  · rw [div_le_iff₀ hS]
    refine (floor_div_le' _ _ (by positivity)).trans ?_
    push_cast
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ hS]
    refine le_trans ?_ (le_ceil_div' _ _ (by positivity))
    push_cast
    rw [le_div_iff₀ (by positivity)]
    nlinarith

/-- Invariant of `taylorLo`: after `r` more steps from index `j` (`j + r = expN`). -/
theorem taylorLo_le (y : ℕ) (x : ℝ) (hx : x = (y : ℝ) / boxScale) :
    ∀ (r term acc j : ℕ), j + r = expN → (term : ℝ) / boxScale ≤ x ^ j / (j.factorial : ℝ) →
      ((taylorLo y r term acc : ℕ) : ℝ) / boxScale ≤
        (acc : ℝ) / boxScale + ∑ i ∈ Finset.Ico j expN, x ^ i / (i.factorial : ℝ) := by
  have hS := boxScale_posR
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  intro r
  induction r with
  | zero =>
    intro term acc j hj _
    simp only [taylorLo]
    rw [show j = expN by omega, Finset.Ico_self, Finset.sum_empty, add_zero]
  | succ r ih =>
    intro term acc j hj ht
    simp only [taylorLo]
    have hdiv : expN - r = j + 1 := by omega
    rw [hdiv]
    have ht' : ((term * y / (boxScale * (j + 1)) : ℕ) : ℝ) / boxScale ≤
        x ^ (j + 1) / ((j + 1).factorial : ℝ) := by
      have hf := floor_div_le' (term * y) (boxScale * (j + 1)) (by unfold boxScale; positivity)
      have hj1 : (0 : ℝ) < j + 1 := by positivity
      calc ((term * y / (boxScale * (j + 1)) : ℕ) : ℝ) / boxScale
          ≤ ((term * y : ℕ) : ℝ) / ((boxScale * (j + 1) : ℕ) : ℝ) / boxScale :=
            div_le_div_of_nonneg_right hf hS.le
        _ = ((term : ℝ) / boxScale) * x / (j + 1) := by
            rw [hx]; push_cast; field_simp
        _ ≤ (x ^ j / (j.factorial : ℝ)) * x / (j + 1) := by gcongr
        _ = x ^ (j + 1) / ((j + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; field_simp; ring
    refine (ih _ _ (j + 1) (by omega) ht').trans ?_
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < expN)]
    push_cast
    rw [add_div]
    linarith

/-- Invariant of `taylorHi`. -/
theorem taylorHi_ge (y : ℕ) (x : ℝ) (hx : x = (y : ℝ) / boxScale) :
    ∀ (r term acc j : ℕ), j + r = expN → x ^ j / (j.factorial : ℝ) ≤ (term : ℝ) / boxScale →
      (acc : ℝ) / boxScale + ∑ i ∈ Finset.Ico j expN, x ^ i / (i.factorial : ℝ) +
          2 * (x ^ expN / (expN.factorial : ℝ)) ≤
        ((taylorHi y r term acc : ℕ) : ℝ) / boxScale := by
  have hS := boxScale_posR
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  intro r
  induction r with
  | zero =>
    intro term acc j hj ht
    simp only [taylorHi]
    have hj' : j = expN := by omega
    subst hj'
    rw [Finset.Ico_self, Finset.sum_empty, add_zero]
    push_cast
    rw [add_div, mul_div_assoc]
    linarith
  | succ r ih =>
    intro term acc j hj ht
    simp only [taylorHi]
    have hdiv : expN - r = j + 1 := by omega
    rw [hdiv]
    have hpos : 0 < boxScale * (j + 1) := by unfold boxScale; positivity
    have ht' : x ^ (j + 1) / ((j + 1).factorial : ℝ) ≤
        (((term * y + boxScale * (j + 1) - 1) / (boxScale * (j + 1)) : ℕ) : ℝ) / boxScale := by
      have hc : ((term * y : ℕ) : ℝ) / ((boxScale * (j + 1) : ℕ) : ℝ) ≤
          (((term * y + boxScale * (j + 1) - 1) / (boxScale * (j + 1)) : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hpos)]
        have := Nat.lt_div_mul_add (a := term * y + boxScale * (j + 1) - 1) hpos
        have h3 : term * y ≤ (term * y + boxScale * (j + 1) - 1) / (boxScale * (j + 1)) *
            (boxScale * (j + 1)) := by omega
        exact_mod_cast h3
      calc x ^ (j + 1) / ((j + 1).factorial : ℝ) = (x ^ j / (j.factorial : ℝ)) * x / (j + 1) := by
            rw [Nat.factorial_succ]; push_cast; field_simp; ring
        _ ≤ ((term : ℝ) / boxScale) * x / (j + 1) := by gcongr
        _ = ((term * y : ℕ) : ℝ) / ((boxScale * (j + 1) : ℕ) : ℝ) / boxScale := by
            rw [hx]; push_cast; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right hc hS.le
    refine le_trans ?_ (ih _ _ (j + 1) (by omega) ht')
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < expN)]
    push_cast
    rw [add_div]
    linarith

theorem sqLo_le : ∀ (k x : ℕ) (t : ℝ), (x : ℝ) / boxScale ≤ Real.exp t →
    ((sqLo x k : ℕ) : ℝ) / boxScale ≤ Real.exp (2 ^ k * t) := by
  have hS := boxScale_posR
  intro k
  induction k with
  | zero => intro x t h; simpa [sqLo] using h
  | succ k ih =>
    intro x t h
    simp only [sqLo]
    have h2 : ((x * x / boxScale : ℕ) : ℝ) / boxScale ≤ Real.exp (2 * t) := by
      have hf := floor_div_le' (x * x) boxScale (by unfold boxScale; positivity)
      have hx0 : (0 : ℝ) ≤ (x : ℝ) / boxScale := by positivity
      calc ((x * x / boxScale : ℕ) : ℝ) / boxScale ≤ ((x * x : ℕ) : ℝ) / boxScale / boxScale :=
            div_le_div_of_nonneg_right hf hS.le
        _ = ((x : ℝ) / boxScale) ^ 2 := by push_cast; field_simp
        _ ≤ (Real.exp t) ^ 2 := by gcongr
        _ = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; norm_num
    have := ih _ _ h2
    rw [pow_succ, mul_assoc]
    exact this

theorem sqHi_ge : ∀ (k x : ℕ) (t : ℝ), Real.exp t ≤ (x : ℝ) / boxScale →
    Real.exp (2 ^ k * t) ≤ ((sqHi x k : ℕ) : ℝ) / boxScale := by
  have hS := boxScale_posR
  intro k
  induction k with
  | zero => intro x t h; simpa [sqHi] using h
  | succ k ih =>
    intro x t h
    simp only [sqHi]
    have h2 : Real.exp (2 * t) ≤ ((x * x / boxScale + 1 : ℕ) : ℝ) / boxScale := by
      have hc := le_ceil_div' (x * x) boxScale (by unfold boxScale; positivity)
      calc Real.exp (2 * t) = (Real.exp t) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ ((x : ℝ) / boxScale) ^ 2 := by gcongr
        _ = ((x * x : ℕ) : ℝ) / boxScale / boxScale := by push_cast; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right hc hS.le
    have := ih _ _ h2
    rw [pow_succ, mul_assoc]
    exact this

/-- Soundness of the exponential enclosure on `0 ≤ x ≤ 2^expK` (Taylor with remainder after
halving, monotone squaring). -/
theorem exp_encloses (a : Box) (ok : (a.valid && decide (a.high ≤ boxScale * 2 ^ expK)) = true) :
    ((expLoN a.low : ℕ) : ℝ) / boxScale ≤ Real.exp a.val ∧
      Real.exp a.val ≤ ((expHiN a.high : ℕ) : ℝ) / boxScale := by
  obtain ⟨av, hhi⟩ := Bool.and_eq_true_iff.mp ok
  have hhi' := of_decide_eq_true hhi
  obtain ⟨al, ah⟩ := a.encloses av
  have hS := boxScale_posR
  have hK : (0 : ℕ) < 2 ^ expK := by positivity
  have hKR : (0 : ℝ) < 2 ^ expK := by positivity
  constructor
  · -- lower bound
    set y := a.low / 2 ^ expK with hy
    set x : ℝ := (y : ℝ) / boxScale with hx
    have hx0 : 0 ≤ x := by positivity
    have hT := taylorLo_le y x hx expN boxScale 0 0 (by omega) (by simp [hS.ne'])
    simp only [Nat.cast_zero, zero_div, zero_add] at hT
    have hT2 : ((taylorLo y expN boxScale 0 : ℕ) : ℝ) / boxScale ≤ Real.exp x := by
      refine hT.trans ?_
      have := Real.sum_le_exp_of_nonneg hx0 expN
      rw [Finset.range_eq_Ico] at this
      exact this
    have hsq := sqLo_le expK _ x hT2
    unfold expLoN
    refine hsq.trans (Real.exp_le_exp.2 ?_)
    have hyK : ((y * 2 ^ expK : ℕ) : ℝ) ≤ a.low := by exact_mod_cast Nat.div_mul_le_self a.low (2 ^ expK)
    calc (2 : ℝ) ^ expK * x = ((y * 2 ^ expK : ℕ) : ℝ) / boxScale := by
          rw [hx]; push_cast; ring
      _ ≤ (a.low : ℝ) / boxScale := div_le_div_of_nonneg_right hyK hS.le
      _ ≤ a.val := al
  · -- upper bound
    obtain ⟨y, hy⟩ : ∃ y, y = (a.high + 2 ^ expK - 1) / 2 ^ expK := ⟨_, rfl⟩
    set x : ℝ := (y : ℝ) / boxScale with hx
    have hx0 : 0 ≤ x := by positivity
    have hyK : a.high ≤ y * 2 ^ expK := by
      have h1 := Nat.lt_div_mul_add (a := a.high + 2 ^ expK - 1) hK
      rw [← hy] at h1
      generalize 2 ^ expK = c at h1 hK
      generalize y * c = P at h1
      omega
    have hyS : y ≤ boxScale := by
      have : y < boxScale + 1 := by
        rw [hy, Nat.div_lt_iff_lt_mul hK, add_mul, one_mul]
        generalize 2 ^ expK = c at hhi' hK ⊢
        generalize boxScale * c = P at hhi' ⊢
        omega
      omega
    have hx1 : x ≤ 1 := by
      rw [hx, div_le_one hS]; exact_mod_cast hyS
    have hT := taylorHi_ge y x hx expN boxScale 0 0 (by omega) (by simp [hS.ne'])
    simp only [Nat.cast_zero, zero_div, zero_add] at hT
    have hE := Real.exp_bound' hx0 hx1 (n := expN) (by unfold expN; norm_num)
    have hrem : x ^ expN * (expN + 1) / (expN.factorial * expN) ≤ 2 * (x ^ expN / (expN.factorial : ℝ)) := by
      have hf : (0 : ℝ) < expN.factorial := by exact_mod_cast Nat.factorial_pos _
      have hN : (24 : ℝ) = expN := by unfold expN; norm_num
      rw [← hN]
      have hxN : 0 ≤ x ^ expN := pow_nonneg hx0 _
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    have hT2 : Real.exp x ≤ ((taylorHi y expN boxScale 0 : ℕ) : ℝ) / boxScale := by
      refine hE.trans (le_trans ?_ hT)
      rw [Finset.range_eq_Ico]
      linarith
    have hsq := sqHi_ge expK _ x hT2
    unfold expHiN
    rw [← hy]
    refine le_trans (Real.exp_le_exp.2 ?_) hsq
    have hyK' : (a.high : ℝ) ≤ ((y * 2 ^ expK : ℕ) : ℝ) := by exact_mod_cast hyK
    calc a.val ≤ (a.high : ℝ) / boxScale := ah
      _ ≤ ((y * 2 ^ expK : ℕ) : ℝ) / boxScale := div_le_div_of_nonneg_right hyK' hS.le
      _ = (2 : ℝ) ^ expK * x := by rw [hx]; push_cast; ring

noncomputable section

def bmax (a b : Box) : Box where
  val := max a.val b.val
  nonneg := le_max_of_le_left a.nonneg
  low := max a.low b.low
  high := max a.high b.high
  valid := a.valid && b.valid
  encloses ok := bmax_encloses a b ok

/-- `π` from `Real.pi_gt_d20`, `Real.pi_lt_d20`. -/
def piBox : Box where
  val := Real.pi
  nonneg := Real.pi_pos.le
  low := 314159265358979323846 * boxScale / 10 ^ 20
  high := 314159265358979323847 * boxScale / 10 ^ 20 + 1
  valid := true
  encloses _ := pi_encloses

def expBox (a : Box) : Box where
  val := Real.exp a.val
  nonneg := (Real.exp_pos _).le
  low := expLoN a.low
  high := expHiN a.high
  valid := a.valid && decide (a.high ≤ boxScale * 2 ^ expK)
  encloses ok := exp_encloses a ok

/-- `exp(−x)` as the inverse of `exp(x)`. -/
def expNeg (a : Box) : Box := Box.inv (expBox a)

end

end BoxX

/-! ## Part C. The evaluation data and circuit -/

/-- Data of one evaluation: degree, order `γ`, the printed inputs as numerators over `2^256`, the
witness `ξ = xiNum/2^xiExp` and the claimed bound `X_γ ≤ xNum/2^180`. -/
structure Data where
  dg : Degree
  gamma : ℕ
  bNum : ℕ
  aNum : ℕ
  dNum : ℕ
  eNum : ℕ
  xiNum : ℕ
  xiExp : ℕ
  xNum : ℕ

noncomputable section

namespace Eval
open BoxX
variable (d : Data)

def nat (k : ℕ) : Box := Box.frac k 1
def bB : Box := Box.frac d.bNum (2 ^ 256)
def aB : Box := Box.frac d.aNum (2 ^ 256)
def dB : Box := Box.frac d.dNum (2 ^ 256)
def eB : Box := Box.frac d.eNum (2 ^ 256)
def mW : ℕ := max 1 (d.gamma - 1)
def vLo : ℕ := (isigmaBounds d.dg).1
def vHi : ℕ := (isigmaBounds d.dg).2

def eps : Box := Box.add (Box.mul (nat 2) (dB d)) (Box.mul (dB d) (dB d))
def dD : Box := Box.sub Box.one (Box.mul (nat (mW d)) (eps d))
def w : Box := Box.sqrt (Box.add (bB d) (Box.mul (Box.frac (400 * vHi d ^ 2) (2 ^ 128)) (aB d)))
def eta : Box :=
  bmax (Box.frac 1 (2 ^ 27))
    (Box.mul (Box.mul (Box.mul (nat 2) (Box.frac (2 ^ 64) (vLo d))) (w d))
      (Box.add Box.one (Box.div (Box.mul (nat (mW d)) (Box.add Box.one (eps d))) (dD d))))
def q0 : Box := Box.frac 1 (2 ^ 43)
def z0 : Box :=
  Box.mul (Box.sqrt (Box.mul (nat 2) piBox))
    (Box.sub Box.one (Box.div (Box.mul (nat 2) q0) (Box.sub Box.one q0)))
def vtauB : Box := Box.mul (Box.frac (vLo d) (2 ^ 64)) (Box.sqrt (dD d))
def ell : Box := Box.div (eB d) (Box.sub Box.one (eB d))
def c2 : Box := Box.add Box.one (Box.frac 1 (2 ^ 20))
def c4 : Box := Box.add (nat 3) (Box.frac 1 (2 ^ 17))

end Eval

end

/-! ## Part D0. Values and validity of the Box operations (definitional) -/

namespace BoxL

theorem add_val (a b : Box) : (Box.add a b).val = a.val + b.val := rfl
theorem mul_val (a b : Box) : (Box.mul a b).val = a.val * b.val := rfl
theorem sub_val (a b : Box) : (Box.sub a b).val = max 0 (a.val - b.val) := rfl
theorem sqrt_val (a : Box) : (Box.sqrt a).val = Real.sqrt a.val := rfl
theorem inv_val (a : Box) : (Box.inv a).val = a.val⁻¹ := rfl
theorem div_val (a b : Box) : (Box.div a b).val = a.val * b.val⁻¹ := rfl
theorem frac_val (p q : ℕ) : (Box.frac p q).val = (p : ℝ) / q := rfl
theorem one_val : Box.one.val = 1 := by
  show ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1; norm_num
theorem pi_val : BoxX.piBox.val = Real.pi := rfl
theorem expNeg_val (a : Box) : (BoxX.expNeg a).val = Real.exp (-a.val) := by
  show (Real.exp a.val)⁻¹ = _; rw [Real.exp_neg]

theorem enc (x : Box) (h : x.valid = true) :
    (x.low : ℝ) / boxScale ≤ x.val ∧ x.val ≤ (x.high : ℝ) / boxScale := x.encloses h

theorem lt_one_of_high (x : Box) (h : x.valid = true) (hh : x.high < boxScale) : x.val < 1 := by
  have := (enc x h).2
  have hS := BoxX.boxScale_posR
  have : (x.high : ℝ) / boxScale < 1 := by
    rw [div_lt_one hS]; exact_mod_cast hh
  linarith

theorem one_le_of_low (x : Box) (h : x.valid = true) (hl : boxScale ≤ x.low) : 1 ≤ x.val := by
  have := (enc x h).1
  have hS := BoxX.boxScale_posR
  have : (1 : ℝ) ≤ (x.low : ℝ) / boxScale := by
    rw [le_div_iff₀ hS, one_mul]; exact_mod_cast hl
  linarith

end BoxL

namespace Eval
open BoxL
variable (d : Data)

theorem nat_val (k : ℕ) : (nat k).val = k := by
  show ((k : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = k; norm_num
theorem bB_val : (bB d).val = (d.bNum : ℝ) / 2 ^ 256 := by
  show (d.bNum : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = _; simp only [Nat.cast_pow, Nat.cast_ofNat]
theorem aB_val : (aB d).val = (d.aNum : ℝ) / 2 ^ 256 := by
  show (d.aNum : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = _; simp only [Nat.cast_pow, Nat.cast_ofNat]
theorem dB_val : (dB d).val = (d.dNum : ℝ) / 2 ^ 256 := by
  show (d.dNum : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = _; simp only [Nat.cast_pow, Nat.cast_ofNat]
theorem eB_val : (eB d).val = (d.eNum : ℝ) / 2 ^ 256 := by
  show (d.eNum : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = _; simp only [Nat.cast_pow, Nat.cast_ofNat]

theorem eps_val : (eps d).val = 2 * ((d.dNum : ℝ) / 2 ^ 256) + ((d.dNum : ℝ) / 2 ^ 256) ^ 2 := by
  simp only [eps, add_val, mul_val, nat_val, dB_val]; push_cast; ring

end Eval

namespace BoxL

theorem sub_val_of_le (a b : Box) (h : b.val ≤ a.val) : (Box.sub a b).val = a.val - b.val := by
  rw [sub_val]; exact max_eq_right (by linarith)

end BoxL

namespace Eval
open BoxL
variable (d : Data)

theorem q0_val : q0.val = 1 / 2 ^ 43 := by
  show ((1 : ℕ) : ℝ) / ((2 ^ 43 : ℕ) : ℝ) = _; push_cast; ring

theorem z0_val : z0.val = Math.zStar := by
  have h1 : (Box.sub Box.one q0).val = 1 - 1 / 2 ^ 43 := by
    rw [sub_val_of_le _ _ (by rw [one_val, q0_val]; norm_num), one_val, q0_val]
  have h2 : (Box.sub Box.one (Box.div (Box.mul (nat 2) q0) (Box.sub Box.one q0))).val =
      1 - 2 * (1 / 2 ^ 43) / (1 - 1 / 2 ^ 43) := by
    have hv : (Box.div (Box.mul (nat 2) q0) (Box.sub Box.one q0)).val =
        2 * (1 / 2 ^ 43) / (1 - 1 / 2 ^ 43) := by
      rw [div_val, mul_val, nat_val, h1, q0_val]; push_cast; ring
    rw [sub_val_of_le _ _ (by rw [one_val, hv]; norm_num), one_val, hv]
  show Real.sqrt ((nat 2).val * BoxX.piBox.val) * (Box.sub Box.one
    (Box.div (Box.mul (nat 2) q0) (Box.sub Box.one q0))).val = _
  rw [h2, nat_val, pi_val]
  unfold Math.zStar Math.poissonQ0
  push_cast
  ring

end Eval

/-! ## Part E. The printed inputs as rationals -/

/-- Least multiples of 2^-256 above the printed `b`, `A`, `δ`, `e`
(`transfer.py::pow2_upper`; `b`, `A` equal `b_print`, `A_print` of `checks/expected/direct-tree.json`). -/
def bNumOf : Degree → ℕ
  | .n512 => 160613733262015793845840467561028684607193491255093
  | .n1024 => 2058605178294643260450286212098250876879028350008712
def aNumOf : Degree → ℕ
  | .n512 => 38899161733548859055271286224399938032163634458948558
  | .n1024 => 815571279220193284218049519705127885059331427572430236
def dNumOf : Degree → ℕ
  | .n512 => 12766704899086965566395568696042078446975776637851834585924207
  | .n1024 => 28331092029851789735695311099803644159262932961677077847058089
def eNum : ℕ := 107957099174866237679303216848022470954233145840192916845305397

/-- `2^{-k/100} ≤ a/b` from `b^100 ≤ a^100 2^k` (same statement as `sg_two_rpow_le_of_nat`). -/
theorem two_rpow_le_of_nat (a b k : ℕ) (ha : 0 < a) (hb : 0 < b) (h : b ^ 100 ≤ a ^ 100 * 2 ^ k) :
    (2 : ℝ) ^ (-(k : ℝ) / 100) ≤ (a : ℝ) / b := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by positivity) (by norm_num : (100 : ℕ) ≠ 0),
    Cert.ExpPoly.two_rpow_pow100, div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem bTable_le (dg : Degree) :
    Math.CenterError.bTable (degreeN dg) ≤ (bNumOf dg : ℝ) / 2 ^ 256 := by
  cases dg
  · have h := two_rpow_le_of_nat (bNumOf .n512) (2 ^ 256) 8922 (by decide) (by positivity) (by decide +kernel)
    simp only [Math.CenterError.bTable, degreeN, ↓reduceIte]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  · have h := two_rpow_le_of_nat (bNumOf .n1024) (2 ^ 256) 8554 (by decide) (by positivity) (by decide +kernel)
    simp only [Math.CenterError.bTable, degreeN, ↓reduceIte]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    exact h

theorem aTable_le (dg : Degree) :
    Math.CenterError.aTable (degreeN dg) ≤ (aNumOf dg : ℝ) / 2 ^ 256 := by
  cases dg
  · have h := two_rpow_le_of_nat (aNumOf .n512) (2 ^ 256) 8130 (by decide) (by positivity) (by decide +kernel)
    simp only [Math.CenterError.aTable, degreeN, ↓reduceIte]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  · have h := two_rpow_le_of_nat (aNumOf .n1024) (2 ^ 256) 7691 (by decide) (by positivity) (by decide +kernel)
    simp only [Math.CenterError.aTable, degreeN, ↓reduceIte]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    exact h

theorem sigmaCanonBound_le (dg : Degree) :
    Math.sigmaCanonBound (degreeN dg) ≤ (dNumOf dg : ℝ) / 2 ^ 256 := by
  cases dg
  · have h := two_rpow_le_of_nat (dNumOf .n512) (2 ^ 256) 5301 (by decide) (by positivity) (by decide +kernel)
    simp only [Math.sigmaCanonBound, degreeN, ↓reduceIte]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  · have h := two_rpow_le_of_nat (dNumOf .n1024) (2 ^ 256) 5186 (by decide) (by positivity) (by decide +kernel)
    simp only [Math.sigmaCanonBound, degreeN, ↓reduceIte]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    exact h

/-- The weight allowance `e = 2^-49.93` of the certified Theorem-4 evaluation (the same value as
`Math.CandidateDist.scalarE`); the SamplerZAC signer uses unit weights, which satisfy the weight
hypothesis for every `e ∈ [0, 1)`. -/
noncomputable def scalarE : ℝ := (2 : ℝ) ^ (-(4993 : ℝ) / 100)

theorem scalarE_le : scalarE ≤ (eNum : ℝ) / 2 ^ 256 := by
  have h := two_rpow_le_of_nat eNum (2 ^ 256) 4993 (by decide) (by positivity) (by decide +kernel)
  unfold scalarE
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end FalconQ64.Cert.Budget
