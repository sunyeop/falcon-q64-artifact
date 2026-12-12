/-
Integer polynomials and Chebyshev polynomials for the polynomial-versus-exponential
certificates, and comparisons with printed powers of two.

Everything the kernel evaluates is an integer or a list of integers; no `ℚ` normalisation
(`Nat.gcd`) is needed and every operation is a GMP-accelerated `Nat`/`Int` primitive, so
`decide +kernel` can evaluate the checkers built on these lists.

* Integer polynomials (constant coefficient first): `padd`, `pscale`, `pmul`, `onePlusPow`
  (`(1+t)^i`), their real evaluation `evalR` and its algebra.
* The integer Chebyshev polynomials `T_{k+2} = 2 t T_{k+1} - T_k` (`chebPair`, `cheb`) and
  `|T_k(t)| ≤ 1` on `[-1, 1]` (`cheb_bound`, from `T_k(cos θ) = cos kθ`); with the coefficient
  bound `evalR_abs_le` this gives `|D| ≤ Σ|cheb_k| / 2^chebExp + Σ_i |Res_i| / (2^chebExp Den)`
  for a Chebyshev witness and its exact integer residual `Res`, so the rounding of the witness is
  paid for exactly in `Res`.
* `le_two_rpow_of_nat`: `a/b ≤ 2^{-k/100}` from a natural-number inequality (`decide +kernel`).

The rate-form checker of `Cert.DirectWeight` (the endpoint polynomial of `direct_group.rs`) is
built on these definitions.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

namespace FalconQ64.Cert.ExpPoly

/-! ### Integer polynomials, constant coefficient first -/

/-- Coefficientwise sum. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def pscale (a : ℤ) (p : List ℤ) : List ℤ := p.map (a * ·)

/-- Product. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

/-- `(1 + t)^i`. -/
def onePlusPow : ℕ → List ℤ
  | 0 => [1]
  | i + 1 => pmul [1, 1] (onePlusPow i)

/-- The pair `(T_k, T_{k+1})` of integer Chebyshev polynomials. -/
def chebPair : ℕ → List ℤ × List ℤ
  | 0 => ([1], [0, 1])
  | k + 1 =>
    ((chebPair k).2, padd (pscale 2 (0 :: (chebPair k).2)) (pscale (-1) (chebPair k).1))

def cheb (k : ℕ) : List ℤ := (chebPair k).1

/-- Sum of absolute values of the coefficients. -/
def absSum (p : List ℤ) : ℕ := (p.map Int.natAbs).sum

/-- Real evaluation (Horner). -/
noncomputable def evalR (p : List ℤ) (x : ℝ) : ℝ := p.foldr (fun a acc => (a : ℝ) + x * acc) 0

/-! ### Evaluation lemmas -/

@[simp] theorem evalR_nil (x : ℝ) : evalR [] x = 0 := rfl

@[simp] theorem evalR_cons (a : ℤ) (p : List ℤ) (x : ℝ) :
    evalR (a :: p) x = a + x * evalR p x := rfl

theorem evalR_padd (p q : List ℤ) (x : ℝ) : evalR (padd p q) x = evalR p x + evalR q x := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
    cases q with
    | nil => simp [padd]
    | cons b q => simp only [padd, evalR_cons, ih]; push_cast; ring

theorem evalR_pscale (a : ℤ) (p : List ℤ) (x : ℝ) : evalR (pscale a p) x = a * evalR p x := by
  induction p with
  | nil => simp [pscale]
  | cons b p ih =>
    simp only [pscale, List.map_cons, evalR_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem evalR_pmul (p q : List ℤ) (x : ℝ) : evalR (pmul p q) x = evalR p x * evalR q x := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih =>
    simp only [pmul, evalR_padd, evalR_pscale, evalR_cons, ih, Int.cast_zero]; ring

theorem evalR_onePlusPow (i : ℕ) (t : ℝ) : evalR (onePlusPow i) t = (1 + t) ^ i := by
  induction i with
  | zero => simp [onePlusPow]
  | succ i ih => simp only [onePlusPow, evalR_pmul, ih, evalR_cons, evalR_nil]; push_cast; ring

theorem evalR_append (p q : List ℤ) (x : ℝ) :
    evalR (p ++ q) x = evalR p x + x ^ p.length * evalR q x := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.cons_append, evalR_cons, ih, List.length_cons]; ring

theorem evalR_range_map (f : ℕ → ℤ) (n : ℕ) (x : ℝ) :
    evalR ((List.range n).map f) x = ∑ m ∈ Finset.range n, (f m : ℝ) * x ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, evalR_append, ih, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, evalR_cons, evalR_nil, List.length_map, List.length_range]
    ring

theorem evalR_foldl_padd {α : Type} (f : α → List ℤ) (L : List α) (init : List ℤ) (t : ℝ) :
    evalR (L.foldl (fun acc z => padd acc (f z)) init) t =
      evalR init t + (L.map fun z => evalR (f z) t).sum := by
  induction L generalizing init with
  | nil => simp
  | cons z L ih => simp only [List.foldl_cons, ih, evalR_padd, List.map_cons, List.sum_cons]; ring

/-! ### Chebyshev polynomials are bounded by one on `[-1, 1]` -/

theorem chebPair_cos (k : ℕ) (θ : ℝ) :
    evalR (chebPair k).1 (Real.cos θ) = Real.cos (k * θ) ∧
      evalR (chebPair k).2 (Real.cos θ) = Real.cos ((k + 1) * θ) := by
  induction k with
  | zero => simp [chebPair]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [chebPair]
    refine ⟨by rw [h2]; push_cast; ring_nf, ?_⟩
    rw [evalR_padd, evalR_pscale, evalR_pscale, evalR_cons, h1, h2]
    have e1 : ((k + 1 : ℕ) + 1 : ℝ) * θ = ((k : ℝ) + 1) * θ + θ := by push_cast; ring
    have e2 : (k : ℝ) * θ = ((k : ℝ) + 1) * θ - θ := by ring
    rw [e1, e2, Real.cos_add, Real.cos_sub]
    push_cast; ring

theorem cheb_bound (k : ℕ) (t : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) : |evalR (cheb k) t| ≤ 1 := by
  have := (chebPair_cos k (Real.arccos t)).1
  rw [Real.cos_arccos h1 h2] at this
  rw [cheb, this]
  exact Real.abs_cos_le_one _

/-! ### Coefficient bounds -/

theorem natAbs_cast (a : ℤ) : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem absSum_cons (a : ℤ) (p : List ℤ) : absSum (a :: p) = a.natAbs + absSum p := by
  simp [absSum]

theorem evalR_abs_le (p : List ℤ) (t : ℝ) (ht : |t| ≤ 1) : |evalR p t| ≤ (absSum p : ℝ) := by
  induction p with
  | nil => simp [absSum]
  | cons a p ih =>
    rw [evalR_cons, absSum_cons, Nat.cast_add, natAbs_cast]
    calc |(a : ℝ) + t * evalR p t| ≤ |(a : ℝ)| + |t| * |evalR p t| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(a : ℝ)| + 1 * (absSum p : ℝ) := by
          gcongr
      _ = _ := by ring

theorem sum_abs_le {α : Type} (L : List α) (f : α → ℝ) :
    |(L.map f).sum| ≤ (L.map fun z => |f z|).sum := by
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (by linarith)

theorem sum_zipIdx_abs (l : List ℤ) (k : ℕ) :
    ((l.zipIdx k).map fun z => |(z.1 : ℝ)|).sum = (absSum l : ℝ) := by
  induction l generalizing k with
  | nil => simp [absSum]
  | cons a l ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, absSum_cons, Nat.cast_add, natAbs_cast]

/-- Rescaling a power sum: the substitution `x = u / 2^s` with a common denominator `2^{sN}`. -/
theorem sum_zipIdx_scaled (p : List ℤ) (k N s : ℕ) (u : ℝ) (hk : k + p.length ≤ N + 1) :
    ((p.zipIdx k).map fun z => (z.1 : ℝ) * u ^ z.2 * (2 : ℝ) ^ (s * (N - z.2))).sum =
      (2 : ℝ) ^ (s * N) * ((u / 2 ^ s) ^ k * evalR p (u / 2 ^ s)) := by
  induction p generalizing k with
  | nil => simp
  | cons a p ih =>
    simp only [List.length_cons] at hk
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (k + 1) (by omega), evalR_cons]
    have hsplit : s * N = s * (N - k) + s * k := by rw [← Nat.mul_add]; congr 1; omega
    have h2 : (0 : ℝ) < 2 ^ s := by positivity
    have hhead : (a : ℝ) * u ^ k * (2 : ℝ) ^ (s * (N - k)) =
        (2 : ℝ) ^ (s * N) * ((u / 2 ^ s) ^ k * a) := by
      rw [hsplit, pow_add, div_pow, ← pow_mul]
      field_simp
    rw [hhead]
    ring

/-! ### Comparison with printed powers of two -/

theorem two_rpow_pow100 (k : ℕ) : ((2 : ℝ) ^ (-(k : ℝ) / 100)) ^ (100 : ℕ) = ((2 : ℝ) ^ k)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show -(k : ℝ) / 100 * ((100 : ℕ) : ℝ) = -(k : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-- `q ≤ 2^{-k/100}` from `q^100 ≤ 2^{-k}` (rational arithmetic only). -/
theorem le_two_rpow (q : ℝ) (k : ℕ) (hq : 0 ≤ q) (h : q ^ 100 ≤ ((2 : ℝ) ^ k)⁻¹) :
    q ≤ (2 : ℝ) ^ (-(k : ℝ) / 100) := by
  rw [← pow_le_pow_iff_left₀ hq (Real.rpow_nonneg (by norm_num) _) (by norm_num : (100 : ℕ) ≠ 0),
    two_rpow_pow100]
  exact h

/-- `a/b ≤ 2^{-k/100}` from the natural-number inequality `a^100 2^k ≤ b^100`
(checked by `decide +kernel`). -/
theorem le_two_rpow_of_nat (a b k : ℕ) (hb : 0 < b) (h : a ^ 100 * 2 ^ k ≤ b ^ 100) :
    (a : ℝ) / b ≤ (2 : ℝ) ^ (-(k : ℝ) / 100) := by
  apply le_two_rpow _ k (by positivity)
  rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

end FalconQ64.Cert.ExpPoly
