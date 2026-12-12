/-
Center error, part 3: the kernel-checked certificate for the concrete `b`, `A`, `J` of
Theorem `thm:online-majorant` (Table `tab:online-majorant`).

Paper: `online.tex`
* eq. `eq:on-primitive`: `s_L = τ`, `s_R(T) = ω_m T + 2τ`, `p_m = τ(1 + 1_{m>4} ℓ_m)`,
  `m_m(U_R) = ω_m U_R + τ` (m = 4) or `+ 2τ` (m ≥ 8), `τ = u/√2`, `u = 2^-64`;
* gains: `g_m = r_- √(q U_{m/2}) / (σ̂(1−√M))`, `𝓡_m = (1+√M) r_+ σ̂ √(U_{m/2}/q)`;
* leaf: `b_U = σ_+ hyp(x₁,x₂)` (pair `(0, √2 σ_+)`), `b_V = τ`, `b_ρ = g₂ b_V`;
* eq. `eq:on-rec`: the parent affine bounds `𝓥_v`, `ρ_v`, `𝓤_v`, with
  `[F,G] = hyp(a,c)T + hyp(b,d)`, `O = T + s_R`, `U_o`, `V_o`, `P = ℓ_m U_o + p_m`,
  `K = T + [s_R, s_L + P]`, `X = s_L + ℓ_m(s_R + V_o) + p_m`;
* eq. `eq:on-top`: `d₀ = √2 e₀`, `L₀ = √(c_* U_{n/2}/q) + d₀`, `χ₁`, `χ₂`, `T_L`, `ρ_*`;
* eq. `eq:on-circuit`: `√M E_all + (1+√M) ρ_*`;
* `ℓ_m = √(1 − 4/(2 + (m/2)(S_*/q − 1))²) + E_*`, `U_h = t_h + √(t_h² − 1)`,
  `2t_h = h(s − 1/s) + 2/s`, `σ_+ = 1.821` (Theorem `thm:admission` `sigma_range`; the generator uses the sharper
  `σ̂ √S_*/q · r_+²` = 1.7493 / 1.7772, which changes b, A only by a relative 2e-5);
* `sec:quadratic-proof` and Table `tab:online-majorant` (`center_error.tex`), with the printed
  values loosened (circuit value × 2^0.2, rounded looser):
  `b ≤ 2^-89.22 / 2^-85.54`, `A ≤ 2^-81.30 / 2^-76.91` (n = 512 / 1024, both layouts).
  Stored standard-deviation bound `σ_+ = 1.821` (Theorem `thm:admission`).
Python: `checks/kernels/transfer.py::centers` (non-word-check branch). The real circuit `total`
below is a line-by-line transcription of that generator (equal to all printed digits, both degrees
and layouts).

Deviation from the paper: the generator, and this circuit, multiply
the final pair by `r_+ r_-` (the conversion between the two standard-deviation normalizations); eq.
`on-circuit` does not show this factor (it only makes the bound larger).

Certificate parameters `certParams n`: rationals at or above the Lean constants available to
Theorem `thm:online-majorant` (`rootErrBound` 2^-38.76 / 2^-36.09, the internal multiplier bound 2^-52.06 / 2^-50.89,
`sigmaCanonBound` 2^-53.03 / 2^-51.87, `ρ_w ≥ (1+δ)/(1−scaleTol) − 1`, `n512_JBound` /
`n1024_JBound`, `J_inner ≤ 2^-100 / 2^-97` (Math/Sensitivity.lean obligation), the per-degree
rotation errors `ω_m` of the signing sine table (obligation `RotationClose`, witnesses `⌈2^80 ω_m⌉/2^80`
of `checks/kernels/distribution_bounds.py::twiddles`), `√c_* ≤ sqrtC` (obligation
`sqrtC_bound`), the isigma scale words of `Spec.Tree.isigmaScale`).

Box arithmetic (`boxScale`, `Box`, `frac`, `add`, `mul`, `sub`, `sqrt`, `inv`, `div`, `hyp`,
`upper`) is in Part C.

The rotation witnesses are bounded by `omegaList_le_tau` and certified by `rotCheck` /
`rotCheck_sound`; the `sqrtC` data are loosened by a relative 2^-16.
-/
import FalconQ64.Spec.ErrorCircuit
import FalconQ64.Spec.KeyDomain
import FalconQ64.Cert.ExpPoly
import FalconQ64.Cert.Twiddle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FalconQ64.Cert.Online

open FalconQ64.Spec.ErrorCircuit

/-! ## Part A. The real circuit (transcription of `transfer.py::centers`) -/

/-- `u = 2^-64`. -/
noncomputable def uR : ℝ := 1 / 2 ^ 64

/-- `τ = u/√2`. -/
noncomputable def tauR : ℝ := uR / Real.sqrt 2

/-- `s = S_*/q`. -/
noncomputable def sR : ℝ := 16823 / 12289

/-- An affine bound `slope · T + base` (Python `Affine`), `base` an expression pair. -/
structure Aff where
  slope : ℝ
  base : Pair

namespace Aff

def fixed (b : Pair) : Aff := ⟨0, b⟩

def add (f g : Aff) : Aff := ⟨f.slope + g.slope, Pair.add f.base g.base⟩

def scale (k : ℝ) (f : Aff) : Aff := ⟨k * f.slope, Pair.scale k f.base⟩

/-- `[F, G] = hyp(a, c) T + hyp(b, d)`. -/
noncomputable def bracket (f g : Aff) : Aff :=
  ⟨Real.sqrt (f.slope ^ 2 + g.slope ^ 2), Pair.hyp f.base g.base⟩

/-- Evaluate the affine bound `f` at an input norm given by the affine bound `inp`. -/
def compose (f inp : Aff) : Aff := add (scale f.slope inp) (fixed f.base)

end Aff

/-- `U_{m/2}`: `t = ((m/2)(s − 1/s) + 2/s)/2`, `U = t + √(t² − 1)`. -/
noncomputable def topU (m : ℕ) : ℝ :=
  let t := (((m / 2 : ℕ) : ℝ) * (sR - 1 / sR) + 2 / sR) / 2
  t + Real.sqrt (t ^ 2 - 1)

/-- Inputs of the circuit. -/
structure Params where
  /-- `log₂ n` (9 or 10). -/
  logn : ℕ
  /-- Root component error `e₀`. -/
  e0 : ℝ
  /-- Bound `E_*` on the complex error of every stored internal multiplier. -/
  eStar : ℝ
  /-- Relative standard-deviation error `δ` (stored against ideal standard deviations). -/
  delta : ℝ
  /-- `ρ_w`: stored standard deviations against exact standard deviations at the rounded scale. -/
  rhoW : ℝ
  /-- `J_root`. -/
  jRoot : ℝ
  /-- `J_inner = (√J_input + √J_quot + √J_proj)²`. -/
  jInner : ℝ
  /-- Isigma scale word `w_s` (`σ̂_sig = 2^64/w_s`). -/
  ws : ℝ
  /-- Upper bound on `√c_* = √2 · 127 / sin(π/(2n))`. -/
  sqrtC : ℝ
  /-- Bound `σ_+` on every stored standard deviation `2^64/V` (Theorem `thm:admission`'s `1.821`). -/
  sigmaPlus : ℝ
  /-- Rotation error `ω_m` at degree `m = 2^lm`, indexed by `lm`. -/
  omega : ℕ → ℝ

namespace Params

variable (P : Params)

noncomputable def rp : ℝ := 1 + P.delta
noncomputable def rm : ℝ := 1 / (1 - P.delta)
/-- `σ̂_sig = 2^64 / w_s`. -/
noncomputable def sig : ℝ := 2 ^ 64 / P.ws
/-- `σ_+`: bound on the stored standard deviations (Theorem `thm:admission`: `1.821`). -/
noncomputable def sigma : ℝ := P.sigmaPlus
/-- eq. `eq:on-close`: `J = (1+ρ_w)^4 (J_root + J_inner)`. -/
noncomputable def J : ℝ := (1 + P.rhoW) ^ 4 * (P.jRoot + P.jInner)
/-- `√M = √J/(1 − √J)`. -/
noncomputable def k : ℝ := Real.sqrt P.J / (1 - Real.sqrt P.J)
/-- `g_m = r_- √(q U_{m/2}) / (σ̂ (1 − √M))`. -/
noncomputable def gain (m : ℕ) : ℝ := P.rm * Real.sqrt (12289 * topU m) / (P.sig * (1 - P.k))
/-- `𝓡_m = (1+√M) r_+ σ̂ √(U_{m/2}/q)`. -/
noncomputable def retGain (m : ℕ) : ℝ := (1 + P.k) * P.rp * P.sig * Real.sqrt (topU m / 12289)
/-- `ℓ_m = √(1 − 4/(2 + (m/2)(s − 1))²) + E_*`. -/
noncomputable def ell (m : ℕ) : ℝ :=
  Real.sqrt (1 - 4 / (2 + ((m / 2 : ℕ) : ℝ) * (sR - 1)) ^ 2) + P.eStar

end Params

/-- The three affine bounds of a subtree: return norm `𝓤`, return error `𝓥`, center error `ρ`. -/
structure State where
  ret : Aff
  err : Aff
  center : Aff

/-- Degree-two leaf: `b_U` pair `(0, √2 σ_+)`, `b_V = τ`, `b_ρ = g₂ b_V`, slopes zero. -/
noncomputable def leafState (P : Params) : State :=
  { ret := Aff.fixed (0, Real.sqrt 2 * P.sigma)
    err := Aff.fixed (tauR, 0)
    center := Aff.scale (P.gain 2) (Aff.fixed (tauR, 0)) }

/-- eq. `eq:on-rec`: the bounds at degree `m = 2^lm` from the child bounds `st` (degree `m/2`). -/
noncomputable def levelStep (P : Params) (lm : ℕ) (st : State) : State :=
  let m := 2 ^ lm
  let rot := P.omega lm
  let T : Aff := ⟨1, (0, 0)⟩
  let sl := Aff.fixed (tauR, 0)
  let sr : Aff := ⟨rot, (2 * tauR, 0)⟩
  let l := P.ell m
  let pm := Aff.fixed (if m = 4 then tauR else tauR * (1 + l), 0)
  let odd := Aff.add T sr
  let uo := Aff.compose st.ret odd
  let vo := Aff.compose st.err odd
  let product := Aff.add (Aff.scale l uo) pm
  let K := Aff.add T (Aff.bracket sr (Aff.add sl product))
  let X := Aff.add (Aff.add sl (Aff.scale l (Aff.add sr vo))) pm
  let merge := Aff.add (Aff.scale rot uo) (Aff.fixed (if m = 4 then tauR else 2 * tauR, 0))
  let err := Aff.add (Aff.add (Aff.add (Aff.bracket sl sr) (Aff.scale st.err.slope K))
    (Aff.fixed (Pair.hyp st.err.base st.err.base))) merge
  let center := Aff.add (Aff.add (Aff.scale st.center.slope K)
    (Aff.fixed (Pair.hyp st.center.base st.center.base))) (Aff.scale (P.gain (m / 2)) (Aff.bracket sr X))
  let ret := Aff.add (Aff.scale (P.retGain m) (Aff.add (Aff.fixed (Pair.energy m)) center)) err
  { ret := ret, err := err, center := center }

/-- Bounds of a subtree of degree `2^lm` (`lm ≥ 1`). -/
noncomputable def subtree (P : Params) : ℕ → State
  | 0 => leafState P
  | 1 => leafState P
  | lm + 2 => levelStep P (lm + 2) (subtree P (lm + 1))

/-- eq. `eq:on-top` and eq. `eq:on-circuit`: the final pair of the normalized displacement. -/
noncomputable def total (P : Params) : Pair :=
  let n := 2 ^ P.logn
  let st := subtree P P.logn
  let c := P.sqrtC
  let d0 := Real.sqrt 2 * P.e0
  let L0 := c * Real.sqrt (topU n / 12289) + d0
  let chi1 := (1 + P.k) * P.rp * P.sig * c / 12289
  let chi2 := P.rm * c / (P.sig * (1 - P.k))
  let TL := Pair.add (Pair.add (Pair.add (Pair.scale chi1 (Pair.add (Pair.energy n) st.center.base))
      (Pair.scale d0 (Pair.add st.ret.base st.err.base))) (Pair.scale L0 st.err.base)) (2 * uR, 0)
  let left := Pair.add (Pair.scale st.center.slope TL) st.center.base
  let rootErr := Pair.add (Pair.scale (chi2 + d0 * P.gain n) st.err.base) (2 * uR * P.gain n, 0)
  let rounding := Pair.hyp st.center.base (Pair.add left rootErr)
  Pair.scale (P.rp * P.rm)
    (Pair.add (Pair.scale P.k (Pair.energy (2 * n))) (Pair.scale (1 + P.k) rounding))

/-- Intercept `b = (p₀+p₁)p₀`. -/
noncomputable def onlineB (P : Params) : ℝ := Pair.intercept (total P)

/-- Trace `A = (p₀+p₁)p₁`. -/
noncomputable def onlineA (P : Params) : ℝ := Pair.trace (total P)

/-! ## Part B. Concrete parameters -/

/-- Rational parameters, each a fraction `(num, den)` of naturals. -/
structure RatParams where
  logn : ℕ
  e0 : ℕ × ℕ
  eStar : ℕ × ℕ
  delta : ℕ × ℕ
  rhoW : ℕ × ℕ
  jRoot : ℕ × ℕ
  jInner : ℕ × ℕ
  ws : ℕ × ℕ
  sqrtC : ℕ × ℕ
  sigmaPlus : ℕ × ℕ
  /-- `ω_{2^lm}` at position `lm − 2`. -/
  omega : List (ℕ × ℕ)

/-- Real value of a fraction. -/
noncomputable def fr (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) / p.2

noncomputable def RatParams.toParams (R : RatParams) : Params where
  logn := R.logn
  e0 := fr R.e0
  eStar := fr R.eStar
  delta := fr R.delta
  rhoW := fr R.rhoW
  jRoot := fr R.jRoot
  jInner := fr R.jInner
  ws := fr R.ws
  sqrtC := fr R.sqrtC
  sigmaPlus := fr R.sigmaPlus
  omega := fun lm => fr (R.omega.getD (lm - 2) (0, 1))

/-- `ω_m` witnesses on the `2^-80` grid (`⌈2^80 ω_m⌉`, `ω_m` the largest pair error of
`distribution_bounds.py::twiddles` on `signing/sin.bin`), m = 4 … 1024. -/
def omegaList : List (ℕ × ℕ) :=
  [(32399, 1208925819614629174706176),
   (41808, 1208925819614629174706176),
   (28164, 1208925819614629174706176),
   (23073, 1208925819614629174706176),
   (34768, 1208925819614629174706176),
   (36914, 1208925819614629174706176),
   (39546, 1208925819614629174706176),
   (42103, 1208925819614629174706176),
   (43827, 1208925819614629174706176)]

/-- The certificate parameters (both layouts use the same values). -/
def certParams : ℕ → RatParams
  | 512 =>
    { logn := 9
      e0 := (170198979518122351, 79228162514264337593543950336)
      eStar := (17111126791899, 79228162514264337593543950336)
      delta := (4367666984761, 39614081257132168796771975168)
      rhoW := (66815817, 604462909807314587353088)
      jRoot := (1814300000, 10000000000000000000000000000000000000)
      jInner := (1, 633825300114114700748351602688)
      ws := (111301560193809557, 1)
      sqrtC := (32184438869578407, 549755813888)
      sigmaPlus := (1821, 1000)
      omega := omegaList.take 8 }
  | _ =>
    { logn := 10
      e0 := (1083195981636179815, 79228162514264337593543950336)
      eStar := (19118041882512, 39614081257132168796771975168)
      delta := (4846229950449, 19807040628566084398385987584)
      rhoW := (297374007, 1208925819614629174706176)
      jRoot := (94141000, 50000000000000000000000000000000000)
      jInner := (1, 79228162514264337593543950336)
      ws := (109548670169493017, 1)
      sqrtC := (128737604012126519, 1099511627776)
      sigmaPlus := (1821, 1000)
      omega := omegaList }

/-! ### Obligations behind the parameters -/

/-- Error of sine word `j` of the signing table (`signing/fixed.rs::sine`, `sin.bin`, 512 words):
`|w_j/2^64 − sin(π · rev₉(j)/1024)|` (as `distribution_bounds.py::twiddles`). -/
noncomputable def sinErr (w : ℕ → ℕ) (j : ℕ) : ℝ :=
  |(w j : ℝ) / 2 ^ 64 - Real.sin (Real.pi * (FalconQ64.Spec.KeyDomain.bitRev 9 j : ℝ) / 1024)|

/-- Sine-word pairs (sine, cosine) used by a rotation at degree `2^lm`
(`twiddles`: `(1,1)` at degree 4, else `(h−1−i, q+i)`, `i < m/8`, `h = m/2`, `q = m/4`). -/
def rotPairs (lm : ℕ) : List (ℕ × ℕ) :=
  if lm = 2 then [(1, 1)]
  else (List.range (2 ^ lm / 8)).map fun i => (2 ^ lm / 2 - 1 - i, 2 ^ lm / 4 + i)

/-- eq. `eq:on-primitive`: `ω_m` bounds the Euclidean error of every stored sine–cosine pair used at
degree `m` (`online.tex`). The table `w` is the signer's `SIN`. -/
def RotationClose (w : ℕ → ℕ) : Prop :=
  ∀ lm, 2 ≤ lm → lm ≤ 10 → ∀ p ∈ rotPairs lm,
    Real.sqrt (sinErr w p.1 ^ 2 + sinErr w p.2 ^ 2) ≤ fr (omegaList.getD (lm - 2) (0, 1))

/-- Every rotation witness is at most `τ = u/√2` (`online.tex`, `ω_m ≤ τ`). -/
theorem le_tau_of {x : ℝ} (hx : 0 ≤ x) (h : 2 * x ^ 2 ≤ uR ^ 2) : x ≤ tauR := by
  unfold tauR
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [le_div_iff₀ h2]
  have hu : 0 ≤ uR := by unfold uR; positivity
  have : x * Real.sqrt 2 = Real.sqrt (2 * x ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hx]; ring
  rw [this, ← Real.sqrt_sq hu]
  exact Real.sqrt_le_sqrt h

theorem omegaList_le_tau (lm : ℕ) (h1 : 2 ≤ lm) (h2 : lm ≤ 10) :
    fr (omegaList.getD (lm - 2) (0, 1)) ≤ tauR := by
  apply le_tau_of
  · unfold fr; positivity
  · interval_cases lm <;> norm_num [omegaList, fr, uR]

/-! ### Certificate of a sine table -/

/-- `bitRev b j < 2^b`. -/
theorem bitRev_lt (b j : ℕ) : FalconQ64.Spec.KeyDomain.bitRev b j < 2 ^ b := by
  induction b generalizing j with
  | zero => simp [FalconQ64.Spec.KeyDomain.bitRev]
  | succ b ih =>
    simp only [FalconQ64.Spec.KeyDomain.bitRev]
    have h1 := ih (j / 2)
    have h2 : j % 2 ≤ 1 := by omega
    calc j % 2 * 2 ^ b + FalconQ64.Spec.KeyDomain.bitRev b (j / 2) < 1 * 2 ^ b + 2 ^ b := by
          have := Nat.mul_le_mul_right (2 ^ b) h2; omega
      _ = 2 ^ (b + 1) := by ring

/-- Upper bound on `2^144 · sinErr w j` from the quarter-wave sine witness of `Cert/Twiddle.lean`
(integer). -/
def errHi (w : ℕ → ℕ) (j : ℕ) : ℕ :=
  max (Int.natAbs ((w j : ℤ) * 2 ^ 80 - (Cert.Twiddle.sineLo (FalconQ64.Spec.KeyDomain.bitRev 9 j) : ℤ)))
    (Int.natAbs ((w j : ℤ) * 2 ^ 80 - (Cert.Twiddle.sineHi (FalconQ64.Spec.KeyDomain.bitRev 9 j) : ℤ)))

theorem sinErr_le (w : ℕ → ℕ) (j : ℕ) : sinErr w j ≤ (errHi w j : ℝ) / 2 ^ 144 := by
  have hm : FalconQ64.Spec.KeyDomain.bitRev 9 j ≤ 512 := by
    have := bitRev_lt 9 j; omega
  obtain ⟨lo, hi⟩ := Cert.Twiddle.sine_enclosure _ hm
  set X := 2 ^ 144 * Real.sin (Real.pi * ((FalconQ64.Spec.KeyDomain.bitRev 9 j : ℕ) : ℝ) / 1024)
  have hW : ((w j : ℤ) * 2 ^ 80 : ℤ) = ((w j : ℝ) * 2 ^ 80 : ℝ) := by push_cast; ring
  unfold sinErr errHi
  rw [le_div_iff₀ (by positivity)]
  have e1 : |(w j : ℝ) / 2 ^ 64 - Real.sin (Real.pi * (FalconQ64.Spec.KeyDomain.bitRev 9 j : ℝ) / 1024)| * 2 ^ 144
      = |(w j : ℝ) * 2 ^ 80 - X| := by
    rw [show ∀ A : ℝ, |A| * 2 ^ 144 = |A * 2 ^ 144| from fun A => by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 144)]]
    congr 1; simp only [X]; ring
  rw [e1]
  have nc : ∀ z : ℤ, ((Int.natAbs z : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Nat.cast_max, nc, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  set W := (w j : ℝ) * 2 ^ 80
  set a := ((Cert.Twiddle.sineLo (FalconQ64.Spec.KeyDomain.bitRev 9 j) : ℕ) : ℝ)
  set b := ((Cert.Twiddle.sineHi (FalconQ64.Spec.KeyDomain.bitRev 9 j) : ℕ) : ℝ)
  have hlo : a ≤ X := lo
  have hhi : X ≤ b := hi
  rcases le_total W X with h | h
  · calc |W - X| = X - W := by rw [abs_of_nonpos (by linarith)]; ring
      _ ≤ |W - b| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      _ ≤ max |W - a| |W - b| := le_max_right _ _
  · calc |W - X| = W - X := abs_of_nonneg (by linarith)
      _ ≤ |W - a| := by rw [abs_of_nonneg (by linarith)]; linarith
      _ ≤ max |W - a| |W - b| := le_max_left _ _

/-- The checker of a sine table: for every degree `m = 2^(k+2)` and every pair of `rotPairs`,
`(errHi² + errHi²)·den² ≤ num²·2^288` (i.e. the pair error is at most `num/den = ω_m`). -/
def rotCheck (w : ℕ → ℕ) : Bool :=
  (List.range 9).all fun k => decide (0 < (omegaList.getD k (0, 1)).2) &&
    (rotPairs (k + 2)).all fun p =>
      decide ((errHi w p.1 ^ 2 + errHi w p.2 ^ 2) * (omegaList.getD k (0, 1)).2 ^ 2 ≤
        (omegaList.getD k (0, 1)).1 ^ 2 * 2 ^ 288)

set_option exponentiation.threshold 1000 in
/-- Soundness of the sine-table checker. -/
theorem rotCheck_sound (w : ℕ → ℕ) (h : rotCheck w = true) : RotationClose w := by
  intro lm h1 h2 p hp
  simp only [rotCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hden, hpair⟩ := h (lm - 2) (by omega)
  have hc := hpair p (by rw [show lm - 2 + 2 = lm by omega]; exact hp)
  set q := omegaList.getD (lm - 2) (0, 1)
  have hd : (0 : ℝ) < q.2 := by exact_mod_cast hden
  have ha := sinErr_le w p.1
  have hb := sinErr_le w p.2
  have ha0 : 0 ≤ sinErr w p.1 := abs_nonneg _
  have hb0 : 0 ≤ sinErr w p.2 := abs_nonneg _
  have hq0 : 0 ≤ fr q := by unfold fr; positivity
  rw [Real.sqrt_le_left]
  · calc sinErr w p.1 ^ 2 + sinErr w p.2 ^ 2
        ≤ ((errHi w p.1 : ℝ) / 2 ^ 144) ^ 2 + ((errHi w p.2 : ℝ) / 2 ^ 144) ^ 2 := by
          gcongr
      _ = ((errHi w p.1 : ℝ) ^ 2 + (errHi w p.2 : ℝ) ^ 2) / 2 ^ 288 := by ring
      _ ≤ fr q ^ 2 := by
          unfold fr
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          exact_mod_cast hc
  · exact hq0

/-- `√c_* = √2 · 127 / sin(π/(2n)) ≤ sqrtC` (`online.tex`, `c_* = 2·127² csc²(π/(2n))`). -/
theorem sqrtC_bound (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    Real.sqrt 2 * 127 / Real.sin (Real.pi / (2 * n)) ≤ fr (certParams n).sqrtC := by
  have hpi : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have core : ∀ (N : ℝ), 512 ≤ N → ∀ q : ℝ, 0 ≤ q →
      2 ≤ (q * ((314159265358979323846 / 10 ^ 20) / (2 * N) -
        ((314159265358979323846 / 10 ^ 20) / (2 * N)) ^ 3 / 6) / 127) ^ 2 →
      Real.sqrt 2 * 127 / Real.sin (Real.pi / (2 * N)) ≤ q := by
    intro N hN q hq hqL
    set x0 : ℝ := (314159265358979323846 / 10 ^ 20) / (2 * N)
    have hx0 : 0 < x0 := by positivity
    have hx1 : x0 ≤ 1 / 100 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hxle : x0 ≤ Real.pi / (2 * N) := by
      apply div_le_div_of_nonneg_right hpi.le (by positivity)
    have hpi2 : Real.pi / (2 * N) ≤ Real.pi / 2 := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hs1 : Real.sin x0 ≤ Real.sin (Real.pi / (2 * N)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpi2 hxle
    have hs2 := Real.sin_gt_sub_cube hx0
    set L := x0 - x0 ^ 3 / 6
    have hL : 0 < L := by
      have : x0 ^ 3 / 6 < x0 := by nlinarith [pow_pos hx0 2]
      simp only [L]; linarith
    have hsin : L ≤ Real.sin (Real.pi / (2 * N)) := by linarith
    calc Real.sqrt 2 * 127 / Real.sin (Real.pi / (2 * N)) ≤ Real.sqrt 2 * 127 / L :=
          div_le_div_of_nonneg_left (by positivity) hL hsin
      _ ≤ q := by
          rw [div_le_iff₀ hL]
          have h2 : Real.sqrt 2 ≤ q * L / 127 := by
            rw [Real.sqrt_le_left]
            · exact hqL
            · positivity
          linarith
  rcases hn with rfl | rfl
  · exact core 512 (by norm_num) _ (by unfold fr; positivity) (by norm_num [certParams, fr])
  · exact core 1024 (by norm_num) _ (by unfold fr; positivity) (by norm_num [certParams, fr])

/-! ## Part C. Box arithmetic -/

-- the common scale `2^180` of the directed bounds
def boxScale : Nat := 2 ^ 180
theorem boxScale_pos : 0 < boxScale := by decide

/-- Two directed dyadic bounds and the real expression they enclose.
An unresolved inversion propagates a false certificate flag. -/
structure Box where
  val : ℝ
  nonneg : 0 ≤ val
  low : Nat
  high : Nat
  valid : Bool
  encloses : valid = true → (low : ℝ) / boxScale ≤ val ∧ val ≤ (high : ℝ) / boxScale

namespace Box

noncomputable section

private theorem positive_scale : (0 : ℝ) < boxScale := by exact_mod_cast boxScale_pos

private theorem floor_div (a b : Nat) (pos : 0 < b) : ((a / b : Nat) : ℝ) ≤ (a : ℝ) / b := by
  apply (le_div_iff₀ (by exact_mod_cast pos)).2
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceil_div (a b : Nat) (pos : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : Nat) : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast pos)).2
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a pos).le

def zero : Box := ⟨0, le_rfl, 0, 0, true, by simp⟩

def frac (a b : Nat) : Box where
  val := (a : ℝ) / b
  nonneg := by positivity
  low := a * boxScale / b
  high := if a = 0 then 0 else a * boxScale / b + 1
  valid := true
  encloses _ := by
    by_cases za : a = 0
    · simp [za]
    by_cases zb : b = 0
    · simp [zb, za]
    have p := Nat.pos_of_ne_zero zb
    have lo := floor_div (a * boxScale) b p
    have hi := ceil_div (a * boxScale) b p
    rw [ite_eq_right za]
    constructor
    · apply (div_le_iff₀ positive_scale).2
      rw [div_mul_eq_mul_div, ← Nat.cast_mul]
      exact lo
    · apply (le_div_iff₀ positive_scale).2
      rw [div_mul_eq_mul_div, ← Nat.cast_mul]
      exact hi

def add (a b : Box) : Box where
  val := a.val + b.val
  nonneg := add_nonneg a.nonneg b.nonneg
  low := a.low + b.low
  high := a.high + b.high
  valid := a.valid && b.valid
  encloses ok := by
    obtain ⟨av, bv⟩ := Bool.and_eq_true_iff.mp ok
    rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
    exact ⟨add_le_add (a.encloses av).1 (b.encloses bv).1,
      add_le_add (a.encloses av).2 (b.encloses bv).2⟩

def mul (a b : Box) : Box where
  val := a.val * b.val
  nonneg := mul_nonneg a.nonneg b.nonneg
  low := a.low * b.low / boxScale
  high := if a.high = 0 ∨ b.high = 0 then 0 else a.high * b.high / boxScale + 1
  valid := a.valid && b.valid
  encloses ok := by
    obtain ⟨av, bv⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨al, ah⟩ := a.encloses av
    obtain ⟨bl, bh⟩ := b.encloses bv
    have an : 0 ≤ a.val := (by positivity : 0 ≤ (a.low : ℝ) / boxScale).trans al
    have bn : 0 ≤ b.val := (by positivity : 0 ≤ (b.low : ℝ) / boxScale).trans bl
    have lowProduct := mul_le_mul al bl (by positivity : 0 ≤ (b.low : ℝ) / boxScale) an
    have highProduct := mul_le_mul ah bh bn (an.trans ah)
    rw [div_mul_div_comm, ← Nat.cast_mul, ← div_div] at lowProduct highProduct
    refine ⟨(div_le_div_of_nonneg_right (floor_div _ _ boxScale_pos) positive_scale.le).trans lowProduct, ?_⟩
    split
    · rename_i z
      rcases z with eq | eq
      · simpa [eq] using highProduct
      · simpa [eq] using highProduct
    · exact highProduct.trans (div_le_div_of_nonneg_right (ceil_div _ _ boxScale_pos) positive_scale.le)

def sub (a b : Box) : Box where
  val := max 0 (a.val - b.val)
  nonneg := le_max_left ..
  low := a.low - b.high
  high := a.high - b.low
  valid := a.valid && b.valid
  encloses ok := by
    obtain ⟨av, bv⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨al, ah⟩ := a.encloses av
    obtain ⟨bl, bh⟩ := b.encloses bv
    constructor
    · by_cases cmp : b.high ≤ a.low
      · rw [Nat.cast_sub cmp, sub_div]
        exact (sub_le_sub al bh).trans (le_max_right ..)
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge cmp), Nat.cast_zero, zero_div]
        exact le_max_left ..
    · apply max_le (by positivity)
      by_cases cmp : b.low ≤ a.high
      · rw [Nat.cast_sub cmp, sub_div]
        exact sub_le_sub ah bl
      · have ineq := div_le_div_of_nonneg_right
          (by exact_mod_cast (Nat.le_of_not_ge cmp) : (a.high : ℝ) ≤ b.low) positive_scale.le
        exact (sub_nonpos.mpr (ah.trans (ineq.trans bl))).trans (by positivity)

def sqrt (a : Box) : Box where
  val := Real.sqrt a.val
  nonneg := Real.sqrt_nonneg _
  low := (a.low * boxScale).sqrt
  high := if a.high = 0 then 0 else (a.high * boxScale).sqrt + 1
  valid := a.valid
  encloses ok := by
    obtain ⟨lo, hi⟩ := a.encloses ok
    have realPos : 0 ≤ a.val := (by positivity : 0 ≤ (a.low : ℝ) / boxScale).trans lo
    constructor
    · apply (Real.le_sqrt (by positivity) realPos).2
      rw [div_pow, show (boxScale : ℝ) ^ 2 = (boxScale : ℝ) * boxScale by ring, ← div_div]
      refine (div_le_div_of_nonneg_right ((div_le_iff₀ positive_scale).2 ?_) positive_scale.le).trans lo
      exact_mod_cast Nat.sqrt_le' (a.low * boxScale)
    · by_cases z : a.high = 0
      · have zeroed : a.val = 0 := le_antisymm (by simpa [z] using hi) realPos
        simp [z, zeroed]
      · rw [ite_eq_right z]
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, hi.trans ?_⟩
        rw [div_pow, show (boxScale : ℝ) ^ 2 = (boxScale : ℝ) * boxScale by ring, ← div_div]
        apply div_le_div_of_nonneg_right _ positive_scale.le
        apply (le_div_iff₀ positive_scale).2
        exact_mod_cast (Nat.lt_succ_sqrt' (a.high * boxScale)).le

def inv (a : Box) : Box where
  val := a.val⁻¹
  nonneg := inv_nonneg.mpr a.nonneg
  low := boxScale * boxScale / a.high
  high := if a.high = 0 then 0 else boxScale * boxScale / a.low + 1
  valid := a.valid && decide (a.high = 0 ∨ 0 < a.low)
  encloses ok := by
    obtain ⟨av, usable⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lo, hi⟩ := a.encloses av
    have realN : 0 ≤ a.val := (by positivity : 0 ≤ (a.low : ℝ) / boxScale).trans lo
    have ok := of_decide_eq_true usable
    rcases ok with z | good
    · have no : a.val = 0 := le_antisymm (by simpa [z] using hi) realN
      simp [z, no]
    · have lowerP : (0 : ℝ) < (a.low : ℝ) / boxScale := div_pos (by exact_mod_cast good) positive_scale
      have upperP : 0 < a.high := by
        by_contra! h
        have empty : a.high = 0 := by omega
        rw [empty, Nat.cast_zero, zero_div] at hi
        linarith only [lowerP, lo, hi]
      have lowerInv := one_div_le_one_div_of_le (lowerP.trans_le lo) hi
      have upperInv := one_div_le_one_div_of_le lowerP lo
      rw [one_div_div, one_div] at lowerInv
      rw [one_div_div, one_div] at upperInv
      rw [ite_eq_right upperP.ne']
      constructor
      · exact ((div_le_iff₀ positive_scale).2 (by
          rw [div_mul_eq_mul_div, ← Nat.cast_mul]
          exact floor_div _ _ upperP)).trans lowerInv
      · exact upperInv.trans ((le_div_iff₀ positive_scale).2 (by
          rw [div_mul_eq_mul_div, ← Nat.cast_mul]
          exact ceil_div _ _ good))

def div (a b : Box) : Box := mul a (inv b)

def one : Box := frac 1 1

/-- A fraction parameter as a Box. -/
def ofFr (p : ℕ × ℕ) : Box := frac p.1 p.2

end

end Box

/-! ## Part D. The Box circuit and the checker -/

/-- Pair of Boxes. -/
abbrev BPair := Box × Box

namespace BPair
noncomputable section
def weight (p : BPair) : Box := Box.add p.1 p.2
def scale (c : Box) (p : BPair) : BPair := (Box.mul c p.1, Box.mul c p.2)
def add (p q : BPair) : BPair := (Box.add p.1 q.1, Box.add p.2 q.2)
def hyp (p q : BPair) : BPair :=
  let wp := weight p
  let wq := weight q
  let il := Box.inv (Box.sqrt (Box.add (Box.mul wp wp) (Box.mul wq wq)))
  (Box.mul (Box.add (Box.mul wp p.1) (Box.mul wq q.1)) il,
    Box.mul (Box.add (Box.mul wp p.2) (Box.mul wq q.2)) il)
def energy (k : ℕ) : BPair := (Box.zero, Box.sqrt (Box.frac k 1))
end
end BPair

/-- Affine bound with Box entries. -/
structure BAff where
  slope : Box
  base : BPair

namespace BAff
noncomputable section
def fixed (b : BPair) : BAff := ⟨Box.zero, b⟩
def add (f g : BAff) : BAff := ⟨Box.add f.slope g.slope, BPair.add f.base g.base⟩
def scale (k : Box) (f : BAff) : BAff := ⟨Box.mul k f.slope, BPair.scale k f.base⟩
def bracket (f g : BAff) : BAff :=
  ⟨Box.sqrt (Box.add (Box.mul f.slope f.slope) (Box.mul g.slope g.slope)), BPair.hyp f.base g.base⟩
def compose (f inp : BAff) : BAff := add (scale f.slope inp) (fixed f.base)
end
end BAff

structure BState where
  ret : BAff
  err : BAff
  center : BAff

namespace BoxCircuit
noncomputable section

variable (R : RatParams)

def u : Box := Box.frac 1 (2 ^ 64)
def tau : Box := Box.div u (Box.sqrt (Box.frac 2 1))
def s : Box := Box.frac 16823 12289
def rp : Box := Box.add Box.one (Box.ofFr R.delta)
def rm : Box := Box.inv (Box.sub Box.one (Box.ofFr R.delta))
def sig : Box := Box.div (Box.frac (2 ^ 64) 1) (Box.ofFr R.ws)
def sigma : Box := Box.ofFr R.sigmaPlus
def J : Box :=
  let r1 := Box.add Box.one (Box.ofFr R.rhoW)
  Box.mul (Box.mul (Box.mul r1 r1) (Box.mul r1 r1)) (Box.add (Box.ofFr R.jRoot) (Box.ofFr R.jInner))
def k : Box := Box.div (Box.sqrt (J R)) (Box.sub Box.one (Box.sqrt (J R)))
def top (m : ℕ) : Box :=
  let t := Box.div (Box.add (Box.mul (Box.frac (m / 2) 1) (Box.sub s (Box.inv s))) (Box.div (Box.frac 2 1) s))
    (Box.frac 2 1)
  Box.add t (Box.sqrt (Box.sub (Box.mul t t) Box.one))
def gain (m : ℕ) : Box :=
  Box.div (Box.mul (rm R) (Box.sqrt (Box.mul (Box.frac 12289 1) (top m)))) (Box.mul (sig R) (Box.sub Box.one (k R)))
def retGain (m : ℕ) : Box :=
  Box.mul (Box.mul (Box.mul (Box.add Box.one (k R)) (rp R)) (sig R)) (Box.sqrt (Box.div (top m) (Box.frac 12289 1)))
def ell (m : ℕ) : Box :=
  let d := Box.add (Box.frac 2 1) (Box.mul (Box.frac (m / 2) 1) (Box.sub s Box.one))
  Box.add (Box.sqrt (Box.sub Box.one (Box.div (Box.frac 4 1) (Box.mul d d)))) (Box.ofFr R.eStar)
def omega (lm : ℕ) : Box := Box.ofFr (R.omega.getD (lm - 2) (0, 1))

def leafState : BState :=
  { ret := BAff.fixed (Box.zero, Box.mul (Box.sqrt (Box.frac 2 1)) (sigma R))
    err := BAff.fixed (tau, Box.zero)
    center := BAff.scale (gain R 2) (BAff.fixed (tau, Box.zero)) }

def levelStep (lm : ℕ) (st : BState) : BState :=
  let m := 2 ^ lm
  let rot := omega R lm
  let T : BAff := ⟨Box.one, (Box.zero, Box.zero)⟩
  let sl := BAff.fixed (tau, Box.zero)
  let sr : BAff := ⟨rot, (Box.mul (Box.frac 2 1) tau, Box.zero)⟩
  let l := ell R m
  let pm := BAff.fixed (if m = 4 then tau else Box.mul tau (Box.add Box.one l), Box.zero)
  let odd := BAff.add T sr
  let uo := BAff.compose st.ret odd
  let vo := BAff.compose st.err odd
  let product := BAff.add (BAff.scale l uo) pm
  let K := BAff.add T (BAff.bracket sr (BAff.add sl product))
  let X := BAff.add (BAff.add sl (BAff.scale l (BAff.add sr vo))) pm
  let merge := BAff.add (BAff.scale rot uo)
    (BAff.fixed (if m = 4 then tau else Box.mul (Box.frac 2 1) tau, Box.zero))
  let err := BAff.add (BAff.add (BAff.add (BAff.bracket sl sr) (BAff.scale st.err.slope K))
    (BAff.fixed (BPair.hyp st.err.base st.err.base))) merge
  let center := BAff.add (BAff.add (BAff.scale st.center.slope K)
    (BAff.fixed (BPair.hyp st.center.base st.center.base))) (BAff.scale (gain R (m / 2)) (BAff.bracket sr X))
  let ret := BAff.add (BAff.scale (retGain R m) (BAff.add (BAff.fixed (BPair.energy m)) center)) err
  { ret := ret, err := err, center := center }

def subtree : ℕ → BState
  | 0 => leafState R
  | 1 => leafState R
  | lm + 2 => levelStep R (lm + 2) (subtree (lm + 1))

def total : BPair :=
  let n := 2 ^ R.logn
  let st := subtree R R.logn
  let c := Box.ofFr R.sqrtC
  let d0 := Box.mul (Box.sqrt (Box.frac 2 1)) (Box.ofFr R.e0)
  let L0 := Box.add (Box.mul c (Box.sqrt (Box.div (top n) (Box.frac 12289 1)))) d0
  let chi1 := Box.div (Box.mul (Box.mul (Box.mul (Box.add Box.one (k R)) (rp R)) (sig R)) c) (Box.frac 12289 1)
  let chi2 := Box.div (Box.mul (rm R) c) (Box.mul (sig R) (Box.sub Box.one (k R)))
  let two := Box.frac 2 1
  let TL := BPair.add (BPair.add (BPair.add (BPair.scale chi1 (BPair.add (BPair.energy n) st.center.base))
      (BPair.scale d0 (BPair.add st.ret.base st.err.base))) (BPair.scale L0 st.err.base)) (Box.mul two u, Box.zero)
  let left := BPair.add (BPair.scale st.center.slope TL) st.center.base
  let rootErr := BPair.add (BPair.scale (Box.add chi2 (Box.mul d0 (gain R n))) st.err.base)
    (Box.mul (Box.mul two u) (gain R n), Box.zero)
  let rounding := BPair.hyp st.center.base (BPair.add left rootErr)
  BPair.scale (Box.mul (rp R) (rm R))
    (BPair.add (BPair.scale (k R) (BPair.energy (2 * n))) (BPair.scale (Box.add Box.one (k R)) rounding))

def bBox : Box := Box.mul (BPair.weight (total R)) (total R).1
def aBox : Box := Box.mul (BPair.weight (total R)) (total R).2

end
end BoxCircuit

/-- `box ≤ num/den` by its directed upper bound (and the validity flag; `den > 0`). -/
def boxLe (b : Box) (q : ℕ × ℕ) : Bool :=
  b.valid && decide (0 < q.2) && decide (b.high * q.2 ≤ q.1 * boxScale)

/-- `box ≥ num/den` by its directed lower bound (`den > 0`). -/
def boxGe (b : Box) (q : ℕ × ℕ) : Bool :=
  b.valid && decide (0 < q.2) && decide (q.1 * boxScale ≤ b.low * q.2)

/-- The checker: `b ≤ bHi`, `A ≤ aHi`, `J ≤ jHi < 1`, `σ_+ < 2`, `ℓ_m < 1` at every degree, and the
margins that make the circuit's subtractions exact (`1 − δ ≥ 1/2`, `1 − √J ≥ 1/2`). -/
noncomputable def check (R : RatParams) (bHi aHi jHi : ℕ × ℕ) : Bool :=
  boxLe (BoxCircuit.bBox R) bHi && boxLe (BoxCircuit.aBox R) aHi && boxLe (BoxCircuit.J R) jHi &&
    decide (jHi.1 < jHi.2) && boxLe (BoxCircuit.sigma R) (19999, 10000) &&
    (List.range (R.logn - 1)).all (fun i =>
      boxLe (BoxCircuit.ell R (2 ^ (i + 2))) (999999, 1000000)) &&
    boxGe (Box.sub Box.one (Box.ofFr R.delta)) (1, 2) &&
    boxGe (Box.sub Box.one (Box.sqrt (BoxCircuit.J R))) (1, 2) &&
    decide (R.logn = 9 ∨ R.logn = 10)

/-- Rational targets just below the printed powers, `(⌈2^-k·2^160⌉ − 1)/2^160` for
`k = 89.22, 81.30, 92.14` (n = 512) and `85.54, 76.91, 88.76` (n = 1024); `targets_le` checks
`q^100 ≤ 2^-100k`. Order: `(b, A, J)`. -/
def targets : ℕ → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
  | 512 => ((1013615160095999299357, 730750818665451459101842416358141509827966271488),
      (490976446999454332476691, 1461501637330902918203684832716283019655932542976),
      (267852377601995762355, 1461501637330902918203684832716283019655932542976))
  | _ => ((6495812577768698744703, 365375409332725729550921208179070754913983135744),
      (5146978380783201994604645, 730750818665451459101842416358141509827966271488),
      (2788540080424916589629, 1461501637330902918203684832716283019655932542976))

/-! ## Part E. Proofs: the Box circuit evaluates the real circuit -/

section Proofs

private theorem pos_scale' : (0 : ℝ) < boxScale := by exact_mod_cast boxScale_pos

theorem boxLe_sound {b : Box} {q : ℕ × ℕ} (h : boxLe b q = true) : b.val ≤ fr q := by
  simp only [boxLe, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hv, hq⟩, hh⟩ := h
  have e := (b.encloses hv).2
  have hq' : (0 : ℝ) < q.2 := by exact_mod_cast hq
  refine e.trans ?_
  unfold fr
  rw [div_le_div_iff₀ pos_scale' hq']
  exact_mod_cast hh

theorem boxGe_sound {b : Box} {q : ℕ × ℕ} (h : boxGe b q = true) : fr q ≤ b.val := by
  simp only [boxGe, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hv, hq⟩, hh⟩ := h
  have e := (b.encloses hv).1
  have hq' : (0 : ℝ) < q.2 := by exact_mod_cast hq
  refine le_trans ?_ e
  unfold fr
  rw [div_le_div_iff₀ hq' pos_scale']
  exact_mod_cast hh

@[simp] theorem Box.add_val (a b : Box) : (Box.add a b).val = a.val + b.val := rfl
@[simp] theorem Box.mul_val (a b : Box) : (Box.mul a b).val = a.val * b.val := rfl
@[simp] theorem Box.sqrt_val (a : Box) : (Box.sqrt a).val = Real.sqrt a.val := rfl
@[simp] theorem Box.inv_val (a : Box) : (Box.inv a).val = a.val⁻¹ := rfl
@[simp] theorem Box.div_val (a b : Box) : (Box.div a b).val = a.val * b.val⁻¹ := rfl
@[simp] theorem Box.frac_val (a b : ℕ) : (Box.frac a b).val = (a : ℝ) / b := rfl
@[simp] theorem Box.zero_val : Box.zero.val = 0 := rfl
@[simp] theorem Box.one_val : Box.one.val = 1 := by simp [Box.one]
@[simp] theorem Box.ofFr_val (p : ℕ × ℕ) : (Box.ofFr p).val = fr p := rfl
theorem Box.sub_val_of {a b : Box} (h : b.val ≤ a.val) : (Box.sub a b).val = a.val - b.val :=
  max_eq_right (by linarith)

/-- Real value of a Box pair. -/
def BPair.val (p : BPair) : Pair := (p.1.val, p.2.val)
/-- Real value of a Box affine bound. -/
def BAff.val (f : BAff) : Aff := ⟨f.slope.val, f.base.val⟩
/-- Real value of a Box state. -/
def BState.val (s : BState) : State := ⟨s.ret.val, s.err.val, s.center.val⟩

/-- `Pair.hyp` without the case split (division by zero is zero). -/
theorem Pair.hyp_eq (p q : Pair) : Pair.hyp p q =
    ((Pair.weight p * p.1 + Pair.weight q * q.1) / Real.sqrt (Pair.weight p ^ 2 + Pair.weight q ^ 2),
     (Pair.weight p * p.2 + Pair.weight q * q.2) / Real.sqrt (Pair.weight p ^ 2 + Pair.weight q ^ 2)) := by
  unfold Pair.hyp
  dsimp only
  split_ifs with h
  · simp [h]
  · rfl

@[simp] theorem BPair.add_val (p q : BPair) : (BPair.add p q).val = Pair.add p.val q.val := rfl
@[simp] theorem BPair.scale_val (c : Box) (p : BPair) : (BPair.scale c p).val = Pair.scale c.val p.val := rfl
theorem BPair.weight_val (p : BPair) : (BPair.weight p).val = Pair.weight p.val := rfl
@[simp] theorem BPair.hyp_val (p q : BPair) : (BPair.hyp p q).val = Pair.hyp p.val q.val := by
  rw [Pair.hyp_eq]
  simp only [BPair.hyp, BPair.val, Box.mul_val, Box.add_val, Box.inv_val, Box.sqrt_val, BPair.weight_val]
  simp only [div_eq_mul_inv, sq]
@[simp] theorem BPair.energy_val (k : ℕ) : (BPair.energy k).val = Pair.energy k := by
  simp [BPair.energy, BPair.val, Pair.energy]
@[simp] theorem BPair.mk_val (a b : Box) : BPair.val (a, b) = (a.val, b.val) := rfl

@[simp] theorem BAff.add_val (f g : BAff) : (BAff.add f g).val = Aff.add f.val g.val := rfl
@[simp] theorem BAff.scale_val (k : Box) (f : BAff) : (BAff.scale k f).val = Aff.scale k.val f.val := rfl
@[simp] theorem BAff.fixed_val (b : BPair) : (BAff.fixed b).val = Aff.fixed b.val := rfl
@[simp] theorem BAff.bracket_val (f g : BAff) : (BAff.bracket f g).val = Aff.bracket f.val g.val := by
  simp only [BAff.bracket, BAff.val, Aff.bracket, Box.sqrt_val, Box.add_val, Box.mul_val, BPair.hyp_val, sq]
@[simp] theorem BAff.compose_val (f inp : BAff) : (BAff.compose f inp).val = Aff.compose f.val inp.val := rfl
@[simp] theorem BAff.mk_val (a : Box) (b : BPair) : BAff.val ⟨a, b⟩ = ⟨a.val, b.val⟩ := rfl
@[simp] theorem BAff.slope_val (f : BAff) : f.val.slope = f.slope.val := rfl
@[simp] theorem BAff.base_val (f : BAff) : f.val.base = f.base.val := rfl

/-- `1 < s`. -/
theorem sR_gt_one : 1 < sR := by unfold sR; norm_num

/-- The quantities of the real circuit that need a positive difference: `t ≥ 1`. -/
theorem topT_ge_one (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ (((m / 2 : ℕ) : ℝ) * (sR - 1 / sR) + 2 / sR) / 2 := by
  have hs := sR_gt_one
  have hm2 : (1 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have h1 : 0 ≤ sR - 1 / sR := by
    rw [sub_nonneg, div_le_iff₀ (by linarith)]; nlinarith
  have h2 : sR - 1 / sR + 2 / sR ≤ ((m / 2 : ℕ) : ℝ) * (sR - 1 / sR) + 2 / sR := by nlinarith
  have h3 : 2 ≤ sR - 1 / sR + 2 / sR := by
    have : sR - 1 / sR + 2 / sR = sR + 1 / sR := by ring
    rw [this]
    have hp : 0 < sR := by linarith
    rw [← sub_nonneg]
    have : sR + 1 / sR - 2 = (sR - 1) ^ 2 / sR := by field_simp; ring
    rw [this]; positivity
  linarith

section
variable (R : RatParams)

theorem BoxCircuit.u_val : BoxCircuit.u.val = uR := by
  simp [BoxCircuit.u, uR]; norm_num

theorem BoxCircuit.tau_val : BoxCircuit.tau.val = tauR := by
  simp [BoxCircuit.tau, BoxCircuit.u_val, tauR, div_eq_mul_inv]

theorem BoxCircuit.s_val : BoxCircuit.s.val = sR := by simp [BoxCircuit.s, sR]

theorem BoxCircuit.rp_val : (BoxCircuit.rp R).val = R.toParams.rp := by
  simp [BoxCircuit.rp, Params.rp, RatParams.toParams]

theorem BoxCircuit.rm_val (hδ : fr R.delta ≤ 1) : (BoxCircuit.rm R).val = R.toParams.rm := by
  simp only [BoxCircuit.rm, Box.inv_val, Params.rm, RatParams.toParams]
  rw [Box.sub_val_of (by simpa using hδ)]
  simp

theorem BoxCircuit.sig_val : (BoxCircuit.sig R).val = R.toParams.sig := by
  simp [BoxCircuit.sig, Params.sig, RatParams.toParams, div_eq_mul_inv]; left; norm_num

theorem BoxCircuit.sigma_val : (BoxCircuit.sigma R).val = R.toParams.sigma := rfl

theorem BoxCircuit.J_val : (BoxCircuit.J R).val = R.toParams.J := by
  simp only [BoxCircuit.J, Box.mul_val, Box.add_val, Box.one_val, Box.ofFr_val, Params.J,
    RatParams.toParams]
  ring

theorem BoxCircuit.k_val (hJ : Real.sqrt R.toParams.J ≤ 1) : (BoxCircuit.k R).val = R.toParams.k := by
  simp only [BoxCircuit.k, Box.div_val, Box.sqrt_val, BoxCircuit.J_val, Params.k]
  rw [Box.sub_val_of (by simpa [BoxCircuit.J_val] using hJ)]
  simp [BoxCircuit.J_val, div_eq_mul_inv]

theorem BoxCircuit.sub_s_inv_val : (Box.sub BoxCircuit.s (Box.inv BoxCircuit.s)).val = sR - 1 / sR := by
  have hs := sR_gt_one
  have h1 : (BoxCircuit.s).val⁻¹ ≤ (BoxCircuit.s).val := by
    rw [BoxCircuit.s_val, inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  rw [Box.sub_val_of (by simpa using h1)]
  simp [BoxCircuit.s_val]

theorem BoxCircuit.sub_s_one_val : (Box.sub BoxCircuit.s Box.one).val = sR - 1 := by
  have hs := sR_gt_one
  rw [Box.sub_val_of (by simp [BoxCircuit.s_val]; linarith)]
  simp [BoxCircuit.s_val]

theorem BoxCircuit.top_val (m : ℕ) (hm : 2 ≤ m) : (BoxCircuit.top m).val = topU m := by
  have ht := topT_ge_one m hm
  set tB := Box.div (Box.add (Box.mul (Box.frac (m / 2) 1) (Box.sub BoxCircuit.s (Box.inv BoxCircuit.s)))
    (Box.div (Box.frac 2 1) BoxCircuit.s)) (Box.frac 2 1) with htB
  have htv : tB.val = (((m / 2 : ℕ) : ℝ) * (sR - 1 / sR) + 2 / sR) / 2 := by
    rw [htB]
    simp only [Box.div_val, Box.add_val, Box.mul_val, Box.frac_val, BoxCircuit.sub_s_inv_val,
      BoxCircuit.s_val]
    push_cast; ring
  have hsub : (Box.sub (Box.mul tB tB) Box.one).val = tB.val ^ 2 - 1 := by
    rw [Box.sub_val_of (by simp only [Box.mul_val, Box.one_val]; rw [htv]; nlinarith)]
    simp [sq]
  show (Box.add tB (Box.sqrt (Box.sub (Box.mul tB tB) Box.one))).val = topU m
  rw [Box.add_val, Box.sqrt_val, hsub, htv]
  rfl

theorem BoxCircuit.ell_val (m : ℕ) : (BoxCircuit.ell R m).val = R.toParams.ell m := by
  have hs := sR_gt_one
  have hd : (2 : ℝ) ≤ 2 + ((m / 2 : ℕ) : ℝ) * (sR - 1) := by
    have : (0 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) * (sR - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  set dB := Box.add (Box.frac 2 1) (Box.mul (Box.frac (m / 2) 1) (Box.sub BoxCircuit.s Box.one)) with hdB
  have hdv : dB.val = 2 + ((m / 2 : ℕ) : ℝ) * (sR - 1) := by
    rw [hdB]; simp only [Box.add_val, Box.mul_val, Box.frac_val, BoxCircuit.sub_s_one_val]; push_cast; ring
  have hq : (Box.div (Box.frac 4 1) (Box.mul dB dB)).val = 4 / (2 + ((m / 2 : ℕ) : ℝ) * (sR - 1)) ^ 2 := by
    simp only [Box.div_val, Box.frac_val, Box.mul_val, hdv]; push_cast; rw [sq]; ring
  have hle : 4 / (2 + ((m / 2 : ℕ) : ℝ) * (sR - 1)) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  show (Box.add (Box.sqrt (Box.sub Box.one (Box.div (Box.frac 4 1) (Box.mul dB dB)))) (Box.ofFr R.eStar)).val = _
  rw [Box.add_val, Box.sqrt_val, Box.sub_val_of (by rw [hq, Box.one_val]; exact hle), hq, Box.one_val]
  simp [Params.ell, RatParams.toParams]

theorem Params.k_le_one (P : Params) (hJ : Real.sqrt P.J ≤ 1 / 2) : P.k ≤ 1 := by
  unfold Params.k
  have h0 := Real.sqrt_nonneg P.J
  rw [div_le_one (by linarith)]; linarith

theorem Params.k_nonneg (P : Params) (hJ : Real.sqrt P.J ≤ 1 / 2) : 0 ≤ P.k := by
  unfold Params.k
  have h0 := Real.sqrt_nonneg P.J
  exact div_nonneg h0 (by linarith)

theorem BoxCircuit.sub_one_k_val (hJ : Real.sqrt R.toParams.J ≤ 1 / 2) :
    (Box.sub Box.one (BoxCircuit.k R)).val = 1 - R.toParams.k := by
  have hk := BoxCircuit.k_val R (by linarith)
  rw [Box.sub_val_of (by rw [hk, Box.one_val]; exact R.toParams.k_le_one hJ), hk, Box.one_val]

theorem BoxCircuit.gain_val (m : ℕ) (hm : 2 ≤ m) (hδ : fr R.delta ≤ 1)
    (hJ : Real.sqrt R.toParams.J ≤ 1 / 2) : (BoxCircuit.gain R m).val = R.toParams.gain m := by
  simp only [BoxCircuit.gain, Box.div_val, Box.mul_val, Box.sqrt_val, Box.frac_val,
    BoxCircuit.rm_val R hδ, BoxCircuit.top_val m hm, BoxCircuit.sig_val, BoxCircuit.sub_one_k_val R hJ,
    Params.gain]
  push_cast; rw [div_eq_mul_inv]; ring_nf

theorem BoxCircuit.retGain_val (m : ℕ) (hm : 2 ≤ m) (hJ : Real.sqrt R.toParams.J ≤ 1 / 2) :
    (BoxCircuit.retGain R m).val = R.toParams.retGain m := by
  simp only [BoxCircuit.retGain, Box.div_val, Box.mul_val, Box.add_val, Box.one_val, Box.sqrt_val,
    Box.frac_val, BoxCircuit.k_val R (by linarith), BoxCircuit.rp_val, BoxCircuit.sig_val,
    BoxCircuit.top_val m hm, Params.retGain]
  push_cast; rw [div_one, ← div_eq_mul_inv]

theorem BoxCircuit.omega_val (lm : ℕ) : (BoxCircuit.omega R lm).val = R.toParams.omega lm := rfl

theorem boxLeafState_val (hδ : fr R.delta ≤ 1) (hJ : Real.sqrt R.toParams.J ≤ 1 / 2) :
    (BoxCircuit.leafState R).val = leafState R.toParams := by
  simp only [BoxCircuit.leafState, leafState, BState.val, BAff.fixed_val, BAff.scale_val,
    BPair.mk_val, Box.zero_val, Box.mul_val, Box.sqrt_val, Box.frac_val, BoxCircuit.sigma_val,
    BoxCircuit.tau_val, BoxCircuit.gain_val R 2 le_rfl hδ hJ]
  norm_num

theorem boxLevelStep_val (lm : ℕ) (hlm : 2 ≤ lm) (hδ : fr R.delta ≤ 1)
    (hJ : Real.sqrt R.toParams.J ≤ 1 / 2) (bs : BState) :
    (BoxCircuit.levelStep R lm bs).val = levelStep R.toParams lm bs.val := by
  have hm2 : 2 ≤ 2 ^ lm / 2 := by
    have : 4 ≤ 2 ^ lm := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ lm := Nat.pow_le_pow_right (by norm_num) hlm
    omega
  have hm : 2 ≤ 2 ^ lm := le_trans hm2 (Nat.div_le_self _ _)
  simp only [BoxCircuit.levelStep, levelStep, BState.val, BAff.add_val, BAff.scale_val,
    BAff.fixed_val, BAff.bracket_val, BAff.compose_val, BAff.mk_val, BPair.mk_val, BPair.hyp_val,
    BPair.energy_val, BAff.slope_val, BAff.base_val, Box.zero_val, Box.one_val, Box.mul_val,
    Box.add_val, Box.frac_val, BoxCircuit.tau_val, BoxCircuit.ell_val, BoxCircuit.omega_val,
    BoxCircuit.gain_val R _ hm2 hδ hJ, BoxCircuit.retGain_val R _ hm hJ, apply_ite Box.val]
  norm_num

theorem boxSubtree_val (hδ : fr R.delta ≤ 1) (hJ : Real.sqrt R.toParams.J ≤ 1 / 2) :
    ∀ lm, (BoxCircuit.subtree R lm).val = subtree R.toParams lm
  | 0 => by simp only [BoxCircuit.subtree, subtree]; exact boxLeafState_val R hδ hJ
  | 1 => by simp only [BoxCircuit.subtree, subtree]; exact boxLeafState_val R hδ hJ
  | lm + 2 => by
    simp only [BoxCircuit.subtree, subtree]
    rw [boxLevelStep_val R (lm + 2) (by omega) hδ hJ, boxSubtree_val hδ hJ (lm + 1)]

theorem boxTotal_val (hlog : 2 ≤ R.logn) (hδ : fr R.delta ≤ 1)
    (hJ : Real.sqrt R.toParams.J ≤ 1 / 2) : (BoxCircuit.total R).val = total R.toParams := by
  have hn : 2 ≤ 2 ^ R.logn := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hlog)
  have hst := boxSubtree_val R hδ hJ R.logn
  have hs1 : (BoxCircuit.subtree R R.logn).center.val = (subtree R.toParams R.toParams.logn).center := by
    show _ = (subtree R.toParams R.logn).center
    rw [← hst]; rfl
  have hs2 : (BoxCircuit.subtree R R.logn).err.val = (subtree R.toParams R.toParams.logn).err := by
    show _ = (subtree R.toParams R.logn).err
    rw [← hst]; rfl
  have hs3 : (BoxCircuit.subtree R R.logn).ret.val = (subtree R.toParams R.toParams.logn).ret := by
    show _ = (subtree R.toParams R.logn).ret
    rw [← hst]; rfl
  simp only [BoxCircuit.total, total, BPair.add_val, BPair.scale_val, BPair.hyp_val, BPair.energy_val,
    BPair.mk_val, Box.zero_val, Box.mul_val, Box.add_val, Box.div_val, Box.sqrt_val, Box.frac_val,
    Box.one_val, Box.ofFr_val, BoxCircuit.u_val, BoxCircuit.k_val R (by linarith), BoxCircuit.rp_val,
    BoxCircuit.rm_val R hδ, BoxCircuit.sig_val, BoxCircuit.top_val _ hn, BoxCircuit.gain_val R _ hn hδ hJ,
    BoxCircuit.sub_one_k_val R hJ, ← BAff.slope_val, ← BAff.base_val, hs1, hs2, hs3]
  simp only [RatParams.toParams]
  norm_num [div_eq_mul_inv]

theorem bBox_val (hlog : 2 ≤ R.logn) (hδ : fr R.delta ≤ 1)
    (hJ : Real.sqrt R.toParams.J ≤ 1 / 2) : (BoxCircuit.bBox R).val = onlineB R.toParams := by
  have h := boxTotal_val R hlog hδ hJ
  simp only [BoxCircuit.bBox, Box.mul_val, onlineB, Pair.intercept, ← h]
  rfl

theorem aBox_val (hlog : 2 ≤ R.logn) (hδ : fr R.delta ≤ 1)
    (hJ : Real.sqrt R.toParams.J ≤ 1 / 2) : (BoxCircuit.aBox R).val = onlineA R.toParams := by
  have h := boxTotal_val R hlog hδ hJ
  simp only [BoxCircuit.aBox, Box.mul_val, onlineA, Pair.trace, ← h]
  rfl

end

end Proofs

/-! ## Part F. Statements -/

/-- Soundness of the checker: the real circuit at the real values of the parameters obeys
the checked bounds. -/
theorem check_sound (R : RatParams) (bHi aHi jHi : ℕ × ℕ) (h : check R bHi aHi jHi = true) :
    onlineB R.toParams ≤ fr bHi ∧ onlineA R.toParams ≤ fr aHi ∧
      R.toParams.J ≤ fr jHi ∧ R.toParams.J < 1 ∧ R.toParams.sigma < 2 ∧
      (∀ lm, 2 ≤ lm → lm ≤ R.logn → R.toParams.ell (2 ^ lm) < 1) ∧
      0 ≤ onlineB R.toParams ∧ 0 ≤ onlineA R.toParams := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, ha⟩, hj⟩, hjq⟩, hsig⟩, hell⟩, hdel⟩, hsj⟩, hlog⟩ := h
  have hlog2 : 2 ≤ R.logn := by omega
  have half_of : ∀ x : ℝ, fr (1, 2) ≤ max 0 x → 1 / 2 ≤ x := by
    intro x hx
    have : fr (1, 2) = 1 / 2 := by norm_num [fr]
    rw [this] at hx
    rcases le_max_iff.1 hx with h | h
    · linarith
    · exact h
  have hδ : fr R.delta ≤ 1 := by
    have := half_of _ (boxGe_sound hdel)
    simp only [Box.one_val, Box.ofFr_val] at this; linarith
  have hJ : Real.sqrt R.toParams.J ≤ 1 / 2 := by
    have := half_of _ (boxGe_sound hsj)
    simp only [Box.one_val, Box.sqrt_val, BoxCircuit.J_val] at this; linarith
  have hJle : R.toParams.J ≤ fr jHi := by rw [← BoxCircuit.J_val]; exact boxLe_sound hj
  refine ⟨?_, ?_, hJle, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← bBox_val R hlog2 hδ hJ]; exact boxLe_sound hb
  · rw [← aBox_val R hlog2 hδ hJ]; exact boxLe_sound ha
  · refine lt_of_le_of_lt hJle ?_
    unfold fr
    have h2 : (0 : ℝ) < jHi.2 := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hjq)
    rw [div_lt_one h2]; exact_mod_cast hjq
  · have := boxLe_sound hsig
    rw [BoxCircuit.sigma_val] at this
    have h2 : fr (19999, 10000) < 2 := by norm_num [fr]
    linarith
  · intro lm h1 h2
    have := boxLe_sound (hell (lm - 2) (by omega))
    rw [show lm - 2 + 2 = lm by omega, BoxCircuit.ell_val] at this
    have h3 : fr (999999, 1000000) < 1 := by norm_num [fr]
    linarith
  · rw [← bBox_val R hlog2 hδ hJ]; exact (BoxCircuit.bBox R).nonneg
  · rw [← aBox_val R hlog2 hδ hJ]; exact (BoxCircuit.aBox R).nonneg

/-- The concrete data pass the checker (`decide +kernel`). The targets
are the printed powers of Table `tab:online-majorant` (`bHi ≤ 2^-89.22`, `aHi ≤ 2^-81.30` at
n = 512; `2^-85.54`, `2^-76.91` at n = 1024) and `J ≤ 2^-92.14 / 2^-88.76`. -/
theorem check_concrete_512 :
    check (certParams 512) (targets 512).1 (targets 512).2.1 (targets 512).2.2 = true := by
  decide +kernel

theorem check_concrete_1024 :
    check (certParams 1024) (targets 1024).1 (targets 1024).2.1 (targets 1024).2.2 = true := by
  decide +kernel

/-- The targets lie below the printed powers of two. -/
theorem targets_le (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    fr (targets n).1 ≤ (if n = 512 then (2 : ℝ) ^ (-(8922 : ℝ) / 100) else (2 : ℝ) ^ (-(8554 : ℝ) / 100)) ∧
      fr (targets n).2.1 ≤ (if n = 512 then (2 : ℝ) ^ (-(8130 : ℝ) / 100) else (2 : ℝ) ^ (-(7691 : ℝ) / 100)) ∧
      fr (targets n).2.2 ≤ (if n = 512 then (2 : ℝ) ^ (-(9214 : ℝ) / 100) else (2 : ℝ) ^ (-(8876 : ℝ) / 100)) := by
  have key : ∀ (q : ℕ × ℕ) (k : ℕ), 0 < q.2 → q.1 ^ 100 * 2 ^ k ≤ q.2 ^ 100 →
      fr q ≤ (2 : ℝ) ^ (-(k : ℝ) / 100) := fun q k h1 h2 =>
    Cert.ExpPoly.le_two_rpow_of_nat q.1 q.2 k h1 h2
  rcases hn with rfl | rfl
  · rw [if_pos rfl, if_pos rfl, if_pos rfl]
    have h1 := key (targets 512).1 8922 (by decide) (by decide +kernel)
    have h2 := key (targets 512).2.1 8130 (by decide) (by decide +kernel)
    have h3 := key (targets 512).2.2 9214 (by decide) (by decide +kernel)
    simp only [Nat.cast_ofNat] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
    have h1 := key (targets 1024).1 8554 (by decide) (by decide +kernel)
    have h2 := key (targets 1024).2.1 7691 (by decide) (by decide +kernel)
    have h3 := key (targets 1024).2.2 8876 (by decide) (by decide +kernel)
    simp only [Nat.cast_ofNat] at h1 h2 h3
    exact ⟨h1, h2, h3⟩

/-- Table `tab:online-majorant` for the circuit at the certificate parameters. -/
theorem online_table (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    onlineB (certParams n).toParams ≤
        (if n = 512 then (2 : ℝ) ^ (-(8922 : ℝ) / 100) else (2 : ℝ) ^ (-(8554 : ℝ) / 100)) ∧
      onlineA (certParams n).toParams ≤
        (if n = 512 then (2 : ℝ) ^ (-(8130 : ℝ) / 100) else (2 : ℝ) ^ (-(7691 : ℝ) / 100)) ∧
      0 ≤ onlineB (certParams n).toParams ∧ 0 ≤ onlineA (certParams n).toParams ∧
      (certParams n).toParams.J < 1 ∧ (certParams n).toParams.sigma < 2 ∧
      (∀ lm, 2 ≤ lm → lm ≤ (certParams n).logn → (certParams n).toParams.ell (2 ^ lm) < 1) := by
  have hc : check (certParams n) (targets n).1 (targets n).2.1 (targets n).2.2 = true := by
    rcases hn with rfl | rfl
    · exact check_concrete_512
    · exact check_concrete_1024
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8⟩ := check_sound _ _ _ _ hc
  obtain ⟨t1, t2, -⟩ := targets_le n hn
  exact ⟨h1.trans t1, h2.trans t2, h7, h8, h4, h5, h6⟩

end FalconQ64.Cert.Online
