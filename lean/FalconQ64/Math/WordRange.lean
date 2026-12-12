/-
Supported-path word ranges and absence of overflow.

Paper: `online.tex`
* §"Fixed-point representation of the signing traversal": signed Q32.64 words
  (96 bits, `u = 2^-64`); a leaf with virtual center `c^fx = I + C/2^64`, `0 ≤ C < 2^64`, returns
  `z = I + o` for an offset `o ∈ {-k, k+1 : 0 ≤ k ≤ 19}` and the correction `C/2^64 - o`; an
  out-of-range integer part is masked and the candidate marked invalid, so the outputs agree with
  the virtual traversal up to the first failed integer-part range check.
* §"Word ranges along the signing traversal": `|z_i - c_i^fx| ≤ 21` on the
  sampler's support; leaf return `B_2 = 30`; `hyp(2B+2τ, B) + τB + 2τ < 9B/4 + 1`, nine levels
  stay below `B_max = 2^16`; child inputs `≤ 7H/5` for `H ≥ T_0 > 2^18`; `κ_m H` decreases since
  `7/5 < √2`; every raw intermediate is covered by `4 κ_n T_0 + u` (certificate,
  `Cert/WordRange.lean`: 18 791 000 / 75 163 000 < 2^27); "up to a first overflow the machine and
  virtual arithmetic agree, so these bounds exclude overflow on supported paths".
Rust: `signing/center.rs` (`mu_word`, `checked_integer`), `signing/mod.rs` (`leaf_value`,
`sample_pair`, `walk`, `adjust_branch`), `signing/fixed.rs` (`word`, `pack`, `unpack`, `mul`,
`mul_ufrac`, `split`, `merge`, `correct`, `mul_root`).
Python: exhaustive / boundary / random checks of the walk-independent lemmas below.

Scope: the theorems here are quantified over SUPPORTED
paths (every offset in `Math.offsets = [-19, 20]`, the support of the scalar sampler), never
over every integer history (that is Theorem `thm:online-majorant`, `Math/CenterError.lean`). The
integer-part guard (`checked_integer`) and arithmetic overflow (a 96-bit word leaving
`[-2^95, 2^95)`) are distinct events: the guard only masks `z` and sets the flag; the arithmetic
keeps the virtual integer part (online.tex).

Proof: `supported_walk_word_range` is the induction
`subtree_word` over `walkTree` (input norm `≤ H`, `×7/5` per level by `child_inputs`; return
norm `≤ B_k` by `return_step`; raw values by the `*_temps_le` lemmas and `|t_i| ≤ κ_m ‖t‖`), with
`Math/WalkError.lean` (eq. `eq:on-primitive` bounds, split/merge isometries, `top_left_input`,
`topLeft_weight_le`) and the residual bound `|x_i| ≤ 20/1.27` on supported histories. The left
input is bounded by `T = 17900 · 2000/127` (n = 512), `51600 · 2000/127` (n = 1024), so every raw
value is at most `4κ_n T · 2^64 + 4`, below the printed `18 791 000 · 2^64` / `75 163 000 · 2^64`.
-/
import FalconQ64.Cert.WordRange
import FalconQ64.Cert.Online
import FalconQ64.Math.DiscreteGaussian
import FalconQ64.Math.Theorem1
import FalconQ64.Spec.Fixed
import FalconQ64.Math.Walk
import FalconQ64.Math.SignerSetup
import FalconQ64.Math.WalkError

namespace FalconQ64.Math.WordRange

open Real FalconQ64.Cert.WordRange
open FalconQ64.Cert.Online (uR tauR)

/-! ### Leaves on the sampler support -/

/-- Leaf return bound `B_2 = 30`: both coordinates of a degree-two leaf return have magnitude
at most 20, so the normalized norm `hyp(r₁, r₂)` is at most `20√2 < 30`. -/
theorem leaf_return_le (r₁ r₂ : ℝ) (h₁ : |r₁| ≤ 20) (h₂ : |r₂| ≤ 20) : √(r₁ ^ 2 + r₂ ^ 2) ≤ 30 := by
  rw [Real.sqrt_le_left (by norm_num)]
  have a1 : r₁ ^ 2 ≤ 400 := by nlinarith [sq_abs r₁, abs_nonneg r₁]
  have a2 : r₂ ^ 2 ≤ 400 := by nlinarith [sq_abs r₂, abs_nonneg r₂]
  linarith

/-! ### Return norms independent of the incoming correction -/

/-- `0 ≤ τ ≤ 2^-64` (`τ = u/√2`, `Cert.Online.tauR`). -/
theorem tauR_bounds : 0 ≤ tauR ∧ tauR ≤ 1 / 2 ^ 64 := by
  unfold tauR uR
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  refine ⟨by positivity, ?_⟩
  exact div_le_self (by positivity) h2

/-- One level of the return bound (online.tex):
`hyp(2B + 2τ, B) + τB + 2τ ≤ 9B/4 + 1` for `B ≥ 0`. -/
theorem return_step (B : ℝ) (hB : 0 ≤ B) :
    √((2 * B + 2 * tauR) ^ 2 + B ^ 2) + tauR * B + 2 * tauR ≤ 9 * B / 4 + 1 := by
  obtain ⟨ha0, ha1⟩ := tauR_bounds
  set a := tauR
  have ha : a ≤ 1 / 100 := ha1.trans (by norm_num)
  have hr : 0 ≤ 9 * B / 4 + 1 - a * B - 2 * a := by nlinarith
  have hc2 : 0 ≤ 1 / 16 - 9 * a / 2 + a ^ 2 := by nlinarith
  have hc1 : 0 ≤ 2 * (9 / 4 - a) * (1 - 2 * a) - 8 * a := by nlinarith
  have hc0 : 0 ≤ 1 - 4 * a := by linarith
  have key : (2 * B + 2 * a) ^ 2 + B ^ 2 ≤ (9 * B / 4 + 1 - a * B - 2 * a) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hB hB) hc2, mul_nonneg hB hc1]
  have := Real.sqrt_le_sqrt key
  rw [Real.sqrt_sq hr] at this
  linarith

/-! ### Child inputs and the raw magnitudes -/

/-- Child inputs at a node with input norm `H ≥ 2^18` (online.tex):
odd `H + τH + 2τ ≤ 7H/5`, even `H + B_max + 3τ ≤ 7H/5`. -/
theorem child_inputs (H : ℝ) (hH : 2 ^ 18 ≤ H) :
    H + tauR * H + 2 * tauR ≤ 7 * H / 5 ∧ H + 2 ^ 16 + 3 * tauR ≤ 7 * H / 5 := by
  obtain ⟨ha0, ha1⟩ := tauR_bounds
  have ha : tauR ≤ 1 / 100 := ha1.trans (by norm_num)
  constructor <;> nlinarith

/-- `κ_m H` decreases at each split: `κ_{m/2} (7H/5) ≤ κ_m H` with `κ_m = √(m/2)`. -/
theorem kappa_split (m : ℝ) (hm : 0 ≤ m) (H : ℝ) (hH : 0 ≤ H) :
    √(m / 4) * (7 * H / 5) ≤ √(m / 2) * H := by
  have key : √(m / 4) * 7 ≤ √(m / 2) * 5 := by
    have e1 : √(m / 4) * 7 = √(m / 4 * 49) := by
      rw [Real.sqrt_mul (by positivity), show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have e2 : √(m / 2) * 5 = √(m / 2 * 25) := by
      rw [Real.sqrt_mul (by positivity), show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e1, e2]; exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg (m / 4)]

/-! ### Raw magnitudes of the virtual operations (online.tex)

Each lemma bounds every value an operation of `fxArith` passes to `word`/`pack` (its `*T`
list) by sup bounds of its inputs, in Q64 integer units. Combined with the normalized-norm bounds
of `Math/WalkError.lean` through `|t_i| ≤ κ_m ‖t‖`, they give the paper's list
"split `4κ_m H + u`, projected product `2κ_{m/2} B_max + u`, undo/merge `κ_{m/2}(4B_max + 2τ) + u`". -/

section Raw
open FalconQ64.Spec.Walk

/-- A rounded product by a word of magnitude at most one (`|s| ≤ 2^64`) does not increase the
magnitude: `|⌊(x s + 2^63)/2^64⌋| ≤ |x|`. -/
theorem rmul_le (x s : ℤ) (hs : |s| ≤ 2 ^ 64) : |rmul x s| ≤ |x| := by
  unfold rmul
  have hp : (0 : ℤ) < 2 ^ 64 := by positivity
  have h1 := Int.ediv_mul_le (x * s + 2 ^ 63) hp.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (x * s + 2 ^ 63) hp
  set q := (x * s + 2 ^ 63) / 2 ^ 64
  have hxs : |x * s| ≤ |x| * 2 ^ 64 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg x)
  rw [abs_le] at hxs ⊢
  constructor <;> nlinarith

theorem abs_add_le' {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)

theorem abs_sub_le' {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub a b).trans (add_le_add ha hb)

theorem rmul_le' {x s X : ℤ} (hx : |x| ≤ X) (hs : |s| ≤ 2 ^ 64) : |rmul x s| ≤ X :=
  (rmul_le x s hs).trans hx

/-- The three slot shapes of `fxSplitSlot`. -/
theorem split_slot_le (a b c d s1 s2 A : ℤ) (ha : |a| ≤ A) (hb : |b| ≤ A) (hc : |c| ≤ A)
    (hd : |d| ≤ A) (h1 : |s1| ≤ 2 ^ 64) (h2 : |s2| ≤ 2 ^ 64) :
    (∀ v ∈ [a + b, a - b, c + d, c - d, rmul (a - b) s1, rmul (c - d) s1,
        rmul (a - b) s1 + rmul (c - d) s1, rmul (c - d) s1 - rmul (a - b) s1], |v| ≤ 4 * A) ∧
    (∀ v ∈ [a + b, a - b, c + d, c - d, rmul (a - b) s1, rmul (c - d) s2, rmul (a - b) s2,
        rmul (c - d) s1, rmul (a - b) s1 + rmul (c - d) s2, rmul (c - d) s1 - rmul (a - b) s2],
        |v| ≤ 4 * A) ∧
    (∀ v ∈ [a + b, a - b, c + d, c - d, rmul (a - b) s2, rmul (c - d) s1, rmul (a - b) s1,
        rmul (c - d) s2, rmul (c - d) s1 - rmul (a - b) s2, rmul (a - b) s1 + rmul (c - d) s2,
        -(rmul (a - b) s1 + rmul (c - d) s2)], |v| ≤ 4 * A) := by
  have hA : 0 ≤ A := (abs_nonneg a).trans ha
  have e1 := abs_add_le' ha hb
  have e2 := abs_sub_le' ha hb
  have e3 := abs_add_le' hc hd
  have e4 := abs_sub_le' hc hd
  have r11 := rmul_le' e2 h1
  have r12 := rmul_le' e2 h2
  have r21 := rmul_le' e4 h1
  have r22 := rmul_le' e4 h2
  have q1 := abs_add_le' r11 r21
  have q2 := abs_sub_le' r21 r11
  have q3 := abs_add_le' r11 r22
  have q4 := abs_sub_le' r21 r12
  have q5 : |-(rmul (a - b) s1 + rmul (c - d) s2)| ≤ A + A + (A + A) := by rw [abs_neg]; exact q3
  refine ⟨?_, ?_, ?_⟩ <;> intro v hv <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- The three slot shapes of `fxMergeSlot`. -/
theorem merge_slot_le (x y p q s1 s2 A0 A1 : ℤ) (hx : |x| ≤ A1) (hy : |y| ≤ A1) (hp : |p| ≤ A0)
    (hq : |q| ≤ A0) (h1 : |s1| ≤ 2 ^ 64) (h2 : |s2| ≤ 2 ^ 64) :
    (∀ v ∈ [x - y, x + y, rmul (x - y) s1, rmul (x + y) s1, p + rmul (x - y) s1,
        p - rmul (x - y) s1, q + rmul (x + y) s1, q - rmul (x + y) s1], |v| ≤ A0 + 2 * A1) ∧
    (∀ v ∈ [rmul x s1, rmul y s2, rmul x s2, rmul y s1, rmul x s1 - rmul y s2,
        rmul x s2 + rmul y s1, p + (rmul x s1 - rmul y s2), p - (rmul x s1 - rmul y s2),
        q + (rmul x s2 + rmul y s1), q - (rmul x s2 + rmul y s1)], |v| ≤ A0 + 2 * A1) ∧
    (∀ v ∈ [rmul x s1, rmul y s2, rmul x s2, rmul y s1, rmul x s2 + rmul y s1,
        rmul x s1 - rmul y s2, p - (rmul x s2 + rmul y s1), p + (rmul x s2 + rmul y s1),
        q + (rmul x s1 - rmul y s2), q - (rmul x s1 - rmul y s2)], |v| ≤ A0 + 2 * A1) := by
  have hA0 : 0 ≤ A0 := (abs_nonneg p).trans hp
  have hA1 : 0 ≤ A1 := (abs_nonneg x).trans hx
  have e1 := abs_sub_le' hx hy
  have e2 := abs_add_le' hx hy
  have b1 := rmul_le' e1 h1
  have b2 := rmul_le' e2 h1
  have t0 := rmul_le' hx h1
  have t1 := rmul_le' hy h2
  have t2 := rmul_le' hx h2
  have t3 := rmul_le' hy h1
  have c1 := abs_sub_le' t0 t1
  have c2 := abs_add_le' t2 t3
  have f1 := abs_add_le' hp b1
  have f2 := abs_sub_le' hp b1
  have f3 := abs_add_le' hq b2
  have f4 := abs_sub_le' hq b2
  have g1 := abs_add_le' hp c1
  have g2 := abs_sub_le' hp c1
  have g3 := abs_add_le' hq c2
  have g4 := abs_sub_le' hq c2
  have g5 := abs_add_le' hp c2
  have g6 := abs_sub_le' hp c2
  have g7 := abs_add_le' hq c1
  have g8 := abs_sub_le' hq c1
  refine ⟨?_, ?_, ?_⟩ <;> intro v hv <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- The two slot shapes of `fxCorrectSlot`. -/
theorem correct_slot_le (re im s w A : ℤ) (hre : |re| ≤ A) (him : |im| ≤ A) (hs : |s| ≤ 2 ^ 64)
    (hw : |w| ≤ 2 ^ 64) :
    (∀ v ∈ [rmul re s, rmul im s, rmul re s - im, rmul im s + re, rmul (rmul re s - im) w,
        rmul (rmul im s + re) w], |v| ≤ 2 * A) ∧
    (∀ v ∈ [rmul im s, rmul re s, rmul im s + re, im - rmul re s, rmul (rmul im s + re) w,
        rmul (im - rmul re s) w], |v| ≤ 2 * A) := by
  have hA : 0 ≤ A := (abs_nonneg re).trans hre
  have p1 := rmul_le' hre hs
  have p2 := rmul_le' him hs
  have x1 := abs_sub_le' p1 him
  have y1 := abs_add_le' p2 hre
  have x2 := abs_add_le' p2 hre
  have y2 := abs_sub_le' him p1
  have z1 := rmul_le' x1 hw
  have z2 := rmul_le' y1 hw
  have z3 := rmul_le' y2 hw
  refine ⟨?_, ?_⟩ <;> intro v hv <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

theorem pow_lm_four (lm : ℕ) (hlm : 2 ≤ lm) : 2 ^ lm = 4 * (2 ^ lm / 4) :=
  Math.WalkError.four_mul_div (by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ lm := Nat.pow_le_pow_right (by norm_num) hlm) ⟨lm, rfl⟩

theorem pow_lm_eight (lm : ℕ) (hlm : 3 ≤ lm) : 2 ^ lm = 8 * (2 ^ lm / 8) := by
  obtain ⟨e, rfl⟩ : ∃ e, lm = e + 3 := ⟨lm - 3, by omega⟩
  rw [pow_add]; norm_num; omega

theorem lm_eq_two {lm : ℕ} (hlm : 2 ≤ lm) (h : 2 ^ lm / 2 = 2) : lm = 2 := by
  by_contra hne
  have h3 : 3 ≤ lm := by omega
  have := pow_lm_eight lm h3
  omega

/-- The sine indices used by a split or merge slot `k` at degree `2^lm` form a pair of
`Cert.Online.rotPairs lm`. -/
theorem rot_mem (lm k : ℕ) (hlm : 2 ≤ lm) (hne : ¬ 2 ^ lm / 2 = 2) (hk : k < 2 ^ lm / 4) :
    (2 ^ lm / 2 - 1 - (k - k % 2) / 2, 2 ^ lm / 4 + (k - k % 2) / 2) ∈ Cert.Online.rotPairs lm := by
  have hlm3 : lm ≠ 2 := fun h => hne (by subst h; norm_num)
  have h8 := pow_lm_eight lm (by omega)
  unfold Cert.Online.rotPairs
  rw [if_neg hlm3]
  exact List.mem_map.2 ⟨(k - k % 2) / 2, List.mem_range.2 (by omega), rfl⟩

theorem rot_four_mem (lm : ℕ) (hlm : 2 ≤ lm) (h : 2 ^ lm / 2 = 2) :
    ((1 : ℕ), (1 : ℕ)) ∈ Cert.Online.rotPairs lm := by
  rw [lm_eq_two hlm h]; simp [Cert.Online.rotPairs]

/-- Split (`fixed::split`, degree `2^lm`): with inputs `|t_j| ≤ A` and the sine words of the
rotation pairs of that degree of magnitude at most `2^64`, every value passed to `word` is at most
`4A` (paper: `4κ_m H + u`). -/
theorem split_temps_le (S : Tables) (lm : ℕ) (hlm : 2 ≤ lm) (t : WalkPoly ℤ) (A : ℤ)
    (hA : ∀ j < 2 ^ lm, |t j| ≤ A)
    (hsine : ∀ q ∈ Cert.Online.rotPairs lm, |(S.sine q.1 : ℤ)| ≤ 2 ^ 64 ∧ |(S.sine q.2 : ℤ)| ≤ 2 ^ 64) :
    ∀ v ∈ fxSplitT S (2 ^ lm) t, |v| ≤ 4 * A := by
  intro v hv
  simp only [fxSplitT, List.mem_flatMap, List.mem_range] at hv
  obtain ⟨k, hk, hv⟩ := hv
  have h4 := pow_lm_four lm hlm
  have L := fun s1 s2 => split_slot_le _ _ _ _ s1 s2 A (hA (2 * k) (by omega))
    (hA (2 * k + 1) (by omega)) (hA (2 ^ lm / 2 + 2 * k) (by omega))
    (hA (2 ^ lm / 2 + 2 * k + 1) (by omega))
  unfold fxSplitSlot at hv
  simp only at hv
  split_ifs at hv with h2 h3
  · have hs := hsine _ (rot_four_mem lm hlm h2)
    exact (L _ _ hs.1 hs.2).1 v hv
  · have hs := hsine _ (rot_mem lm k hlm h2 hk)
    exact (L _ _ hs.1 hs.2).2.1 v hv
  · have hs := hsine _ (rot_mem lm k hlm h2 hk)
    exact (L _ _ hs.1 hs.2).2.2 v hv

/-- Merge (`fixed::merge`, degree `2^lm`): with the even input `|f0_j| ≤ A0` and the odd input
`|f1_j| ≤ A1` (`j < 2^lm/2`), every value passed to `word`/`pack` is at most `A0 + 2A1`. -/
theorem merge_temps_le (S : Tables) (lm : ℕ) (hlm : 2 ≤ lm) (f0 f1 : WalkPoly ℤ)
    (A0 A1 : ℤ) (h0 : ∀ j < 2 ^ lm / 2, |f0 j| ≤ A0) (h1 : ∀ j < 2 ^ lm / 2, |f1 j| ≤ A1)
    (hsine : ∀ q ∈ Cert.Online.rotPairs lm, |(S.sine q.1 : ℤ)| ≤ 2 ^ 64 ∧ |(S.sine q.2 : ℤ)| ≤ 2 ^ 64) :
    ∀ v ∈ fxMergeT S (2 ^ lm) f0 f1, |v| ≤ A0 + 2 * A1 := by
  intro v hv
  simp only [fxMergeT, List.mem_flatMap, List.mem_range] at hv
  obtain ⟨k, hk, hv⟩ := hv
  have h4 := pow_lm_four lm hlm
  have L := fun s1 s2 => merge_slot_le _ _ _ _ s1 s2 A0 A1 (h1 k (by omega))
    (h1 (2 ^ lm / 4 + k) (by omega)) (h0 k (by omega)) (h0 (2 ^ lm / 4 + k) (by omega))
  unfold fxMergeSlot at hv
  simp only at hv
  split_ifs at hv with h2 h3
  · have hs := hsine _ (rot_four_mem lm hlm h2)
    exact (L _ _ hs.1 hs.2).1 v hv
  · have hs := hsine _ (rot_mem lm k hlm h2 hk)
    exact (L _ _ hs.1 hs.2).2.1 v hv
  · have hs := hsine _ (rot_mem lm k hlm h2 hk)
    exact (L _ _ hs.1 hs.2).2.2 v hv

/-- Correction (`fixed::correct`, parent degree `2^lm`): with the odd child's return `|r_j| ≤ A`
(`j < 2^lm/2`), the selected slopes of the slots `[2^lm/4, 2^lm/2)` of magnitude at most one and
node words `|v| ≤ 2^64`, every value passed to `word` is at most `2A` (paper: `2κ_{m/2} B_max + u`). -/
theorem correct_temps_le (S : Tables) (t : Spec.Storage.ExpandedKey) (lm d p : ℕ) (hlm : 2 ≤ lm)
    (r : WalkPoly ℤ) (A : ℤ) (hA : ∀ j < 2 ^ lm / 2, |r j| ≤ A)
    (hslope : ∀ j, 2 ^ lm / 4 ≤ j → j < 2 ^ lm / 2 →
      |S.slope (if swapped S j then j ^^^ 1 else j)| ≤ 2 ^ 64)
    (hnode : ∀ i, |nodeWord t d p i| ≤ 2 ^ 64) :
    ∀ v ∈ fxCorrectT S t (2 ^ lm) d p r, |v| ≤ 2 * A := by
  intro v hv
  simp only [fxCorrectT, List.mem_flatMap, List.mem_range] at hv
  obtain ⟨i, hi, hv⟩ := hv
  have h4 := pow_lm_four lm hlm
  have L := fun s w => correct_slot_le (r i) (r (2 ^ lm / 4 + i)) s w A (hA i (by omega))
    (hA (2 ^ lm / 4 + i) (by omega))
  have hsl := hslope (2 ^ lm / 4 + i) (by omega) (by omega)
  unfold fxCorrectSlot at hv
  simp only at hv
  split_ifs at hv with hsw
  · rw [if_pos hsw] at hsl
    exact (L _ _ hsl (hnode i)).1 v hv
  · rw [if_neg hsw] at hsl
    exact (L _ _ hsl (hnode i)).2 v hv

end Raw

section Raw2
open FalconQ64.Spec.Walk

/-- The rounded residue `qGrid d` of a centered residue `|d| ≤ 6144` is below half a unit:
`|qGrid d| ≤ 2^63`. -/
theorem qGrid_le (d : ℤ) (hd : |d| ≤ 6144) : |qGrid d| ≤ 2 ^ 63 := by
  have h := Math.Walk.qGrid_close d
  have hd' : |(d : ℝ)| ≤ 6144 := by exact_mod_cast hd
  have hb : |(d : ℝ) * 2 ^ 64 / 12289| ≤ 6144 * 2 ^ 64 / 12289 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 64), abs_of_pos (by norm_num : (0 : ℝ) < 12289)]
    gcongr
  have hq : |(qGrid d : ℝ)| < 2 ^ 63 + 1 := by
    have := abs_sub_abs_le_abs_sub (qGrid d : ℝ) ((d : ℝ) * 2 ^ 64 / 12289)
    have e : (6144 : ℝ) * 2 ^ 64 / 12289 + 6144 / 12289 < 2 ^ 63 + 1 := by norm_num
    linarith
  have : |qGrid d| < 2 ^ 63 + 1 := by exact_mod_cast hq
  omega

/-- Leaf center (`mu_word`): `|b + qGrid d| ≤ |b| + 2^63`. -/
theorem leaf_center_le (b d : ℤ) (hd : |d| ≤ 6144) : |b + qGrid d| ≤ |b| + 2 ^ 63 :=
  (abs_add_le _ _).trans (by linarith [qGrid_le d hd])

/-- Leaf return on a supported offset: `|c − z 2^64| ≤ 20 · 2^64` (paper `B_2`, coordinatewise). -/
theorem leaf_ret_le (c z : ℤ) (hz : z - c / 2 ^ 64 ∈ Math.offsets) : |c - z * 2 ^ 64| ≤ 20 * 2 ^ 64 := by
  simp only [Math.offsets, Finset.mem_Icc] at hz
  have h1 := Int.emod_nonneg c (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
  have h2 := Int.emod_lt_of_pos c (by norm_num : (0 : ℤ) < 2 ^ 64)
  have h3 := Int.ediv_mul_add_emod c (2 ^ 64)
  set I := c / 2 ^ 64
  set C := c % 2 ^ 64
  have e : c - z * 2 ^ 64 = C - (z - I) * 2 ^ 64 := by rw [← h3]; ring
  rw [e, abs_le]
  constructor <;> nlinarith

end Raw2

/-! ### Ingredients of the walk proof (online.tex) -/

section WalkIngredients
open FalconQ64.Spec.Walk FalconQ64.Math.WalkError

/-- `B_k`: return-norm bound after `k` levels above the leaves (`B_0 = 30`, `B_{k+1} = 9B_k/4 + 1`). -/
noncomputable def chainB (k : ℕ) : ℝ := (fun B : ℝ => 9 * B / 4 + 1)^[k] 30

theorem chainB_zero : chainB 0 = 30 := rfl

theorem chainB_succ (k : ℕ) : chainB (k + 1) = 9 * chainB k / 4 + 1 :=
  Function.iterate_succ_apply' _ _ _

theorem chainB_nonneg (k : ℕ) : 0 ≤ chainB k := by
  induction k with
  | zero => rw [chainB_zero]; norm_num
  | succ k ih => rw [chainB_succ]; linarith

theorem chainB_le8 (k : ℕ) (hk : k ≤ 8) : chainB k ≤ 20230 := by
  interval_cases k <;> norm_num [chainB_succ, chainB_zero]

theorem chainB_le9 (k : ℕ) (hk : k ≤ 9) : chainB k ≤ 45519 := by
  interval_cases k <;> norm_num [chainB_succ, chainB_zero]

/-- `|l.getD i 0|` inherits a bound of the members. -/
theorem getD_abs_le (l : List ℤ) (i : ℕ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ x ∈ l, |(x : ℝ)| ≤ B) :
    |((l.getD i 0 : ℤ) : ℝ)| ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => simpa using hB
  | some x => exact h x (List.mem_of_getElem? hx)

theorem tauR_lt : tauR < 1 / 2 ^ 64 := by
  unfold tauR uR
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact div_lt_self (by positivity) h2

/-- A sine word within `τ` of a sine is at most `2^64`. -/
theorem sine_word_le (w : ℕ → ℕ) (j : ℕ) (h : Cert.Online.sinErr w j ≤ tauR) : |(w j : ℤ)| ≤ 2 ^ 64 := by
  unfold Cert.Online.sinErr at h
  have hs := Real.sin_le_one (Real.pi * (Spec.KeyDomain.bitRev 9 j : ℝ) / 1024)
  have hl := tauR_lt
  have h1 : (w j : ℝ) / 2 ^ 64 < 1 + 1 / 2 ^ 64 := by have := (abs_le.1 h).2; linarith
  have h2 : (w j : ℝ) < 2 ^ 64 + 1 := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)).1 h1
    have e : (1 + 1 / 2 ^ 64 : ℝ) * 2 ^ 64 = 2 ^ 64 + 1 := by field_simp
    linarith
  have h3 : (w j : ℤ) < 2 ^ 64 + 1 := by exact_mod_cast h2
  rw [abs_of_nonneg (by positivity)]
  omega

/-- The certificate parameters used for the word ranges. -/
noncomputable abbrev wP (n : ℕ) : Cert.Online.Params := (Cert.Online.certParams n).toParams

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Spec.KeyDomain.Poly n} {h : Fin n → ℕ}
  {t : Spec.Storage.ExpandedKey}

theorem wP_logn (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) :
    2 ^ (wP n).logn = n ∧ Nat.log2 n = (wP n).logn ∧ ((wP n).logn = 9 ∨ (wP n).logn = 10) ∧
      t.n = n := by
  obtain ⟨htn, hn⟩ := key_n hS
  have hl := (certParams_valid hS).logn
  refine ⟨hl.1, ?_, ?_, htn⟩
  · have : Nat.log2 (2 ^ (wP n).logn) = (wP n).logn := Nat.log2_two_pow
    rw [hl.1] at this; exact this
  · rcases hn with rfl | rfl
    · left; rfl
    · right; rfl

theorem wP_omega (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (lm : ℕ)
    (h1 : 2 ≤ lm) (h2 : lm ≤ (wP n).logn) : (wP n).omega lm ≤ tauR := by
  obtain ⟨-, hn⟩ := key_n hS
  rcases hn with rfl | rfl
  · have h9 : lm ≤ 9 := h2
    show Cert.Online.fr ((Cert.Online.omegaList.take 8).getD (lm - 2) (0, 1)) ≤ tauR
    have : (Cert.Online.omegaList.take 8).getD (lm - 2) (0, 1) =
        Cert.Online.omegaList.getD (lm - 2) (0, 1) := by interval_cases lm <;> rfl
    rw [this]; exact Cert.Online.omegaList_le_tau lm h1 (by omega)
  · have h10 : lm ≤ 10 := h2
    exact Cert.Online.omegaList_le_tau lm h1 h10

theorem wP_ell (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (lm : ℕ)
    (h1 : 2 ≤ lm) (h2 : lm ≤ (wP n).logn) : 0 ≤ (wP n).ell (2 ^ lm) ∧ (wP n).ell (2 ^ lm) ≤ 1 := by
  obtain ⟨-, hn⟩ := key_n hS
  have := (Cert.Online.online_table n hn).2.2.2.2.2.2 lm h1 h2
  exact ⟨ell_nonneg (wP n) (certParams_valid hS) _, this.le⟩

theorem wP_sine (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (lm : ℕ)
    (h1 : 2 ≤ lm) (h2 : lm ≤ (wP n).logn) :
    ∀ q ∈ Cert.Online.rotPairs lm, |(S.sine q.1 : ℤ)| ≤ 2 ^ 64 ∧ |(S.sine q.2 : ℤ)| ≤ 2 ^ 64 := by
  intro q hq
  have hom := (certParams_valid hS).omega lm h1 h2 q hq
  have hw := wP_omega hS lm h1 h2
  have e1 : Cert.Online.sinErr S.sine q.1 ≤ tauR :=
    (le_hyp_left _ _ (abs_nonneg _)).trans (hom.trans hw)
  have e2 : Cert.Online.sinErr S.sine q.2 ≤ tauR := by
    have := le_hyp_left (Cert.Online.sinErr S.sine q.2) (Cert.Online.sinErr S.sine q.1) (abs_nonneg _)
    rw [hyp_comm] at this; exact this.trans (hom.trans hw)
  exact ⟨sine_word_le _ _ e1, sine_word_le _ _ e2⟩

theorem setup_slope (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (j : ℕ)
    (h1 : 1 ≤ j) (h2 : j < 512) : |S.slope (if swapped S j then j ^^^ 1 else j)| ≤ 2 ^ 64 := by
  have hw := (hS.projection j h1 h2).1
  unfold Cert.Projection.slopeB Cert.Projection.slopeNum at hw
  split_ifs with hsw
  · have hd : Cert.Projection.direct S.slope j = false := by
      unfold swapped at hsw
      simp only [Cert.Projection.direct, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]
      rcases hsw with h | h
      · left; exact h
      · right; exact h
    rw [hd] at hw
    simp only [Bool.false_eq_true, ↓reduceIte] at hw
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_one (by positivity)] at hw
    exact_mod_cast hw
  · unfold swapped at hsw; push_neg at hsw; rw [abs_le]; exact ⟨hsw.1, hsw.2⟩

theorem setup_node (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (d p i : ℕ) :
    |nodeWord t d p i| ≤ 2 ^ 64 := by
  have hG := hS.guarantee
  have hsc := Math.Walk.nodeWord_scale t d p i
  have hns : 0 < FalconQ64.Math.nodeScale t.compact := by unfold FalconQ64.Math.nodeScale; split_ifs <;> positivity
  have hb : |((t.nodes.getD (Spec.Storage.nodeSlot t.logn d p i) 0 : ℤ) : ℝ)| ≤ FalconQ64.Math.nodeScale t.compact :=
    getD_abs_le _ _ _ hns.le (fun x hx => by
      have := hG.node_magnitude x hx; rw [hG.compact_eq]; exact this.le)
  have : |(nodeWord t d p i : ℝ)| / 2 ^ 64 ≤ 1 := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), ← abs_div, hsc, abs_div,
      abs_of_pos hns, div_le_one hns]
    exact hb
  rw [div_le_one (by positivity)] at this
  exact_mod_cast this

theorem setup_root (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (i : ℕ) :
    |(rootWord t i : ℝ)| ≤ 19139 * 2 ^ 64 := by
  have hG := hS.guarantee
  obtain ⟨-, hn⟩ := key_n hS
  have hrm : FalconQ64.Math.Theorem1.rootMagnitude n ≤ 19139 := by
    unfold FalconQ64.Math.Theorem1.rootMagnitude; split_ifs <;> norm_num
  exact getD_abs_le _ _ _ (by positivity) (fun x hx => by
    have := hG.root_magnitude x hx; nlinarith)

/-- The stored standard deviation of a leaf slot is at least `1.27` (Theorem `thm:admission`). -/
theorem setup_sigma (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (i : ℕ)
    (hi : i < n) : (127 : ℝ) / 100 ≤ 2 ^ 64 / (t.leaves.getD i 0 : ℝ) :=
  (hS.guarantee.sigma_range i hi).1

end WalkIngredients

/-- A supported integer is within 20 of the real center. -/
theorem resid_le (c z : ℤ) (hz : z - c / 2 ^ 64 ∈ Math.offsets) :
    |(z : ℝ) - (c : ℝ) / 2 ^ 64| ≤ 20 := by
  simp only [Math.offsets, Finset.mem_Icc] at hz
  have h3 := Int.ediv_mul_add_emod c (2 ^ 64)
  have h1 := Int.emod_nonneg c (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
  have h2 := Int.emod_lt_of_pos c (by norm_num : (0 : ℤ) < 2 ^ 64)
  set I := c / 2 ^ 64
  set C := c % 2 ^ 64
  have hc : (c : ℝ) = I * 2 ^ 64 + C := by rw [← h3]; push_cast; ring
  have hC0 : (0 : ℝ) ≤ C := by exact_mod_cast h1
  have hC1 : (C : ℝ) < 2 ^ 64 := by exact_mod_cast h2
  have e1 : (-19 : ℝ) ≤ z - I := by exact_mod_cast hz.1
  have e2 : (z : ℝ) - I ≤ 20 := by exact_mod_cast hz.2
  rw [hc, add_div, mul_div_assoc, div_self (by positivity), mul_one, abs_le]
  have : (C : ℝ) / 2 ^ 64 < 1 := by rw [div_lt_one (by positivity)]; exact hC1
  have : 0 ≤ (C : ℝ) / 2 ^ 64 := by positivity
  constructor <;> linarith

/-- A circuit expression at standardized residuals bounded by `X ≥ 1` is at most `weight · X`. -/
theorem expr_le_weight {m : ℕ} (e : Spec.ErrorCircuit.Expr m) (he : e.WF) (y : Fin m → ℝ) (X : ℝ)
    (hX : 1 ≤ X) (hy : ∀ i, |y i| ≤ X) :
    e.eval (Fin.cons 1 y) ≤ Spec.ErrorCircuit.Pair.weight e.pair * X := by
  obtain ⟨-, a, ha, hsum, hF⟩ := Math.ErrorCircuit.majorant_sound e he
  obtain ⟨-, -, -, hp0, hp1⟩ := Math.ErrorCircuit.pair_spec e he
  have hF0 := Math.ErrorCircuit.eval_nonneg e he (Fin.cons 1 y)
  set w := Spec.ErrorCircuit.Pair.weight e.pair
  have hw : 0 ≤ w := add_nonneg hp0 hp1
  have hS : ∑ i, a i * y i ^ 2 ≤ Spec.ErrorCircuit.Pair.trace e.pair * X ^ 2 := by
    rw [← hsum, Finset.sum_mul]
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (ha i)
    have := hy i; rw [abs_le] at this; nlinarith
  have h := (hF y).trans (add_le_add le_rfl hS)
  unfold Spec.ErrorCircuit.Pair.intercept Spec.ErrorCircuit.Pair.trace at h
  have h2 : e.eval (Fin.cons 1 y) ^ 2 ≤ (w * X) ^ 2 := by
    have : w * e.pair.1 ≤ w * e.pair.1 * X ^ 2 := le_mul_of_one_le_right (mul_nonneg hw hp0) (by nlinarith)
    calc _ ≤ w * e.pair.1 + w * e.pair.2 * X ^ 2 := h
      _ ≤ w * e.pair.1 * X ^ 2 + w * e.pair.2 * X ^ 2 := by linarith
      _ = (w * X) ^ 2 := by unfold w Spec.ErrorCircuit.Pair.weight; ring
  nlinarith [mul_nonneg hw (by linarith : (0:ℝ) ≤ X)]

/-! ### Norm helpers and the subtree induction -/

section WalkInduction
open FalconQ64.Spec.Walk FalconQ64.Math.WalkError

theorem wnorm_pm (m : ℕ) (a b : WalkPoly ℤ) (s : Bool) :
    wnorm m (fun i => if s then a i - b i else a i + b i) ≤ wnorm m a + wnorm m b := by
  unfold wnorm
  cases s
  · have e : toR (fun i => if false = true then a i - b i else a i + b i) =
        fun i => toR a i + toR b i := by
      funext i; simp [toR]; ring
    rw [e]; exact wR_add_le m _ _
  · have e : toR (fun i => if true = true then a i - b i else a i + b i) =
        fun i => toR a i + (fun j => -toR b j) i := by
      funext i; simp [toR]; ring
    rw [e]; refine (wR_add_le m _ _).trans ?_; rw [wR_neg]

theorem wnorm_le_dist (m : ℕ) (x : WalkPoly ℤ) (y : WalkPoly ℝ) :
    wnorm m x ≤ wnormR m y + wdist m x y := wR_sub_le m (toR x) y

theorem raw_of_norm (m : ℕ) (hm : 0 < m) (x : WalkPoly ℤ) (N : ℝ) (hN : wnorm m x ≤ N) (i : ℕ)
    (hi : i < m) : (|x i| : ℝ) ≤ kappaM m * N * 2 ^ 64 := by
  have h := coord_le_kappa m hm (toR x) i hi
  have hk : 0 ≤ kappaM m := Real.sqrt_nonneg _
  unfold toR at h
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)] at h
  have : kappaM m * wnormR m (toR x) ≤ kappaM m * N := mul_le_mul_of_nonneg_left hN hk
  unfold toR at this
  push_cast at h ⊢
  nlinarith

theorem ceil_facts {r : ℝ} {x : ℤ} (h : (|x| : ℝ) ≤ r) : |x| ≤ ⌈r⌉ ∧ ((⌈r⌉ : ℤ) : ℝ) < r + 1 :=
  ⟨by exact_mod_cast h.trans (Int.le_ceil r), Int.ceil_lt_add_one r⟩

theorem kappa_two : kappaM 2 = 1 := by unfold kappaM; norm_num

theorem wnorm_two (x : WalkPoly ℤ) :
    wnorm 2 x = Real.sqrt (((x 0 : ℝ) / 2 ^ 64) ^ 2 + ((x 1 : ℝ) / 2 ^ 64) ^ 2) := by
  unfold wnorm wnormR toR
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat]
  rw [show (2 : ℝ) / 2 = 1 by norm_num, one_mul]

theorem kappa_one_le (k : ℕ) : 1 ≤ kappaM (2 ^ (k + 1)) := by
  unfold kappaM; rw [Real.one_le_sqrt]
  have : (2 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
    push_cast; calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem kappa_mono (k : ℕ) : kappaM (2 ^ (k + 1)) ≤ kappaM (2 ^ (k + 2)) := by
  unfold kappaM; apply Real.sqrt_le_sqrt; push_cast
  have : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
  rw [pow_succ (2 : ℝ) (k + 1)]; linarith

theorem kappa_step (k : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    kappaM (2 ^ (k + 1)) * (7 * H / 5) ≤ kappaM (2 ^ (k + 2)) * H := by
  have := kappa_split ((2 ^ (k + 2) : ℕ) : ℝ) (by positivity) H hH
  unfold kappaM
  have e : (((2 ^ (k + 1) : ℕ) : ℝ) / 2) = ((2 ^ (k + 2) : ℕ) : ℝ) / 4 := by
    push_cast; rw [pow_succ (2 : ℝ) (k + 1)]; ring
  rw [e]; exact this

/-- The traversal step of a visit from its slot and coordinate (the walk's leaf: position `pos`, local
steps `2(n/2 − 1 − pos)` and `+1`, the second coordinate is `j + n/2`). -/
def stepOf (n : ℕ) (tree : Bool) (v : Visit ℤ) : ℕ :=
  2 * (n / 2 - 1 - (if tree then v.slot - n / 2 else v.slot)) + (if v.coord < n / 2 then 0 else 1)

theorem leafCoord_lt (n p : ℕ) (hn : n = 2 ^ Nat.log2 n) (h1 : 1 ≤ Nat.log2 n) :
    leafCoord n p < n / 2 := by
  have := Math.Gram.bitRev_lt (leafLevel n) p
  unfold leafCoord
  have e : 2 ^ leafLevel n = n / 2 := by
    unfold leafLevel
    obtain ⟨L, hL⟩ : ∃ L, Nat.log2 n = L + 1 := ⟨Nat.log2 n - 1, by omega⟩
    rw [hL] at hn ⊢; rw [hn, pow_succ]; simp
  rw [← e]; exact this

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Spec.KeyDomain.Poly n} {h : Fin n → ℕ}
  {t : Spec.Storage.ExpandedKey}

set_option maxHeartbeats 4000000 in
/-- The subtree induction (online.tex): at a node `k` levels above the leaves,
with input norm `≤ H` (`H ≥ 2^18`) and `κ_m H ≤ K`, and supported offsets at its leaves, the
return norm is at most `B_k` and every value passed to `word`/`pack` is at most `4K·2^64 + 4`. -/
theorem subtree_word (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (res : ℕ → ℤ) (hres : ∀ j, |res j| ≤ 6144) (tree : Bool) (zl : History) (K : ℝ) :
    ∀ (k d p : ℕ) (tin : WalkPoly ℤ) (H : ℝ), k + 1 + d = Nat.log2 n → p < 2 ^ d → 2 ^ 18 ≤ H →
      wnorm (2 ^ (k + 1)) tin ≤ H → kappaM (2 ^ (k + 1)) * H ≤ K →
      (∀ v ∈ (walkTree (fxArith S t) n tree res zl k d p tin).visits,
        zl (stepOf n tree v) - v.center / 2 ^ 64 ∈ Math.offsets) →
      wnorm (2 ^ (k + 1)) (walkTree (fxArith S t) n tree res zl k d p tin).ret ≤ chainB k ∧
      ∀ v ∈ (walkTree (fxArith S t) n tree res zl k d p tin).temps, (|v| : ℝ) ≤ 4 * K * 2 ^ 64 + 4 := by
  obtain ⟨hpw, hlog, hl910, htn⟩ := wP_logn hS
  have hn2 : n = 2 ^ Nat.log2 n := by rw [hlog, hpw]
  have hlog1 : 1 ≤ Nat.log2 n := by rw [hlog]; rcases hl910 with h9 | h9 <;> omega
  have hlog10 : Nat.log2 n ≤ 10 := by rw [hlog]; rcases hl910 with h9 | h9 <;> omega
  have hτ := tauR_bounds
  intro k
  induction k with
  | zero =>
    intro d p tin H hk hp hH hT hK hoff
    rw [show (2 : ℕ) ^ (0 + 1) = 2 from rfl] at hT hK ⊢
    have hK0 : H ≤ K := by rw [kappa_two] at hK; linarith
    have hjl := leafCoord_lt n p hn2 hlog1
    simp only [walkTree] at hoff ⊢
    have ho0 := hoff _ List.mem_cons_self
    have ho1 := hoff _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hs0 : stepOf n tree ⟨leafCoord n p, if tree then n / 2 + p else p,
        (fxArith S t).center (tin 0) (res (leafCoord n p))⟩ = 2 * (n / 2 - 1 - p) := by
      unfold stepOf; cases tree <;> simp [hjl]
    have hs1 : stepOf n tree ⟨leafCoord n p + n / 2, if tree then n / 2 + p else p,
        (fxArith S t).center (tin 1) (res (leafCoord n p + n / 2))⟩ = 2 * (n / 2 - 1 - p) + 1 := by
      unfold stepOf; cases tree <;> simp
    simp only [hs0, hs1] at ho0 ho1
    set c0 := (fxArith S t).center (tin 0) (res (leafCoord n p))
    set c1 := (fxArith S t).center (tin 1) (res (leafCoord n p + n / 2))
    have hr0 := leaf_ret_le c0 (zl (2 * (n / 2 - 1 - p))) ho0
    have hr1 := leaf_ret_le c1 (zl (2 * (n / 2 - 1 - p) + 1)) ho1
    have ht0 := raw_of_norm 2 (by norm_num) tin H hT 0 (by norm_num)
    have ht1 := raw_of_norm 2 (by norm_num) tin H hT 1 (by norm_num)
    rw [kappa_two] at ht0 ht1
    have hc0 := leaf_center_le (tin 0) (res (leafCoord n p)) (hres _)
    have hc1 := leaf_center_le (tin 1) (res (leafCoord n p + n / 2)) (hres _)
    have hc0r : (|c0| : ℝ) ≤ |(tin 0 : ℝ)| + 2 ^ 63 := by exact_mod_cast hc0
    have hc1r : (|c1| : ℝ) ≤ |(tin 1 : ℝ)| + 2 ^ 63 := by exact_mod_cast hc1
    have hr0r : (|(fxArith S t).ret c0 (zl (2 * (n / 2 - 1 - p)))| : ℝ) ≤ 20 * 2 ^ 64 := by
      exact_mod_cast hr0
    have hr1r : (|(fxArith S t).ret c1 (zl (2 * (n / 2 - 1 - p) + 1))| : ℝ) ≤ 20 * 2 ^ 64 := by
      exact_mod_cast hr1
    refine ⟨?_, ?_⟩
    · rw [chainB_zero, wnorm_two]
      have a0 : |(((fxArith S t).ret c0 (zl (2 * (n / 2 - 1 - p))) : ℤ) : ℝ) / 2 ^ 64| ≤ 20 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
        push_cast at hr0r ⊢; linarith
      have a1 : |(((fxArith S t).ret c1 (zl (2 * (n / 2 - 1 - p) + 1)) : ℤ) : ℝ) / 2 ^ 64| ≤ 20 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
        push_cast at hr1r ⊢; linarith
      exact leaf_return_le _ _ a0 a1
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      have hK1 : (1 : ℝ) ≤ K := by linarith
      rcases hv with rfl | rfl | rfl | rfl
      · push_cast at hc0r ht0 ⊢; nlinarith
      · push_cast at hc1r ht1 ⊢; nlinarith
      · push_cast at hr0r ⊢; nlinarith
      · push_cast at hr1r ⊢; nlinarith
  | succ k ih =>
    intro d p tin H hk hp hH hT hK hoff
    rw [show k + 1 + 1 = k + 2 from rfl] at hT hK ⊢
    have hk8 : k ≤ 8 := by omega
    have hlm : 2 ≤ k + 2 := by omega
    have hlmP : k + 2 ≤ (wP n).logn := by omega
    have hlm10 : k + 2 ≤ 10 := by omega
    have hrot := (certParams_valid hS).omega (k + 2) hlm hlmP
    have hω := wP_omega hS (k + 2) hlm hlmP
    obtain ⟨hℓ0, hℓ1⟩ := wP_ell hS (k + 2) hlm hlmP
    have hsine := wP_sine hS (k + 2) hlm hlmP
    have hhalf := pow_half' k
    have h4 : 4 ≤ 2 ^ (k + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) hlm
    have hB := chainB_le8 k hk8
    have hB0 := chainB_nonneg k
    have hH0 : 0 ≤ H := by linarith
    have hκ1 := kappa_one_le k
    have hκm := kappa_mono k
    have hκs := kappa_step k H hH0
    simp only [walkTree] at hoff ⊢
    set st := (fxArith S t).split (2 ^ (k + 2)) tin with hst
    set R := walkTree (fxArith S t) n tree res zl k (d + 1) (2 * p + 1) st.2 with hR
    set ps := (if tree then 2 ^ d - 1 - p else p) with hps
    set corr := (fxArith S t).correct (2 ^ (k + 2)) d ps R.ret with hcorr
    set tL : WalkPoly ℤ := (fun i => if tree then (fxArith S t).sub (st.1 i) (corr i)
      else (fxArith S t).add (st.1 i) (corr i)) with htL
    set L := walkTree (fxArith S t) n tree res zl k (d + 1) (2 * p) tL with hL
    set rL : WalkPoly ℤ := (fun i => if tree then (fxArith S t).add (L.ret i) (corr i)
      else (fxArith S t).sub (L.ret i) (corr i)) with hrL
    -- norms of the split
    have iso := (exSplit_isometry (2 ^ (k + 2)) h4 ⟨_, rfl⟩ (toR tin)).1
    rw [hhalf] at iso
    have hex1 : wnormR (2 ^ (k + 1)) (exSplit (2 ^ (k + 2)) (toR tin)).1 ≤ wnorm (2 ^ (k + 2)) tin := by
      have := wnormR_nonneg (2 ^ (k + 1)) (exSplit (2 ^ (k + 2)) (toR tin)).2
      have := wnormR_nonneg (2 ^ (k + 1)) (exSplit (2 ^ (k + 2)) (toR tin)).1
      have hT0 : 0 ≤ wnorm (2 ^ (k + 2)) tin := wnormR_nonneg _ _
      unfold wnorm at hT0 ⊢; nlinarith
    have hex2 : wnormR (2 ^ (k + 1)) (exSplit (2 ^ (k + 2)) (toR tin)).2 ≤ wnorm (2 ^ (k + 2)) tin := by
      have := wnormR_nonneg (2 ^ (k + 1)) (exSplit (2 ^ (k + 2)) (toR tin)).2
      have := wnormR_nonneg (2 ^ (k + 1)) (exSplit (2 ^ (k + 2)) (toR tin)).1
      have hT0 : 0 ≤ wnorm (2 ^ (k + 2)) tin := wnormR_nonneg _ _
      unfold wnorm at hT0 ⊢; nlinarith
    have sp := fxSplit_error S (wP n) (k + 2) hlm hlm10 hrot tin
    rw [hhalf] at sp
    have hst1 : wnorm (2 ^ (k + 1)) st.1 ≤ wnorm (2 ^ (k + 2)) tin + tauR :=
      (wnorm_le_dist _ _ _).trans (add_le_add hex1 sp.1)
    have hst2 : wnorm (2 ^ (k + 1)) st.2 ≤ wnorm (2 ^ (k + 2)) tin + tauR * wnorm (2 ^ (k + 2)) tin +
        2 * tauR := by
      have h0 : wnorm (2 ^ (k + 1)) st.2 ≤ _ := (wnorm_le_dist _ st.2 _).trans (add_le_add hex2 sp.2)
      have hT0 : 0 ≤ wnorm (2 ^ (k + 2)) tin := wnormR_nonneg _ _
      nlinarith [mul_le_mul_of_nonneg_right hω hT0]
    obtain ⟨ci1, ci2⟩ := child_inputs H hH
    have hTH : wnorm (2 ^ (k + 2)) tin ≤ H := hT
    -- odd child
    have hH1 : (2 : ℝ) ^ 18 ≤ 7 * H / 5 := by linarith
    have hK1 : kappaM (2 ^ (k + 1)) * (7 * H / 5) ≤ K := hκs.trans hK
    have hst2' : wnorm (2 ^ (k + 1)) st.2 ≤ 7 * H / 5 := by
      have : tauR * wnorm (2 ^ (k + 2)) tin ≤ tauR * H := mul_le_mul_of_nonneg_left hTH hτ.1
      linarith
    have hoffR : ∀ v ∈ R.visits, zl (stepOf n tree v) - v.center / 2 ^ 64 ∈ Math.offsets :=
      fun v hv => hoff v (List.mem_append_left _ hv)
    obtain ⟨hRret, hRtemps⟩ := ih (d + 1) (2 * p + 1) st.2 (7 * H / 5) (by omega) (by
      rw [pow_succ]; omega) hH1 hst2' hK1 hoffR
    -- correction
    have hps' : ps < 2 ^ d := by rw [hps]; split_ifs <;> omega
    have hdn : 2 ^ (k + 2) = n / 2 ^ d := by
      have e : n = 2 ^ (k + 2) * 2 ^ d := by
        rw [← pow_add, show k + 2 + d = Nat.log2 n by omega]; exact hn2
      rw [e, Nat.mul_div_cancel _ (by positivity)]
    have ce := fxCorrect_error hS (wP n) (certParams_valid hS) (k + 2) d ps hlm hdn hps' R.ret (toR R.ret)
    rw [hhalf] at ce
    have hcorrN : wnorm (2 ^ (k + 1)) corr ≤ chainB k + 2 * tauR := by
      have h1 : wnorm (2 ^ (k + 1)) corr ≤ _ := (wnorm_le_dist _ corr _).trans (add_le_add ce.2 ce.1)
      have hlb : (wP n).ell (2 ^ (k + 2)) * wnormR (2 ^ (k + 1)) (toR R.ret) ≤ chainB k := by
        have : wnormR (2 ^ (k + 1)) (toR R.ret) ≤ chainB k := hRret
        nlinarith [wnormR_nonneg (2 ^ (k + 1)) (toR R.ret)]
      have hite : tauR * (1 + (if k + 2 = 2 then 0 else (wP n).ell (2 ^ (k + 2)))) ≤ 2 * tauR := by
        split_ifs <;> nlinarith
      linarith
    -- even child
    have htLN : wnorm (2 ^ (k + 1)) tL ≤ 7 * H / 5 := by
      have := wnorm_pm (2 ^ (k + 1)) st.1 corr tree
      have e : tL = (fun i => if tree then st.1 i - corr i else st.1 i + corr i) := rfl
      rw [e]
      have hB16 : chainB k ≤ 2 ^ 16 := by linarith
      linarith
    have hoffL : ∀ v ∈ L.visits, zl (stepOf n tree v) - v.center / 2 ^ 64 ∈ Math.offsets :=
      fun v hv => hoff v (List.mem_append_right _ hv)
    obtain ⟨hLret, hLtemps⟩ := ih (d + 1) (2 * p) tL (7 * H / 5) (by omega) (by
      rw [pow_succ]; omega) hH1 htLN hK1 hoffL
    -- return of the node
    have hrLN : wnorm (2 ^ (k + 1)) rL ≤ 2 * chainB k + 2 * tauR := by
      have := wnorm_pm (2 ^ (k + 1)) L.ret corr (!tree)
      have e : rL = (fun i => if (!tree) = true then L.ret i - corr i else L.ret i + corr i) := by
        funext i; cases tree <;> rfl
      rw [e]; linarith
    have me := fxMerge_error S (wP n) (k + 2) hlm hlm10 hrot rL R.ret
    rw [hhalf] at me
    have miso := exMerge_isometry (2 ^ (k + 2)) h4 ⟨_, rfl⟩ (toR rL) (toR R.ret)
    rw [hhalf] at miso
    refine ⟨?_, ?_⟩
    · rw [chainB_succ]
      have hm1 := wnorm_le_dist (2 ^ (k + 2)) (fxMerge S (2 ^ (k + 2)) rL R.ret)
        (exMerge (2 ^ (k + 2)) (toR rL) (toR R.ret))
      have hsq : wnormR (2 ^ (k + 2)) (exMerge (2 ^ (k + 2)) (toR rL) (toR R.ret)) ≤
          Real.sqrt ((2 * chainB k + 2 * tauR) ^ 2 + chainB k ^ 2) := by
        rw [← Real.sqrt_sq (wnormR_nonneg _ _), miso]
        apply Real.sqrt_le_sqrt
        have a1 := wnormR_nonneg (2 ^ (k + 1)) (toR rL)
        have a2 := wnormR_nonneg (2 ^ (k + 1)) (toR R.ret)
        have b1 : wnormR (2 ^ (k + 1)) (toR rL) ≤ 2 * chainB k + 2 * tauR := hrLN
        have b2 : wnormR (2 ^ (k + 1)) (toR R.ret) ≤ chainB k := hRret
        nlinarith
      have hite : (if k + 2 = 2 then tauR else 2 * tauR) ≤ 2 * tauR := by split_ifs <;> linarith
      have hom : (wP n).omega (k + 2) * wnorm (2 ^ (k + 1)) R.ret ≤ tauR * chainB k :=
        mul_le_mul hω hRret (wnormR_nonneg _ _) hτ.1
      have hstep := return_step (chainB k) hB0
      show wnorm (2 ^ (k + 2)) (fxMerge S (2 ^ (k + 2)) rL R.ret) ≤ _
      linarith [me]
    · intro v hv
      have hK0 : 0 ≤ K := le_trans (mul_nonneg (Real.sqrt_nonneg _) hH0) hK
      have hκ0 : 0 ≤ kappaM (2 ^ (k + 1)) := Real.sqrt_nonneg _
      have hκBK : kappaM (2 ^ (k + 1)) * (4 * chainB k + 2 * tauR) ≤ K := by
        have : 4 * chainB k + 2 * tauR ≤ H := by linarith
        calc _ ≤ kappaM (2 ^ (k + 2)) * H :=
              mul_le_mul hκm this (by linarith) (le_trans (by norm_num) hκ1 |>.trans hκm)
          _ ≤ K := hK
      simp only [List.mem_append, List.mem_map, List.mem_range] at hv
      rcases hv with (((((hv | hv) | hv) | hv) | hv) | hv) | hv
      · -- split
        have hr : ∀ j < 2 ^ (k + 2), (|tin j| : ℝ) ≤ kappaM (2 ^ (k + 2)) * H * 2 ^ 64 :=
          fun j hj => raw_of_norm _ (by positivity) tin H hT j hj
        have hA : ∀ j < 2 ^ (k + 2), |tin j| ≤ ⌈kappaM (2 ^ (k + 2)) * H * 2 ^ 64⌉ :=
          fun j hj => (ceil_facts (hr j hj)).1
        have hv' := split_temps_le S (k + 2) hlm tin _ hA hsine v hv
        have hc := Int.ceil_lt_add_one (kappaM (2 ^ (k + 2)) * H * 2 ^ 64)
        have hv'' : (|v| : ℝ) ≤ 4 * ((⌈kappaM (2 ^ (k + 2)) * H * 2 ^ 64⌉ : ℤ) : ℝ) := by
          exact_mod_cast hv'
        nlinarith
      · exact hRtemps v hv
      · -- correction
        have hr : ∀ j < 2 ^ (k + 2) / 2, (|R.ret j| : ℝ) ≤ kappaM (2 ^ (k + 1)) * chainB k * 2 ^ 64 :=
          fun j hj => raw_of_norm _ (by positivity) R.ret _ hRret j (by rw [hhalf] at hj; exact hj)
        have hA := fun j hj => (ceil_facts (hr j hj)).1
        have hslope : ∀ j, 2 ^ (k + 2) / 4 ≤ j → j < 2 ^ (k + 2) / 2 →
            |S.slope (if swapped S j then j ^^^ 1 else j)| ≤ 2 ^ 64 := by
          intro j h1 h2
          have h1' : 1 ≤ 2 ^ (k + 2) / 4 := by omega
          have h2' : 2 ^ (k + 2) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hlm10
          exact setup_slope hS j (by omega) (by omega)
        have hv' := correct_temps_le S t (k + 2) d ps hlm R.ret _ hA hslope (setup_node hS d ps) v hv
        have hc := Int.ceil_lt_add_one (kappaM (2 ^ (k + 1)) * chainB k * 2 ^ 64)
        have hv'' : (|v| : ℝ) ≤ 2 * ((⌈kappaM (2 ^ (k + 1)) * chainB k * 2 ^ 64⌉ : ℤ) : ℝ) := by
          exact_mod_cast hv'
        nlinarith
      · -- even child input values
        obtain ⟨i, hi, rfl⟩ := hv
        have := raw_of_norm _ (by positivity) tL _ htLN i hi
        nlinarith
      · exact hLtemps v hv
      · -- even child return plus correction
        obtain ⟨i, hi, rfl⟩ := hv
        have := raw_of_norm _ (by positivity) rL _ hrLN i hi
        nlinarith
      · -- merge
        have h0 : ∀ j < 2 ^ (k + 2) / 2, (|rL j| : ℝ) ≤
            kappaM (2 ^ (k + 1)) * (2 * chainB k + 2 * tauR) * 2 ^ 64 :=
          fun j hj => raw_of_norm _ (by positivity) rL _ hrLN j (by rw [hhalf] at hj; exact hj)
        have h1 : ∀ j < 2 ^ (k + 2) / 2, (|R.ret j| : ℝ) ≤ kappaM (2 ^ (k + 1)) * chainB k * 2 ^ 64 :=
          fun j hj => raw_of_norm _ (by positivity) R.ret _ hRret j (by rw [hhalf] at hj; exact hj)
        have hA0 := fun j hj => (ceil_facts (h0 j hj)).1
        have hA1 := fun j hj => (ceil_facts (h1 j hj)).1
        have hv' := merge_temps_le S (k + 2) hlm rL R.ret _ _ hA0 hA1 hsine v hv
        have hc0 := Int.ceil_lt_add_one (kappaM (2 ^ (k + 1)) * (2 * chainB k + 2 * tauR) * 2 ^ 64)
        have hc1 := Int.ceil_lt_add_one (kappaM (2 ^ (k + 1)) * chainB k * 2 ^ 64)
        have hv'' : (|v| : ℝ) ≤ ((⌈kappaM (2 ^ (k + 1)) * (2 * chainB k + 2 * tauR) * 2 ^ 64⌉ : ℤ) : ℝ) +
            2 * ((⌈kappaM (2 ^ (k + 1)) * chainB k * 2 ^ 64⌉ : ℤ) : ℝ) := by exact_mod_cast hv'
        nlinarith

end WalkInduction

/-! ### The walk on supported paths (over `Spec/Walk.lean`)

`walk (fxArith S t) t.n tg z` is the virtual fixed-point traversal (Q64 integers, no wrap) of the
expanded key `t` with public tables `S` on the history `z`; `WalkOut.temps` lists every value the
code passes through `fixed::word` / `pack` (the "range obligations" of `Spec/Walk.lean`); `cFx`
are the virtual centers in traversal order; `machineZ` is the integer the code stores (masked when `intRangeOk` fails). -/

open FalconQ64.Spec.Walk in
/-- Supported history: at every traversal step the integer minus the integer part of the virtual
center (`⌊c/2^64⌋` = `Int.ediv`) is one of the forty sampler offsets. By the sampler
specification every byte stream produces such a history (`Spec.trial` returns `(decode w).offset`, `Math.offset_range`). -/
def Supported (S : Tables) (t : Spec.Storage.ExpandedKey) (tg : Target) (z : History) : Prop :=
  ∀ i < 2 * t.n, z i - (cFx S t tg z).getD i 0 / 2 ^ 64 ∈ Math.offsets

/-- The leaf part of `supported_walk_no_overflow` in isolation: for a supported offset the stored
integer `machineZ c z` lies in `[-32767, 32766]` (walk independent). -/
theorem machineZ_range (c z : ℤ) (hz : z - c / 2 ^ 64 ∈ Math.offsets) :
    -32767 ≤ Spec.Walk.machineZ c z ∧ Spec.Walk.machineZ c z ≤ 32766 := by
  simp only [Math.offsets, Finset.mem_Icc] at hz
  unfold Spec.Walk.machineZ Spec.Walk.intRangeOk
  generalize c / 2 ^ 64 = I at hz ⊢
  split_ifs with h <;> omega

section WalkAssembly
open FalconQ64.Spec.Walk FalconQ64.Math.WalkError

theorem walkTree_visits_length {α : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (z : History) : ∀ k d p tin, (walkTree A n tree res z k d p tin).visits.length = 2 ^ (k + 1) := by
  intro k
  induction k with
  | zero => intro d p tin; simp [walkTree]
  | succ k ih => intro d p tin; simp only [walkTree, List.length_append, ih]; ring

theorem leaf_level_eq (L n : ℕ) (hn : n = 2 ^ (L + 1)) : leafLevel n = L := by
  unfold leafLevel; rw [hn, Nat.log2_two_pow]; omega

/-- Visit `i < n` of the right polynomial: slot, coordinate and center (traversal step `i`). -/
theorem right_visit_at {α : Type} (A : Arith α) (L n : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target)
    (z : History) (i : ℕ) (hi : i < n) :
    let v := (walk A n tg z).right.visits.getD i ⟨0, 0, A.zero⟩
    v.slot = stepSlot n i ∧ n + v.coord = stepCoord n i ∧ ((walk A n tg z).centers n).getD i A.zero = v.center := by
  intro v
  have hlen : (walk A n tg z).right.visits.length = n := by
    show (walkTree A n true tg.a1 z (leafLevel n) 0 0 (fun _ => A.zero)).visits.length = n
    rw [walkTree_visits_length, leaf_level_eq L n hn, hn]
  obtain ⟨-, hc⟩ := Math.Walk.walk_visit_coords A L n hn tg z
  obtain ⟨h1, h2⟩ := hc i (by omega)
  have hlm : ((walk A n tg z).right.visits.map (fun w => { w with coord := n + w.coord })).length = n := by
    rw [List.length_map, hlen]
  have hg : ((walk A n tg z).visits n).getD i ⟨0, 0, A.zero⟩ = { v with coord := n + v.coord } := by
    unfold WalkOut.visits
    rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      List.getElem_map, ← List.getD_eq_getElem _ ⟨0, 0, A.zero⟩ (by omega)]
  rw [hg] at h1 h2
  refine ⟨h2, h1, ?_⟩
  unfold WalkOut.centers
  rw [show A.zero = (fun w : Visit α => w.center) ⟨0, 0, A.zero⟩ from rfl, List.getD_map, hg]

/-- Visit `i < n` of the left polynomial (traversal step `n + i`). -/
theorem left_visit_at {α : Type} (A : Arith α) (L n : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target)
    (z : History) (i : ℕ) (hi : i < n) :
    let v := (walk A n tg z).left.visits.getD i ⟨0, 0, A.zero⟩
    v.slot = stepSlot n (n + i) ∧ v.coord = stepCoord n (n + i) ∧
      ((walk A n tg z).centers n).getD (n + i) A.zero = v.center := by
  intro v
  have hlenR : (walk A n tg z).right.visits.length = n := by
    show (walkTree A n true tg.a1 z (leafLevel n) 0 0 (fun _ => A.zero)).visits.length = n
    rw [walkTree_visits_length, leaf_level_eq L n hn, hn]
  have hlenL : (walk A n tg z).left.visits.length = n := by
    show (walkTree A n false tg.a0 (fun s => z (n + s)) (leafLevel n) 0 0
      (A.rootMul (walk A n tg z).right.ret)).visits.length = n
    rw [walkTree_visits_length, leaf_level_eq L n hn, hn]
  obtain ⟨-, hc⟩ := Math.Walk.walk_visit_coords A L n hn tg z
  obtain ⟨h1, h2⟩ := hc (n + i) (by omega)
  have hg : ((walk A n tg z).visits n).getD (n + i) ⟨0, 0, A.zero⟩ = v := by
    unfold WalkOut.visits
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map, hlenR,
      show n + i - n = i by omega]
  rw [hg] at h1 h2
  refine ⟨h2, h1, ?_⟩
  unfold WalkOut.centers
  rw [show A.zero = (fun w : Visit α => w.center) ⟨0, 0, A.zero⟩ from rfl, List.getD_map, hg]

theorem stepOf_right (L n : ℕ) (hn : n = 2 ^ (L + 1)) (i : ℕ) (hi : i < n) (v : Visit ℤ)
    (hs : v.slot = stepSlot n i) (hc : n + v.coord = stepCoord n i) : stepOf n true v = i := by
  have hn2 : n = 2 ^ Nat.log2 n := by rw [hn, Nat.log2_two_pow]
  have hl1 : 1 ≤ Nat.log2 n := by rw [hn, Nat.log2_two_pow]; omega
  have hev : n = 2 * (n / 2) := by rw [hn, pow_succ]; omega
  have hjl := leafCoord_lt n (stepPos n i) hn2 hl1
  unfold stepSlot at hs; unfold stepCoord at hc
  simp only [hi, ↓reduceIte] at hs hc
  unfold stepPos at hs hc hjl
  unfold stepOf
  simp only [↓reduceIte]
  rw [hs]
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h0 <;> rw [h0] at hc <;> simp at hc
  · have : v.coord < n / 2 := by omega
    simp only [this, ↓reduceIte]; omega
  · have : ¬ v.coord < n / 2 := by omega
    simp only [this, ↓reduceIte]; omega

theorem stepOf_left (L n : ℕ) (hn : n = 2 ^ (L + 1)) (i : ℕ) (hi : i < n) (v : Visit ℤ)
    (hs : v.slot = stepSlot n (n + i)) (hc : v.coord = stepCoord n (n + i)) : stepOf n false v = i := by
  have hn2 : n = 2 ^ Nat.log2 n := by rw [hn, Nat.log2_two_pow]
  have hl1 : 1 ≤ Nat.log2 n := by rw [hn, Nat.log2_two_pow]; omega
  have hev : n = 2 * (n / 2) := by rw [hn, pow_succ]; omega
  have hjl := leafCoord_lt n (stepPos n i) hn2 hl1
  have hni : ¬ n + i < n := by omega
  unfold stepSlot at hs; unfold stepCoord at hc
  simp only [hni, ↓reduceIte, show n + i - n = i by omega] at hs hc
  unfold stepPos at hs hc hjl
  unfold stepOf
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hs]
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h0 <;> rw [h0] at hc <;> simp at hc
  · have : v.coord < n / 2 := by omega
    simp only [this, ↓reduceIte]; omega
  · have : ¬ v.coord < n / 2 := by omega
    simp only [this, ↓reduceIte]; omega

theorem mem_getD_index {β : Type} (l : List β) (d : β) (v : β) (hv : v ∈ l) :
    ∃ i < l.length, l.getD i d = v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩

theorem right_length {α : Type} (A : Arith α) (L n : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target)
    (z : History) : (walk A n tg z).right.visits.length = n := by
  show (walkTree A n true tg.a1 z (leafLevel n) 0 0 (fun _ => A.zero)).visits.length = n
  rw [walkTree_visits_length, leaf_level_eq L n hn, hn]

theorem left_length {α : Type} (A : Arith α) (L n : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target)
    (z : History) : (walk A n tg z).left.visits.length = n := by
  show (walkTree A n false tg.a0 (fun s => z (n + s)) (leafLevel n) 0 0
    (A.rootMul (walk A n tg z).right.ret)).visits.length = n
  rw [walkTree_visits_length, leaf_level_eq L n hn, hn]

/-- On a supported history every right-polynomial leaf has a supported offset at its step. -/
theorem hoff_right (S : Tables) (t : Spec.Storage.ExpandedKey) (tg : Target) (z : History)
    (hz : Supported S t tg z) (L : ℕ) (hn : t.n = 2 ^ (L + 1)) :
    ∀ v ∈ (walk (fxArith S t) t.n tg z).right.visits,
      z (stepOf t.n true v) - v.center / 2 ^ 64 ∈ Math.offsets := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_getD_index _ ⟨0, 0, (fxArith S t).zero⟩ v hv
  rw [right_length _ L t.n hn] at hi
  obtain ⟨hs, hc, hce⟩ := right_visit_at (fxArith S t) L t.n hn tg z i hi
  rw [stepOf_right L t.n hn i hi _ hs hc, ← hce]
  exact hz i (by omega)

theorem hoff_left (S : Tables) (t : Spec.Storage.ExpandedKey) (tg : Target) (z : History)
    (hz : Supported S t tg z) (L : ℕ) (hn : t.n = 2 ^ (L + 1)) :
    ∀ v ∈ (walk (fxArith S t) t.n tg z).left.visits,
      (fun s => z (t.n + s)) (stepOf t.n false v) - v.center / 2 ^ 64 ∈ Math.offsets := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_getD_index _ ⟨0, 0, (fxArith S t).zero⟩ v hv
  rw [left_length _ L t.n hn] at hi
  obtain ⟨hs, hc, hce⟩ := left_visit_at (fxArith S t) L t.n hn tg z i hi
  simp only
  rw [stepOf_left L t.n hn i hi _ hs hc, ← hce]
  exact hz (t.n + i) (by omega)

theorem cast_bound (x : ℤ) (y e B Y : ℝ) (hx : (x : ℝ) = y / 2 ^ 64 + e) (he : |e| ≤ B)
    (hy : |y| ≤ Y) : (|x| : ℝ) * 2 ^ 64 ≤ Y + B * 2 ^ 64 := by
  have h : (|x| : ℝ) * 2 ^ 64 = |y + e * 2 ^ 64| := by
    rw [show y + e * 2 ^ 64 = (x : ℝ) * 2 ^ 64 by rw [hx]; field_simp, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
  rw [h]
  calc |y + e * 2 ^ 64| ≤ |y| + |e * 2 ^ 64| := abs_add_le _ _
    _ = |y| + |e| * 2 ^ 64 := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
    _ ≤ Y + B * 2 ^ 64 := by nlinarith

set_option maxHeartbeats 2000000 in
/-- Root kernel with the three products, bounded through the complex product
`(a+ib)(c+id)`: if both of its components are at most `Q` (in units `2^-128`), every product
value is at most `(2√2 Q + 2^65)/2^64` (paper: `4κ_n(T₀ − 2u) + 2u`, "the sum-product is bounded
by twice the product of the two complex moduli"). -/
theorem root_slot_tight (a b c d : ℤ) (Q : ℝ) (hQ : 0 ≤ Q)
    (h1 : |((a : ℝ) * c - b * d)| ≤ Q) (h2 : |((a : ℝ) * d + b * c)| ≤ Q) :
    ∀ v ∈ [rmul a c, rmul b d, rmul (a + b) (c + d), rmul a c - rmul b d,
        rmul (a + b) (c + d) - rmul a c - rmul b d],
      (|v| : ℝ) * 2 ^ 64 ≤ 2 * Real.sqrt 2 * Q + 2 ^ 65 := by
  obtain ⟨e1, he1, r1⟩ := rmul_real' a c
  obtain ⟨e2, he2, r2⟩ := rmul_real' b d
  obtain ⟨e3, he3, r3⟩ := rmul_real' (a + b) (c + d)
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  have lag : ((a : ℝ) * c - b * d) ^ 2 + ((a : ℝ) * d + b * c) ^ 2 =
      ((a : ℝ) ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring
  have hq1 := sq_le_of_abs h1
  have hq2 := sq_le_of_abs h2
  have hprod : ((a : ℝ) ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) ≤ 2 * Q ^ 2 := by linarith
  have bnd : ∀ x : ℝ, x ^ 2 ≤ 2 * Q ^ 2 → |x| ≤ Real.sqrt 2 * Q := by
    intro x hx
    rw [← Real.sqrt_sq (abs_nonneg x), sq_abs, show Real.sqrt 2 * Q = Real.sqrt (2 * Q ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hQ]]
    exact Real.sqrt_le_sqrt hx
  have hac2 : ((a : ℝ) * c) ^ 2 ≤ 2 * Q ^ 2 := by
    nlinarith [sq_nonneg ((a : ℝ) * d), sq_nonneg ((b : ℝ) * c), sq_nonneg ((b : ℝ) * d)]
  have hbd2 : ((b : ℝ) * d) ^ 2 ≤ 2 * Q ^ 2 := by
    nlinarith [sq_nonneg ((a : ℝ) * d), sq_nonneg ((b : ℝ) * c), sq_nonneg ((a : ℝ) * c)]
  have hac := bnd ((a : ℝ) * c) hac2
  have hbd := bnd ((b : ℝ) * d) hbd2
  have htot : |((a + b : ℤ) : ℝ) * ((c + d : ℤ) : ℝ)| ≤ 2 * Real.sqrt 2 * Q := by
    have e : (((a + b : ℤ) : ℝ) * ((c + d : ℤ) : ℝ)) ^ 2 ≤ 8 * Q ^ 2 := by
      push_cast
      nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg ((c : ℝ) - d),
        mul_nonneg (sq_nonneg ((a : ℝ) - b)) (sq_nonneg ((c : ℝ) - d)),
        mul_nonneg (sq_nonneg ((a : ℝ) - b)) (add_nonneg (sq_nonneg (c : ℝ)) (sq_nonneg (d : ℝ))),
        mul_nonneg (add_nonneg (sq_nonneg (a : ℝ)) (sq_nonneg (b : ℝ))) (sq_nonneg ((c : ℝ) - d))]
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, show 2 * Real.sqrt 2 * Q = Real.sqrt (8 * Q ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hQ, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt e
  have hsub : ((rmul a c - rmul b d : ℤ) : ℝ) = ((a : ℝ) * c - b * d) / 2 ^ 64 + (e1 - e2) := by
    push_cast; rw [r1, r2]; ring
  have hlast : ((rmul (a + b) (c + d) - rmul a c - rmul b d : ℤ) : ℝ) =
      ((a : ℝ) * d + b * c) / 2 ^ 64 + (e3 - e1 - e2) := by
    push_cast; rw [r1, r2]; push_cast at r3; rw [r3]; ring
  have he12 : |e1 - e2| ≤ 1 := by rw [abs_le] at *; constructor <;> linarith
  have he312 : |e3 - e1 - e2| ≤ 2 := by rw [abs_le] at *; constructor <;> linarith
  have hQs : Q ≤ 2 * Real.sqrt 2 * Q := by nlinarith
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · have := cast_bound _ _ _ _ _ r1 he1 hac; nlinarith
  · have := cast_bound _ _ _ _ _ r2 he2 hbd; nlinarith
  · have := cast_bound _ _ _ _ _ r3 he3 htot; nlinarith
  · have := cast_bound _ _ _ _ _ hsub he12 h1; nlinarith
  · have := cast_bound _ _ _ _ _ hlast he312 h2; nlinarith

end WalkAssembly

open FalconQ64.Spec.Walk FalconQ64.Math.WalkError in
set_option maxHeartbeats 8000000 in
/-- **Word ranges on supported paths** (online.tex): every raw intermediate of the
virtual traversal (every value passed to `word` / `pack`, Q64 units) has magnitude below
`18 791 000 · 2^64` (n = 512) / `75 163 000 · 2^64` (n = 1024). Quantified over supported histories
only; no claim for other histories. Hypotheses: `SignerSetup`, centered
target residues. -/
theorem supported_walk_word_range {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {P : ℕ → ℤ}
    {S : Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Spec.KeyDomain.Poly n}
    {h : Fin n → ℕ} (t : Spec.Storage.ExpandedKey)
    (hS : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (htg : ∀ j, |tg.a0 j| ≤ 6144 ∧ |tg.a1 j| ≤ 6144)
    (z : History) (hz : Supported S t tg z) :
    ∀ v ∈ (walk (fxArith S t) t.n tg z).temps (fxArith S t), |v| < (wordBound (Spec.Storage.degreeOf t.logn) : ℤ) * 2 ^ 64 := by
  obtain ⟨hpw, hlog, hl910, htn⟩ := wP_logn hS
  have hn := (key_n hS).2
  have hlog1 : 1 ≤ Nat.log2 n := by rw [hlog]; rcases hl910 with h9 | h9 <;> omega
  have hlog10 : Nat.log2 n ≤ 10 := by rw [hlog]; rcases hl910 with h9 | h9 <;> omega
  obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.log2 n - 1 := ⟨_, rfl⟩
  have hnL : n = 2 ^ (L + 1) := by
    rw [hLdef, show Nat.log2 n - 1 + 1 = Nat.log2 n by omega, hlog, hpw]
  have htL : t.n = 2 ^ (L + 1) := htn.trans hnL
  have hleaf : leafLevel n = L := leaf_level_eq L n hnL
  have hL9 : L ≤ 9 := by omega
  have hres1 : ∀ j, |tg.a1 j| ≤ 6144 := fun j => (htg j).2
  have hres0 : ∀ j, |tg.a0 j| ≤ 6144 := fun j => (htg j).1
  have hoR := hoff_right S t tg z hz L htL
  have hoL := hoff_left S t tg z hz L htL
  have hzn : ∀ i < 2 * n, z i - ((walk (fxArith S t) n tg z).centers n).getD i 0 / 2 ^ 64 ∈ Math.offsets := by
    intro i hi; have := hz i (by omega); unfold cFx at this; rw [htn] at this; exact this
  rw [htn] at hoR hoL
  intro v hv
  rw [htn] at hv
  set W := walk (fxArith S t) n tg z with hW
  -- the constants
  set Ts : ℝ := Cert.Online.fr (Math.WalkError.tlTarget n) * (2000 / 127) with hTs
  have hTs18 : (2 : ℝ) ^ 18 ≤ Ts := by
    rcases hn with h5 | h5 <;> rw [hTs, h5] <;> norm_num [Math.WalkError.tlTarget, Cert.Online.fr]
  have hκn1 : 1 ≤ kappaM n := by rw [hnL]; exact kappa_one_le L
  set K := kappaM n * Ts with hK
  have hu : 0 ≤ uR := le_of_lt uR_pos
  have hu1 : uR ≤ 1 / 2 ^ 64 := le_of_eq rfl
  -- right polynomial
  have eR : W.right = walkTree (fxArith S t) n true tg.a1 z L 0 0 (fun _ => 0) := by
    show walkTree (fxArith S t) n true tg.a1 z (leafLevel n) 0 0 (fun _ => (fxArith S t).zero) = _
    rw [hleaf]; rfl
  have h0 : wnorm (2 ^ (L + 1)) (fun _ => (0 : ℤ)) ≤ Ts := by
    have : wnorm (2 ^ (L + 1)) (fun _ => (0 : ℤ)) = 0 := by unfold wnorm wnormR toR; simp
    rw [this]; linarith
  have hKR : kappaM (2 ^ (L + 1)) * Ts ≤ K := by rw [hK, hnL]
  have hR := subtree_word hS tg.a1 hres1 true z K L 0 0 (fun _ => 0) Ts (by omega) (by norm_num)
    hTs18 h0 hKR (by rw [← eR]; exact hoR)
  rw [← eR] at hR
  -- left input
  have hTL : wnorm n W.leftIn ≤ Ts := by
    obtain ⟨eT, hWF, hp1, hp2, hev⟩ := top_left_input hS (wP n) (certParams_valid hS)
    have h1 := hev tg z
    have hy : ∀ j : Fin n, |subResid t n true z W.right j| ≤ 2000 / 127 := by
      intro j
      obtain ⟨hs, hc, hce⟩ := right_visit_at (fxArith S t) L n hnL tg z j j.2
      have hs' : (W.right.visits.getD j ⟨0, 0, 0⟩).slot = stepSlot n j := hs
      have hce' : (W.centers n).getD j 0 = (W.right.visits.getD j ⟨0, 0, 0⟩).center := hce
      have hev : n = 2 * (n / 2) := by rw [hnL, pow_succ]; omega
      have hj := j.2
      have hstep : 2 * (n / 2 - 1 - (stepSlot n j - n / 2)) + (j : ℕ) % 2 = j := by
        unfold stepSlot stepPos; simp only [hj, ↓reduceIte]; omega
      have hslot : stepSlot n j < n := by
        unfold stepSlot stepPos; simp only [hj, ↓reduceIte]; omega
      have hr := resid_le (W.right.visits.getD j ⟨0, 0, 0⟩).center (z j)
        (by have := hzn j (by omega); rw [hce'] at this; exact this)
      have hw := setup_sigma hS (stepSlot n j) hslot
      unfold subResid
      simp only [↓reduceIte]
      have hden : (0 : ℝ) < 2 ^ 64 / (t.leaves.getD (stepSlot n j) 0 : ℝ) := by linarith
      rw [hs', hstep, abs_div, abs_of_pos hden, div_le_iff₀ hden]
      nlinarith
    have h2 := expr_le_weight eT hWF (fun j : Fin n => subResid t n true z W.right j) (2000 / 127)
      (by norm_num) hy
    have hw : Spec.ErrorCircuit.Pair.weight eT.pair ≤ Cert.Online.fr (Math.WalkError.tlTarget n) :=
      le_trans (add_le_add hp1 hp2) (topLeft_weight_le n hn)
    have : wnorm n W.leftIn ≤ Spec.ErrorCircuit.Pair.weight eT.pair * (2000 / 127) := h1.trans h2
    rw [hTs]; nlinarith
  -- left polynomial
  have eL : W.left = walkTree (fxArith S t) n false tg.a0 (fun s => z (n + s)) L 0 0 W.leftIn := by
    show walkTree (fxArith S t) n false tg.a0 (fun s => z (n + s)) (leafLevel n) 0 0
      ((fxArith S t).rootMul W.right.ret) = _
    rw [hleaf]; rfl
  have hTL' : wnorm (2 ^ (L + 1)) W.leftIn ≤ Ts := by rw [← hnL]; exact hTL
  have hLt := subtree_word hS tg.a0 hres0 false (fun s => z (n + s)) K L 0 0 W.leftIn Ts (by omega)
    (by norm_num) hTs18 hTL' hKR (by rw [← eL]; exact hoL)
  rw [← eL] at hLt
  -- every value is at most 4K·2^64 + 4
  have hbound : (|v| : ℝ) ≤ 4 * K * 2 ^ 64 + 4 := by
    unfold WalkOut.temps at hv
    simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact hR.2 v hv
    · -- root kernel
      simp only [fxArith, fxRootMulT, List.mem_flatMap, List.mem_range] at hv
      obtain ⟨i, hi, hv⟩ := hv
      rw [htn] at hi
      unfold fxRootSlot at hv
      simp only [htn] at hv
      set x := W.right.ret with hx
      have hRret : wnorm n x ≤ chainB L := by rw [hnL]; exact hR.1
      have hB := chainB_le9 L hL9
      have hev : n = 2 * (n / 2) := by rw [hnL, pow_succ]; omega
      have hia : i < n := by omega
      have hib : n / 2 + i < n := by omega
      have ra := raw_of_norm n (by omega) x _ hRret i hia
      have rb := raw_of_norm n (by omega) x _ hRret (n / 2 + i) hib
      have rc := setup_root hS i
      have rd := setup_root hS (n / 2 + i)
      -- the exact root product and its two components
      have hq : 2 * t.n = 4 * (n / 2) := by rw [htn]; omega
      have hsr := slotMul_at (n / 2) i (by omega)
        (fun k => ((rootWord t k : ℝ) / 2 ^ 64, (rootWord t (t.n / 2 + k) : ℝ) / 2 ^ 64)) (toR x)
      have hstored : storedRoot t (toR x) = slotMul (4 * (n / 2))
          (fun k => ((rootWord t k : ℝ) / 2 ^ 64, (rootWord t (t.n / 2 + k) : ℝ) / 2 ^ 64)) (toR x) := by
        unfold storedRoot; rw [hq]
      have hsn : wnormR n (storedRoot t (toR x)) ≤ Ts + 2 * uR := by
        have e1 := wR_sub_le n (storedRoot t (toR x)) (toR (fxRootMul t x))
        have e2 : wnormR n (fun k => storedRoot t (toR x) k - toR (fxRootMul t x) k) =
            wdist n (fxRootMul t x) (storedRoot t (toR x)) := by
          unfold wdist
          rw [← wR_neg n (fun k => toR (fxRootMul t x) k - storedRoot t (toR x) k)]
          congr 1; funext k; ring
        have e3 := fxRootMul_error hS x
        have e4 : wnorm n (fxRootMul t x) ≤ Ts := hTL
        unfold wnorm at e4
        linarith
      have hκ0 : 0 ≤ kappaM n := Real.sqrt_nonneg _
      have hcomp1 := coord_le_kappa n (by omega) (storedRoot t (toR x)) i hia
      have hcomp2 := coord_le_kappa n (by omega) (storedRoot t (toR x)) (n / 2 + i) hib
      have hv1 := hsr.1
      have hv2 := hsr.2
      rw [← hstored] at hv1 hv2
      rw [hv1] at hcomp1
      rw [hv2] at hcomp2
      unfold cmul toR at hcomp1 hcomp2 hsn
      simp only at hcomp1 hcomp2
      have htn2 : t.n / 2 = n / 2 := by rw [htn]
      rw [htn2] at hcomp1 hcomp2
      set Q := kappaM n * (Ts + 2 * uR) * 2 ^ 128 with hQ
      have hQ0 : 0 ≤ Q := by positivity
      have hp1 : |((x i : ℝ) * (rootWord t i : ℝ) - (x (n / 2 + i) : ℝ) * (rootWord t (n / 2 + i) : ℝ))| ≤ Q := by
        have e : (x i : ℝ) / 2 ^ 64 * ((rootWord t i : ℝ) / 2 ^ 64) -
            (x (n / 2 + i) : ℝ) / 2 ^ 64 * ((rootWord t (n / 2 + i) : ℝ) / 2 ^ 64) =
            ((x i : ℝ) * (rootWord t i : ℝ) - (x (n / 2 + i) : ℝ) * (rootWord t (n / 2 + i) : ℝ)) / 2 ^ 128 := by
          ring
        rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128), div_le_iff₀ (by positivity)] at hcomp1
        rw [hQ]; nlinarith [mul_le_mul_of_nonneg_left hsn hκ0]
      have hp2 : |((x i : ℝ) * (rootWord t (n / 2 + i) : ℝ) + (x (n / 2 + i) : ℝ) * (rootWord t i : ℝ))| ≤ Q := by
        have e : (x i : ℝ) / 2 ^ 64 * ((rootWord t (n / 2 + i) : ℝ) / 2 ^ 64) +
            (x (n / 2 + i) : ℝ) / 2 ^ 64 * ((rootWord t i : ℝ) / 2 ^ 64) =
            ((x i : ℝ) * (rootWord t (n / 2 + i) : ℝ) + (x (n / 2 + i) : ℝ) * (rootWord t i : ℝ)) / 2 ^ 128 := by
          ring
        rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128), div_le_iff₀ (by positivity)] at hcomp2
        rw [hQ]; nlinarith [mul_le_mul_of_nonneg_left hsn hκ0]
      have hRT := root_slot_tight (x i) (x (n / 2 + i)) (rootWord t i) (rootWord t (n / 2 + i)) Q hQ0 hp1 hp2
      have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      have hA : Real.sqrt 2 * (Ts + 2 * uR) ≤ 2 * Ts := by
        have := mul_le_mul_of_nonneg_right hs2 (by linarith : (0 : ℝ) ≤ Ts + 2 * uR)
        have hu2 : uR ≤ 1 := hu1.trans (by norm_num)
        linarith
      have hB2 : 2 * Real.sqrt 2 * Q ≤ 4 * K * 2 ^ 128 := by
        rw [hQ, hK]
        have := mul_le_mul_of_nonneg_left hA (mul_nonneg hκ0 (by positivity : (0 : ℝ) ≤ 2 ^ 128))
        linarith
      have hfin : ∀ w : ℤ, (|w| : ℝ) * 2 ^ 64 ≤ 2 * Real.sqrt 2 * Q + 2 ^ 65 →
          (|w| : ℝ) ≤ 4 * K * 2 ^ 64 + 4 := by
        intro w hw
        have hw' : (|w| : ℝ) * 2 ^ 64 ≤ (4 * K * 2 ^ 64 + 4) * 2 ^ 64 := by
          have e : (4 * K * 2 ^ 64 + 4) * (2 : ℝ) ^ 64 = 4 * K * 2 ^ 128 + 2 ^ 66 := by ring
          rw [e]; linarith
        exact le_of_mul_le_mul_right hw' (by positivity)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hfin _ (hRT _ (by simp))
      · exact hfin _ (hRT _ (by simp))
      · push_cast
        have : |(x i : ℝ) + x (n / 2 + i)| ≤ 2 * (kappaM n * chainB L * 2 ^ 64) :=
          (abs_add_le _ _).trans (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hB hκ0]
      · push_cast
        have : |(rootWord t i : ℝ) + rootWord t (n / 2 + i)| ≤ 2 * (19139 * 2 ^ 64) :=
          (abs_add_le _ _).trans (by linarith)
        nlinarith
      · exact hfin _ (hRT _ (by simp))
      · exact hfin _ (hRT _ (by simp))
      · exact hfin _ (hRT _ (by simp))
    · exact hLt.2 v hv
  -- the printed bound
  have hlogt : t.logn = (wP n).logn := (certParams_valid hS).logn.2
  have hfinal : 4 * K * 2 ^ 64 + 4 < ((wordBound (Spec.Storage.degreeOf t.logn) : ℤ) : ℝ) * 2 ^ 64 := by
    rw [hK, hTs, hlogt]
    rcases hn with h5 | h5
    · subst h5
      have hk : kappaM 512 = 16 := by
        unfold kappaM; rw [show ((512 : ℕ) : ℝ) / 2 = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hdeg : Spec.Storage.degreeOf (wP 512).logn = .n512 := rfl
      rw [hk, hdeg]
      norm_num [Math.WalkError.tlTarget, Cert.Online.fr, wordBound]
    · subst h5
      have hk : kappaM 1024 ≤ 226275 / 10000 := by
        unfold kappaM; rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hdeg : Spec.Storage.degreeOf (wP 1024).logn = .n1024 := rfl
      rw [hdeg]
      norm_num [Math.WalkError.tlTarget, Cert.Online.fr, wordBound]
      nlinarith
  have : (|v| : ℝ) < ((wordBound (Spec.Storage.degreeOf t.logn) : ℤ) : ℝ) * 2 ^ 64 := hbound.trans_lt hfinal
  exact_mod_cast this

open FalconQ64.Spec.Walk in
/-- **No overflow on supported paths**: every raw intermediate is a Q32.64 word
(`Spec.Fixed.InWord`, the range on which `Spec.Fixed.word` / `pk` are the identity), and the integer
the code stores at each leaf fits `i16` without wrapping, whether or not the integer-part check
passes (a separate event: `machineZ` masks, the arithmetic is unaffected). -/
theorem supported_walk_no_overflow {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {P : ℕ → ℤ}
    {S : Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Spec.KeyDomain.Poly n}
    {h : Fin n → ℕ} (t : Spec.Storage.ExpandedKey)
    (hS : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (htg : ∀ j, |tg.a0 j| ≤ 6144 ∧ |tg.a1 j| ≤ 6144)
    (z : History) (hz : Supported S t tg z) :
    (∀ v ∈ (walk (fxArith S t) t.n tg z).temps (fxArith S t), Spec.Fixed.InWord v) ∧
      ∀ i < 2 * t.n, -32767 ≤ machineZ ((cFx S t tg z).getD i 0) (z i) ∧
        machineZ ((cFx S t tg z).getD i 0) (z i) ≤ 32766 := by
  refine ⟨fun v hv => ?_, fun i hi => machineZ_range _ _ (hz i hi)⟩
  have hb := supported_walk_word_range t hS tg htg z hz v hv
  have h27 : (wordBound (Spec.Storage.degreeOf t.logn) : ℤ) * 2 ^ 64 ≤ 2 ^ 91 := by
    unfold Spec.Storage.degreeOf wordBound; split_ifs <;> norm_num
  rw [abs_lt] at hb
  exact ⟨by linarith, by linarith⟩

/-- The machine's stored integer is `machineZ` (walk independent): for a center word `c` and a
supported offset `o`, `(checked_integer((c >> 64) as i32).0 + o) as i16` (`Spec.Fixed.leafZ`)
equals `Spec.Walk.machineZ c (⌊c/2^64⌋ + o)`: the virtual integer when the range check passes, the
bare offset when it fails. -/
theorem leafZ_supported (c o : ℤ) (hc : Spec.Fixed.InWord c) (ho : o ∈ Math.offsets) :
    Spec.Fixed.leafZ c o = Spec.Walk.machineZ c (c / 2 ^ 64 + o) := by
  simp only [Math.offsets, Finset.mem_Icc] at ho
  exact (Math.Walk.leaf_machine_output c o hc (by omega) ho.2).1

end FalconQ64.Math.WordRange
