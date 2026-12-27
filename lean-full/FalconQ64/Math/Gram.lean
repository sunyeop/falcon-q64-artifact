/-
The mathematics of the integer Gram recovery.
Paper: implementation.tex, Algorithm `alg:expand` lines `ln:recover` and `ln:gram`;
preparation.tex, Appendix `sec:gram-recovery`: the public key `h = g/f mod q` (batch
inversion), recovery of `G` from `F h mod q`, the recovery of `B = F f* + G g*` by an inverse
transform and centering, and the paragraph "Modular transforms for the determinant and Gram
entries" (Shoup products in `[0, 2r)`, butterfly outputs below `4r`, canonical outputs after
the last stage, scaling by `n⁻¹`).
Rust: preparation/gram_ntt.rs; the functions are transcribed in
`FalconQ64/Spec/Gram.lean`, which this file reasons about.

The determinant check and `B` are computed modulo `q^2 = 151019521` (root `40652019`).
Because `q^2/2 > 2^25 + q`, the bound `|coefficient| ≤ n · 2 · 128^2 ≤ 2^25` (signed bytes,
`n ≤ 1024`) makes both the determinant residual and `B` exact (Appendix `sec:gram-recovery`);
the norm test and Theorem `thm:admission` are not needed for the recovery itself. The code computes the public
key `h = g/f` itself (no public-key input). The scale tables `Q_SCALE`, `LIFTED_SCALE` hold
`n⁻¹` for `n = 512` and `n = 1024` only, so the statements about `inverse`, `bind_lifted` and
`cross_coefficients` assume `n = 2^d` with `d ∈ {9, 10}`; the transform lemmas hold for every
`d ≤ 10`.

Contents.
1. Residue words: `reduce`, the Shoup `product` (in `[0, 2P)`, congruent to `x w`),
   `canonical`, both butterflies (outputs below `4P`), the scaling step `scaled`.
2. Tables: `twiddles` entry `i` is the Shoup pair of `root^(rev₁₀ i)` (forward) or
   `root^(2048 - rev₁₀ i)` (inverse) modulo `p`.
3. Transforms: after the forward stages, slot `i` holds `Σ_k a_k ψ^(e_i k)` with
   `e_i = 2^(10-d) (2 rev_d(i) + 1)`; the inverse stages return coefficients whose slots are
   `2^d` times the input; `Spec.inverse` and `Spec.liftedForward` include the scaling and the
   canonical reduction.
4. Negacyclic algebra in `ℤ[x]/(x^n+1)`: products and adjoints at the slots; uniqueness of
   coefficients given all slots, modulo `q` (field) and modulo `q^2` (lifting from `q`).
5. Exact lifts: `centered`, the coefficient bound, `recover_g_exact`, `determinant_exact`,
   `gram_cross_exact`.
6. The batch inversion (`prefixAt`, `inverseQ` = Fermat inverse, `invFrom`, `publicAt`) and
   `strictCross_core`, `strictCross_complete`: `Spec.strictCross` (`bind_lifted`, the norm
   check, `cross_coefficients`) succeeds exactly on the success condition `CrossCond` (what the
   code checks, including `f G - g F = q`) and then returns the public key `h = g/f`
   (`PublicCond`) and `B = F f* + G g*` over the integers.
7. Bridge to the key domain (`Spec/KeyDomain.lean`): the key domain of Theorem `thm:admission`
   (`KeyDomain.KeyCond` with `KeyDomain.FUnit`) implies `CrossCond`; the public output is
   `KeyDomain.publicKey`; `crossCoeff` and `slotEval` agree with `KeyDomain`'s `negMul`/`adj` and
   `nttSlot`.

Polynomials of degree `< n` are coefficient functions `ℕ → ℤ` (only indices `< n` matter);
`natCoeff`, `intCoeff` read a `List`, `ofFin` a `Fin n` vector.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import FalconQ64.Spec.Gram
import FalconQ64.Spec.KeyDomain

namespace FalconQ64.Math.Gram

open FalconQ64.Spec FalconQ64.Spec.Gram Finset
open FalconQ64.Spec.KeyDomain (bitRev)

/-! ## 1. Residue words -/

private theorem e31 : (2:ℕ) ^ 31 = 2147483648 := by norm_num
private theorem e32 : (2:ℕ) ^ 32 = 4294967296 := by norm_num

/-- `reduce x p` subtracts `p` once when `x ≥ p` (`x < 2p ≤ 2^32`). -/
theorem reduce_eq (x p : ℕ) (hp : p ≤ 2 ^ 31) (hx : x < 2 * p) :
    reduce x p = if x < p then x else x - p := by
  unfold reduce wrapSub wrapAdd
  rw [e31] at hp
  simp only [e31, e32]
  have hp' : p % 4294967296 = p := Nat.mod_eq_of_lt (by omega)
  rw [hp']
  by_cases h : x < p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hd : (x + (4294967296 - p)) % 4294967296 = x + (4294967296 - p) :=
      Nat.mod_eq_of_lt (by omega)
    have hdiv : (x + (4294967296 - p)) / 2147483648 = 1 := by omega
    rw [hd, hdiv]
    have hm : (0 + (4294967296 - 1 % 4294967296)) % 4294967296 = 4294967295 := by norm_num
    rw [hm]
    have hand : 4294967295 &&& p = p := by
      rw [Nat.and_comm, show (4294967295:ℕ) = 2 ^ 32 - 1 by norm_num,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hand]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hd : (x + (4294967296 - p)) % 4294967296 = x - p := by omega
    have hdiv : (x - p) / 2147483648 = 0 := by omega
    rw [hd, hdiv]
    have hm : (0 + (4294967296 - 0 % 4294967296)) % 4294967296 = 0 := by norm_num
    rw [hm, Nat.zero_and]; omega

/-- The quotient word of a Shoup twiddle is `⌊w 2^32 / P⌋`. -/
theorem shoupTwiddle_quotient (w P : ℕ) (hw : w < P) (hP : P ≤ 2 ^ 32) :
    (shoupTwiddle w P).quotient = w * 2 ^ 32 / P := by
  unfold shoupTwiddle
  dsimp only
  have h1 : w * 2 ^ 32 < 2 ^ 64 := by
    have : w * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right (by omega) (by norm_num)
    simpa [← pow_add] using this
  rw [Nat.mod_eq_of_lt h1]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  calc w * 2 ^ 32 < P * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hw (by norm_num)
    _ = 2 ^ 32 * P := Nat.mul_comm _ _

private theorem wrap_sub_mod (A B : ℕ) (hBA : B ≤ A) (h : A - B < 2 ^ 32) :
    wrapSub 32 (A % 2 ^ 32) (B % 2 ^ 32) = A - B := by
  unfold wrapSub
  rw [e32] at *
  omega

/-- Exact value of the Shoup product, before any range statement. -/
private theorem product_exact (P x w : ℕ) (hw : w < P) (hP : 2 * P ≤ 2 ^ 32) (hx : x < 2 ^ 32) :
    x * (w * 2 ^ 32 / P) / 2 ^ 32 * P ≤ x * w ∧
      x * w < x * (w * 2 ^ 32 / P) / 2 ^ 32 * P + 2 * P ∧
      product P x (shoupTwiddle w P) = x * w - x * (w * 2 ^ 32 / P) / 2 ^ 32 * P := by
  have hP0 : 0 < P := by omega
  have hq := shoupTwiddle_quotient w P hw (by omega)
  set S := w * 2 ^ 32 / P with hS
  have hS1 : S * P ≤ w * 2 ^ 32 := Nat.div_mul_le_self _ _
  have hS2 : w * 2 ^ 32 < S * P + P := by
    have h := Nat.div_add_mod (w * 2 ^ 32) P
    have h' := Nat.mod_lt (w * 2 ^ 32) hP0
    rw [hS]; nlinarith
  set q0 := x * S / 2 ^ 32 with hq0
  have hq1 : q0 * 2 ^ 32 ≤ x * S := Nat.div_mul_le_self _ _
  have hq2 : x * S < q0 * 2 ^ 32 + 2 ^ 32 := by
    have h := Nat.div_add_mod (x * S) (2 ^ 32)
    have h' := Nat.mod_lt (x * S) (show 0 < 2 ^ 32 by norm_num)
    rw [hq0]; nlinarith
  have hlow : q0 * P ≤ x * w := by
    have : q0 * P * 2 ^ 32 ≤ x * w * 2 ^ 32 := by
      calc q0 * P * 2 ^ 32 = (q0 * 2 ^ 32) * P := by ring
        _ ≤ (x * S) * P := Nat.mul_le_mul_right _ hq1
        _ = x * (S * P) := by ring
        _ ≤ x * (w * 2 ^ 32) := Nat.mul_le_mul_left _ hS1
        _ = x * w * 2 ^ 32 := by ring
    exact Nat.le_of_mul_le_mul_right this (by norm_num)
  have hup : x * w < q0 * P + 2 * P := by
    have : x * w * 2 ^ 32 < (q0 * P + 2 * P) * 2 ^ 32 := by
      calc x * w * 2 ^ 32 = x * (w * 2 ^ 32) := by ring
        _ ≤ x * (S * P + P) := Nat.mul_le_mul_left _ hS2.le
        _ = (x * S) * P + x * P := by ring
        _ < (q0 * 2 ^ 32 + 2 ^ 32) * P + 2 ^ 32 * P :=
          Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hq2 hP0)
            (Nat.mul_le_mul_right _ hx.le)
        _ = (q0 * P + 2 * P) * 2 ^ 32 := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  have hqlt : q0 < 2 ^ 32 := by
    have h1 : x * w ≤ x * P := Nat.mul_le_mul_left _ hw.le
    have h2 : x * P < 2 ^ 32 * P := Nat.mul_lt_mul_of_pos_right hx hP0
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hlow (lt_of_le_of_lt h1 h2))
  refine ⟨hlow, hup, ?_⟩
  unfold product
  simp only [hq]
  rw [show x * S / 2 ^ 32 = q0 from rfl, Nat.mod_eq_of_lt hqlt]
  show wrapSub 32 (wrapMul 32 x w) (wrapMul 32 q0 P) = x * w - q0 * P
  unfold wrapMul
  exact wrap_sub_mod _ _ hlow (by omega)

private theorem sub_mul_mod' (a c P : ℕ) (h : c * P ≤ a) : (a - c * P) % P = a % P := by
  conv_rhs => rw [show a = (a - c * P) + c * P by omega]
  rw [Nat.add_mul_mod_self_right]

/-- Shoup multiplication (preparation.tex, paragraph "Modular transforms for the determinant and Gram entries"): for `x < 2^32`
the result is the residue of `x w` in `[0, 2P)`. -/
theorem product_spec (P x w : ℕ) (hw : w < P) (hP : 2 * P ≤ 2 ^ 32) (hx : x < 2 ^ 32) :
    product P x (shoupTwiddle w P) < 2 * P ∧
      product P x (shoupTwiddle w P) % P = x * w % P := by
  obtain ⟨hlow, hup, heq⟩ := product_exact P x w hw hP hx
  rw [heq]
  exact ⟨by omega, sub_mul_mod' _ _ _ hlow⟩

private theorem mod_eq_sub_mul (x P k : ℕ) (h1 : k * P ≤ x) (h2 : x < k * P + P) :
    x % P = x - k * P := by
  rw [← sub_mul_mod' x k P h1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Two conditional subtractions give the canonical residue of a word below `4P`. -/
theorem canonical_eq (P x : ℕ) (hP : P ≤ 2 ^ 30) (hx : x < 4 * P) :
    canonical P x = x % P := by
  have h30 : (2:ℕ) ^ 30 = 1073741824 := by norm_num
  rw [h30] at hP
  unfold canonical
  rw [reduce_eq x (2 * P) (by rw [e31]; omega) (by omega)]
  by_cases h1 : x < 2 * P
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), reduce_eq x P (by rw [e31]; omega) h1]
    split_ifs with h2
    · exact (Nat.mod_eq_of_lt h2).symm
    · rw [mod_eq_sub_mul x P 1 (by omega) (by omega)]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), reduce_eq (x - 2 * P) P (by rw [e31]; omega) (by omega)]
    split_ifs with h2
    · rw [mod_eq_sub_mul x P 2 (by omega) (by omega)]
    · rw [mod_eq_sub_mul x P 3 (by omega) (by omega)]; omega

/-- The scaling step `reduce(product::<P>(x, scale), P)` with a Shoup pair: the canonical
residue of `x w`. -/
theorem scaled_eq (P x w : ℕ) (hP : P ≤ 2 ^ 30) (hw : w < P) (hx : x < 2 ^ 32) :
    scaled P x (shoupTwiddle w P) = x * w % P := by
  have h30 : (2:ℕ) ^ 30 = 1073741824 := by norm_num
  rw [h30] at hP
  obtain ⟨h1, h2⟩ := product_spec P x w hw (by rw [e32]; omega) hx
  unfold scaled
  rw [reduce_eq _ P (by rw [e31]; omega) h1]
  split_ifs with h
  · rw [← h2]; exact (Nat.mod_eq_of_lt h).symm
  · rw [← h2, mod_eq_sub_mul _ P 1 (by omega) (by omega)]; omega

/-- The scale entry for `n = 2^d`, `d ∈ {9, 10}`: the Shoup pair of `P - (P - 1) / 2^d`. -/
theorem scaleFor_eq (P d : ℕ) (hd : d = 9 ∨ d = 10) :
    scaleFor P (2 ^ d) = shoupTwiddle (P - (P - 1) / 2 ^ d) P := by
  rcases hd with rfl | rfl <;> simp [scaleFor, inverseScales]

private theorem natCast_of_mod {P a b : ℕ} (h : a % P = b % P) : (a : ZMod P) = b :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).2 h

/-- Forward butterfly: from `x < 4P` (any `y`) both outputs stay below `4P` and are
`x ± y w` modulo `P`. -/
theorem forwardButterfly_spec (P x y w : ℕ) (hP : P ≤ 2 ^ 30) (hw : w < P) (hx : x < 4 * P)
    (hy : y < 2 ^ 32) :
    (forwardButterfly P x y (shoupTwiddle w P)).1 < 4 * P ∧
      (forwardButterfly P x y (shoupTwiddle w P)).2 < 4 * P ∧
      ((forwardButterfly P x y (shoupTwiddle w P)).1 : ZMod P) = x + y * w ∧
      ((forwardButterfly P x y (shoupTwiddle w P)).2 : ZMod P) = x - y * w := by
  have h30 : (2:ℕ) ^ 30 = 1073741824 := by norm_num
  rw [h30] at hP
  obtain ⟨hv1, hv2⟩ := product_spec P y w hw (by rw [e32]; omega) hy
  unfold forwardButterfly
  dsimp only
  generalize product P y (shoupTwiddle w P) = v at hv1 hv2
  have hvz : (v : ZMod P) = (y : ZMod P) * w := by
    rw [← Nat.cast_mul]; exact natCast_of_mod (by rw [hv2])
  rw [reduce_eq x (2 * P) (by rw [e31]; omega) (by omega)]
  have hPz : (P : ZMod P) = 0 := ZMod.natCast_self P
  split_ifs with h
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · push_cast; rw [hvz]
    · rw [Nat.cast_sub (by omega)]; push_cast; rw [hvz, hPz]; ring
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rw [hvz, hPz]; ring
    · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]; push_cast
      rw [hvz, hPz]; ring

/-- Inverse butterfly: from inputs below `4P` the outputs are below `4P` and `2P` and are
`x + y` and `(x - y) w` modulo `P`. -/
theorem inverseButterfly_spec (P x y w : ℕ) (hP : P ≤ 2 ^ 30) (hw : w < P) (hx : x < 4 * P)
    (hy : y < 4 * P) :
    (inverseButterfly P x y (shoupTwiddle w P)).1 < 4 * P ∧
      (inverseButterfly P x y (shoupTwiddle w P)).2 < 2 * P ∧
      ((inverseButterfly P x y (shoupTwiddle w P)).1 : ZMod P) = x + y ∧
      ((inverseButterfly P x y (shoupTwiddle w P)).2 : ZMod P) = (x - y) * w := by
  have h30 : (2:ℕ) ^ 30 = 1073741824 := by norm_num
  rw [h30] at hP
  unfold inverseButterfly
  dsimp only
  have hPz : (P : ZMod P) = 0 := ZMod.natCast_self P
  have hr : ∀ z, z < 4 * P → reduce z (2 * P) < 2 * P ∧ (reduce z (2 * P) : ZMod P) = z := by
    intro z hz
    rw [reduce_eq z (2 * P) (by rw [e31]; omega) (by omega)]
    split_ifs with h
    · exact ⟨by omega, rfl⟩
    · refine ⟨by omega, ?_⟩
      rw [Nat.cast_sub (by omega)]; push_cast; rw [hPz]; ring
  obtain ⟨hu1, hu2⟩ := hr x hx
  obtain ⟨hv1, hv2⟩ := hr y hy
  generalize reduce x (2 * P) = u at hu1 hu2
  generalize reduce y (2 * P) = v at hv1 hv2
  obtain ⟨hp1, hp2⟩ :=
    product_spec P (u + 2 * P - v) w hw (by rw [e32]; omega) (by rw [e32]; omega)
  refine ⟨by omega, hp1, ?_, ?_⟩
  · push_cast; rw [hu2, hv2]
  · rw [natCast_of_mod hp2]
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rw [hu2, hv2, hPz]; ring

/-! ## 2. Tables -/

private theorem bitrev10_all : ∀ i, i < 1024 → bitrev10 i = bitRev 10 i := by
  decide +kernel

theorem bitrev10_eq (i : ℕ) (hi : i < 1024) : bitrev10 i = bitRev 10 i := bitrev10_all i hi

theorem powers_eq (p root i : ℕ) (hp : 1 < p) (hp32 : p ≤ 2 ^ 32) :
    powers p root i = root ^ i % p := by
  induction i with
  | zero => simp [powers, Nat.mod_eq_of_lt hp]
  | succ i ih =>
    simp only [powers, ih]
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hp32), pow_succ,
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem twiddles_length (p root : ℕ) (inv : Bool) : (twiddles p root inv).length = 1024 := by
  simp [twiddles]

/-- Entry `i` of a table: the Shoup pair of `root^(rev₁₀ i)` (forward) or of
`root^((2048 - rev₁₀ i) mod 2048)` (inverse), reduced modulo `p`. -/
theorem twiddles_getD (p root : ℕ) (inv : Bool) (hp : 1 < p) (hp32 : p ≤ 2 ^ 32) (i : ℕ)
    (hi : i < 1024) :
    (twiddles p root inv).getD i ⟨0, 0⟩ =
      shoupTwiddle (root ^ (if inv then (2048 - bitRev 10 i) % 2048 else bitRev 10 i) % p) p := by
  have hlen : i < (twiddles p root inv).length := by rw [twiddles_length]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp only [twiddles, List.getElem_map, List.getElem_range]
  rw [bitrev10_eq i hi, powers_eq p root _ hp hp32]
  cases inv
  · rfl
  · simp only [ite_true]
    rw [show (2047:ℕ) = 2 ^ 11 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]

/-! ### Bit reversal -/

theorem bitRev_succ (b j : ℕ) : bitRev (b + 1) j = (j % 2) * 2 ^ b + bitRev b (j / 2) := rfl

theorem bitRev_zero_right (d : ℕ) : bitRev d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [bitRev_succ]; simp [ih]

theorem bitRev_lt (d i : ℕ) : bitRev d i < 2 ^ d := by
  induction d generalizing i with
  | zero => simp [bitRev]
  | succ d ih =>
    rw [bitRev_succ, pow_succ]
    have := ih (i / 2)
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h] <;> omega

/-- Bits above `s` are zero: reversing in a wider window shifts up. -/
theorem bitRev_low (s : ℕ) : ∀ (D i : ℕ), s ≤ D → i < 2 ^ s → bitRev D i = 2 ^ (D - s) * bitRev s i := by
  induction s with
  | zero =>
    intro D i _ hi
    have : i = 0 := by simpa using hi
    subst this; simp [bitRev_zero_right]
  | succ s ih =>
    intro D i hD hi
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    rw [bitRev_succ, bitRev_succ, ih D' (i / 2) (by omega) (by rw [pow_succ] at hi; omega)]
    have h2 : 2 ^ D' = 2 ^ (D' - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
    rw [show D' + 1 - (s + 1) = D' - s by omega, h2]
    ring

/-- The top bit of a block index. -/
theorem bitRev_top (s : ℕ) : ∀ (D i : ℕ), s < D → i < 2 ^ s →
    bitRev D (2 ^ s + i) = 2 ^ (D - 1 - s) + bitRev D i := by
  induction s with
  | zero =>
    intro D i hD hi
    have : i = 0 := by simpa using hi
    subst this
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    simp [bitRev_succ, bitRev_zero_right]
  | succ s ih =>
    intro D i hD hi
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    have hp : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
    have hm : (2 ^ (s + 1) + i) % 2 = i % 2 := by rw [hp]; omega
    have hd : (2 ^ (s + 1) + i) / 2 = 2 ^ s + i / 2 := by rw [hp]; omega
    rw [bitRev_succ, bitRev_succ, hm, hd, ih D' (i / 2) (by omega) (by rw [hp] at hi; omega)]
    rw [show D' + 1 - 1 - (s + 1) = D' - 1 - s by omega]
    ring

theorem bitRev_double (s i : ℕ) : bitRev (s + 1) (2 * i) = bitRev s i := by
  rw [bitRev_succ]; simp [Nat.mul_mod_right, Nat.mul_div_cancel_left i (by norm_num : 0 < 2)]

theorem bitRev_double_add_one (s i : ℕ) : bitRev (s + 1) (2 * i + 1) = 2 ^ s + bitRev s i := by
  rw [bitRev_succ]
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [h1, h2, one_mul]

/-- The twiddle of block `i` at the stage with `2^s` blocks: `rev₁₀(2^s + i) = 2^(9-s) (2 rev_s(i) + 1)`. -/
theorem bitRev_stage (s i : ℕ) (hs : s < 10) (hi : i < 2 ^ s) :
    bitRev 10 (2 ^ s + i) = 2 ^ (9 - s) * (2 * bitRev s i + 1) := by
  rw [bitRev_top s 10 i hs hi, bitRev_low s 10 i hs.le hi]
  have : 2 ^ (10 - s) = 2 * 2 ^ (9 - s) := by
    rw [show 10 - s = (9 - s) + 1 by omega, pow_succ]; ring
  rw [show 10 - 1 - s = 9 - s by omega, this]; ring

theorem bitRev_complement (d : ℕ) : ∀ i, i < 2 ^ d → bitRev d (2 ^ d - 1 - i) = 2 ^ d - 1 - bitRev d i := by
  induction d with
  | zero => intro i hi; simp [bitRev]
  | succ d ih =>
    intro i hi
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    rw [hp] at hi ⊢
    have hm : (2 * 2 ^ d - 1 - i) % 2 = 1 - i % 2 := by omega
    have hd : (2 * 2 ^ d - 1 - i) / 2 = 2 ^ d - 1 - i / 2 := by omega
    rw [bitRev_succ, bitRev_succ, hm, hd, ih (i / 2) (by omega)]
    have := bitRev_lt d (i / 2)
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h] <;> omega

theorem bitRev_inj (d : ℕ) : ∀ i j, i < 2 ^ d → j < 2 ^ d → bitRev d i = bitRev d j → i = j := by
  induction d with
  | zero => intro i j hi hj _; simp at hi hj; omega
  | succ d ih =>
    intro i j hi hj h
    rw [bitRev_succ, bitRev_succ] at h
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    rw [hp] at hi hj
    have r1 := bitRev_lt d (i / 2)
    have r2 := bitRev_lt d (j / 2)
    have hmod : i % 2 = j % 2 ∧ bitRev d (i / 2) = bitRev d (j / 2) := by
      rcases Nat.mod_two_eq_zero_or_one i with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;> rw [h1, h2] at h <;> omega
    have := ih (i / 2) (j / 2) (by omega) (by omega) hmod.2
    omega

/-! ### Roots -/

instance fact_prime_Q : Fact (Nat.Prime Q) := ⟨by norm_num [Q]⟩

instance neZero_QQ : NeZero QQ := ⟨by norm_num [QQ]⟩

private theorem pow_eq_neg_one {M r : ℕ} [NeZero M] (h : (r ^ 1024 + 1) % M = 0) :
    (r : ZMod M) ^ 1024 = -1 := by
  have h' : ((r ^ 1024 + 1 : ℕ) : ZMod M) = ((0 : ℕ) : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by rw [h]; simp)
  push_cast at h'
  exact eq_neg_of_add_eq_zero_left h'

theorem qRoot_pow : (qRoot : ZMod Q) ^ 1024 = -1 :=
  pow_eq_neg_one (by decide +kernel)

theorem liftedRoot_pow : (liftedRoot : ZMod QQ) ^ 1024 = -1 :=
  pow_eq_neg_one (by decide +kernel)

theorem liftedRoot_mod : liftedRoot % Q = qRoot := by decide

/-! ## 3. Transforms -/

/-- Exponent of slot `i` in a transform of size `2^d`: the odd power `2 rev_d(i) + 1` of the
`2^(d+1)`-th root `ψ^(2^(10-d))` (`1024 / n` in preparation.tex). -/
def slotExp (d i : ℕ) : ℕ := 2 ^ (10 - d) * (2 * bitRev d i + 1)

/-- Value at slot `i` of the polynomial with coefficients `a 0, …, a (2^d - 1)`, in `ZMod M`. -/
def slotEval (M : ℕ) (ψ : ZMod M) (d : ℕ) (a : ℕ → ℤ) (i : ℕ) : ZMod M :=
  ∑ k ∈ range (2 ^ d), (a k : ZMod M) * ψ ^ (slotExp d i * k)

/-- Coefficients read from a list of words. -/
def natCoeff (a : List ℕ) (k : ℕ) : ℤ := (a.getD k 0 : ℤ)

/-- Coefficients read from a list of signed values. -/
def intCoeff (a : List ℤ) (k : ℕ) : ℤ := a.getD k 0

/-! ### List access helpers -/

theorem getD_append_left' (l l' : List ℕ) (r : ℕ) (h : r < l.length) :
    (l ++ l').getD r 0 = l.getD r 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' (l l' : List ℕ) (r : ℕ) (h : l.length ≤ r) :
    (l ++ l').getD r 0 = l'.getD (r - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_take' (l : List ℕ) (k r : ℕ) (h : r < k) : (l.take k).getD r 0 = l.getD r 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_drop' (l : List ℕ) (k r : ℕ) : (l.drop k).getD r 0 = l.getD (k + r) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_set' (l : List ℕ) (j x p : ℕ) (h : j < l.length) :
    (l.set j x).getD p 0 = if p = j then x else l.getD p 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hp : p = j
  · subst hp; simp [h]
  · simp [hp, Ne.symm hp]

theorem getD_of_ge' (l : List ℕ) (r : ℕ) (h : l.length ≤ r) : l.getD r 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) (r : ℕ) :
    ((List.range n).map f).getD r d = if r < n then f r else d := by
  by_cases h : r < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; simp [h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; simp [h]

/-! ### One stage on words -/

theorem blockLoop_spec (P : ℕ) (inv : Bool) (t : Twiddle) (count : ℕ) :
    ∀ (k j : ℕ) (lo hi : List ℕ), count - j = k → count ≤ lo.length → count ≤ hi.length →
      (blockLoop P inv t count lo hi j).1.length = lo.length ∧
      (blockLoop P inv t count lo hi j).2.length = hi.length ∧
      ∀ p, (blockLoop P inv t count lo hi j).1.getD p 0 =
          (if j ≤ p ∧ p < count then (butterfly P inv (lo.getD p 0) (hi.getD p 0) t).1
            else lo.getD p 0) ∧
        (blockLoop P inv t count lo hi j).2.getD p 0 =
          (if j ≤ p ∧ p < count then (butterfly P inv (lo.getD p 0) (hi.getD p 0) t).2
            else hi.getD p 0) := by
  intro k
  induction k with
  | zero =>
    intro j lo hi hk hlo hhi
    rw [blockLoop, dite_eq_right (by omega)]
    refine ⟨rfl, rfl, fun p => ?_⟩
    have : ¬ (j ≤ p ∧ p < count) := by omega
    simp [this]
  | succ k ih =>
    intro j lo hi hk hlo hhi
    rw [blockLoop, dite_eq_left (by omega)]
    obtain ⟨h1, h2, h3⟩ := ih (j + 1)
      (lo.set j (butterfly P inv (lo.getD j 0) (hi.getD j 0) t).1)
      (hi.set j (butterfly P inv (lo.getD j 0) (hi.getD j 0) t).2)
      (by omega) (by simp; omega) (by simp; omega)
    refine ⟨by simpa using h1, by simpa using h2, fun p => ?_⟩
    obtain ⟨e1, e2⟩ := h3 p
    rw [e1, e2, getD_set' _ _ _ _ (by omega), getD_set' _ _ _ _ (by omega)]
    by_cases hp : p = j
    · subst hp
      have : p < count := by omega
      simp [this]
    · simp only [ite_eq_right hp]
      by_cases hq : j + 1 ≤ p ∧ p < count
      · have : j ≤ p ∧ p < count := by omega
        simp only [ite_eq_left hq, ite_eq_left this, and_self]
      · have : ¬ (j ≤ p ∧ p < count) := by omega
        simp only [ite_eq_right hq, ite_eq_right this, and_self]

theorem butterflyBlock_spec (P : ℕ) (inv : Bool) (lo hi : List ℕ) (t : Twiddle)
    (h : lo.length = hi.length) :
    (butterflyBlock P inv lo hi t).1.length = lo.length ∧
      (butterflyBlock P inv lo hi t).2.length = hi.length ∧
      ∀ p, p < lo.length →
        (butterflyBlock P inv lo hi t).1.getD p 0 = (butterfly P inv (lo.getD p 0) (hi.getD p 0) t).1 ∧
        (butterflyBlock P inv lo hi t).2.getD p 0 = (butterfly P inv (lo.getD p 0) (hi.getD p 0) t).2 := by
  unfold butterflyBlock
  obtain ⟨h1, h2, h3⟩ := blockLoop_spec P inv t (min lo.length hi.length) _ 0 lo hi rfl
    (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  refine ⟨h1, h2, fun p hp => ?_⟩
  obtain ⟨e1, e2⟩ := h3 p
  have : 0 ≤ p ∧ p < min lo.length hi.length := by omega
  rw [e1, e2]; simp [this]

/-- The value written at position `r` of a stage (block `r / len`, offset `r % len`). -/
def stageOut (P : ℕ) (inv : Bool) (table : List Twiddle) (m len half i : ℕ) (rem : List ℕ)
    (r : ℕ) : ℕ :=
  if r % len < half then
    (butterfly P inv (rem.getD r 0) (rem.getD (r + half) 0) (table.getD (m + (i + r / len)) ⟨0, 0⟩)).1
  else
    (butterfly P inv (rem.getD (r - half) 0) (rem.getD r 0) (table.getD (m + (i + r / len)) ⟨0, 0⟩)).2

theorem stageLoop_spec (P : ℕ) (inv : Bool) (table : List Twiddle) (m len half : ℕ)
    (hlen : len = 2 * half) (hh : 0 < half) :
    ∀ (k i : ℕ) (done rem : List ℕ), m - i = k → rem.length = (m - i) * len →
      (stageLoop P inv table m len half done rem i).length = done.length + rem.length ∧
      (∀ r, r < done.length → (stageLoop P inv table m len half done rem i).getD r 0 = done.getD r 0) ∧
      ∀ r, r < rem.length →
        (stageLoop P inv table m len half done rem i).getD (done.length + r) 0 =
          stageOut P inv table m len half i rem r := by
  intro k
  induction k with
  | zero =>
    intro i done rem hk hrem
    rw [stageLoop, dite_eq_right (by omega)]
    have h0 : rem.length = 0 := by rw [hrem, show m - i = 0 by omega]; simp
    refine ⟨by simp, fun r hr => getD_append_left' _ _ _ hr, fun r hr => by omega⟩
  | succ k ih =>
    intro i done rem hk hrem
    rw [stageLoop, dite_eq_left (by omega)]
    dsimp only
    have hlenrem : len ≤ rem.length := by
      rw [hrem, show m - i = k + 1 by omega]; nlinarith
    set lo := (rem.take len).take half with hlo
    set hi := (rem.take len).drop half with hhi
    have hlol : lo.length = half := by simp [hlo]; omega
    have hhil : hi.length = half := by simp [hhi]; omega
    obtain ⟨b1, b2, b3⟩ := butterflyBlock_spec P inv lo hi (table.getD (m + i) ⟨0, 0⟩) (by omega)
    set out := butterflyBlock P inv lo hi (table.getD (m + i) ⟨0, 0⟩) with hout
    have hdl : (done ++ (out.1 ++ out.2)).length = done.length + len := by
      simp [b1, b2, hlol, hhil]; omega
    obtain ⟨i1, i2, i3⟩ := ih (i + 1) (done ++ (out.1 ++ out.2)) (rem.drop len) (by omega)
      (by simp [hrem]; rw [show m - (i + 1) = k by omega, show m - i = k + 1 by omega]; ring_nf; omega)
    refine ⟨by rw [i1, hdl]; simp; omega, fun r hr => ?_, fun r hr => ?_⟩
    · rw [i2 r (by rw [hdl]; omega), getD_append_left' _ _ _ hr]
    · by_cases hr' : r < len
      · rw [i2 _ (by rw [hdl]; omega), getD_append_right' _ _ _ (by omega),
          show done.length + r - done.length = r by omega]
        unfold stageOut
        have hdiv : r / len = 0 := Nat.div_eq_of_lt hr'
        have hmod : r % len = r := Nat.mod_eq_of_lt hr'
        rw [hdiv, hmod, Nat.add_zero]
        by_cases hrh : r < half
        · rw [ite_eq_left hrh, getD_append_left' _ _ _ (by omega), (b3 r (by omega)).1]
          rw [hlo, hhi, getD_take' _ _ _ hrh, getD_take' _ _ _ (by omega), getD_drop',
            getD_take' _ _ _ (by omega), Nat.add_comm half r]
        · rw [ite_eq_right hrh, getD_append_right' _ _ _ (by omega), b1, hlol, (b3 (r - half) (by omega)).2]
          rw [hlo, hhi, getD_take' _ _ _ (by omega), getD_take' _ _ _ (by omega), getD_drop',
            getD_take' _ _ _ (by omega), show half + (r - half) = r by omega]
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + len := ⟨r - len, by omega⟩
        have := i3 r' (by simp; omega)
        rw [hdl, show done.length + len + r' = done.length + (r' + len) by omega] at this
        rw [this]
        unfold stageOut
        have hl0 : 0 < len := by omega
        rw [Nat.add_div_right r' hl0, Nat.add_mod_right]
        simp only [getD_drop']
        by_cases hrh : r' % len < half
        · rw [ite_eq_left hrh, ite_eq_left hrh]
          rw [show len + r' = r' + len by omega, show len + (r' + half) = r' + len + half by omega,
            show m + (i + 1 + r' / len) = m + (i + (r' / len + 1)) by omega]
        · rw [ite_eq_right hrh, ite_eq_right hrh]
          have : half ≤ r' := le_trans (not_lt.1 hrh) (Nat.mod_le _ _)
          rw [show len + (r' - half) = r' + len - half by omega, show len + r' = r' + len by omega,
            show m + (i + 1 + r' / len) = m + (i + (r' / len + 1)) by omega]

/-! ### Residue model of a stage -/

/-- Residues of a word list (zero past its end). -/
def res (P : ℕ) (a : List ℕ) (p : ℕ) : ZMod P := ((a.getD p 0 : ℕ) : ZMod P)

/-- Twiddle exponent of block `i` at the stage with `2^s` blocks (`table[2^s + i]`). -/
def twExp (s i : ℕ) : ℕ := bitRev 10 (2 ^ s + i)

/-- One forward stage on residues: blocks of length `L = n / 2^s`, halves `L / 2`. -/
def fwdZ (P : ℕ) (ψ : ZMod P) (n s : ℕ) (v : ℕ → ZMod P) (p : ℕ) : ZMod P :=
  if p < n then
    if p % (n / 2 ^ s) < n / 2 ^ s / 2 then
      v p + ψ ^ twExp s (p / (n / 2 ^ s)) * v (p + n / 2 ^ s / 2)
    else v (p - n / 2 ^ s / 2) - ψ ^ twExp s (p / (n / 2 ^ s)) * v p
  else 0

/-- One inverse stage on residues (inverse twiddle `ψ^((2048 - e) mod 2048)`). -/
def invZ (P : ℕ) (ψ : ZMod P) (n s : ℕ) (v : ℕ → ZMod P) (p : ℕ) : ZMod P :=
  if p < n then
    if p % (n / 2 ^ s) < n / 2 ^ s / 2 then v p + v (p + n / 2 ^ s / 2)
    else (v (p - n / 2 ^ s / 2) - v p) * ψ ^ ((2048 - twExp s (p / (n / 2 ^ s))) % 2048)
  else 0

theorem res_of_ge (P : ℕ) (a : List ℕ) (p : ℕ) (h : a.length ≤ p) : res P a p = 0 := by
  unfold res; rw [getD_of_ge' a p h]; simp

private theorem divmod_of (p D q r : ℕ) (hD : 0 < D) (hp : p = D * q + r) (hr : r < D) :
    p / D = q ∧ p % D = r := by
  subst hp
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Block geometry of stage `s` in a transform of size `2^d`. -/
private theorem geom (d s : ℕ) (hsd : s < d) :
    2 ^ d / 2 ^ s = 2 * 2 ^ (d - s - 1) ∧ 2 ^ d / 2 ^ (s + 1) = 2 ^ (d - s - 1) ∧
      2 ^ d = 2 ^ s * (2 * 2 ^ (d - s - 1)) := by
  have e1 : 2 * 2 ^ (d - s - 1) = 2 ^ (d - s) := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, Nat.pow_div hsd.le (by norm_num)]
  · rw [Nat.pow_div (by omega) (by norm_num), Nat.sub_add_eq]
  · rw [e1, ← pow_add]; congr 1; omega

theorem twExp_lt (s i : ℕ) : twExp s i < 1024 := bitRev_lt 10 _

theorem stage_fwd (P root d s : ℕ) (hP1 : 1 < P) (hP : P ≤ 2 ^ 30) (hsd : s < d) (hd : d ≤ 10)
    (a : List ℕ) (ha : a.length = 2 ^ d) (hin : ∀ p, a.getD p 0 < 4 * P) :
    (transformStage P false a (twiddles P root false) (2 ^ s)).length = 2 ^ d ∧
      (∀ p, (transformStage P false a (twiddles P root false) (2 ^ s)).getD p 0 < 4 * P) ∧
      ∀ p, res P (transformStage P false a (twiddles P root false) (2 ^ s)) p =
        fwdZ P (root : ZMod P) (2 ^ d) s (res P a) p := by
  obtain ⟨g1, g2, g3⟩ := geom d s hsd
  set h := 2 ^ (d - s - 1) with hh
  have hh0 : 0 < h := by positivity
  have h30 : (2:ℕ) ^ 30 = 1073741824 := by norm_num
  have hP32 : P ≤ 2 ^ 32 := by rw [h30] at hP; norm_num; omega
  have hlenL : a.length / 2 ^ s = 2 * h := by rw [ha, g1]
  unfold transformStage
  dsimp only
  rw [hlenL, show 2 * h / 2 = h by omega]
  obtain ⟨l1, l2, l3⟩ := stageLoop_spec P false (twiddles P root false) (2 ^ s) (2 * h) h rfl hh0
    (2 ^ s - 0) 0 [] a rfl (by rw [Nat.sub_zero, ha, g3])
  simp only [List.length_nil, Nat.zero_add] at l1 l3
  have hval : ∀ p, p < 2 ^ d →
      (stageLoop P false (twiddles P root false) (2 ^ s) (2 * h) h [] a 0).getD p 0 < 4 * P ∧
      res P (stageLoop P false (twiddles P root false) (2 ^ s) (2 * h) h [] a 0) p =
        fwdZ P (root : ZMod P) (2 ^ d) s (res P a) p := by
    intro p hp
    have hq := l3 p (by rw [ha]; exact hp)
    unfold res
    rw [hq]
    unfold stageOut fwdZ
    rw [ite_eq_left hp, g1, show 2 * h / 2 = h by omega, Nat.zero_add]
    have hi : p / (2 * h) < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [g3] at hp; linarith
    have htw : (twiddles P root false).getD (2 ^ s + p / (2 * h)) ⟨0, 0⟩ =
        shoupTwiddle (root ^ twExp s (p / (2 * h)) % P) P := by
      rw [twiddles_getD P root false hP1 hP32 _ (by
        have : 2 ^ s + p / (2 * h) < 2 ^ s + 2 ^ s := by omega
        have h2 : 2 ^ s + 2 ^ s ≤ 2 ^ 10 := by
          rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)]
      rfl
    rw [htw]
    have hw : root ^ twExp s (p / (2 * h)) % P < P := Nat.mod_lt _ (by omega)
    have hwz : (((root ^ twExp s (p / (2 * h)) % P : ℕ)) : ZMod P) = (root : ZMod P) ^ twExp s (p / (2 * h)) := by
      rw [ZMod.natCast_mod]; push_cast; rfl
    have h4 : 4 * P ≤ 2 ^ 32 := by rw [h30] at hP; norm_num; omega
    by_cases hj : p % (2 * h) < h
    · rw [ite_eq_left hj, ite_eq_left hj]
      obtain ⟨f1, -, f3, -⟩ := forwardButterfly_spec P (a.getD p 0) (a.getD (p + h) 0) _ hP hw
        (hin p) (lt_of_lt_of_le (hin _) h4)
      simp only [butterfly, Bool.false_eq_true, ite_false]
      refine ⟨f1, ?_⟩
      rw [f3, hwz]; ring
    · rw [ite_eq_right hj, ite_eq_right hj]
      obtain ⟨-, f2, -, f4⟩ := forwardButterfly_spec P (a.getD (p - h) 0) (a.getD p 0) _ hP hw
        (hin _) (lt_of_lt_of_le (hin _) h4)
      simp only [butterfly, Bool.false_eq_true, ite_false]
      refine ⟨f2, ?_⟩
      rw [f4, hwz]; ring
  refine ⟨by rw [l1, ha], fun p => ?_, fun p => ?_⟩
  · by_cases hp : p < 2 ^ d
    · exact (hval p hp).1
    · rw [getD_of_ge' _ _ (by rw [l1, ha]; omega)]; omega
  · by_cases hp : p < 2 ^ d
    · exact (hval p hp).2
    · rw [res_of_ge _ _ _ (by rw [l1, ha]; omega)]; unfold fwdZ; rw [ite_eq_right hp]

theorem stage_inv (P root d s : ℕ) (hP1 : 1 < P) (hP : P ≤ 2 ^ 30) (hsd : s < d) (hd : d ≤ 10)
    (a : List ℕ) (ha : a.length = 2 ^ d) (hin : ∀ p, a.getD p 0 < 4 * P) :
    (transformStage P true a (twiddles P root true) (2 ^ s)).length = 2 ^ d ∧
      (∀ p, (transformStage P true a (twiddles P root true) (2 ^ s)).getD p 0 < 4 * P) ∧
      ∀ p, res P (transformStage P true a (twiddles P root true) (2 ^ s)) p =
        invZ P (root : ZMod P) (2 ^ d) s (res P a) p := by
  obtain ⟨g1, g2, g3⟩ := geom d s hsd
  set h := 2 ^ (d - s - 1) with hh
  have hh0 : 0 < h := by positivity
  have h30 : (2:ℕ) ^ 30 = 1073741824 := by norm_num
  have hP32 : P ≤ 2 ^ 32 := by rw [h30] at hP; norm_num; omega
  have hlenL : a.length / 2 ^ s = 2 * h := by rw [ha, g1]
  unfold transformStage
  dsimp only
  rw [hlenL, show 2 * h / 2 = h by omega]
  obtain ⟨l1, l2, l3⟩ := stageLoop_spec P true (twiddles P root true) (2 ^ s) (2 * h) h rfl hh0
    (2 ^ s - 0) 0 [] a rfl (by rw [Nat.sub_zero, ha, g3])
  simp only [List.length_nil, Nat.zero_add] at l1 l3
  have hval : ∀ p, p < 2 ^ d →
      (stageLoop P true (twiddles P root true) (2 ^ s) (2 * h) h [] a 0).getD p 0 < 4 * P ∧
      res P (stageLoop P true (twiddles P root true) (2 ^ s) (2 * h) h [] a 0) p =
        invZ P (root : ZMod P) (2 ^ d) s (res P a) p := by
    intro p hp
    have hq := l3 p (by rw [ha]; exact hp)
    unfold res
    rw [hq]
    unfold stageOut invZ
    rw [ite_eq_left hp, g1, show 2 * h / 2 = h by omega, Nat.zero_add]
    have hi : p / (2 * h) < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [g3] at hp; linarith
    have htw : (twiddles P root true).getD (2 ^ s + p / (2 * h)) ⟨0, 0⟩ =
        shoupTwiddle (root ^ ((2048 - twExp s (p / (2 * h))) % 2048) % P) P := by
      rw [twiddles_getD P root true hP1 hP32 _ (by
        have : 2 ^ s + p / (2 * h) < 2 ^ s + 2 ^ s := by omega
        have h2 : 2 ^ s + 2 ^ s ≤ 2 ^ 10 := by
          rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)]
      rfl
    rw [htw]
    have hw : root ^ ((2048 - twExp s (p / (2 * h))) % 2048) % P < P := Nat.mod_lt _ (by omega)
    have hwz : (((root ^ ((2048 - twExp s (p / (2 * h))) % 2048) % P : ℕ)) : ZMod P) =
        (root : ZMod P) ^ ((2048 - twExp s (p / (2 * h))) % 2048) := by
      rw [ZMod.natCast_mod]; push_cast; rfl
    by_cases hj : p % (2 * h) < h
    · rw [ite_eq_left hj, ite_eq_left hj]
      obtain ⟨f1, -, f3, -⟩ := inverseButterfly_spec P (a.getD p 0) (a.getD (p + h) 0) _ hP hw
        (hin p) (hin _)
      simp only [butterfly, ite_true]
      exact ⟨f1, f3⟩
    · rw [ite_eq_right hj, ite_eq_right hj]
      obtain ⟨-, f2, -, f4⟩ := inverseButterfly_spec P (a.getD (p - h) 0) (a.getD p 0) _ hP hw
        (hin _) (hin _)
      simp only [butterfly, ite_true]
      refine ⟨by omega, ?_⟩
      rw [f4, hwz]
  refine ⟨by rw [l1, ha], fun p => ?_, fun p => ?_⟩
  · by_cases hp : p < 2 ^ d
    · exact (hval p hp).1
    · rw [getD_of_ge' _ _ (by rw [l1, ha]; omega)]; omega
  · by_cases hp : p < 2 ^ d
    · exact (hval p hp).2
    · rw [res_of_ge _ _ _ (by rw [l1, ha]; omega)]; unfold invZ; rw [ite_eq_right hp]

/-! ### Algebra of the stages -/

/-- Level-`s` representation of the coefficient vector `y`: block `i` of length `L = n / 2^s`
holds `y` reduced modulo `x^L - ψ^(slotExp s i)`. -/
def rep (P : ℕ) (ψ : ZMod P) (n s : ℕ) (y : ℕ → ZMod P) (p : ℕ) : ZMod P :=
  if p < n then
    ∑ t ∈ range (2 ^ s), y (p % (n / 2 ^ s) + t * (n / 2 ^ s)) * ψ ^ (slotExp s (p / (n / 2 ^ s)) * t)
  else 0

theorem sum_range_two_mul {R : Type*} [AddCommMonoid R] (f : ℕ → R) (T : ℕ) :
    ∑ t ∈ range (2 * T), f t = ∑ t ∈ range T, f (2 * t) + ∑ t ∈ range T, f (2 * t + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show 2 * (T + 1) = 2 * T + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    abel

theorem psi_2048 {P : ℕ} (ψ : ZMod P) (hψ : ψ ^ 1024 = -1) : ψ ^ 2048 = 1 := by
  rw [show 2048 = 1024 * 2 by norm_num, pow_mul, hψ]; norm_num

/-- The exponents of the two children of block `i`. -/
private theorem child_exps (s i : ℕ) (hs : s < 10) (hi : i < 2 ^ s) :
    slotExp s i = 2 * twExp s i ∧ slotExp (s + 1) (2 * i) = twExp s i ∧
      slotExp (s + 1) (2 * i + 1) = twExp s i + 1024 := by
  have he := bitRev_stage s i hs hi
  unfold twExp slotExp
  rw [he, bitRev_double, bitRev_double_add_one]
  have e1 : 2 ^ (10 - s) = 2 * 2 ^ (9 - s) := by
    rw [show 10 - s = (9 - s) + 1 by omega, pow_succ]; ring
  have e2 : 10 - (s + 1) = 9 - s := by omega
  have e3 : 2 ^ (9 - s) * 2 ^ (s + 1) = 1024 := by
    rw [← pow_add, show 9 - s + (s + 1) = 10 by omega]; norm_num
  refine ⟨by rw [e1]; ring, by rw [e2], ?_⟩
  rw [e2]
  calc 2 ^ (9 - s) * (2 * (2 ^ s + bitRev s i) + 1)
      = 2 ^ (9 - s) * (2 * bitRev s i + 1) + 2 ^ (9 - s) * 2 ^ (s + 1) := by ring
    _ = _ := by rw [e3]

theorem rep_step (P : ℕ) (ψ : ZMod P) (hψ : ψ ^ 1024 = -1) (d s : ℕ) (hsd : s < d) (hd : d ≤ 10)
    (y : ℕ → ZMod P) (p : ℕ) :
    fwdZ P ψ (2 ^ d) s (rep P ψ (2 ^ d) s y) p = rep P ψ (2 ^ d) (s + 1) y p := by
  obtain ⟨g1, g2, g3⟩ := geom d s hsd
  set h := 2 ^ (d - s - 1) with hh
  have hh0 : 0 < h := by positivity
  unfold fwdZ rep
  rw [g1, g2, show 2 * h / 2 = h by omega]
  by_cases hp : p < 2 ^ d
  swap
  · simp only [ite_eq_right hp]
  simp only [ite_eq_left hp]
  set i := p / (2 * h) with hi_def
  set j := p % (2 * h) with hj_def
  have hpij : p = 2 * h * i + j := (Nat.div_add_mod p (2 * h)).symm
  have hj2 : j < 2 * h := Nat.mod_lt _ (by omega)
  have hi : i < 2 ^ s := by
    rw [hi_def, Nat.div_lt_iff_lt_mul (by omega)]; rw [g3] at hp; linarith
  obtain ⟨c1, c2, c3⟩ := child_exps s i (by omega) hi
  have h2048 := psi_2048 ψ hψ
  rw [show 2 ^ (s + 1) = 2 * 2 ^ s by ring, sum_range_two_mul]
  by_cases hjh : j < h
  · rw [ite_eq_left hjh]
    have hph : p + h < 2 ^ d := by
      rw [g3]; have : i + 1 ≤ 2 ^ s := hi
      nlinarith
    rw [ite_eq_left hph]
    obtain ⟨d1, d2⟩ := divmod_of (p + h) (2 * h) i (j + h) (by omega) (by rw [hpij]; ring) (by omega)
    obtain ⟨d3, d4⟩ := divmod_of p h (2 * i) j hh0 (by rw [hpij]; ring) hjh
    rw [d1, d2, d3, d4, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [c1, c2, show j + 2 * t * h = j + t * (2 * h) by ring,
        show twExp s i * (2 * t) = 2 * twExp s i * t by ring]
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [c1, c2, show j + (2 * t + 1) * h = j + h + t * (2 * h) by ring,
        show twExp s i * (2 * t + 1) = twExp s i + 2 * twExp s i * t by ring, pow_add]
      ring
  · rw [ite_eq_right hjh]
    have hhj : h ≤ j := by omega
    obtain ⟨d1, d2⟩ := divmod_of (p - h) (2 * h) i (j - h) (by omega)
      (by rw [hpij]; zify [hhj, show h ≤ 2 * h * i + j by nlinarith]; ring) (by omega)
    obtain ⟨d3, d4⟩ := divmod_of p h (2 * i + 1) (j - h) hh0
      (by rw [hpij]; zify [hhj]; ring) (by omega)
    have hp_h : p - h < 2 ^ d := by omega
    rw [ite_eq_left hp_h, d1, d2, d3, d4, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [c1, c3, show j - h + 2 * t * h = j - h + t * (2 * h) by ring,
        show (twExp s i + 1024) * (2 * t) = 2 * twExp s i * t + 2048 * t by ring,
        pow_add, pow_mul ψ 2048 t, h2048, one_pow, mul_one]
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [c1, c3, show j - h + (2 * t + 1) * h = j + t * (2 * h) by zify [hhj]; ring,
        show (twExp s i + 1024) * (2 * t + 1) = 2 * twExp s i * t + twExp s i + 1024 + 2048 * t by ring,
        pow_add, pow_add, pow_add, pow_mul ψ 2048 t, h2048, one_pow, mul_one, hψ]
      ring

theorem fwd_inv (P : ℕ) (ψ : ZMod P) (hψ : ψ ^ 1024 = -1) (d s : ℕ) (hsd : s < d) (_hd : d ≤ 10)
    (v : ℕ → ZMod P) (p : ℕ) :
    fwdZ P ψ (2 ^ d) s (invZ P ψ (2 ^ d) s v) p = if p < 2 ^ d then 2 * v p else 0 := by
  obtain ⟨g1, g2, g3⟩ := geom d s hsd
  set h := 2 ^ (d - s - 1) with hh
  have hh0 : 0 < h := by positivity
  unfold fwdZ invZ
  rw [g1, show 2 * h / 2 = h by omega]
  by_cases hp : p < 2 ^ d
  swap
  · simp only [ite_eq_right hp]
  simp only [ite_eq_left hp]
  set i := p / (2 * h) with hi_def
  set j := p % (2 * h) with hj_def
  have hpij : p = 2 * h * i + j := (Nat.div_add_mod p (2 * h)).symm
  have hj2 : j < 2 * h := Nat.mod_lt _ (by omega)
  have hi : i < 2 ^ s := by
    rw [hi_def, Nat.div_lt_iff_lt_mul (by omega)]; rw [g3] at hp; linarith
  have hww : ψ ^ twExp s i * ψ ^ ((2048 - twExp s i) % 2048) = 1 := by
    have := twExp_lt s i
    rcases Nat.eq_zero_or_pos (twExp s i) with h0 | h0
    · rw [h0]; simp
    · rw [Nat.mod_eq_of_lt (by omega), ← pow_add,
        show twExp s i + (2048 - twExp s i) = 2048 by omega, psi_2048 ψ hψ]
  by_cases hjh : j < h
  · have hph : p + h < 2 ^ d := by
      rw [g3]; have : i + 1 ≤ 2 ^ s := hi
      nlinarith
    obtain ⟨d1, d2⟩ := divmod_of (p + h) (2 * h) i (j + h) (by omega) (by rw [hpij]; ring) (by omega)
    simp only [ite_eq_left hjh, ite_eq_left hph, d1, d2, ite_eq_right (show ¬ (j + h < h) by omega),
      Nat.add_sub_cancel]
    linear_combination (v p - v (p + h)) * hww
  · have hhj : h ≤ j := by omega
    have hp_h : p - h < 2 ^ d := by omega
    obtain ⟨d1, d2⟩ := divmod_of (p - h) (2 * h) i (j - h) (by omega)
      (by rw [hpij]; zify [hhj, show h ≤ 2 * h * i + j by nlinarith]; ring) (by omega)
    simp only [ite_eq_right hjh, ite_eq_left hp_h, d1, d2, ite_eq_left (show j - h < h by omega),
      show p - h + h = p by omega]
    linear_combination -(v (p - h) - v p) * hww

theorem fwdZ_smul (P : ℕ) (ψ : ZMod P) (n s : ℕ) (c : ZMod P) (v : ℕ → ZMod P) (p : ℕ) :
    fwdZ P ψ n s (fun q => c * v q) p = c * fwdZ P ψ n s v p := by
  unfold fwdZ; split_ifs <;> ring

theorem invZ_of_ge (P : ℕ) (ψ : ZMod P) (n s : ℕ) (v : ℕ → ZMod P) (p : ℕ) (hp : n ≤ p) :
    invZ P ψ n s v p = 0 := by
  unfold invZ; rw [ite_eq_right (by omega)]

theorem rep_zero (P : ℕ) (ψ : ZMod P) (n : ℕ) (y : ℕ → ZMod P) (p : ℕ) :
    rep P ψ n 0 y p = if p < n then y p else 0 := by
  unfold rep
  split_ifs with hp
  · simp [Nat.mod_eq_of_lt hp]
  · rfl

theorem rep_top (P : ℕ) (ψ : ZMod P) (d : ℕ) (y : ℕ → ZMod P) (p : ℕ) :
    rep P ψ (2 ^ d) d y p = if p < 2 ^ d then ∑ t ∈ range (2 ^ d), y t * ψ ^ (slotExp d p * t) else 0 := by
  unfold rep
  rw [Nat.div_self (by positivity)]
  simp [Nat.mod_one]

/-- Forward stages `0, …, k-1` applied to residues. -/
def fwdIter (P : ℕ) (ψ : ZMod P) (n : ℕ) : ℕ → (ℕ → ZMod P) → (ℕ → ZMod P)
  | 0, v => v
  | k + 1, v => fwdZ P ψ n k (fwdIter P ψ n k v)

/-- Inverse stages `k-1, …, 0` applied to residues. -/
def invIter (P : ℕ) (ψ : ZMod P) (n : ℕ) : ℕ → (ℕ → ZMod P) → (ℕ → ZMod P)
  | 0, v => v
  | k + 1, v => invIter P ψ n k (invZ P ψ n k v)

theorem fwdIter_rep (P : ℕ) (ψ : ZMod P) (hψ : ψ ^ 1024 = -1) (d : ℕ) (hd : d ≤ 10)
    (y : ℕ → ZMod P) (hy : ∀ p, 2 ^ d ≤ p → y p = 0) :
    ∀ k, k ≤ d → fwdIter P ψ (2 ^ d) k y = rep P ψ (2 ^ d) k y := by
  intro k
  induction k with
  | zero =>
    intro _; funext p; rw [rep_zero]; simp only [fwdIter]
    split_ifs with hp
    · rfl
    · exact hy p (by omega)
  | succ k ih =>
    intro hk; funext p
    simp only [fwdIter]; rw [ih (by omega)]
    exact rep_step P ψ hψ d k (by omega) hd y p

theorem invIter_of_ge (P : ℕ) (ψ : ZMod P) (n : ℕ) :
    ∀ k (v : ℕ → ZMod P), (∀ p, n ≤ p → v p = 0) → ∀ p, n ≤ p → invIter P ψ n k v p = 0 := by
  intro k
  induction k with
  | zero => intro v hv p hp; exact hv p hp
  | succ k ih =>
    intro v hv p hp
    simp only [invIter]
    exact ih _ (fun q hq => invZ_of_ge P ψ n k v q hq) p hp

theorem fwdIter_invIter (P : ℕ) (ψ : ZMod P) (hψ : ψ ^ 1024 = -1) (d : ℕ) (hd : d ≤ 10) :
    ∀ k, k ≤ d → ∀ (v : ℕ → ZMod P), (∀ p, 2 ^ d ≤ p → v p = 0) →
      fwdIter P ψ (2 ^ d) k (invIter P ψ (2 ^ d) k v) = fun p => 2 ^ k * v p := by
  intro k
  induction k with
  | zero => intro _ v _; funext p; simp [fwdIter, invIter]
  | succ k ih =>
    intro hk v hv
    funext p
    simp only [fwdIter, invIter]
    rw [ih (by omega) _ (fun q hq => invZ_of_ge P ψ _ k v q hq)]
    rw [fwdZ_smul, fwd_inv P ψ hψ d k (by omega) hd]
    split_ifs with hp
    · ring
    · rw [hv p (by omega)]; ring

/-! ### The loops on words -/

theorem forwardLoop_res (P root d : ℕ) (hP1 : 1 < P) (hP : P ≤ 2 ^ 30) (hd : d ≤ 10)
    (v0 : ℕ → ZMod P) :
    ∀ k s fuel (a : List ℕ), d - s = k → s ≤ d → k ≤ fuel → a.length = 2 ^ d →
      (∀ p, a.getD p 0 < 4 * P) → (∀ p, res P a p = fwdIter P (root : ZMod P) (2 ^ d) s v0 p) →
      (forwardLoop P (twiddles P root false) fuel a (2 ^ s)).length = 2 ^ d ∧
      (∀ p, (forwardLoop P (twiddles P root false) fuel a (2 ^ s)).getD p 0 < 4 * P) ∧
      ∀ p, res P (forwardLoop P (twiddles P root false) fuel a (2 ^ s)) p =
        fwdIter P (root : ZMod P) (2 ^ d) d v0 p := by
  intro k
  induction k with
  | zero =>
    intro s fuel a hk hs hf ha hin hres
    have hsd : s = d := by omega
    subst hsd
    have hstop : forwardLoop P (twiddles P root false) fuel a (2 ^ s) = a := by
      cases fuel with
      | zero => rfl
      | succ f => simp only [forwardLoop]; rw [ite_eq_right (by omega)]
    rw [hstop]; exact ⟨ha, hin, hres⟩
  | succ k ih =>
    intro s fuel a hk hs hf ha hin hres
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hsd : s < d := by omega
    have hlt : 2 ^ s < a.length := by rw [ha]; exact Nat.pow_lt_pow_right (by norm_num) hsd
    simp only [forwardLoop]
    rw [ite_eq_left hlt, show 2 ^ s * 2 = 2 ^ (s + 1) by ring]
    obtain ⟨t1, t2, t3⟩ := stage_fwd P root d s hP1 hP hsd hd a ha hin
    refine ih (s + 1) f _ (by omega) (by omega) (by omega) t1 t2 (fun p => ?_)
    rw [t3 p]; simp only [fwdIter]
    congr 1; funext q; exact hres q

theorem inverseLoop_res (P root d : ℕ) (hP1 : 1 < P) (hP : P ≤ 2 ^ 30) (hd : d ≤ 10) :
    ∀ s (a : List ℕ), s < d → a.length = 2 ^ d → (∀ p, a.getD p 0 < 4 * P) →
      (inverseLoop P (twiddles P root true) a (2 ^ s)).length = 2 ^ d ∧
      (∀ p, (inverseLoop P (twiddles P root true) a (2 ^ s)).getD p 0 < 4 * P) ∧
      ∀ p, res P (inverseLoop P (twiddles P root true) a (2 ^ s)) p =
        invIter P (root : ZMod P) (2 ^ d) (s + 1) (res P a) p := by
  intro s
  induction s with
  | zero =>
    intro a hsd ha hin
    rw [inverseLoop, dite_eq_left (by norm_num), show 2 ^ 0 / 2 = 0 by norm_num, inverseLoop,
      dite_eq_right (by norm_num)]
    obtain ⟨t1, t2, t3⟩ := stage_inv P root d 0 hP1 hP hsd hd a ha hin
    exact ⟨t1, t2, fun p => by rw [t3 p]; rfl⟩
  | succ s ih =>
    intro a hsd ha hin
    rw [inverseLoop, dite_eq_left (by positivity), show 2 ^ (s + 1) / 2 = 2 ^ s by
      rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]]
    obtain ⟨t1, t2, t3⟩ := stage_inv P root d (s + 1) hP1 hP hsd hd a ha hin
    obtain ⟨u1, u2, u3⟩ := ih _ (by omega) t1 t2
    refine ⟨u1, u2, fun p => ?_⟩
    rw [u3 p]
    have : res P (transformStage P true a (twiddles P root true) (2 ^ (s + 1))) =
        invZ P (root : ZMod P) (2 ^ d) (s + 1) (res P a) := funext t3
    rw [this]; rfl

private theorem bound_getD (l : List ℕ) (B : ℕ) (hB : 0 < B) (h : ∀ x ∈ l, x < B) (p : ℕ) :
    l.getD p 0 < B := by
  by_cases hp : p < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    exact h _ (List.getElem_mem hp)
  · rw [getD_of_ge' _ _ (by omega)]; exact hB

private theorem bound_mem (l : List ℕ) (B : ℕ) (h : ∀ p, l.getD p 0 < B) : ∀ x ∈ l, x < B := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
  have := h p
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at this

private theorem slotEval_natCoeff (P : ℕ) (ψ : ZMod P) (d : ℕ) (a : List ℕ) (i : ℕ) (hi : i < 2 ^ d) :
    slotEval P ψ d (natCoeff a) i = rep P ψ (2 ^ d) d (res P a) i := by
  rw [rep_top, ite_eq_left hi]
  unfold slotEval natCoeff res
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Int.cast_natCast]

theorem getD_map0 (l : List ℕ) (f : ℕ → ℕ) (hf : f 0 = 0) (k : ℕ) :
    (l.map f).getD k 0 = f (l.getD k 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [hf]

/-- Forward stages (`m = 1, 2, …`) modulo `P`: inputs below `4P` give outputs below `4P`
whose residues are the slot values. -/
theorem forwardLoop_spec (P root d : ℕ) (hP1 : 1 < P) (hP : P ≤ 2 ^ 30) (hd : d ≤ 10)
    (hroot : (root : ZMod P) ^ 1024 = -1) (a : List ℕ) (ha : a.length = 2 ^ d)
    (hin : ∀ x ∈ a, x < 4 * P) :
    (forwardLoop P (twiddles P root false) a.length a 1).length = 2 ^ d ∧
      (∀ x ∈ forwardLoop P (twiddles P root false) a.length a 1, x < 4 * P) ∧
      ∀ i < 2 ^ d, (((forwardLoop P (twiddles P root false) a.length a 1).getD i 0 : ℕ) : ZMod P) =
        slotEval P root d (natCoeff a) i := by
  have hP0 : 0 < 4 * P := by omega
  have hin' := bound_getD a (4 * P) hP0 hin
  have hres0 : ∀ p, res P a p = fwdIter P (root : ZMod P) (2 ^ d) 0 (res P a) p := fun p => rfl
  have hfuel : d ≤ a.length := by rw [ha]; have := @Nat.lt_two_pow_self d; omega
  obtain ⟨o1, o2, o3⟩ := forwardLoop_res P root d hP1 hP hd (res P a) d 0 a.length a (by omega)
    (by omega) hfuel ha hin' hres0
  rw [show (2:ℕ) ^ 0 = 1 by rfl] at o1 o2 o3
  refine ⟨o1, bound_mem _ _ o2, fun i hi => ?_⟩
  change res P _ i = _
  rw [o3 i, fwdIter_rep P (root : ZMod P) hroot d hd (res P a)
    (fun p hp => res_of_ge P a p (by omega)) d le_rfl, ← slotEval_natCoeff P _ d a i hi]

/-- Inverse stages (`m = n/2, …, 1`) modulo `P` with the inverse table: inputs below `4P` give
outputs below `4P` whose slot values are `2^d` times the inputs. -/
theorem inverseLoop_spec (P root d : ℕ) (hP1 : 1 < P) (hP : P ≤ 2 ^ 30) (hd : d ≤ 10)
    (hroot : (root : ZMod P) ^ 1024 = -1) (a : List ℕ) (ha : a.length = 2 ^ d)
    (hin : ∀ x ∈ a, x < 4 * P) :
    (inverseLoop P (twiddles P root true) a (2 ^ d / 2)).length = 2 ^ d ∧
      (∀ x ∈ inverseLoop P (twiddles P root true) a (2 ^ d / 2), x < 4 * P) ∧
      ∀ i < 2 ^ d, slotEval P root d (natCoeff (inverseLoop P (twiddles P root true) a (2 ^ d / 2))) i =
        (2 ^ d : ZMod P) * (a.getD i 0 : ZMod P) := by
  have hP0 : 0 < 4 * P := by omega
  have hin' := bound_getD a (4 * P) hP0 hin
  have key : (inverseLoop P (twiddles P root true) a (2 ^ d / 2)).length = 2 ^ d ∧
      (∀ p, (inverseLoop P (twiddles P root true) a (2 ^ d / 2)).getD p 0 < 4 * P) ∧
      ∀ p, res P (inverseLoop P (twiddles P root true) a (2 ^ d / 2)) p =
        invIter P (root : ZMod P) (2 ^ d) d (res P a) p := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      rw [show (2:ℕ) ^ 0 / 2 = 0 by norm_num, inverseLoop, dite_eq_right (by norm_num)]
      exact ⟨ha, hin', fun p => rfl⟩
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [show 2 ^ (e + 1) / 2 = 2 ^ e by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]]
      exact inverseLoop_res P root (e + 1) hP1 hP hd e a (by omega) ha hin'
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨k1, bound_mem _ _ k2, fun i hi => ?_⟩
  have hout : res P (inverseLoop P (twiddles P root true) a (2 ^ d / 2)) =
      invIter P (root : ZMod P) (2 ^ d) d (res P a) := funext k3
  rw [slotEval_natCoeff P _ d _ i hi,
    ← fwdIter_rep P (root : ZMod P) hroot d hd _ (fun p hp => res_of_ge P _ p (by omega)) d le_rfl,
    hout, fwdIter_invIter P (root : ZMod P) hroot d hd d le_rfl (res P a)
      (fun p hp => res_of_ge P a p (by omega))]
  rfl

/-- `inverse` modulo `q` (stages and scaling by `n⁻¹` with the Shoup scale, `n ∈ {512, 1024}`):
canonical coefficients whose slots are the inputs. -/
theorem inverse_spec (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d) (a : List ℕ) (ha : a.length = 2 ^ d)
    (hin : ∀ x ∈ a, x < 4 * Q) :
    (inverse a).length = 2 ^ d ∧ (∀ x ∈ inverse a, x < Q) ∧
      ∀ i < 2 ^ d, slotEval Q qRoot d (natCoeff (inverse a)) i = (a.getD i 0 : ZMod Q) := by
  have hQ1 : 1 < Q := by norm_num [Q]
  have hQ30 : Q ≤ 2 ^ 30 := by norm_num [Q]
  have hd2 : d = 9 ∨ d = 10 := by omega
  obtain ⟨i1, i2, i3⟩ := inverseLoop_spec Q qRoot d hQ1 hQ30 hd qRoot_pow a ha hin
  unfold inverse
  simp only [IGM]
  rw [ha, i1, scaleFor_eq Q d hd2]
  set c := inverseLoop Q (twiddles Q qRoot true) a (2 ^ d / 2) with hc
  set ni := Q - (Q - 1) / 2 ^ d with hni_def
  have hniQ : ni < Q := by rcases hd2 with rfl | rfl <;> norm_num [hni_def, Q]
  have hni2 : (ni : ZMod Q) * 2 ^ d = 1 := by
    have h' : ((ni * 2 ^ d : ℕ) : ZMod Q) = ((1 : ℕ) : ZMod Q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by rcases hd2 with rfl | rfl <;> norm_num [hni_def, Q])
    push_cast at h'; exact h'
  have hQ0 : 0 < Q := by omega
  have hsc : ∀ x ∈ c, scaled Q x (shoupTwiddle ni Q) = x * ni % Q := fun x hx =>
    scaled_eq Q x ni hQ30 hniQ (lt_of_lt_of_le (i2 x hx) (by norm_num [Q]))
  have hmap : c.map (fun x => scaled Q x (shoupTwiddle ni Q)) = c.map (fun x => x * ni % Q) :=
    List.map_congr_left hsc
  rw [hmap]
  refine ⟨by simp [i1], ?_, fun i hi => ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact Nat.mod_lt _ hQ0
  · have hcast : ∀ k, ((natCoeff (c.map fun x => x * ni % Q) k : ℤ) : ZMod Q) =
        (ni : ZMod Q) * ((natCoeff c k : ℤ) : ZMod Q) := by
      intro k
      unfold natCoeff
      rw [getD_map0 _ _ (by simp)]
      simp only [Int.cast_natCast]
      rw [ZMod.natCast_mod]; push_cast; ring
    have hs : slotEval Q qRoot d (natCoeff (c.map fun x => x * ni % Q)) i =
        (ni : ZMod Q) * slotEval Q qRoot d (natCoeff c) i := by
      unfold slotEval; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by rw [hcast k]; ring)
    rw [hs, i3 i hi]
    linear_combination ((a.getD i 0 : ℕ) : ZMod Q) * hni2

/-- `lifted_forward` modulo `q^2`: canonical slot values. -/
theorem liftedForward_spec (d : ℕ) (hd : d ≤ 10) (a : List ℕ) (ha : a.length = 2 ^ d)
    (hin : ∀ x ∈ a, x < 4 * QQ) :
    (liftedForward a).length = 2 ^ d ∧ (∀ x ∈ liftedForward a, x < QQ) ∧
      ∀ i < 2 ^ d, (((liftedForward a).getD i 0 : ℕ) : ZMod QQ) =
        slotEval QQ liftedRoot d (natCoeff a) i := by
  have hQ1 : 1 < QQ := by norm_num [QQ]
  have hQ30 : QQ ≤ 2 ^ 30 := by norm_num [QQ]
  obtain ⟨f1, f2, f3⟩ := forwardLoop_spec QQ liftedRoot d hQ1 hQ30 hd liftedRoot_pow a ha hin
  unfold liftedForward LIFTED
  refine ⟨by simp [f1], ?_, fun i hi => ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [canonical_eq QQ y hQ30 (f2 y hy)]; exact Nat.mod_lt _ (by omega)
  · rw [getD_map0 _ _ (by rw [canonical_eq QQ 0 hQ30 (by norm_num [QQ])]; rfl), ← f3 i hi]
    have hb := bound_getD _ (4 * QQ) (by norm_num [QQ]) f2 i
    rw [canonical_eq QQ _ hQ30 hb, ZMod.natCast_mod]

/-- `lifted_eval` of a signed-byte vector: canonical slot values modulo `q^2`. -/
theorem liftedEval_spec (d : ℕ) (hd : d ≤ 10) (v : List ℤ) (hv : v.length = 2 ^ d)
    (h8 : ∀ x ∈ v, -128 ≤ x ∧ x ≤ 127) :
    (liftedEval v).length = 2 ^ d ∧ (∀ x ∈ liftedEval v, x < QQ) ∧
      ∀ i < 2 ^ d, (((liftedEval v).getD i 0 : ℕ) : ZMod QQ) =
        slotEval QQ liftedRoot d (intCoeff v) i := by
  have hQQ : ((QQ : ℕ) : ℤ) = 151019521 := by norm_num [QQ]
  have hs : asSigned 32 QQ = QQ := by unfold asSigned; norm_num [QQ]
  have hlift : ∀ x : ℤ, -128 ≤ x ∧ x ≤ 127 →
      ((asUnsigned 32 (asSigned 32 QQ + x) : ℕ) : ℤ) = (QQ : ℤ) + x := by
    intro x hx
    unfold asUnsigned
    rw [hs, hQQ, Int.emod_eq_of_lt (by omega) (by norm_num; omega), Int.toNat_of_nonneg (by omega)]
  set a := liftCoefficients QQ v with ha_def
  have hal : a.length = 2 ^ d := by simp [ha_def, liftCoefficients, hv]
  have hmem : ∀ k, k < 2 ^ d → v.getD k 0 ∈ v := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hgetD : ∀ k, k < 2 ^ d → ((a.getD k 0 : ℕ) : ℤ) = (QQ : ℤ) + v.getD k 0 := by
    intro k hk
    have hk' : k < v.length := by omega
    rw [ha_def, liftCoefficients, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some, hlift _ (h8 _ (List.getElem_mem hk'))]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
  have hin : ∀ x ∈ a, x < 4 * QQ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := hlift y (h8 y hy)
    have hy2 := (h8 y hy).2
    rw [hQQ] at this
    omega
  obtain ⟨l1, l2, l3⟩ := liftedForward_spec d hd a hal hin
  refine ⟨l1, l2, fun i hi => ?_⟩
  unfold liftedEval
  rw [← ha_def, l3 i hi]
  unfold slotEval
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  unfold natCoeff intCoeff
  rw [hgetD k hk]
  push_cast
  rw [ZMod.natCast_self, zero_add]

/-- Reducing a slot value modulo `q^2` further modulo `q` gives the slot value modulo `q`
with the root `7` (`40652019 ≡ 7 mod q`). -/
theorem slotEval_mod_q (d : ℕ) (a : ℕ → ℤ) (i x : ℕ)
    (hx : (x : ZMod QQ) = slotEval QQ liftedRoot d a i) :
    ((x % Q : ℕ) : ZMod Q) = slotEval Q qRoot d a i := by
  have hdvd : Q ∣ QQ := ⟨Q, by norm_num [Q, QQ]⟩
  have hroot : ZMod.castHom hdvd (ZMod Q) (liftedRoot : ZMod QQ) = (qRoot : ZMod Q) := by
    rw [map_natCast]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).2
      (by rw [liftedRoot_mod]; exact (Nat.mod_eq_of_lt (by norm_num [qRoot, Q])).symm)
  have h := congrArg (ZMod.castHom hdvd (ZMod Q)) hx
  rw [map_natCast] at h
  rw [ZMod.natCast_mod, h]
  unfold slotEval
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul, map_pow, map_intCast, hroot]

/-! ## 4. Negacyclic algebra -/

/-- Coefficient `k < n` of the product in `ℤ[x]/(x^n + 1)`. -/
def negaMul (n : ℕ) (a b : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    ((if i + j = k then a i * b j else 0) - (if i + j = k + n then a i * b j else 0))

/-- The adjoint `a*(x) = a(x⁻¹)` in `ℤ[x]/(x^n + 1)`: `a*_0 = a_0`, `a*_k = -a_{n-k}`. -/
def adj (n : ℕ) (a : ℕ → ℤ) (k : ℕ) : ℤ := if k = 0 then a 0 else -a (n - k)

/-- The Gram cross term `B = F f* + G g*` (Algorithm `alg:expand`, `ln:gram`). -/
def crossCoeff (n : ℕ) (f g F G : ℕ → ℤ) (k : ℕ) : ℤ :=
  negaMul n F (adj n f) k + negaMul n G (adj n g) k

/-- The constant polynomial `c`. -/
def constPoly (c : ℤ) (k : ℕ) : ℤ := if k = 0 then c else 0

/-- One `(i, j)` contribution to the negacyclic sum, evaluated at `z` with `z^n = -1`. -/
theorem negacyclic_kernel {R : Type*} [CommRing R] (n : ℕ) (z : R) (hz : z ^ n = -1) (c : R)
    (i j : ℕ) (hi : i < n) (hj : j < n) :
    ∑ k ∈ range n, ((if i + j = k then c else 0) - (if i + j = k + n then c else 0)) * z ^ k =
      c * z ^ (i + j) := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  by_cases hij : i + j < n
  · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hij)]
    rw [Finset.sum_eq_zero (fun k _ => ite_eq_right (by omega)), sub_zero]
  · rw [Finset.sum_eq_zero (fun k hk => ite_eq_right (by rw [Finset.mem_range] at hk; omega)), zero_sub]
    rw [Finset.sum_eq_single (i + j - n)]
    · rw [ite_eq_left (by omega)]
      have : z ^ (i + j) = z ^ (i + j - n) * z ^ n := by rw [← pow_add]; congr 1; omega
      rw [this, hz]; ring
    · intro k _ hk; rw [ite_eq_right (by omega)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem eval_negaMul {R : Type*} [CommRing R] (n : ℕ) (z : R) (hz : z ^ n = -1) (a b : ℕ → ℤ) :
    ∑ k ∈ range n, ((negaMul n a b k : ℤ) : R) * z ^ k =
      (∑ i ∈ range n, (a i : R) * z ^ i) * (∑ j ∈ range n, (b j : R) * z ^ j) := by
  unfold negaMul
  simp only [Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_mul, Int.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hi hj
  rw [negacyclic_kernel n z hz _ i j hi hj, pow_add]
  ring

theorem eval_adj {R : Type*} [CommRing R] (n : ℕ) (hn : 0 < n) (z w : R) (hz : z ^ n = -1)
    (hzw : z * w = 1) (a : ℕ → ℤ) :
    ∑ k ∈ range n, ((adj n a k : ℤ) : R) * z ^ k = ∑ k ∈ range n, (a k : R) * w ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  congr 1
  · rw [← Finset.sum_range_reflect (fun k => (a (k + 1) : R) * w ^ (k + 1)) m]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    unfold adj
    rw [ite_eq_right (by omega), show m + 1 - (k + 1) = m - 1 - k + 1 by omega]
    have hw : w ^ (m - 1 - k + 1) = -z ^ (k + 1) := by
      have h1 : z ^ (m - 1 - k + 1) * z ^ (k + 1) = -1 := by
        rw [← pow_add, show m - 1 - k + 1 + (k + 1) = m + 1 by omega, hz]
      have h2 : w ^ (m - 1 - k + 1) * z ^ (m - 1 - k + 1) = 1 := by
        rw [← mul_pow, mul_comm w z, hzw, one_pow]
      calc w ^ (m - 1 - k + 1) = w ^ (m - 1 - k + 1) * (-(z ^ (m - 1 - k + 1) * z ^ (k + 1))) := by
            rw [h1]; ring
        _ = -(w ^ (m - 1 - k + 1) * z ^ (m - 1 - k + 1)) * z ^ (k + 1) := by ring
        _ = -z ^ (k + 1) := by rw [h2]; ring
    rw [hw]; push_cast; ring
  · simp [adj]

/-- Slot evaluation as evaluation at `z = ψ^(slotExp d i)`. -/
theorem slotEval_eq_sum (M : ℕ) (ψ : ZMod M) (d : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    slotEval M ψ d a i = ∑ k ∈ range (2 ^ d), (a k : ZMod M) * (ψ ^ slotExp d i) ^ k := by
  unfold slotEval; simp only [pow_mul]

theorem slot_root_neg (M : ℕ) (ψ : ZMod M) (d : ℕ) (hd : d ≤ 10) (hψ : ψ ^ 1024 = -1) (i : ℕ) :
    (ψ ^ slotExp d i) ^ (2 ^ d) = -1 := by
  unfold slotExp
  rw [← pow_mul, show 2 ^ (10 - d) * (2 * bitRev d i + 1) * 2 ^ d = 1024 * (2 * bitRev d i + 1) by
    rw [mul_comm, ← mul_assoc, ← pow_add, show d + (10 - d) = 10 by omega]; norm_num,
    pow_mul, hψ]
  exact Odd.neg_one_pow ⟨bitRev d i, rfl⟩

theorem slotEval_congr (M : ℕ) (ψ : ZMod M) (d : ℕ) (a b : ℕ → ℤ) (h : ∀ k < 2 ^ d, a k = b k)
    (i : ℕ) : slotEval M ψ d a i = slotEval M ψ d b i := by
  unfold slotEval
  exact Finset.sum_congr rfl (fun k hk => by rw [h k (Finset.mem_range.1 hk)])

theorem slotEval_negaMul (M : ℕ) (ψ : ZMod M) (d : ℕ) (hd : d ≤ 10) (hψ : ψ ^ 1024 = -1)
    (a b : ℕ → ℤ) (i : ℕ) (_hi : i < 2 ^ d) :
    slotEval M ψ d (negaMul (2 ^ d) a b) i = slotEval M ψ d a i * slotEval M ψ d b i := by
  rw [slotEval_eq_sum, slotEval_eq_sum, slotEval_eq_sum]
  exact eval_negaMul _ _ (slot_root_neg M ψ d hd hψ i) a b

/-- Slot `n - 1 - i` is the inverse root of slot `i`, so the adjoint is read there. -/
theorem slotEval_adj (M : ℕ) (ψ : ZMod M) (d : ℕ) (hd : d ≤ 10) (hψ : ψ ^ 1024 = -1)
    (a : ℕ → ℤ) (i : ℕ) (hi : i < 2 ^ d) :
    slotEval M ψ d (adj (2 ^ d) a) i = slotEval M ψ d a (2 ^ d - 1 - i) := by
  rw [slotEval_eq_sum, slotEval_eq_sum]
  apply eval_adj _ (by positivity) _ _ (slot_root_neg M ψ d hd hψ i)
  rw [← pow_add]
  have hb := bitRev_complement d i hi
  have hlt := bitRev_lt d i
  have : slotExp d i + slotExp d (2 ^ d - 1 - i) = 2048 := by
    unfold slotExp
    rw [hb, ← mul_add]
    have e : 2 * bitRev d i + 1 + (2 * (2 ^ d - 1 - bitRev d i) + 1) = 2 * 2 ^ d := by omega
    rw [e, show 2 ^ (10 - d) * (2 * 2 ^ d) = 2 * 2 ^ (10 - d + d) by rw [pow_add]; ring,
      show 10 - d + d = 10 by omega]
    norm_num
  rw [this, psi_2048 ψ hψ]

theorem slotEval_const (M : ℕ) (ψ : ZMod M) (d : ℕ) (c : ℤ) (i : ℕ) :
    slotEval M ψ d (constPoly c) i = c := by
  unfold slotEval
  rw [Finset.sum_eq_single 0]
  · simp [constPoly]
  · intro k _ hk; simp [constPoly, hk]
  · intro h; exact absurd (Finset.mem_range.2 (by positivity)) h

theorem slotEval_sub (M : ℕ) (ψ : ZMod M) (d : ℕ) (a b : ℕ → ℤ) (i : ℕ) :
    slotEval M ψ d (fun k => a k - b k) i = slotEval M ψ d a i - slotEval M ψ d b i := by
  unfold slotEval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast; ring

theorem qRoot_primitive : IsPrimitiveRoot (qRoot : ZMod Q) 2048 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 10)
  · rw [show (2:ℕ) ^ 10 = 1024 by norm_num, qRoot_pow]
    intro h
    have h2 : ((2 : ℕ) : ZMod Q) = ((0 : ℕ) : ZMod Q) := by
      push_cast; linear_combination -h
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h2
    norm_num [Q] at this
  · rw [show (2:ℕ) ^ (10 + 1) = 2048 by norm_num]; exact psi_2048 _ qRoot_pow

theorem slotExp_lt (d i : ℕ) (hd : d ≤ 10) : slotExp d i < 2048 := by
  unfold slotExp
  have hb := bitRev_lt d i
  have e : 2 ^ (10 - d) * 2 ^ d = 1024 := by rw [← pow_add, show 10 - d + d = 10 by omega]; norm_num
  have h1 : 2 * bitRev d i + 1 < 2 * 2 ^ d := by omega
  calc 2 ^ (10 - d) * (2 * bitRev d i + 1) < 2 ^ (10 - d) * (2 * 2 ^ d) :=
        Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    _ = 2 * (2 ^ (10 - d) * 2 ^ d) := by ring
    _ = 2048 := by rw [e]

theorem slotExp_inj (d i j : ℕ) (hi : i < 2 ^ d) (hj : j < 2 ^ d) (h : slotExp d i = slotExp d j) :
    i = j := by
  unfold slotExp at h
  have := Nat.eq_of_mul_eq_mul_left (by positivity) h
  exact bitRev_inj d i j hi hj (by omega)

theorem castHom_slotEval (d : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    ZMod.castHom (show Q ∣ QQ from ⟨Q, by norm_num [Q, QQ]⟩) (ZMod Q) (slotEval QQ liftedRoot d a i) =
      slotEval Q qRoot d a i := by
  have hroot : ((liftedRoot : ℕ) : ZMod Q) = ((qRoot : ℕ) : ZMod Q) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2
      (by rw [liftedRoot_mod]; exact (Nat.mod_eq_of_lt (by norm_num [qRoot, Q])).symm)
  unfold slotEval
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul, map_pow, map_intCast, map_natCast, hroot]

private theorem natCast_eq_toNat {M : ℕ} (x : ℕ) (z : ℤ) (_hM : 0 < M) (hx : x < M)
    (h : ((x : ℤ) : ZMod M) = (z : ZMod M)) : x = (z % M).toNat := by
  have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 h
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
  omega

private theorem asSigned32_of_lt (x : ℕ) (hx : x < 2 ^ 31) : asSigned 32 x = x := by
  unfold asSigned
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_left (by norm_num; omega)]

private theorem kernel_abs (n i j k : ℕ) (hj : j < n) (_hk : k < n) (hi : i < n) (x : ℤ) :
    |(if i + j = k then x else 0) - (if i + j = k + n then x else 0)| =
      if j = (if i ≤ k then k - i else k + n - i) then |x| else 0 := by
  by_cases h1 : i ≤ k
  · rw [ite_eq_left h1]
    by_cases h2 : j = k - i
    · rw [ite_eq_left (show i + j = k by omega), ite_eq_right (show ¬ (i + j = k + n) by omega), ite_eq_left h2,
        sub_zero]
    · rw [ite_eq_right (show ¬ (i + j = k) by omega), ite_eq_right (show ¬ (i + j = k + n) by omega),
        ite_eq_right h2, sub_zero, abs_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : j = k + n - i
    · rw [ite_eq_right (show ¬ (i + j = k) by omega), ite_eq_left (show i + j = k + n by omega), ite_eq_left h2,
        zero_sub, abs_neg]
    · rw [ite_eq_right (show ¬ (i + j = k) by omega), ite_eq_right (show ¬ (i + j = k + n) by omega),
        ite_eq_right h2, sub_zero, abs_zero]

/-- The slot values modulo `q` determine the coefficients modulo `q` (distinct roots in a
field). -/
theorem slotEval_injective_q (d : ℕ) (hd : d ≤ 10) (a b : ℕ → ℤ)
    (h : ∀ i < 2 ^ d, slotEval Q qRoot d a i = slotEval Q qRoot d b i) :
    ∀ k < 2 ^ d, (a k : ZMod Q) = b k := by
  classical
  have hc : ∀ i < 2 ^ d, slotEval Q qRoot d (fun k => a k - b k) i = 0 := fun i hi => by
    rw [slotEval_sub, h i hi, sub_self]
  let p : Polynomial (ZMod Q) :=
    ∑ k ∈ range (2 ^ d), Polynomial.C (((a k - b k : ℤ)) : ZMod Q) * Polynomial.X ^ k
  have heval : ∀ i < 2 ^ d, p.eval ((qRoot : ZMod Q) ^ slotExp d i) =
      slotEval Q qRoot d (fun k => a k - b k) i := by
    intro i hi
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [slotEval_eq_sum]
  have hdeg : p.natDegree < 2 ^ d := by
    have h1 : p.natDegree ≤ 2 ^ d - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le (s := range (2 ^ d)) _ (fun k hk =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_range] at hk; omega))
    have := Nat.one_le_two_pow (n := d)
    omega
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (f := fun i : Fin (2 ^ d) => (qRoot : ZMod Q) ^ slotExp d i)
    · intro i j hij
      exact Fin.ext (slotExp_inj d i j i.isLt j.isLt
        (qRoot_primitive.pow_inj (slotExp_lt d i hd) (slotExp_lt d j hd) hij))
    · intro i; rw [heval i i.isLt, hc i i.isLt]
    · simpa using hdeg
  intro k hk
  have hk' := congrArg (fun q => Polynomial.coeff q k) hp0
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hk'
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hk)] at hk'
  push_cast at hk'
  exact sub_eq_zero.1 hk'

/-- The slot values modulo `q^2` determine the coefficients modulo `q^2` (lift the field case
twice: first modulo `q`, then for the quotient by `q`). -/
theorem slotEval_injective_qq (d : ℕ) (hd : d ≤ 10) (a b : ℕ → ℤ)
    (h : ∀ i < 2 ^ d, slotEval QQ liftedRoot d a i = slotEval QQ liftedRoot d b i) :
    ∀ k < 2 ^ d, (a k : ZMod QQ) = b k := by
  have hdvd : Q ∣ QQ := ⟨Q, by norm_num [Q, QQ]⟩
  have hQ0 : 0 < Q := by norm_num [Q]
  set c : ℕ → ℤ := fun k => a k - b k with hc_def
  have hc : ∀ i < 2 ^ d, slotEval QQ liftedRoot d c i = 0 := fun i hi => by
    rw [hc_def, slotEval_sub, h i hi, sub_self]
  have hzero : ∀ i, slotEval Q qRoot d (fun _ => 0) i = 0 := by intro i; unfold slotEval; simp
  have hcq : ∀ k < 2 ^ d, (Q : ℤ) ∣ c k := by
    have hi := slotEval_injective_q d hd c (fun _ => 0) (fun i hi => by
      rw [← castHom_slotEval, hc i hi, map_zero, hzero])
    intro k hk
    have := hi k hk
    simp only [Int.cast_zero] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  set c' : ℕ → ℤ := fun k => c k / Q with hc'_def
  have hcc : ∀ k < 2 ^ d, c k = Q * c' k := fun k hk => (Int.mul_ediv_cancel' (hcq k hk)).symm
  have hc' : ∀ i < 2 ^ d, slotEval Q qRoot d c' i = slotEval Q qRoot d (fun _ => 0) i := by
    intro i hi
    rw [hzero]
    have e1 : slotEval QQ liftedRoot d c i = (Q : ZMod QQ) * slotEval QQ liftedRoot d c' i := by
      rw [slotEval_congr _ _ _ c (fun k => (Q : ℤ) * c' k) hcc]
      unfold slotEval; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by push_cast; ring)
    rw [hc i hi] at e1
    rw [← castHom_slotEval, ← ZMod.natCast_zmod_val (slotEval QQ liftedRoot d c' i), map_natCast]
    set x := (slotEval QQ liftedRoot d c' i).val
    have hx : ((Q * x : ℕ) : ZMod QQ) = ((0 : ℕ) : ZMod QQ) := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact e1.symm
    have hxd := Nat.dvd_of_mod_eq_zero (by simpa using (ZMod.natCast_eq_natCast_iff' _ _ _).1 hx)
    rw [show QQ = Q * Q by norm_num [Q, QQ]] at hxd
    have hQx := Nat.dvd_of_mul_dvd_mul_left hQ0 hxd
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by rw [Nat.mod_eq_zero_of_dvd hQx]; simp)
  have hinj := slotEval_injective_q d hd c' (fun _ => 0) hc'
  intro k hk
  have h1 := hinj k hk
  simp only [Int.cast_zero] at h1
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have h2 : c k = (QQ : ℤ) * u := by
    rw [hcc k hk, hu, show (QQ : ℤ) = (Q : ℤ) * Q by norm_num [Q, QQ]]; ring
  have h3 : ((c k : ℤ) : ZMod QQ) = 0 := by
    rw [h2]; push_cast; rw [ZMod.natCast_self, zero_mul]
  rw [hc_def] at h3
  push_cast at h3
  exact sub_eq_zero.1 h3

/-! ## 5. Exact lifts -/

/-- Centering is exact for `|v| ≤ (P-1)/2`, `P` odd. -/
theorem centered_exact (P : ℕ) (hP : P < 2 ^ 31) (hodd : P % 2 = 1) (v : ℤ) (hv : 2 * |v| < P) :
    centered P (v % (P : ℤ)).toNat = v := by
  have hs := asSigned32_of_lt
  have hv1 := le_abs_self v
  have hv2 := neg_abs_le v
  unfold centered
  rw [hs P hP]
  by_cases h0 : 0 ≤ v
  · have hm : v % (P : ℤ) = v := Int.emod_eq_of_lt h0 (by omega)
    rw [hm]
    have hr : (v.toNat : ℤ) = v := Int.toNat_of_nonneg h0
    rw [hs _ (by omega), ite_eq_right (by omega)]
    simp [hr]
  · have hm : v % (P : ℤ) = v + P := by
      rw [← Int.add_emod_right v P]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm]
    have hr : ((v + P).toNat : ℤ) = v + P := Int.toNat_of_nonneg (by omega)
    rw [hs _ (by omega), ite_eq_left (by omega)]
    rw [hr]; ring

/-- Each negacyclic coefficient is a signed sum of `n` products (one per `i`). -/
theorem negaMul_bound (n : ℕ) (a b : ℕ → ℤ) (A B : ℤ) (ha : ∀ i < n, |a i| ≤ A)
    (hb : ∀ j < n, |b j| ≤ B) (k : ℕ) (hk : k < n) :
    |negaMul n a b k| ≤ n * (A * B) := by
  unfold negaMul
  have hA : 0 ≤ A := le_trans (abs_nonneg _) (ha 0 (by omega))
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hb 0 (by omega))
  calc |∑ i ∈ range n, ∑ j ∈ range n,
          ((if i + j = k then a i * b j else 0) - (if i + j = k + n then a i * b j else 0))|
      ≤ ∑ i ∈ range n, |∑ j ∈ range n,
          ((if i + j = k then a i * b j else 0) - (if i + j = k + n then a i * b j else 0))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range n, (A * B) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        calc _ ≤ ∑ j ∈ range n, |(if i + j = k then a i * b j else 0) -
                (if i + j = k + n then a i * b j else 0)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ range n, (if j = (if i ≤ k then k - i else k + n - i) then |a i * b j| else 0) :=
              Finset.sum_congr rfl (fun j hj => kernel_abs n i j k (Finset.mem_range.1 hj) hk hi _)
          _ = if (if i ≤ k then k - i else k + n - i) ∈ range n
                then |a i * b (if i ≤ k then k - i else k + n - i)| else 0 := Finset.sum_ite_eq' _ _ _
          _ ≤ A * B := by
              by_cases hm : (if i ≤ k then k - i else k + n - i) ∈ range n
              · rw [ite_eq_left hm, abs_mul]
                exact mul_le_mul (ha i hi) (hb _ (Finset.mem_range.1 hm)) (abs_nonneg _) hA
              · rw [ite_eq_right hm]; exact mul_nonneg hA hB
    _ = n * (A * B) := by simp

/-- Recovery of `G` (preparation.tex §`sec:gram-recovery`): a canonical `r` whose slots modulo `q` are
those of a `G` with coefficients in `[-6144, 6144]` centers to `G`. -/
theorem recover_g_exact (d : ℕ) (hd : d ≤ 10) (G : ℕ → ℤ)
    (hG : ∀ k < 2 ^ d, |G k| ≤ 6144)
    (r : List ℕ) (hrlt : ∀ x ∈ r, x < Q)
    (hslot : ∀ i < 2 ^ d, slotEval Q qRoot d (natCoeff r) i = slotEval Q qRoot d G i) :
    ∀ k < 2 ^ d, centered Q (r.getD k 0) = G k := by
  have hinj := slotEval_injective_q d hd (natCoeff r) G hslot
  intro k hk
  have hb := bound_getD r Q (by norm_num [Q]) hrlt k
  have h1 := hinj k hk
  unfold natCoeff at h1
  rw [natCast_eq_toNat (r.getD k 0) (G k) (by norm_num [Q]) hb h1]
  exact centered_exact Q (by norm_num [Q]) (by norm_num [Q]) (G k)
    (by have := hG k hk; norm_num [Q]; omega)

/-- Recovery of `B` (preparation.tex §`sec:gram-recovery`): every coefficient of `F f* + G g*` has
magnitude at most `2^25 < (q^2 - 1)/2`, so a canonical `c` with the slots of `B` modulo `q^2`
centers to `B`. -/
theorem gram_cross_exact (d : ℕ) (hd : d ≤ 10) (f g F G : ℕ → ℤ)
    (hf : ∀ k < 2 ^ d, |f k| ≤ 128) (hg : ∀ k < 2 ^ d, |g k| ≤ 128)
    (hF : ∀ k < 2 ^ d, |F k| ≤ 128) (hG : ∀ k < 2 ^ d, |G k| ≤ 128)
    (c : List ℕ) (_hc : c.length = 2 ^ d) (hclt : ∀ x ∈ c, x < QQ)
    (hslot : ∀ i < 2 ^ d, slotEval QQ liftedRoot d (natCoeff c) i =
      slotEval QQ liftedRoot d (crossCoeff (2 ^ d) f g F G) i) :
    ∀ k < 2 ^ d, centered QQ (c.getD k 0) = crossCoeff (2 ^ d) f g F G k := by
  have hn : (2 ^ d : ℤ) ≤ 1024 := by
    have : 2 ^ d ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hd
    exact_mod_cast this
  have hadj : ∀ (a : ℕ → ℤ), (∀ k < 2 ^ d, |a k| ≤ 128) → ∀ k < 2 ^ d, |adj (2 ^ d) a k| ≤ 128 := by
    intro a ha k hk
    unfold adj
    split_ifs with h0
    · exact ha 0 (by positivity)
    · rw [abs_neg]; exact ha _ (by omega)
  have hinj := slotEval_injective_qq d hd (natCoeff c) (crossCoeff (2 ^ d) f g F G) hslot
  intro k hk
  have hb := bound_getD c QQ (by norm_num [QQ]) hclt k
  have h1 := hinj k hk
  unfold natCoeff at h1
  rw [natCast_eq_toNat (c.getD k 0) _ (by norm_num [QQ]) hb h1]
  apply centered_exact QQ (by norm_num [QQ]) (by norm_num [QQ])
  have b1 := abs_le.1 (negaMul_bound (2 ^ d) F (adj (2 ^ d) f) 128 128 hF (hadj f hf) k hk)
  have b2 := abs_le.1 (negaMul_bound (2 ^ d) G (adj (2 ^ d) g) 128 128 hG (hadj g hg) k hk)
  have h1024 : (2 ^ d : ℤ) * (128 * 128) ≤ 1024 * (128 * 128) := by nlinarith
  push_cast at b1 b2
  have hQQ : ((QQ : ℕ) : ℤ) = 151019521 := by norm_num [QQ]
  rw [hQQ]
  unfold crossCoeff
  rcases abs_cases (negaMul (2 ^ d) F (adj (2 ^ d) f) k + negaMul (2 ^ d) G (adj (2 ^ d) g) k) with h | h <;>
    rw [h.1] <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-! ## 6. `bind_lifted`, the norm check and `cross_coefficients` -/

/-- The checks of Algorithm `alg:expand` up to `ln:gram` that `bind_lifted` and the norm check of
`prepare_key_q64` perform, for `n = 2^d` and a
candidate `G`: `f` invertible at every slot modulo `q`, `G = F g / f` at every slot modulo `q`
(that is `G ≡ F h (mod q)` for the public key `h = g/f`), `G` with `|G_i| ≤ 127`,
`f G - g F = q` in `ℤ[x]/(x^n+1)`, and the norm test `‖(f, g)‖² ≤ 16822`. Since `f` is
invertible and `|G_i| < q/2`, at most one `G` qualifies (`recover_g_exact`); `g_rec` follows from
`f_unit` and `ntru` (`crossCond_of_keyDomain`). Weaker than the key domain (no `|F_i| ≤ 127`, no
`T ≤ T_*`): this is exactly the success condition of the code, see `crossCond_of_keyDomain`. -/
structure CrossCond (d : ℕ) (f g F : ℕ → ℤ) (G : ℕ → ℤ) : Prop where
  f_unit : ∀ i < 2 ^ d, slotEval Q qRoot d f i ≠ 0
  g_rec : ∀ i < 2 ^ d,
    slotEval Q qRoot d f i * slotEval Q qRoot d G i = slotEval Q qRoot d g i * slotEval Q qRoot d F i
  g_small : ∀ k < 2 ^ d, |G k| ≤ 127
  ntru : ∀ k < 2 ^ d, negaMul (2 ^ d) f G k - negaMul (2 ^ d) g F k = constPoly 12289 k
  norm : ∑ k ∈ range (2 ^ d), (f k ^ 2 + g k ^ 2) ≤ 16822

/-- The public key output `P` of `bind_lifted` is `h = g/f` in NTT form: `n` canonical residues
with `f̂_i P_i = ĝ_i` at every slot modulo `q`. -/
structure PublicCond (d : ℕ) (f g : ℕ → ℤ) (P : List ℕ) : Prop where
  length : P.length = 2 ^ d
  lt : ∀ i < 2 ^ d, P.getD i 0 < Q
  binds : ∀ i < 2 ^ d, slotEval Q qRoot d f i * (P.getD i 0 : ZMod Q) = slotEval Q qRoot d g i

/-! ### Helpers for the checks -/

theorem foldl_or_eq_zero (t : ℕ → ℕ) (n b0 : ℕ) :
    (List.range n).foldl (fun b i => b ||| t i) b0 = 0 ↔ b0 = 0 ∧ ∀ i < n, t i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.or_eq_zero_iff, ih]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨h0, fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact h1 i h
        · rw [h]; exact h2⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0, fun i hi => h1 i (by omega)⟩, h1 n (by omega)⟩

theorem foldl_add_eq_sum (t : ℕ → ℤ) (n : ℕ) (s0 : ℤ) :
    (List.range n).foldl (fun s i => s + t i) s0 = s0 + ∑ i ∈ range n, t i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, sum_range_succ]
    ring

theorem bool_toNat_eq_zero (b : Bool) : b.toNat = 0 ↔ b = false := by cases b <;> simp

/-- The determinant flag of loop 3 is `0` exactly when `a d ≡ b c + q (mod q^2)`; for `b, c`
below `q^2` the accumulator `a d + q^4 - q - b c` does not underflow. -/
theorem determinantFlag_eq_zero (a b c d : ℕ) (hb : b < QQ) (hc : c < QQ) :
    determinantFlag a b c d = 0 ↔ a * d % QQ = (b * c + Q) % QQ := by
  unfold determinantFlag
  rw [bool_toNat_eq_zero, decide_eq_false_iff_not, not_not]
  have hbc : b * c + Q ≤ QQ * QQ := by
    have : b * c ≤ (QQ - 1) * (QQ - 1) := Nat.mul_le_mul (by omega) (by omega)
    norm_num [Q, QQ] at this ⊢; omega
  have e0 : ∀ x, x % QQ = 0 ↔ ((x : ℕ) : ZMod QQ) = ((0 : ℕ) : ZMod QQ) := fun x => by
    rw [ZMod.natCast_eq_natCast_iff', Nat.zero_mod]
  have hK : ((QQ * QQ : ℕ) : ZMod QQ) = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  generalize a * d = u
  generalize b * c = v at hbc
  generalize QQ * QQ = K at hbc hK
  rw [e0, ← ZMod.natCast_eq_natCast_iff', Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  rw [hK]
  constructor <;> intro h <;> linear_combination h

theorem dot_eq (M x y u v : ℕ) (hM0 : 0 < M) (hM : M ≤ 2 ^ 32) :
    dot M x y u v = (x * y + u * v) % M := by
  unfold dot
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hM0) hM)

/-- The signed byte that loop 2 lifts by `q^2`: `low - 2 (low & 128)` with
`low = v as u32 & 255`, `v = centered::<Q>(r)`. -/
def gSigned (r : ℕ) : ℤ :=
  ((asUnsigned 32 (centered Q r) &&& 255 : ℕ) : ℤ) -
    2 * (((asUnsigned 32 (centered Q r) &&& 255) &&& 128 : ℕ) : ℤ)

private theorem low_and_128 : ∀ l, l < 256 → l &&& 128 = if l < 128 then 0 else 128 := by
  decide +kernel

/-- Loop 2 on a slot: the lifted word is `q^2` plus a signed byte, the flag is `0` exactly on
`|v| ≤ 127`, and there the signed byte is `v`. -/
theorem gWord_spec (r : ℕ) :
    -128 ≤ gSigned r ∧ gSigned r ≤ 127 ∧
      ((gLiftWord r : ℕ) : ℤ) = (QQ : ℤ) + gSigned r ∧
      (gFlag r = 0 ↔ -127 ≤ centered Q r ∧ centered Q r ≤ 127) ∧
      (-127 ≤ centered Q r ∧ centered Q r ≤ 127 → gSigned r = centered Q r) := by
  have hflag : gFlag r = 0 ↔ -127 ≤ centered Q r ∧ centered Q r ≤ 127 := by
    unfold gFlag
    rw [Nat.or_eq_zero_iff, bool_toNat_eq_zero, bool_toNat_eq_zero]
    simp only [decide_eq_false_iff_not, not_lt]
  unfold gSigned gLiftWord
  generalize centered Q r = v at hflag ⊢
  dsimp only
  generalize hlo : asUnsigned 32 v &&& 255 = low
  have hlow : low = (v % 256).toNat := by
    rw [← hlo, show (255:ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    unfold asUnsigned; omega
  have hl : low < 256 := by omega
  rw [low_and_128 low hl]
  split_ifs with h
  · refine ⟨by omega, by omega, by rw [Nat.mul_zero, Nat.sub_zero]; push_cast; ring, hflag,
      fun hv => by omega⟩
  · have hQQ : 256 ≤ QQ := by norm_num [QQ]
    refine ⟨by omega, by omega, by rw [Nat.cast_sub (by omega)]; push_cast; ring, hflag,
      fun hv => by omega⟩

theorem slotEval_add (M : ℕ) (ψ : ZMod M) (d : ℕ) (a b : ℕ → ℤ) (i : ℕ) :
    slotEval M ψ d (fun k => a k + b k) i = slotEval M ψ d a i + slotEval M ψ d b i := by
  unfold slotEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast; ring

theorem negaMul_congr (n : ℕ) (a a' b b' : ℕ → ℤ) (ha : ∀ i < n, a i = a' i)
    (hb : ∀ j < n, b j = b' j) (k : ℕ) : negaMul n a b k = negaMul n a' b' k := by
  unfold negaMul
  refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
  rw [ha i (Finset.mem_range.1 hi), hb j (Finset.mem_range.1 hj)]

theorem crossCoeff_congrG (n : ℕ) (f g F G G' : ℕ → ℤ) (h : ∀ i < n, G i = G' i) (k : ℕ) :
    crossCoeff n f g F G k = crossCoeff n f g F G' k := by
  unfold crossCoeff
  rw [negaMul_congr n G G' (adj n g) (adj n g) h (fun _ _ => rfl)]

private theorem natCast_lt_ne_zero (x : ℕ) (hx : x < Q) : x ≠ 0 ↔ (x : ZMod Q) ≠ 0 := by
  constructor
  · intro h0 h1
    have := (ZMod.natCast_eq_natCast_iff' x 0 Q).1 (by simpa using h1)
    rw [Nat.mod_eq_of_lt hx] at this; simp at this; exact h0 this
  · intro h1 h0; rw [h0] at h1; simp at h1

private theorem i8_abs (l : List ℤ) (h8 : ∀ x ∈ l, -128 ≤ x ∧ x ≤ 127) (k : ℕ) : |intCoeff l k| ≤ 128 := by
  unfold intCoeff
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    have := h8 _ (List.getElem_mem hk)
    rw [abs_le]; constructor <;> omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

/-! ### The batch inversion modulo `q` -/

theorem qProduct_lt (x y : ℕ) : qProduct x y < Q := Nat.mod_lt _ (by norm_num [Q])

theorem qProduct_cast (x y : ℕ) : ((qProduct x y : ℕ) : ZMod Q) = (x : ZMod Q) * y := by
  unfold qProduct; rw [ZMod.natCast_mod]; push_cast; ring

theorem unitSlot_pos_lt (x : ℕ) : 0 < unitSlot x ∧ unitSlot x < Q := by
  have hQ : Q = 12289 := rfl
  have h := Nat.mod_lt x (show 0 < Q by norm_num [Q])
  unfold unitSlot
  generalize x % Q = a at h ⊢
  rw [hQ] at h ⊢
  by_cases h0 : a = 0
  · subst h0; decide
  · have : (decide (a = 0)).toNat = 0 := by simp [h0]
    rw [this]; omega

theorem unitSlot_cast_ne_zero (x : ℕ) : ((unitSlot x : ℕ) : ZMod Q) ≠ 0 :=
  (natCast_lt_ne_zero _ (unitSlot_pos_lt x).2).1 (unitSlot_pos_lt x).1.ne'

/-- On a nonzero slot `unitSlot` is the slot itself. -/
theorem unitSlot_cast (x : ℕ) (h : (x : ZMod Q) ≠ 0) : ((unitSlot x : ℕ) : ZMod Q) = x := by
  have h' : x % Q ≠ 0 := by
    intro h0; apply h; rw [← ZMod.natCast_mod, h0, Nat.cast_zero]
  have : (decide (x % Q = 0)).toNat = 0 := by simp [h']
  unfold unitSlot; rw [this, add_zero, ZMod.natCast_mod]

theorem prefixAt_lt (fe : List ℕ) (i : ℕ) : prefixAt fe i < Q := by
  cases i with
  | zero => show 1 < Q; norm_num [Q]
  | succ i => exact qProduct_lt _ _

/-- The prefix products of loop 0 are the products of the (unit) slots modulo `q`. -/
theorem prefixAt_cast (fe : List ℕ) (i : ℕ) :
    ((prefixAt fe i : ℕ) : ZMod Q) = ∏ j ∈ range i, ((unitSlot (fe.getD j 0) : ℕ) : ZMod Q) := by
  induction i with
  | zero => simp [prefixAt]
  | succ i ih => rw [prefixAt, qProduct_cast, ih, prod_range_succ]

theorem prefixAt_ne_zero (fe : List ℕ) (i : ℕ) : ((prefixAt fe i : ℕ) : ZMod Q) ≠ 0 := by
  rw [prefixAt_cast]
  exact Finset.prod_ne_zero_iff.2 (fun j _ => unitSlot_cast_ne_zero _)

theorem inverseQLoop_lt (x : ℕ) : ∀ b r, r < Q → inverseQLoop x r b < Q
  | 0, _, hr => hr
  | b + 1, r, _ => by
    simp only [inverseQLoop]
    apply inverseQLoop_lt x b
    split_ifs <;> exact qProduct_lt _ _

/-- Square-and-multiply: after the bits `b - 1, …, 0` of `q - 2`, `r` is raised to `2^b` and
multiplied by `x` to the low `b` bits of `q - 2`. -/
theorem inverseQLoop_cast (x : ℕ) : ∀ b r, ((inverseQLoop x r b : ℕ) : ZMod Q) =
    (r : ZMod Q) ^ (2 ^ b) * (x : ZMod Q) ^ ((Q - 2) % 2 ^ b)
  | 0, r => by simp [inverseQLoop, Nat.mod_one]
  | b + 1, r => by
    simp only [inverseQLoop]
    rw [inverseQLoop_cast x b]
    have hm : (Q - 2) % 2 ^ (b + 1) = (Q - 2) % 2 ^ b + 2 ^ b * ((Q - 2) / 2 ^ b % 2) := by
      rw [pow_succ]; exact Nat.mod_mul
    rw [hm]
    rcases Nat.mod_two_eq_zero_or_one ((Q - 2) / 2 ^ b) with hc | hc
    · rw [ite_eq_right (by omega), qProduct_cast, hc, pow_succ]; ring
    · rw [ite_eq_left hc, qProduct_cast, qProduct_cast, hc, pow_succ]; ring

theorem inverseQ_lt (x : ℕ) : inverseQ x < Q := inverseQLoop_lt x 14 1 (by norm_num [Q])

/-- Fermat's little theorem modulo `q` (the unit group has `q - 1` elements). -/
theorem fermat_Q (y : ZMod Q) (hy : y ≠ 0) : y ^ (Q - 1) = 1 := by
  have h1 : (Units.mk0 y hy) ^ Nat.card (ZMod Q)ˣ = 1 := pow_card_eq_one'
  rw [Nat.card_units, Nat.card_zmod] at h1
  have h2 := congrArg Units.val h1
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h2
  exact h2

/-- `inverse_q` is the Fermat inverse modulo `q`. -/
theorem inverseQ_mul (x : ℕ) (hx : (x : ZMod Q) ≠ 0) : ((inverseQ x : ℕ) : ZMod Q) * x = 1 := by
  unfold inverseQ
  rw [inverseQLoop_cast]
  have h1 : (Q - 2) % 2 ^ 14 = Q - 2 := by norm_num [Q]
  rw [h1, Nat.cast_one, one_pow, one_mul, ← pow_succ]
  have h2 : Q - 2 + 1 = Q - 1 := by norm_num [Q]
  rw [h2]
  exact fermat_Q _ hx

theorem invFrom_of_lt (fe : List ℕ) (n i : ℕ) (h : i < n) :
    invFrom fe n i = qProduct (invFrom fe n (i + 1)) (unitSlot (fe.getD i 0)) := by
  rw [invFrom, dite_eq_left h]

theorem invFrom_of_ge (fe : List ℕ) (n i : ℕ) (h : ¬ i < n) :
    invFrom fe n i = inverseQ (prefixAt fe n) := by
  rw [invFrom, dite_eq_right h]

theorem invFrom_lt (fe : List ℕ) (n i : ℕ) : invFrom fe n i < Q := by
  by_cases h : i < n
  · rw [invFrom_of_lt _ _ _ h]; exact qProduct_lt _ _
  · rw [invFrom_of_ge _ _ _ h]; exact inverseQ_lt _

/-- The backward sweep: `inv` after the iterations `n - 1, …, i` is the inverse of the prefix
product before `i`. -/
theorem invFrom_mul_prefix (fe : List ℕ) (n : ℕ) :
    ∀ k i, i + k = n → ((invFrom fe n i : ℕ) : ZMod Q) * prefixAt fe i = 1
  | 0, i, hk => by
    obtain rfl : i = n := by omega
    rw [invFrom_of_ge _ _ _ (by omega)]
    exact inverseQ_mul _ (prefixAt_ne_zero _ _)
  | k + 1, i, hk => by
    rw [invFrom_of_lt _ _ _ (by omega), qProduct_cast]
    have := invFrom_mul_prefix fe n k (i + 1) (by omega)
    rw [prefixAt, qProduct_cast] at this
    linear_combination this

theorem publicAt_lt (n : ℕ) (fe ge : List ℕ) (i : ℕ) : publicAt n fe ge i < Q := qProduct_lt _ _

/-- The public key slot is `g / f` modulo `q`, with a zero slot of `f` replaced by `1`. -/
theorem publicAt_mul (n : ℕ) (fe ge : List ℕ) (i : ℕ) (hi : i < n) :
    ((publicAt n fe ge i : ℕ) : ZMod Q) * ((unitSlot (fe.getD i 0) : ℕ) : ZMod Q) =
      ((ge.getD i 0 : ℕ) : ZMod Q) := by
  have h := invFrom_mul_prefix fe n (n - (i + 1)) (i + 1) (by omega)
  rw [prefixAt, qProduct_cast] at h
  unfold publicAt
  rw [qProduct_cast, qProduct_cast, ZMod.natCast_mod]
  linear_combination ((ge.getD i 0 : ℕ) : ZMod Q) * h

/-! ### The core of the recovery -/

/-- The residues modulo `q` from which loop 2 of `bind_lifted` recovers `G` (`big_ge` after
`inverse`). -/
def gResidues (n : ℕ) (f g F : List ℤ) : List ℕ :=
  inverse (gProducts n (liftedEval f) (liftedEval g) (liftedEval F))

/-- The recovered `G`: the signed bytes that loop 2 lifts by `q^2`. -/
def gRecovered (n : ℕ) (f g F : List ℤ) (k : ℕ) : ℤ := gSigned ((gResidues n f g F).getD k 0)

/-- Everything `strictCross` computes, in terms of the recovered residues: the work buffer of
`bind_lifted` split back into its four transforms by `cross_coefficients`. -/
theorem strictCross_unfold (f g F : List ℤ) (hfe : (liftedEval f).length = f.length)
    (hge : (liftedEval g).length = f.length) (hFe : (liftedEval F).length = f.length) :
    strictCross f g F =
      if determinantBad f.length (liftedEval f) (liftedEval g) (liftedEval F)
            (liftedForward (gLift f.length (gResidues f.length f g F)))
            (gBad f.length (gResidues f.length f g F) (zeroBad f.length (liftedEval f) 0)) ≠ 0 ∨
          normSum f.length f g > 16822 then none
      else some (publicSlots f.length (liftedEval f) (liftedEval g),
        (List.range f.length).map fun i => centered QQ (scaled QQ
          ((inverseLoop QQ LIFTED_INV (crossProducts f.length (liftedEval f) (liftedEval g)
            (liftedEval F) (liftedForward (gLift f.length (gResidues f.length f g F))))
            (f.length / 2)).getD i 0)
          (scaleFor QQ f.length))) := by
  unfold strictCross bindLifted crossCoefficients gResidues
  simp only [List.take_left' hfe, List.drop_left' hfe, List.take_left' hge, List.drop_left' hge,
    List.take_left' hFe, List.drop_left' hFe]

/-- The core of both directions: the per-slot facts of `bind_lifted` and the result of
`strictCross`. -/
theorem strictCross_core (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d) (f g F : List ℤ)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : F.length = 2 ^ d)
    (hf8 : ∀ x ∈ f, -128 ≤ x ∧ x ≤ 127) (hg8 : ∀ x ∈ g, -128 ≤ x ∧ x ≤ 127)
    (hF8 : ∀ x ∈ F, -128 ≤ x ∧ x ≤ 127) :
    (∀ k, -128 ≤ gRecovered (2 ^ d) f g F k ∧ gRecovered (2 ^ d) f g F k ≤ 127) ∧
    (∀ k, -127 ≤ centered Q ((gResidues (2 ^ d) f g F).getD k 0) ∧
        centered Q ((gResidues (2 ^ d) f g F).getD k 0) ≤ 127 →
        gRecovered (2 ^ d) f g F k = centered Q ((gResidues (2 ^ d) f g F).getD k 0)) ∧
    (∀ x ∈ gResidues (2 ^ d) f g F, x < Q) ∧
    ((∀ i < 2 ^ d, slotEval Q qRoot d (intCoeff f) i ≠ 0) →
      PublicCond d (intCoeff f) (intCoeff g) (publicSlots (2 ^ d) (liftedEval f) (liftedEval g)) ∧
      ∀ i < 2 ^ d, slotEval Q qRoot d (intCoeff f) i *
          slotEval Q qRoot d (natCoeff (gResidues (2 ^ d) f g F)) i =
        slotEval Q qRoot d (intCoeff g) i * slotEval Q qRoot d (intCoeff F) i) ∧
    ∀ P B, strictCross f g F = some (P, B) ↔
      (((∀ i < 2 ^ d, slotEval Q qRoot d (intCoeff f) i ≠ 0) ∧
          (∀ k < 2 ^ d, -127 ≤ centered Q ((gResidues (2 ^ d) f g F).getD k 0) ∧
            centered Q ((gResidues (2 ^ d) f g F).getD k 0) ≤ 127) ∧
          (∀ i < 2 ^ d, slotEval QQ liftedRoot d (intCoeff f) i *
              slotEval QQ liftedRoot d (gRecovered (2 ^ d) f g F) i =
            slotEval QQ liftedRoot d (intCoeff g) i * slotEval QQ liftedRoot d (intCoeff F) i + 12289) ∧
          ∑ k ∈ range (2 ^ d), (intCoeff f k ^ 2 + intCoeff g k ^ 2) ≤ 16822) ∧
        P = publicSlots (2 ^ d) (liftedEval f) (liftedEval g) ∧
        B = (List.range (2 ^ d)).map (crossCoeff (2 ^ d) (intCoeff f) (intCoeff g) (intCoeff F)
          (gRecovered (2 ^ d) f g F))) := by
  obtain ⟨fe1, fe2, fe3⟩ := liftedEval_spec d hd f hf hf8
  obtain ⟨ge1, ge2, ge3⟩ := liftedEval_spec d hd g hg hg8
  obtain ⟨Fe1, Fe2, Fe3⟩ := liftedEval_spec d hd F hF hF8
  have hd2 : d = 9 ∨ d = 10 := by omega
  have hQ0 : 0 < Q := by norm_num [Q]
  have hQQ0 : 0 < QQ := by norm_num [QQ]
  have hQQ32 : QQ ≤ 2 ^ 32 := by norm_num [QQ]
  have hQQ30 : QQ ≤ 2 ^ 30 := by norm_num [QQ]
  have feq : ∀ i < 2 ^ d, (((liftedEval f).getD i 0 : ℕ) : ZMod Q) = slotEval Q qRoot d (intCoeff f) i :=
    fun i hi => by rw [← ZMod.natCast_mod]; exact slotEval_mod_q d _ i _ (fe3 i hi)
  have geq : ∀ i < 2 ^ d, (((liftedEval g).getD i 0 : ℕ) : ZMod Q) = slotEval Q qRoot d (intCoeff g) i :=
    fun i hi => by rw [← ZMod.natCast_mod]; exact slotEval_mod_q d _ i _ (ge3 i hi)
  have Feq : ∀ i < 2 ^ d, (((liftedEval F).getD i 0 % Q : ℕ) : ZMod Q) = slotEval Q qRoot d (intCoeff F) i :=
    fun i hi => slotEval_mod_q d _ i _ (Fe3 i hi)
  -- the public key (loop 0 prefix products, `inverse_q`, loop 1)
  have pmul : ∀ i < 2 ^ d, slotEval Q qRoot d (intCoeff f) i ≠ 0 →
      slotEval Q qRoot d (intCoeff f) i * (publicAt (2 ^ d) (liftedEval f) (liftedEval g) i : ZMod Q) =
        slotEval Q qRoot d (intCoeff g) i := by
    intro i hi hne
    have hu : ((unitSlot ((liftedEval f).getD i 0) : ℕ) : ZMod Q) = slotEval Q qRoot d (intCoeff f) i := by
      rw [unitSlot_cast _ (by rw [feq i hi]; exact hne), feq i hi]
    rw [← geq i hi, ← hu, mul_comm]
    exact publicAt_mul _ _ _ _ hi
  have pget : ∀ i < 2 ^ d, (publicSlots (2 ^ d) (liftedEval f) (liftedEval g)).getD i 0 =
      publicAt (2 ^ d) (liftedEval f) (liftedEval g) i := by
    intro i hi
    rw [publicSlots, getD_map_range, ite_eq_left hi]
    exact Nat.mod_eq_of_lt (lt_trans (publicAt_lt _ _ _ _) (by norm_num [Q]))
  -- the products `F h` (loop 1) and the inverse modulo q
  have bplen : (gProducts (2 ^ d) (liftedEval f) (liftedEval g) (liftedEval F)).length = 2 ^ d := by
    simp [gProducts]
  have bpget : ∀ i < 2 ^ d, (gProducts (2 ^ d) (liftedEval f) (liftedEval g) (liftedEval F)).getD i 0 =
      qProduct ((liftedEval F).getD i 0 % Q) (publicAt (2 ^ d) (liftedEval f) (liftedEval g) i) :=
    fun i hi => by rw [gProducts, getD_map_range, ite_eq_left hi]
  have bplt : ∀ x ∈ gProducts (2 ^ d) (liftedEval f) (liftedEval g) (liftedEval F), x < 4 * Q := by
    intro x hx
    simp only [gProducts, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    have := qProduct_lt ((liftedEval F).getD i 0 % Q) (publicAt (2 ^ d) (liftedEval f) (liftedEval g) i)
    omega
  obtain ⟨r1, r2, r3⟩ := inverse_spec d hd h9 _ bplen bplt
  have hr0 : gResidues (2 ^ d) f g F =
      inverse (gProducts (2 ^ d) (liftedEval f) (liftedEval g) (liftedEval F)) := rfl
  rw [← hr0] at r1 r2 r3
  set r := gResidues (2 ^ d) f g F with hr
  have rslot : ∀ i < 2 ^ d, slotEval Q qRoot d (natCoeff r) i =
      slotEval Q qRoot d (intCoeff F) i * (publicAt (2 ^ d) (liftedEval f) (liftedEval g) i : ZMod Q) := by
    intro i hi
    rw [r3 i hi, bpget i hi, qProduct_cast, Feq i hi]
  set G0 := gRecovered (2 ^ d) f g F with hG0def
  have hG0 : ∀ k, G0 k = gSigned (r.getD k 0) := fun k => rfl
  have G0b : ∀ k, -128 ≤ G0 k ∧ G0 k ≤ 127 :=
    fun k => ⟨(gWord_spec _).1, (gWord_spec _).2.1⟩
  have G0eq : ∀ k, -127 ≤ centered Q (r.getD k 0) ∧ centered Q (r.getD k 0) ≤ 127 →
      G0 k = centered Q (r.getD k 0) := fun k hc => (gWord_spec _).2.2.2.2 hc
  refine ⟨G0b, G0eq, r2, fun hunit => ⟨⟨?_, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩, ?_⟩
  · simp [publicSlots]
  · rw [pget i hi]; exact publicAt_lt _ _ _ _
  · rw [pget i hi]; exact pmul i hi (hunit i hi)
  · rw [rslot i hi, ← pmul i hi (hunit i hi)]; ring
  -- the lifted `G` and its transform modulo q^2
  have hQQz : ((QQ : ℕ) : ℤ) = 151019521 := by norm_num [QQ]
  have glget : ∀ k < 2 ^ d, (((gLift (2 ^ d) r).getD k 0 : ℕ) : ℤ) = (QQ : ℤ) + G0 k := by
    intro k hk
    rw [gLift, getD_map_range, ite_eq_left hk, hG0 k]
    exact (gWord_spec _).2.2.1
  have gllen : (gLift (2 ^ d) r).length = 2 ^ d := by simp [gLift]
  have gllt : ∀ x ∈ gLift (2 ^ d) r, x < 4 * QQ := by
    apply bound_mem
    intro k
    by_cases hk : k < 2 ^ d
    · have h1 := glget k hk
      have h2 := G0b k
      rw [hQQz] at h1
      have : (((gLift (2 ^ d) r).getD k 0 : ℕ) : ℤ) < 4 * 151019521 := by omega
      have h4 : 4 * QQ = 604078084 := by norm_num [QQ]
      rw [h4]; omega
    · rw [getD_of_ge' _ _ (by rw [gllen]; omega)]; norm_num [QQ]
  obtain ⟨bg1, bg2, bg3⟩ := liftedForward_spec d hd _ gllen gllt
  set bG := liftedForward (gLift (2 ^ d) r) with hbG
  have bGslot : ∀ i < 2 ^ d, ((bG.getD i 0 : ℕ) : ZMod QQ) = slotEval QQ liftedRoot d G0 i := by
    intro i hi
    rw [bg3 i hi]
    unfold slotEval
    refine Finset.sum_congr rfl (fun k hk => ?_)
    unfold natCoeff
    rw [glget k (Finset.mem_range.1 hk)]
    push_cast; rw [ZMod.natCast_self, zero_add]
  -- the three families of checks
  have hzero_iff : ∀ i < 2 ^ d, (decide ((liftedEval f).getD i 0 % Q = 0)).toNat = 0 ↔
      slotEval Q qRoot d (intCoeff f) i ≠ 0 := by
    intro i hi
    rw [bool_toNat_eq_zero, decide_eq_false_iff_not]
    exact (natCast_lt_ne_zero _ (Nat.mod_lt _ hQ0)).trans (by rw [ZMod.natCast_mod, feq i hi])
  have hg_iff : ∀ k < 2 ^ d, gFlag (r.getD k 0) = 0 ↔
      (-127 ≤ centered Q (r.getD k 0) ∧ centered Q (r.getD k 0) ≤ 127) :=
    fun k _ => (gWord_spec _).2.2.2.1
  have hQc : ((Q : ℕ) : ZMod QQ) = 12289 := by rw [show Q = 12289 from rfl]; norm_num
  have hdet_iff : ∀ i < 2 ^ d,
      determinantFlag ((liftedEval f).getD i 0) ((liftedEval g).getD i 0)
        ((liftedEval F).getD i 0) (bG.getD i 0) = 0 ↔
      (slotEval QQ liftedRoot d (intCoeff f) i * slotEval QQ liftedRoot d G0 i =
        slotEval QQ liftedRoot d (intCoeff g) i * slotEval QQ liftedRoot d (intCoeff F) i + 12289) := by
    intro i hi
    rw [determinantFlag_eq_zero _ _ _ _ (bound_getD _ _ hQQ0 ge2 i) (bound_getD _ _ hQQ0 Fe2 i),
      ← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [fe3 i hi, bGslot i hi, ge3 i hi, Fe3 i hi, hQc]
  -- the result list
  set cp := crossProducts (2 ^ d) (liftedEval f) (liftedEval g) (liftedEval F) bG with hcp
  have cplen : cp.length = 2 ^ d := by simp [hcp, crossProducts]
  have cpget : ∀ i < 2 ^ d, cp.getD i 0 = dot QQ ((liftedEval F).getD i 0)
      ((liftedEval f).getD (2 ^ d - 1 - i) 0) (bG.getD i 0) ((liftedEval g).getD (2 ^ d - 1 - i) 0) :=
    fun i hi => by rw [hcp, crossProducts, getD_map_range, ite_eq_left hi]
  have cplt : ∀ x ∈ cp, x < 4 * QQ := by
    apply bound_mem
    intro i
    by_cases hi : i < 2 ^ d
    · rw [cpget i hi, dot_eq _ _ _ _ _ hQQ0 hQQ32]; have := Nat.mod_lt (((liftedEval F).getD i 0) *
        ((liftedEval f).getD (2 ^ d - 1 - i) 0) + bG.getD i 0 * ((liftedEval g).getD (2 ^ d - 1 - i) 0)) hQQ0
      omega
    · rw [getD_of_ge' _ _ (by rw [cplen]; omega)]; norm_num [QQ]
  have cpslot : ∀ i < 2 ^ d, ((cp.getD i 0 : ℕ) : ZMod QQ) =
      slotEval QQ liftedRoot d (crossCoeff (2 ^ d) (intCoeff f) (intCoeff g) (intCoeff F) G0) i := by
    intro i hi
    have hi' : 2 ^ d - 1 - i < 2 ^ d := by omega
    rw [cpget i hi, dot_eq _ _ _ _ _ hQQ0 hQQ32, ZMod.natCast_mod]
    push_cast
    unfold crossCoeff
    rw [slotEval_add, slotEval_negaMul _ _ d hd liftedRoot_pow _ _ i hi,
      slotEval_negaMul _ _ d hd liftedRoot_pow _ _ i hi,
      slotEval_adj _ _ d hd liftedRoot_pow _ i hi, slotEval_adj _ _ d hd liftedRoot_pow _ i hi,
      Fe3 i hi, fe3 _ hi', bGslot i hi, ge3 _ hi']
  obtain ⟨il1, il2, il3⟩ := inverseLoop_spec QQ liftedRoot d (by norm_num [QQ]) hQQ30 hd
    liftedRoot_pow cp cplen cplt
  set sc := QQ - (QQ - 1) / 2 ^ d with hsc_def
  have hscQ : sc < QQ := by rcases hd2 with rfl | rfl <;> norm_num [hsc_def, QQ]
  have hsc : (sc : ZMod QQ) * 2 ^ d = 1 := by
    have h' : ((sc * 2 ^ d : ℕ) : ZMod QQ) = ((1 : ℕ) : ZMod QQ) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by rcases hd2 with rfl | rfl <;> norm_num [hsc_def, QQ])
    push_cast at h'; exact h'
  set c := inverseLoop QQ (twiddles QQ liftedRoot true) cp (2 ^ d / 2) with hc
  set L := (List.range (2 ^ d)).map (fun i => scaled QQ (c.getD i 0) (shoupTwiddle sc QQ)) with hL
  have Llen : L.length = 2 ^ d := by simp [hL]
  have Lget : ∀ i < 2 ^ d, L.getD i 0 = c.getD i 0 * sc % QQ := by
    intro i hi
    rw [hL, getD_map_range, ite_eq_left hi]
    exact scaled_eq QQ _ sc hQQ30 hscQ
      (lt_of_lt_of_le (bound_getD c (4 * QQ) (by norm_num [QQ]) il2 i) (by norm_num [QQ]))
  have Llt : ∀ x ∈ L, x < QQ := by
    apply bound_mem
    intro i
    by_cases hi : i < 2 ^ d
    · rw [Lget i hi]; exact Nat.mod_lt _ hQQ0
    · rw [getD_of_ge' _ _ (by rw [Llen]; omega)]; exact hQQ0
  have Lslot : ∀ i < 2 ^ d, slotEval QQ liftedRoot d (natCoeff L) i =
      slotEval QQ liftedRoot d (crossCoeff (2 ^ d) (intCoeff f) (intCoeff g) (intCoeff F) G0) i := by
    intro i hi
    have e1 : slotEval QQ liftedRoot d (natCoeff L) i = (sc : ZMod QQ) * slotEval QQ liftedRoot d (natCoeff c) i := by
      unfold slotEval; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      unfold natCoeff
      rw [Lget k (Finset.mem_range.1 hk)]
      simp only [Int.cast_natCast]
      rw [ZMod.natCast_mod]; push_cast; ring
    rw [e1, il3 i hi, cpslot i hi]
    linear_combination (slotEval QQ liftedRoot d (crossCoeff (2 ^ d) (intCoeff f) (intCoeff g) (intCoeff F) G0) i) * hsc
  have hfb := i8_abs f hf8
  have hgb := i8_abs g hg8
  have hFb := i8_abs F hF8
  have hGb : ∀ k < 2 ^ d, |G0 k| ≤ 128 := fun k _ => by
    rw [abs_le]; have := G0b k; constructor <;> omega
  have hcross := gram_cross_exact d hd (intCoeff f) (intCoeff g) (intCoeff F) G0
    (fun k _ => hfb k) (fun k _ => hgb k) (fun k _ => hFb k) hGb L Llen Llt Lslot
  have hout : (List.range (2 ^ d)).map (fun i => centered QQ (scaled QQ (c.getD i 0) (shoupTwiddle sc QQ))) =
      (List.range (2 ^ d)).map (crossCoeff (2 ^ d) (intCoeff f) (intCoeff g) (intCoeff F) G0) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have := hcross i hi
    rw [hL, getD_map_range, ite_eq_left hi] at this
    exact this
  -- the `bad` word and the norm
  have hbad : determinantBad (2 ^ d) (liftedEval f) (liftedEval g) (liftedEval F) bG
      (gBad (2 ^ d) r (zeroBad (2 ^ d) (liftedEval f) 0)) = 0 ↔
      ((∀ i < 2 ^ d, slotEval Q qRoot d (intCoeff f) i ≠ 0) ∧
          (∀ k < 2 ^ d, -127 ≤ centered Q (r.getD k 0) ∧ centered Q (r.getD k 0) ≤ 127) ∧
          (∀ i < 2 ^ d, slotEval QQ liftedRoot d (intCoeff f) i * slotEval QQ liftedRoot d G0 i =
            slotEval QQ liftedRoot d (intCoeff g) i * slotEval QQ liftedRoot d (intCoeff F) i + 12289)) := by
    unfold determinantBad gBad zeroBad
    rw [foldl_or_eq_zero, foldl_or_eq_zero, foldl_or_eq_zero]
    constructor
    · rintro ⟨⟨⟨-, h1⟩, h2⟩, h3⟩
      exact ⟨fun i hi => (hzero_iff i hi).1 (h1 i hi), fun k hk => (hg_iff k hk).1 (h2 k hk),
        fun i hi => (hdet_iff i hi).1 (h3 i hi)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨rfl, fun i hi => (hzero_iff i hi).2 (h1 i hi)⟩, fun k hk => (hg_iff k hk).2 (h2 k hk)⟩,
        fun i hi => (hdet_iff i hi).2 (h3 i hi)⟩
  have hnorm : normSum (2 ^ d) f g = ∑ k ∈ range (2 ^ d), (intCoeff f k ^ 2 + intCoeff g k ^ 2) := by
    unfold normSum
    rw [foldl_add_eq_sum, zero_add]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold intCoeff; ring
  intro P B
  rw [strictCross_unfold f g F (by rw [fe1, hf]) (by rw [ge1, hf]) (by rw [Fe1, hf]), hf,
    scaleFor_eq QQ d hd2]
  simp only [← hr, ← hbG, ← hcp, LIFTED_INV, ← hc, ← hsc_def]
  rw [hout, hnorm]
  by_cases hcond : determinantBad (2 ^ d) (liftedEval f) (liftedEval g) (liftedEval F) bG
      (gBad (2 ^ d) r (zeroBad (2 ^ d) (liftedEval f) 0)) ≠ 0 ∨
      ∑ k ∈ range (2 ^ d), (intCoeff f k ^ 2 + intCoeff g k ^ 2) > 16822
  · rw [ite_eq_left hcond]
    constructor
    · intro h0; exact absurd h0 (by simp)
    · rintro ⟨⟨h1, h2, h3, h4⟩, -⟩
      rcases hcond with hc1 | hc2
      · exact absurd (hbad.2 ⟨h1, h2, h3⟩) hc1
      · omega
  · rw [ite_eq_right hcond]
    rw [not_or, not_not, not_lt] at hcond
    constructor
    · intro hB
      obtain ⟨b1, b2, b3⟩ := hbad.1 hcond.1
      simp only [Option.some.injEq, Prod.mk.injEq] at hB
      exact ⟨⟨b1, b2, b3, hcond.2⟩, hB.1.symm, hB.2.symm⟩
    · rintro ⟨-, rfl, rfl⟩; rfl

/-- Completeness: on the success condition `strictCross` accepts, returns the public key `h`
in NTT form and the integer `B = F f* + G g*` (degree `n = 2^d`, `d ∈ {9, 10}`). -/
theorem strictCross_complete (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d) (f g F : List ℤ)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : F.length = 2 ^ d)
    (hf8 : ∀ x ∈ f, -128 ≤ x ∧ x ≤ 127) (hg8 : ∀ x ∈ g, -128 ≤ x ∧ x ≤ 127)
    (hF8 : ∀ x ∈ F, -128 ≤ x ∧ x ≤ 127)
    (G : ℕ → ℤ) (hK : CrossCond d (intCoeff f) (intCoeff g) (intCoeff F) G) :
    ∃ P, PublicCond d (intCoeff f) (intCoeff g) P ∧
      strictCross f g F =
        some (P, (List.range (2 ^ d)).map (crossCoeff (2 ^ d) (intCoeff f) (intCoeff g) (intCoeff F) G)) := by
  obtain ⟨-, G0eq, r2, hpub, hiff⟩ := strictCross_core d hd h9 f g F hf hg hF hf8 hg8 hF8
  obtain ⟨hP, hrec⟩ := hpub hK.f_unit
  have hslot : ∀ i < 2 ^ d, slotEval Q qRoot d (natCoeff (gResidues (2 ^ d) f g F)) i =
      slotEval Q qRoot d G i := by
    intro i hi
    exact mul_left_cancel₀ (hK.f_unit i hi) ((hrec i hi).trans (hK.g_rec i hi).symm)
  have hrecG := recover_g_exact d hd G (fun k hk => le_trans (hK.g_small k hk) (by norm_num)) _ r2 hslot
  have c2 : ∀ k < 2 ^ d, -127 ≤ centered Q ((gResidues (2 ^ d) f g F).getD k 0) ∧
      centered Q ((gResidues (2 ^ d) f g F).getD k 0) ≤ 127 := by
    intro k hk; rw [hrecG k hk]; exact abs_le.1 (hK.g_small k hk)
  have hGG : ∀ k < 2 ^ d, gRecovered (2 ^ d) f g F k = G k := by
    intro k hk; rw [G0eq k (c2 k hk), hrecG k hk]
  have hQQc : ((12289 : ℤ) : ZMod QQ) = 12289 := by norm_num
  have c3 : ∀ i < 2 ^ d, slotEval QQ liftedRoot d (intCoeff f) i *
      slotEval QQ liftedRoot d (gRecovered (2 ^ d) f g F) i =
      slotEval QQ liftedRoot d (intCoeff g) i * slotEval QQ liftedRoot d (intCoeff F) i + 12289 := by
    intro i hi
    rw [slotEval_congr _ _ _ _ G hGG]
    have e := slotEval_congr QQ liftedRoot d _ _ hK.ntru i
    rw [slotEval_sub, slotEval_negaMul _ _ d hd liftedRoot_pow _ _ i hi,
      slotEval_negaMul _ _ d hd liftedRoot_pow _ _ i hi, slotEval_const, hQQc] at e
    linear_combination e
  refine ⟨_, hP, ?_⟩
  rw [(hiff _ _).2 ⟨⟨hK.f_unit, c2, c3, hK.norm⟩, rfl, rfl⟩]
  congr 2
  apply List.map_congr_left
  intro k _
  exact crossCoeff_congrG _ _ _ _ _ _ hGG k

/-! ## 7. Bridge to the key domain (`Spec/KeyDomain.lean`) -/

/-- A `Fin n` coefficient vector as a coefficient function (zero from `n` on). -/
def ofFin {n : ℕ} (a : Fin n → ℤ) (k : ℕ) : ℤ := if hk : k < n then a ⟨k, hk⟩ else 0

theorem ofFin_val {n : ℕ} (a : Fin n → ℤ) (k : Fin n) : ofFin a k.val = a k := by
  unfold ofFin; rw [dite_eq_left k.isLt]

theorem negaMul_ofFin {n : ℕ} (a b : Fin n → ℤ) (k : Fin n) :
    negaMul n (ofFin a) (ofFin b) k.val = KeyDomain.negMul a b k := by
  unfold negaMul KeyDomain.negMul
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [ofFin_val, ofFin_val]
  by_cases h1 : i.val + j.val = k.val
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega)]; ring
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : i.val + j.val = k.val + n
    · rw [ite_eq_left h2, ite_eq_left h2]; ring
    · rw [ite_eq_right h2, ite_eq_right h2]; ring

theorem adj_ofFin {n : ℕ} (a : Fin n → ℤ) (j : ℕ) (hj : j < n) :
    adj n (ofFin a) j = ofFin (KeyDomain.adj a) j := by
  unfold adj
  rw [show ofFin (KeyDomain.adj a) j = KeyDomain.adj a ⟨j, hj⟩ from ofFin_val _ ⟨j, hj⟩]
  unfold KeyDomain.adj
  by_cases h0 : j = 0
  · subst h0
    rw [ite_eq_left rfl, dite_eq_left rfl, ofFin_val _ ⟨0, hj⟩]
  · rw [ite_eq_right h0, dite_eq_right h0, ofFin_val _ ⟨n - j, by omega⟩]

/-- `slotEval` modulo `q` is `KeyDomain.nttSlot` (same root `ψ_n = 7^(1024/n)`, same order). -/
theorem slotEval_eq_nttSlot (d : ℕ) (hd : d ≤ 10) (a : KeyDomain.Poly (2 ^ d)) (i : Fin (2 ^ d)) :
    slotEval Q qRoot d (ofFin a) i.val = KeyDomain.nttSlot (2 ^ d) (KeyDomain.castQ a) i := by
  unfold slotEval KeyDomain.nttSlot KeyDomain.castQ KeyDomain.psi KeyDomain.logn
  rw [Nat.log2_two_pow, Finset.sum_range]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [ofFin_val]
  have h1024 : 1024 / 2 ^ d = 2 ^ (10 - d) := by
    rw [show (1024:ℕ) = 2 ^ 10 by norm_num, Nat.pow_div hd (by norm_num)]
  rw [h1024, ← pow_mul]
  unfold slotExp qRoot
  rw [show 2 ^ (10 - d) * ((k : ℕ) * (2 * bitRev d i + 1)) =
    2 ^ (10 - d) * (2 * bitRev d i + 1) * k by ring]
  simp only [Nat.cast_ofNat]
  rfl

/-- `crossCoeff` is `KeyDomain.crossPoly` (`negMul F (adj f) + negMul G (adj g)`). -/
theorem crossPoly_ofFin (d : ℕ) (f g F G : KeyDomain.Poly (2 ^ d)) (k : Fin (2 ^ d)) :
    crossCoeff (2 ^ d) (ofFin f) (ofFin g) (ofFin F) (ofFin G) k.val =
      KeyDomain.crossPoly f g F G k := by
  unfold crossCoeff KeyDomain.crossPoly
  rw [Pi.add_apply,
    negaMul_congr _ (ofFin F) (ofFin F) (adj _ (ofFin f)) (ofFin (KeyDomain.adj f))
      (fun _ _ => rfl) (fun j hj => adj_ofFin f j hj),
    negaMul_congr _ (ofFin G) (ofFin G) (adj _ (ofFin g)) (ofFin (KeyDomain.adj g))
      (fun _ _ => rfl) (fun j hj => adj_ofFin g j hj),
    negaMul_ofFin, negaMul_ofFin]

/-- The key domain of Theorem `thm:admission` (`KeyCond` and `f` invertible modulo `q`) implies the success
condition of `strictCross`: the NTRU equation `f G - g F = q` gives `f̂ Ĝ = ĝ F̂` modulo `q`. -/
theorem crossCond_of_keyDomain (d : ℕ) (hd : d ≤ 10) (f g F G : KeyDomain.Poly (2 ^ d))
    (hK : KeyDomain.KeyCond (2 ^ d) f g F G) (hU : KeyDomain.FUnit (2 ^ d) f) :
    CrossCond d (ofFin f) (ofFin g) (ofFin F) (ofFin G) := by
  have hslot : ∀ (a : KeyDomain.Poly (2 ^ d)) (i : ℕ) (hi : i < 2 ^ d),
      slotEval Q qRoot d (ofFin a) i = KeyDomain.nttSlot (2 ^ d) (KeyDomain.castQ a) ⟨i, hi⟩ :=
    fun a i hi => slotEval_eq_nttSlot d hd a ⟨i, hi⟩
  have hQ : ((12289 : ℤ) : ZMod Q) = 0 := by
    have : ((12289 : ℤ) : ZMod Q) = ((Q : ℕ) : ZMod Q) := by norm_num [Q]
    rw [this, ZMod.natCast_self]
  have hntru : ∀ k < 2 ^ d,
      negaMul (2 ^ d) (ofFin f) (ofFin G) k - negaMul (2 ^ d) (ofFin g) (ofFin F) k =
        constPoly 12289 k := by
    intro k hk
    have e := congrFun hK.ntru ⟨k, hk⟩
    rw [Pi.sub_apply] at e
    rw [show negaMul (2 ^ d) (ofFin f) (ofFin G) k = KeyDomain.negMul f G ⟨k, hk⟩ from
        negaMul_ofFin f G ⟨k, hk⟩,
      show negaMul (2 ^ d) (ofFin g) (ofFin F) k = KeyDomain.negMul g F ⟨k, hk⟩ from
        negaMul_ofFin g F ⟨k, hk⟩, e]
    unfold KeyDomain.qConst constPoly
    simp [KeyDomain.q]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun k hk => ?_, hntru, ?_⟩
  · rw [hslot f i hi]; exact hU ⟨i, hi⟩
  · have e := slotEval_congr Q qRoot d _ _ hntru i
    rw [slotEval_sub, slotEval_negaMul _ _ d hd qRoot_pow _ _ i hi,
      slotEval_negaMul _ _ d hd qRoot_pow _ _ i hi, slotEval_const, hQ] at e
    linear_combination e
  · rw [show ofFin G k = G ⟨k, hk⟩ from ofFin_val G ⟨k, hk⟩]; exact hK.G_small ⟨k, hk⟩
  · have e := hK.norm_le
    unfold KeyDomain.sqNorm at e
    rw [Finset.sum_range (fun k => ofFin f k ^ 2 + ofFin g k ^ 2)]
    simp only [ofFin_val]
    rw [Finset.sum_add_distrib]
    have : ((KeyDomain.Sstar : ℕ) : ℤ) = 16822 := by norm_num [KeyDomain.Sstar]
    rw [this] at e; exact e

/-- The public output of `bind_lifted` is `KeyDomain.publicKey` (`h = g/f` in NTT form). -/
theorem publicCond_eq_publicKey (d : ℕ) (hd : d ≤ 10) (f g : KeyDomain.Poly (2 ^ d))
    (hU : KeyDomain.FUnit (2 ^ d) f) (P : List ℕ) (hP : PublicCond d (ofFin f) (ofFin g) P) :
    P = List.ofFn (KeyDomain.publicKey (2 ^ d) f g) := by
  have : Fact (Nat.Prime 12289) := fact_prime_Q
  have hslot : ∀ (a : KeyDomain.Poly (2 ^ d)) (i : ℕ) (hi : i < 2 ^ d),
      slotEval Q qRoot d (ofFin a) i = KeyDomain.nttSlot (2 ^ d) (KeyDomain.castQ a) ⟨i, hi⟩ :=
    fun a i hi => slotEval_eq_nttSlot d hd a ⟨i, hi⟩
  apply List.ext_getElem (by rw [hP.length, List.length_ofFn])
  intro i h1 h2
  have hi : i < 2 ^ d := by rw [hP.length] at h1; exact h1
  rw [List.getElem_ofFn]
  have hget : P.getD i 0 = P[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  have hb := hP.binds i hi
  have hlt : P[i] < 12289 := by rw [← hget]; exact hP.lt i hi
  rw [hget, hslot f i hi, hslot g i hi] at hb
  have hb' : KeyDomain.nttSlot (2 ^ d) (KeyDomain.castQ f) ⟨i, hi⟩ * ((P[i] : ℕ) : ZMod 12289) =
      KeyDomain.nttSlot (2 ^ d) (KeyDomain.castQ g) ⟨i, hi⟩ := hb
  have hne : KeyDomain.nttSlot (2 ^ d) (KeyDomain.castQ f) ⟨i, hi⟩ ≠ 0 := hU ⟨i, hi⟩
  unfold KeyDomain.publicKey
  rw [← hb', mul_comm (KeyDomain.nttSlot (2 ^ d) (KeyDomain.castQ f) ⟨i, hi⟩), mul_assoc,
    mul_inv_cancel₀ hne, mul_one, ZMod.val_natCast]
  exact (Nat.mod_eq_of_lt hlt).symm

/-- The public key in the sense of `Matching` is unique: it is `publicKey`. -/
theorem matching_eq_publicKey (n : ℕ) (f g : KeyDomain.Poly n) (h : Fin n → ℕ)
    (hM : KeyDomain.Matching n f g h) : h = KeyDomain.publicKey n f g := by
  have : Fact (Nat.Prime 12289) := fact_prime_Q
  funext i
  have hb := hM.binds i
  have hlt : h i < 12289 := hM.canonical i
  unfold KeyDomain.publicKey
  rw [← hb, mul_comm (KeyDomain.nttSlot n (KeyDomain.castQ f) i), mul_assoc,
    mul_inv_cancel₀ (hM.f_unit i), mul_one, ZMod.val_natCast]
  exact (Nat.mod_eq_of_lt hlt).symm

/-! ### The integer Gram diagonal `A = f f* + g g*` -/

/-- The integer polynomial `A = f f* + g g*` from the work buffer of `bind_lifted`: `gramA`
returns its first `n/2` coefficients exactly (`n = 2^d`, `d ∈ {9, 10}`, signed-byte `f, g, F`).
Same argument as for `B` in `strictCross_core`, with `(F, G) := (f, g)`. -/
theorem gramA_exact (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d) (f g F : List ℤ)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : F.length = 2 ^ d)
    (hf8 : ∀ x ∈ f, -128 ≤ x ∧ x ≤ 127) (hg8 : ∀ x ∈ g, -128 ≤ x ∧ x ≤ 127)
    (hF8 : ∀ x ∈ F, -128 ≤ x ∧ x ≤ 127) :
    gramA (2 ^ d) (bindLifted f g F).2.1 =
      (List.range (2 ^ d / 2)).map (crossCoeff (2 ^ d) (intCoeff f) (intCoeff g) (intCoeff f) (intCoeff g)) := by
  obtain ⟨fe1, fe2, fe3⟩ := liftedEval_spec d hd f hf hf8
  obtain ⟨ge1, ge2, ge3⟩ := liftedEval_spec d hd g hg hg8
  obtain ⟨Fe1, -, -⟩ := liftedEval_spec d hd F hF hF8
  have hd2 : d = 9 ∨ d = 10 := by omega
  have hQQ0 : 0 < QQ := by norm_num [QQ]
  have hQQ32 : QQ ≤ 2 ^ 32 := by norm_num [QQ]
  have hQQ30 : QQ ≤ 2 ^ 30 := by norm_num [QQ]
  -- the work buffer: its first two parts are the transforms of `f` and `g`
  have hw : (bindLifted f g F).2.1.take (2 ^ d) = liftedEval f ∧
      ((bindLifted f g F).2.1.drop (2 ^ d)).take (2 ^ d) = liftedEval g := by
    unfold bindLifted
    simp only [hf]
    constructor
    · exact List.take_left' fe1
    · rw [List.drop_left' fe1, List.take_left' ge1]
  unfold gramA
  simp only [hw.1, hw.2]
  set fe := liftedEval f
  set ge := liftedEval g
  set cp := crossProducts (2 ^ d) fe ge fe ge with hcp
  have cplen : cp.length = 2 ^ d := by simp [hcp, crossProducts]
  have cpget : ∀ i < 2 ^ d, cp.getD i 0 = dot QQ (fe.getD i 0) (fe.getD (2 ^ d - 1 - i) 0)
      (ge.getD i 0) (ge.getD (2 ^ d - 1 - i) 0) :=
    fun i hi => by rw [hcp, crossProducts, getD_map_range, ite_eq_left hi]
  have cplt : ∀ x ∈ cp, x < 4 * QQ := by
    apply bound_mem
    intro i
    by_cases hi : i < 2 ^ d
    · rw [cpget i hi, dot_eq _ _ _ _ _ hQQ0 hQQ32]
      have := Nat.mod_lt (fe.getD i 0 * fe.getD (2 ^ d - 1 - i) 0 + ge.getD i 0 * ge.getD (2 ^ d - 1 - i) 0) hQQ0
      omega
    · rw [getD_of_ge' _ _ (by rw [cplen]; omega)]; norm_num [QQ]
  have cpslot : ∀ i < 2 ^ d, ((cp.getD i 0 : ℕ) : ZMod QQ) =
      slotEval QQ liftedRoot d (crossCoeff (2 ^ d) (intCoeff f) (intCoeff g) (intCoeff f) (intCoeff g)) i := by
    intro i hi
    have hi' : 2 ^ d - 1 - i < 2 ^ d := by omega
    rw [cpget i hi, dot_eq _ _ _ _ _ hQQ0 hQQ32, ZMod.natCast_mod]
    push_cast
    unfold crossCoeff
    rw [slotEval_add, slotEval_negaMul _ _ d hd liftedRoot_pow _ _ i hi,
      slotEval_negaMul _ _ d hd liftedRoot_pow _ _ i hi,
      slotEval_adj _ _ d hd liftedRoot_pow _ i hi, slotEval_adj _ _ d hd liftedRoot_pow _ i hi,
      fe3 i hi, fe3 _ hi', ge3 i hi, ge3 _ hi']
  obtain ⟨il1, il2, il3⟩ := inverseLoop_spec QQ liftedRoot d (by norm_num [QQ]) hQQ30 hd
    liftedRoot_pow cp cplen cplt
  rw [scaleFor_eq QQ d hd2]
  simp only [LIFTED_INV]
  set sc := QQ - (QQ - 1) / 2 ^ d with hsc_def
  have hscQ : sc < QQ := by rcases hd2 with rfl | rfl <;> norm_num [hsc_def, QQ]
  have hsc : (sc : ZMod QQ) * 2 ^ d = 1 := by
    have h' : ((sc * 2 ^ d : ℕ) : ZMod QQ) = ((1 : ℕ) : ZMod QQ) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by rcases hd2 with rfl | rfl <;> norm_num [hsc_def, QQ])
    push_cast at h'; exact h'
  set c := inverseLoop QQ (twiddles QQ liftedRoot true) cp (2 ^ d / 2) with hc
  set L := (List.range (2 ^ d)).map (fun i => scaled QQ (c.getD i 0) (shoupTwiddle sc QQ)) with hL
  have Llen : L.length = 2 ^ d := by simp [hL]
  have Lget : ∀ i < 2 ^ d, L.getD i 0 = c.getD i 0 * sc % QQ := by
    intro i hi
    rw [hL, getD_map_range, ite_eq_left hi]
    exact scaled_eq QQ _ sc hQQ30 hscQ
      (lt_of_lt_of_le (bound_getD c (4 * QQ) (by norm_num [QQ]) il2 i) (by norm_num [QQ]))
  have Llt : ∀ x ∈ L, x < QQ := by
    apply bound_mem
    intro i
    by_cases hi : i < 2 ^ d
    · rw [Lget i hi]; exact Nat.mod_lt _ hQQ0
    · rw [getD_of_ge' _ _ (by rw [Llen]; omega)]; exact hQQ0
  have Lslot : ∀ i < 2 ^ d, slotEval QQ liftedRoot d (natCoeff L) i =
      slotEval QQ liftedRoot d (crossCoeff (2 ^ d) (intCoeff f) (intCoeff g) (intCoeff f) (intCoeff g)) i := by
    intro i hi
    have e1 : slotEval QQ liftedRoot d (natCoeff L) i = (sc : ZMod QQ) * slotEval QQ liftedRoot d (natCoeff c) i := by
      unfold slotEval; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      unfold natCoeff
      rw [Lget k (Finset.mem_range.1 hk)]
      simp only [Int.cast_natCast]
      rw [ZMod.natCast_mod]; push_cast; ring
    rw [e1, il3 i hi, cpslot i hi]
    linear_combination (slotEval QQ liftedRoot d
      (crossCoeff (2 ^ d) (intCoeff f) (intCoeff g) (intCoeff f) (intCoeff g)) i) * hsc
  have hfb := i8_abs f hf8
  have hgb := i8_abs g hg8
  have hcross := gram_cross_exact d hd (intCoeff f) (intCoeff g) (intCoeff f) (intCoeff g)
    (fun k _ => hfb k) (fun k _ => hgb k) (fun k _ => hfb k) (fun k _ => hgb k) L Llen Llt Lslot
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hi' : i < 2 ^ d := lt_of_lt_of_le hi (Nat.div_le_self _ _)
  have := hcross i hi'
  rw [hL, getD_map_range, ite_eq_left hi'] at this
  exact this

/-! ### `A = f f* + g g*`: self-adjointness and the coefficient bound -/

/-- The index `j` with `i + j ≡ k (mod n)`. -/
def partner (n k i : ℕ) : ℕ := if i ≤ k then k - i else k + n - i

theorem partner_lt (n k i : ℕ) (hk : k < n) (hi : i < n) : partner n k i < n := by
  unfold partner; split_ifs <;> omega

theorem partner_invol (n k i : ℕ) (hk : k < n) (hi : i < n) : partner n k (partner n k i) = i := by
  unfold partner; split_ifs <;> omega

/-- A negacyclic coefficient is a signed sum of `a_i b_{partner i}`. -/
theorem negaMul_abs_le_partner (n : ℕ) (a b : ℕ → ℤ) (k : ℕ) (hk : k < n) :
    |negaMul n a b k| ≤ ∑ i ∈ range n, |a i * b (partner n k i)| := by
  unfold negaMul
  calc |∑ i ∈ range n, ∑ j ∈ range n,
          ((if i + j = k then a i * b j else 0) - (if i + j = k + n then a i * b j else 0))|
      ≤ ∑ i ∈ range n, |∑ j ∈ range n,
          ((if i + j = k then a i * b j else 0) - (if i + j = k + n then a i * b j else 0))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range n, |a i * b (partner n k i)| := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        calc _ ≤ ∑ j ∈ range n, |(if i + j = k then a i * b j else 0) -
                (if i + j = k + n then a i * b j else 0)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ range n, (if j = (if i ≤ k then k - i else k + n - i) then |a i * b j| else 0) :=
              Finset.sum_congr rfl (fun j hj => kernel_abs n i j k (Finset.mem_range.1 hj) hk hi _)
          _ = if (if i ≤ k then k - i else k + n - i) ∈ range n
                then |a i * b (if i ≤ k then k - i else k + n - i)| else 0 := Finset.sum_ite_eq' _ _ _
          _ ≤ |a i * b (partner n k i)| := by
              unfold partner
              split_ifs <;> simp <;> positivity

theorem sum_sq_partner (n : ℕ) (b : ℕ → ℤ) (k : ℕ) (hk : k < n) :
    ∑ i ∈ range n, b (partner n k i) ^ 2 = ∑ j ∈ range n, b j ^ 2 := by
  apply Finset.sum_nbij' (partner n k) (partner n k)
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; exact partner_lt n k i hk hi
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; exact partner_lt n k j hk hj
  · intro i hi; simp only [Finset.mem_range] at hi; exact partner_invol n k i hk hi
  · intro j hj; simp only [Finset.mem_range] at hj; exact partner_invol n k j hk hj
  · intro i _; rfl

theorem sum_sq_adj (n : ℕ) (hn : 0 < n) (a : ℕ → ℤ) :
    ∑ j ∈ range n, adj n a j ^ 2 = ∑ j ∈ range n, a j ^ 2 := by
  have e : ∀ j, adj n a j ^ 2 = a (if j = 0 then 0 else n - j) ^ 2 := by
    intro j; unfold adj; split_ifs with h
    · rfl
    · rw [neg_sq]
  simp only [e]
  apply Finset.sum_nbij' (fun j => if j = 0 then 0 else n - j) (fun j => if j = 0 then 0 else n - j)
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; split_ifs <;> omega
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; split_ifs <;> omega
  · intro i hi; simp only [Finset.mem_range] at hi; split_ifs <;> omega
  · intro i hi; simp only [Finset.mem_range] at hi; split_ifs <;> omega
  · intro i _; rfl

/-- `|(a b)_k| ≤ (‖a‖² + ‖b‖²)/2`. -/
theorem negaMul_abs_le_sq (n : ℕ) (a b : ℕ → ℤ) (k : ℕ) (hk : k < n) :
    2 * |negaMul n a b k| ≤ ∑ i ∈ range n, a i ^ 2 + ∑ j ∈ range n, b j ^ 2 := by
  have h := negaMul_abs_le_partner n a b k hk
  have h2 : ∀ i ∈ range n, 2 * |a i * b (partner n k i)| ≤ a i ^ 2 + b (partner n k i) ^ 2 := by
    intro i _
    rw [abs_mul]
    nlinarith [sq_nonneg (|a i| - |b (partner n k i)|), sq_abs (a i), sq_abs (b (partner n k i))]
  have h3 := Finset.sum_le_sum h2
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_sq_partner n b k hk] at h3
  linarith

/-- `|A_k| ≤ ‖f‖² + ‖g‖²` for `A = f f* + g g*`. -/
theorem gramA_coeff_le (n : ℕ) (hn : 0 < n) (f g : ℕ → ℤ) (k : ℕ) (hk : k < n) :
    |crossCoeff n f g f g k| ≤ ∑ j ∈ range n, (f j ^ 2 + g j ^ 2) := by
  unfold crossCoeff
  have h1 := negaMul_abs_le_sq n f (adj n f) k hk
  have h2 := negaMul_abs_le_sq n g (adj n g) k hk
  rw [sum_sq_adj n hn] at h1 h2
  rw [Finset.sum_add_distrib]
  have := abs_add_le (negaMul n f (adj n f) k) (negaMul n g (adj n g) k)
  linarith

/-- `A = f f* + g g*` is self-adjoint: `A_{n−k} = −A_k` (`0 < k < n`), so `A_{n/2} = 0`.
Its slots modulo `q²` are `f̂_i f̂_{n−1−i} + ĝ_i ĝ_{n−1−i}`, symmetric in `i ↔ n−1−i`, and the
slots of `adj A` are those of `A` read at `n−1−i`; slot injectivity modulo `q²` and
`|A_k| ≤ 2^26 < q²/2` give `adj A = A`. -/
theorem gramA_selfAdj (d : ℕ) (hd : d ≤ 10) (f g : ℕ → ℤ) (hf : ∀ k < 2 ^ d, |f k| ≤ 129)
    (hg : ∀ k < 2 ^ d, |g k| ≤ 129) (k : ℕ) (hk : k < 2 ^ d) (hk0 : k ≠ 0) :
    crossCoeff (2 ^ d) f g f g (2 ^ d - k) = -crossCoeff (2 ^ d) f g f g k := by
  set A := crossCoeff (2 ^ d) f g f g
  have hn0 : 0 < 2 ^ d := by positivity
  have hslot : ∀ i < 2 ^ d, slotEval QQ liftedRoot d (adj (2 ^ d) A) i = slotEval QQ liftedRoot d A i := by
    intro i hi
    have hi' : 2 ^ d - 1 - i < 2 ^ d := by omega
    have hii : 2 ^ d - 1 - (2 ^ d - 1 - i) = i := by omega
    rw [slotEval_adj _ _ d hd liftedRoot_pow _ i hi]
    have e : ∀ j < 2 ^ d, slotEval QQ liftedRoot d A j =
        slotEval QQ liftedRoot d f j * slotEval QQ liftedRoot d f (2 ^ d - 1 - j) +
          slotEval QQ liftedRoot d g j * slotEval QQ liftedRoot d g (2 ^ d - 1 - j) := by
      intro j hj
      show slotEval QQ liftedRoot d (crossCoeff (2 ^ d) f g f g) j = _
      unfold crossCoeff
      rw [slotEval_add, slotEval_negaMul _ _ d hd liftedRoot_pow _ _ j hj,
        slotEval_negaMul _ _ d hd liftedRoot_pow _ _ j hj,
        slotEval_adj _ _ d hd liftedRoot_pow _ j hj, slotEval_adj _ _ d hd liftedRoot_pow _ j hj]
    rw [e _ hi', e _ hi, hii]; ring
  have hinj := slotEval_injective_qq d hd (adj (2 ^ d) A) A hslot
  -- bounds below `q²/2`
  have hb : ∀ j < 2 ^ d, |A j| ≤ 2 ^ 26 := by
    intro j hj
    have hadj : ∀ (a : ℕ → ℤ), (∀ k < 2 ^ d, |a k| ≤ 129) → ∀ k < 2 ^ d, |adj (2 ^ d) a k| ≤ 129 := by
      intro a ha k hk
      unfold adj
      split_ifs with h0
      · exact ha 0 hn0
      · rw [abs_neg]; exact ha _ (by omega)
    have b1 := negaMul_bound (2 ^ d) f (adj (2 ^ d) f) 129 129 hf (hadj f hf) j hj
    have b2 := negaMul_bound (2 ^ d) g (adj (2 ^ d) g) 129 129 hg (hadj g hg) j hj
    have hn : (2 ^ d : ℤ) ≤ 1024 := by
      have : 2 ^ d ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hd
      exact_mod_cast this
    show |crossCoeff (2 ^ d) f g f g j| ≤ 2 ^ 26
    unfold crossCoeff
    push_cast at b1 b2
    have := abs_add_le (negaMul (2 ^ d) f (adj (2 ^ d) f) j) (negaMul (2 ^ d) g (adj (2 ^ d) g) j)
    nlinarith
  have h1 := hinj k hk
  have hadjk : adj (2 ^ d) A k = -A (2 ^ d - k) := by unfold adj; rw [ite_eq_right hk0]
  rw [hadjk] at h1
  have hb1 := hb k hk
  have hb2 := hb (2 ^ d - k) (by omega)
  rw [ZMod.intCast_eq_intCast_iff'] at h1
  have hQQ : ((QQ : ℕ) : ℤ) = 151019521 := by norm_num [QQ]
  rw [hQQ] at h1
  rw [abs_le] at hb1 hb2
  omega

/-- The recovered Gram coefficients are bounded by the squared norm of `(f, g)`:
`|A_k| ≤ ‖f‖² + ‖g‖² = normSum` (`Spec.Gram.normSum` is the value `prepare_key_q64` checks). -/
theorem gramA_abs_le (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d) (f g F : List ℤ)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : F.length = 2 ^ d)
    (hf8 : ∀ x ∈ f, -128 ≤ x ∧ x ≤ 127) (hg8 : ∀ x ∈ g, -128 ≤ x ∧ x ≤ 127)
    (hF8 : ∀ x ∈ F, -128 ≤ x ∧ x ≤ 127) (i : ℕ) :
    |(gramA (2 ^ d) (bindLifted f g F).2.1).getD i 0| ≤ normSum (2 ^ d) f g := by
  rw [gramA_exact d hd h9 f g F hf hg hF hf8 hg8 hF8, getD_map_range]
  have hs : normSum (2 ^ d) f g = ∑ j ∈ range (2 ^ d), (intCoeff f j ^ 2 + intCoeff g j ^ 2) := by
    unfold normSum intCoeff
    rw [foldl_add_eq_sum (fun j => f.getD j 0 * f.getD j 0 + g.getD j 0 * g.getD j 0), zero_add]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hs]
  split_ifs with hi
  · exact gramA_coeff_le (2 ^ d) (by positivity) _ _ i (lt_of_lt_of_le hi (Nat.div_le_self _ _))
  · simp only [abs_zero]
    exact Finset.sum_nonneg (fun j _ => by positivity)
end FalconQ64.Math.Gram
