/-
A packed polynomial certificate for coefficient-cap and encoding overflow probabilities.
P(z) sums the normalized scalar Gaussian masses over |k| ≤ 840 with exponents ⌊|k|/128⌋.
The overflow calculation retains P(1)^n times the sum of coefficients of P(z)^n at and
above the encoding threshold. The cap-pass probability is P(1)^(2n).

The integer checker rawCount uses binary powers modulo R^(K+1), followed by reduction
modulo R−1. Its soundness follows from raw_count and packed_amount. Lean checks the
numerical certificates bucket_values, overflow_nat and capFail_nat by kernel reduction.
-/
import FalconQ64.Spec.Degree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FalconQ64.Cert.ProductGrid

open Finset Polynomial
open FalconQ64.Spec (Degree)

noncomputable section

/-! ### Words of capped coefficients -/

def digits : List ℤ → ℕ
  | [] => 0
  | x :: xs => x.natAbs / 128 + digits xs

def withinCap (xs : List ℤ) : Prop := xs.all (fun x => decide (x.natAbs ≤ 840)) = true

/-- The 1681 capped values `-840, …, 840`. -/
def atom (i : Fin 1681) : ℤ := (i.val : ℤ) - 840

theorem atom_capped (i : Fin 1681) : (atom i).natAbs ≤ 840 := by
  have hi := i.isLt
  unfold atom
  omega

/-- A finite code for every length-`k` signed word passing the cap. -/
def Word : ℕ → Type
  | 0 => Unit
  | k+1 => Fin 1681 × Word k

instance wordFintype : (k : ℕ) → Fintype (Word k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => @instFintypeProd _ _ inferInstance (wordFintype k)

def decode : (k : ℕ) → Word k → List ℤ
  | 0, _ => []
  | k+1, (a,t) => atom a :: decode k t

theorem decode_spec : ∀ (k : ℕ) (x : Word k), (decode k x).length = k ∧ withinCap (decode k x)
  | 0, _ => ⟨rfl,rfl⟩
  | k+1, (a,t) => by
    obtain ⟨hl,hc⟩ := decode_spec k t
    exact ⟨by simp [decode,hl], by simpa [withinCap,decode,atom_capped] using hc⟩

/-- First block `s0`-side word and second block `s1`-side word. -/
abbrev PairCode (n : ℕ) := Word n × Word n

/-! ### Generating polynomials -/

def atomPoly {A : Type*} [CommSemiring A] (a : ℤ → A) (score : ℤ → ℕ) : A[X] :=
  ∑ k : Fin 1681, monomial (score (atom k)) (a (atom k))

def listScore (f : ℤ → ℕ) (x : List ℤ) := (x.map f).sum
def listWeight {A : Type*} [CommSemiring A] (w : ℤ → A) (x : List ℤ) := (x.map w).prod

theorem word_power {A : Type*} [CommSemiring A] (a : ℤ → A) (score : ℤ → ℕ) (n : ℕ) :
    (atomPoly a score)^n=∑ x : Word n,monomial (listScore score (decode n x)) (listWeight a (decode n x)) := by
  induction n with
  | zero =>
    change _=∑ x : Unit,_
    simp [decode,listScore,listWeight]
  | succ n ih =>
    rw [pow_succ',ih,atomPoly,Finset.sum_mul]
    change _=∑ x : Fin 1681 × Word n, _
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro x _
    simp [monomial_mul_monomial,decode,listScore,listWeight]

def low {A : Type*} [Semiring A] (K : ℕ) (p : A[X]) := ∑ i ∈ range (K+1),p.coeff i

theorem low_pmf {A W : Type*} [CommSemiring A] [Fintype W] (f : W → ℕ) (a : W → A) (K : ℕ) :
    low K (∑ x, monomial (f x) (a x))=∑ x, if f x≤K then a x else 0 := by
  unfold low
  simp only [finsetSum_coeff,coeff_monomial]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  simp [mem_range]

def above {A : Type*} [CommRing A] (K : ℕ) (p : A[X]) := p.eval 1-low K p

theorem above_pmf {A W : Type*} [CommRing A] [Fintype W] (f : W → ℕ) (a : W → A) (K : ℕ) :
    above K (∑ x,monomial (f x) (a x))=∑ x, if K<f x then a x else 0 := by
  unfold above
  rw [low_pmf,eval_finsetSum]
  simp only [eval_monomial,one_pow,mul_one,←sum_sub_distrib]
  apply sum_congr rfl; intro x _; by_cases hp : f x≤K <;> simp [hp,lt_iff_not_ge]

theorem summing_all {A : Type*} [CommSemiring A] (a : ℤ → A) (n : ℕ) :
    (∑ k : Fin 1681,a (atom k))^n=∑ x : Word n,listWeight a (decode n x) := by
  have h := congrArg (Polynomial.eval 1) (word_power a (fun _ => 0) n)
  simp [atomPoly,eval_finsetSum,eval_monomial] at h
  exact h

private theorem digit_score (x : List ℤ) : listScore (fun k => k.natAbs/128) x=digits x := by
  induction x with
  | nil => rfl
  | cons a xs ih => exact congrArg ((a.natAbs/128)+·) ih

/-- Digit-overflow mass with both 840 caps: first block free (cap only), second block cap and
`digits > K`. -/
def lengthMass {A : Type*} [CommRing A] (n K : ℕ) (a : ℤ → A) :=
  (∑ k : Fin 1681,a (atom k))^n*above K ((atomPoly a (fun z=>z.natAbs/128))^n)

theorem length_mass {A : Type*} [CommRing A] (n K : ℕ) (a : ℤ → A) :
    lengthMass n K a=∑ x : PairCode n,if K<digits (decode n x.2) then
      listWeight a (decode n x.1)*listWeight a (decode n x.2) else 0 := by
  rw [lengthMass,summing_all,word_power,above_pmf,Fintype.sum_prod_type,Finset.sum_mul]
  apply sum_congr rfl; intro x _
  rw [Finset.mul_sum]
  apply sum_congr rfl; intro y _
  rw [digit_score]; split <;> simp

/-! ### Packing -/

private theorem modsum {W : Type*} {u : Finset W} {f g : W → ℕ} {m : ℕ} (h : ∀ x ∈ u,f x ≡ g x [MOD m]) :
    (∑ x ∈ u,f x) ≡ (∑ x ∈ u,g x) [MOD m] := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a u ha ih => rw [sum_insert ha,sum_insert ha]; exact (h a (mem_insert_self ..)).add (ih (fun x hx => h x (mem_insert_of_mem hx)))

/-- Exact low-digit sum of a nonnegative integer histogram from its value at a radix larger
than the whole mass. -/
theorem packed_low {W : Type*} [Fintype W] (a d : W→ℕ) (R K : ℕ) (room : (∑ x,a x)+1<R) :
    (∑ x,a x*R^(d x)) % (R^(K+1)) % (R-1)=∑ x,if d x≤K then a x else 0 := by
  let wo x := if d x≤K then a x*R^(d x) else 0
  let ao x := if d x≤K then a x else 0
  have rp : 0<R := by omega
  have rn : 0<R-1 := by omega
  have sumBound : (∑ x,ao x) ≤ ∑ x,a x := sum_le_sum (fun x _ => by dsimp [ao]; split <;> omega)
  have packBound : (∑ x,wo x)<R^(K+1) := by
    calc
      _ ≤ ∑ x,a x*R^K := by
        apply sum_le_sum; intro x _; unfold wo; split <;> rename_i h
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right rp h)
        · omega
      _ = (∑ x,a x)*R^K := (sum_mul ..).symm
      _ < R^(K+1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos rp _)
  have cut : (∑ x,a x*R^(d x)) ≡ (∑ x,wo x) [MOD R^(K+1)] := by
    apply modsum; intro x _; unfold wo; split
    · rfl
    · apply Nat.modEq_zero_iff_dvd.2; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow R (by omega)) _
  have one : R ≡ 1 [MOD R-1] := Nat.modEq_sub (by omega)
  have fold : (∑ x,wo x) ≡ (∑ x,ao x) [MOD R-1] := by
    apply modsum; intro x _; unfold wo ao; split
    · simpa using (one.pow (d x)).mul_left (a x)
    · rfl
  change _=∑ x,ao x
  rw [show (∑ x,a x*R^(d x)) % R^(K+1)=∑ x,wo x by rw [cut, Nat.mod_eq_of_lt packBound]]
  rw [fold,Nat.mod_eq_of_lt (by omega)]

/-- Repeated squaring modulo the required radix power. -/
def binaryPower (m b : ℕ) : ℕ→ℕ
  | 0 => b%m
  | k+1 => let x:=binaryPower m b k; (x*x)%m

theorem binary_power (m b k : ℕ) : binaryPower m b k=b^(2^k)%m := by
  induction k with
  | zero => simp [binaryPower]
  | succ k ih =>
    rw [binaryPower,ih,pow_succ,pow_mul,pow_two,Nat.mod_mul_mod,Nat.mul_mod_mod]

private theorem weight_pack (a : ℤ→ℕ) (R : ℕ) (xs : List ℤ) :
    listWeight (fun z => a z*R^(z.natAbs/128)) xs=listWeight a xs*R^(digits xs) := by
  induction xs with
  | nil => simp [listWeight,digits]
  | cons k xs ih =>
    change a k*R^(k.natAbs/128)*listWeight _ xs=_
    rw [ih]; simp [listWeight,digits,pow_add]; ring

def packedAmount (k K R B total : ℕ) : ℕ :=
  total^(2^k)-(binaryPower (R^(K+1)) B k)%(R-1)

theorem packed_amount (a : ℤ→ℕ) (k K R : ℕ) (room : (∑ i : Fin 1681,a (atom i))^(2^k)+1<R) :
    packedAmount k K R (∑ i : Fin 1681,a (atom i)*R^((atom i).natAbs/128)) (∑ i : Fin 1681,a (atom i))=
      ∑ x : Word (2^k),if K<digits (decode _ x) then listWeight a (decode _ x) else 0 := by
  let n := 2^k
  let w (x : Word n) := listWeight a (decode _ x)
  let d (x : Word n) := digits (decode _ x)
  have r : (∑ x,w x)+1<R := by rw [←summing_all a n]; exact room
  have p := packed_low w d R K r
  have v := summing_all (fun z => a z*R^(z.natAbs/128)) n
  simp_rw [weight_pack] at v
  rw [packedAmount,binary_power,v,p,summing_all a n]
  change (∑ x,w x)-(∑ x, if d x≤K then w x else 0)=∑ x, if K<d x then w x else 0
  have part : (∑ x,if K<d x then w x else 0)+(∑ x,if d x≤K then w x else 0)=∑ x,w x := by
    rw [←sum_add_distrib]; apply sum_congr rfl; intro x _
    by_cases h : d x≤K <;> simp [h,lt_iff_not_ge]
  omega

/-! ### Rounded fixed-point products -/

def lowerMul (u a b : ℕ) := (a*b)/u
def upperMul (u a b : ℕ) := (a*b+u-1)/u

theorem rounded_lower (u a b : ℕ) (hu : u≠0) :
    (lowerMul u a b:ℝ)/u≤((a:ℝ)/u)*((b:ℝ)/u) := by
  have h := Nat.div_mul_le_self (a*b) u
  have hc : (lowerMul u a b:ℝ)*u≤(a:ℝ)*b := by exact_mod_cast h
  have up : (0:ℝ)<u := by exact_mod_cast Nat.pos_of_ne_zero hu
  rw [div_mul_div_comm,div_le_div_iff₀ up (mul_pos up up)]
  nlinarith only [mul_le_mul_of_nonneg_right hc up.le]

theorem rounded_upper (u a b : ℕ) (hu : u≠0) :
    ((a:ℝ)/u)*((b:ℝ)/u)≤(upperMul u a b:ℝ)/u := by
  have hi : a*b+u-1<(a*b+u-1)/u*u+u := Nat.lt_div_mul_add (Nat.pos_of_ne_zero hu)
  have h : a*b≤((a*b+u-1)/u)*u := by omega
  have hc : (a:ℝ)*b≤(upperMul u a b:ℝ)*u := by exact_mod_cast h
  have up : (0:ℝ)<u := by exact_mod_cast Nat.pos_of_ne_zero hu
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos up up) up]
  nlinarith only [mul_le_mul_of_nonneg_right hc up.le]

def qpow (mul : ℕ→ℕ→ℕ) (unit : ℕ) : ℕ→ℕ→ℕ→ℕ
  | 0,_,_ => unit
  | t+1,e,r =>
    let v := qpow mul unit t (e/2) (mul r r)
    if e%2=0 then v else mul r v

theorem qpow_lower (N : ℕ) (uN : N≠0) (k e : ℕ) (fits : e<2^k) (r : ℕ) (x : ℝ)
    (rl : (r:ℝ)/N≤x) :
    (qpow (lowerMul N) N k e r:ℝ)/N≤x^e := by
  have np : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero uN
  have xp : 0≤x := (by positivity : 0≤(r:ℝ)/N).trans rl
  induction k generalizing e r x with
  | zero => have he : e=0 := by simpa using fits
            simp [he,qpow,np.ne']
  | succ k ih =>
    have fit : e/2<2^k := by rw [pow_succ] at fits; omega
    have rr := (rounded_lower N r r uN).trans (mul_le_mul rl rl (by positivity) xp)
    have v := ih _ fit _ _ rr (mul_nonneg xp xp)
    unfold qpow
    split
    · rename_i h
      conv_rhs => rw [show e=2*(e/2) by omega,pow_mul,pow_two]
      exact v
    · rename_i h
      have hh := (rounded_lower N r _ uN).trans (mul_le_mul rl v (by positivity) xp)
      have he : e=2*(e/2)+1 := by omega
      conv_rhs => rw [he,pow_succ,pow_mul,pow_two,mul_comm]
      exact hh

theorem qpow_upper (N : ℕ) (uN : N≠0) (k e : ℕ) (fits : e<2^k) (r : ℕ) (x : ℝ)
    (xp : 0≤x) (rl : x≤(r:ℝ)/N) :
    x^e≤(qpow (upperMul N) N k e r:ℝ)/N := by
  have np : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero uN
  induction k generalizing e r x with
  | zero => have he : e=0 := by simpa using fits
            simp [he,qpow,np.ne']
  | succ k ih =>
    have fit : e/2<2^k := by rw [pow_succ] at fits; omega
    have rr := (mul_le_mul rl rl xp (by positivity)).trans (rounded_upper N r r uN)
    have v := ih _ fit _ _ (mul_nonneg xp xp) rr
    unfold qpow
    split
    · rename_i h
      conv_lhs => rw [show e=2*(e/2) by omega,pow_mul,pow_two]
      exact v
    · rename_i h
      have hh := (mul_le_mul rl v (pow_nonneg (mul_nonneg xp xp) _) (by positivity)).trans (rounded_upper N r _ uN)
      have he : e=2*(e/2)+1 := by omega
      conv_lhs => rw [he,pow_succ,pow_mul,pow_two,mul_comm]
      exact hh

end

/-! ### The integer atoms -/

/-- `log₂ n`. -/
def logN : Degree → ℕ | .n512 => 9 | .n1024 => 10

/-- The largest permitted digit sum, `K_n − 1`. -/
def boundDigit : Degree → ℕ | .n512 => 392 | .n1024 => 696

/-- Fixed-point unit of the atoms. -/
def scaleN : ℕ := 10 ^ 22

/-- `⌊10^22 · (T₆(y) − R₆(y))⌋`, `y = −1/(2 sLo²)`: lower bound of `10^22 e^{−1/(2s²)}`. -/
def rateLo : Degree → ℕ | .n512 => 9999817975808338188374 | .n1024 => 9999823664014175073602
/-- `⌈10^22 · (T₆(y) + R₆(y))⌉`, `y = −1/(2 sHi²)`: upper bound of `10^22 e^{−1/(2s²)}`. -/
def rateHi : Degree → ℕ | .n512 => 9999817975808338188375 | .n1024 => 9999823664014175073603
/-- `⌊10^22 / ((1 + δ_θ) √(2π)⁺ sHi)⌋ ≤ 10^22 / gaussNorm 0 (1/s)`. -/
def factLo : Degree → ℕ | .n512 => 24070859366032503543 | .n1024 => 23691767022798742741
/-- `⌈10^22 / ((1 − δ_θ) √(2π)⁻ sLo)⌉ ≥ 10^22 / gaussNorm 0 (1/s)`. -/
def factHi : Degree → ℕ | .n512 => 24070859366043449710 | .n1024 => 23691767022809516517

/-- Lower integer atom at `|k|` (scale `10^22`). -/
def atomLoN (d : Degree) (k : ℕ) : ℕ :=
  lowerMul scaleN (factLo d) (qpow (lowerMul scaleN) scaleN 20 (k * k) (rateLo d))
/-- Upper integer atom at `|k|` (scale `10^22`). -/
def atomHiN (d : Degree) (k : ℕ) : ℕ :=
  upperMul scaleN (factHi d) (qpow (upperMul scaleN) scaleN 20 (k * k) (rateHi d))

/-- `hi = true`: upper atoms, `hi = false`: lower atoms. -/
def atomN (d : Degree) (hi : Bool) (k : ℕ) : ℕ := if hi then atomHiN d k else atomLoN d k

/-- `Σ_{i < m} [⌊|i − 840|/128⌋ = j] a(|i − 840|)` by structural recursion (kernel friendly). -/
def bucketN (a : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => bucketN a j m + (let k := if m ≤ 840 then 840 - m else m - 840
                             if k / 128 = j then a k else 0)

/-- The seven digit-class masses (`j = ⌊|k|/128⌋ ∈ {0,…,6}`). -/
def buckets : Degree → Bool → List ℕ
  | .n512, true => [5582812311533312979520, 3185491441322288032934, 1024972849787504141510,
      186451978095983234036, 19130744081995535770, 1104258153188198708, 32466100837911794]
  | .n512, false => [5582812311530774202831, 3185491441320839415860, 1024972849787038017954,
      186451978095898438336, 19130744081986834682, 1104258153187696186, 32466100837896874]
  | .n1024, true => [5510570047155640201783, 3197586251610829977146, 1064264240374167544670,
      203734138484615756502, 22385280970954715598, 1408377954503030262, 45670331739503620]
  | .n1024, false => [5510570047153134277071, 3197586251609375859828, 1064264240373683552662,
      203734138484523101122, 22385280970944534332, 1408377954502389436, 45670331739482706]

/-- Kernel check of the bucket tables. -/
theorem bucket_values (d : Degree) (hi : Bool) :
    (List.range 7).map (fun j => bucketN (atomN d hi) j 1681) = buckets d hi := by
  cases d <;> cases hi <;> decide +kernel

/-! ### The packed checker -/

def radix (d : Degree) : ℕ := 2 ^ (80 * 2 ^ logN d + 4)

/-- `Σ_j b_j R^j` of a digit-class list. -/
def pack (R : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | j, x :: xs => x * R ^ j + pack R (j + 1) xs

def total (d : Degree) (hi : Bool) : ℕ := (buckets d hi).sum
def packedBase (d : Degree) (hi : Bool) : ℕ := pack (radix d) 0 (buckets d hi)

/-- The checker: `P(1)^n · Σ_{j > K} [z^j] P(z)^n` in units of `10^{-22·2n}`. -/
def rawCount (d : Degree) (hi : Bool) : ℕ :=
  total d hi ^ (2 ^ logN d) * packedAmount (logN d) (boundDigit d) (radix d) (packedBase d hi) (total d hi)

theorem room (d : Degree) (hi : Bool) : total d hi ^ (2 ^ logN d) + 1 < radix d := by
  cases d <;> cases hi <;> decide +kernel

/-! ### Bucket decomposition -/

/-- `|i − 840|` in `ℕ`. -/
def atomAbs (m : ℕ) : ℕ := if m ≤ 840 then 840 - m else m - 840

theorem atom_natAbs (i : Fin 1681) : (atom i).natAbs = atomAbs i.val := by
  have := i.isLt
  unfold atom atomAbs; split <;> omega

/-- Weighted bucket decomposition: `Σ_{j<7} bucketN a j m · R^j = Σ_{i<m} a(atomAbs i) R^{⌊atomAbs i/128⌋}`. -/
theorem bucket_weighted (a : ℕ → ℕ) (R : ℕ) (m : ℕ) (hm : m ≤ 1681) :
    (∑ j ∈ range 7, bucketN a j m * R ^ j) = ∑ i ∈ range m, a (atomAbs i) * R ^ (atomAbs i / 128) := by
  induction m with
  | zero => simp [bucketN]
  | succ m ih =>
    rw [Finset.sum_range_succ (fun i => a (atomAbs i) * R ^ (atomAbs i / 128)) m, ← ih (by omega)]
    simp only [bucketN, add_mul, sum_add_distrib]
    congr 1
    have hk : atomAbs m / 128 < 7 := by unfold atomAbs; split <;> omega
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq]
    have hmem : (if m ≤ 840 then 840 - m else m - 840) / 128 ∈ range 7 := by
      rw [mem_range]; unfold atomAbs at hk; exact hk
    rw [ite_eq_left hmem]; rfl

theorem pack_seven (R : ℕ) (f : ℕ → ℕ) :
    pack R 0 ((List.range 7).map f) = ∑ j ∈ range 7, f j * R ^ j := by
  show pack R 0 [f 0, f 1, f 2, f 3, f 4, f 5, f 6] = _
  simp [pack, sum_range_succ]
  ring

theorem sum_seven (f : ℕ → ℕ) : ((List.range 7).map f).sum = ∑ j ∈ range 7, f j := by
  show [f 0, f 1, f 2, f 3, f 4, f 5, f 6].sum = _
  simp [sum_range_succ]
  ring

theorem atom_weighted (d : Degree) (hi : Bool) (R : ℕ) :
    (∑ i : Fin 1681, atomN d hi (atom i).natAbs * R ^ ((atom i).natAbs / 128)) =
      pack R 0 (buckets d hi) := by
  rw [← bucket_values, pack_seven, bucket_weighted _ _ _ le_rfl]
  simp_rw [atom_natAbs]
  exact Fin.sum_univ_eq_sum_range (fun i => atomN d hi (atomAbs i) * R ^ (atomAbs i / 128)) 1681

theorem atom_sum_aux (d : Degree) (hi : Bool) :
    (∑ i : Fin 1681, atomN d hi (atom i).natAbs) = total d hi := by
  have h := atom_weighted d hi 1
  simp only [one_pow, mul_one] at h
  rw [h, total, ← bucket_values, sum_seven, pack_seven]
  simp

/-- Soundness of the packed integer checker. -/
theorem raw_count (d : Degree) (hi : Bool) :
    rawCount d hi = ∑ x : PairCode (2 ^ logN d), if boundDigit d < digits (decode _ x.2) then
      listWeight (fun z : ℤ => atomN d hi z.natAbs) (decode _ x.1) *
        listWeight (fun z : ℤ => atomN d hi z.natAbs) (decode _ x.2) else 0 := by
  have room' : (∑ i : Fin 1681, atomN d hi (atom i).natAbs) ^ (2 ^ logN d) + 1 < radix d := by
    rw [atom_sum_aux]; exact room d hi
  have count := packed_amount (fun z => atomN d hi z.natAbs) (logN d) (boundDigit d) (radix d) room'
  rw [atom_weighted, atom_sum_aux] at count
  change packedAmount (logN d) (boundDigit d) (radix d) (packedBase d hi) (total d hi) = _ at count
  rw [rawCount, count, ← atom_sum_aux, summing_all (fun z : ℤ => atomN d hi z.natAbs) (2 ^ logN d), Finset.sum_mul,
    Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _
  rw [Finset.mul_sum]; apply sum_congr rfl; intro y _
  split <;> simp

/-- Upper bound on the joint probability of encoding overflow and passing both coefficient caps. -/
def overflowHiNum : Degree → ℕ | .n512 => 18815893404 | .n1024 => 9460770904
def overflowHiDen : Degree → ℕ | .n512 => 10 ^ 17 | .n1024 => 10 ^ 13
def overflowHi (d : Degree) : ℚ := (overflowHiNum d : ℚ) / overflowHiDen d

theorem overflow_nat (d : Degree) :
    rawCount d true * overflowHiDen d ≤ overflowHiNum d * scaleN ^ (2 * 2 ^ logN d) := by
  cases d <;> decide +kernel

/-- The cap-pass lower mass `Σ_{|k| ≤ 840} atomLo(|k|)` (= `total d false`). -/
def capPassLo : Degree → ℕ | .n512 => 9999996049070562502723 | .n1024 => 9999994006877903197157

theorem capPassLo_eq (d : Degree) : total d false = capPassLo d := by
  cases d <;> decide +kernel

/-- Certified cap-failure bound `1 − (capPassLo/10^22)^(2n)`. -/
def capFailNum : Degree → ℕ | .n512 => 4044934248 | .n1024 => 1226638837
def capFailDen : Degree → ℕ | .n512 => 10 ^ 13 | .n1024 => 10 ^ 12
def capFailHi (d : Degree) : ℚ := (capFailNum d : ℚ) / capFailDen d

theorem capFail_nat (d : Degree) :
    (scaleN ^ (2 * 2 ^ logN d) - capPassLo d ^ (2 * 2 ^ logN d)) * capFailDen d ≤
      capFailNum d * scaleN ^ (2 * 2 ^ logN d) := by
  cases d <;> decide +kernel

/-! ### Real-valued consequences -/

private theorem list_mono (lo hi : ℤ→ℝ) (xs : List ℤ)
    (low : ∀ z ∈ xs,0≤lo z) (upper : ∀ z ∈ xs,lo z≤hi z) :
    listWeight lo xs≤listWeight hi xs := by
  induction xs with
  | nil => simp [listWeight]
  | cons x xs ih =>
    apply mul_le_mul (upper _ (by simp)) (ih (fun z h => low z (by simp [h])) (fun z h => upper z (by simp [h])))
    · exact List.prod_nonneg (by simpa using fun z hz => low z (by simp [hz]))
    · exact (low _ (by simp)).trans (upper _ (by simp))

private theorem cap_mono {n K : ℕ} (lo hi : ℤ→ℝ)
    (ll : ∀ z,0≤lo z) (le : ∀ z,z.natAbs≤840→lo z≤hi z) :
    lengthMass n K lo≤lengthMass n K hi := by
  rw [length_mass,length_mass]
  apply sum_le_sum; intro x _
  have bound (w : Word n) : ∀ z ∈ decode n w,z.natAbs≤840 := by
    have h := (decode_spec n w).2
    simpa [withinCap,List.all_eq_true] using h
  have mono (w : Word n) := list_mono lo hi (decode n w) (fun z _ => ll z) (fun z h => le z (bound w z h))
  have pos (w : Word n) : 0≤listWeight lo (decode n w) := List.prod_nonneg (by simp [ll])
  split
  · exact mul_le_mul (mono _) (mono _) (pos _) ((pos _).trans (mono _))
  · rfl

private theorem list_scale (a : ℤ→ℕ) (xs : List ℤ) (u : ℝ) :
    listWeight (fun z => (a z:ℝ)/u) xs=((listWeight a xs:ℕ):ℝ)/u^xs.length := by
  induction xs with
  | nil => simp [listWeight]
  | cons x xs ih =>
    change (a x:ℝ)/u*listWeight _ xs=_
    rw [ih,List.length_cons,pow_succ']
    change _=((a x*listWeight a xs:ℕ):ℝ)/_
    push_cast; ring

private theorem scaled_count (d : Degree) (hi : Bool) :
    lengthMass (2^logN d) (boundDigit d) (fun z => (atomN d hi z.natAbs:ℝ)/scaleN) =
      (rawCount d hi:ℝ)/(scaleN:ℝ)^(2*2^(logN d)) := by
  rw [raw_count,length_mass]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero]
  rw [Finset.sum_div]
  apply sum_congr rfl; intro x _
  by_cases hd : boundDigit d<digits (decode (2^logN d) x.2)
  · simp only [hd,ite_true,list_scale (fun z => atomN d hi z.natAbs),(decode_spec _ _).1]
    rw [two_mul (2^logN d),pow_add]; ring
  · simp only [hd,ite_false,zero_div]

/-- Any atom family dominated on `[-840, 840]` by the upper integer atoms has
joint overflow mass at most `overflowHi`. -/
theorem overflow_upper (d : Degree) (a : ℤ → ℝ) (h0 : ∀ z, 0 ≤ a z)
    (ha : ∀ z : ℤ, z.natAbs ≤ 840 → a z ≤ (atomHiN d z.natAbs : ℝ) / scaleN) :
    lengthMass (2 ^ logN d) (boundDigit d) a ≤ (overflowHi d : ℝ) := by
  have h := cap_mono (n:=2^logN d) (K:=boundDigit d) a (fun z => (atomN d true z.natAbs:ℝ)/scaleN)
    h0 (fun z hz => by simpa [atomN] using ha z hz)
  rw [scaled_count] at h
  refine h.trans ?_
  have hn := overflow_nat d
  have sp : (0:ℝ)<(scaleN:ℝ)^(2*2^logN d) := pow_pos (by norm_num [scaleN]) _
  have hd : (0:ℝ) < overflowHiDen d := by cases d <;> norm_num [overflowHiDen]
  rw [overflowHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_le_div_iff₀ sp hd]
  exact_mod_cast hn

/-- Any atom family dominating the lower integer atoms on `[-840, 840]` has
`1 − (Σ_{|k|≤840} a)^(2n) ≤ capFailHi`. -/
theorem capFail_upper (d : Degree) (a : ℤ → ℝ)
    (ha : ∀ z : ℤ, z.natAbs ≤ 840 → (atomLoN d z.natAbs : ℝ) / scaleN ≤ a z) :
    1 - (∑ i : Fin 1681, a (atom i)) ^ (2 * 2 ^ logN d) ≤ (capFailHi d : ℝ) := by
  set m := 2 * 2 ^ logN d
  have hS : (0:ℝ) < scaleN := by norm_num [scaleN]
  have hsum : (capPassLo d : ℝ) / scaleN ≤ ∑ i : Fin 1681, a (atom i) := by
    rw [← capPassLo_eq, ← atom_sum_aux, Nat.cast_sum, Finset.sum_div]
    exact sum_le_sum fun i _ => by simpa [atomN] using ha (atom i) (atom_capped i)
  have hpow := pow_le_pow_left₀ (by positivity) hsum m
  have hle : capPassLo d ^ m ≤ scaleN ^ m := Nat.pow_le_pow_left (by cases d <;> decide) m
  have hc := capFail_nat d
  have hd : (0:ℝ) < capFailDen d := by cases d <;> norm_num [capFailDen]
  have hSm : (0:ℝ) < (scaleN:ℝ) ^ m := pow_pos hS m
  have key : 1 - ((capPassLo d : ℝ) / scaleN) ^ m ≤ (capFailHi d : ℝ) := by
    rw [capFailHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_pow,
      one_sub_div hSm.ne', div_le_div_iff₀ hSm hd]
    have hc' : (((scaleN ^ m - capPassLo d ^ m : ℕ) : ℝ)) * capFailDen d ≤
        (capFailNum d : ℝ) * (scaleN : ℝ) ^ m := by exact_mod_cast hc
    rw [Nat.cast_sub hle] at hc'
    push_cast at hc'
    exact hc'
  linarith

end FalconQ64.Cert.ProductGrid
