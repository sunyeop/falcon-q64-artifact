/-
Outward-rounded checker for Appendix C.4, for either probability grid.
The real conclusion of a leaf of the bisection tree is an upper bound
on the centered moment coefficient. The checker receives only integral
corners and the shape of the tree, never evaluated real numbers.
-/
import FalconQ64.Math.FullLeafBox
import FalconQ64.Cert.FullMomentWindow

set_option autoImplicit false

namespace FalconQ64.Cert.FullMoment

open FalconQ64.Spec
open FalconQ64.Math FalconQ64.Math.DirectLeafMoment FalconQ64.Math.FullLeaf
open FalconQ64.Cert.Online (Box boxScale)
open FalconQ64.Cert.Budget.BoxX (bmax)
open DirectMoment (In Tree one nat sq sumK bmin boxScale_posR
  add_val mul_val sub_val frac_val bmax_val bmin_val sumK18 sub_pos_of)
open DirectMoment.Circ (nB)

noncomputable section

/-- Binary exponentiation, using depth 12 for orders below 4096. -/
def power : ℕ → Box → ℕ → Box
  | 0, _, _ => one
  | d + 1, x, n =>
    let y := sq (power d x (n / 2))
    if n % 2 = 0 then y else Box.mul x y

theorem power_val (d : ℕ) (x : Box) (n : ℕ) (hn : n < 2 ^ d) :
    (power d x n).val = x.val ^ n := by
  induction d generalizing n with
  | zero =>
    have h : n = 0 := by simp at hn; exact hn
    rw [h, power, one_val, pow_zero]
  | succ d ih =>
    rw [pow_succ] at hn
    have h := ih (n / 2) (by omega)
    simp only [power]
    split
    · rename_i he
      rw [sq_val, h, ← pow_mul, show n / 2 * 2 = n by omega]
    · rename_i he
      rw [mul_val, sq_val, h, ← pow_mul, ← pow_succ', show n / 2 * 2 + 1 = n by omega]

namespace Circuit

variable (p : In) (bits : ℕ)

def unitB : Box := Box.frac 1 (2 ^ bits)
def aB : Box := Box.sub one (posB p)
def pivotB (arm : Bool) (k : ℕ) : Box :=
  bmin (hiKB p arm k) (bmax (loKB p arm k) (Box.div (unitB bits) (aB p)))
def floorB (arm : Bool) (k : ℕ) : Box :=
  Box.sub (aB p) (Box.div (unitB bits) (pivotB p bits arm k))
def costB (arm : Bool) (k : ℕ) : Box :=
  let y := floorB p bits arm k
  Box.mul (pivotB p bits arm k)
    (Box.sub (Box.add (power 12 y p.n) (Box.mul (nB p) (Box.sub (aB p) y)))
      (power 12 (aB p) p.n))
def extrasB : Box := Box.add (sumK (costB p bits false) 18) (sumK (costB p bits true) 18)
def otherB : Box := Box.sub one (p0B p)
def tailsB : Box := Box.add (tailB p false) (tailB p true)
def lostB : Box := Box.add (Box.add (Box.mul (posB p) (otherB p))
    (Box.mul (nat 36) (unitB bits))) (tailsB p)

def gapB : Box := Box.sub (p0B p) (lostB p bits)

/-- R_β(1+t), using the same binary power circuit as for the floor term. -/
def remB (t : Box) : Box :=
  Box.sub (power 12 (Box.add one t) p.n) (Box.add one (Box.mul (nB p) t))
def baseB : Box := remB p (posB p)
def centerB : Box := Box.mul (p0B p) (remB p (Box.div (lostB p bits) (p0B p)))

def totalB : Box :=
  Box.add (Box.add (Box.mul (otherB p) (baseB p)) (extrasB p bits))
    (Box.add (Box.mul (nat (p.n - 1)) (tailsB p)) (centerB p bits))

theorem n_val : (nB p).val = p.n := nat_val _
theorem unit_val : (unitB bits).val = grid bits := by
  rw [unitB, frac_val, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]; rfl

theorem a_val (h : (toWindow p).Valid p.n) : (aB p).val = 1 - (toWindow p).pos := by
  rw [aB, sub_val, one_val, pos_val p h, max_eq_right (sub_nonneg.2 h.pos1.le)]
theorem other_val (h : (toWindow p).Valid p.n) : (otherB p).val = other (toWindow p) := by
  rw [otherB, sub_val, one_val, p0_val p h, max_eq_right (sub_nonneg.2 h.p01)]
  rfl
theorem tails_val (h : (toWindow p).Valid p.n) : (tailsB p).val = tails (toWindow p) := by
  rw [tailsB, add_val, tail_val p false h, tail_val p true h]
  rfl
theorem lost_val (h : (toWindow p).Valid p.n) :
    (lostB p bits).val = lost bits (toWindow p) := by
  simp only [lostB, add_val, mul_val, nat_val, other_val p h, unit_val, tails_val p h,
    Nat.cast_ofNat, pos_val p h, lost]

theorem rem_val (hn : p.n < 2 ^ 12) (hn2 : 2 ≤ p.n) (t : Box) :
    (remB p t).val = rem p.n (1 + t.val) := by
  rw [remB, sub_val, power_val 12 _ _ hn, add_val, add_val, one_val, mul_val, n_val]
  have he : (1 + t.val) ^ p.n - (1 + p.n * t.val) = rem p.n (1 + t.val) := by
    unfold rem
    ring
  rw [he, max_eq_right (rem_nonneg hn2 t.nonneg)]

theorem base_val (h : (toWindow p).Valid p.n) (hn : p.n < 2 ^ 12) :
    (baseB p).val = rem p.n (1 + (toWindow p).pos) := by
  rw [baseB, rem_val p hn h.n2, pos_val p h]

theorem center_val (h : (toWindow p).Valid p.n) (hn : p.n < 2 ^ 12) :
    (centerB p bits).val =
      (toWindow p).p0 * rem p.n (1 + lost bits (toWindow p) / (toWindow p).p0) := by
  rw [centerB, mul_val, rem_val p hn h.n2, quotient_val, lost_val p bits h, p0_val p h]

theorem cost_val (hn : p.n < 2 ^ 12) (h : (toWindow p).Valid p.n) (arm : Bool) (k : ℕ) :
    (costB p bits arm k).val = cost p.n bits (toWindow p) arm k := by
  simp only [costB, floorB, pivotB, mul_val, add_val, sub_val, quotient_val, bmin_val, bmax_val,
    power_val 12 _ _ hn, a_val p h, unit_val, n_val, hiK_val p arm k h, loK_val p arm k h]
  exact (increment_eq (n := p.n) (grid_nonneg bits) (sub_pos.mpr h.pos1)
    (sub_le_self _ h.pos0.le) (show 0 < (toWindow p).loK arm k from mul_pos h.low0 (Real.exp_pos _))
    (show 0 < (toWindow p).hiK arm k from mul_pos h.high0 (Real.exp_pos _))).symm

theorem extras_val (hn : p.n < 2 ^ 12) (h : (toWindow p).Valid p.n) :
    (extrasB p bits).val = extras p.n bits (toWindow p) := by
  simp only [extrasB, add_val, sumK18, cost_val p bits hn h, extras]

theorem total_val (h : (toWindow p).Valid p.n) (hn : p.n < 2 ^ 12) :
    (totalB p bits).val = total p.n bits (toWindow p) := by
  have hn2 := h.n2
  simp only [totalB, add_val, mul_val, nat_val, base_val p h hn, center_val p bits h hn,
    extras_val p bits hn h, other_val p h, tails_val p h,
    Nat.cast_sub (show 1 ≤ p.n by omega), Nat.cast_one, total]

end Circuit

open Circuit

/-- Check E < p₀ and the strict inequality in the paper's leaf-box test. -/
def check (bits d : ℕ) (p : In) : Bool :=
  valid p && (decide (p.n < 2 ^ 12) &&
  ((gapB p bits).valid && (decide (0 < (gapB p bits).low) &&
  ((totalB p bits).valid && decide ((totalB p bits).high * 2 ^ 81 < (p.n - 1) * d * boxScale)))))

theorem check_sound (bits d : ℕ) (p : In) (h : check bits d p = true) :
    (toWindow p).Valid p.n ∧ (toWindow p).vl = (p.vl : ℝ) / 2 ^ 90 ∧
    (toWindow p).vh = (p.vh : ℝ) / 2 ^ 90 ∧ (toWindow p).dl = (p.dl : ℝ) / 2 ^ 40 ∧
    (toWindow p).dh = (p.dh : ℝ) / 2 ^ 40 ∧
    lost bits (toWindow p) < (toWindow p).p0 ∧
    total p.n bits (toWindow p) < (p.n - 1 : ℝ) * ((d : ℝ) / 2 ^ 81) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hcheck, hn, gv, gpos, tv, tmax⟩ := h

  obtain ⟨hc, evl, evh, edl, edh⟩ := valid_sound p hcheck
  have hgap : lost bits (toWindow p) < (toWindow p).p0 := by
    have he := sub_pos_of _ _ gv gpos
    rw [lost_val p bits hc, p0_val p hc] at he
    exact sub_pos.mp he
  refine ⟨hc, evl, evh, edl, edh, hgap, ?_⟩
  rw [← total_val p bits hc hn]
  refine ((totalB p bits).encloses tv).2.trans_lt ?_
  have hn2 := hc.n2
  have hm : ((totalB p bits).high : ℝ) * 2 ^ 81 <
      (((p.n - 1 : ℕ) : ℝ) * d * boxScale) := by exact_mod_cast tmax
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hm
  rw [← mul_div_assoc, div_lt_div_iff₀ boxScale_posR (by positivity)]
  exact hm

/-- The reserved field of the shared input structure is ignored by C.4. -/
def envelopeLimit : ℕ := 1000000

def checkTree (n bits d : ℕ) : Tree → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf, vl, vh, dl, dh => check bits d ⟨n, envelopeLimit, vl, vh, dl, dh⟩
  | .splitV l r, vl, vh, dl, dh =>
    checkTree n bits d l vl ((vl + vh) / 2) dl dh &&
    checkTree n bits d r ((vl + vh) / 2) vh dl dh
  | .splitD l r, vl, vh, dl, dh =>
    checkTree n bits d l vl vh dl ((dl + dh) / 2) &&
    checkTree n bits d r vl vh ((dl + dh) / 2) dh

/-- Every path through the bisection contains the respective point. -/
theorem checkTree_sound (n bits d : ℕ) (t : Tree) (vl vh dl dh : ℕ)
    (h : checkTree n bits d t vl vh dl dh = true)
    {v c : ℝ} {m : ℤ} {q : ℤ → ℝ}
    (h1 : (vl : ℝ) / 2 ^ 90 ≤ v) (h2 : v ≤ (vh : ℝ) / 2 ^ 90)
    (h3 : (dl : ℝ) / 2 ^ 40 ≤ |c - m|) (h4 : |c - m| ≤ (dh : ℝ) / 2 ^ 40)
    (hq : Distribution bits c v m q) :
    likMoment (n : ℝ) q (discreteGaussian c v) < 1 + (n - 1 : ℝ) * ((d : ℝ) / 2 ^ 81) := by
  induction t generalizing vl vh dl dh with
  | leaf =>
    obtain ⟨hc, evl, evh, edl, edh, hg, ht⟩ :=
      check_sound bits d ⟨n, envelopeLimit, vl, vh, dl, dh⟩ h
    refine (box_moment hc ?_ ?_ hq hg).trans_lt (add_lt_add_right ht _)
    · rw [evl, evh]; exact ⟨h1, h2⟩
    · rw [edl, edh]; exact ⟨h3, h4⟩
  | splitV l r il ir =>
    simp only [checkTree, Bool.and_eq_true] at h
    rcases le_total v ((((vl + vh) / 2 : ℕ) : ℝ) / 2 ^ 90) with hm | hm
    · exact il _ _ _ _ h.1 h1 hm h3 h4
    · exact ir _ _ _ _ h.2 hm h2 h3 h4
  | splitD l r il ir =>
    simp only [checkTree, Bool.and_eq_true] at h
    rcases le_total |c - m| ((((dl + dh) / 2 : ℕ) : ℝ) / 2 ^ 40) with hm | hm
    · exact il _ _ _ _ h.1 h1 h2 h3 hm
    · exact ir _ _ _ _ h.2 h1 h2 hm h4

def root (deg : Degree) (bits d : ℕ) (tree : Tree) : Bool :=
  checkTree (betaN deg) bits d tree ((isigmaBounds deg).1 * 2 ^ 26)
    ((isigmaBounds deg).2 * 2 ^ 26) 0 (2 ^ 39)

theorem root_sound {deg : Degree} {bits d : ℕ} {tree : Tree}
    (h : root deg bits d tree = true) {c v : ℝ} {m : ℤ} {q : ℤ → ℝ}
    (hv1 : ((isigmaBounds deg).1 : ℝ) / 2 ^ 64 ≤ v)
    (hv2 : v ≤ ((isigmaBounds deg).2 : ℝ) / 2 ^ 64)
    (hcm : |c - m| ≤ 1 / 2) (hq : Distribution bits c v m q) :
    likMoment (betaN deg : ℝ) q (discreteGaussian c v) <
      1 + ((betaN deg : ℝ) - 1) * ((d : ℝ) / 2 ^ 81) := by
  refine checkTree_sound _ _ _ _ _ _ _ _ h ?_ ?_ ?_ ?_ hq
  · push_cast; convert hv1 using 1; ring
  · push_cast; convert hv2 using 1; ring
  · simp
  · push_cast; convert hcm using 1; norm_num

end
end FalconQ64.Cert.FullMoment
