/-
D.7. The exact product of the fixed right return with the stored
root multiplier has no final-rounding term. This is the T_L - 2u
bound, before using the third evaluation.
-/
import FalconQ64.Math.FullExpansionLevelSubtree

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open Matrix
open FalconQ64.Math.FullExpansion.Factor (fixedWalk storedWalk residualNorm topInput
  plain first rightError resultError length length_add unit coefficients coefficients_sub
  M coefficients_M plain_gain parseval error_length)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

theorem Context.before_rounding (h : Context S t f g F G) (tg : Target) (z : History) :
    wnormR n (storedRoot t (toR (fixedWalk S t n tg z).right.ret)) + 2*uR ≤
      topInput S t n tg z := by
  let L := leafLevel n
  let A := fixedWalk S t n tg z
  let B := storedWalk S t n tg z
  have hn : n = 2^(L+1) := h.cert.factors.size
  have ht := h.cert.factors.degree
  have he : coefficients L (storedRoot t (toR A.right.ret)) =
      coefficients L B.leftIn + coefficients L (toR A.right.ret - B.right.ret) ᵥ* M n L t := by
    rw [coefficients_sub,sub_vecMul,coefficients_M hn ht,coefficients_M hn ht,
      show B.leftIn = storedRoot t B.right.ret by rfl]
    abel
  have hb := (length_add (unit L) (coefficients L B.leftIn)
    (coefficients L (toR A.right.ret - B.right.ret) ᵥ* M n L t)).trans
      (add_le_add (h.cert.factors.exact_input h.cert.key tg z)
        (plain_gain h.cert.key hn h.cert.factors.root _))
  rw [← he,error_length hn,parseval,← hn] at hb
  exact add_le_add hb le_rfl

theorem Context.exact_root (h : Context S t f g F G) (tg : Target) (z : History) :
    wnormR n (storedRoot t (toR (fixedWalk S t n tg z).right.ret)) ≤
      leftT n (leafLevel n) 1 (residualNorm S t n tg z 0) - 2*uR :=
  le_sub_iff_add_le.mpr ((h.before_rounding tg z).trans (h.input_bound tg z))

theorem Context.root_cap (h : Context S t f g F G) {tg : Target} (hz : InSupport S t tg z) :
    wnormR n (storedRoot t (toR (fixedWalk S t n tg z).right.ret)) < 2^20 := by
  refine (h.exact_root tg z).trans_lt ?_
  linarith only [unit_pos,h.left_cap hz]

def rootLimit (n : ℕ) := kappaM n * 2^20 * 2^128

theorem exact_component {r : ℝ} (a b : ℤ) (c d : ℤ) (h1 :
    |(a:ℝ)/2^64 * ((c:ℝ)/2^64) - (b:ℝ)/2^64 * ((d:ℝ)/2^64)| ≤ r)
    (h2 : |(a:ℝ)/2^64 * ((d:ℝ)/2^64) + (b:ℝ)/2^64 * ((c:ℝ)/2^64)| ≤ r) :
    |(a:ℝ)*c - b*d| ≤ r*2^128 ∧ |(a:ℝ)*d + b*c| ≤ r*2^128 := by
  have he : ∀ x y : ℝ, x/2^64 * (y/2^64) = x*y / 2^128 := by intros; ring
  rw [he,he,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^128)] at h1
  rw [he,he,← add_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^128)] at h2
  exact ⟨(div_le_iff₀ (by positivity)).mp h1,(div_le_iff₀ (by positivity)).mp h2⟩

theorem Context.root_component (h : Context S t f g F G) (hs : wnormR n (storedRoot t (toR x)) < 2^20)
    (i : ℕ) (hi : i < n/2) :
    let a := x i
    let b := x (n/2+i)
    let c := rootWord t i
    let d := rootWord t (n/2+i)
    |(a:ℝ)*c - b*d| ≤ rootLimit n ∧ |(a:ℝ)*d + b*c| ≤ rootLimit n := by
  have ht := h.cert.factors.degree
  have hq : 2*t.n = 4*(n/2) := by have := h.cert.key.deg; omega
  let w := fun j => ((rootWord t j : ℝ)/2^64, (rootWord t (t.n/2+j) : ℝ)/2^64)
  have hm : storedRoot t (toR x) = slotMul (4*(n/2)) w (toR x) := by unfold storedRoot; rw [hq]
  have hp (j : ℕ) (hj : j < n) :
      |storedRoot t (toR x) j| ≤ kappaM n * 2^20 :=
    (coord_le_kappa n (by omega) _ j hj).trans
      (mul_le_mul_of_nonneg_left hs.le (Real.sqrt_nonneg _))
  have h1 := hp i (by omega)
  have h2 := hp (n/2+i) (by omega)
  obtain ⟨e1,e2⟩ := slotMul_at (n/2) i hi w (toR x)
  rw [hm,e1] at h1
  rw [hm,e2] at h2
  unfold w at h1 h2
  rw [ht] at h1 h2
  exact exact_component (x i) (x (n/2+i)) (rootWord t i) (rootWord t (n/2+i)) h1 h2

end

end FalconQ64.Math.FullExpansion.Level
