/-
Every path lying in the 18.5 support of the two current samplers.
The comparison of all heights uses the actual profile, with its own
left input, not a second evaluation of walk on another history.
-/
import FalconQ64.Math.FullExpansionLevelMaximum

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (residualNorm)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

def Within (c z : ℤ) := |(z:ℝ) - (c:ℝ)/2^64| ≤ 37/2

def InSupport (S : Tables) (t : ExpandedKey) (tg : Target) (z : History) :=
  ∀ i < 2*t.n, Within ((cFx S t tg z).getD i 0) (z i)

def maxNorm (n : ℕ) := 15 * Real.sqrt n

theorem maxNorm_nonneg (n : ℕ) : 0 ≤ maxNorm n := by unfold maxNorm; positivity

structure Safe (k : ℕ) (a : Profile) : Prop where
  U : ∀ i ≤ k, (a i).U < 2^16
  T : ∀ i ≤ k, (a i).T < 2^20

theorem Safe.below {a b : Profile} (hb : Safe k b) (ha : Below k a b) : Safe k a :=
  ⟨fun i hi => (ha.U i hi).trans_lt (hb.U i hi), fun i hi => (ha.T i hi).trans_lt (hb.T i hi)⟩

theorem safe_ceiling (hn : n = 512 ∨ n = 1024) :
    Safe (leafLevel n) (left n (leafLevel n) 1 (maxNorm n) (maxNorm n)) :=
  ⟨fun i hi => (Bounds.ranges_sound n hn i hi).1, fun i hi => (Bounds.ranges_sound n hn i hi).2⟩

variable {tg : Target}

theorem Context.residual_lt (h : Context S t f g F G) (hz : InSupport S t tg z)
    (i : ℕ) (hi : i < 2*n) : |stdResidual S t tg z i| < 15 := by
  have hs : 127/100 ≤ storedSigma t i := by
    rw [storedSigma,h.cert.factors.degree]
    exact (h.sigma _ (stepSlot_lt n i (by have := h.cert.key.deg; omega) hi)).1
  have hd : 0 < storedSigma t i := by linarith
  have hx := hz i (by rwa [h.cert.factors.degree])
  unfold Within at hx
  rw [stdResidual, abs_div, abs_of_pos hd, div_lt_iff₀ hd]
  exact hx.trans_lt (by linarith)

theorem Context.residual_le (h : Context S t f g F G) (hz : InSupport S t tg z)
    (a : ℕ) (ha : a ≤ n) : residualNorm S t n tg z a ≤ maxNorm n := by
  rw [residualNorm, Real.sqrt_le_left (maxNorm_nonneg _), maxNorm, mul_pow,
    Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (15 : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hb := h.residual_lt hz (a+i) (by have := Finset.mem_range.mp hi; omega)
      exact sq_le_of_abs hb.le
    _ = _ := by simp [mul_comm]

theorem Context.range (h : Context S t f g F G) (hz : InSupport S t tg z) :
    Safe (leafLevel n) (runR S t n tg z) ∧ Safe (leafLevel n) (runL S t n tg z) := by
  have a := safe_ceiling h.cert.key.deg
  have hr := h.residual_le hz 0 (Nat.zero_le n)
  have hl := h.residual_le hz n le_rfl
  have hb := pass_mono n (leafLevel n) zero_le_one (Real.sqrt_nonneg _) (le_refl 0)
    le_rfl hr (leftT_pos n (leafLevel n) zero_le_one (maxNorm_nonneg n))
  have hc := left_mono n (leafLevel n) zero_le_one (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    le_rfl hr hl
  exact ⟨(a.below hb).below (h.right_pass tg z), (a.below hc).below (h.left_pass tg z)⟩

theorem Context.left_cap (h : Context S t f g F G) (hz : InSupport S t tg z) :
    leftT n (leafLevel n) 1 (residualNorm S t n tg z 0) < 2^20 := by
  have hmax := (safe_ceiling h.cert.key.deg).T _ le_rfl
  have hm : leftT n (leafLevel n) 1 (maxNorm n) < 2^20 := (inputs_root ..).symm.trans_lt hmax
  exact (leftT_mono n (leafLevel n) zero_le_one (Real.sqrt_nonneg _) le_rfl
    (h.residual_le hz 0 (Nat.zero_le n))).trans_lt hm

end

end FalconQ64.Math.FullExpansion.Level
