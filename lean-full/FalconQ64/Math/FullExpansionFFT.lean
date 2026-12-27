/-
From coefficient pairs to the frequency magnitudes used in Appendix A.7.
This layout uses the table order certified in Math.Spectrum. A stage
consists of the two permutations proved in FullExpansionLayout and the
specified forward butterfly. No transform-accuracy premise is used.
-/
import FalconQ64.Math.FullExpansionLayout
import FalconQ64.Math.FullExpansionFreq
import FalconQ64.Math.FullExpansionButterfly
import FalconQ64.Math.IdealGeometry

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.FFT
noncomputable section

open FalconQ64.Spec.KeyDomain
open FalconQ64.Math.IdealGeometry (ig_rootK ig_rootK_succ ig_rootK_sq ig_bitRev_even ig_bitRev_odd)
open FalconQ64.Math.Spectrum (lanePoly extend lanePoly_split lanePoly_extend slotRoot slotDiag
  zeta_facts kOf jOfK)
open Q32 (Vec Perm forward freq radius radius_sq radius_nonneg freq_sq Fourier)

variable {n m k L : ℕ}

def twiddle (k : ℕ) (j : Fin m) : ℂ := Spectrum.omega (2 ^ k + slot (2 ^ k) j)

theorem twiddle_norm (k : ℕ) (j : Fin m) : ‖twiddle k j‖ = 1 := Spectrum.norm_omega _

/-- Separating even and odd terms at each level yields the exact tree
sub-polynomial. There are 2^k slots per lane after stage k. -/
def ev (a : Poly n) (L k p s : ℕ) : ℂ :=
  lanePoly (extend a) (bitRev (L - k) p) (2 ^ (L - k)) (2 ^ (k+1)) (ig_rootK k s)

theorem ev_next (hL : L ≤ 9) (hk : k < L) (a : Poly n) (p s : ℕ) (hs : s < 2 ^ k) :
    ev a L (k+1) p (2*s) = ev a L k (2*p) s +
      Spectrum.omega (2 ^ k + s) * ev a L k (2*p+1) s ∧
    ev a L (k+1) p (2*s + 1) = ev a L k (2*p) s -
      Spectrum.omega (2 ^ k + s) * ev a L k (2*p+1) s := by
  have h1 : L - k = L - (k + 1) + 1 := by omega
  have h2 : 2 ^ (L - k) = 2 * 2 ^ (L - (k+1)) := by rw [h1, pow_succ']
  have he : bitRev (L-k) (2*p) = bitRev (L-(k+1)) p := by rw [h1, ig_bitRev_even]
  have ho : bitRev (L-k) (2*p+1) = bitRev (L-(k+1)) p + 2 ^ (L-(k+1)) := by
    rw [h1, ig_bitRev_odd, add_comm]
  have h3 : 2 ^ (k+1+1) = 2 * 2 ^ (k+1) := pow_succ' _ _
  have h4 := ig_rootK_sq k s (by omega) hs
  obtain ⟨he', ho'⟩ := ig_rootK_succ k s
  unfold ev
  rw [he, ho, h2, h3, he', ho', lanePoly_split, lanePoly_split _ _ _ _ (-_),
    neg_sq, h4, neg_mul, sub_eq_add_neg]
  exact ⟨rfl, rfl⟩

/-- Each complex scalar initially packs one even/odd lane of the input.
The second coefficient is offset by n/2 for either polynomial. -/
def initial (f g : Poly n) (L : ℕ) : Vec (n/2) := fun p =>
  let a := extend (if p.2 then f else g)
  let j := bitRev L p.1
  ⟨a j, a (j + 2 ^ L)⟩

def level (f g : Poly n) (L k : ℕ) : Vec (n/2) := fun p =>
  ev (if p.2 then f else g) L k (p.1.val / 2 ^ k) (p.1.val % 2 ^ k)

theorem level_zero (f g : Poly n) (L : ℕ) : level f g L 0 = initial f g L := by
  funext p
  simp only [level, ev, initial, pow_zero, Nat.div_one, Nat.sub_zero,
    ig_rootK, ↓reduceIte, lanePoly, show (2 : ℕ) ^ (0+1) = 2 by decide]
  apply Complex.ext <;> simp [Finset.sum_range_succ]

/-- The exact sequence starts at coefficient pairs and takes only an
addition, a subtraction and a multiplication by the indicated root. -/
theorem level_step (f g : Poly n) (hm : n/2 = 2 ^ L) (hL : L ≤ 9) (hk : k < L) :
    level f g L (k+1) ∘ outputs hm (by omega) =
      forward (twiddle k) (level f g L k ∘ inputs hm hk) := by
  funext ⟨j, b⟩
  obtain ⟨hp, hm'⟩ := ev_next hL hk (if side j then f else g)
    (lane (2 ^ k) j) (slot (2 ^ k) j) (slot_lt (by positivity) _)
  have hpow : (2 : ℕ) ^ (k+1) = 2 * 2 ^ k := pow_succ' _ _
  have hd : (0 : ℕ) < 2 ^ k := by positivity
  cases b
  · simp only [Function.comp_apply, forward, Bool.false_eq_true, ↓reduceIte,
      level, inputs, outputs, place_side, place_val, hpow, div_out hd, mod_out hd,
      div_index hd, mod_index hd, bit, add_zero, twiddle]
    exact hm'
  · simp only [Function.comp_apply, forward, Bool.false_eq_true, ↓reduceIte,
      level, inputs, outputs, place_side, place_val, hpow, div_out hd, mod_out hd,
      div_index hd, mod_index hd, bit, add_zero, twiddle]
    exact hp

theorem count (hm : n/2 = 2 ^ L) (hn : n = 512 ∨ n = 1024) :
    0 < L ∧ L ≤ 9 ∧ 2 ^ (L+1) = n := by
  have h1 : 2 ^ L ≤ (2 : ℕ) ^ 9 := by rw [← hm]; omega
  refine ⟨Nat.pos_of_ne_zero (by intro h; rw [h, pow_zero] at hm; omega),
    (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp h1, ?_⟩
  rw [pow_succ, ← hm]
  omega

theorem value (f g : Poly n) (hm : n/2 = 2 ^ L) (hn : n = 512 ∨ n = 1024)
    (p : Fin (n/2) × Bool) :
    level f g L L p = eval (if p.2 then f else g) (slotRoot n p.1) := by
  obtain ⟨h1, _, he⟩ := count hm hn
  have hz : p.1.val < 2 ^ L := by rw [← hm]; exact p.1.isLt
  rw [level, Nat.div_eq_of_lt hz, Nat.mod_eq_of_lt hz, ev, Nat.sub_self, pow_zero, he,
    ig_rootK, ite_eq_right h1.ne', ← hm, show bitRev 0 0 = 0 by rfl, lanePoly_extend]
  rfl

private def order (hn : n = 512 ∨ n = 1024) : Equiv.Perm (Fin (n/2)) where
  toFun j := ⟨kOf n j, (zeta_facts n hn j j.isLt).2.1⟩
  invFun j := ⟨jOfK n j, (zeta_facts n hn j j.isLt).2.2.2.2.2.1⟩
  left_inv j := Fin.ext (zeta_facts n hn j j.isLt).2.2.1
  right_inv j := Fin.ext (zeta_facts n hn j j.isLt).2.2.2.2.2.2

theorem fourier (f g : Poly n) (hm : n/2 = 2 ^ L) (hn : n = 512 ∨ n = 1024) :
    Fourier f g (level f g L L) := by
  refine ⟨order hn, fun j => ?_⟩
  rw [← sq_eq_sq₀ (radius_nonneg _ _) (radius_nonneg _ _), freq_sq, radius_sq,
    value f g hm hn, value f g hm hn]
  simp only [Bool.false_eq_true, ↓reduceIte, Complex.sq_norm]
  exact Spectrum.slotDiag_kOf hn f g _ j.isLt

end
end FalconQ64.Math.FullExpansion.FFT
