/-
Appendix A.7. Butterfly rounding with scalar binary64 operations in
source order. Inverse stages are left unscaled until the final power
of two division, as in the scalar norm calculation.
-/
import FalconQ64.Math.FullExpansionFloat

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Binary64
noncomputable section

open Q32 (Vec Perm radius radius_nonneg radius_sq length length_nonneg length_sq_radius
  length_perm length_dist length_sub length_forward forward forward_sub sqrt_m_le)

variable {m : ℕ}

/-- Cauchy–Schwarz converts a pairwise affine bound into a vector bound. -/
theorem length_affine {x y : Vec m} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ j, radius x j ≤ a * radius y j + b) :
    length x ≤ a * length y + Real.sqrt m * b := by
  have hsum : ∑ j, radius y j ≤ length y * Real.sqrt m := by
    have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (radius y) (fun _ => (1 : ℝ))
    rw [← length_sq_radius, Real.sqrt_sq (length_nonneg _)] at hh
    simpa using hh
  have h0 := length_nonneg y
  rw [← sq_le_sq₀ (length_nonneg x) (by positivity), length_sq_radius]
  calc
    ∑ j, radius x j ^ 2 ≤ ∑ j, (a ^ 2 * radius y j ^ 2 + (2 * a * b) * radius y j + b ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      convert pow_le_pow_left₀ (radius_nonneg _ _) (h j) 2 using 1
      ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← length_sq_radius, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, add_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * a * b by positivity)]

def FwdPair (t A B x y : ℂ) : Prop :=
  ∃ p, Product t B p ∧ RoundPair (A + p) x ∧ RoundPair (A - p) y

def InvPair (t A B x y : ℂ) : Prop :=
  ∃ d, RoundPair (A - B) d ∧ Product t d y ∧ RoundPair (A + B) x

private theorem dist3 {x y z : ℂ} : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)

theorem FwdPair.error {t w A B x y : ℂ} {r : ℝ}
    (h : FwdPair t A B x y) (hw : Root w t) (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) :
    ‖x - (A + w * B)‖ ≤ 30 * u * r + 12 * tiny ∧
    ‖y - (A - w * B)‖ ≤ 30 * u * r + 12 * tiny := by
  obtain ⟨p, hp, hx, hy⟩ := h
  have hu := u_pos
  have ht := tiny_pos
  have hr := (norm_nonneg B).trans hb
  have hh := hp.error hw
  have h1 : ‖p‖ ≤ 2 * r + 8 * tiny := by
    have h2 := norm_sub_norm_le p (w * B)
    rw [norm_mul, hw.1] at h2
    linarith [mul_le_mul (show 10 * u ≤ 1 by norm_num [u]) hb (norm_nonneg _) (by norm_num)]
  have h2 : ‖A + p‖ ≤ 3 * r + 8 * tiny := by linarith [norm_add_le A p]
  have h3 : ‖A - p‖ ≤ 3 * r + 8 * tiny := by linarith [norm_sub_le A p]
  have h4 : 2 * u * (3 * r + 8 * tiny) + 2 * tiny + (10 * u * ‖B‖ + 8 * tiny) ≤
      30 * u * r + 12 * tiny := by
    linarith [mul_le_mul_of_nonneg_left hb hu.le, mul_nonneg hu.le hr,
      mul_le_mul_of_nonneg_right (show 16 * u ≤ 2 by norm_num [u]) ht.le]
  constructor
  · apply (dist3 (y := A + p)).trans
    rw [add_sub_add_left_eq_sub]
    linarith [hx.error, mul_le_mul_of_nonneg_left h2 hu.le]
  · apply (dist3 (y := A - p)).trans
    rw [show A - p - (A - w * B) = -(p - w * B) by ring, norm_neg]
    linarith [hy.error, mul_le_mul_of_nonneg_left h3 hu.le]

theorem InvPair.error {t w A B x y : ℂ} {r : ℝ}
    (h : InvPair t A B x y) (hw : Root w t) (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) :
    ‖x - (A + B)‖ ≤ 30 * u * r + 12 * tiny ∧
    ‖y - w * (A - B)‖ ≤ 30 * u * r + 12 * tiny := by
  obtain ⟨d, hd, hy, hx⟩ := h
  have hu := u_pos
  have ht := tiny_pos
  have hr := (norm_nonneg B).trans hb
  have h1 : ‖A - B‖ ≤ 2 * r := by linarith [norm_sub_le A B]
  have h2 : ‖A + B‖ ≤ 2 * r := by linarith [norm_add_le A B]
  have hd' : ‖d - (A - B)‖ ≤ 4 * u * r + 2 * tiny := by
    linarith [hd.error, mul_le_mul_of_nonneg_left h1 hu.le]
  have h3 : ‖d‖ ≤ 5 / 2 * r + 2 * tiny := by
    linarith [norm_sub_norm_le d (A - B),
      mul_le_mul_of_nonneg_right (show 4 * u ≤ 1 / 2 by norm_num [u]) hr]
  constructor
  · linarith [hx.error, mul_le_mul_of_nonneg_left h2 hu.le, mul_nonneg hu.le hr]
  · apply (dist3 (y := w * d)).trans
    rw [← mul_sub, norm_mul, hw.1]
    linarith [hy.error hw, mul_le_mul_of_nonneg_left h3 hu.le, mul_nonneg hu.le hr,
      mul_le_mul_of_nonneg_right (show 20 * u ≤ 2 by norm_num [u]) ht.le]

def inv (w : Fin m → ℂ) (x : Vec m) : Vec m :=
  fun p => if p.2 then x (p.1, true) + x (p.1, false)
           else w p.1 * (x (p.1, true) - x (p.1, false))

theorem length_inv (w : Fin m → ℂ) (hw : ∀ j, ‖w j‖ = 1) (x : Vec m) :
    length (inv w x) = Real.sqrt 2 * length x := by
  have he : inv w x = fun p => ((2 : ℝ) : ℂ) * Q32.inverse w x p := by
    funext p
    simp only [inv, Q32.inverse, Complex.ofReal_ofNat]
    split <;> ring
  rw [he, Q32.length_scale _ _ (by norm_num), Q32.length_inverse w hw]
  have hh : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith [congrArg (fun a : ℝ => a * length x) hh]

private theorem coord_radius (x : Vec m) (j : Fin m) :
    ‖x (j, true)‖ ≤ radius x j ∧ ‖x (j, false)‖ ≤ radius x j := by
  rw [← sq_le_sq₀ (norm_nonneg _) (radius_nonneg _ _),
    ← sq_le_sq₀ (norm_nonneg _) (radius_nonneg _ _), radius_sq]
  constructor <;> nlinarith [sq_nonneg ‖x (j, true)‖, sq_nonneg ‖x (j, false)‖]

private theorem pair_bound (x : Vec m) (j : Fin m) (c : ℝ) (hc : 0 ≤ c)
    (h : ‖x (j, true)‖ ≤ c ∧ ‖x (j, false)‖ ≤ c) :
    radius x j ≤ 2 * c := by
  rw [← sq_le_sq₀ (radius_nonneg _ _) (by positivity), radius_sq]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h.1 2,
    pow_le_pow_left₀ (norm_nonneg _) h.2 2, sq_nonneg c]

def loss : ℝ := 64 * u
def additive : ℝ := 1024 * tiny

private theorem round_budget (X δ : Vec m) (hm : m ≤ 512)
    (h : ∀ j, ‖δ (j, true)‖ ≤ 30 * u * radius X j + 12 * tiny ∧
              ‖δ (j, false)‖ ≤ 30 * u * radius X j + 12 * tiny) :
    length δ ≤ Real.sqrt 2 * loss * length X + additive := by
  have ht := tiny_pos
  have hu := u_pos
  have hh : ∀ j, radius δ j ≤ 60 * u * radius X j + 24 * tiny := by
    intro j
    have hr := radius_nonneg X j
    apply (pair_bound _ _ _ (by positivity) (h j)).trans
    linarith
  apply (length_affine (by positivity) (by positivity) hh).trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (length_nonneg _)
    have hs : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    unfold loss
    linarith [mul_le_mul_of_nonneg_right hs hu.le]
  · unfold additive
    linarith [mul_le_mul_of_nonneg_right (sqrt_m_le hm) ht.le]

def FwdStep (x y X Y : Vec m) : Prop :=
  ∃ (ei eo : Perm m) (w t : Fin m → ℂ), (∀ j, Root (w j) (t j)) ∧
    y ∘ eo = forward w (x ∘ ei) ∧
    ∀ j, FwdPair (t j) (X (ei (j, true))) (X (ei (j, false)))
      (Y (eo (j, true))) (Y (eo (j, false)))

def InvStep (X Y : Vec m) : Prop :=
  ∃ (ei eo : Perm m) (w t : Fin m → ℂ), (∀ j, Root (w j) (t j)) ∧
    ∀ j, InvPair (t j) (X (ei (j, true))) (X (ei (j, false)))
      (Y (eo (j, true))) (Y (eo (j, false)))

theorem FwdStep.bounds {x y X Y : Vec m} (hs : FwdStep x y X Y) (hm : m ≤ 512) :
    length y = Real.sqrt 2 * length x ∧
    length (Y - y) ≤ Real.sqrt 2 * loss * length X + additive +
      Real.sqrt 2 * length (X - x) := by
  obtain ⟨ei, eo, w, t, hw, hy, h⟩ := hs
  have h1 : ∀ j, ‖w j‖ = 1 := fun j => (hw j).1
  constructor
  · rw [← length_perm y eo, hy, length_forward w h1, length_perm]
  have h2 := round_budget (X ∘ ei) (Y ∘ eo - forward w (X ∘ ei)) hm
    (fun j => (h j).error (hw j) (coord_radius (X ∘ ei) j).1 (coord_radius (X ∘ ei) j).2)
  rw [length_perm X ei] at h2
  rw [← length_perm (Y - y) eo]
  change length (Y ∘ eo - y ∘ eo) ≤ _
  rw [hy]
  refine (length_dist _ (forward w (X ∘ ei)) _).trans (add_le_add h2 ?_)
  rw [forward_sub, length_forward w h1]
  change Real.sqrt 2 * length ((X - x) ∘ ei) ≤ _
  rw [length_perm]

theorem InvStep.lower {X Y : Vec m} (hs : InvStep X Y) (hm : m ≤ 512) :
    Real.sqrt 2 * (1 - loss) * length X - additive ≤ length Y := by
  obtain ⟨ei, eo, w, t, hw, h⟩ := hs
  have h1 : ∀ j, ‖w j‖ = 1 := fun j => (hw j).1
  have h2 := round_budget (X ∘ ei) (Y ∘ eo - inv w (X ∘ ei)) hm
    (fun j => (h j).error (hw j) (coord_radius (X ∘ ei) j).1 (coord_radius (X ∘ ei) j).2)
  have h3 := length_sub (inv w (X ∘ ei)) (Y ∘ eo)
  have he : length (inv w (X ∘ ei) - Y ∘ eo) = length (Y ∘ eo - inv w (X ∘ ei)) := by
    simp only [length, Pi.sub_apply, norm_sub_rev (inv _ _ _) ((Y ∘ eo) _)]
  rw [he, length_inv w h1, length_perm, length_perm] at h3
  rw [length_perm X ei] at h2
  linarith

end
end FalconQ64.Math.FullExpansion.Binary64
