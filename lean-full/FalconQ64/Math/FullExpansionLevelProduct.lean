/-
Appendix D.4. Specialize the slot arithmetic of WalkError.fxCorrect_error
to the sharper multiplier bound of D.3. Both swap cases use the same
estimate, including the pair immediately above the leaves.
-/
import FalconQ64.Math.FullExpansionLevelPass

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.Storage
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR)

noncomputable section

variable {S : Spec.Walk.Tables} {t : ExpandedKey} {n k d p q : ℕ} {f g F G : Poly n}

/-- The D.3 and root arithmetic estimates only. This record contains
no assertion about the pathwise error or the coefficients in Theorem 3. -/
structure Core (S : Spec.Walk.Tables) (t : ExpandedKey) (f g F G : Poly n) : Prop where
  key : Spec.KeyDomain.KeyCond n f g F G
  factors : Factor.Estimate S t f g F G (leafLevel n)
  arithmetic : Factor.Round t n

theorem Core.on_top (h : Core S t f g F G) (tg : Target) (z : History) :
    wnorm n (Factor.fixedWalk S t n tg z).leftIn ≤ Factor.topInput S t n tg z ∧
    Real.sqrt (CenterError.centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z) ≤
      Factor.topBound S t n (leafLevel n) tg z :=
  ⟨h.factors.input_bound h.key h.arithmetic tg z, h.factors.on_circuit h.key h.arithmetic tg z⟩

theorem product_slots (hq0 : 0 < q) {c : ℝ} (hl0 : 0 ≤ c)
    (hmult : ∀ i < q, (storedMult S t (4 * q) d p i).1 ^ 2 +
      (storedMult S t (4 * q) d p i).2 ^ 2 ≤ c ^ 2)
    (r : WalkPoly ℤ) (x : WalkPoly ℝ) :
    wdist (2 * q) (fxCorrect S t (4 * q) d p r) (storedCorrect S t (4 * q) d p (toR r)) ≤
        tauR * (1 + c) ∧
      wnormR (2 * q) (storedCorrect S t (4 * q) d p x) ≤ c * wnormR (2 * q) x := by
  have habs : ∀ v : ℝ, v ^ 2 ≤ c ^ 2 → |v| ≤ c := fun v hv => by
    have := Real.sqrt_le_sqrt hv
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hl0] at this
  have hmul : ∀ v e : ℝ, |v| ≤ c → |e| ≤ 1 / 2 → |v * e| ≤ c / 2 := by
    intro v e hv he
    rw [abs_mul]
    calc |v| * |e| ≤ c * (1 / 2) := mul_le_mul hv he (abs_nonneg _) hl0
      _ = c / 2 := by ring
  have e4 : 4 * q / 4 = q := by omega
  constructor
  · unfold wdist
    apply wnormR_le_of_slots q hq0 _ _ (by have := tauR_nonneg; positivity)
    intro k hk
    obtain ⟨a, b⟩ := fxCorrect_at S t q d p k hk r
    obtain ⟨c', d'⟩ := slotMul_at q k hk (storedMult S t (4 * q) d p) (toR r)
    have hm := hmult k hk
    simp only [storedCorrect]
    simp only [toR] at c' d' ⊢
    rw [a, b, c', d']
    simp only [fxCorrectSlot, cmul, storedMult, e4] at hm ⊢
    by_cases hsw : swapped S (q + k)
    · simp only [hsw, ↓reduceIte] at hm ⊢
      set v := nodeWord t d p k
      set alt := S.slope ((q + k) ^^^ 1)
      have hv : |(v : ℝ) / 2 ^ 64| ≤ c := habs _ ((le_add_of_nonneg_left (sq_nonneg _)).trans hm)
      obtain ⟨e1, he1, g1⟩ := rmul_real' (r k) alt
      obtain ⟨e3, he3, g3⟩ := rmul_real' (r (q + k)) alt
      obtain ⟨e2', he2, g2⟩ := rmul_real' (rmul (r k) alt - r (q + k)) v
      obtain ⟨e4', he4, g4⟩ := rmul_real' (rmul (r (q + k)) alt + r k) v
      refine le_trans (le_of_eq ?_) (corr_err ((v : ℝ) / 2 ^ 64 * e1) ((v : ℝ) / 2 ^ 64 * e3) e2' e4'
        c hl0 (hmul _ _ hv he1) (hmul _ _ hv he3) he2 he4)
      rw [g2, g4]; push_cast; rw [g1, g3]; ring
    · simp only [hsw, ↓reduceIte] at hm ⊢
      set v := nodeWord t d p k
      set s := S.slope (q + k)
      have hv : |(v : ℝ) / 2 ^ 64| ≤ c := habs _ ((le_add_of_nonneg_right (sq_nonneg _)).trans hm)
      obtain ⟨e1, he1, g1⟩ := rmul_real' (r (q + k)) s
      obtain ⟨e3, he3, g3⟩ := rmul_real' (r k) s
      obtain ⟨e2', he2, g2⟩ := rmul_real' (rmul (r (q + k)) s + r k) v
      obtain ⟨e4', he4, g4⟩ := rmul_real' (r (q + k) - rmul (r k) s) v
      have he3' : |-e3| ≤ 1 / 2 := by rwa [abs_neg]
      refine le_trans (le_of_eq ?_) (corr_err ((v : ℝ) / 2 ^ 64 * e1) ((v : ℝ) / 2 ^ 64 * (-e3)) e2' e4'
        c hl0 (hmul _ _ hv he1) (hmul _ _ hv he3') he2 he4)
      rw [g2, g4]; push_cast; rw [g1, g3]; ring
  · simp only [storedCorrect]
    apply wnormR_le_mul_of_slots q hq0 _ _ _ hl0
    intro k hk
    obtain ⟨c, d'⟩ := slotMul_at q k hk (storedMult S t (4 * q) d p) x
    rw [c, d']
    simp only [cmul]
    have hm := hmult k hk
    have e : (x k * (storedMult S t (4 * q) d p k).1 - x (q + k) * (storedMult S t (4 * q) d p k).2) ^ 2 +
        (x k * (storedMult S t (4 * q) d p k).2 + x (q + k) * (storedMult S t (4 * q) d p k).1) ^ 2 =
        ((storedMult S t (4 * q) d p k).1 ^ 2 + (storedMult S t (4 * q) d p k).2 ^ 2) *
          (x k ^ 2 + x (q + k) ^ 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hm (by positivity)

theorem size_at (h : Core S t f g F G)
    (hd : k+d = leafLevel n) : n / 2 ^ d = width k := by
  have hn := h.factors.size
  have he : n / 2 ^ d = 2 ^ (leafLevel n + 1) / 2 ^ d := congrArg (fun m => m / 2 ^ d) hn
  rw [he, Nat.pow_div (by omega) (by norm_num), show leafLevel n + 1 - d = k+1 by omega]
  rfl

theorem product (h : Core S t f g F G)
    (hd : k+1+d = leafLevel n) (hp : p < 2 ^ d) (r : WalkPoly ℤ) (x : WalkPoly ℝ) :
    wdist (width k) (fxCorrect S t (width (k+1)) d p r)
        (storedCorrect S t (width (k+1)) d p (toR r)) ≤ tauR * (1 + ell k) ∧
      wnormR (width k) (storedCorrect S t (width (k+1)) d p x) ≤ ell k * wnormR (width k) x := by
  have h₁ : width (k+1) = 4 * 2 ^ k := by unfold width; ring
  have h₂ : width k = 2 * 2 ^ k := by unfold width; ring
  rw [h₁,h₂]
  apply product_slots (by positivity) (ell_nonneg k)
  intro i hi
  have he := (size_at h hd).trans h₁
  have hb := (h.factors.nodes.each d p i (by omega) hp (by rw [he]; omega)).magnitude.le
  rw [size_at h hd] at hb
  change Node.size _ ≤ ell k at hb
  unfold Node.size at hb
  rw [h₁] at hb
  exact (Real.sqrt_le_iff.mp hb).2

theorem contract (h : Core S t f g F G)
    (hd : k+1+d = leafLevel n) : ell k < 1 := by
  apply Node.max_lt_one (by unfold width; positivity)
  rw [← size_at h hd]
  exact (Nat.div_le_self _ _).trans (by have := h.key.deg; omega)

end

end FalconQ64.Math.FullExpansion.Level
