/-
Appendix D.2–3 and its applications to the center displacement.
The same expanded record certifies all levels and arbitrary integer
histories. The level recurrences supply the quadratic majorant.
-/
import FalconQ64.Math.FullExpansion

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.Walk (leafLevel)
open FalconQ64.Math.WalkError (wnorm)

variable {n : ℕ} {f g F G : Poly n} {S : Spec.Walk.Tables} {t : Storage.ExpandedKey}
  {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
  {raw : List ℕ} {q : ℕ → ℝ}

namespace Factor

open Matrix

/-- All estimates refer to the output of a single preparation. -/
structure Certificate (S : Spec.Walk.Tables) (t : Storage.ExpandedKey) (f g F G : Poly n) : Prop where
  key : KeyCond n f g F G
  factors : Estimate S t f g F G (leafLevel n)
  arithmetic : Round t n
  centers : Combined S t f g F G

theorem Certificate.gram (h : Certificate S t f g F G) :
    let L := leafLevel n
    let B := basis f g F G L
    let U := (ideal f g F G L).U
    B * Bᵀ = U * Matrix.diagonal (diagonalEntry f g L) * Uᵀ :=
  coefficient_gram h.key h.factors.size

/-- The paper's inequalities for every subtree and for the root. -/
theorem Certificate.on_close (h : Certificate S t f g F G) :
    let L := leafLevel n
    (∀ (b : Bool) (k d p : ℕ), k + d = L → p < 2 ^ d →
      let s := represented t n b k p
      opNorm (rescale s s (subD S t f g F G b k d p)) ≤ ξ n) ∧
    (let s := wordWidths t n L
     opNorm (rescale s s (wholeD S t f g F G L)) ≤ ξ n) :=
  ⟨fun b _ _ _ hkd hp => h.factors.inner_op b hkd hp, h.factors.whole_op⟩

/-- Appendix D.6, using the actual local errors of the two polynomial
runs. The affine all-history bound is a separate component of centers. -/
theorem Certificate.on_top (h : Certificate S t f g F G) (tg : Spec.Walk.Target) (z : Spec.Walk.History) :
    wnorm n (fixedWalk S t n tg z).leftIn ≤ topInput S t n tg z ∧
    Real.sqrt (CenterError.centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z) ≤
      topBound S t n (leafLevel n) tg z :=
  ⟨h.factors.input_bound h.key h.arithmetic tg z, h.factors.on_circuit h.key h.arithmetic tg z⟩

end Factor

/-- A reusable strengthening of an admitted expanded key. -/
theorem Admission.factor_certificate (ha : Admission xof tabs q raw f g F G t)
    (hx : Theorem1.SeedBytes xof) (hc : CertifiedTables tabs P S)
    (he : Encoded n raw f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    Factor.Certificate S t f g F G := by
  have ctx := Level.admission_context ha hx hc he hu hk
  exact ⟨hk, ctx.cert.factors, ctx.cert.arithmetic, ctx.cert.factors.combine ctx.theorem3⟩

/-- No admission, factor bounds, public-key hash match, or
all-history estimate is needed as an additional hypothesis. -/
theorem admission_and_factors (hx : Theorem1.SeedBytes xof) (hc : CertifiedTables tabs P S)
    (he : Encoded n raw f g F) (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    ∃ t, Admission xof tabs (Cert.Projection.kappaTrue S.slope) raw f g F G t ∧
      Factor.Certificate S t f g F G := by
  obtain ⟨t, ha, _⟩ := admission_and_centers hx hc he hu hk
  exact ⟨t, ha, ha.factor_certificate hx hc he hu hk⟩

end FalconQ64.Math.FullExpansion
