/-
Corollary 1. The arithmetic hypotheses and generator tests give the
actual encoded key conditions. The sampler output thresholds are used
to show that packing the private polynomials loses no information.
-/
import FalconQ64.Math.FullExpansionEncoding
import FalconQ64.Math.FullExpansion

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain FalconQ64.Spec.Expand

variable {n : ℕ} {f g F G : Poly n} {hash : List ℕ}

/-- External generator assumptions. The target key condition and the
accuracy of the norm computation are consequences, not inputs. -/
structure GeneratorChecks (f g F G : Poly n) : Prop where
  degree : n = 512 ∨ n = 1024
  f_count : Secret.Thresholds f
  g_count : Secret.Thresholds g
  unit : UnitModQ f
  boundF : ∀ i, |F i| ≤ 127
  boundG : ∀ i, |G i| ≤ 127
  determinant : GeneratorDetCheck f g F G
  norm : sqNorm f + sqNorm g ≤ 16822
  test : ∃ t : Q32.Trace f g, t.Accepts Q32.fndsaCut

/-- Expansion copies the generator's 64 bytes even before the signing
experiment stipulates how the public-key hash is computed. -/
structure FixedGenerator (f g F G : Poly n) (hash : List ℕ) : Prop
    extends GeneratorChecks f g F G where
  hash_length : hash.length = 64
  hash_bytes : ∀ x ∈ hash, x < 256

namespace FixedGenerator

variable (h : FixedGenerator f g F G hash)

include h in
theorem encoded : Encoded n (Secret.encode f g F hash) f g F :=
  Secret.encoded h.degree (Secret.thresholds_fit h.f_count) (Secret.thresholds_fit h.g_count)
    h.boundF h.hash_length h.hash_bytes

include h in
theorem conditions : KeyCond n f g F G := by
  obtain ⟨t, ht⟩ := h.test
  exact Q32.keyCond_of_test h.encoded h.boundF h.boundG h.determinant h.norm t (.inl ht)

include h in
theorem valid : Valid (Secret.encode f g F hash) :=
  ⟨n, f, g, F, G, h.encoded, h.unit, h.conditions⟩

include h in
theorem admission {xof : Xof} {tabs : Tables} {P : ℕ → ℤ} {S : Spec.Walk.Tables}
    (hX : Theorem1.SeedBytes xof) (hc : CertifiedTables tabs P S) :
    ∃ t, Admission xof tabs (Cert.Projection.kappaTrue S.slope)
        (Secret.encode f g F hash) f g F G t ∧
      t.hashPub = hash ∧ CenterEstimate S t f g F G := by
  obtain ⟨t, ha, he⟩ := admission_and_centers hX hc h.encoded h.unit h.conditions
  exact ⟨t, ha, ha.guarantee.hashPub_eq.trans (Secret.hash_eq _ _ _ _), he⟩

end FixedGenerator

end FalconQ64.Math.FullExpansion
