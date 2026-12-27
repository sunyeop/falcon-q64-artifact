/-
Corollary 1 from external generator operations to both translated Rust
expansion profiles. The scalar generator tests are arithmetic models.
The code calls in these conclusions come from the current Rust extraction.
-/
import FalconQ64.Math.FullExpansionRun
import FalconQ64.Refine.FullExpansionRegistration

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.DirectSigner (prepXof directCodeTables)
open FalconQ64.Math.FullExpansion (UnitModQ Admission Traversal ExactNormTest GeneratorDetCheck)
open FalconQ64.Math.FullExpansion.FFT (FixedRun FloatRun)
open FalconQ64.Refine.FullRust (KeyInput install)

variable {X : List ℕ → ℕ → ℕ} {n L : ℕ} {f g F G : Poly n}

/-- The prepared record and parsed runtime key are the ones used for
the causal traversal and the observed Rust sample-pair call. -/
def Expanded (X : List ℕ → ℕ → ℕ) (sk : Slice Std.U8) (f g F G : Poly n) : Prop :=
  ∃ t v key,
    Admission (prepXof X) Prepare.codeTables Refine.Tree.kappaCode
      (bytesOf sk.val) f g F G t ∧
    CodeSuccess sk n t v key ∧ prepareAndRead sk = ok (some key) ∧
    Traversal directCodeTables t f g F G ∧ ExecutableEstimate key t f g F G

theorem ExternalPrefix.exact_generator (hx : ExternalPrefix X) (sk : Slice Std.U8)
    (he : Encoded n (bytesOf sk.val) f g F) (hu : UnitModQ f)
    (hd : negMul f G - negMul g F = qConst n)
    (hF : ∀ i, |F i| ≤ 127) (hG : ∀ i, |G i| ≤ 127)
    (ht : ExactNormTest f g) : Expanded X sk f g F G :=
  hx.rust_centers sk he hu (Math.FullExpansion.keyCond_of_exact he.deg hd hF hG ht)

theorem ExternalPrefix.ntrugen (hx : ExternalPrefix X) (sk : Slice Std.U8)
    (he : Encoded n (bytesOf sk.val) f g F) (hu : UnitModQ f)
    (hi : Math.FullExpansion.Q32.Initial f g F G)
    (r : FixedRun f g L) (ht : ∑ p, r.S p ≤ 72251709809335 / 2 ^ 32) :
    Tmean n f g < 16822584 / 1000 ∧ Expanded X sk f g F G := by
  have h := r.ntrugen hi ht
  refine ⟨h, hx.rust_centers sk he hu ⟨hi.deg, hi.ntru, hi.boundF, hi.boundG, hi.norm_le, ?_⟩⟩
  norm_num [Tstar]
  linarith

theorem ExternalPrefix.reference (hx : ExternalPrefix X) (sk : Slice Std.U8)
    (he : Encoded n (bytesOf sk.val) f g F) (hu : UnitModQ f)
    (hi : Math.FullExpansion.Q32.Initial f g F G)
    (r : FloatRun f g L) (ht : r.measured < Math.FullExpansion.Binary64.cutoff) :
    Tmean n f g < 16822413 / 1000 ∧ Expanded X sk f g F G :=
  ⟨r.reference hi ht, hx.rust_centers sk he hu (r.keyCond hi ht)⟩

/-- FN-DSA generator, with no premise of coefficient encodability, correct
stored hash, exact determinant, FFT accuracy, or expansion success. The
tests are the ones on the external generator's operations and outputs. -/
theorem ExternalPrefix.fixed_generator (hx : ExternalPrefix X)
    (hn : n = 512 ∨ n = 1024)
    (hf : Math.FullExpansion.Secret.Thresholds f) (hg : Math.FullExpansion.Secret.Thresholds g)
    (hu : UnitModQ f) (hF : ∀ i, |F i| ≤ 127) (hG : ∀ i, |G i| ≤ 127)
    (hd : GeneratorDetCheck f g F G) (hs : sqNorm f + sqNorm g ≤ 16822)
    (r : FixedRun f g L) (ht : ∑ p, r.S p ≤ 72107278641426 / 2 ^ 32) :
    Tmean n f g < 16789 ∧
    ∃ x : KeyInput n X,
      x.f = f ∧ x.g = g ∧ x.F = F ∧ x.G = G ∧
      bytesOf x.raw.val = Math.FullExpansion.Secret.encode f g F
        (prepXof X (encodePublic (logn n) (List.ofFn (publicKey n f g))) 64) ∧
      Registered x (install hx.refines x) ∧
      prepareAndRead x.raw = ok (some (install hx.refines x).runtimeKey) ∧
      ∃ v, preparation.prepare_key_q64 x.raw = ok (some v) ∧
        signing.SigningKey.from_prepared v.slice = ok (some (install hx.refines x).runtimeKey) := by
  have hc := r.checks hn hf hg hu hF hG hd hs ht
  obtain ⟨x, pub, arr, h1, h2, h3, h4, hp, _, ha, hr, hi, _⟩ := hx.generated hc
  have he : Encoded n (bytesOf x.raw.val) f g F := by
    rw [← h1, ← h2, ← h3]
    exact x.encoded
  have h0 : Math.FullExpansion.Q32.Initial f g F G :=
    ⟨hn, Math.FullExpansion.generator_det_exact he hF hG hd, hF, hG, hs⟩
  obtain ⟨v, hv⟩ := hi.installed.code
  rw [ha, hp] at hr
  exact ⟨r.fndsa h0 ht, x, h1, h2, h3, h4, hr, hi, hi.read,
    v, hv.allocated, hv.reader v.slice rfl⟩

end FalconQ64.Refine.FullExpansion
