import FalconQ64.Spec.UnboundedHash
import FalconQ64.Refine.StreamAux
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

open Aeneas Aeneas.Std Result MeasureTheory falcon_scalar
open FalconQ64.Spec.SignLoop

namespace FalconQ64.Refine.StreamAux

/-- For each terminating stream, the translated Rust loop returns its first `n` accepted
coefficients. The prefix used in the proof depends on this stream. -/
theorem hash_to_point_unbounded_spec (r : shake.Shake256Reader) (f : ℕ → ℕ)
    (hr : ∀ k, FalconQ64.Spec.DirectSigner.Streams k r f)
    (target : Slice Std.I16) {c : List ℕ} (hc : hashToPointUnbounded target.length f = some c) :
    ∃ v : Slice Std.I16, signing.hash_to_point r target = ok v ∧ v.length = target.length ∧
      v.val.map (·.val) = c.map fun x : ℕ => (x : ℤ) := by
  obtain ⟨k, hk⟩ := hashToPointUnbounded_some_iff.mp hc
  exact hash_to_point_spec r f hr target k c hk

/-- An almost-sure termination result for target streams lifts to the translated loop for
every reader delivering the stream. This does not assert that every stream has a SHAKE reader. -/
theorem ae_hash_to_point_unbounded_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : Ω → ℕ → ℕ) (target : Slice Std.I16) (ht : ∀ᵐ ω ∂P, HashTerminates target.length (f ω)) :
    ∀ᵐ ω ∂P, ∀ r : shake.Shake256Reader, (∀ k, FalconQ64.Spec.DirectSigner.Streams k r (f ω)) →
      ∃ c v, hashToPointUnbounded target.length (f ω) = some c ∧
        signing.hash_to_point r target = ok v ∧ v.length = target.length ∧
        v.val.map (·.val) = c.map fun x : ℕ => (x : ℤ) := by
  filter_upwards [ht] with ω hω
  intro r hr
  obtain ⟨k, c, hk⟩ := hω
  have hc := hashToPointUnbounded_eq_of_some hk
  obtain ⟨v, hv⟩ := hash_to_point_unbounded_spec r _ hr target hc
  exact ⟨c, v, hc, hv⟩

end FalconQ64.Refine.StreamAux
