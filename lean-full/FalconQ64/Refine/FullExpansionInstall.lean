/-
Register exactly the key read from the translated expansion. The choice
of a successful witness in FullRust.install does not affect the loaded
runtime key, its underlying expanded record, or the numerical guarantees.
-/
import FalconQ64.Refine.FullExpansionCenters
import FalconQ64.Refine.FullRustRegistration

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (directCodeTables prepXof)
open FalconQ64.Math.FullExpansion (Traversal)
open FalconQ64.Refine.FullRust (KeyInput Installed install install_spec)
open FalconQ64.Refine.RustForgery (PreparedKey)

variable {X : List ℕ → ℕ → ℕ} {n : ℕ}

/-- Both the byte vector and its parsed key are fixed by the raw slice. -/
theorem CodeSuccess.unique {sk : Slice Std.U8} {m : ℕ}
    {t u : Storage.ExpandedKey} {v w : alloc.vec.Vec Std.U8}
    {a b : signing.SigningKey}
    (ha : CodeSuccess sk n t v a) (hb : CodeSuccess sk m u w b) :
    v = w ∧ a = b := by
  have hv := Option.some.inj (Result.ok_injective (ha.allocated.symm.trans hb.allocated))
  subst w
  exact ⟨rfl, Option.some.inj (Result.ok_injective
    ((ha.reader v.slice rfl).symm.trans (hb.reader v.slice rfl)))⟩

/-- The proof of existence used for registration cannot select different
runtime bytes or an unrelated mathematical tree. -/
theorem installed_unique {x : KeyInput n X} {k k' : PreparedKey n}
    (hk : Installed x k) (hk' : Installed x k') :
    k.mathKey.t = k'.mathKey.t ∧ k.runtimeKey = k'.runtimeKey := by
  obtain ⟨v, ha⟩ := hk.code
  obtain ⟨w, hb⟩ := hk'.code
  exact ⟨Option.some.inj (hk.admission.prepared.symm.trans hk'.admission.prepared),
    (ha.unique hb).2⟩

structure Registered (x : KeyInput n X) (k : PreparedKey n) : Prop where
  installed : Installed x k
  read : prepareAndRead x.raw = ok (some k.runtimeKey)
  traversal : Traversal directCodeTables k.mathKey.t x.f x.g x.F x.G
  machine : ExecutableEstimate k.runtimeKey k.mathKey.t x.f x.g x.F x.G
  unique : ∀ k', Installed x k' → k.mathKey.t = k'.mathKey.t ∧ k.runtimeKey = k'.runtimeKey

/-- The signing experiments use the actual parsed key. Their registration
premise is supplied by the SHAKE primitive contract and the valid input. -/
theorem ExternalPrefix.installed (hx : ExternalPrefix X) (x : KeyInput n X) :
    Registered x (install hx.refines x) := by
  have h := install_spec hx.refines x
  obtain ⟨v, hc⟩ := h.code
  refine ⟨h, ?_, h.admission.traversal x.conditions h.centers,
    hc.executable (xof := prepXof X) hx.refines x.encoded x.unit x.conditions h.admission,
    fun _ hk => installed_unique h hk⟩
  unfold prepareAndRead
  rw [hc.allocated, bind_ok]
  exact hc.reader v.slice rfl

end FalconQ64.Refine.FullExpansion
