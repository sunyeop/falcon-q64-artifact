/-
Appendix A.1 and Theorems 1–3. The reader may use either member of
each conjugate pair to check the two mean bounds. Preparation and
signing keep the frequency order used by the extracted code.
-/
import FalconQ64.Math.FullExpansionRepresentatives
import FalconQ64.Refine.FullExpansion
import FalconQ64.Refine.FullExpansionPrimitives
import FalconQ64.Refine.FullSlotLayout
import FalconQ64.Spec.DirectModel

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Spec.DirectSigner (directCodeTables prepXof)
open FalconQ64.Math.FullExpansion (Admission CenterEstimate UnitModQ)
open FalconQ64.Math.FullExpansion.Representatives (IsSystem S T)

variable {X : List ℕ → ℕ → ℕ} {ι : Type*} [Fintype ι]
  {n : ℕ} {z : ι → ℂ} {f g F G : Poly n}

/-- A change of representatives leaves the domain of the extracted
preparation theorem unchanged. The same expanded record determines
the reader's slots and controls the centers for every integer history. -/
theorem ExternalPrefix.admission_of_representatives (hp : ExternalPrefix X)
    (raw : Slice Std.U8) (hz : IsSystem n z) (hE : Encoded n (bytesOf raw.val) f g F)
    (hu : UnitModQ f) (hd : negMul f G - negMul g F = qConst n)
    (hF : ∀ i, |F i| ≤ 127) (hG : ∀ i, |G i| ≤ 127)
    (hS : S z f g ≤ 16822) (hT : T z f g ≤ 16823) :
    ∃ t v key,
      Admission (prepXof X) Prepare.codeTables Refine.Tree.kappaCode
        (bytesOf raw.val) f g F G t ∧
      CodeSuccess raw n t v key ∧ ReaderLayout key t (bytesOf v.val) ∧
      CenterEstimate directCodeTables t f g F G := by
  have hK := (hz.keyCond_iff f g F G).mpr
    ⟨hE.deg, hd, hF, hG, by simpa [Sstar] using hS, by simpa [Tstar] using hT⟩
  obtain ⟨t, v, key, ha, hc, he⟩ := theorem123 (xof := prepXof X) hp.refines raw hE hu hK
  exact ⟨t, v, key, ha, hc, hc.reader_layout ha.guarantee.in_range, he⟩

end FalconQ64.Refine.FullExpansion
