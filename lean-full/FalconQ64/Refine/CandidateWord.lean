/-
Profile-specific inputs and conditional law for the complete sample_pair
observation. An exhausted block selects the all-ones sentinel.
-/
import FalconQ64.Refine.CandidateInputs

set_option autoImplicit false

namespace FalconQ64.Refine.CandidateWord

open Aeneas Aeneas.Std Result
open falcon_scalar FalconQ64.Spec
open FalconQ64.Spec.Walk (Target Tables)
open FalconQ64.Spec.DirectSigner (streamDelivers)
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Refine.CandidateReader (Source degree)
open FalconQ64.Refine.CandidateInputs (joint wordAt wordAt_eq)
open scoped ENNReal

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey} {Ω : Type}

abbrev Prior := List ℤ × ℤ
abbrev Low := Fin (2^64)

export FalconQ64.Spec.DirectSigner (directStreamLen)

abbrev Sample := Math.SharedCandidateHistory.Fields
abbrev Context := (Prior × Fin (2^20)) × ℕ

def seen (z : Prior) (w : Sample) : Context := ((z, w.1), w.2.1)
def low (w : Sample) : Low := w.2.2

noncomputable def law (y : Context) : PMF Low := Math.SharedCandidateHistory.lowLaw y.2

noncomputable def model (S : Tables) (t : Storage.ExpandedKey) (tg : Target)
    (i : Fin (2 * t.n)) (u : List ℕ) : Sample :=
  Math.SharedCandidateHistory.fields S t tg i u

theorem read (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (i : Fin (2 * t.n)) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (u tail : List ℕ) (hg : group.logn.val = t.logn) (hr : streamDelivers r (u ++ tail))
    (hu : u.length = directStreamLen t.n) :
    wordAt hs tg i group r = ok (model S t tg i u) :=
  wordAt_eq hs tg i group r u tail hg hr hu

theorem low_given_prefix (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) (i : Fin (2 * t.n)) (y : Context)
    (hy : joint hs tg src i seen (ok y) ≠ 0) (a : Low) :
    joint hs tg src i (fun z w => (seen z w, low w)) (ok (y, a)) /
      joint hs tg src i seen (ok y) = law y a := by
  have hm : joint hs tg src i (fun z w => (seen z w, low w)) (ok (y, a)) =
      joint hs tg src i seen (ok y) * law y a := by
    rcases y with ⟨y, k⟩
    rw [CandidateInputs.joint_apply, CandidateInputs.joint_apply]
    exact Math.SharedCandidateHistory.low_mass S t tg (degree hs) i y k a
  rw [hm, mul_comm, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hy (PMF.apply_ne_top _ _), mul_one]

end FalconQ64.Refine.CandidateWord
