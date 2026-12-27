/-
Profile-specific inputs and conditional law for the complete sample_pair
observation. There is no hidden count and every position has a full low word.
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

open FalconQ64.Spec.IndependentGroup (pack80)
export FalconQ64.Spec.IndependentSigner (directStreamLen)

abbrev Sample := Fin (2^80)
abbrev Context := Prior × Fin (2^16)

def seen (z : Prior) (w : Sample) : Context := (z, (pack80.symm w).1)
def low (w : Sample) : Low := (pack80.symm w).2

noncomputable def law (_ : Context) : PMF Low := DirectGroup.uniformPMF Low

def model (_S : Tables) (t : Storage.ExpandedKey) (_tg : Target)
    (i : Fin (2 * t.n)) (u : List ℕ) : Sample :=
  Math.IndependentCandidate.linearTape80 (2 * t.n) u i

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
  rw [law, Math.DirectBlockDist.uniformPMF_apply]
  simp only [Low, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact CandidateInputs.low_given_prefix hs tg src i y hy a

end FalconQ64.Refine.CandidateWord
