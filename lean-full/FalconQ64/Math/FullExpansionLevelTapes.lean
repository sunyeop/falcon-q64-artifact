/-
Both current tape layouts and the actual paths of their candidate
models. A tape of the specified length suffices without a separate
success assumption on the traversal. All remaining bytes are preserved.
-/
import FalconQ64.Math.FullExpansionLevelDrive
import FalconQ64.Math.IndependentCandidate

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.Storage (degreeOf)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

def Shared (S : Tables) (t : ExpandedKey) (n : ℕ) :=
  ∀ (st : SignTarget) (u rest : List ℕ), Centered st.tg →
    u.length = Spec.DirectSigner.directStreamLen n →
    ∃ out s, Agreement S t n st.tg (Spec.DirectSigner.directDraw (degreeOf t.logn) t.leaves)
      (Spec.DirectSigner.directStart (u ++ rest)) s out (DirectCandidate.candPath S t st.tg u) ∧
      s.stream = rest

def Independent (S : Tables) (t : ExpandedKey) (n : ℕ) :=
  ∀ (st : SignTarget) (u rest : List ℕ), Centered st.tg →
    u.length = Spec.IndependentSigner.directStreamLen n →
    ∃ out s, Agreement S t n st.tg (Spec.IndependentSigner.directDraw (degreeOf t.logn) t.leaves)
      (Spec.IndependentSigner.directStart (u ++ rest)) s out (IndependentCandidate.candPath S t st.tg u) ∧
      s.stream = rest ∧ s.count = 2*n

theorem Machine.shared (h : Machine S t f g F G) : Shared S t n := by
  intro st u rest ht hu
  have he := h.ctx.cert.factors.degree
  have hn : t.n = 512 ∨ t.n = 1024 := by rw [he]; exact h.ctx.cert.key.deg
  obtain ⟨out,s,hd,hs⟩ := DirectCandidate.directStreamAttempt_path S t hn st u rest (by rwa [he])
  exact ⟨out,s,h.drive ht (shared_draw _ _) hd,hs⟩

theorem Machine.independent (h : Machine S t f g F G) : Independent S t n := by
  intro st u rest ht hu
  have he := h.ctx.cert.factors.degree
  have hn : t.n = 512 ∨ t.n = 1024 := by rw [he]; exact h.ctx.cert.key.deg
  obtain ⟨⟨out,s,hd,hs,hc⟩,_⟩ := IndependentCandidate.drive_input_trace S t hn st.tg u rest
    (by rwa [he])
  rw [he] at hc
  exact ⟨out,s,h.drive ht (independent_draw _ _) hd,hs,hc⟩

end

end FalconQ64.Math.FullExpansion.Level
