/-
The exact integer candidate and the public equation in Appendix F.
Pin down the sign of the first component and the coefficient vector
actually encoded in the second component. No magnitude assumption is
made about the history.
-/
import FalconQ64.Math.FullIdeal
import FalconQ64.Math.FullReconstruction
import FalconQ64.Math.FullExpansionKeys

set_option autoImplicit false

namespace FalconQ64.Math.FullIdeal

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Spec.KeyDomain (Poly negMul KeyCond Matching publicKey logn nttSlot)
open FalconQ64.Spec.Walk (histVec)
open FalconQ64.Math.GateEvents (cPoly a0Of a1Of)
open FalconQ64.Math.FullExpansion (UnitModQ unit_iff_slots)
open FalconQ64.Math.FullReconstruction (outcome)

variable {n : ℕ}

/-- Public reconstruction from h, c and the coefficient vector s₂. -/
def recover (h : Fin n → ZMod 12289) (c : Fin n → Fin 12289) (s₂ : Poly n) : Poly n :=
  fun i => cent 12289 ((castMod 12289 (cPoly c) - negMul (castMod 12289 s₂) h) i).val

/-- An accepted encoding satisfies the public equation and all three
candidate tests. This predicate only uses the public polynomial. -/
def Encodes (h : Fin n → ZMod 12289) (c : Fin n → Fin 12289)
    (salt sig : List ℕ) : Prop :=
  ∃ s₂ : Poly n,
    paperGates (Storage.degreeOf (logn n)) (List.ofFn (recover h c s₂)) (List.ofFn s₂) = true ∧
    sig = sigHeader (logn n) :: salt ++
      encodePaper (List.ofFn s₂) (encCapacity (Storage.degreeOf (logn n)))

namespace Basis

variable (b : Basis n)

def candidate (c : Fin n → Fin 12289) (zs : List ℤ) : Poly n × Poly n :=
  FullReconstruction.point b.f b.g b.F b.G (a0Of b.F c) (a1Of b.f c)
    (histVec n zs).1 (histVec n zs).2

theorem finish_eq (r : List ℕ) (c : Fin n → Fin 12289) (zs : List ℤ) :
    b.finish r c zs =
      outcome (Storage.degreeOf (logn n)) (logn n) r b.f b.g b.F b.G (a0Of b.F c) (a1Of b.f c)
        (histVec n zs).1 (histVec n zs).2 :=
  FullReconstruction.integerOutcome_eq _ _ _ _ _ _ _ _ _ _ _

theorem coset (hk : KeyCond n b.f b.g b.F b.G) (c : Fin n → Fin 12289) (zs : List ℤ) :
    ∃ x y : Poly n, b.candidate c zs =
      (cPoly c + (negMul x b.g + negMul y b.G), -(negMul x b.f + negMul y b.F)) :=
  FullReconstruction.point_in_coset b.f b.g b.F b.G (cPoly c) _ _ _ _ hk.ntru
    (fun _ => rfl) (fun _ => rfl)

private theorem first_small (deg : Degree) (s₁ s₂ : Poly n)
    (h : paperGates deg (List.ofFn s₁) (List.ofFn s₂) = true) (i : Fin n) :
    |s₁ i| < 6145 := by
  simp only [paperGates, Bool.and_eq_true, decide_eq_true_eq] at h
  have hi : s₁ i ∈ List.ofFn s₁ := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hb := List.all_eq_true.mp h.1.2 _ (List.mem_append_left _ hi)
  simp only [decide_eq_true_eq] at hb
  rw [abs_lt]
  omega

/-- The same coefficient polynomial works at every target and path.
No hypothesis about an implementation of the verification algorithm. -/
structure PublicEquations (b : Basis n) (h : Fin n → ZMod 12289) : Prop where
  slots : ∀ i, (publicKey n b.f b.g i : ZMod 12289) = nttSlot n h i
  equation : ∀ c zs,
    castMod 12289 (b.candidate c zs).1 + negMul (castMod 12289 (b.candidate c zs).2) h =
      castMod 12289 (cPoly c)
  accepted : ∀ r c zs sig, b.finish r c zs = .accept sig → Encodes h c r sig

theorem public_equations (hk : KeyCond n b.f b.g b.F b.G) (hu : UnitModQ b.f) :
    ∃ h, b.PublicEquations h := by
  have hm := Gram.matching_publicKey b.f b.g ((unit_iff_slots hk.deg b.f).mp hu)
  obtain ⟨h, hs⟩ := FullReconstruction.public_polynomial hk.deg (publicKey n b.f b.g)
  refine ⟨h, hs, ?_, ?_⟩
  · exact fun c zs => FullReconstruction.verifier_congruence hk.deg _ _ _ _ _
      hk.ntru hm h hs (cPoly c) (a0Of b.F c) (a1Of b.f c) (histVec n zs).1
      (histVec n zs).2 (fun _ => rfl) (fun _ => rfl)
  · intro r c zs sig he
    rw [b.finish_eq] at he
    let deg := Storage.degreeOf (logn n)
    let s₁ := (b.candidate c zs).1
    let s₂ := (b.candidate c zs).2
    change (if paperGates deg (List.ofFn s₁) (List.ofFn s₂) then
      CandidateOutcome.accept (sigHeader (logn n) :: r ++ encodePaper (List.ofFn s₂) (encCapacity deg))
      else .retry) = .accept sig at he
    split at he
    · rename_i hg
      have hh : recover h c s₂ = s₁ := funext fun i =>
        FullReconstruction.verifier_centered hk.deg _ _ _ _ _ hk.ntru hm h hs
          (cPoly c) (a0Of b.F c) (a1Of b.f c) (histVec n zs).1 (histVec n zs).2
          (fun _ => rfl) (fun _ => rfl) (first_small deg s₁ s₂ hg) i
      exact ⟨s₂, by rw [hh]; exact hg, (CandidateOutcome.accept.inj he).symm⟩
    · contradiction

theorem PublicEquations.atPoint {b : Basis n} {h : Fin n → ZMod 12289}
    (hh : b.PublicEquations h) (r : List ℕ) (c : Fin n → Fin 12289) (sig : List ℕ)
    (hs : CandidateOutcome.accept sig ∈ (b.atPoint r c).support) : Encodes h c r sig := by
  obtain ⟨zs, _, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  exact hh.accepted r c zs sig hz

end Basis
end FalconQ64.Math.FullIdeal
