/-
Identify the right and left profiles with the two subtrees of walk,
including the offset n on the left and the incoming fixed root product.
-/
import FalconQ64.Math.FullExpansionLevelTwo

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Math.FullExpansion.Factor (fixedWalk rightError leftError resultError residualNorm
  topInput first plain plain_pos)
open FalconQ64.Math.CenterErrorProof (subResid_right subResid_left)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

def runR (S : Tables) (t : ExpandedKey) (n : ℕ) (tg : Target) (z : History) :=
  profile S t n true tg.a1 z (leafLevel n) 0 0 (fun _ => 0)

def runL (S : Tables) (t : ExpandedKey) (n : ℕ) (tg : Target) (z : History) :=
  profile S t n false tg.a0 (fun i => z (n+i)) (leafLevel n) 0 0 (fixedWalk S t n tg z).leftIn

theorem Context.right_top (h : Context S t f g F G) (tg : Target) (z : History) :
    runR S t n tg z (leafLevel n) =
      ⟨residualNorm S t n tg z 0, 0, wnorm n (fixedWalk S t n tg z).right.ret,
        resultError S t n tg z, rightError S t n tg z⟩ := by
  have he : width (leafLevel n) = n := h.cert.factors.size.symm
  rw [runR, profile_top, stats, measured, energy, he]
  have hz : wnorm n (fun _ => 0) = 0 := by simp [wnorm, wnormR, toR]
  rw [hz, show toR (fun _ => 0) = (fun _ => 0) by funext; simp [toR]]
  congr 1
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.zero_add]
  exact congrArg (· ^ 2) (subResid_right (S := S) h.cert.factors.degree
    h.cert.factors.size.symm tg z i (Finset.mem_range.mp hi))

theorem Context.left_top (h : Context S t f g F G) (tg : Target) (z : History) :
    let W := fixedWalk S t n tg z
    runL S t n tg z (leafLevel n) =
      ⟨residualNorm S t n tg z n, wnorm n W.leftIn, wnorm n W.left.ret,
        wdist n W.left.ret (Factor.leftRun S t n (leafLevel n) tg z (toR W.leftIn)).ret,
        leftError S t n (leafLevel n) tg z⟩ := by
  intro W
  have he : width (leafLevel n) = n := h.cert.factors.size.symm
  rw [runL, profile_top, stats, measured, energy, he]
  congr 1
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (· ^ 2) (subResid_left (S := S) h.cert.factors.degree
    h.cert.factors.size.symm tg z i (Finset.mem_range.mp hi))

theorem Context.right_pass (h : Context S t f g F G) (tg : Target) (z : History) :
    Below (leafLevel n) (runR S t n tg z) (right n (leafLevel n) 1 (residualNorm S t n tg z 0)) := by
  have hr : Law n (leafLevel n) 1 (runR S t n tg z) := h.walk (by omega) (by decide +kernel)
  apply hr.passes <;> rw [h.right_top]

theorem Context.right_errors (h : Context S t f g F G) (tg : Target) (z : History) :
    let a := right n (leafLevel n) 1 (residualNorm S t n tg z 0) (leafLevel n)
    resultError S t n tg z ≤ a.V ∧ rightError S t n tg z ≤ a.ρ := by
  have hp := h.right_pass tg z
  have hv := hp.V _ le_rfl
  have hr := hp.ρ _ le_rfl
  rw [h.right_top] at hv hr
  exact ⟨hv,hr⟩

theorem Context.input_bound (h : Context S t f g F G) (tg : Target) (z : History) :
    topInput S t n tg z ≤ leftT n (leafLevel n) 1 (residualNorm S t n tg z 0) := by
  obtain ⟨hv,hr⟩ := h.right_errors tg z
  unfold topInput leftT
  dsimp only
  rw [mul_one]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) (first_pos _).le)
    (mul_le_mul_of_nonneg_left hv (plain_pos _).le)) le_rfl

theorem Context.left_pass (h : Context S t f g F G) (tg : Target) (z : History) :
    Below (leafLevel n) (runL S t n tg z)
      (left n (leafLevel n) 1 (residualNorm S t n tg z 0) (residualNorm S t n tg z n)) := by
  have hl : Law n (leafLevel n) 1 (runL S t n tg z) := h.walk (by omega) (by decide +kernel)
  apply hl.passes
  · rw [h.left_top]
  · rw [h.left_top]
    exact (h.cert.on_top tg z).1.trans (h.input_bound tg z)

end

end FalconQ64.Math.FullExpansion.Level
