/-
At the recorded integer history, each polynomial contributes n-1
nodes. Every input and return vector agrees, including after a
failed checked_integer.
-/
import FalconQ64.Math.FullExpansionLevelReplay

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec.Walk
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError
open FalconQ64.Cert.Online (tauR RotationClose uR)
open FalconQ64.Spec.Fixed (InWord fixedArith leafValue)
open FalconQ64.Math.Walk (rootWord_inWord rootMul_eq)
open FalconQ64.Math.FullExpansion.Factor (fixedWalk)

noncomputable section

variable {S : Tables} {t : ExpandedKey} {n k d p : ℕ} {f g F G : Poly n}
  {b : Bool} {res : ℕ → ℤ} {z : History} {x : WalkPoly ℤ}

def traces (A : Arith ℤ) (n : ℕ) (tg : Target) (z : History) : List Frame :=
  frames A n true tg.a1 z (leafLevel n) 0 0 (fun _ => A.zero) ++
    frames A n false tg.a0 (fun i => z (n+i)) (leafLevel n) 0 0 (walk A n tg z).leftIn

theorem Context.traces_length (h : Context S t f g F G) (A : Arith ℤ) (tg : Target) (z : History) :
    (traces A n tg z).length + 2 = 2*n := by
  rw [traces,List.length_append]
  have hr := frames_length A n true tg.a1 z (leafLevel n) 0 0 (fun _ => A.zero)
  have hl := frames_length A n false tg.a0 (fun i => z (n+i)) (leafLevel n) 0 0
    (Spec.Walk.walk A n tg z).leftIn
  have hm : n = width (leafLevel n) := h.cert.factors.size
  omega

theorem LeafAgreement.fraction {c y : ℤ} (h : LeafAgreement c y) :
    leafValue c (y - c/2^64) = c % 2^64 - (y - c/2^64) * 2^64 := by
  rw [h.returned]
  have := Int.ediv_mul_add_emod c (2^64)
  omega

theorem Machine.traces (h : Machine S t f g F G) {tg : Target} (ht : Centered tg)
    (hz : InSupport S t tg z) :
    Level.traces (fixedArith S t) n tg z = Level.traces (fxArith S t) n tg z := by
  let k := leafLevel n
  let A := fixedArith S t
  let B := fxArith S t
  let R := walkTree B n true tg.a1 z k 0 0 (fun _ => B.zero)
  let R' := walkTree A n true tg.a1 z k 0 0 (fun _ => A.zero)
  have hn := h.ctx.cert.factors.degree
  have hm : t.n = width k := hn.trans h.ctx.cert.factors.size
  have hv := h.words_safe ht hz
  simp only [WalkOut.temps,List.mem_append] at hv
  have hr : Replay A B n true tg.a1 z k 0 0 (fun _ => A.zero) (fun _ => B.zero) :=
    h.replay (fun j => (ht j).2) (fun _ _ => rfl) (fun v hv' => (hv v (Or.inl (Or.inl hv'))).2)
  have hi := rootMul_eq t R'.ret R.ret (by rw [hm]; exact hr.ret) (rootWord_inWord _ h.storage)
    (fun v hv' => (hv v (Or.inl (Or.inr hv'))).2) (by
      rw [hn]
      rcases h.ctx.cert.key.deg with e|e <;> rw [e])
  rw [hm] at hi
  have hl : Replay A B n false tg.a0 (fun i => z (n+i)) k 0 0
      (walk A n tg z).leftIn (walk B n tg z).leftIn :=
    h.replay (fun j => (ht j).1) (fun i hj => (hi i hj).1) (fun v hv' => (hv v (Or.inr hv')).2)
  exact congrArg₂ List.append hr.nodes hl.nodes


end

end FalconQ64.Math.FullExpansion.Level
