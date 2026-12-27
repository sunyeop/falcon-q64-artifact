/-
Appendix F.1–F.2 on accepted modular outputs. Public verification uses only
the small transmitted vector, the hash point and the public slots. This
argument applies even when the sampler coordinates or the *integer*
candidate are large. It does not assert that a Rust run always returns.
-/
import FalconQ64.Math.FullIdealOutput

set_option autoImplicit false

namespace FalconQ64.Math.FullAccepted

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Spec.KeyDomain (Poly logn negMul nttSlot)
open FalconQ64.Math.Output.Aux (one' negMul_one' negMul_zero_left cent_small cent_congr)
open FalconQ64.Math.FullReconstruction (modular)
open FalconQ64.Math.FullIdeal (recover Encodes)
open FalconQ64.Math.GateEvents (cPoly)

variable {n : ℕ}

/-- The part of the word calculation after producing the second vector. -/
def firstWords (pub : List ℕ) (target s₂ : List ℤ) : List ℤ :=
  let w := intToNtt modQ (signedToInt modQ s₂)
  intToSigned modQ (nttToInt modQ (subPoly modQ (mulNtt modQ w (pub.map store)) target))

theorem first_eq (pub : List ℕ) (f F target cf ncf z0 z1 : List ℤ) :
    let s := reconstructWords pub f F target cf ncf z0 z1
    s.1 = firstWords pub target s.2 := rfl

/-- The identity polynomial realizes every short s₂ in the auxiliary
modular formula. This uses no statement about the signing key. -/
private theorem identity_right (h : Fin n → ZMod 12289) (c s₂ : Poly n)
    (hs : ∀ i, |s₂ i| ≤ 840) :
    (modular (one' n) 0 h c 0 0 s₂ 0).2 = s₂ := by
  have h1 : castMod 18433 (one' n) = one' n := by
    funext i
    by_cases hi : i.val = 0 <;> simp [castMod, one', hi]
  have h0 : castMod 18433 (0 : Poly n) = 0 := by
    funext i
    simp [castMod]
  have ha : (fun k => s₂ k - 3 * (0 : Poly n) k) = s₂ := by funext i; simp
  have hb : (fun k => (0 : Poly n) k - 3 * (0 : Poly n) k) = (0 : Poly n) := by
    funext i; simp
  dsimp only [modular]
  rw [ha, hb, h1, h0, negMul_one', negMul_zero_left, add_zero]
  funext i
  rw [cent_congr 18433 _ (s₂ i) (by
    rw [← ZMod.intCast_eq_intCast_iff']
    simp [castMod])]
  exact cent_small _ (by norm_num) _ (by have := hs i; omega)

/-- Public recovery after the gate has bounded s₂. Factor the *proved*
word-pipeline identity through the identity polynomial so that the
preceding mod-18433 computation is entirely unconstrained. -/
theorem recover_words (hn : n = 512 ∨ n = 1024) (pub : Fin n → ℕ)
    (hp : ∀ i, pub i < 12289) (h : Fin n → ZMod 12289)
    (hh : ∀ i, (pub i : ZMod 12289) = nttSlot n h i)
    (c : Fin n → Fin 12289) (s₂ : Poly n) (hs : ∀ i, |s₂ i| ≤ 840) :
    firstWords ((List.ofFn pub).map Storage.hStored) (targetWords (List.ofFn (cPoly c)))
      (List.ofFn s₂) = (List.ofFn (recover h c s₂)).map (fun z => -z) := by
  have hw := FullReconstruction.words_modular hn (one' n) 0 pub hp h hh
    (fun i => by unfold one'; split <;> norm_num) (fun i => by simp)
    (cPoly c) (fun i => ⟨Int.natCast_nonneg _, by unfold cPoly; exact_mod_cast (c i).isLt⟩)
    0 0 s₂ 0 (fun i => by simp) (fun i => by
      simp only [Pi.zero_apply, abs_zero]
      have := hs i
      omega)
  have hd := identity_right h (cPoly c) s₂ hs
  have hl : (modular (one' n) 0 h (cPoly c) 0 0 s₂ 0).1 = recover h c s₂ := by
    change recover h c (modular (one' n) 0 h (cPoly c) 0 0 s₂ 0).2 = _
    rw [hd]
  rw [hd, hl] at hw
  have hu := first_eq ((List.ofFn pub).map Storage.hStored) (keyWordsP (List.ofFn (one' n)))
    (keyWordsP (List.ofFn (0 : Poly n))) (targetWords (List.ofFn (cPoly c)))
    (List.ofFn (0 : Poly n)) (List.ofFn (0 : Poly n)) (List.ofFn s₂) (List.ofFn (0 : Poly n))
  dsimp only at hu
  rw [hw] at hu
  conv_rhs => rw [List.map_ofFn]
  exact hu.symm

private theorem signed (M : Modulus) (x : List ℤ) : Output.I16 (intToSigned M x) := by
  intro y hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
  dsimp only [toSignedWord, store, asSigned]
  split <;> omega

theorem words_i16 (pub : List ℕ) (f F target cf ncf z0 z1 : List ℤ) :
    let s := reconstructWords pub f F target cf ncf z0 z1
    Output.I16 s.1 ∧ Output.I16 s.2 := ⟨signed _ _, signed _ _⟩

private theorem accepted_pair (hn : n = 512 ∨ n = 1024) (t : Storage.ExpandedKey)
    (hl : t.logn = logn n) (pub : Fin n → ℕ) (hp : ∀ i, pub i < 12289)
    (ht : t.h = (List.ofFn pub).map Storage.hStored) (h : Fin n → ZMod 12289)
    (hh : ∀ i, (pub i : ZMod 12289) = nttSlot n h i)
    (c : Fin n → Fin 12289) (salt sig : List ℕ) (s : List ℤ × List ℤ)
    (hi : Output.I16 s.1 ∧ Output.I16 s.2)
    (he : s.1 = firstWords t.h (targetWords (List.ofFn (cPoly c))) s.2)
    (ho : (if candidateAccepted (Storage.degreeOf t.logn) s.1 s.2 then
      (match encodeOpt s.2 (List.replicate (encCapacity (Storage.degreeOf t.logn)) 0) with
      | some body => CandidateOutcome.accept (sigHeader t.logn :: salt ++ body)
      | none => CandidateOutcome.arithmeticFailure)
      else CandidateOutcome.retry) = CandidateOutcome.accept sig) :
    Encodes h c salt sig := by
  let deg := Storage.degreeOf t.logn
  by_cases hacc : candidateAccepted (Storage.degreeOf t.logn) s.1 s.2 = true
  case neg =>
    rw [ite_eq_right hacc] at ho
    cases ho
  rw [ite_eq_left hacc, Output.accepted_encodes _ _ _ hi.1 hi.2 hacc] at ho
  have hs : sig = sigHeader t.logn :: salt ++ encodePaper s.2 (encCapacity deg) :=
    (CandidateOutcome.accept.inj ho).symm
  rw [Output.Aux.gates_spec' _ _ _ hi.1 hi.2] at hacc
  have hg := hacc
  simp only [paperGates, Bool.and_eq_true, decide_eq_true_eq] at hg
  have hdeg : degreeN deg = n := by
    dsimp only [deg]
    rw [hl]
    rcases hn with rfl | rfl <;> rfl
  have len : s.2.length = n := hg.1.1.1.2.trans hdeg
  let v : Poly n := fun i => s.2.getD i.val 0
  have hv : List.ofFn v = s.2 := by
    apply List.ext_getElem (by simp [len])
    intro i h₁ h₂
    simp [v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  have hb : ∀ i, |v i| ≤ 840 := by
    intro i
    have hm : v i ∈ s.2 := hv ▸ List.mem_ofFn.mpr ⟨i, rfl⟩
    have hx := List.all_eq_true.mp hg.1.2 _ (List.mem_append_right _ hm)
    simp only [decide_eq_true_eq] at hx
    rw [abs_le]
    omega
  rw [ht, ← hv, recover_words hn pub hp h hh c v hb] at he
  rw [he, FullReconstruction.gates_neg_first, ← hv] at hacc
  rw [← hv] at hs
  unfold Encodes
  rw [← hl]
  exact ⟨v, hacc, hs⟩

/-- Recover the public equation and encoding for every accepted output.
No range premise on the walk coordinates or the first modulus is used. -/
theorem candidate_encodes (hn : n = 512 ∨ n = 1024) (t : Storage.ExpandedKey)
    (hl : t.logn = logn n) (pub : Fin n → ℕ) (hp : ∀ i, pub i < 12289)
    (ht : t.h = (List.ofFn pub).map Storage.hStored) (h : Fin n → ZMod 12289)
    (hh : ∀ i, (pub i : ZMod 12289) = nttSlot n h i)
    (c : Fin n → Fin 12289) (salt sig : List ℕ) (cf ncf : List ℤ)
    (path : Option (List ℤ × List ℤ))
    (ho : candidateOutcome t salt (targetWords (List.ofFn (cPoly c))) cf ncf path =
      .accept sig) : Encodes h c salt sig := by
  rcases path with _ | ⟨z0, z1⟩
  · cases ho
  let target := targetWords (List.ofFn (cPoly c))
  let s := reconstructWords t.h (keyWordsP t.f) (keyWordsP t.bigF) target cf ncf z0 z1
  exact accepted_pair hn t hl pub hp ht h hh c salt sig s
    (words_i16 t.h (keyWordsP t.f) (keyWordsP t.bigF) target cf ncf z0 z1) rfl ho

end FalconQ64.Math.FullAccepted
