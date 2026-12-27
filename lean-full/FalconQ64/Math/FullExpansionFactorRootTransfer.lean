/-
The three stored root gains and the bound on the input passed to
the left polynomial, with the right residual measured in sampling
order. The comparison is between the actual virtual fixed-point
walk and the exact walk with stored multipliers.
-/
import FalconQ64.Math.FullExpansionFactorCoupling

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Factor

open Matrix
open FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.WalkError (toR wdist wnorm subCenterErr)
open FalconQ64.Math.CenterErrorProof (walk_left_eq walk_right_eq walk_right_len
  walk_left_len cen cFx_right walk_right_slot subCenterErr_sq)
open FalconQ64.Math.StoredTreeGain (slotF)
open FalconQ64.Cert.Online (uR)

noncomputable section

variable {n L : ℕ} {f g F G : Poly n} {S : Tables} {t : Spec.Storage.ExpandedKey}

def M (n L : ℕ) (t : Spec.Storage.ExpandedKey) := correction L (rootStored n t)

theorem Estimate.first_gain (h : Estimate S t f g F G L) (hk : KeyCond n f g F G) :
    Gain (represented t n true L 0) (unit L)
      ((storedTree S t true L 0 0).V * M n L t) (first n) := by
  have hs := signingScale_pos n
  have hc := cp_pos n
  exact (inverse_product (h.inner_gain true (k := L) (d := 0) (p := 0) rfl (by decide))
    (h.near true (d := 0) rfl (by decide)) (M n L t)
    (show 0 ≤ signingScale n * cp n / 12289 by positivity)
    (right_product hk h.size h.root)).mono (coupling_constants hk.deg).1.le

theorem Estimate.second_gain (h : Estimate S t f g F G L) (hk : KeyCond n f g F G) :
    Gain (unit L) (represented t n false L 0)
      (M n L t * (storedTree S t false L 0 0).U) (second n) :=
  (forward_product (h.inner_gain false (k := L) (d := 0) (p := 0) rfl (by decide))
    (h.near false (d := 0) rfl (by decide)) (M n L t)
    (left_product hk h.size h.root)).mono (coupling_constants hk.deg).2.1.le

theorem Estimate.root_op (h : Estimate S t f g F G L) (hk : KeyCond n f g F G) :
    opNorm (rescale (represented t n true L 0) (unit L)
      ((storedTree S t true L 0 0).V * M n L t)) ≤ first n ∧
    opNorm (rescale (unit L) (represented t n false L 0)
      (M n L t * (storedTree S t false L 0 0).U)) ≤ second n ∧
    opNorm (M n L t) ≤ plain n := by
  have hp (i : Slots L) := (h.near true (k := L) (d := 0) (p := 0) rfl (by decide) i).2.1
  rw [rescale_norm _ _ _ hp, rescale_norm _ _ _ (by intro i; exact zero_lt_one)]
  exact ⟨(h.first_gain hk).le (by unfold first; split <;> norm_num),
    (h.second_gain hk).le (by unfold second; split <;> norm_num),
    (plain_gain hk h.size h.root).le (plain_pos n).le⟩

def fixedWalk (S : Tables) (t : Spec.Storage.ExpandedKey) (n : ℕ) (tg : Target) (z : History) :=
  walk (fxArith S t) n tg z
def storedWalk (S : Tables) (t : Spec.Storage.ExpandedKey) (n : ℕ) (tg : Target) (z : History) :=
  walk (storedArith S t) n tg z

def resultError (S : Tables) (t : Spec.Storage.ExpandedKey) (n : ℕ) (tg : Target) (z : History) :=
  wdist n (fixedWalk S t n tg z).right.ret (storedWalk S t n tg z).right.ret

def residualNorm (S : Tables) (t : Spec.Storage.ExpandedKey) (n : ℕ) (tg : Target) (z : History)
    (offset : ℕ) :=
  Real.sqrt (∑ j ∈ Finset.range n, stdResidual S t tg z (offset + j) ^ 2)

def rightError (S : Tables) (t : Spec.Storage.ExpandedKey) (n : ℕ) (tg : Target) (z : History) :=
  subCenterErr t (fixedWalk S t n tg z).right (storedWalk S t n tg z).right

def rightRow (L : ℕ) (z : History) (A : SubOut ℝ) : Row L :=
  fun i => cen A (visit L i) - (z (visit L i) : ℝ)

/-- The exact right return in coefficient coordinates is the
stored center residual multiplied by the stored inverse. -/
theorem right_return (hn : n = 2 ^ (L + 1)) (S : Tables) (t : Spec.Storage.ExpandedKey)
    (tg : Target) (z : History) :
    let A := (storedWalk S t n tg z).right
    coefficients L A.ret = rightRow L z A ᵥ* (storedTree S t true L 0 0).V := by
  intro A
  let T := storedTree S t true L 0 0
  have ha : A = walkTree (storedArith S t) n true tg.a1 z L 0 0 0 :=
    walk_right_eq (storedArith S t) hn.symm tg z
  have hr : coefficients L A.ret = coefficients L (Math.Walk.fourierReturn n tg.a1 z L 0) := by
    rw [ha]
    apply coefficients_congr
    intro i hi
    have hx := Math.Walk.walk_return_cancellation (storedCorrect S t) (storedRoot t)
      n true tg.a1 z L 0 0 (fun _ => 0) _ hi
    rw [zero_add] at hx
    exact hx
  have he : coefficients L A.ret ᵥ* T.U = rightRow L z A := by
    have hs := residual_tree hn (storedMult S t) (storedRoot t) true tg.a1 z 0
    rw [coefficients_neg, coefficients_zero, sub_zero, neg_vecMul] at hs
    rw [hr, ha]
    funext i
    have h := congrFun hs i
    rw [Pi.neg_apply] at h
    have he := congrArg Neg.neg h
    rw [neg_neg, neg_sub] at he
    exact he
  rw [← he, vecMul_vecMul, show T.U * (storedTree S t true L 0 0).V = 1 from T.right, vecMul_one]

theorem right_length (hn : n = 2 ^ (L + 1)) (S : Tables) (t : Spec.Storage.ExpandedKey)
    (ht : t.n = n) (tg : Target) (z : History) :
    length (represented t n true L 0) (rightRow L z (storedWalk S t n tg z).right) ≤
      residualNorm S t n tg z 0 + rightError S t n tg z := by
  let A := (fixedWalk S t n tg z).right
  let B := (storedWalk S t n tg z).right
  let a (j : ℕ) := ((A.visits.getD j ⟨0, 0, 0⟩).center : ℝ) / 2 ^ 64
  let u (i : Slots L) := a (visit L i) - (z (visit L i) : ℝ)
  let v (i : Slots L) := a (visit L i) - cen B (visit L i)
  have hs (j : ℕ) (hj : j < n) : slotF n true L 0 j =
      (A.visits.getD j ⟨0, 0, 0⟩).slot := by
    obtain ⟨i, rfl⟩ := visit_surjective L j (by rwa [← hn])
    rw [slot_position, position_zero hn, ite_eq_left rfl]
    have h := walk_right_slot (fxArith S t) hn.symm tg z ⟨0, 0, 0⟩ (visit L i) hj
    simp only [stepSlot, hj, ite_true] at h
    exact h.symm
  have hu : length (represented t n true L 0) u = residualNorm S t n tg z 0 := by
    unfold length residualNorm
    congr 1
    let φ (j : ℕ) := ((a j - (z j : ℝ)) / wordWidth t (slotF n true L 0 j)) ^ 2
    change (∑ i : Slots L, φ (visit L i)) = _
    rw [sum_visit, ← hn]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h := walk_right_slot (fxArith S t) hn.symm tg z ⟨0, 0, 0⟩ j hj'
    unfold φ a A fixedWalk
    rw [hs _ hj', Nat.zero_add, stdResidual, cFx_right ht hn.symm tg z j hj',
      storedSigma, ht, ← h]
    unfold wordWidth A fixedWalk
    ring
  have hv : length (represented t n true L 0) v = rightError S t n tg z := by
    have hp : 0 ≤ rightError S t n tg z := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ (length_nonneg ..) hp).mp
    rw [length_sq, rightError, fixedWalk, storedWalk, subCenterErr_sq _ _ _ n (walk_right_len _ hn.symm tg z)
      (walk_right_len _ hn.symm tg z)]
    let φ (j : ℕ) := ((a j - cen B j) / wordWidth t (slotF n true L 0 j)) ^ 2
    change (∑ i : Slots L, φ (visit L i)) = _
    rw [sum_visit, ← hn]
    apply Finset.sum_congr rfl
    intro j hj
    unfold φ
    rw [div_pow, hs j (Finset.mem_range.mp hj)]
    rfl
  have he : rightRow L z B = u - v := by
    funext i
    simp only [rightRow, u, v, Pi.sub_apply]
    ring
  rw [← hu, ← hv]
  exact (congrArg (length (represented t n true L 0)) he).le.trans (length_sub _ u v)

end
end FalconQ64.Math.FullExpansion.Factor
