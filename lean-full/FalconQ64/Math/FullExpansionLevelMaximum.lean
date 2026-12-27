/-
Appendix D.7. The third evaluation, at both residual norms equal to
15 sqrt n. The output pass is common to the two trees. For the input
pass, monotonicity makes the left evaluation the larger one.
-/
import FalconQ64.Math.FullExpansionLevelMajorant

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level.Bounds

open FalconQ64.Cert.Online
open FalconQ64.Cert.Online.Box (frac)
open FalconQ64.Cert.Online.BoxCircuit (u tau)
open FalconQ64.Spec.Walk (leafLevel)

noncomputable section

def maxE (n : ℕ) := Box.mul (frac 15 1) (root n)

def test (n k j : ℕ) : Bool :=
  let E := maxE n
  smaller (U k Box.one E j) (2^16,1) &&
    smaller (T k Box.one E (input n k Box.one E) j) (2^20,1)

def ranges (n k : ℕ) : Bool := (List.range (k+1)).all (test n k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem ranges512 : ranges 512 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem ranges1024 : ranges 1024 9 = true := by decide +kernel

theorem maxE_val (n : ℕ) : (maxE n).val = 15 * Real.sqrt n := by
  norm_num [maxE, root_val]

theorem ranges_sound (n : ℕ) (hn : n = 512 ∨ n = 1024) (j : ℕ) (hj : j ≤ leafLevel n) :
    let k := leafLevel n
    let E := 15 * Real.sqrt n
    outputs k 1 E j < 2^16 ∧ inputs k 1 E (leftT n k 1 E) j < 2^20 := by
  have hc : ranges n (leafLevel n) = true := by
    rcases hn with rfl | rfl
    · rw [show leafLevel 512 = 8 by decide +kernel]
      exact ranges512
    · rw [show leafLevel 1024 = 9 by decide +kernel]
      exact ranges1024
  have hv := List.all_eq_true.mp hc j (List.mem_range.mpr (by omega))
  unfold test at hv
  dsimp only at hv
  obtain ⟨hu,ht⟩ := Bool.and_eq_true_iff.mp hv
  have h₁ := (smaller_sound hu).2
  have h₂ := (smaller_sound ht).2
  rw [U_val,Box.one_val,maxE_val] at h₁
  rw [T_val,input_val,Box.one_val,maxE_val] at h₂
  exact ⟨h₁.trans_eq (by norm_num [fr]),h₂.trans_eq (by norm_num [fr])⟩

end

end FalconQ64.Math.FullExpansion.Level.Bounds
