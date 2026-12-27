/-
Two strict table bounds in the Lean kernel. In the trace computation
the zero-constant pass equals the difference between the two ordinary
evaluations. This identity is proved independently of all intervals.
-/
import FalconQ64.Math.FullExpansionLevelPassVal
import FalconQ64.Math.FullExpansionLevelCheck

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level.Bounds

open FalconQ64.Cert.Online
open FalconQ64.Cert.Online.Box (frac)
open FalconQ64.Cert.Online.BoxCircuit (u tau)
open FalconQ64.Math.CenterError (aTable bTable)
open FalconQ64.Spec.Walk (leafLevel)

noncomputable section

theorem weight_val (n : ℕ) : (weight n).val = K n := by
  norm_num [weight, Xi_val, K, sq]

theorem root_val (n : ℕ) : (root n).val = Real.sqrt n := by simp [root]

theorem star_val (n k : ℕ) :
    (phi n k Box.one (root n)).1.val = star n (phi1 n k) ∧
    (phi n k Box.one (root n)).2.val = star n (phi2 n k) := by
  simpa only [Box.one_val,root_val,star] using phi_val n k Box.one (root n)

theorem base_val (n k : ℕ) :
    (base n k).1.val = constant (phi1 n k) ∧ (base n k).2.val = constant (phi2 n k) := by
  simpa only [Box.one_val,Box.zero_val,constant,base] using phi_val n k Box.one Box.zero

theorem slope_val (n k : ℕ) :
    (slope n k).1.val = star n (phi1 n k) - constant (phi1 n k) ∧
    (slope n k).2.val = star n (phi2 n k) - constant (phi2 n k) := by
  obtain ⟨ha,hb⟩ := phi_affine n k
  rw [ha.linear, hb.linear]
  simpa only [Box.zero_val,root_val,slope] using phi_val n k Box.zero (root n)

theorem bBox_val (n k : ℕ) : (bBox n k).val = intercept n k := by
  simp only [bBox,dot,Box.mul_val,Box.add_val,weight_val,(star_val n k).1,(star_val n k).2,
    (base_val n k).1,(base_val n k).2,intercept]

theorem aBox_val (n k : ℕ) : (aBox n k).val = trace n k := by
  simp only [aBox,dot,Box.mul_val,Box.add_val,Box.frac_val,weight_val,(star_val n k).1,
    (star_val n k).2,(slope_val n k).1,(slope_val n k).2,Xi_val,trace,sq]
  norm_num

theorem smaller_sound {a : Box} {q : ℕ × ℕ} (h : smaller a q = true) :
    0 < a.val ∧ a.val < fr q := by
  simp only [smaller, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv,hq⟩,hl⟩,hh⟩ := h
  obtain ⟨lo,hi⟩ := a.encloses hv
  have hp : (0 : ℝ) < boxScale := by exact_mod_cast boxScale_pos
  have hd : (0 : ℝ) < q.2 := by exact_mod_cast hq
  refine ⟨lt_of_lt_of_le (by positivity) lo, hi.trans_lt ?_⟩
  rw [fr, div_lt_div_iff₀ hp hd]
  exact_mod_cast hh

theorem table_sound (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    let k := leafLevel n
    (0 < intercept n k ∧ intercept n k < bTable n) ∧
      (0 < trace n k ∧ trace n k < aTable n) := by
  have hc : table n (leafLevel n) = true := by
    rcases hn with rfl | rfl
    · rw [show leafLevel 512 = 8 by decide +kernel]
      exact table512
    · rw [show leafLevel 1024 = 9 by decide +kernel]
      exact table1024
  obtain ⟨hb,ha⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb₁,hb₂⟩ := smaller_sound hb
  obtain ⟨ha₁,ha₂⟩ := smaller_sound ha
  obtain ⟨tb,ta,_⟩ := targets_le n hn
  rw [bBox_val] at hb₁ hb₂
  rw [aBox_val] at ha₁ ha₂
  exact ⟨⟨hb₁,hb₂.trans_le tb⟩,⟨ha₁,ha₂.trans_le ta⟩⟩

end

end FalconQ64.Math.FullExpansion.Level.Bounds
