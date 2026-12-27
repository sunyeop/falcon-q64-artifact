/-
The real coordinates of the dyadic interval operations implement the
three exact recurrences. No accuracy condition is assumed on their
rational bounds.
-/
import FalconQ64.Math.FullExpansionLevelCircuit

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level.Bounds

open FalconQ64.Cert.Online
open FalconQ64.Cert.Online.Box (frac)
open FalconQ64.Cert.Online.BoxCircuit (u tau)

noncomputable section


theorem U_val (k : ℕ) (H E : Box) (j : ℕ) :
    (U k H E j).val = outputs k H.val E.val j := by
  induction j with
  | zero => norm_num [U, outputs]
  | succ j ih =>
    simp only [U, Box.add_val, Box.mul_val, Box.frac_val, F_val, C_val, BoxCircuit.tau_val,
      ih, outputs, nextU]
    norm_num

theorem split_val (h T : Box) : (split h T).val = splitNoise h.val T.val := by
  norm_num [split, BoxCircuit.tau_val, splitNoise]

theorem down_val (k : ℕ) (H E t : Box) (d : ℕ) :
    (down k H E t d).val = downward k H.val E.val t.val d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [down, Box.add_val, Box.mul_val, Box.frac_val, D_val, C_val, BoxCircuit.tau_val,
      ih, split_val, U_val, downward, nextT]
    norm_num

theorem T_val (k : ℕ) (H E t : Box) (j : ℕ) :
    (T k H E t j).val = inputs k H.val E.val t.val j := down_val ..

theorem err_val (n k : ℕ) (H E t : Box) (j : ℕ) :
    (err n k H E t j).1.val = (errors n k H.val E.val t.val j).1 ∧
    (err n k H E t j).2.val = (errors n k H.val E.val t.val j).2 := by
  induction j with
  | zero => simp only [err, Box.mul_val, C_val, G_val, BoxCircuit.tau_val, errors, and_self]
  | succ j ih =>
    simp only [err, Box.add_val, Box.mul_val, Box.frac_val, G_val, D_val, F_val, C_val,
      BoxCircuit.tau_val, split_val, U_val, T_val, ih.1, ih.2, errors, nextV, nextRho, gap]
    norm_num

theorem eR_val (n k : ℕ) (H E : Box) :
    (eR n k H E).1.val = (right n k H.val E.val k).V ∧
    (eR n k H E).2.val = (right n k H.val E.val k).ρ := err_val ..

theorem input_val (n k : ℕ) (H E : Box) :
    (input n k H E).val = leftT n k H.val E.val := by
  simp only [input, Box.add_val, Box.mul_val, Box.frac_val, A₁_val, M_val, BoxCircuit.u_val,
    (eR_val n k H E).1, (eR_val n k H E).2, leftT]
  norm_num

theorem phi_val (n k : ℕ) (H E : Box) :
    (phi n k H E).1.val = phi1 n k H.val E.val E.val ∧
    (phi n k H E).2.val = phi2 n k H.val E.val E.val := by
  refine ⟨(eR_val ..).2, ?_⟩
  simp only [phi, Box.add_val, Box.mul_val, Box.frac_val, A₂_val, BoxCircuit.u_val, G_val,
    (err_val n k H E (input n k H E) k).2, (eR_val n k H E).1, input_val, phi2, left, pass]
  norm_num

end

end FalconQ64.Math.FullExpansion.Level.Bounds
