/-
Center error, part 4: Theorem `thm:online-majorant` (center error for every sampling history).

Paper: `center_error.tex` Theorem `thm:online-majorant` (eq. `main-pathwise`) and Table
`tab:online-majorant`:
  "For a key as in Theorem [thm:admission], put x_i = (z_i − c_i^fx)/σ̃_i. There are nonnegative
   b, a_1, …, a_m, independent of the target and history, such that on every integer path
   W := Σ_i (c_i^fx − c_i^0)²/σ̃_i² ≤ b + Σ_i a_i x_i², Σ_i a_i ≤ A."
  Table (loosened values): b ≤ 2^-89.22 / 2^-85.54, A ≤ 2^-81.30 / 2^-76.91
  (n = 512 / 1024; the Lean statement covers both layouts).
Proof: the proof of `thm:online-majorant` and `online.tex` (`sec:online-multiplier`,
`sec:online-storage`, §"Local rounding errors in splits, products and merges", the recursion
eq. `eq:on-rec`, eq. `eq:on-top`, eq. `eq:on-circuit`, `sec:quadratic-proof`).
Rust: `signing/mod.rs::{walk, walk_bottom, leaf, sample_pair}`, `signing/fixed.rs::{split_body,
merge_body, correct, mul_root}` (through the virtual traversal `Spec.Walk.cFx`).
Python: `checks/kernels/transfer.py::centers`.

Objects (`Spec/Walk.lean`): `cFx S t tg z` (fixed-point centers of the virtual traversal,
Q64 integers, traversal order), `cIdeal T n tg z` (ideal tree, real units), `storedSigma t i`
(`σ̃_i = 2^64/V`), `stdResidual S t tg z i` (`x_i`). The ideal tree `T` is given through explicit
equations (`idealLevel` of `slotDiag`, `slotMult` of the cross polynomial), the form
of `Math.Walk.idealTreeOf`.

Quantifiers: the key (`t` returned by `prepare` on a key-domain input) is fixed first; then
`b` and `a` are chosen; then the statement holds for every target `tg` (arbitrary integer residues,
no range hypothesis) and every integer history `z : ℕ → ℤ` (only `z 0 … z (2n−1)` are read).
This is NOT restricted to the sampler's support (finite-word safety is `Math/WordRange.lean`).

Public tables (explicit hypotheses, as in Theorem `thm:admission`): the expansion tables `tabs` (`TwiddleClose`,
`PhaseBounded`, phase words from the projection words `P`), the signer's tables `S`
(`S.slope` certified with `P` by `ProjectionWitness`, `S.sine` by `RotationClose`).

The hypotheses are bundled in `SignerSetup`; the circuit bound is componentwise. The multiplier
lemmas are in `Math/MultiplierError.lean`; `center_error_circuit` is proved in
`Math/CenterErrorProof.lean`.
-/
import FalconQ64.Spec.Walk
import FalconQ64.Math.Theorem1
import FalconQ64.Math.ErrorCircuit
import FalconQ64.Math.Sensitivity
import FalconQ64.Cert.Online
import FalconQ64.Cert.Projection
import FalconQ64.Math.Walk
import FalconQ64.Math.SignerSetup
import FalconQ64.Math.WalkError
import FalconQ64.Math.MultiplierError
import FalconQ64.Math.CenterErrorProof

namespace FalconQ64.Math.CenterError

open FalconQ64.Spec FalconQ64.Spec.Expand FalconQ64.Spec.Storage FalconQ64.Cert.Twiddle
open FalconQ64.Spec.KeyDomain (Poly Encoded Matching KeyCond)
open FalconQ64.Math.Spectrum (slotDiag slotMult)
open FalconQ64.Math.Theorem1 (SeedBytes PhaseBounded)
open FalconQ64.Math (nodeErrBound)
open FalconQ64.Spec.ErrorCircuit

/-- Table `tab:online-majorant`, intercept: `2^-89.22` (n = 512), `2^-85.54` (n = 1024). -/
noncomputable def bTable (n : ℕ) : ℝ :=
  if n = 512 then (2 : ℝ) ^ (-(8922 : ℝ) / 100) else (2 : ℝ) ^ (-(8554 : ℝ) / 100)

/-- Table `tab:online-majorant`, sum of residual coefficients: `2^-81.30` / `2^-76.91`. -/
noncomputable def aTable (n : ℕ) : ℝ :=
  if n = 512 then (2 : ℝ) ^ (-(8130 : ℝ) / 100) else (2 : ℝ) ^ (-(7691 : ℝ) / 100)

/-- `W = Σ_i (c_i^fx − c_i^0)²/σ̃_i²` over the `2n` steps of the traversal. -/
noncomputable def centerDisp (S : Walk.Tables) (t : ExpandedKey) (T : Walk.IdealTree) (n : ℕ)
    (tg : Walk.Target) (z : Walk.History) : ℝ :=
  ∑ i ∈ Finset.range (2 * n),
    (((Walk.cFx S t tg z).getD i 0 : ℝ) / 2 ^ 64 - (Walk.cIdeal T n tg z).getD i 0) ^ 2 /
      Walk.storedSigma t i ^ 2

/-- The standardized residuals as circuit coordinates `x_1 … x_{2n}` (`x_0` is the auxiliary
absolute coordinate, set to one). -/
noncomputable def coords (S : Walk.Tables) (t : ExpandedKey) (n : ℕ) (tg : Walk.Target)
    (z : Walk.History) : Fin (2 * n + 1) → ℝ :=
  Fin.cons 1 (fun i : Fin (2 * n) => Walk.stdResidual S t tg z i)

/-! The multiplier lemmas (`stored_mult_complex_error`, `reprLevel`, `repr_level_close`,
`repr_root_log`, `repr_level_step`, `inner_J_le`) are in `Math/MultiplierError.lean`. -/

/-- **Main obligation** (eq. `eq:on-circuit` with the recursion eq. `eq:on-rec`/`eq:on-top`): there is a
circuit expression over the `2n` residual coordinates, built only from nonnegative scalings, sums
and Euclidean norms, whose pair is componentwise at most the certified pair `Cert.Online.total` at the
certificate parameters, and which bounds `√W` on every target and history. -/
theorem center_error_circuit {xof : Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {S : Walk.Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
    {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs P S compact raw f g F G h t) :
    ∃ e : Expr (2 * n), e.WF ∧
      e.pair.1 ≤ (Cert.Online.total (Cert.Online.certParams n).toParams).1 ∧
      e.pair.2 ≤ (Cert.Online.total (Cert.Online.certParams n).toParams).2 ∧
      ∀ (tg : Walk.Target) (z : Walk.History),
        Real.sqrt (centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z) ≤ e.eval (coords S t n tg z) :=
  Math.CenterErrorProof.circuit_main hS

/-- **Theorem `thm:online-majorant`** (Table `tab:online-majorant`): for every key returned by
the expansion, there are `b ≥ 0`, `a_i ≥ 0` with `b ≤ 2^-89.22 / 2^-85.54`,
`Σ a_i ≤ 2^-81.30 / 2^-76.91`, chosen before the target and the history, such that on every
target and every integer history `W ≤ b + Σ_i a_i x_i²`. Both layouts. -/
theorem center_error_every_history {xof : Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {S : Walk.Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n}
    {h : Fin n → ℕ} {t : ExpandedKey}
    (hS : Math.SignerSetup xof tabs P S compact raw f g F G h t) :
    ∃ (b : ℝ) (a : ℕ → ℝ), 0 ≤ b ∧ (∀ i, 0 ≤ a i) ∧ b ≤ bTable n ∧
      ∑ i ∈ Finset.range (2 * n), a i ≤ aTable n ∧
      ∀ (tg : Walk.Target) (z : Walk.History),
        centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z ≤ b + ∑ i ∈ Finset.range (2 * n), a i * Walk.stdResidual S t tg z i ^ 2 := by
  have hn : n = 512 ∨ n = 1024 := hS.key.deg
  obtain ⟨e, hWF, hp1, hp2, hbound⟩ := center_error_circuit hS
  obtain ⟨-, -, -, hpe1, hpe2⟩ := Math.ErrorCircuit.pair_spec e hWF
  obtain ⟨hb0, -⟩ := Math.ErrorCircuit.majorant_sound e hWF
  obtain ⟨a, ha, hsum, hmaj⟩ := Math.ErrorCircuit.majorant_of_le e hWF
  obtain ⟨hB, hA, -⟩ := Cert.Online.online_table n hn
  set T := Cert.Online.total (Cert.Online.certParams n).toParams
  have hint : Pair.intercept e.pair ≤ Cert.Online.onlineB (Cert.Online.certParams n).toParams := by
    unfold Cert.Online.onlineB Pair.intercept Pair.weight
    change (e.pair.1 + e.pair.2) * e.pair.1 ≤ (T.1 + T.2) * T.1
    have : 0 ≤ e.pair.1 + e.pair.2 := by linarith
    nlinarith
  have htr : Pair.trace e.pair ≤ Cert.Online.onlineA (Cert.Online.certParams n).toParams := by
    unfold Cert.Online.onlineA Pair.trace Pair.weight
    change (e.pair.1 + e.pair.2) * e.pair.2 ≤ (T.1 + T.2) * T.2
    have : 0 ≤ e.pair.1 + e.pair.2 := by linarith
    nlinarith
  refine ⟨Pair.intercept e.pair, fun i => if h : i < 2 * n then a ⟨i, h⟩ else 0, hb0, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs with h
    · exact ha _
    · exact le_rfl
  · rcases hn with rfl | rfl <;> simpa [bTable] using hint.trans (by simpa using hB)
  · rw [← Finset.sum_fin_eq_sum_range, hsum]
    rcases hn with rfl | rfl <;> simpa [aTable] using htr.trans (by simpa using hA)
  · intro tg z
    have hW0 : 0 ≤ centerDisp S t (Math.Walk.idealTreeOf f g F G) n tg z := by
      unfold centerDisp
      exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
    have := hmaj (fun i => Walk.stdResidual S t tg z i) _ (Real.sqrt_nonneg _) (hbound tg z)
    rw [Real.sq_sqrt hW0] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := Finset.mem_range.1 hi
    simp only [dif_pos hi']

end FalconQ64.Math.CenterError
