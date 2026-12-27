/-
Full paper b4413e1, Theorem thm:online-majorant and the machine-word
interpretation immediately following it. The same constants chosen for the
unrestricted virtual histories apply to the observed Rust traversal.
-/
import FalconQ64.Refine.WalkTotal
import FalconQ64.Math.FullExpansionLevelSetup

set_option autoImplicit false

namespace FalconQ64.Refine.WalkTotal

open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.WalkSampler
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.DirectSigner (streamDelivers directCodeTables)
open FalconQ64.Math.CenterError (bTable aTable)
open FalconQ64.Refine.WalkCandidate (candPath)

/-- Both sides use the supplied list of centers, in units of 2^(-64).
`z` is the unmasked integer history, including in a failing traversal. -/
def centerBound (n : ℕ) (t : Storage.ExpandedKey) (T : IdealTree)
    (tg : Target) (z : History) (centers : List ℤ) (b : ℝ) (a : ℕ → ℝ) : Prop :=
  (∑ i ∈ Finset.range (2 * n),
    (((centers.getD i 0 : ℝ) / 2^64 - (cIdeal T n tg z).getD i 0)^2 / storedSigma t i ^ 2)) ≤
  b + ∑ i ∈ Finset.range (2 * n), a i *
    (((z i : ℝ) - (centers.getD i 0 : ℝ) / 2^64) / storedSigma t i)^2

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {compact : Bool}
  {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ} {t : Storage.ExpandedKey}

/-- The coefficients are fixed before choosing a target or a history.
The first conjunct quantifies over all integer histories. The second
exhibits the machine traversal for each actual execution, and identifies
both the centers and the observed values written by the Rust function. -/
theorem sample_pair_centers
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t) :
    ∃ (b : ℝ) (a : ℕ → ℝ), 0 ≤ b ∧ (∀ i, 0 ≤ a i) ∧ b ≤ bTable n ∧
      (∑ i ∈ Finset.range (2 * n), a i) ≤ aTable n ∧
      (∀ (tg : Target) (z : History), centerBound n t (Math.Walk.idealTreeOf f g F G)
        tg z (cFx directCodeTables t tg z) b a) ∧
      ∀ (I : Input t) (reader : shake.Shake256Reader) (u : List ℕ),
        u.length = directStreamLen t.n → streamDelivers reader u →
        let zs := candPath directCodeTables t I.target u
        ∃ machine s, drive (Spec.Fixed.fixedArith directCodeTables t) t.n I.target
            (directDraw (Storage.degreeOf t.logn) t.leaves) (directStart u) = .ok machine zs s ∧
          machine.centers t.n = cFx directCodeTables t I.target (fun i => zs.getD i 0) ∧
          observe I reader = some (writes t machine zs) ∧
          centerBound n t (Math.Walk.idealTreeOf f g F G) I.target (fun i => zs.getD i 0)
            (machine.centers t.n) b a := by
  obtain ⟨b, a, hb, ha, hbt, hat, hall⟩ := Math.FullExpansion.Level.setup_centers hS
  refine ⟨b, a, hb, ha, hbt, hat, hall, ?_⟩
  intro I reader u hu hr
  have hn : t.n = 512 ∨ t.n = 1024 := by rw [Math.CandidateDist.tn_eq hS]; exact hS.key.deg
  obtain ⟨out, s, hd, _⟩ := input_path_exists I hn u [] hu
  rw [List.append_nil] at hd
  obtain ⟨_, hw, _, _, machine, hm, hv⟩ :=
    DirectWalk.direct_drive_machine hS I.target I.centered u out _ s hd
  have hc : machine.centers t.n =
      cFx directCodeTables t I.target (fun i => (candPath directCodeTables t I.target u).getD i 0) := by
    unfold cFx
    rw [hw.2]
    unfold WalkOut.centers
    rw [hv]
  refine ⟨machine, s, hm, hc, ?_, ?_⟩
  · rw [observe_eq hS I reader u hu hr]
    unfold pathView
    rw [hw.2]
    unfold writes WalkOut.centers
    rw [hv]
  · rw [hc]
    exact hall I.target _

end FalconQ64.Refine.WalkTotal
