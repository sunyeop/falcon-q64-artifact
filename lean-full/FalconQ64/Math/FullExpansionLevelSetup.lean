/-
Appendix D for the expanded record used in a signing experiment.
The same level recurrence applies to either storage layout and to
both leaf samplers. No target, history or bound on the centers is
required to construct its hypotheses.
-/
import FalconQ64.Math.FullExpansionLevelMajorant

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Spec
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Walk (leafLevel)

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {S : Spec.Walk.Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- Read the root components and the two mirrored arrays of widths from
the same record as the node multipliers. Use the relative error from
Appendix A.5 at each slot, including the last pair above the leaves. -/
theorem setup_factors (hs : SignerSetup xof tabs P S compact raw f g F G h t) :
    Factor.Estimate S t f g F G (leafLevel n) := by
  have hn : n = 2 ^ (leafLevel n + 1) := by
    rcases hs.key.deg with e | e <;> rw [e] <;> decide +kernel
  have nodes : Node.All S t f g F G :=
    ⟨Node.estimate_layout hs, by rw [Node.level_sum hs.key.deg]; exact Root.budget hs.key.deg⟩
  have root : Root.Estimate t.roots f g F G := by
    rw [hs.prepare_eq_t1Rec]
    exact Root.estimate tabs.twiddle hs.twiddle hs.key
  refine Factor.estimate hs.key hn (WalkError.key_n hs).1 nodes root ?_
  intro i hi
  rw [Factor.roundedWidth_eq f g (by omega)]
  have hp := StoredTreeGain.sg_idealSigma_pos f g _ hn (Factor.root_means hs.key hn) i hi
  -- The canonical-scale estimate gives positivity. The two ratios are
  -- computed at the rounded scale before applying the D.3 relaxation.
  have hw : 0 < Factor.wordWidth t i := by
    have he : |Factor.wordWidth t i / StoredTreeGain.idealSigma f g i - 1| < 1086 * uT := by
      rw [hs.prepare_eq_t1Rec]
      exact Precision.leaf_layout compact tabs.twiddle hs.twiddle tabs.phase hs.key i hi
    have hl := (abs_lt.mp he).1
    have hh : 0 < Factor.wordWidth t i / StoredTreeGain.idealSigma f g i := by
      unfold uT at hl
      linarith only [hl]
    simpa using (lt_div_iff₀ hp).mp hh
  refine Factor.WidthRatios.near hs.key.deg ?_ (mul_pos (Factor.scaleFactor_pos hs.key.deg) hp) hw
  rw [hs.prepare_eq_t1Rec]
  exact Factor.leaf_ratios compact tabs hs.twiddle hs.key i hi

/-- Inputs to the level proof from a signing setup, before choosing the
target or any integer history. -/
theorem setup_context (hs : SignerSetup xof tabs P S compact raw f g F G h t) :
    Context S t f g F G :=
  ⟨⟨hs.key, setup_factors hs, WalkError.fxRootMul_error hs⟩, hs.rotation, hs.guarantee.sigma_range⟩

/-- Theorem 3 in the interface consumed by the candidate and range proofs. -/
theorem setup_centers (hs : SignerSetup xof tabs P S compact raw f g F G h t) :
    CenterEstimate S t f g F G :=
  (setup_context hs).theorem3

end FalconQ64.Math.FullExpansion.Level
