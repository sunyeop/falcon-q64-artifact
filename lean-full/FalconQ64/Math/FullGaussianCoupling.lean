/-
Audit of the reconstruction term in eq:reconstruction-coupling of b4413e1.
Here both deterministic output maps use the very same ideal integer path.
The probability refers to the union of the path and signature exceptions,
before applying any change of measure to the actual sampler.
-/
import FalconQ64.Math.FullGaussianException
import FalconQ64.Math.FullTransferTree
import FalconQ64.Math.FullTransferStream
import FalconQ64.Math.FullRetryComparison

set_option autoImplicit false

namespace FalconQ64.Math.FullGaussian

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (AttemptCtx saltAtt directEps)
open FalconQ64.Math.CandidateDist (distP)
open FalconQ64.Math.ForgeryBound (ReturnedKey)
open FalconQ64.Math.GateEvents (targetOf signTargetOf signTargetOf_tg bad epsTable)
open FalconQ64.Math.IntegerReference (attInt intMap candidateMap_eq_intMap)

variable {n : ℕ}

theorem exceptionBound_nonneg (n : ℕ) : 0 ≤ exceptionBound n := by
  have hm : 0 ≤ IdealDensity.mgfFactor n :=
    zero_le_one.trans (GateNumbers.one_le_cPlus n)
  unfold exceptionBound
  positivity

/-- On a single common Gaussian path the modular and integer output maps
differ with probability bounded by the appendix expression. The support
calculation handles the total functions on lists of an arbitrary length. -/
theorem ideal_disagreement (k : ReturnedKey n) (salt : List ℕ) (c : Fin n → Fin 12289) :
    prob (distP k.f k.g k.F k.G (targetOf k.f k.F c))
      {zs | candidateMap k.S k.t (signTargetOf k.t salt c) zs ≠ intMap k.t k.f k.g k.F k.G salt c zs}
        ≤ exceptionBound n := by
  let μ := distP k.f k.g k.F k.G (targetOf k.f k.F c)
  let A := {zs | candidateMap k.S k.t (signTargetOf k.t salt c) zs ≠
    intMap k.t k.f k.g k.F k.G salt c zs}
  let B := bad k.f k.g k.F k.G c
  have sub : ∀ zs ∈ μ.support, zs ∈ A → zs ∈ B := by
    intro zs hz hA
    have hlength : zs.length = 2*n := by
      rw [show μ.support = _ from (all_integer_paths k.setup (targetOf k.f k.F c)).2] at hz
      exact hz
    by_contra hgood
    exact hA (candidateMap_eq_intMap k.setup salt c zs hlength hgood)
  have he : prob μ A = prob μ (A ∩ B) :=
    FullRegular.prob_congr_support μ _ _ fun zs hz =>
      ⟨fun h => ⟨h, sub zs hz h⟩, fun h => h.1⟩
  exact he.trans_le ((TargetCoset.a6_prob_mono μ Set.inter_subset_right).trans
    (ideal_exception k.setup.key c).1)

/-- For a genuine target the bound follows from the preceding coupling.
For a malformed target attInt uses the same law as attP by definition. -/
theorem ideal_reconstruction_tv (k : ReturnedKey n) (st : SignTarget) :
    tvPMF (Theorem5.attP k.S k.t k.f k.g k.F k.G st)
      (attInt k.S k.t k.f k.g k.F k.G st) ≤ exceptionBound n := by
  classical
  unfold attInt
  split_ifs with hc
  · let c := hc.choose
    have hcs : st = signTargetOf k.t st.salt c := hc.choose_spec
    have htg : st.tg = targetOf k.f k.F c := by
      have h := signTargetOf_tg k.setup st.salt c
      rw [← hcs] at h
      exact h
    unfold Theorem5.attP
    rw [htg]
    let A := {zs | candidateMap k.S k.t (signTargetOf k.t st.salt c) zs ≠
      intMap k.t k.f k.g k.F k.G st.salt c zs}
    refine (FullRegular.tv_of_agrees _ _ _ A ?_).trans (ideal_disagreement k st.salt c)
    intro zs _ hz
    have h := not_not.mp hz
    rw [← hcs] at h
    exact h
  · have h0 : tvPMF (Theorem5.attP k.S k.t k.f k.g k.F k.G st)
        (Theorem5.attP k.S k.t k.f k.g k.F k.G st) = 0 := by
      simp [tvPMF,tvDist]
    rw [h0]
    exact exceptionBound_nonneg n

/-- An integer candidate cannot fail arithmetically. Thus a failure of
the modular output map under P costs at most the same exception term. -/
theorem ideal_arithmetic_failure (k : ReturnedKey n) (salt : List ℕ)
    (c : Fin n → Fin 12289) :
    prob (Theorem5.attP k.S k.t k.f k.g k.F k.G (signTargetOf k.t salt c))
      {.arithmeticFailure} ≤ exceptionBound n := by
  have h := FullRetry.event_of_tv {CandidateOutcome.arithmeticFailure}
    (ideal_reconstruction_tv k (signTargetOf k.t salt c))
  rw [QueryArithmetic.integer_no_failure k salt c, zero_add] at h
  exact h

/-- With common keys, adversary coins, salt distributions and deterministic
padding, the expression for N attempts is N times the per-attempt event
probability. This additive correction is outside the Rényi divergence. -/
theorem adaptive_reconstruction {Ω : Type} (μ : PMF Ω) (key : Ω → ReturnedKey n)
    (req : Ω → List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome)
    (N : ℕ) (E : Set (Ω × List CandidateOutcome)) :
    let P := fun ω => saltAtt (Theorem5.attP (key ω).S (key ω).t
      (key ω).f (key ω).g (key ω).F (key ω).G)
    let I := fun ω => saltAtt (attInt (key ω).S (key ω).t
      (key ω).f (key ω).g (key ω).F (key ω).G)
    prob (experiment μ fun ω => transcriptDist (req ω) (P ω) pad N) E ≤
      prob (experiment μ fun ω => transcriptDist (req ω) (I ω) pad N) E +
        N * exceptionBound n ∧
      N * exceptionBound n ≤ N * epsTable n ∧ epsTable n = directEps n := by
  intro P I
  obtain ⟨ω,_⟩ := μ.support_nonempty
  obtain ⟨_,_,h₁,h₂⟩ := exception_rounding n (key ω).setup.key.deg
  refine ⟨integer_reference_coupling μ req P I pad N E (exceptionBound_nonneg n) ?_,
    mul_le_mul_of_nonneg_left (h₁.trans h₂).le (Nat.cast_nonneg _), rfl⟩
  exact fun w => DirectRetry.saltAtt_tv_le _ _ (exceptionBound_nonneg n)
    (ideal_reconstruction_tv (key w))

end FalconQ64.Math.FullGaussian
