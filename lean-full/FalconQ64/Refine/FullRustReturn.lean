/-
A regular tape forces an actual Aeneas ok result with correctly sized
returned buffers and an identity borrow-back. Its complement includes
every evaluation error, even when the specification returns failure.
-/
import FalconQ64.Refine.FullRustState

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk saltLen directCodeTables
  streamDelivers streamDelivers_read attemptStreamPrefix)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.WalkSampler (directStreamLen)
open FalconQ64.Math
open RustForgery (PreparedKey attemptTargetUnbounded)
open DirectOutput (BufOK sampleAttemptWithStream codeOutcome ivals)

variable {n : ℕ}

def CorrectReturn (n logn : ℕ) (o : CandidateOutcome) (v : Result AttemptReturn) : Prop :=
  ∃ x, v = ok x ∧ BufOK n x.2.1 ∧ (∀ b, x.2.2 b = b) ∧
    codeOutcome logn (bytesOf x.2.1.salt.val) x.1 (ivals x.2.1.z1) = o

theorem CorrectReturn.observe {logn : ℕ} {o : CandidateOutcome} {v : Result AttemptReturn}
    (h : CorrectReturn n logn o v) : resultOf logn v = o := by
  obtain ⟨x, hx, _, _, ho⟩ := h
  have hw : ∃ y, v = ok y := ⟨x, hx⟩
  unfold resultOf
  rw [dite_eq_left hw, Result.ok_injective (hw.choose_spec.symm.trans hx)]
  exact ho

theorem CorrectReturn.state {logn : ℕ} {o : CandidateOutcome} {v : Result AttemptReturn}
    (h : CorrectReturn n logn o v) (s : State n) :
    ∃ r back, v = ok (r, (save s v).val, back) ∧ ∀ b, back b = b := by
  obtain ⟨x, hx, hb, hback, _⟩ := h
  refine ⟨x.1, x.2.2, ?_, hback⟩
  rw [save_ok s v x hx hb]
  exact hx

noncomputable def expected (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (I : SignLoop.SignInput)
    (z : List ℕ) : CandidateOutcome :=
  FullRegular.attemptOut active directCodeTables k.mathKey.t
    (attemptTargetUnbounded X k.mathKey.t I) z

def exceptional (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (I : SignLoop.SignInput) : Set (List ℕ) :=
  {z | FullRegular.AttemptIrregular active directCodeTables k.mathKey.t
    (attemptTargetUnbounded X k.mathKey.t I) z}

noncomputable def rawTrial (k : PreparedKey n) (a : Request)
    (s : State n) (reader : shake.Shake256Reader) : Result AttemptReturn :=
  sampleAttemptWithStream k.runtimeKey (representative k.runtimeKey a) s.val
    (shake.Shake256Reader.read reader s.val.salt)

theorem rawTrial_correct (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (domain : Std.Array Std.U8 8#usize)
    (ht : QueryHash.Terminates k.mathKey X (message X k domain a))
    (s : State n) (z : List ℕ) (hz : z ∈ (tapes k 0).support)
    (reader : shake.Shake256Reader) (hr : streamDelivers reader z)
    (hg : z ∉ exceptional k X (a.input k.mathKey.t domain)) :
    CorrectReturn n k.mathKey.t.logn (expected k X (a.input k.mathKey.t domain) z)
      (rawTrial k a s reader) := by
  let I := a.input k.mathKey.t domain
  have hb : BufOK k.mathKey.t.n s.val := by
    rw [CandidateDist.tn_eq k.mathKey.setup]
    exact s.property
  have hl := (StreamWalk.streamDist_support_length _ _ hz).1
  change z.length = saltLen + directStreamLen k.mathKey.t.n + 0 at hl
  obtain ⟨K, st, rest, hK, hd, hreg⟩ :=
    regular_witness k X I z (by omega) (ht _ (salt_supported k hz)) hg
  have hS := k.mathKey.setup
  rw [k.tables] at hS
  obtain ⟨r, salt, he, hlen, hsalt, htail⟩ := streamDelivers_read hr s.val.salt
    (by rw [hb.1]; unfold saltLen at hl; omega)
  rw [show s.val.salt.length = saltLen from hb.1] at hsalt htail
  obtain ⟨v, b', back, hv, hbytes, ho, hb', hback⟩ :=
    DirectOutput.sample_attempt_with_stream_refines DirectWalkInst.direct_walk_refines_supported_holds
      X hX hc _ _ k.view k.rawFG hS _ I (hashRequest_spec X hX _ _ k.view a domain).2
      s.val hb K z _ r salt he (hlen.trans hb.1) hsalt htail st hK _ rest hd hreg
  rw [CandidateDist.tn_eq hS] at hb'
  refine ⟨(v, b', back), hv, hb', hback, ?_⟩
  change codeOutcome k.mathKey.t.logn (Spec.DirectSigner.bytesOf b'.salt.val) v (ivals b'.z1) = _
  rw [hbytes]
  exact ho

/-- A deterministic theorem for the original extracted entry point.
It uses a finite hash witness at the actual salt. There is no assumption
that the deterministic SHAKE stream has a uniform distribution. -/
theorem sample_attempt_correct (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (domain : Std.Array Std.U8 8#usize)
    (hedged : Std.Array Std.U8 40#usize)
    (hhe : bytesOf hedged.val = (a.input k.mathKey.t domain).hedged X)
    (counter : Std.U64) (s : State n) (L : ℕ) (hL : saltLen + directStreamLen k.mathKey.t.n ≤ L) :
    let I := a.input k.mathKey.t domain
    let z := attemptStreamPrefix X I counter.val L
    SignLoop.HashTerminates k.mathKey.t.n (X (z.take saltLen ++ I.mu X)) →
    z ∉ exceptional k X I →
    CorrectReturn n k.mathKey.t.logn (expected k X I z)
      (signing.sample_attempt k.runtimeKey (representative k.runtimeKey a) hedged counter s.val) := by
  intro I z ht hg
  have hlen : z.length = L := SignLoop.prefixBytes_length _ _
  obtain ⟨K, st, rest, hK, hd, hreg⟩ :=
    regular_witness k X I z (by omega) ht hg
  have hS := k.mathKey.setup
  rw [k.tables] at hS
  have hb : BufOK k.mathKey.t.n s.val := by
    rw [CandidateDist.tn_eq hS]
    exact s.property
  obtain ⟨v, b', back, hv, hbytes, ho, hb', hback⟩ :=
    DirectOutput.sample_attempt_refines DirectWalkInst.direct_walk_refines_supported_holds
      X hX hc _ _ k.view k.rawFG hS _ hedged I (hashRequest_spec X hX _ _ k.view a domain).2
      hhe counter s.val hb K L st hK _ rest hd hreg
  rw [CandidateDist.tn_eq hS] at hb'
  refine ⟨(v, b', back), hv, hb', hback, ?_⟩
  change codeOutcome k.mathKey.t.logn (Spec.DirectSigner.bytesOf b'.salt.val) v (ivals b'.z1) = _
  rw [hbytes]
  exact ho

private theorem prob_mono {α : Type} (p : PMF α) {A B : Set α}
    (h : A ⊆ B) : prob p A ≤ prob p B := by
  have hf : p.toOuterMeasure B ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply]
    exact p.tsum_coe_indicator_ne_top _
  exact ENNReal.toReal_mono hf (MeasureTheory.OuterMeasure.mono _ h)

/-- One exceptional set works simultaneously for every possible initial
state of the private buffers, even if they are cleared at a call boundary. -/
theorem rawTrial_uniform_error_le (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (domain : Std.Array Std.U8 8#usize)
    (ht : QueryHash.Terminates k.mathKey X (message X k domain a))
    (read : List ℕ → shake.Shake256Reader) (hr : Delivers k 0 read) :
    prob (tapes k 0) {z | ¬ ∀ s : State n, CorrectReturn n k.mathKey.t.logn
      (expected k X (a.input k.mathKey.t domain) z) (rawTrial k a s (read z))} ≤
      (2 : ℝ)^(-(1783 : ℝ)) := by
  let I := a.input k.mathKey.t domain
  let bad := {z | ¬ ∀ s : State n, CorrectReturn n k.mathKey.t.logn
    (expected k X I z) (rawTrial k a s (read z))}
  have hS := k.mathKey.setup
  rw [k.tables] at hS
  have bound : prob (tapes k 0) (exceptional k X I) ≤ (2 : ℝ)^(-(1783 : ℝ)) :=
    (selected_code_comparison k).attempt_irregular_le hS (attemptTargetUnbounded X k.mathKey.t I)
      0 (FullRetry.valid_context k.mathKey X (I.mu X))
  refine le_trans ?_ bound
  change prob (tapes k 0) bad ≤ _
  rw [FullRegular.prob_congr_support (tapes k 0) bad (bad ∩ exceptional k X I) (by
    intro z hz
    exact ⟨fun h => ⟨h, by
      by_contra hg
      exact h (fun s => rawTrial_correct k X hX hc a domain ht s z hz _ (hr z hz) hg)⟩, And.left⟩)]
  exact prob_mono _ Set.inter_subset_right

/-- An error or an incorrect observation on a supported uniform tape
must be in the exceptional-coordinate event. -/
theorem rawTrial_error_le (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (domain : Std.Array Std.U8 8#usize)
    (ht : QueryHash.Terminates k.mathKey X (message X k domain a))
    (s : State n) (read : List ℕ → shake.Shake256Reader) (hr : Delivers k 0 read) :
    prob (tapes k 0) {z | ¬ CorrectReturn n k.mathKey.t.logn
      (expected k X (a.input k.mathKey.t domain) z) (rawTrial k a s (read z))} ≤
      (2 : ℝ)^(-(1783 : ℝ)) := by
  refine le_trans ?_ (rawTrial_uniform_error_le k X hX hc a domain ht read hr)
  exact prob_mono _ fun _ h hall => h (hall s)

end FalconQ64.Refine.FullRust
