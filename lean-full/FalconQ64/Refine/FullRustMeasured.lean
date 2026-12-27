/-
Recover the actual retry count at the public boundary on every supported
input, including the error branch of checked reconstruction. The resulting
counted experiment has exactly the law of the stateful checked process.
-/
import FalconQ64.Refine.WithSourceMeasured
import FalconQ64.Refine.FullRustSuccess
import FalconQ64.Refine.ReconstructionSafety

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.FullRetry (rowDist executeWithExit)
open FalconQ64.Refine.RustQueries (Reply)
open WithSource (fromRow Measured StepAt FaultStep)

private theorem result_error (logn : ℕ) (v : Result AttemptReturn)
    (hv : v = fail .integerOverflow) : resultOf logn v = .arithmeticFailure := by
  have hn : ¬ ∃ x, v = ok x := by
    rintro ⟨x, hx⟩
    exact vis_not_ok (hv.symm.trans hx)
  unfold resultOf
  rw [dite_eq_right hn]

theorem terminal_of_result {o : CandidateOutcome} (ho : o ≠ .retry) :
    CheckedCalls.terminal (result o) = o := by
  cases o <;> simp_all [CheckedCalls.terminal, result]

theorem reached_terminal {σ α : Type} (out : ℕ → σ → α → CandidateOutcome)
    (next : ℕ → σ → α → σ) (r j : ℕ) (s : σ) (row : List α) :
    (executeWithExit out next r j s row).1.2 ≠ .retry := by
  induction row generalizing r j s with
  | nil => simp [executeWithExit]
  | cons z tail ih =>
    cases j with
    | zero => simp [executeWithExit]
    | succ j =>
      rw [executeWithExit]
      split
      · exact ih (r+1) j (next r s z)
      · assumption

private theorem on_row {α : Type} {tape : PMF α} {row : List α}
    (hr : row ∈ (rowDist tape).support) {i : ℕ} {z : α} (hz : row[i]? = some z) :
    z ∈ tape.support := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hz
  exact seqDist_supported _ _ _ _ hr i hi

theorem trivial_path {σ α : Type} (out : Observe σ α) (next : Update σ α)
    (obs : List Reply) (r : ℕ) (s : σ) (row : List α) :
    callSafe out next (fun _ _ _ _ => True) obs r s row := by
  induction row generalizing r s with
  | nil => trivial
  | cons z row ih => exact ⟨trivial, fun _ => ih _ _⟩

namespace Public
variable {Ω : Type} {n : ℕ} (p : Public Ω n)

/-- The first component is the number of actual continuations. -/
noncomputable def measured (read : p.Reader) (ω : Ω) (obs : List Reply)
    (row : List (List ℕ)) : FullRetry.Reply :=
  WithSource.measurement (fromRow read.get row) (p.input ω).raw (p.ask ω obs)

noncomputable def singleTrace (read : p.Reader) (ω : Ω) (obs : List Reply) :
    PMF FullRetry.Reply :=
  (rowDist (tapes (p.experiment.key ω) 0)).map (p.measured read ω obs)

private def returnedAt (read : p.Reader) (ω : Ω) (obs : List Reply)
    (row : List (List ℕ)) (i : ℕ) (o : CandidateOutcome) : Prop :=
  let k := p.experiment.key ω
  ∀ he, StepAt (fromRow read.get row) k.runtimeKey k.mathKey.t
    (representative k.runtimeKey (p.ask ω obs).raw) he i o

private def failedAt (read : p.Reader) (ω : Ω) (obs : List Reply)
    (row : List (List ℕ)) (i : ℕ) : Prop :=
  let k := p.experiment.key ω
  ∀ he, FaultStep (fromRow read.get row) k.runtimeKey k.mathKey.t
    (representative k.runtimeKey (p.ask ω obs).raw) he i

private theorem step_status (hX : XofStreams p.X) (hc : ClearOk) (h : p.Assumptions)
    (read : p.Reader) (ω : Ω) (obs : List Reply) (row : List (List ℕ))
    (hr : row ∈ (rowDist (tapes (p.experiment.key ω) 0)).support)
    (i : ℕ) (z : List ℕ) (hz : row[i]? = some z) (s : State n) (o : CandidateOutcome)
    (ho : p.experiment.publicResult read ω obs i s z = o) :
    p.returnedAt read ω obs row i o ∨
      (o = .arithmeticFailure ∧ p.failedAt read ω obs row i) := by
  let k := p.experiment.key ω
  let a := p.ask ω obs
  have hs : z ∈ (tapes k 0).support := on_row hr hz
  rcases rawTrial_status k p.X hX hc a.raw SignEntry.domain (h.terminates ω obs)
    z hs (read.get z) (read.delivers ω z hs) with yes | no
  · left
    intro he c hci b hb
    have hb' : DirectOutput.BufOK n b := by
      rw [CandidateDist.tn_eq k.mathKey.setup] at hb
      exact hb
    have heq : o = expected k p.X (a.input k.mathKey.t) z :=
      ho.symm.trans (yes s).observe
    rw [heq, WithSource.sample_attempt_eq,
      WithSource.fromRow_at read.get row he c b.salt z (by rw [hci]; exact hz),
      CandidateDist.tn_eq k.mathKey.setup]
    exact yes (⟨b, hb'⟩ : State n)
  · right
    refine ⟨ho.symm.trans (result_error _ _ (no s)), ?_⟩
    intro he c hci b hb
    rw [WithSource.sample_attempt_eq,
      WithSource.fromRow_at read.get row he c b.salt z (by rw [hci]; exact hz)]
    rw [CandidateDist.tn_eq k.mathKey.setup] at hb
    exact no (⟨b, hb⟩ : State n)

/-- Every supported independent row gives an actual return equation or
an actual arithmetic error equation at the public signing entry point.
The retry count is witnessed by iterations of the same extracted body. -/
theorem measured_exact (hX : XofStreams p.X) (hc : ClearOk) (h : p.Assumptions)
    (read : p.Reader) (ω : Ω) (obs : List Reply) (s : State n) (row : List (List ℕ))
    (hr : row ∈ (rowDist (tapes (p.experiment.key ω) 0)).support) :
    let x := executeWithExit (p.experiment.publicResult read ω obs)
      (p.experiment.retained read ω obs) 0 lastCounter s row
    Measured (fromRow read.get row) (p.input ω).raw (p.ask ω obs) x.1 := by
  intro x
  let k := p.experiment.key ω
  let a := p.ask ω obs
  let src := fromRow read.get row
  have hl : row.length = lastCounter + 1 := seqDist_length _ _ _ _ hr
  have hn : x.1.2 ≠ .retry := reached_terminal _ _ _ _ _ _
  obtain ⟨m, o, hm, hstop, hx, ho, hp⟩ :=
    callSafe_path (p.experiment.publicResult read ω) (p.experiment.retained read ω)
      (fun _ _ _ _ => True) obs s row hl (trivial_path _ _ _ _ _ _)
  have hm' : m < 2^64 := by unfold lastCounter at hm; omega
  have hh : x.1 = (m, CheckedCalls.terminal (CheckedCalls.returned m o)) := by
    apply Prod.ext hx
    rw [returned_eq, ← ho]
    exact (terminal_of_result hn).symm
  have earlier (i : ℕ) (hi : i < m) : p.returnedAt read ω obs row i .retry := by
    obtain ⟨z, t, hz, _, hout⟩ := hp i hi.le
    rw [ite_eq_left hi] at hout
    exact (p.step_status hX hc h read ω obs row hr i z hz t .retry hout).resolve_right
      (fun hf => by cases hf.1)
  have em (mu : Std.Array Std.U8 64#usize)
      (hmu : Spec.DirectSigner.bytesOf mu.val = (a.input k.mathKey.t).mu p.X) :
      mu = representative k.runtimeKey a.raw := by
    apply Aeneas.Std.Array.ext
    exact bytes_injective _ _ (hmu.trans
      (hashRequest_spec p.X hX _ _ k.view a.raw SignEntry.domain).2.symm)
  obtain ⟨v, hv, _, hk⟩ := key_entry p.preparation (p.input ω)
  obtain ⟨z, t, hz, _, hout⟩ := hp m le_rfl
  rw [ite_eq_right (Nat.lt_irrefl m)] at hout
  rw [hh]
  rcases p.step_status hX hc h read ω obs row hr m z hz t o hout with yes | ⟨he, no⟩
  · have path : WithSource.Path src k p.X a m o := by
      refine ⟨hm', fun h => hstop (by unfold lastCounter; omega), ?_⟩
      intro mu he hmu _ i hi
      rw [em mu hmu]
      by_cases hi' : i < m
      · rw [ite_eq_left hi']
        exact earlier i hi' he
      · rw [ite_eq_right hi', show i = m by omega]
        exact yes he
    exact Measured.returned (y := (CheckedCalls.returned m o, m))
      (WithSource.execute_eq_some.mp (path.execute_eq hX _ v hv hk))
  · have path : WithSource.FailedPath src k p.X a m := by
      refine ⟨hm', ?_⟩
      intro mu he hmu _
      rw [em mu hmu]
      exact ⟨fun i hi => earlier i hi he, no he⟩
    rw [he, show CheckedCalls.returned m .arithmeticFailure = none by
      simp [CheckedCalls.returned]]
    exact Measured.overflow (path.fault hX v hv hk)

/-- Pushing the supported inputs through the measured public execution
gives exactly the checked process, including its handling of counter
exhaustion. This equality charges no per-attempt approximation. -/
theorem singleTrace_law (hX : XofStreams p.X) (hc : ClearOk) (h : p.Assumptions)
    (read : p.Reader) (ω : Ω) (obs : List Reply) (s : State n) :
    p.singleTrace read ω obs =
      FullRetry.publicTrace (p.experiment.steps read ω obs) s := by
  let tape := tapes (p.experiment.key ω) 0
  let out := p.experiment.publicResult read ω obs
  let next := p.experiment.retained read ω obs
  have he : p.singleTrace read ω obs =
      (rowDist tape).map (fun row => (executeWithExit out next 0 lastCounter s row).1) := by
    apply map_congr_support
    intro row hr
    exact (p.measured_exact hX hc h read ω obs s row hr).eq
  rw [he]
  change ((rowDist tape).map (Prod.fst ∘ executeWithExit out next 0 lastCounter s)) = _
  rw [← PMF.map_comp, rowDist, FullRetry.executeWithExit_dist]
  rfl

/-- Proposition 3 with J from actual loop iterations, including a last
attempt which ended in an arithmetic error instead of an ok return. -/
theorem measured_success (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (h : p.Assumptions)
    (read : p.Reader) (ω : Ω) (obs : List Reply) :
    FullRetry.PublicSuccess (p.singleTrace read ω obs) := by
  let e := p.experiment
  rw [p.singleTrace_law hX hc h read ω obs (start n hn)]
  exact FullRetry.public_success_of_tv (e.returned ω) (e.paths ω) (e.paths_bound ω)
    e.X (e.M ω obs) (h.terminates ω obs) (h.one_query ω obs)
    _ (e.conditional_tv hX hc h read ω obs) _

/-- Stated with the strict inequalities and the attempt variable of the
paper. The reply field and the retry measurement both use the same API. -/
theorem proposition3_full (hn : n = 512 ∨ n = 1024)
    (hX : XofStreams p.X) (hc : ClearOk) (h : p.Assumptions)
    (read : p.Reader) (ω : Ω) (obs : List Reply) :
    let ν := p.singleTrace read ω obs
    let ans := p.single read ω obs
    prob ans FullRetry.apiMissFirst < FullRetry.firstLimit n ∧
    (∀ k : ℕ, prob ν {x | k < x.1 + 1} ≤ (11/5000 : ℝ)^k) ∧
    FullRetry.meanAttempts ν ≤ 1 / (1 - 11/5000) ∧
    1 / (1 - 11/5000 : ℝ) < 100221 / 100000 ∧
    prob ans FullRetry.apiFailure < 1 / 2^868 := by
  intro ν ans
  have ha := p.proposition3 hn hX hc h read ω obs
  have ht := p.measured_success hn hX hc h read ω obs
  refine ⟨ha.first, fun k => ?_, ht.call.mean, by norm_num, ha.failure⟩
  simpa only [FullRetry.reach, Nat.lt_succ_iff] using ht.call.tail k

end Public
end FalconQ64.Refine.FullRust
