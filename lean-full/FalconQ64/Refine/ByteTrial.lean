/-
The mathematical byte interpreter uses only finite independent tapes.
The delivered reader in the operational fresh-source experiment is
unnecessary for this law and for its transfer to the original SHAKE
entry point. A failing reconstruction is kept as a separate event.
-/
import FalconQ64.Refine.CheckedByteFinal
import FalconQ64.Refine.ReconstructionExecution

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.DirectSigner (directCodeTables saltAtt)
open FalconQ64.Spec.WalkSampler (distQd)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.FullRetry (executeWithExit rowDist)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Refine.RustForgery (PreparedKey attemptTargetUnbounded)
open CheckedExact (rowAt response)
open scoped Classical

variable {Ω : Type} {n : ℕ}

/-- One candidate as a function of the bytes, keeping arithmetic
failure and retry distinct. The no-reply flag is retained by response. -/
noncomputable def byteTrial (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (I : SignLoop.SignInput)
    (z : List ℕ) : CandidateOutcome :=
  CheckedExact.trial X k.mathKey.t I (fun _ => z) 0

theorem byteTrial_eq (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (I : SignLoop.SignInput)
    (z : List ℕ) (h : z ∉ exceptional k X I) :
    byteTrial k X I z = expected k X I z := by
  have hf : ¬ CheckedExact.fault X k.mathKey.t I z :=
    mt (@ReconstructionError.overflow_subset_exceptional n k X I z) h
  unfold byteTrial CheckedExact.trial
  rw [ite_eq_right hf]
  rfl

/-- The single-attempt comparison needs no reader or hash guarantee.
The application of Proposition 3 below separately uses the hash test. -/
theorem byteTrial_tv (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (I : SignLoop.SignInput) :
    tvPMF ((tapes k 0).map (byteTrial k X I))
      (saltAtt (FullRetry.attempt k.mathKey (distQd k.mathKey.S k.mathKey.t))
        (QueryHash.context k.mathKey X (I.mu X))) ≤ (2 : ℝ)^(-(1783 : ℝ)) := by
  have hs := k.mathKey.setup
  let ctx := attemptTargetUnbounded X k.mathKey.t I
  change tvPMF _ (saltAtt (FullRegular.attQd active k.mathKey.S k.mathKey.t) ctx) ≤ _
  rw [k.tables] at hs ⊢
  exact (selected_code_comparison k).attempt_tv_of_agrees hs ctx 0
    (FullRetry.valid_context k.mathKey X (I.mu X)) (byteTrial k X I)
    (fun z _ h => byteTrial_eq k X I z h)

namespace Public

variable (p : Public Ω n)

noncomputable def byteInput (ω : Ω) (obs : List Reply) : SignLoop.SignInput :=
  (p.ask ω obs).input (p.experiment.key ω).mathKey.t

noncomputable def byteOut (ω : Ω) : Observe Unit (List ℕ) :=
  fun obs _ _ => byteTrial (p.experiment.key ω) p.X (p.byteInput ω obs)

def byteUpdate : Update Unit (List ℕ) := fun _ _ _ _ => ()

def byteSafe (ω : Ω) : SafeStep Unit (List ℕ) :=
  fun obs _ _ z => ¬ CheckedExact.fault p.X (p.experiment.key ω).mathKey.t (p.byteInput ω obs) z

noncomputable def byteReply (ω : Ω) (obs : List Reply) (row : List (List ℕ)) : Option Reply :=
  response p.X (p.experiment.key ω).mathKey.t (p.byteInput ω obs) (rowAt row)

noncomputable def byteSteps (ω : Ω) : Stateful Unit :=
  fun obs i => FullRetry.tapeStep (tapes (p.experiment.key ω) 0)
    (p.byteOut ω obs i) (byteUpdate obs i)

theorem byte_tv (ω : Ω) :
    ConditionalTV (FullSigningQueries.fixedLaw (p.experiment.returned ω) (p.experiment.paths ω) p.X
      (p.experiment.M ω)) (p.byteSteps ω) ((2 : ℝ)^(-(1783 : ℝ))) := by
  intro obs i _ s
  unfold byteSteps
  rw [FullRetry.tapeStep_marginal]
  exact byteTrial_tv (p.experiment.key ω) p.X (p.byteInput ω obs)

theorem byte_success (ω : Ω) (obs : List Reply)
    (ht : QueryHash.Terminates (p.experiment.returned ω) p.X (p.experiment.M ω obs))
    (hp : FullRetry.OneQueryBound (p.experiment.returned ω) (p.experiment.paths ω) p.X
      (p.experiment.M ω obs)) :
    FullRetry.CheckedSuccess n (p.byteSteps ω obs 0) () :=
  FullRetry.checked_success_of_tv (p.experiment.returned ω) (p.experiment.paths ω)
    (p.experiment.paths_bound ω) p.X _ ht hp (tapes (p.experiment.key ω) 0)
    (p.byteOut ω obs 0) (byteUpdate obs 0)
    (fun _ => byteTrial_tv (p.experiment.key ω) p.X (p.byteInput ω obs)) ()

/-- Locate the stopping label directly in the finite row. There is no
agreement or termination premise about any extracted computation. -/
theorem byteStop (guard : SafeStep Unit (List ℕ)) (ω : Ω) (obs : List Reply) (s : Unit)
    (row : List (List ℕ)) (hl : row.length = lastCounter + 1)
    (hs : callSafe (p.byteOut ω) byteUpdate guard obs 0 s row) :
    let x := executeWithExit (p.byteOut ω obs) (byteUpdate obs) 0 lastCounter s row
    let t := (p.experiment.key ω).mathKey.t
    let I := p.byteInput ω obs
    let m := CheckedExact.count p.X t I (rowAt row)
    m = x.1.1 ∧
      CheckedCalls.reply (CheckedExact.trial p.X t I (rowAt row)) = (result x.1.2, x.1.1) ∧
      guard obs m () (rowAt row m) := by
  intro x
  dsimp only
  let t := (p.experiment.key ω).mathKey.t
  let I := p.byteInput ω obs
  let out := CheckedExact.trial p.X t I (rowAt row)
  obtain ⟨m, o, hm, hstop, hx, ho, hp⟩ := callSafe_path _ _ _ _ _ _ hl hs
  have trace (i : ℕ) (hi : i ≤ m) :
      out i = (if i < m then .retry else o) ∧ guard obs i () (rowAt row i) := by
    obtain ⟨z, u, hz, hg, he⟩ := hp i hi
    have hu : rowAt row i = z := by rw [rowAt, hz]; rfl
    rw [hu]
    unfold out CheckedExact.trial
    rw [hu]
    exact ⟨he, hg⟩
  have final : out m = o := (trace m le_rfl).1.trans (ite_eq_right (lt_irrefl _))
  have count : CheckedCalls.firstStop out = m := by
    refine CheckedCalls.firstStop_eq out m (by unfold lastCounter at hm; omega) ?_ ?_
    · intro h
      rw [final]
      exact hstop (by unfold lastCounter; omega)
    · intro i hi
      exact (trace i hi.le).1.trans (ite_eq_left hi)
  have hcount : CheckedExact.count p.X t I (rowAt row) = m := count
  have hreply : CheckedCalls.reply out = (CheckedCalls.returned m o, m) := by
    rw [CheckedCalls.reply, count, final]
  change x.1.1 = m at hx
  change result x.1.2 = _ at ho
  change CheckedExact.count p.X t I (rowAt row) = x.1.1 ∧
    CheckedCalls.reply out = _ ∧ guard obs (CheckedExact.count p.X t I (rowAt row)) () _
  rw [hcount, hreply, returned_eq, hx, ho]
  exact ⟨rfl, rfl, (trace m le_rfl).2⟩

theorem byteReply_of_safe (ω : Ω) (obs : List Reply) (s : Unit)
    (row : List (List ℕ)) (hl : row.length = lastCounter + 1)
    (hs : callSafe (p.byteOut ω) byteUpdate (p.byteSafe ω) obs 0 s row) :
    let x := executeWithExit (p.byteOut ω obs) (byteUpdate obs) 0 lastCounter s row
    p.byteReply ω obs row = some (result x.1.2, x.1.1) := by
  obtain ⟨_, hr, hg⟩ := p.byteStop _ ω obs s row hl hs
  unfold byteSafe at hg
  unfold byteReply response
  rw [ite_eq_right hg, hr]

end Public
end FalconQ64.Refine.FullRust
