/-
Exact local cost of both forms of termination in the finite-byte
interpreter. An outer none has a well-defined stopping label, but the
adversary does not receive a completed response for that call.
-/
import FalconQ64.Refine.ByteEquivalence

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Math FalconQ64.Math.FullQueryProcess FalconQ64.Math.FullSigningQueries
open FalconQ64.Math.FullRetry (rowDist failedHistory executeWithExit)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.CheckedCalls (reply terminal)
open FalconQ64.Refine.CheckedExact (rowAt)

/-- The first stop is computed from mathematical candidate outcomes.
Counter exhaustion, an evaluation fault and a failed response all
have a terminal outcome with no signature. -/
noncomputable def byteMeasurement (ω : Ω) (obs : List Reply)
    (row : List (List ℕ)) : FullRetry.Reply :=
  let t := (p.experiment.key ω).mathKey.t
  let out := CheckedExact.trial p.X t (p.byteInput ω obs) (rowAt row)
  ((reply out).2, terminal (reply out).1)

noncomputable def byteTrace (ω : Ω) (obs : List Reply) :=
  (rowDist (tapes (p.experiment.key ω) 0)).map (p.byteMeasurement ω obs)

theorem byteMeasurement_eq (ω : Ω) (obs : List Reply) (row : List (List ℕ))
    (hl : row.length = lastCounter + 1) :
    p.byteMeasurement ω obs row =
      (executeWithExit (p.byteOut ω obs) (byteUpdate obs) 0 lastCounter () row).1 := by
  obtain ⟨_, hr, _⟩ := p.byteStop (fun _ _ _ _ => True) ω obs () row hl
    (trivial_path _ _ _ _ _ _)
  unfold byteMeasurement
  dsimp only
  rw [hr]
  exact Prod.ext rfl (terminal_of_result (reached_terminal _ _ _ _ _ _))

/-- The same finite-byte computation is measured even if the reached
candidate causes overflow. No probability mass is discarded. -/
theorem byteTrace_law (ω : Ω) (obs : List Reply) :
    p.byteTrace ω obs = FullRetry.publicTrace (p.byteSteps ω obs) () := by
  let tape := tapes (p.experiment.key ω) 0
  let out := p.byteOut ω obs
  let next := byteUpdate obs
  have he : p.byteTrace ω obs =
      (rowDist tape).map (Prod.fst ∘ executeWithExit out next 0 lastCounter ()) := by
    apply map_congr_support
    intro row hr
    exact p.byteMeasurement_eq ω obs row (seqDist_length _ _ _ _ hr)
  rw [he, ← PMF.map_comp, rowDist, FullRetry.executeWithExit_dist]
  rfl

theorem byteMeasurement_count (ω : Ω) (obs : List Reply) (row : List (List ℕ)) :
    (p.byteMeasurement ω obs row).1 =
      CheckedExact.count p.X (p.experiment.key ω).mathKey.t (p.byteInput ω obs) (rowAt row) :=
  rfl

theorem byteMeasurement_return (ω : Ω) (obs : List Reply) (row : List (List ℕ))
    (y : Reply) (h : p.byteReply ω obs row = some y) :
    p.byteMeasurement ω obs row = (y.2, terminal y.1) := by
  unfold byteReply CheckedExact.response at h
  split at h
  · contradiction
  · rw [← Option.some.inj h]
    rfl

theorem byteMeasurement_fault (ω : Ω) (obs : List Reply) (row : List (List ℕ))
    (h : p.byteReply ω obs row = none) :
    let t := (p.experiment.key ω).mathKey.t
    let I := p.byteInput ω obs
    p.byteMeasurement ω obs row =
      (CheckedExact.count p.X t I (rowAt row), .arithmeticFailure) := by
  intro t I
  let out := CheckedExact.trial p.X t I (rowAt row)
  let m := CheckedExact.count p.X t I (rowAt row)
  have hf : CheckedExact.fault p.X t I (rowAt row m) :=
    (CheckedExact.response_none p.X t I (rowAt row)).mp h
  have hout : out m = .arithmeticFailure := by
    unfold out CheckedExact.trial
    rw [ite_eq_left hf]
  have hnone : CheckedCalls.returned m (out m) = none := by
    rw [hout]
    simp [CheckedCalls.returned]
  change (m, terminal (CheckedCalls.returned m (out m))) = (m, _)
  rw [hnone]
  rfl

/-- The observed label and the returned bytes come from the same
first-stop computation, even if it faults before returning a reply. -/
theorem measurement_of_evaluation (ω : Ω) (obs : List Reply) (row : List (List ℕ))
    (src : WithSource.Source)
    (he : WithSource.execute src (p.input ω).raw (p.ask ω obs) = p.byteReply ω obs row)
    (hf : p.byteReply ω obs row = none →
      WithSource.FaultAt src (p.input ω).raw (p.ask ω obs)
        (CheckedExact.count p.X (p.experiment.key ω).mathKey.t (p.byteInput ω obs) (rowAt row))) :
    WithSource.Measured src (p.input ω).raw (p.ask ω obs) (p.byteMeasurement ω obs row) := by
  cases h : p.byteReply ω obs row with
  | some y =>
    rw [p.byteMeasurement_return ω obs row y h]
    exact WithSource.Measured.returned (y := y) (WithSource.execute_eq_some.mp (he.trans h))
  | none =>
    rw [p.byteMeasurement_fault ω obs row h]
    exact WithSource.Measured.overflow (hf h)

open CheckedOutput (labelRow need labelRow_get)

theorem byteMeasurement_original (hX : XofStreams p.X) (hc : ClearOk)
    (ω : Ω) (obs : List Reply) (hh : p.reachedHashes ω obs) :
    let t := (p.experiment.key ω).mathKey.t
    let a := p.ask ω obs
    let row := labelRow p.X t a (need t)
    WithSource.Measured falcon_scalar.signing.pseudorandom_stream (p.input ω).raw a
      (p.byteMeasurement ω obs row) := by
  intro t a row
  let I := p.byteInput ω obs
  let zs := CheckedExact.labels p.X t I
  let m := CheckedExact.count p.X t I zs
  have hm : m < 2^64 := CheckedExact.count_lt _ _ _ _
  have ht (i : ℕ) (hi : i ≤ m) :
      CheckedExact.trial p.X t I (rowAt row) i = CheckedExact.trial p.X t I zs i := by
    have he : rowAt row i = zs i := by
      rw [rowAt, labelRow_get _ _ _ _ _ (lt_of_le_of_lt hi hm)]
      rfl
    unfold CheckedExact.trial
    rw [he]
  have hcount : CheckedExact.count p.X t I (rowAt row) = m := by
    obtain ⟨hb, hs, hr⟩ := CheckedCalls.firstStop_spec (CheckedExact.trial p.X t I zs)
    apply CheckedCalls.firstStop_eq _ m hb
    · rw [ht m le_rfl]
      exact hs
    · exact fun i hi => (ht i hi.le).trans (hr i hi)
  obtain ⟨he, hf⟩ := p.original_exact hX hc ω obs hh
  have hobs : p.byteReply ω obs row = p.labeledReply ω obs := p.labeled_response ω obs
  refine p.measurement_of_evaluation ω obs row _ ?_ ?_
  · rw [WithSource.execute_original]
    exact he.trans hobs.symm
  · intro h
    change WithSource.FaultAt _ _ _ (CheckedExact.count p.X t I (rowAt row))
    rw [hcount]
    exact hf (hobs.symm.trans h)

theorem byte_cost (q : ℕ) (h : p.OnByteCalls q)
    (ω : Ω) (obs : List Reply) (hl : p.ByteLive q ω obs) :
    FullRetry.PublicSuccess (p.byteTrace ω obs) := by
  rw [p.byteTrace_law]
  exact (p.freshBytes_call q h ω obs hl).2

end FalconQ64.Refine.FullRust.Public
