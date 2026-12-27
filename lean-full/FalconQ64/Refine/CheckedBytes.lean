/-
A mathematical observation on bytes. Every delivered row has a slot
for each u64 label. The interpretation below uses only the expanded
key data, mathematical signing inputs, stop decisions and tapes.
-/
import FalconQ64.Refine.CheckedExactLaw
import FalconQ64.Refine.FullRustSuccess

set_option autoImplicit false

namespace FalconQ64.Refine.CheckedExact

open FalconQ64.Spec
open FalconQ64.Math.CheckedCalls
open FalconQ64.Math.FullQueryProcess (feedback Stop)
open RustQueries (Reply)

def rowAt (row : List (List ℕ)) : Tapes := fun i => row[i]?.getD []

/-- Values beyond the last u64 label cannot influence the result. -/
theorem response_congr (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (I : SignLoop.SignInput) (zs ws : Tapes) (he : ∀ i < 2^64, zs i = ws i) :
    response X t I zs = response X t I ws := by
  let m := count X t I ws
  have hm : m < 2^64 := count_lt _ _ _ _
  have ht (i : ℕ) (hi : i ≤ m) : trial X t I zs i = trial X t I ws i := by
    unfold trial
    rw [he i (lt_of_le_of_lt hi hm)]
  obtain ⟨hb, hs, hr⟩ := firstStop_spec (trial X t I ws)
  have hfirst : firstStop (trial X t I zs) = firstStop (trial X t I ws) := by
    apply firstStop_eq _ m hb
    · rw [ht m le_rfl]
      exact hs
    · intro i hi
      exact (ht i hi.le).trans (hr i hi)
  unfold response count reply
  rw [hfirst, he (firstStop (trial X t I ws)) hm,
    ht (firstStop (trial X t I ws)) le_rfl]

/-- No extracted function, reader or Rust return type occurs in this
adaptive experiment on byte arrays. -/
noncomputable def interpret (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (request : List Reply → SignLoop.SignInput) (stop : Stop)
    (obs : List Reply) (rows : List (List (List ℕ))) : Option (List Reply) :=
  feedback (fun pre row => response X t (request pre) (rowAt row)) stop obs rows

theorem feedback_congr {α : Type} (f g : List Reply → List α → Option Reply)
    (stop : Stop) (obs : List Reply) (rows : List (List α))
    (h : ∀ pre row, row ∈ rows → f pre row = g pre row) :
    feedback f stop obs rows = feedback g stop obs rows := by
  induction rows generalizing obs with
  | nil => rfl
  | cons row rows ih =>
    rw [feedback, feedback, h obs row List.mem_cons_self]
    cases stop obs with
    | true => rfl
    | false =>
      cases g obs row with
      | none => rfl
      | some y =>
        exact ih (obs ++ [y]) (fun pre r hr => h pre r (List.mem_cons_of_mem _ hr))

end FalconQ64.Refine.CheckedExact

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.CheckedCalls (publicCalls)
open FalconQ64.Math.FullQueryProcess (feedback map_congr_support lastCounter queryTapes)
open FalconQ64.Math.FullRetry (rowDist)
open CheckedOutput (need labelRow labelRows labelRow_get expectedReplies)
open CheckedExact (labels Hashes count response interpret rowAt)
open RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

/-- The same test on arrays of bytes from either source. Only the
mathematical view of the installed key is used by the interpreter. -/
noncomputable def byteObservation (x : Ω × List (List (List ℕ))) :
    Option (Ω × List Reply) :=
  let t := (p.experiment.key x.1).mathKey.t
  (interpret p.X t (fun pre => (p.ask x.1 pre).input t)
    (p.stop x.1) [] x.2).map (Prod.mk x.1)

theorem labeled_response (ω : Ω) (obs : List Reply) :
    let t := (p.experiment.key ω).mathKey.t
    let a := p.ask ω obs
    response p.X t (a.input t) (rowAt (labelRow p.X t a (need t))) = p.labeledReply ω obs := by
  intro t a
  apply CheckedExact.response_congr p.X t (a.input t) _ (labels p.X t (a.input t))
  intro i hi
  rw [rowAt, labelRow_get _ _ _ _ _ hi]
  rfl

/-- This pointwise identity uses the original Rust stream and no external
random tape reader or independent-stream hypothesis. -/
theorem calls_on_bytes (hX : XofStreams p.X) (hc : ClearOk) (ω : Ω)
    (q : ℕ) (obs : List Reply) (hh : p.hashesThrough ω q obs) :
    let t := (p.experiment.key ω).mathKey.t
    publicCalls (fun pre => CheckedOutput.execute (p.input ω).raw (p.ask ω pre))
        (p.stop ω) q obs =
      interpret p.X t (fun pre => (p.ask ω pre).input t) (p.stop ω) obs
        (labelRows p.X t (p.ask ω) (need t) q obs) := by
  induction q generalizing obs with
  | zero => rfl
  | succ q ih =>
    let t := (p.experiment.key ω).mathKey.t
    cases hs : p.stop ω obs with
    | true => simp only [publicCalls, interpret, labelRows, feedback, hs, ite_true]
    | false =>
      obtain ⟨hh, hnext⟩ := hh hs
      have he := (p.original_exact hX hc ω obs hh).1
      simp only [publicCalls, interpret, labelRows, feedback, hs, Bool.false_eq_true,
        ite_false, he, p.labeled_response ω obs]
      cases hr : p.labeledReply ω obs with
      | none => rfl
      | some y =>
        have hry : expectedReplies p.X t (p.ask ω) (need t) obs = y :=
          CheckedExact.labels_returned p.X t ((p.ask ω obs).input t) y hr
        rw [hry]
        exact ih _ (hnext y hr)

/-- Exact law of the deterministic public API on mathematical labeled
tapes. The outer failure remains part of the observation. -/
theorem deployed_on_bytes (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (hh : p.ReachedHashes q) :
    p.deployed q = (p.labeledLaw q).map p.byteObservation := by
  rw [deployed, labeledLaw, PMF.map_comp]
  apply map_congr_support
  intro ω hω
  exact congrArg (Option.map (Prod.mk ω)) (p.calls_on_bytes hX hc ω q [] (hh ω hω))

/-- Every supplied row has one supported tape at each possible label. -/
private theorem tape_at {μ : PMF (List ℕ)} {row : List (List ℕ)}
    (hr : row ∈ (rowDist μ).support) (i : ℕ) (hi : i < 2^64) :
    row[i]? = some (rowAt row i) ∧ rowAt row i ∈ μ.support := by
  have hl : row.length = lastCounter + 1 := seqDist_length _ _ _ _ hr
  have hj : i < row.length := by rw [hl]; unfold lastCounter; omega
  have he : rowAt row i = row[i] := by rw [rowAt, List.getElem?_eq_getElem hj]; rfl
  rw [he, List.getElem?_eq_getElem hj]
  exact ⟨rfl, seqDist_supported _ _ _ _ hr i hj⟩

/-- On an arbitrary supported row, the source-parameterized execution
agrees with the pure mathematical response, including overflow. -/
theorem api_on_bytes (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (ω : Ω) (obs : List Reply) (row : List (List ℕ))
    (hr : row ∈ (rowDist (tapes (p.experiment.key ω) 0)).support)
    (ht : Math.QueryHash.Terminates (p.experiment.returned ω) p.X (p.experiment.M ω obs)) :
    let t := (p.experiment.key ω).mathKey.t
    p.api read ω obs row = response p.X t ((p.ask ω obs).input t) (rowAt row) := by
  intro t
  let k := p.experiment.key ω
  let a := p.ask ω obs
  let I := a.input t
  have hi (i : ℕ) (h : i ≤ count p.X t I (rowAt row)) : i < 2^64 :=
    lt_of_le_of_lt h (CheckedExact.count_lt _ _ _ _)
  have hh : Hashes p.X t I (rowAt row) := by
    intro i h
    exact ht _ (salt_supported k (tape_at hr i (hi i h)).2)
  have e : CheckedExact.Evaluates (WithSource.fromRow read.get row) k p.X a (rowAt row) := by
    apply CheckedExact.supplied k p.X hX hc a read.get row _ hh
    intro i h
    obtain ⟨he, hz⟩ := tape_at hr i (hi i h)
    have hl : (rowAt row i).length = need t := (Math.StreamWalk.streamDist_support_length _ _ hz).1
    exact ⟨he, hl.ge, read.delivers ω _ hz⟩
  obtain ⟨v, hv, _, hk⟩ := key_entry p.preparation (p.input ω)
  exact (e.result hX _ v hv hk).1

theorem evaluate_on_bytes (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (q : ℕ) (ht : ∀ ω obs, Math.QueryHash.Terminates (p.experiment.returned ω)
      p.X (p.experiment.M ω obs))
    (x : Ω × List (List (List ℕ))) (hx : x ∈ (p.experiment.environments q).support) :
    p.evaluate read x = p.byteObservation x := by
  rw [Experiment.environments, Spec.PathDist.experiment, PMF.support_bind] at hx
  obtain ⟨ω, _, hx⟩ := Set.mem_iUnion₂.mp hx
  rw [PMF.support_map] at hx
  obtain ⟨rows, hr, rfl⟩ := hx
  unfold evaluate byteObservation interpret
  apply congrArg (Option.map (Prod.mk ω))
  apply CheckedExact.feedback_congr
  intro pre row hrow
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
  exact p.api_on_bytes hX hc read ω pre _ (seqDist_supported _ _ _ _ hr i hi) (ht ω pre)

/-- Exact law for the independent-stream public API with no statistical
exception term. Arithmetic failures are retained as explicit outcomes. -/
theorem queries_on_bytes (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (q : ℕ) (ht : ∀ ω obs, Math.QueryHash.Terminates (p.experiment.returned ω)
      p.X (p.experiment.M ω obs)) :
    p.queries read q = (p.experiment.environments q).map p.byteObservation :=
  map_congr_support _ _ _ (p.evaluate_on_bytes hX hc read q ht)

theorem queries_independent_of_reader (hX : XofStreams p.X) (hc : ClearOk)
    (read read' : p.Reader) (q : ℕ) (ht : ∀ ω obs,
      Math.QueryHash.Terminates (p.experiment.returned ω) p.X (p.experiment.M ω obs)) :
    p.queries read q = p.queries read' q :=
  (p.queries_on_bytes hX hc read q ht).trans (p.queries_on_bytes hX hc read' q ht).symm

end FalconQ64.Refine.FullRust.Public
