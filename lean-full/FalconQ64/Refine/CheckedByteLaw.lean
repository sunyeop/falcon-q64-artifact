/-
Lift the byte-array interpretation under hash termination only at live
signing requests. The adaptive API uses its own reached responses to
choose the next request. No hypothesis is imposed beyond the horizon.
-/
import FalconQ64.Refine.CheckedBytes
import FalconQ64.Refine.FullRustLocal

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)
open FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.FullRetry (rowDist)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω α : Type} {n : ℕ} (p : Public Ω n)

/-- For a live history the implementation only needs to agree on the
rows in the source support. Lift this local agreement through feedback. -/
private theorem feedback_supported (a b : List Reply → List α → Option Reply)
    (stop : Stop) (tape : PMF α) (q : ℕ)
    (same : ∀ obs, Reach (tapedNext a tape) stop obs → obs.length < q →
      stop obs = false → ∀ row ∈ (rowDist tape).support, a obs row = b obs row)
    (rows : List (List α)) (hr : rows ∈ (queryTapes tape q).support) :
    feedback a stop [] rows = feedback b stop [] rows := by
  classical
  let c := fun obs row => if row ∈ (rowDist tape).support then b obs row else a obs row
  have h : feedback a stop [] rows = feedback c stop [] rows := by
    refine feedback_congr_live a c stop tape q ?_ rows hr
    intro obs hobs hl hs
    funext row
    unfold c
    split
    · exact same obs hobs hl hs row (by assumption)
    · rfl
  refine h.trans (CheckedExact.feedback_congr c b stop [] rows ?_)
  intro pre row hrow
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
  exact ite_eq_left (seqDist_supported _ _ _ _ hr i hi)

/-- Only the hash termination part of the local assumptions is needed
by these identities. No bound on the salted-hash PRF enters the proof. -/
def LiveHashes (read : p.Reader) (q : ℕ) : Prop :=
  ∀ ω obs, p.Live read q ω obs →
    Math.QueryHash.Terminates (p.experiment.returned ω) p.X (p.experiment.M ω obs)

/-- Every real request is also reachable with fresh tapes. The next
real reply extends this reachability using its precise labeled row. -/
theorem hashes_on_calls (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (q : ℕ) (ht : p.LiveHashes read q) : p.ReachedHashes q := by
  intro ω hω
  let k := p.experiment.key ω
  let next := tapedNext (p.api read ω) (tapes k 0)
  suffices ∀ (j : ℕ) (obs : List Reply), Reach next (p.stop ω) obs →
      j + obs.length ≤ q → p.hashesThrough ω j obs from this q [] .start (by simp)
  intro j
  induction j with
  | zero => intro _ _ _; trivial
  | succ j ih =>
    intro obs hr hl hs
    have hlive : p.Live read q ω obs := ⟨hω, by omega, hs, Or.inr hr⟩
    have hh := p.reachedHashes_of_terminates hX ω obs (ht ω obs hlive)
    refine ⟨hh, ?_⟩
    intro y hy
    refine ih _ (hr.step hs ?_) (by simp; omega)
    exact ⟨_, CheckedOutput.labelRow_supported k p.X hX (p.ask ω obs),
      (p.api_labeled hX hc read ω obs hh).trans hy⟩

theorem queries_bytes_on_calls (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (q : ℕ) (ht : p.LiveHashes read q) :
    p.queries read q = (p.experiment.environments q).map p.byteObservation := by
  apply map_congr_support
  intro x hx
  rw [Experiment.environments, Spec.PathDist.experiment, PMF.support_bind] at hx
  obtain ⟨ω, hω, hx⟩ := Set.mem_iUnion₂.mp hx
  rw [PMF.support_map] at hx
  obtain ⟨rows, hr, rfl⟩ := hx
  unfold evaluate byteObservation CheckedExact.interpret
  apply congrArg (Option.map (Prod.mk ω))
  refine feedback_supported (p.api read ω) _ (p.stop ω) _ q ?_ rows hr
  intro obs hobs hl hs row hrow
  exact p.api_on_bytes hX hc read ω obs row hrow (ht ω obs ⟨hω, hl, hs, Or.inr hobs⟩)

/-- Difference in probabilities for one mathematical test on bytes.
Neither an externally selected reader nor a call to the signing code
appears in the test. Its two input distributions are explicit. -/
noncomputable def byteAdvantage (q : ℕ) (F : Set (Option (Ω × List Reply))) : ℝ :=
  |prob (p.labeledLaw q) (p.byteObservation ⁻¹' F) -
    prob (p.experiment.environments q) (p.byteObservation ⁻¹' F)|

theorem streamAdvantage_bytes (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (q : ℕ) (ht : p.LiveHashes read q) (F : Set (Option (Ω × List Reply))) :
    p.streamAdvantage read q F = p.byteAdvantage q F := by
  rw [streamAdvantage_eq, p.deployed_on_bytes hX hc q (p.hashes_on_calls hX hc read q ht),
    p.queries_bytes_on_calls hX hc read q ht, Math.FullRegular.prob_map, Math.FullRegular.prob_map]
  rfl

theorem deployed_support_on_calls (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader)
    (q : ℕ) (ht : p.LiveHashes read q) :
    (p.deployed q).support ⊆ (p.queries read q).support :=
  p.deployed_support hX hc read q (p.hashes_on_calls hX hc read q ht)

end FalconQ64.Refine.FullRust.Public
