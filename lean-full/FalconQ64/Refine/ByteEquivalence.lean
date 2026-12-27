/-
The two local assumptions agree when an ideal reader is supplied.
This result allows the direct byte theorem and the source-parameterized
refinement to be used with precisely the same reached requests.
-/
import FalconQ64.Refine.ByteOriginal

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

/-- Change a public oracle while preserving all histories up to q.
Only rows in the conditional support can extend the prefix. -/
private theorem reach_extend {α : Type} (a b : List Reply → List α → Option Reply)
    (stop : Stop) (tape : PMF α) (q : ℕ)
    (h : ∀ obs, Reach (tapedNext b tape) stop obs → obs.length < q → stop obs = false →
      ∀ row ∈ (rowDist tape).support, a obs row = b obs row)
    (obs : List Reply) (hr : Reach (tapedNext a tape) stop obs) (hl : obs.length ≤ q) :
    Reach (tapedNext b tape) stop obs := by
  induction hr with
  | start => exact .start
  | @step ys y hr hs hy ih =>
    have hlen : ys.length < q := by simp only [List.length_append,
      List.length_cons, List.length_nil] at hl; omega
    obtain ⟨row, hrow, hres⟩ := hy
    exact (ih hlen.le).step hs ⟨row, hrow, (h ys (ih hlen.le) hlen hs row hrow).symm.trans hres⟩

variable (hX : XofStreams p.X) (hc : ClearOk) (read : p.Reader) (q : ℕ)

include hX hc

theorem live_to_bytes (h : p.OnByteCalls q) (ω : Ω) (obs : List Reply)
    (hl : p.Live read q ω obs) : p.ByteLive q ω obs := by
  obtain ⟨hω, hl, hs, hr⟩ := hl
  refine ⟨hω, hl, hs, hr.imp_right ?_⟩
  intro hr
  apply reach_extend (p.api read ω) (p.byteReply ω) (p.stop ω)
    (tapes (p.experiment.key ω) 0) q _ obs hr hl.le
  intro ys hys hlen hstop row hrow
  exact p.api_on_bytes hX hc read ω ys row hrow
    (h.terminates ω ys ⟨hω, hlen, hstop, Or.inr hys⟩)

theorem live_of_bytes (h : p.OnCalls read q) (ω : Ω) (obs : List Reply)
    (hl : p.ByteLive q ω obs) : p.Live read q ω obs := by
  obtain ⟨hω, hl, hs, hr⟩ := hl
  refine ⟨hω, hl, hs, hr.imp_right ?_⟩
  intro hr
  apply reach_extend (p.byteReply ω) (p.api read ω) (p.stop ω)
    (tapes (p.experiment.key ω) 0) q _ obs hr hl.le
  intro ys hys hlen hstop row hrow
  exact (p.api_on_bytes hX hc read ω ys row hrow
    (h.terminates ω ys ⟨hω, hlen, hstop, Or.inr hys⟩)).symm

theorem onCalls_iff_bytes :
    p.OnCalls read q ↔ p.OnByteCalls q := by
  constructor
  · intro h
    exact ⟨fun ω obs hl => h.terminates _ _ (p.live_of_bytes hX hc read q h ω obs hl),
      fun ω obs hl => h.one_query _ _ (p.live_of_bytes hX hc read q h ω obs hl)⟩
  · intro h
    exact ⟨fun ω obs hl => h.terminates _ _ (p.live_to_bytes hX hc read q h ω obs hl),
      fun ω obs hl => h.one_query _ _ (p.live_to_bytes hX hc read q h ω obs hl)⟩

theorem freshBytes_eq (h : p.OnByteCalls q) :
    p.queries read q = p.freshBytes q :=
  p.queries_bytes_on_calls hX hc read q ((p.onCalls_iff_bytes hX hc read q).mpr h).terminates

theorem live_iff_bytes (h : p.OnByteCalls q) (ω : Ω) (obs : List Reply) :
    p.Live read q ω obs ↔ p.ByteLive q ω obs :=
  ⟨p.live_to_bytes hX hc read q h ω obs,
   p.live_of_bytes hX hc read q ((p.onCalls_iff_bytes hX hc read q).mpr h) ω obs⟩

end FalconQ64.Refine.FullRust.Public
