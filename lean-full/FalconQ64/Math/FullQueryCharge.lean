/-
Before each ordinary attempt we require only a bound for the marginal
output distribution at its current private state. The number of TV
charges is the chosen comparison window N, including when the checked
calls take more attempts than N or finish with a failure.
-/
import FalconQ64.Math.FullQueryMarginal
import FalconQ64.Math.FullQueryState

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustQueries (Reply replies collectReplies replies_eq_scan)
open FalconQ64.Math.SigningQueries
open scoped ENNReal

variable {σ Ω : Type}

private theorem prob_map_event {α β : Type} (p : PMF α) (f : α → β) (E : Set β) :
    prob (p.map f) E = prob p (f ⁻¹' E) := by
  rw [prob, prob, PMF.toOuterMeasure_map_apply]

private theorem prob_event_mono {α : Type} (p : PMF α) {E F : Set α} (h : E ⊆ F) :
    prob p E ≤ prob p F := by
  refine ENNReal.toReal_mono ?_ (MeasureTheory.OuterMeasure.mono _ h)
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top _

/-- A state-dependent error guarantee is only used before the forced
failure. It concerns the observable outcome at a single attempt. -/
def ConditionalTV (a : Requests) (b : Stateful σ) (δ : ℝ) : Prop :=
  ∀ obs r, r < lastCounter → ∀ s, tvPMF (FullRetry.marginal (b obs r) s) (a obs) ≤ δ

theorem safe_le_completeWithState (a : Requests) (b : Stateful σ) {δ : ℝ}
    (hδ : 0 ≤ δ) (htv : ConditionalTV a b δ)
    (N : ℕ) (hist : List CandidateOutcome) (obs : List Reply) (r q : ℕ)
    (h : Scanned hist obs r) (s : σ) (F : Set (List Reply)) :
    prob (seqDist (a ∘ replies) N hist) (Safe q obs r F) ≤
      prob (completeWithState b q obs r s) F + (N : ℝ) * δ := by
  have zero (m : ℕ) (hs : List CandidateOutcome) (os : List Reply) (i : ℕ)
      (hscan : Scanned hs os i) (u : σ) :
      prob (seqDist (a ∘ replies) m hs) (Safe 0 os i F) ≤
        prob (completeWithState b 0 os i u) F + (m : ℝ) * δ := by
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hh := safe_le_complete (checked_advances a) m hs os i 0 hscan F
    rw [complete] at hh
    rw [completeWithState]
    refine ENNReal.toReal_mono ?_ hh
    rw [PMF.toOuterMeasure_apply]
    exact PMF.tsum_coe_indicator_ne_top _ _
  induction N generalizing hist obs r q s with
  | zero =>
    cases q with
    | zero => exact zero 0 hist obs r h s
    | succ q =>
      conv => lhs; simp [seqDist, prob, PMF.toOuterMeasure_pure_apply, Safe, collectReplies]
      exact add_nonneg (prob_nonneg _ _) (by positivity)
  | succ N ih =>
    cases q with
    | zero => exact zero _ hist obs r h s
    | succ q =>
      by_cases hr : r < lastCounter
      · rw [seqDist, completeWithState_step b q obs r hr s, Function.comp_apply, h.here,
          Nat.cast_succ, add_mul, one_mul]
        refine bind_marginal_le _ _ Prod.fst _ _ _ _ _ _ (htv obs r hr s) ?_
        intro x
        rw [prob_map_event]
        by_cases ho : x.1 = .retry
        · rw [ite_eq_left ho, ho]
          exact (prob_event_mono _ (safe_retry q obs r F)).trans
            (ih _ _ _ (q + 1) h.retry x.2)
        · rw [ite_eq_right ho]
          exact (prob_event_mono _ (safe_response q obs r F x.1 ho)).trans
            (ih _ _ _ q (h.response x.1 ho) x.2)
      · have he : Safe (q + 1) obs r F = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro xs hx
          exact hr ((Nat.le_add_right _ _).trans_lt hx.2.1)
        conv => lhs; simp [prob, he]
        exact add_nonneg (prob_nonneg _ _) (by positivity)

/-- The finite comparison prefix embeds into the real completed
experiment up to N times the local error, even with persistent state. -/
theorem timely_le_callsWithState (μ : PMF Ω) (a : Ω → Requests) (b : Ω → Stateful σ)
    (start : Ω → σ) {δ : ℝ} (hδ : 0 ≤ δ) (htv : ∀ ω, ConditionalTV (a ω) (b ω) δ)
    (N q : ℕ) (hq : q ≤ queryLimit) (F : Set (Ω × List Reply)) :
    prob (experiment μ fun ω => seqDist (a ω ∘ replies) N []) (timelyEvent (firstReplies q F)) ≤
      prob (callsWithState μ b start q) F + (N : ℝ) * δ := by
  unfold callsWithState experiment
  apply bind_event_le
  intro ω
  rw [prob_map_event, prob_map_event]
  refine le_trans ?_ (safe_le_completeWithState (a ω) (b ω) hδ (htv ω) N [] [] 0 q
    empty_scanned (start ω) _)
  apply prob_event_mono
  intro xs hx
  obtain ⟨hs, hf⟩ := hx
  obtain ⟨hl, hr, he⟩ := early_prefix hq xs hs
  change (ω, (replies (throughCalls queryLimit xs)).take q) ∈ F at hf
  rw [he] at hf
  simp only [Safe, Set.mem_ofPred_eq, Nat.zero_add, List.nil_append,
    ← replies_eq_scan, Set.mem_preimage]
  exact ⟨hl, hr, hf⟩

/-- Public retries, arithmetic failures, exhausting the checked counter,
and calls unfinished at the comparison window are all covered. -/
theorem stateful_charged_prefix (μ : PMF Ω) (a : Ω → Requests) (b : Ω → Stateful σ)
    (start : Ω → σ) {δ : ℝ} (hδ : 0 ≤ δ) (htv : ∀ ω, ConditionalTV (a ω) (b ω) δ)
    (N q : ℕ) (hq : q ≤ queryLimit) (F : Set (Ω × List Reply)) :
    prob (callsWithState μ b start q) F ≤
      prob (experiment μ fun ω => seqDist (a ω ∘ replies) N [])
        (withLimitEvents (firstReplies q F)) + (N : ℝ) * δ := by
  have he : timelyEvent (firstReplies q Fᶜ) = (withLimitEvents (firstReplies q F))ᶜ := by
    ext x
    simp [timelyEvent, firstReplies, withLimitEvents]
  have hc := timely_le_callsWithState μ a b start hδ htv N q hq Fᶜ
  rw [he] at hc
  linarith [prob_add_compl (callsWithState μ b start q) F, prob_add_compl
    (experiment μ fun ω => seqDist (a ω ∘ replies) N []) (withLimitEvents (firstReplies q F))]

end FalconQ64.Math.FullQueryProcess
