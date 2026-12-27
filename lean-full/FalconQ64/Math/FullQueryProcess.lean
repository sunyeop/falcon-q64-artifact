/-
From adaptive attempts to exactly q completed calls in both experiments.
The ideal law uses the full geometric trace. The checked law censors it
at the final u64 counter value, with failure on that value. We compare
their actual reply distributions by an induction on the number of
attempts available to the prefix experiment.
-/
import FalconQ64.Math.QueryWindow
import FalconQ64.Math.FullRetryCall
import FalconQ64.Math.EventTransfer

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustQueries (Reply replies collectReplies replies_eq_scan)
open FalconQ64.Math.SigningQueries
open scoped ENNReal

/-- The next attempt depends on completed calls only. -/
abbrev Requests := List Reply → PMF CandidateOutcome

/-- Call traces give the number of *additional* retries and the response
after the attempts already spent in the current call. -/
abbrev Traces := List Reply → ℕ → PMF FullRetry.Reply

/-- The terminal u64 index forces failure even when the candidate passes. -/
def lastCounter : ℕ := 2^64 - 1

noncomputable def checked (a : Requests) : Traces :=
  fun obs r => FullRetry.checkedTrace (a obs) (lastCounter - r)

noncomputable def ideal (a : Requests) (h : ∀ obs, prob (a obs) {.retry} < 1) : Traces :=
  fun obs _ => FullRetry.ordinaryTrace (a obs) (h obs)

/-- A common one-attempt decomposition before reaching the final counter. -/
def Advances (a : Requests) (T : Traces) : Prop :=
  ∀ obs r, r < lastCounter → T obs r = FullRetry.advance (a obs) (T obs (r + 1))

theorem checked_advances (a : Requests) : Advances a (checked a) := by
  intro obs r hr
  unfold checked
  rw [show lastCounter - r = lastCounter - (r + 1) + 1 by omega, FullRetry.checkedTrace]

theorem ideal_advances (a : Requests) (h : ∀ obs, prob (a obs) {.retry} < 1) :
    Advances a (ideal a h) := fun obs _ _ => FullRetry.ordinaryTrace_unfold (a obs) (h obs)

theorem checked_final (a : Requests) (obs : List Reply) :
    checked a obs lastCounter = PMF.pure (0, .arithmeticFailure) := by
  simp only [checked, Nat.sub_self, FullRetry.checkedTrace]

/-- Only the returned signature, or failure, is released together with
the count. Both actual trace laws put zero mass on a final retry. -/
def result : CandidateOutcome → Option (List ℕ)
  | .accept sig => some sig
  | _ => none

theorem ideal_no_retry (a : Requests) (h : ∀ obs, prob (a obs) {.retry} < 1)
    (obs : List Reply) (r j : ℕ) : ideal a h obs r (j, .retry) = 0 := by
  simp [ideal, FullRetry.ordinaryTrace_apply, FullRetry.responseMass]

theorem checked_no_retry (a : Requests) (obs : List Reply) (r j : ℕ) :
    checked a obs r (j, .retry) = 0 := by
  unfold checked
  generalize lastCounter - r = m
  induction m generalizing j with
  | zero => simp [FullRetry.checkedTrace, PMF.pure_apply]
  | succ m ih =>
    rw [FullRetry.checkedTrace]
    cases j with
    | zero => simp [FullRetry.advance_zero, FullRetry.responseMass]
    | succ j => rw [FullRetry.advance_succ, ih, mul_zero]

/-- Append exactly q new completed replies after obs, starting with r
unreported retries on the current call. Each new call resets r to zero. -/
noncomputable def complete (T : Traces) : ℕ → List Reply → ℕ → PMF (List Reply)
  | 0, obs, _ => PMF.pure obs
  | q + 1, obs, r => (T obs r).bind fun x =>
      complete T q (obs ++ [(result x.2, r + x.1)]) 0

theorem complete_length (T : Traces) (q : ℕ) (obs : List Reply) (r : ℕ)
    (ys : List Reply) (hy : ys ∈ (complete T q obs r).support) :
    ys.length = obs.length + q := by
  induction q generalizing obs r with
  | zero =>
    simp [complete] at hy
    simp [hy]
  | succ q ih =>
    rw [complete] at hy
    obtain ⟨x, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    rw [ih _ _ hx, List.length_append, List.length_singleton]
    omega

/-- Condition the complete-call law on the next independent attempt. -/
theorem complete_step {a : Requests} {T : Traces} (ha : Advances a T)
    (q : ℕ) (obs : List Reply) (r : ℕ) (hr : r < lastCounter) :
    complete T (q + 1) obs r = (a obs).bind fun o =>
      if o = .retry then complete T (q + 1) obs (r + 1)
      else complete T q (obs ++ [(result o, r)]) 0 := by
  rw [complete, ha obs r hr, FullRetry.advance, PMF.bind_bind]
  congr 1
  funext o
  by_cases ho : o = .retry
  · rw [ite_eq_left ho, ite_eq_left ho, PMF.bind_map, complete]
    congr 1
    funext x
    simp [FullRetry.increment, show r + (x.1 + 1) = r + 1 + x.1 by omega]
  · rw [ite_eq_right ho, ite_eq_right ho, PMF.pure_bind]
    rfl

/-- The list of released responses after any continuation of hist. -/
def Scanned (hist : List CandidateOutcome) (obs : List Reply) (r : ℕ) : Prop :=
  ∀ xs, replies (hist ++ xs) = obs ++ collectReplies r xs

theorem empty_scanned : Scanned [] [] 0 := by
  intro xs
  simpa using replies_eq_scan xs

theorem Scanned.here {hist : List CandidateOutcome} {obs : List Reply} {r : ℕ}
    (h : Scanned hist obs r) : replies hist = obs := by
  simpa [collectReplies] using h []

theorem Scanned.retry {hist : List CandidateOutcome} {obs : List Reply} {r : ℕ}
    (h : Scanned hist obs r) : Scanned (hist ++ [.retry]) obs (r + 1) := by
  intro xs
  simpa [collectReplies] using h (.retry :: xs)

theorem Scanned.response {hist : List CandidateOutcome} {obs : List Reply} {r : ℕ}
    (h : Scanned hist obs r) (o : CandidateOutcome) (ho : o ≠ .retry) :
    Scanned (hist ++ [o]) (obs ++ [(result o, r)]) 0 := by
  intro xs
  cases o with
  | retry => exact False.elim (ho rfl)
  | arithmeticFailure => simpa [collectReplies, result] using h (.arithmeticFailure :: xs)
  | accept sig => simpa [collectReplies, result] using h (.accept sig :: xs)

/-- Timely completion of q further calls in the attempt prefix. The total
number of retries through the qth call also bounds each single counter. -/
def Safe (q : ℕ) (obs : List Reply) (r : ℕ) (F : Set (List Reply)) :
    Set (List CandidateOutcome) :=
  {xs | q ≤ (collectReplies r xs).length ∧
    r + (throughCalls q xs).count .retry < lastCounter ∧
    obs ++ (collectReplies r xs).take q ∈ F}

theorem safe_retry (q : ℕ) (obs : List Reply) (r : ℕ) (F : Set (List Reply)) :
    (List.cons .retry) ⁻¹' Safe (q + 1) obs r F ⊆ Safe (q + 1) obs (r + 1) F := by
  intro xs hx
  simp [Safe, collectReplies, throughCalls] at hx ⊢
  exact ⟨hx.1, by omega, hx.2.2⟩

theorem safe_response (q : ℕ) (obs : List Reply) (r : ℕ) (F : Set (List Reply))
    (o : CandidateOutcome) (ho : o ≠ .retry) :
    (List.cons o) ⁻¹' Safe (q + 1) obs r F ⊆ Safe q (obs ++ [(result o, r)]) 0 F := by
  intro xs hx
  cases o with
  | retry => exact False.elim (ho rfl)
  | arithmeticFailure | accept =>
    simp [Safe, collectReplies, throughCalls, result] at hx ⊢
    exact ⟨hx.1, by omega, hx.2.2⟩

private theorem outer_le_one {α : Type} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  exact (tsum_le_tsum fun x => Set.indicator_le_self' (fun _ _ => zero_le) x).trans
    (PMF.tsum_coe p).le

private theorem safe_zero (p : PMF (List CandidateOutcome)) (T : Traces)
    (obs : List Reply) (r : ℕ) (F : Set (List Reply)) :
    p.toOuterMeasure (Safe 0 obs r F) ≤ (complete T 0 obs r).toOuterMeasure F := by
  rw [complete, PMF.toOuterMeasure_pure_apply]
  by_cases h : obs ∈ F
  · rw [ite_eq_left h]
    exact outer_le_one _ _
  · have he : Safe 0 obs r F = ∅ := by ext xs; simp [Safe, h]
    simp [he]

/-- Every safe outcome seen in a finite attempt prefix occurs with at
least that probability in the genuine completed-call experiment. -/
theorem safe_le_complete {a : Requests} {T : Traces} (ha : Advances a T)
    (N : ℕ) (hist : List CandidateOutcome) (obs : List Reply) (r q : ℕ)
    (h : Scanned hist obs r) (F : Set (List Reply)) :
    (seqDist (a ∘ replies) N hist).toOuterMeasure (Safe q obs r F) ≤
      (complete T q obs r).toOuterMeasure F := by
  induction N generalizing hist obs r q with
  | zero =>
    cases q with
    | zero => exact safe_zero _ _ _ _ _
    | succ q => simp [seqDist, PMF.toOuterMeasure_pure_apply, Safe, collectReplies]
  | succ N ih =>
    cases q with
    | zero => exact safe_zero _ _ _ _ _
    | succ q =>
      by_cases hr : r < lastCounter
      · rw [seqDist, complete_step ha q obs r hr, PMF.toOuterMeasure_bind_apply,
          PMF.toOuterMeasure_bind_apply, Function.comp_apply, h.here]
        refine tsum_le_tsum fun o => mul_le_mul_of_nonneg_left ?_ zero_le
        rw [PMF.toOuterMeasure_map_apply]
        by_cases ho : o = .retry
        · subst o
          rw [ite_eq_left rfl]
          refine le_trans ?_ (ih _ _ _ (q + 1) h.retry)
          apply MeasureTheory.OuterMeasure.mono
          exact safe_retry q obs r F
        · rw [ite_eq_right ho]
          refine le_trans ?_ (ih _ _ _ q (h.response o ho))
          apply MeasureTheory.OuterMeasure.mono
          exact safe_response q obs r F o ho
      · have he : Safe (q + 1) obs r F = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro xs hx
          exact hr ((Nat.le_add_right _ _).trans_lt hx.2.1)
        simp [he]

variable {Ω : Type}

/-- Distribution of the key, adversary coins and exactly q replies.
A failure is a reply. The per-call counter starts at zero. -/
noncomputable def calls (μ : PMF Ω) (T : Ω → Traces) (q : ℕ) : PMF (Ω × List Reply) :=
  experiment μ fun ω => complete (T ω) q [] 0

theorem calls_length (μ : PMF Ω) (T : Ω → Traces) (q : ℕ) (z : Ω × List Reply)
    (hz : z ∈ (calls μ T q).support) : z.2.length = q := by
  obtain ⟨ω, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨ys, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  simpa using complete_length (T ω) q [] 0 ys hy

/-- Timely forgeries in any finite prefix are covered by forgeries on the
actual q completed replies. The proof also covers q=0. -/
theorem timely_le_calls (μ : PMF Ω) (a : Ω → Requests) (T : Ω → Traces)
    (h : ∀ ω, Advances (a ω) (T ω)) (N q : ℕ) (hq : q ≤ queryLimit)
    (F : Set (Ω × List Reply)) :
    prob (experiment μ fun ω => seqDist (a ω ∘ replies) N []) (timelyEvent (firstReplies q F)) ≤
      prob (calls μ T q) F := by
  unfold prob
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _)) ?_
  unfold calls experiment
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun ω => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (safe_le_complete (h ω) N [] [] 0 q empty_scanned _)
  apply MeasureTheory.OuterMeasure.mono
  intro xs hx
  obtain ⟨hs, hf⟩ := hx
  obtain ⟨hl, hr, he⟩ := early_prefix hq xs hs
  change (ω, (replies (throughCalls queryLimit xs)).take q) ∈ F at hf
  rw [he] at hf
  simp only [Safe, Set.mem_ofPred_eq, Nat.zero_add, List.nil_append,
    ← replies_eq_scan, Set.mem_preimage]
  exact ⟨hl, hr, hf⟩

theorem prob_add_compl {α : Type} (p : PMF α) (E : Set α) :
    prob p E + prob p Eᶜ = 1 := by
  classical
  have hp := dens_isProb p
  rw [prob_eq_massOn, prob_eq_massOn]
  unfold massOn
  rw [← (hp.summable.indicator E).tsum_add (hp.summable.indicator Eᶜ)]
  refine Eq.trans (tsum_congr ?_) hp.tsum_one
  intro x
  by_cases hx : x ∈ E <;> simp [hx]

/-- On the fixed-point side every late path is counted as a forgery.
The complementary event therefore implies a timely non-forgery. -/
theorem calls_le_with_limits (μ : PMF Ω) (a : Ω → Requests) (T : Ω → Traces)
    (h : ∀ ω, Advances (a ω) (T ω)) (N q : ℕ) (hq : q ≤ queryLimit)
    (F : Set (Ω × List Reply)) :
    prob (calls μ T q) F ≤
      prob (experiment μ fun ω => seqDist (a ω ∘ replies) N []) (withLimitEvents (firstReplies q F)) := by
  have he : timelyEvent (firstReplies q Fᶜ) = (withLimitEvents (firstReplies q F))ᶜ := by
    ext x
    simp [timelyEvent, firstReplies, withLimitEvents]
  have hc := timely_le_calls μ a T h N q hq Fᶜ
  rw [he] at hc
  linarith [prob_add_compl (calls μ T q) F, prob_add_compl
    (experiment μ fun ω => seqDist (a ω ∘ replies) N []) (withLimitEvents (firstReplies q F))]

end FalconQ64.Math.FullQueryProcess
