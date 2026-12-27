/-
Proposition 3 with an extra allowance for disagreement at the public API.
The allowance is small enough to charge it once for each completed call.
The external error case is counted as a missing signature, and costs the
entire attempt budget when computing the mean.
-/
import FalconQ64.Math.FullRetryAdaptive
import FalconQ64.Math.FullQueryMarginal

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace FalconQ64.Math.FullRetry

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (saltAtt)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine
open FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.FullRegular (prob_map prob_bind_le prob_congr_support tv_of_agrees)
open FalconQ64.Math.QueryHash (context Terminates)
open FalconQ64.Math.QueryRetry (CallTail noSignature retry_le_noSignature)
open scoped ENNReal

variable {σ α β γ Ω : Type} {n : ℕ}

private theorem failure_budget_nonneg : (0 : ℝ) ≤ 1 / 2^868 - 1 / 2^1700 := by norm_num

/-- Use the actual geometric estimate before rounding to the published
failure bound. The counter failure is charged even on a valid candidate. -/
private theorem public_failure_slack (step : ℕ → Transition σ)
    (h : ∀ i, i < lastCounter → ∀ s,
      prob (marginal (step i) s) noSignature < firstLimit n ∧
      prob (marginal (step i) s) {.arithmeticFailure} ≤ 1 / 2^869) (s : σ) :
    prob (publicTrace step s) {x | result x.2 = none} ≤ 1 / 2^868 - 1 / 2^1700 := by
  let clipped := fun i => if i < lastCounter then step i else step 0
  have hm (t : ℕ × σ) : prob (marginal (indexStep clipped) t) noSignature < firstLimit n ∧
      prob (marginal (indexStep clipped) t) {.arithmeticFailure} ≤ 1 / 2^869 := by
    obtain ⟨i, u⟩ := t
    rw [marginal_indexStep]
    unfold clipped
    split
    · exact h i (by assumption) u
    · exact h 0 (by norm_num [lastCounter]) u
  have hr (t : ℕ × σ) : prob (marginal (indexStep clipped) t) {.retry} ≤ 11/5000 :=
    (retry_le_noSignature _).trans ((hm t).1.le.trans (firstLimit_le n))
  have hc : CallTail (fun i => (11/5000 : ℝ)^i) :=
    ⟨fun _ => by positivity, pow_zero _, fun i => (pow_succ _ i).le⟩
  have hf := checkedWithState_failure (indexStep clipped) (by norm_num) (by norm_num)
    (by norm_num) hr (fun t => (hm t).2) lastCounter (0, s)
  rw [publicTrace, traceWithExit_fst_of_agree step clipped 0 lastCounter s (fun i _ hi => by
    unfold clipped
    rw [ite_eq_left (show i < lastCounter by omega)])]
  refine (prob_congr_support _ _ {x | x.2 = .arithmeticFailure} ?_).trans_le
    ((hf.trans (add_le_add le_rfl hc.counter)).trans (by norm_num))
  intro x hx
  have hn := checkedWithState_no_retry _ _ _ x hx
  cases ho : x.2 <;> simp [result, ho] at hn ⊢

private theorem stopped_failure_slack (b : Stateful σ) (stop : Stop)
    (h : ∀ obs s, prob (publicTrace (b obs) s) {x | result x.2 = none} ≤
      1 / 2^868 - 1 / 2^1700)
    (q : ℕ) (obs : List RustQueries.Reply) (s : σ) (hh : ¬ failedHistory obs) :
    prob (stoppedWithState b stop q obs s) {ys | failedHistory ys} ≤
      q * (1 / 2^868 - 1 / 2^1700) := by
  induction q generalizing obs s with
  | zero => simp [stoppedWithState, prob, PMF.toOuterMeasure_pure_apply, hh]
  | succ q ih =>
    have hd := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) failure_budget_nonneg
    rw [stoppedWithState]
    split
    · rw [prob, PMF.toOuterMeasure_pure_apply, ite_eq_right (by exact hh),
        ENNReal.toReal_zero]
      exact mul_nonneg (Nat.cast_nonneg _) failure_budget_nonneg
    · have he := h obs s
      rw [publicTrace, prob_map] at he
      refine (bind_event_le _ _ PMF.pure _ (Prod.fst ⁻¹' {x : Reply | result x.2 = none})
        (q * (1 / 2^868 - 1 / 2^1700)) ?_).trans ?_
      · intro x
        rw [prob, prob, PMF.toOuterMeasure_pure_apply]
        by_cases hx : result x.1.2 = none
        · rw [ite_eq_left (by exact hx), ENNReal.toReal_one]
          exact (prob_le_one _ _).trans (le_add_of_nonneg_right hd)
        · rw [ite_eq_right (by exact hx), ENNReal.toReal_zero, zero_add]
          apply ih
          rintro ⟨y, hy, hy'⟩
          rcases List.mem_append.mp hy with hy | hy
          · exact hh ⟨y, hy, hy'⟩
          · obtain rfl := List.mem_singleton.mp hy
            exact hx hy'
      · rw [PMF.bind_pure]
        refine (add_le_add he le_rfl).trans_eq ?_
        push_cast
        ring

/-- A reserve for an additional API fault at each signing query. All
q calls count in the upper bound, including the last possible one. -/
theorem execution_failure_of_tv_slack (μ : PMF Ω) (key : Ω → ForgeryBound.ReturnedKey n)
    (Q : Ω → Walk.Target → PMF (List ℤ)) (hQ : ∀ ω, SamplerComparison (key ω) (Q ω))
    (X : List ℕ → ℕ → ℕ) (M : Ω → List RustQueries.Reply → List ℕ)
    (ht : ∀ ω obs, Terminates (key ω) X (M ω obs))
    (hp : ∀ ω obs, OneQueryBound (key ω) (Q ω) X (M ω obs))
    (tape : Ω → PMF α) (observe : Ω → Observe σ α) (next : Ω → Update σ α)
    (start : Ω → σ) (stop : Ω → Stop)
    (htv : ∀ ω, ConditionalTV (fun obs =>
      saltAtt (attempt (key ω) (Q ω)) (context (key ω) X (M ω obs)))
      (queryStep (tape ω) (observe ω) (next ω)) ((2:ℝ)^(-(1783:ℝ)))) (q : ℕ) :
    prob (execution μ tape observe next start stop q) {x | failedHistory x.2} ≤
      q * (1 / 2^868 - 1 / 2^1700) := by
  rw [execution_eq, stoppedCallsWithState, experiment]
  apply prob_bind_le
  intro ω _
  rw [prob_map]
  refine stopped_failure_slack _ (stop ω) ?_ q [] (start ω) (by simp [failedHistory])
  intro obs s
  exact public_failure_slack (n := n) _ (fun i hi t =>
    observed_attempt_bounds _ _ (hQ ω) (tree_comparison _) X _ (ht ω obs) (hp ω obs) _
      (htv ω obs i hi t)) s

/-- One row contains the last checked attempt as well as the preceding
ordinary attempts. The execution only reads its reached prefix. -/
noncomputable def rowDist (tape : PMF α) : PMF (List α) :=
  seqDist (fun _ => tape) (lastCounter + 1) []

/-- No signature was returned on the first attempt. External errors,
reported failures and calls with a positive retry count all belong here. -/
def apiMissFirst : Set (Option RustQueries.Reply) := {x | ¬ ∃ sig, x = some (some sig, 0)}

/-- A missing API reply and a reply without a signature both count. -/
def apiFailure : Set (Option RustQueries.Reply) := {x | x.bind Prod.fst = none}

/-- An external error is charged the entire budget of the call. -/
def apiAttempts : Option RustQueries.Reply → ℕ
  | none => 2^64
  | some y => y.2 + 1

noncomputable def apiMean (ν : PMF (Option RustQueries.Reply)) : ℝ :=
  ∑' y, dens ν y * (apiAttempts y : ℝ)

structure ApiSuccess (n : ℕ) (ν : PMF (Option RustQueries.Reply)) : Prop where
  first : prob ν apiMissFirst < firstLimit n
  failure : prob ν apiFailure < 1 / 2^868
  summable : Summable fun y => dens ν y * (apiAttempts y : ℝ)
  mean : apiMean ν < 100221 / 100000

private def publicApi (x : Reply) : Option RustQueries.Reply := some (result x.2, x.1)

/-- A returned signature with zero retries is exactly what matters
here. The bound does not require independence from the exit state. -/
private theorem public_first (step : ℕ → Transition σ) (s : σ) :
    prob ((publicTrace step s).map publicApi) apiMissFirst ≤
      prob (marginal (step 0) s) noSignature := by
  rw [prob_map, publicTrace, prob_map, marginal, prob_map]
  suffices ∀ j : ℕ, prob (traceWithExit step 0 (j + 1) s)
      (Prod.fst ⁻¹' (publicApi ⁻¹' apiMissFirst)) ≤
      prob (step 0 s) (Prod.fst ⁻¹' noSignature) by
    rw [show lastCounter = lastCounter - 1 + 1 by norm_num [lastCounter]]
    exact this _
  intro j
  rw [traceWithExit]
  refine (bind_event_le _ _ PMF.pure _ (Prod.fst ⁻¹' noSignature) 0 ?_).trans ?_
  · intro x
    by_cases h : x.1 = .retry
    · rw [add_zero]
      refine (prob_le_one _ _).trans ?_
      simp [prob, PMF.toOuterMeasure_pure_apply, h, noSignature]
    · cases ho : x.1 <;>
        simp [prob, PMF.toOuterMeasure_pure_apply, ho, publicApi, apiMissFirst,
          result, noSignature] at h ⊢
  · rw [PMF.bind_pure, add_zero]

private theorem cost_sum_map (μ : PMF α) (f : α → β) (c : β → ℕ) :
    (∑' y, (μ.map f) y * (c y : ℝ≥0∞)) = ∑' x, μ x * (c (f x) : ℝ≥0∞) := by
  classical
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (f x)]
  · simp
  · intro y hy
    simp [hy]

/-- Compare expectations directly on the common row law. This also proves
summability for the API, so the real tsum represents an actual mean. -/
private theorem api_mean_of_coupling (μ : PMF α) (model : α → Reply)
    (api : α → Option RustQueries.Reply) (h : CallBound (μ.map model))
    (hcount : ∀ z ∈ μ.support, ∀ y, api z = some y → y.2 ≤ lastCounter)
    (hbad : prob μ {z | api z ≠ publicApi (model z)} ≤ (2:ℝ)^(-(1782:ℝ))) :
    (Summable fun y => dens (μ.map api) y * (apiAttempts y : ℝ)) ∧
      apiMean (μ.map api) < 100221 / 100000 := by
  classical
  let A := {z | api z ≠ publicApi (model z)}
  let c := fun y : Reply => y.1 + 1
  have hcost (z : α) (hz : z ∈ μ.support) : apiAttempts (api z) ≤ 2^64 := by
    cases he : api z with
    | none => exact le_rfl
    | some y =>
      have hc := hcount z hz y he
      unfold lastCounter at hc
      exact Nat.succ_le_of_lt (by omega)
  have hf : (∑' y, (μ.map model) y * (c y : ℝ≥0∞)) ≠ ∞ := by
    have he := ENNReal.ofReal_tsum_of_nonneg
      (fun y => mul_nonneg ((dens_isProb (μ.map model)).nonneg y)
        (by positivity : 0 ≤ (y.1 : ℝ) + 1)) h.summable
    simp only [dens, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((μ.map model).apply_ne_top _),
      ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 1),
      ENNReal.ofReal_natCast, ENNReal.ofReal_one] at he
    simp only [c, Nat.cast_add, Nat.cast_one]
    rw [← he]
    exact ENNReal.ofReal_ne_top
  have hle : (∑' y, (μ.map api) y * (apiAttempts y : ℝ≥0∞)) ≤
      (∑' y, (μ.map model) y * (c y : ℝ≥0∞)) + μ.toOuterMeasure A * 2^64 := by
    rw [cost_sum_map, cost_sum_map, PMF.toOuterMeasure_apply,
      ← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ μ.support
    · by_cases ha : z ∈ A
      · rw [Set.indicator_of_mem ha]
        refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_right ?_ _)
        exact_mod_cast hcost z hz
      · have he : api z = publicApi (model z) := not_not.mp ha
        rw [Set.indicator_of_notMem ha, zero_mul, add_zero, he]
        exact le_rfl
    · simp [(PMF.apply_eq_zero_iff _ _).2 hz]
  have hA : μ.toOuterMeasure A ≠ ∞ := by
    rw [PMF.toOuterMeasure_apply]
    exact μ.tsum_coe_indicator_ne_top _
  have hmul := ENNReal.mul_ne_top hA (by finiteness : (2:ℝ≥0∞)^64 ≠ ∞)
  have hfin := ENNReal.add_ne_top.mpr ⟨hf, hmul⟩
  have hapi := ne_top_of_le_ne_top hfin hle
  refine ⟨?_, ?_⟩
  · simpa only [dens, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
      ENNReal.summable_toReal hapi
  · have hm := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_add hf hmul, ENNReal.toReal_mul,
      ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hapi),
      ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hf)] at hm
    have hm' : apiMean (μ.map api) ≤ meanAttempts (μ.map model) + prob μ A * 2^64 := by
      simpa only [apiMean, meanAttempts, prob, dens, c, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one, ENNReal.toReal_one,
        ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
        ENNReal.toReal_pow, ENNReal.toReal_ofNat] using hm
    have hb : prob μ A ≤ (2:ℝ)^(-(84:ℝ)) :=
      hbad.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    exact hm'.trans_lt ((add_le_add h.mean (mul_le_mul_of_nonneg_right hb
      (by positivity : (0:ℝ) ≤ 2^64))).trans_lt (by norm_num))

/-- Proposition 3 for a public API. The attempt comparison is conditional
on the full hidden state and attempt index. The API agreement bound is
on a complete row, and counts an error returned outside the retry loop.
The counter range is needed even on rows with such a disagreement. -/
theorem api_success_of_tv (k : ForgeryBound.ReturnedKey n)
    (Q : Walk.Target → PMF (List ℤ)) (hQ : SamplerComparison k Q)
    (X : List ℕ → ℕ → ℕ) (M : List ℕ) (ht : Terminates k X M) (hp : OneQueryBound k Q X M)
    (tape : PMF α) (observe : ℕ → σ → α → CandidateOutcome) (next : ℕ → σ → α → σ)
    (htv : ∀ i, i < lastCounter → ∀ t,
      tvPMF (marginal (tapeStep tape (observe i) (next i)) t)
        (saltAtt (attempt k Q) (context k X M)) ≤ (2:ℝ)^(-(1783:ℝ)))
    (s : σ) (api : List α → Option RustQueries.Reply)
    (hcount : ∀ row ∈ (rowDist tape).support, ∀ y, api row = some y → y.2 ≤ lastCounter)
    (hbad : prob (rowDist tape) {row | api row ≠
      some (result (executeWithExit observe next 0 lastCounter s row).1.2,
        (executeWithExit observe next 0 lastCounter s row).1.1)} ≤ (2:ℝ)^(-(1782:ℝ))) :
    ApiSuccess n ((rowDist tape).map api) := by
  let step := fun i => tapeStep tape (observe i) (next i)
  let model := Prod.fst ∘ executeWithExit observe next 0 lastCounter s
  have he : (rowDist tape).map model = publicTrace step s := by
    rw [rowDist, show model = Prod.fst ∘ executeWithExit observe next 0 lastCounter s
      from rfl, ← PMF.map_comp, executeWithExit_dist]
    rfl
  have hc : CallBound ((rowDist tape).map model) := by
    rw [he]
    exact (public_success_of_tv k Q hQ X M ht hp step htv s).call
  obtain ⟨hs, hm⟩ := api_mean_of_coupling _ model api hc hcount hbad
  have hv : tvPMF ((rowDist tape).map api) ((publicTrace step s).map publicApi) ≤
      (2:ℝ)^(-(1782:ℝ)) := by
    rw [← he, PMF.map_comp]
    exact (tv_of_agrees _ _ _ {z | api z ≠ publicApi (model z)}
      (fun _ _ hz => not_not.mp hz)).trans hbad
  refine ⟨(event_of_tv apiMissFirst hv).trans_lt ?_,
    (event_of_tv apiFailure hv).trans_lt ?_, hs, hm⟩
  · have h₀ := event_of_tv noSignature (htv 0 (by norm_num [lastCounter]) s)
    have h₁ := (first_attempt_with_margin k Q hQ (tree_comparison k) X M ht hp).2
    refine (add_le_add ((public_first step s).trans h₀) le_rfl).trans_lt
      (lt_of_le_of_lt ?_ h₁)
    rw [add_assoc]
    exact add_le_add le_rfl (by norm_num)
  · rw [prob_map]
    have hf := public_failure_slack (n := n) step (fun i hi t =>
      observed_attempt_bounds k Q hQ (tree_comparison k) X M ht hp _ (htv i hi t)) s
    exact (add_le_add hf le_rfl).trans_lt (by norm_num)

end FalconQ64.Math.FullRetry
