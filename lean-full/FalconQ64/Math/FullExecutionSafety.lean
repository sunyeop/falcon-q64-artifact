/-
A second bound for the full checked execution. A per-attempt exceptional
event is charged only when its attempt is reached. The estimate applies
even if the observed outcome and the next private state both depend on
the exceptional tape.
-/
import FalconQ64.Math.FullQueryExecution
import FalconQ64.Math.FullTransferStream

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Math.FullRetry (executeWithExit)
open scoped ENNReal

variable {α σ Ω : Type}

private theorem finite_mass (p : PMF α) (A : Set α) : p.toOuterMeasure A ≠ ∞ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top _

/-- A fault can occur now, or later when the branch in R is taken.
The tail bound is conditional on the actual first input. -/
theorem cons_fault (p : PMF α) (k : α → PMF (List α))
    (E : Set (List α)) (A R : Set α) {b : ℝ} (hb : 0 ≤ b)
    (hout : ∀ x, x ∉ A → x ∉ R → ∀ xs, x :: xs ∉ E)
    (hin : ∀ x, x ∉ A → x ∈ R → prob (k x) (List.cons x ⁻¹' E) ≤ b) :
    prob (p.bind fun x => (k x).map (List.cons x)) E ≤ prob p A + prob p R * b := by
  classical
  have hm : (p.bind fun x => (k x).map (List.cons x)).toOuterMeasure E ≤
      p.toOuterMeasure A + p.toOuterMeasure R * ENNReal.ofReal b := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      ← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      have hle : (k x).toOuterMeasure (List.cons x ⁻¹' E) ≤ 1 := by
        rw [PMF.toOuterMeasure_apply]
        exact (tsum_le_tsum fun y => Set.indicator_le_self' (fun _ _ => zero_le) y).trans
          (PMF.tsum_coe _).le
      exact mul_le_of_le_one_right (by positivity) hle
    by_cases hr : x ∈ R
    · rw [Set.indicator_of_mem hr]
      have hf := ENNReal.ofReal_le_ofReal (hin x hx hr)
      rw [prob, ENNReal.ofReal_toReal (finite_mass _ _)] at hf
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_right hf _)
    · have he : List.cons x ⁻¹' E = ∅ := by
        ext xs
        exact iff_false_intro (hout x hx hr xs)
      simp [he]
  have hf := ENNReal.mul_ne_top (finite_mass p R) (ENNReal.ofReal_ne_top (r := b))
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite_mass p A, hf⟩) hm
  rw [ENNReal.toReal_add (finite_mass p A) hf, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at ht
  exact ht

abbrev SafeStep (σ α : Type) := List Reply → ℕ → σ → α → Prop

/-- On an input row with exactly 2^64 entries the final slot is also
checked. Its censored outcome cannot trigger a further iteration. -/
def callSafe (observe : Observe σ α) (next : Update σ α) (safe : SafeStep σ α)
    (obs : List Reply) : ℕ → σ → List α → Prop
  | _, _, [] => True
  | r, s, z :: zs => safe obs r s z ∧
      (observe obs r s z = .retry → callSafe observe next safe obs (r+1) (next obs r s z) zs)

/-- Exactly the rows reached by executeQueries are considered, starting
at the empty history or at any supplied observation prefix. -/
def queriesSafe (observe : Observe σ α) (next : Update σ α) (safe : SafeStep σ α)
    (stop : Stop) : List Reply → σ → List (List α) → Prop
  | _, _, [] => True
  | obs, s, zs :: tail =>
    stop obs = false → callSafe observe next safe obs 0 s zs ∧
      let x := executeWithExit (observe obs) (next obs) 0 lastCounter s zs
      queriesSafe observe next safe stop (obs ++ [(result x.1.2, x.1.1)]) x.2 tail

variable (tape : PMF α) (observe : Observe σ α) (next : Update σ α) (safe : SafeStep σ α)
  {δ ρ b : ℝ}

/-- A fixed point of the one-step fault estimate bounds every finite row. -/
theorem call_fault (hb : 0 ≤ b) (hfixed : δ + ρ * b ≤ b)
    (hs : ∀ obs r s, prob tape {z | ¬ safe obs r s z} ≤ δ)
    (hr : ∀ obs r s, prob tape {z | observe obs r s z = .retry} ≤ ρ)
    (obs : List Reply) (r : ℕ) (s : σ) (j : ℕ) (pre : List α) :
    prob (seqDist (fun _ => tape) j pre) {zs | ¬ callSafe observe next safe obs r s zs} ≤ b := by
  induction j generalizing r s pre with
  | zero => simpa [seqDist, prob, PMF.toOuterMeasure_pure_apply, callSafe] using hb
  | succ j ih =>
    rw [seqDist]
    refine (cons_fault tape _ _ {z | ¬ safe obs r s z} {z | observe obs r s z = .retry}
      hb ?_ ?_).trans ((add_le_add (hs obs r s)
        (mul_le_mul_of_nonneg_right (hr obs r s) hb)).trans hfixed)
    · intro z hz hne zs h
      exact h (by rw [callSafe]; exact ⟨not_not.mp hz, fun he => (hne he).elim⟩)
    · intro z hz hretry
      have he : List.cons z ⁻¹' {xs | ¬ callSafe observe next safe obs r s xs} =
          {xs | ¬ callSafe observe next safe obs (r+1) (next obs r s z) xs} := by
        have hgood : safe obs r s z := not_not.mp hz
        have heq : observe obs r s z = .retry := hretry
        ext xs
        simp [callSafe, hgood, heq]
      rw [he]
      exact ih _ _ _

/-- All completed queries, with the same stopping rule and state updates
as the actual execution. No potentially reached attempt is discarded. -/
theorem queries_fault (hb : 0 ≤ b) (hfixed : δ + ρ * b ≤ b)
    (hs : ∀ obs r s, prob tape {z | ¬ safe obs r s z} ≤ δ)
    (hr : ∀ obs r s, prob tape {z | observe obs r s z = .retry} ≤ ρ)
    (stop : Stop) (obs : List Reply) (s : σ) (q : ℕ) (pre : List (List α)) :
    prob (seqDist (fun _ => seqDist (fun _ => tape) (lastCounter+1) []) q pre)
      {rows | ¬ queriesSafe observe next safe stop obs s rows} ≤ (q : ℝ) * b := by
  let row := seqDist (fun _ => tape) (lastCounter+1) []
  induction q generalizing obs s pre with
  | zero => simp [seqDist, prob, PMF.toOuterMeasure_pure_apply, queriesSafe]
  | succ q ih =>
    by_cases halt : stop obs = false
    · rw [seqDist]
      have hrow := call_fault tape observe next safe hb hfixed hs hr obs 0 s (lastCounter+1) []
      have hu : prob row Set.univ = 1 := by
        rw [prob, PMF.toOuterMeasure_apply]
        simp [PMF.tsum_coe]
      refine (cons_fault row _ _ {zs | ¬ callSafe observe next safe obs 0 s zs} Set.univ
        (show 0 ≤ (q : ℝ) * b by positivity) ?_ ?_).trans ?_
      · intro zs _ hn
        exact (hn (Set.mem_univ _)).elim
      · intro zs hz _
        let x := executeWithExit (observe obs) (next obs) 0 lastCounter s zs
        have hg : callSafe observe next safe obs 0 s zs := not_not.mp hz
        have he : List.cons zs ⁻¹' {rows | ¬ queriesSafe observe next safe stop obs s rows} =
            {rows | ¬ queriesSafe observe next safe stop
              (obs ++ [(result x.1.2, x.1.1)]) x.2 rows} := by
          ext rows
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, queriesSafe, halt, true_implies, hg,
            true_and, x]
        rw [he]
        exact ih _ _ _
      · rw [hu, one_mul, Nat.cast_succ, add_mul, one_mul, add_comm]
        exact add_le_add le_rfl hrow
    · have he : {rows | ¬ queriesSafe observe next safe stop obs s rows} = ∅ := by
        ext rows
        cases rows <;> simp [queriesSafe, halt]
      rw [he]
      simpa [prob] using (show 0 ≤ (↑(q+1) : ℝ) * b by positivity)

/-- The geometric sum for all reached attempts fits the same power-of-two
allowance as the comparison window used for Theorem 5. -/
theorem all_calls_fault (hs : ∀ obs r s, prob tape {z | ¬ safe obs r s z} ≤
      (2 : ℝ)^(-(1783 : ℝ)))
    (hr : ∀ obs r s, prob tape {z | observe obs r s z = .retry} ≤ 11 / 5000)
    (stop : Stop) (s : σ) (q : ℕ) (hq : q ≤ 2^64) :
    prob (queryTapes tape q) {rows | ¬ queriesSafe observe next safe stop [] s rows} ≤
      (2 : ℝ)^(-(1718 : ℝ)) := by
  let ε : ℝ := 2^(-(1783 : ℝ))
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hq' : (q : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) := by exact_mod_cast hq
  refine (queries_fault tape observe next safe (b := 2 * ε) (by positivity)
    (by change ε + 11 / 5000 * (2 * ε) ≤ 2 * ε; linarith only [hε])
    hs hr stop [] s q []).trans ?_
  refine (mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ 2 * ε)).trans_eq ?_
  rw [← mul_assoc, ← pow_succ]
  unfold ε
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  congr 1
  norm_num

/-- A common key distribution and adversarial coins may be sampled first.
The coins occur in the event, so no independence from them is assumed. -/
theorem experiment_fault (μ : PMF Ω) (t : Ω → PMF α)
    (out : Ω → Observe σ α) (update : Ω → Update σ α) (valid : Ω → SafeStep σ α)
    (hs : ∀ ω obs r s, prob (t ω) {z | ¬ valid ω obs r s z} ≤ (2 : ℝ)^(-(1783 : ℝ)))
    (hr : ∀ ω obs r s, prob (t ω) {z | out ω obs r s z = .retry} ≤ 11 / 5000)
    (stop : Ω → Stop) (initial : Ω → σ) (q : ℕ) (hq : q ≤ 2^64) :
    prob (experiment μ fun ω => queryTapes (t ω) q)
      {x | ¬ queriesSafe (out x.1) (update x.1) (valid x.1) (stop x.1) [] (initial x.1) x.2} ≤
      (2 : ℝ)^(-(1718 : ℝ)) := by
  unfold experiment
  apply FullRegular.prob_bind_le
  intro ω _
  rw [FullRegular.prob_map]
  exact all_calls_fault (t ω) (out ω) (update ω) (valid ω) (hs ω) (hr ω)
    (stop ω) (initial ω) q hq

end FalconQ64.Math.FullQueryProcess
