/-
A per-call hybrid for the stream advantage in the main text.
The challenge is one entire signing call, including all its retried
labels. Neither the number of attempts nor the number of sampler
blocks is used in place of the public query budget.
-/
import FalconQ64.Refine.CheckedSource

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open falcon_scalar
open FalconQ64.Spec.PathDist
open FalconQ64.Math FalconQ64.Math.CheckedCalls
open FalconQ64.Math.FullQueryProcess (feedback)
open RustQueries (Reply)
open WithSource (Source fromRow)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

/-- The challenger controls only one reached call. The observer simulates
the previous calls with fresh tapes. It continues on the original
program after the challenge reply, using all visible retry counts. -/
noncomputable def singleRun (read : p.Reader)
    (challenge : List (List ℕ) → Source) (ω : Ω) :
    ℕ → List Reply → List (List (List ℕ)) → Option (List Reply)
  | _, obs, [] => some obs
  | 0, obs, row :: rows =>
    if p.stop ω obs then some obs else
      (p.observe (challenge row) ω obs).bind fun y =>
        publicCalls (fun pre => CheckedOutput.execute (p.input ω).raw (p.ask ω pre))
          (p.stop ω) rows.length (obs ++ [y])
  | j + 1, obs, row :: rows =>
    if p.stop ω obs then some obs else
      (p.api read ω obs row).bind fun y =>
        singleRun read challenge ω j (obs ++ [y]) rows

theorem singleRun_original (read : p.Reader) (ω : Ω)
    (obs : List Reply) (rows : List (List (List ℕ))) :
    p.singleRun read (fun _ => signing.pseudorandom_stream) ω 0 obs rows =
      publicCalls (fun pre => CheckedOutput.execute (p.input ω).raw (p.ask ω pre))
        (p.stop ω) rows.length obs := by
  cases rows with
  | nil => rfl
  | cons row rows => rw [singleRun, List.length_cons, publicCalls, observe_original]

/-- Replacing exactly the challenge call by a fresh call moves the
challenge one position later. This also covers censored calls, signing
failures and missing execution witnesses. -/
theorem singleRun_step (read : p.Reader) (ω : Ω) (j : ℕ) (obs : List Reply)
    (rows : List (List (List ℕ))) :
    p.singleRun read (fun _ => signing.pseudorandom_stream) ω (j+1) obs rows =
      p.singleRun read (fromRow read.get) ω j obs rows := by
  induction j generalizing obs rows with
  | zero =>
    cases rows with
    | nil => rfl
    | cons row rows =>
      rw [singleRun, singleRun]
      simp only [singleRun_original, api]
  | succ j ih =>
    cases rows with
    | nil => rfl
    | cons row rows =>
      rw [singleRun, singleRun]
      simp only [ih]

theorem singleRun_all (read : p.Reader) (ω : Ω) (obs : List Reply)
    (rows : List (List (List ℕ))) :
    p.singleRun read (fun _ => signing.pseudorandom_stream) ω rows.length obs rows =
      feedback (p.api read ω) (p.stop ω) obs rows := by
  induction rows generalizing obs with
  | nil => rfl
  | cons row rows ih =>
    rw [List.length_cons, singleRun, feedback]
    cases p.api read ω obs row with
    | none => rfl
    | some y => simp only [Option.bind, ih]

/-- The test is evaluated even when the adversary stops before the
challenge. Then its outcome is independent of the service offered. -/
noncomputable def singleTest (read : p.Reader)
    (challenge : List (List ℕ) → Source) (j : ℕ) (F : Set (Option (Ω × List Reply))) :
    Set (Ω × List (List (List ℕ))) :=
  {x | (p.singleRun read challenge x.1 j [] x.2).map (Prod.mk x.1) ∈ F}

noncomputable def singleAdvantage (read : p.Reader) (q j : ℕ)
    (F : Set (Option (Ω × List Reply))) : ℝ :=
  |prob (p.experiment.environments q)
      (p.singleTest read (fun _ => signing.pseudorandom_stream) j F) -
   prob (p.experiment.environments q)
      (p.singleTest read (fromRow read.get) j F)|

private noncomputable def hybrid (read : p.Reader) (q : ℕ)
    (F : Set (Option (Ω × List Reply))) (j : ℕ) : ℝ :=
  prob (p.experiment.environments q)
    (p.singleTest read (fun _ => signing.pseudorandom_stream) j F)

private theorem hybrid_zero (read : p.Reader) (q : ℕ) (F : Set (Option (Ω × List Reply))) :
    p.hybrid read q F 0 = prob (p.deployed q) F := by
  rw [← p.original_law q, FullRegular.prob_map]
  unfold hybrid
  apply FullRegular.prob_congr_support
  intro x _
  simp only [singleTest, Set.mem_ofPred_eq, Set.mem_preimage, singleRun_original,
    serviceRun_original, deployedRun]

private theorem hybrid_all (read : p.Reader) (q : ℕ) (F : Set (Option (Ω × List Reply))) :
    p.hybrid read q F q = prob (p.queries read q) F := by
  rw [queries, FullRegular.prob_map]
  unfold hybrid
  apply FullRegular.prob_congr_support
  intro x hx
  rw [Experiment.environments, Spec.PathDist.experiment, PMF.support_bind] at hx
  obtain ⟨ω, _, hx⟩ := Set.mem_iUnion₂.mp hx
  rw [PMF.support_map] at hx
  obtain ⟨rows, hr, rfl⟩ := hx
  have hl := seqDist_length _ _ _ _ hr
  simp only [singleTest, Set.mem_ofPred_eq, Set.mem_preimage, ← hl, singleRun_all, evaluate]

private theorem hybrid_step (read : p.Reader) (q j : ℕ) (F : Set (Option (Ω × List Reply))) :
    |p.hybrid read q F j - p.hybrid read q F (j+1)| = p.singleAdvantage read q j F := by
  simp only [hybrid, singleAdvantage, singleTest, singleRun_step]

/-- No assumption about the distribution of real SHAKE outputs is used
to reduce the stream advantage to single-call distinguishing games. -/
theorem streamAdvantage_le_sum (read : p.Reader) (q : ℕ)
    (F : Set (Option (Ω × List Reply))) :
    p.streamAdvantage read q F ≤ ∑ j ∈ Finset.range q, p.singleAdvantage read q j F := by
  let f := p.hybrid read q F
  have h (m : ℕ) : |f 0 - f m| ≤ ∑ j ∈ Finset.range m, p.singleAdvantage read q j F := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← hybrid_step]
      exact (abs_sub_le (f 0) (f m) (f (m+1))).trans (add_le_add ih le_rfl)
  rw [streamAdvantage_eq, ← p.hybrid_zero read q F, ← p.hybrid_all read q F]
  exact h q

theorem streamAdvantage_le_mul (read : p.Reader) (q : ℕ)
    (F : Set (Option (Ω × List Reply))) (ε : ℝ)
    (hs : ∀ j < q, p.singleAdvantage read q j F ≤ ε) :
    p.streamAdvantage read q F ≤ (q : ℝ) * ε := by
  refine (p.streamAdvantage_le_sum read q F).trans ?_
  have h := Finset.sum_le_sum (s := Finset.range q)
    (fun j hj => hs j (Finset.mem_range.mp hj))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

end FalconQ64.Refine.FullRust.Public
