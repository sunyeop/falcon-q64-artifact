/-
One signing query per hybrid step. Each challenge controls an entire row
of attempt labels, hence all retries of one request. The event on byte
arrays is fixed. Its input distribution changes with the source.
-/
import FalconQ64.Refine.ByteOriginal

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Math FalconQ64.Math.FullQueryProcess
open FalconQ64.Refine.RustQueries (Reply)
open CheckedOutput (need labelRow labelRows expectedReplies)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

abbrev ByteRow := List (List ℕ)
abbrev ByteChallenge (Ω : Type) := Ω → List Reply → ByteRow → ByteRow

/-- All 64-bit attempt labels for the current request and signing entropy. -/
noncomputable def labeledRow : ByteChallenge Ω := fun ω obs _ =>
  let t := (p.experiment.key ω).mathKey.t
  labelRow p.X t (p.ask ω obs) (need t)

/-- Use the independent row in the supplied experiment. -/
def uniformRow : ByteChallenge Ω := fun _ _ row => row

/-- For a completed call, use its precise reply, including the retry
count on a returned failure. On evaluation error the suffix is padding.
The default agrees with labelRows even on that unused suffix. -/
noncomputable def byteNext (ω : Ω) (obs : List Reply) (row : ByteRow) : Reply :=
  let t := (p.experiment.key ω).mathKey.t
  (p.byteReply ω obs row).getD (expectedReplies p.X t (p.ask ω) (need t) obs)

theorem byteNext_labeled (ω : Ω) (obs : List Reply) (row : ByteRow) :
    let t := (p.experiment.key ω).mathKey.t
    p.byteNext ω obs (p.labeledRow ω obs row) =
      expectedReplies p.X t (p.ask ω) (need t) obs := by
  intro t
  have he : p.byteReply ω obs (p.labeledRow ω obs row) = p.labeledReply ω obs :=
    p.labeled_response ω obs
  unfold byteNext
  rw [he]
  cases hr : p.labeledReply ω obs with
  | none => rfl
  | some y => exact (CheckedExact.labels_returned p.X t ((p.ask ω obs).input t) y hr).symm

/-- The j previous calls use independent rows. The challenge chooses
the next row. Later labels are generated for the resulting history. -/
noncomputable def byteChallengeRows (source : ByteChallenge Ω) (ω : Ω) :
    ℕ → List Reply → List ByteRow → List ByteRow
  | _, _, [] => []
  | 0, obs, row :: rows =>
    let t := (p.experiment.key ω).mathKey.t
    let z := source ω obs row
    z :: labelRows p.X t (p.ask ω) (need t) rows.length (obs ++ [p.byteNext ω obs z])
  | j + 1, obs, row :: rows =>
    row :: byteChallengeRows source ω j (obs ++ [p.byteNext ω obs row]) rows

theorem byteChallengeRows_zero (ω : Ω) (obs : List Reply) (rows : List ByteRow) :
    let t := (p.experiment.key ω).mathKey.t
    p.byteChallengeRows p.labeledRow ω 0 obs rows =
      labelRows p.X t (p.ask ω) (need t) rows.length obs := by
  intro t
  cases rows with
  | nil => rfl
  | cons row rows =>
    rw [byteChallengeRows, List.length_cons, labelRows, p.byteNext_labeled]
    rfl

theorem byteChallengeRows_step (ω : Ω) (j : ℕ) (obs : List Reply) (rows : List ByteRow) :
    p.byteChallengeRows p.labeledRow ω (j+1) obs rows =
      p.byteChallengeRows uniformRow ω j obs rows := by
  induction j generalizing obs rows with
  | zero =>
    cases rows with
    | nil => simp only [byteChallengeRows]
    | cons row rows =>
      rw [byteChallengeRows, byteChallengeRows, p.byteChallengeRows_zero]
      rfl
  | succ j ih =>
    cases rows with
    | nil => simp only [byteChallengeRows]
    | cons row rows => rw [byteChallengeRows, byteChallengeRows, ih]

/-- A challenge at or beyond the available budget changes no row. -/
theorem byteChallengeRows_past (source : ByteChallenge Ω) (ω : Ω)
    (obs : List Reply) (rows : List ByteRow) (j : ℕ) (hj : rows.length ≤ j) :
    p.byteChallengeRows source ω j obs rows = rows := by
  induction rows generalizing j obs with
  | nil => simp [byteChallengeRows]
  | cons row rows ih =>
    rw [List.length_cons] at hj
    cases j with
    | zero => omega
    | succ j => rw [byteChallengeRows, ih _ j (by omega)]

/-- Joint distribution of the initial coins and the challenge-dependent
byte array. This definition has no ideal reader argument. -/
noncomputable def byteHybridLaw (source : ByteChallenge Ω) (q j : ℕ) :
    PMF (Ω × List ByteRow) :=
  (p.experiment.environments q).map fun x =>
    (x.1, p.byteChallengeRows source x.1 j [] x.2)

theorem byteHybridLaw_zero (q : ℕ) :
    p.byteHybridLaw p.labeledRow q 0 = p.labeledLaw q := by
  unfold byteHybridLaw Experiment.environments PathDist.experiment labeledLaw
  rw [PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure_comp]
  congr 1
  funext ω
  rw [PMF.map_comp]
  let μ := queryTapes (tapes (p.experiment.key ω) 0) q
  refine (map_congr_support μ _ (Function.const _ (p.labeledArrays q ω)) ?_).trans
    (PMF.map_const _ _)
  intro rows hr
  have hl : rows.length = q := seqDist_length _ _ _ _ hr
  simp only [Function.comp_apply, byteChallengeRows_zero, hl, Function.const_apply, labeledArrays]

theorem byteHybridLaw_step (q j : ℕ) :
    p.byteHybridLaw p.labeledRow q (j+1) = p.byteHybridLaw uniformRow q j := by
  simp only [byteHybridLaw, byteChallengeRows_step]

theorem byteHybridLaw_past (source : ByteChallenge Ω) (q j : ℕ) (hj : q ≤ j) :
    p.byteHybridLaw source q j = p.experiment.environments q := by
  refine (map_congr_support (p.experiment.environments q) _ id ?_).trans (PMF.map_id _)
  intro x hx
  rw [Experiment.environments, PathDist.experiment, PMF.support_bind] at hx
  obtain ⟨ω, _, hx⟩ := Set.mem_iUnion₂.mp hx
  rw [PMF.support_map] at hx
  obtain ⟨rows, hr, rfl⟩ := hx
  have hl : rows.length = q := seqDist_length _ _ _ _ hr
  exact congrArg (Prod.mk ω) (p.byteChallengeRows_past source ω [] rows j (hl.trans_le hj))

/-- One queried row changes. The test may examine an arbitrary event
of the initial coins and the full byte array. -/
noncomputable def byteRowGap (q j : ℕ) (F : Set (Ω × List ByteRow)) : ℝ :=
  |prob (p.byteHybridLaw p.labeledRow q j) F -
    prob (p.byteHybridLaw uniformRow q j) F|

theorem byteRowGap_sum (q : ℕ) (F : Set (Ω × List ByteRow)) :
    |prob (p.labeledLaw q) F - prob (p.experiment.environments q) F| ≤
      ∑ j ∈ Finset.range q, p.byteRowGap q j F := by
  let f := fun j => prob (p.byteHybridLaw p.labeledRow q j) F
  have h (m : ℕ) : |f 0 - f m| ≤ ∑ j ∈ Finset.range m, p.byteRowGap q j F := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      refine (abs_sub_le (f 0) (f m) (f (m+1))).trans (add_le_add ih ?_)
      simp only [f, byteRowGap, byteHybridLaw_step, le_refl]
  simpa only [f, p.byteHybridLaw_zero, p.byteHybridLaw_past p.labeledRow q q le_rfl] using h q

/-- A single call is compared for precisely the same observation event
and adaptive query policy in both experiments. -/
noncomputable def byteSingleAdvantage (q j : ℕ) (E : Set (Option (Ω × List Reply))) : ℝ :=
  p.byteRowGap q j (p.byteObservation ⁻¹' E)

theorem byteAdvantage_le_sum (q : ℕ) (E : Set (Option (Ω × List Reply))) :
    p.byteAdvantage q E ≤ ∑ j ∈ Finset.range q, p.byteSingleAdvantage q j E :=
  p.byteRowGap_sum q (p.byteObservation ⁻¹' E)

theorem byteAdvantage_le_mul (q : ℕ) (E : Set (Option (Ω × List Reply))) (ε : ℝ)
    (hs : ∀ j < q, p.byteSingleAdvantage q j E ≤ ε) :
    p.byteAdvantage q E ≤ (q : ℝ) * ε := by
  refine (p.byteAdvantage_le_sum q E).trans ?_
  have h := Finset.sum_le_sum (s := Finset.range q)
    (fun j hj => hs j (Finset.mem_range.mp hj))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

theorem byteSingleAdvantage_past (q j : ℕ) (hj : q ≤ j)
    (E : Set (Option (Ω × List Reply))) : p.byteSingleAdvantage q j E = 0 := by
  rw [byteSingleAdvantage, byteRowGap, p.byteHybridLaw_past _ q j hj,
    p.byteHybridLaw_past _ q j hj, sub_self, abs_zero]

theorem byteAdvantage_zero (E : Set (Option (Ω × List Reply))) :
    p.byteAdvantage 0 E = 0 := by
  rw [byteAdvantage, ← p.byteHybridLaw_zero,
    p.byteHybridLaw_past _ 0 0 le_rfl, sub_self, abs_zero]

open FalconQ64.Spec.DirectSigner (XofStreams ClearOk)

/-- The endpoints in the byte experiment are exactly the probabilities
of the deployed executable and the fresh byte experiment. -/
theorem byteAdvantage_deployed_eq (hX : XofStreams p.X) (hc : ClearOk)
    (q : ℕ) (h : p.OnByteCalls q) (E : Set (Option (Ω × List Reply))) :
    p.byteAdvantage q E = |prob (p.deployed q) E - prob (p.freshBytes q) E| := by
  rw [p.deployed_byteLaw hX hc q h, freshBytes, FullRegular.prob_map, FullRegular.prob_map]
  rfl

end FalconQ64.Refine.FullRust.Public
