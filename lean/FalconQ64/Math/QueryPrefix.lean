/-
A fixed horizon for an adaptive experiment. Projecting the extended
transcript to its first N attempts gives the original N-attempt PMF.
The experiment versions retain the sampled key and adversary coins.
-/
import FalconQ64.Math.DirectTransfer
import FalconQ64.Math.TargetCoset

set_option autoImplicit false

namespace FalconQ64.Math.QueryPrefix

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (AttemptCtx)
open FalconQ64.Spec.Output (CandidateOutcome)

private theorem prob_cover_map {α β : Type} (p : PMF α) (f : α → β)
    (E : Set α) (U : Set β) (h : ∀ x ∈ p.support, x ∈ E → f x ∈ U) :
    prob p E ≤ prob (p.map f) U := by
  have hsub : E ∩ p.support ⊆ f ⁻¹' U := fun x hx => h x hx.2 hx.1
  have hle := TargetCoset.a6_prob_mono p hsub
  unfold prob at hle ⊢
  rw [PMF.toOuterMeasure_apply_inter_support] at hle
  rw [PMF.toOuterMeasure_map_apply]
  exact hle

section Single

variable (req : List CandidateOutcome → Option AttemptCtx)
  (att : AttemptCtx → PMF CandidateOutcome) (pad : CandidateOutcome) (N L : ℕ)

theorem prefix_length (xs : List CandidateOutcome)
    (hxs : xs ∈ (transcriptDist req att pad N).support) : xs.length = N :=
  seqDist_length _ _ _ _ hxs

/-- Appending attempts leaves the distribution of the earlier attempts unchanged. -/
theorem transcript_take :
    (transcriptDist req att pad (N + L)).map (List.take N) =
      transcriptDist req att pad N := by
  unfold transcriptDist
  rw [DirectTransfer.seqDist_add, PMF.map_bind]
  refine Eq.trans ?_ (PMF.bind_pure _)
  apply DirectTransfer.bind_congr_support
  intro xs hxs
  have hlen := seqDist_length _ _ _ _ hxs
  have htake : List.take N ∘ (fun ys => xs ++ ys) = Function.const (List CandidateOutcome) xs := by
    funext ys
    change List.take N (xs ++ ys) = xs
    rw [← hlen, List.take_left]
  rw [PMF.map_comp, htake, PMF.map_const]

end Single

section Joint

variable {Ω : Type} (μ : PMF Ω) (req : Ω → List CandidateOutcome → Option AttemptCtx)
  (att : Ω → AttemptCtx → PMF CandidateOutcome) (pad : CandidateOutcome) (N L : ℕ)

theorem experiment_length (z : Ω × List CandidateOutcome)
    (hz : z ∈ (experiment μ fun ω => transcriptDist (req ω) (att ω) pad N).support) :
    z.2.length = N := by
  obtain ⟨ω, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨xs, hxs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  exact prefix_length (req ω) (att ω) pad N xs hxs

theorem experiment_take :
    (experiment μ fun ω => transcriptDist (req ω) (att ω) pad (N + L)).map
      (fun z => (z.1, z.2.take N)) =
    (experiment μ fun ω => transcriptDist (req ω) (att ω) pad N) := by
  unfold experiment
  rw [PMF.map_bind]
  congr 1
  funext ω
  dsimp only
  rw [← transcript_take (req ω) (att ω) pad N L, PMF.map_comp, PMF.map_comp]
  rfl

/-- A prefix cover may depend on the common key and adversary coins. -/
theorem experiment_prefix_cover (E G B : Set (Ω × List CandidateOutcome))
    (hcover : ∀ (ω : Ω) (xs ys : List CandidateOutcome),
      xs.length = N → (ω, xs ++ ys) ∈ E → (ω, xs) ∈ G ∪ B) :
    prob (experiment μ fun ω => transcriptDist (req ω) (att ω) pad (N + L)) E ≤
      prob (experiment μ fun ω => transcriptDist (req ω) (att ω) pad N) (G ∪ B) := by
  rw [← experiment_take μ req att pad N L]
  apply prob_cover_map
  rintro ⟨ω, xs⟩ hxs hE
  have hlen : xs.length = N + L := experiment_length μ req att pad (N + L) _ hxs
  apply hcover ω (xs.take N) (xs.drop N)
  · rw [List.length_take, hlen, min_eq_left (by omega)]
  · rwa [List.take_append_drop]

end Joint

end FalconQ64.Math.QueryPrefix
