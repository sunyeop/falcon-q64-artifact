/-
The fresh-salt retry rule (as in Falcon+) in the forgery bound: an attempt draws a fresh uniform
salt and then a
candidate at the salt's target (`Spec.DirectSigner.saltAtt`). Every comparison distribution uses the same
rule, so the salt is a common first step of the two attempt distributions; this file shows that per-target
bounds carry over to the attempt distributions and then to the transcript distributions.

* Generic mixtures `μ.bind κ`: the mixture is the image of the two-step sequential distribution
  "`s ~ μ`, then `o ~ κ s`" (`mixKernel`) under the projection to `o`. With the common first step
  the chain rule `Math.likMoment_seqDens_le` (step factors `1` and `exp((γ-1)X)`) and data
  processing (`Math.renyiNatPMF_map_le`) give `D_γ(μ.bind κQ ‖ μ.bind κP) ≤ X` from
  `D_γ(κQ s ‖ κP s) ≤ X` for every `s` in the support (`renyiNatPMF_bind_le`); likewise for the
  total variation (`tvPMF_bind_le`), supports and finiteness.
* `saltAtt`: the per-target bounds of the candidate distributions (`Q_direct`, `V1`, `P`, integer
  reconstruction) hold for the attempt distributions (`saltAtt_renyi_le`, `saltAtt_tv_le`,
  `saltAtt_support_mono`, `saltAtt_finite`); a salt without target gives the same rejected attempt
  on both sides.
* Transcripts (`transcript_saltAtt_renyiBit_le`): per-target `D_γ ≤ X` nats gives
  `D_γ ≤ N X / ln 2` bits for `N` attempts, for every request rule with call contexts.
-/
import FalconQ64.Spec.DirectModel
import FalconQ64.Math.RenyiPath

set_option autoImplicit false

namespace FalconQ64.Math.DirectRetry

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Math
open FalconQ64.Spec.DirectSigner (saltAtt saltLen AttemptCtx)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.Output (CandidateOutcome)
open scoped ENNReal

variable {Ω O : Type}

/-! ### Mixtures as two-step sequential distributions -/

/-- Two-step kernel: the first draw from `μ` (left summand), the second from `κ s` (right
summand) after the first draw `s`. -/
noncomputable def mixKernel (μ : PMF Ω) (κ : Ω → PMF O) : Kernel (Ω ⊕ O) := fun pre =>
  match pre with
  | [Sum.inl s] => (κ s).map Sum.inr
  | _ => μ.map Sum.inl

/-- Projection of a two-step path to its second draw (`o₀` off the paths of the distribution). -/
def mixOut (o₀ : O) : List (Ω ⊕ O) → O
  | [_, Sum.inr o] => o
  | _ => o₀

theorem seqDist_mixKernel (μ : PMF Ω) (κ : Ω → PMF O) :
    seqDist (mixKernel μ κ) 2 [] = μ.bind fun s => (κ s).map fun o => [Sum.inl s, Sum.inr o] := by
  simp only [seqDist, mixKernel, List.nil_append, PMF.bind_map, PMF.map_bind]
  congr 1
  funext s
  simp only [Function.comp_apply, PMF.map_comp, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext o
  simp [PMF.pure_map, Function.comp_def]

theorem mixKernel_map (μ : PMF Ω) (κ : Ω → PMF O) (o₀ : O) :
    (seqDist (mixKernel μ κ) 2 []).map (mixOut o₀) = μ.bind κ := by
  rw [seqDist_mixKernel, PMF.map_bind]
  congr 1
  funext s
  rw [PMF.map_comp]
  exact PMF.map_id (κ s)

/-- Supports of sequential distributions are monotone in the kernels' supports. -/
theorem seqDist_support_mono {α : Type} (κ κ' : Kernel α) (h : ∀ pre, (κ pre).support ⊆ (κ' pre).support) :
    ∀ (m : ℕ) (pre : List α), (seqDist κ m pre).support ⊆ (seqDist κ' m pre).support := by
  intro m
  induction m with
  | zero => intro pre; exact le_rfl
  | succ m ih =>
    intro pre p hp
    simp only [seqDist, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hp ⊢
    obtain ⟨z, hz, q, hq, rfl⟩ := hp
    exact ⟨z, h pre hz, q, ih _ hq, rfl⟩

theorem mixKernel_support_mono (μ : PMF Ω) (κQ κP : Ω → PMF O)
    (hac : ∀ s, (κQ s).support ⊆ (κP s).support) (pre : List (Ω ⊕ O)) :
    (mixKernel μ κQ pre).support ⊆ (mixKernel μ κP pre).support := by
  unfold mixKernel
  split
  · rw [PMF.support_map, PMF.support_map]; exact Set.image_mono (hac _)
  · exact le_rfl

/-- The likelihood moment of a distribution against itself is one. -/
theorem likMoment_self {α : Type} {γ : ℝ} (hγ : γ ≠ 0) (ν : PMF α) :
    (Summable fun z => dens ν z ^ γ * dens ν z ^ (1 - γ)) ∧ likMoment γ (dens ν) (dens ν) = 1 := by
  have hf : (fun z => dens ν z ^ γ * dens ν z ^ (1 - γ)) = dens ν := by
    funext z
    rcases (dens_isProb ν).nonneg z |>.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hγ, zero_mul]
    · rw [← Real.rpow_add hpos, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rw [hf]; exact (dens_isProb ν).summable
  · unfold likMoment; rw [hf]; exact (dens_isProb ν).tsum_one

/-- Summability of the moment of two images (`pushR`), from that of the originals. -/
theorem map_moment_summable {α β : Type} {γ : ℝ} (hγ : 1 < γ) (f : α → β) (Q P : PMF α)
    (hac : Q.support ⊆ P.support) (hs : Summable fun z => dens Q z ^ γ * dens P z ^ (1 - γ)) :
    Summable fun o => dens (Q.map f) o ^ γ * dens (P.map f) o ^ (1 - γ) := by
  have hQ := dens_isProb Q
  have hP := dens_isProb P
  have hpart := pushR_moment_partial hγ f (dens Q) (dens P) hQ.nonneg hP.nonneg hP.summable
    (absCont_of_support Q P hac) hs
  refine summable_of_sum_le (c := likMoment γ (dens Q) (dens P)) (fun o => ?_) (fun s => ?_)
  · exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  · rw [dens_map, dens_map]; exact hpart s

section Bind

variable {γ X : ℝ} (μ : PMF Ω) (κQ κP : Ω → PMF O)

/-- Step-wise summability of the two-step kernels. -/
theorem mix_step_summable (hγ : 1 < γ) (hac : ∀ s, (κQ s).support ⊆ (κP s).support)
    (hs : ∀ s, Summable fun o => dens (κQ s) o ^ γ * dens (κP s) o ^ (1 - γ)) (pre : List (Ω ⊕ O)) :
    Summable fun z => dens (mixKernel μ κQ pre) z ^ γ * dens (mixKernel μ κP pre) z ^ (1 - γ) := by
  unfold mixKernel
  split
  · exact map_moment_summable hγ _ _ _ (hac _) (hs _)
  · exact (likMoment_self (by linarith) _).1

/-- The step bounds of the chain rule: factor `1` at the first (common) draw, `exp((γ-1)X)` at
the second. -/
theorem mix_step_le (hγ : 1 < γ) (hac : ∀ s, (κQ s).support ⊆ (κP s).support)
    (hs : ∀ s, Summable fun o => dens (κQ s) o ^ γ * dens (κP s) o ^ (1 - γ))
    (hb : ∀ s ∈ μ.support, renyiNatPMF γ (κQ s) (κP s) ≤ X) (h : List (Ω ⊕ O))
    (hlen : h.length < 2) (hsup : Supported (fun g => {z | dens (mixKernel μ κQ g) z ≠ 0}) [] h) :
    likMoment γ (dens (mixKernel μ κQ ([] ++ h))) (dens (mixKernel μ κP ([] ++ h))) ≤
      (fun i => if i = 0 then (1 : ℝ) else Real.exp ((γ - 1) * X)) h.length := by
  have hγ0 : γ ≠ 0 := by linarith
  rcases h with _ | ⟨z, _ | ⟨z', h⟩⟩
  · simp only [List.nil_append, mixKernel, List.length_nil, if_pos rfl]
    exact (likMoment_self hγ0 _).2.le
  · have hz := hsup 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.nil_append, Set.mem_setOf_eq,
      dens_ne_zero_iff, mixKernel] at hz
    rw [PMF.support_map] at hz
    obtain ⟨s, hs', rfl⟩ := hz
    simp only [List.nil_append, mixKernel, List.length_singleton, one_ne_zero, if_false]
    rw [dens_map, dens_map]
    have hQ := dens_isProb (κQ s)
    have hP := dens_isProb (κP s)
    refine (likMoment_pushR_le hγ _ _ _ hQ.nonneg hP.nonneg hQ.summable hP.summable
      (absCont_of_support _ _ (hac s)) (hs s)).trans ?_
    exact moment_le_of_renyiNatT hγ _ _ (likMoment_pos hγ _ _ hQ hP.nonneg
      (absCont_of_support _ _ (hac s)) (hs s)) (hb s hs')
  · simp at hlen

theorem mix_joint_summable (hγ : 1 < γ) (hac : ∀ s, (κQ s).support ⊆ (κP s).support)
    (hs : ∀ s, Summable fun o => dens (κQ s) o ^ γ * dens (κP s) o ^ (1 - γ))
    (hb : ∀ s ∈ μ.support, renyiNatPMF γ (κQ s) (κP s) ≤ X) :
    Summable fun p => dens (seqDist (mixKernel μ κQ) 2 []) p ^ γ *
      dens (seqDist (mixKernel μ κP) 2 []) p ^ (1 - γ) := by
  have hγ0 : γ ≠ 0 := by linarith
  rw [seqDist_dens_eq, seqDist_dens_eq]
  refine summable_of_sum_le (c := ∏ i ∈ Finset.range 2, (fun i => if i = 0 then (1 : ℝ) else Real.exp ((γ - 1) * X)) i) (fun p => mul_nonneg
    (Real.rpow_nonneg (seqDens_nonneg _ (fun h z => ENNReal.toReal_nonneg) 2 [] p) _)
    (Real.rpow_nonneg (seqDens_nonneg _ (fun h z => ENNReal.toReal_nonneg) 2 [] p) _)) ?_
  exact partial_moment_le γ hγ0 (fun h => dens (mixKernel μ κQ h)) (fun h => dens (mixKernel μ κP h))
    (fun h z => ENNReal.toReal_nonneg) (fun h z => ENNReal.toReal_nonneg)
    (mix_step_summable μ κQ κP hγ hac hs) 2 []
    (fun i => if i = 0 then (1 : ℝ) else Real.exp ((γ - 1) * X))
    (fun i => by split_ifs <;> positivity)
    (mix_step_le μ κQ κP hγ hac hs hb)

/-- **Mixtures with a common first step**: `D_γ(κQ s ‖ κP s) ≤ X` (nats) for every `s` in the
support of `μ` gives `D_γ(μ.bind κQ ‖ μ.bind κP) ≤ X`. -/
theorem renyiNatPMF_bind_le (hγ : 1 < γ) (hX : 0 ≤ X) (hac : ∀ s, (κQ s).support ⊆ (κP s).support)
    (hs : ∀ s, Summable fun o => dens (κQ s) o ^ γ * dens (κP s) o ^ (1 - γ))
    (hb : ∀ s ∈ μ.support, renyiNatPMF γ (κQ s) (κP s) ≤ X) :
    renyiNatPMF γ (μ.bind κQ) (μ.bind κP) ≤ X := by
  have hγ0 : γ ≠ 0 := by linarith
  obtain ⟨s0, -⟩ := μ.support_nonempty
  obtain ⟨o0, -⟩ := (κQ s0).support_nonempty
  rw [← mixKernel_map μ κQ o0, ← mixKernel_map μ κP o0]
  refine (renyiNatPMF_map_le hγ _ _ _
    (seqDist_support_mono _ _ (mixKernel_support_mono μ κQ κP hac) 2 [])
    (mix_joint_summable μ κQ κP hγ hac hs hb)).trans ?_
  have hle := likMoment_seqDens_le γ hγ0 (fun h => dens (mixKernel μ κQ h))
    (fun h => dens (mixKernel μ κP h)) (fun h z => ENNReal.toReal_nonneg)
    (fun h z => ENNReal.toReal_nonneg)
    (fun i => if i = 0 then (1 : ℝ) else Real.exp ((γ - 1) * X))
    (fun i => by split_ifs <;> positivity) 2 [] (mix_step_summable μ κQ κP hγ hac hs)
    (mix_step_le μ κQ κP hγ hac hs hb)
  unfold renyiNatPMF
  rw [seqDist_dens_eq, seqDist_dens_eq]
  apply renyiNatT_le_of_moment hγ hX _ _ (seqDens_nonneg _ (fun h z => ENNReal.toReal_nonneg) 2 [])
    (seqDens_nonneg _ (fun h z => ENNReal.toReal_nonneg) 2 [])
  refine hle.trans (le_of_eq ?_)
  simp [Finset.prod_range_succ]

/-- **Total variation of mixtures with a common first step.** -/
theorem tvPMF_bind_le {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ s ∈ μ.support, tvPMF (κQ s) (κP s) ≤ ε) :
    tvPMF (μ.bind κQ) (μ.bind κP) ≤ ε := by
  obtain ⟨s0, -⟩ := μ.support_nonempty
  obtain ⟨o0, -⟩ := (κQ s0).support_nonempty
  rw [← mixKernel_map μ κQ o0, ← mixKernel_map μ κP o0]
  unfold tvPMF
  rw [dens_map, dens_map]
  refine (tvDist_pushR_le _ _ _ (dens_isProb _) (dens_isProb _)).trans ?_
  rw [seqDist_dens_eq, seqDist_dens_eq]
  have h := tvDist_seqDens_le (fun h => dens (mixKernel μ κQ h)) (fun h => dens (mixKernel μ κP h))
    (fun h => dens_isProb _) (fun h => dens_isProb _) (fun i => if i = 0 then 0 else ε) 2 [] (by
      intro h hlen hsup
      rcases h with _ | ⟨z, _ | ⟨z', h⟩⟩
      · simp [mixKernel, tvDist]
      · have hz := hsup 0 (by simp)
        simp only [List.getElem_cons_zero, List.take_zero, List.nil_append, Set.mem_setOf_eq,
          dens_ne_zero_iff, mixKernel] at hz
        rw [PMF.support_map] at hz
        obtain ⟨s, hs', rfl⟩ := hz
        simp only [List.nil_append, mixKernel, List.length_singleton, one_ne_zero, if_false]
        rw [dens_map, dens_map]
        exact (tvDist_pushR_le _ _ _ (dens_isProb _) (dens_isProb _)).trans (hb s hs')
      · simp at hlen)
  refine h.trans (le_of_eq ?_)
  simp [Finset.sum_range_succ]

theorem bind_support_mono (hac : ∀ s ∈ μ.support, (κQ s).support ⊆ (κP s).support) :
    (μ.bind κQ).support ⊆ (μ.bind κP).support := by
  intro o ho
  simp only [PMF.support_bind, Set.mem_iUnion] at ho ⊢
  obtain ⟨s, hs, ho⟩ := ho
  exact ⟨s, hs, hac s hs ho⟩

theorem bind_finite (hμ : μ.support.Finite) (hκ : ∀ s, (κQ s).support.Finite) :
    (μ.bind κQ).support.Finite := by
  rw [PMF.support_bind]
  exact Set.Finite.biUnion hμ fun s _ => hκ s

end Bind

/-! ### The salt distribution -/

theorem byteDist_finite : byteDist.support.Finite := by
  unfold byteDist
  rw [PMF.support_map]
  exact (Set.toFinite _).image _

theorem streamDist_finite : ∀ L : ℕ, (streamDist L).support.Finite
  | 0 => by simp [streamDist]
  | L + 1 => by
    unfold streamDist
    rw [PMF.support_bind]
    exact Set.Finite.biUnion byteDist_finite fun a _ => by
      rw [PMF.support_map]; exact (streamDist_finite L).image _

/-! ### An attempt with a fresh salt -/

/-- The attempt kernel behind `saltAtt`: the candidate distribution at the salt's target, a rejected
attempt for a salt without target. -/
noncomputable def saltKernel (att : SignTarget → PMF CandidateOutcome) (ctx : AttemptCtx)
    (salt : List ℕ) : PMF CandidateOutcome :=
  match ctx salt with
  | some st => att st
  | none => PMF.pure .retry

theorem saltAtt_eq (att : SignTarget → PMF CandidateOutcome) (ctx : AttemptCtx) :
    saltAtt att ctx = (streamDist saltLen).bind (saltKernel att ctx) := rfl

variable (attQ attP : SignTarget → PMF CandidateOutcome)

theorem saltAtt_support_mono (hac : ∀ st, (attQ st).support ⊆ (attP st).support) (ctx : AttemptCtx) :
    (saltAtt attQ ctx).support ⊆ (saltAtt attP ctx).support := by
  rw [saltAtt_eq, saltAtt_eq]
  refine bind_support_mono _ _ _ fun salt _ => ?_
  unfold saltKernel
  split
  · exact hac _
  · exact le_rfl

theorem saltAtt_finite (hfin : ∀ st, (attQ st).support.Finite) (ctx : AttemptCtx) :
    (saltAtt attQ ctx).support.Finite := by
  rw [saltAtt_eq]
  refine bind_finite _ _ (streamDist_finite _) fun salt => ?_
  unfold saltKernel
  split
  · exact hfin _
  · simp

/-- **Per-target Rényi bounds carry over to salted attempts.** -/
theorem saltAtt_renyi_le {γ X : ℝ} (hγ : 1 < γ) (hX : 0 ≤ X)
    (hac : ∀ st, (attQ st).support ⊆ (attP st).support)
    (hs : ∀ st, Summable fun o => dens (attQ st) o ^ γ * dens (attP st) o ^ (1 - γ))
    (hb : ∀ st, renyiNatPMF γ (attQ st) (attP st) ≤ X) (ctx : AttemptCtx) :
    renyiNatPMF γ (saltAtt attQ ctx) (saltAtt attP ctx) ≤ X := by
  have hγ0 : γ ≠ 0 := by linarith
  rw [saltAtt_eq, saltAtt_eq]
  refine renyiNatPMF_bind_le _ _ _ hγ hX (fun salt => ?_) (fun salt => ?_) (fun salt _ => ?_)
  · unfold saltKernel; split
    · exact hac _
    · exact le_rfl
  · unfold saltKernel; split
    · exact hs _
    · exact (dens_pure_moment γ hγ0 _).1
  · unfold saltKernel; split
    · exact hb _
    · unfold renyiNatPMF renyiNatT
      rw [(dens_pure_moment γ hγ0 _).2, Real.log_one, zero_div]
      exact hX

/-- **Per-target total-variation bounds carry over to salted attempts.** -/
theorem saltAtt_tv_le {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ st, tvPMF (attQ st) (attP st) ≤ ε)
    (ctx : AttemptCtx) : tvPMF (saltAtt attQ ctx) (saltAtt attP ctx) ≤ ε := by
  rw [saltAtt_eq, saltAtt_eq]
  refine tvPMF_bind_le _ _ _ hε fun salt _ => ?_
  unfold saltKernel; split
  · exact hb _
  · simp [tvPMF, tvDist, hε]

/-- **Transcripts of salted attempts**: per-target `D_γ ≤ X` (nats) for the candidate distributions gives
`D_γ ≤ N X / ln 2` bits for the transcript distributions of `N` attempts, for every request rule (call
contexts) and padding. -/
theorem transcript_saltAtt_renyiBit_le {γ X : ℝ} (hγ : 1 < γ) (hX : 0 ≤ X)
    (hac : ∀ st, (attQ st).support ⊆ (attP st).support)
    (hfin : ∀ st, (attQ st).support.Finite)
    (hb : ∀ st, renyiNatPMF γ (attQ st) (attP st) ≤ X)
    (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome) (N : ℕ) :
    renyiBitPMF γ (transcriptDist req (saltAtt attQ) pad N) (transcriptDist req (saltAtt attP) pad N) ≤
      N * X / Real.log 2 := by
  have hγ0 : (0 : ℝ) < γ := by linarith
  have hs : ∀ st, Summable fun o => dens (attQ st) o ^ γ * dens (attP st) o ^ (1 - γ) :=
    fun st => CandidateDist.k4_summable_of_finite _ _ (hfin st) hγ0
  have h := transcript_renyiNat_le hγ hX req (saltAtt attQ) (saltAtt attP) pad N
    (fun ctx => CandidateDist.k4_summable_of_finite _ _ (saltAtt_finite attQ hfin ctx) hγ0)
    (fun ctx => saltAtt_support_mono attQ attP hac ctx)
    (fun ctx => saltAtt_renyi_le attQ attP hγ hX hac hs hb ctx)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  show renyiNatPMF γ _ _ / Real.log 2 ≤ _
  exact div_le_div_of_nonneg_right h hlog.le

end FalconQ64.Math.DirectRetry
