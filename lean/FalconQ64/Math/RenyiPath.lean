/-
The Rényi toolkit over a countable index (paths, transcripts).

Paper: `construction.tex` (definition, nats; bits = nats / ln 2); `distribution.tex`: the proof
of `thm:main` (composing the block bounds over all candidates and attempts, "pad an experiment
that stops early with common deterministic outputs"), the proof of `lem:transfer` (Hölder
`Q(E) ≤ (2^{d'} P(E))^{1-1/α}`, "by concavity of x^{1-1/α} the same inequality holds after
averaging over the common key and coins": Jensen over the environment), and §`sec:event-transfer`
("the uniform conditional bounds also apply to the joint experiment that includes the key and the
adversary's independent coins"); `gates.tex` §`sec:ideal-integer` (coupling until the first
different output, total variation).
No Rust function. Python counterpart: random finite kernels with
exact rationals at integer orders.

Units: `renyiNatT` in nats, `renyiBitT` in bits. Real order, `Real.rpow`.
Moments `Σ Q^γ P^{1-γ}` are composed multiplicatively; the logarithm is taken at the end
(`renyiNatT_le_of_moment`). Lean's `0 ^ x = 0` (`x ≠ 0`) means that a moment does not see mass of
`Q` where `P = 0`: every transfer statement takes `Q ≪ P` explicitly. `tsum` is `0` on
non-summable families: summability is a hypothesis wherever a `tsum` is bounded from below.
-/
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import FalconQ64.Spec.PathDist
import FalconQ64.Math.GaussianMoments
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace FalconQ64.Math

open FalconQ64.Spec.PathDist

/-! ## Definitions over an arbitrary index type (`tsum`) -/

section Defs

variable {ι : Type*}

/-- Likelihood moment `Σ_i Q(i)^α P(i)^{1-α}`. -/
noncomputable def likMoment (α : ℝ) (Q P : ι → ℝ) : ℝ :=
  ∑' i, Q i ^ α * P i ^ (1 - α)

/-- Rényi divergence of order `α`, in **nats**, over any index type (`tsum`). -/
noncomputable def renyiNatT (α : ℝ) (Q P : ι → ℝ) : ℝ :=
  Real.log (likMoment α Q P) / (α - 1)

/-- Rényi divergence of order `α`, in **bits**: `renyiNatT / ln 2`. -/
noncomputable def renyiBitT (α : ℝ) (Q P : ι → ℝ) : ℝ :=
  renyiNatT α Q P / Real.log 2

/-- Pushforward of a real mass function along `f` (same form as `PMF.map_apply`). -/
noncomputable def pushR {κ : Type*} (f : ι → κ) (Q : ι → ℝ) (o : κ) : ℝ :=
  open Classical in ∑' i, if o = f i then Q i else 0

/-- Mass of an event. -/
noncomputable def massOn (Q : ι → ℝ) (E : Set ι) : ℝ :=
  ∑' i, E.indicator Q i

/-- Total variation distance `½ Σ |Q - P|`. -/
noncomputable def tvDist (Q P : ι → ℝ) : ℝ :=
  (1 / 2) * ∑' i, |Q i - P i|

/-- Absolute continuity of real mass functions: `P i = 0 → Q i = 0`. -/
def AbsCont (Q P : ι → ℝ) : Prop :=
  ∀ i, P i = 0 → Q i = 0

/-- Nonnegative, summable, total mass one. -/
structure IsProb (Q : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ Q i
  summable : Summable Q
  tsum_one : ∑' i, Q i = 1

end Defs

/-! ## PMF wrappers (toReal at the boundary) -/

/-- Rényi divergence (nats) of two `PMF`s through their real densities. -/
noncomputable def renyiNatPMF {ι : Type} (α : ℝ) (Q P : PMF ι) : ℝ :=
  renyiNatT α (dens Q) (dens P)

/-- Rényi divergence (bits) of two `PMF`s. -/
noncomputable def renyiBitPMF {ι : Type} (α : ℝ) (Q P : PMF ι) : ℝ :=
  renyiBitT α (dens Q) (dens P)

/-- Total variation of two `PMF`s. -/
noncomputable def tvPMF {ι : Type} (Q P : PMF ι) : ℝ :=
  tvDist (dens Q) (dens P)

theorem dens_isProb {ι : Type} (μ : PMF ι) : IsProb (dens μ) := by
  refine ⟨fun i => ENNReal.toReal_nonneg, ENNReal.summable_toReal (PMF.tsum_coe_ne_top μ), ?_⟩
  unfold dens
  rw [← ENNReal.tsum_toReal_eq (fun a => PMF.apply_ne_top μ a), PMF.tsum_coe, ENNReal.toReal_one]

theorem dens_map {ι κ : Type} (f : ι → κ) (μ : PMF ι) : dens (μ.map f) = pushR f (dens μ) := by
  classical
  funext o
  unfold dens pushR
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun i => ?_
    split_ifs <;> simp
  · intro i
    split_ifs
    · exact PMF.apply_ne_top μ i
    · exact ENNReal.zero_ne_top

theorem prob_eq_massOn {ι : Type} (μ : PMF ι) (E : Set ι) : prob μ E = massOn (dens μ) E := by
  unfold prob massOn dens
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun i => ?_
    by_cases hi : i ∈ E <;> simp [Set.indicator, hi]
  · intro i
    by_cases hi : i ∈ E <;> simp [Set.indicator, hi, PMF.apply_ne_top]

theorem absCont_of_support {ι : Type} (Q P : PMF ι) (h : Q.support ⊆ P.support) :
    AbsCont (dens Q) (dens P) := by
  intro i hi
  have hP : P i = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 hi with h | h
    · exact h
    · exact absurd h (PMF.apply_ne_top P i)
  have hQ : Q i = 0 := by
    by_contra hne
    exact (PMF.mem_support_iff P i).1 (h ((PMF.mem_support_iff Q i).2 hne)) hP
  simp [dens, hQ]

/-! ## Moments and divergences -/

/-- Log at the end: a moment bound `≤ exp((α-1)X)` gives `D_α ≤ X` (nats). -/
theorem renyiNatT_le_of_moment {ι : Type*} {α X : ℝ} (hα : 1 < α) (hX : 0 ≤ X) (Q P : ι → ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hP : ∀ i, 0 ≤ P i) (h : likMoment α Q P ≤ Real.exp ((α - 1) * X)) : renyiNatT α Q P ≤ X := by
  unfold renyiNatT
  have hM0 : 0 ≤ likMoment α Q P :=
    tsum_nonneg fun i => mul_nonneg (Real.rpow_nonneg (hQ i) _) (Real.rpow_nonneg (hP i) _)
  have hα1 : 0 < α - 1 := by linarith
  rw [div_le_iff₀ hα1]
  rcases hM0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]; nlinarith
  · calc Real.log (likMoment α Q P) ≤ Real.log (Real.exp ((α - 1) * X)) :=
          Real.log_le_log hpos h
      _ = X * (α - 1) := by rw [Real.log_exp]; ring

/-- Converse direction (positive moment). -/
theorem moment_le_of_renyiNatT {ι : Type*} {α X : ℝ} (hα : 1 < α) (Q P : ι → ℝ)
    (hpos : 0 < likMoment α Q P) (h : renyiNatT α Q P ≤ X) :
    likMoment α Q P ≤ Real.exp ((α - 1) * X) := by
  unfold renyiNatT at h
  have hα1 : 0 < α - 1 := by linarith
  rw [div_le_iff₀ hα1] at h
  calc likMoment α Q P = Real.exp (Real.log (likMoment α Q P)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp ((α - 1) * X) := Real.exp_le_exp.2 (by linarith)

/-- A probability vector `Q ≪ P` with a summable moment family has a positive moment. -/
theorem likMoment_pos {ι : Type*} {α : ℝ} (hα : 1 < α) (Q P : ι → ℝ) (hQ : IsProb Q)
    (hP : ∀ i, 0 ≤ P i) (hac : AbsCont Q P) (hs : Summable fun i => Q i ^ α * P i ^ (1 - α)) :
    0 < likMoment α Q P := by
  have hex : ∃ i, 0 < Q i := by
    by_contra hne
    push_neg at hne
    have h0 : ∀ i, Q i = 0 := fun i => le_antisymm (hne i) (hQ.nonneg i)
    have := hQ.tsum_one
    simp [h0] at this
  obtain ⟨i, hi⟩ := hex
  have hPi : 0 < P i := by
    rcases (hP i).eq_or_lt with h | h
    · exact absurd (hac i h.symm) hi.ne'
    · exact h
  exact hs.tsum_pos (fun j => mul_nonneg (Real.rpow_nonneg (hQ.nonneg j) _)
    (Real.rpow_nonneg (hP j) _)) i (mul_pos (Real.rpow_pos_of_pos hi _) (Real.rpow_pos_of_pos hPi _))

/-! ## Chain rule: moments multiply along sequential distributions -/

/-- Unfolding `Supported` at a cons. -/
theorem supported_cons {α : Type} (S : List α → Set α) (pre : List α) (z : α) (h : List α) :
    Supported S pre (z :: h) ↔ z ∈ S pre ∧ Supported S (pre ++ [z]) h := by
  constructor
  · intro hs
    have h0 := hs 0 (by simp)
    rw [List.take_zero, List.append_nil, List.getElem_cons_zero] at h0
    refine ⟨h0, fun i hi => ?_⟩
    have := hs (i + 1) (by simpa using hi)
    simpa [List.take_succ_cons, List.append_assoc] using this
  · rintro ⟨hz, hs⟩ i hi
    cases i with
    | zero => rw [List.take_zero, List.append_nil, List.getElem_cons_zero]; exact hz
    | succ i =>
      have := hs i (by simpa using hi)
      simpa [List.take_succ_cons, List.append_assoc] using this

theorem supported_nil {α : Type} (S : List α → Set α) (pre : List α) : Supported S pre [] :=
  fun i hi => by simp at hi

/-- A finite sum over lists, with the empty list contributing `0`, is bounded by a double sum over
heads and tails. -/
theorem sum_list_le_heads {α : Type} (s : Finset (List α)) (F : List α → ℝ)
    (hF0 : ∀ x, 0 ≤ F x) (hnil : F [] = 0) :
    ∃ H : Finset α, ∃ T : Finset (List α), ∑ x ∈ s, F x ≤ ∑ z ∈ H, ∑ zs ∈ T, F (z :: zs) := by
  classical
  set H : Finset α := s.biUnion (fun x => x.head?.toFinset) with hH
  set T : Finset (List α) := s.image List.tail with hT
  refine ⟨H, T, ?_⟩
  set I : Finset (List α) := (H ×ˢ T).image (fun p => p.1 :: p.2) with hI
  have hsub : s ⊆ insert [] I := by
    intro x hx
    cases x with
    | nil => exact Finset.mem_insert_self _ _
    | cons z zs =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.2
      refine ⟨(z, zs), Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨z :: zs, hx, by simp⟩,
        Finset.mem_image.2 ⟨z :: zs, hx, rfl⟩⟩, rfl⟩
  have hnI : [] ∉ I := by
    simp [hI]
  have hinj : Set.InjOn (fun p : α × List α => p.1 :: p.2) ↑(H ×ˢ T) := by
    intro a _ b _ hab
    simp only [List.cons.injEq] at hab
    exact Prod.ext hab.1 hab.2
  calc ∑ x ∈ s, F x ≤ ∑ x ∈ insert [] I, F x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hF0 x)
    _ = ∑ x ∈ I, F x := by rw [Finset.sum_insert hnI, hnil, zero_add]
    _ = ∑ p ∈ H ×ˢ T, F (p.1 :: p.2) := Finset.sum_image hinj
    _ = ∑ z ∈ H, ∑ zs ∈ T, F (z :: zs) := Finset.sum_product _ _ _

/-- Finite partial sums of the path moment (core of the chain rule). -/
theorem partial_moment_le {α : Type} (γ : ℝ) (hγ : γ ≠ 0) (q p : List α → α → ℝ)
    (hq : ∀ h z, 0 ≤ q h z) (hp : ∀ h z, 0 ≤ p h z)
    (hs : ∀ h, Summable fun z => q h z ^ γ * p h z ^ (1 - γ)) :
    ∀ (m : ℕ) (pre : List α) (M : ℕ → ℝ), (∀ i, 0 ≤ M i) →
      (∀ h : List α, h.length < m → Supported (fun g => {z | q g z ≠ 0}) pre h →
        likMoment γ (q (pre ++ h)) (p (pre ++ h)) ≤ M h.length) →
      ∀ s : Finset (List α),
        ∑ x ∈ s, seqDens q m pre x ^ γ * seqDens p m pre x ^ (1 - γ) ≤ ∏ i ∈ Finset.range m, M i := by
  classical
  intro m
  induction m with
  | zero =>
    intro pre M _ _ s
    have hF : ∀ x : List α, seqDens q 0 pre x ^ γ * seqDens p 0 pre x ^ (1 - γ) =
        if x = [] then 1 else 0 := by
      intro x
      cases x with
      | nil => simp [seqDens]
      | cons z zs => simp [seqDens, Real.zero_rpow hγ]
    simp only [hF, Finset.sum_ite_eq', Finset.range_zero, Finset.prod_empty]
    split_ifs <;> norm_num
  | succ m ih =>
    intro pre M hM hst s
    have hF0 : ∀ x, 0 ≤ seqDens q (m + 1) pre x ^ γ * seqDens p (m + 1) pre x ^ (1 - γ) :=
      fun x => mul_nonneg (Real.rpow_nonneg (seqDens_nonneg q hq _ _ _) _)
        (Real.rpow_nonneg (seqDens_nonneg p hp _ _ _) _)
    have hnil : seqDens q (m + 1) pre [] ^ γ * seqDens p (m + 1) pre [] ^ (1 - γ) = 0 := by
      simp [seqDens, Real.zero_rpow hγ]
    obtain ⟨H, T, hHT⟩ := sum_list_le_heads s _ hF0 hnil
    set B := ∏ i ∈ Finset.range m, M (i + 1) with hB
    have hB0 : 0 ≤ B := Finset.prod_nonneg fun i _ => hM (i + 1)
    have hcons : ∀ z zs, seqDens q (m + 1) pre (z :: zs) ^ γ * seqDens p (m + 1) pre (z :: zs) ^ (1 - γ)
        = (q pre z ^ γ * p pre z ^ (1 - γ)) *
          (seqDens q m (pre ++ [z]) zs ^ γ * seqDens p m (pre ++ [z]) zs ^ (1 - γ)) := by
      intro z zs
      rw [seqDens_succ_cons, seqDens_succ_cons,
        Real.mul_rpow (hq _ _) (seqDens_nonneg q hq _ _ _),
        Real.mul_rpow (hp _ _) (seqDens_nonneg p hp _ _ _)]
      ring
    have hz : ∀ z, ∑ zs ∈ T, seqDens q (m + 1) pre (z :: zs) ^ γ *
        seqDens p (m + 1) pre (z :: zs) ^ (1 - γ) ≤ (q pre z ^ γ * p pre z ^ (1 - γ)) * B := by
      intro z
      simp only [hcons, ← Finset.mul_sum]
      by_cases hqz : q pre z = 0
      · simp [hqz, Real.zero_rpow hγ]
      · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg (hq _ _) _)
          (Real.rpow_nonneg (hp _ _) _))
        apply ih (pre ++ [z]) (fun i => M (i + 1)) (fun i => hM (i + 1))
        intro h hh hsup
        have := hst (z :: h) (by simp; omega) ((supported_cons _ _ _ _).2 ⟨hqz, hsup⟩)
        simpa [List.append_assoc] using this
    have h0 : likMoment γ (q pre) (p pre) ≤ M 0 := by
      simpa using hst [] (by simp) (supported_nil _ _)
    calc ∑ x ∈ s, seqDens q (m + 1) pre x ^ γ * seqDens p (m + 1) pre x ^ (1 - γ)
        ≤ ∑ z ∈ H, ∑ zs ∈ T, seqDens q (m + 1) pre (z :: zs) ^ γ *
            seqDens p (m + 1) pre (z :: zs) ^ (1 - γ) := hHT
      _ ≤ ∑ z ∈ H, (q pre z ^ γ * p pre z ^ (1 - γ)) * B := Finset.sum_le_sum fun z _ => hz z
      _ = (∑ z ∈ H, q pre z ^ γ * p pre z ^ (1 - γ)) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ likMoment γ (q pre) (p pre) * B := by
          apply mul_le_mul_of_nonneg_right _ hB0
          exact (hs pre).sum_le_tsum H (fun z _ => mul_nonneg (Real.rpow_nonneg (hq _ _) _)
            (Real.rpow_nonneg (hp _ _) _))
      _ ≤ M 0 * B := mul_le_mul_of_nonneg_right h0 hB0
      _ = ∏ i ∈ Finset.range (m + 1), M i := by rw [Finset.prod_range_succ', hB]; ring

theorem dens_ne_zero_iff {α : Type} (μ : PMF α) (a : α) : dens μ a ≠ 0 ↔ a ∈ μ.support := by
  rw [PMF.mem_support_iff, dens, Ne, ENNReal.toReal_eq_zero_iff]
  constructor
  · intro h h0; exact h (Or.inl h0)
  · rintro h (h0 | h0)
    · exact h h0
    · exact PMF.apply_ne_top μ a h0

theorem dens_support_eq {α : Type} (κ : Kernel α) :
    (fun g => {z | dens (κ g) z ≠ 0}) = fun g => (κ g).support := by
  funext g; ext z; exact dens_ne_zero_iff _ _

theorem dens_pure_moment {α : Type} (γ : ℝ) (hγ : γ ≠ 0) (a : α) :
    (Summable fun z => dens (PMF.pure a) z ^ γ * dens (PMF.pure a) z ^ (1 - γ)) ∧
    likMoment γ (dens (PMF.pure a)) (dens (PMF.pure a)) = 1 := by
  classical
  have hf : (fun z => dens (PMF.pure a) z ^ γ * dens (PMF.pure a) z ^ (1 - γ)) =
      fun z => if z = a then 1 else 0 := by
    funext z
    by_cases hz : z = a
    · simp [dens, PMF.pure_apply, hz]
    · simp [dens, PMF.pure_apply, hz, Real.zero_rpow hγ]
  refine ⟨?_, ?_⟩
  · rw [hf]; exact (hasSum_ite_eq a (1 : ℝ)).summable
  · unfold likMoment; rw [hf]; simp

theorem seqDist_dens_eq {α : Type} (κ : Kernel α) (m : ℕ) (pre : List α) :
    dens (seqDist κ m pre) = seqDens (fun h => dens (κ h)) m pre :=
  funext fun p => seqDist_toReal κ m pre p

/-- Chain rule for real sequential densities: if at every prefix supported by `q` (of length
`< m`) the conditional moment is at most `M (length)` (with `M ≥ 0`), the path moment is at most
the product. Every real order `γ ≠ 0` (at `γ = 0`, `0^0 = 1` lets unsupported prefixes contribute). -/
theorem likMoment_seqDens_le {α : Type} (γ : ℝ) (hγ : γ ≠ 0) (q p : List α → α → ℝ) (hq : ∀ h z, 0 ≤ q h z)
    (hp : ∀ h z, 0 ≤ p h z) (M : ℕ → ℝ) (hM : ∀ i, 0 ≤ M i) (m : ℕ) (pre : List α)
    (hs : ∀ h, Summable fun z => q h z ^ γ * p h z ^ (1 - γ))
    (hstep : ∀ h : List α, h.length < m → Supported (fun g => {z | q g z ≠ 0}) pre h →
      likMoment γ (q (pre ++ h)) (p (pre ++ h)) ≤ M h.length) :
    likMoment γ (seqDens q m pre) (seqDens p m pre) ≤ ∏ i ∈ Finset.range m, M i := by
  have h0 : 0 ≤ ∏ i ∈ Finset.range m, M i := Finset.prod_nonneg fun i _ => hM i
  exact tsum_le_of_sum_le' h0 (partial_moment_le γ hγ q p hq hp hs m pre M hM hstep)

/-- Chain rule, `PMF` form, uniform per-prefix bound `exp((γ-1)X)` in nats:
`D_γ(seqDist κ‖seqDist κ') ≤ m X`. -/
theorem renyiNatPMF_seqDist_le {α : Type} {γ X : ℝ} (hγ : 1 < γ) (hX : 0 ≤ X) (κ κ' : Kernel α)
    (m : ℕ) (pre : List α)
    (hs : ∀ h, Summable fun z => dens (κ h) z ^ γ * dens (κ' h) z ^ (1 - γ))
    (hstep : ∀ h : List α, h.length < m → Supported (fun g => (κ g).support) pre h →
      likMoment γ (dens (κ (pre ++ h))) (dens (κ' (pre ++ h))) ≤ Real.exp ((γ - 1) * X)) :
    renyiNatPMF γ (seqDist κ m pre) (seqDist κ' m pre) ≤ m * X := by
  have hγ0 : γ ≠ 0 := by linarith
  have hle := likMoment_seqDens_le γ hγ0 (fun h => dens (κ h)) (fun h => dens (κ' h))
    (fun h z => ENNReal.toReal_nonneg) (fun h z => ENNReal.toReal_nonneg)
    (fun _ => Real.exp ((γ - 1) * X)) (fun _ => (Real.exp_pos _).le) m pre hs
    (by rw [dens_support_eq]; exact hstep)
  unfold renyiNatPMF
  rw [seqDist_dens_eq, seqDist_dens_eq]
  apply renyiNatT_le_of_moment hγ (mul_nonneg (Nat.cast_nonneg m) hX) _ _
    (seqDens_nonneg _ (fun h z => ENNReal.toReal_nonneg) m pre)
    (seqDens_nonneg _ (fun h z => ENNReal.toReal_nonneg) m pre)
  refine hle.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
  ring_nf

/-- N-attempt transcript (common request rule, common padding): per-target moments at most
`M ≥ 1` give the transcript moment `≤ M^N` (padded attempts contribute exactly one). -/
theorem transcript_moment_le {T O : Type} {γ M : ℝ} (hM : 1 ≤ M) (req : List O → Option T)
    (attQ attP : T → PMF O) (pad : O) (N : ℕ)
    (hs : ∀ tg, Summable fun o => dens (attQ tg) o ^ γ * dens (attP tg) o ^ (1 - γ))
    (hatt : ∀ tg, likMoment γ (dens (attQ tg)) (dens (attP tg)) ≤ M) :
    likMoment γ (dens (transcriptDist req attQ pad N)) (dens (transcriptDist req attP pad N)) ≤
      M ^ N := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hP := dens_isProb (transcriptDist req attP pad N)
    have : likMoment 0 (dens (transcriptDist req attQ pad N)) (dens (transcriptDist req attP pad N))
        = 1 := by
      unfold likMoment
      simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
      exact hP.tsum_one
    rw [this]; exact one_le_pow₀ hM
  unfold transcriptDist
  rw [seqDist_dens_eq, seqDist_dens_eq]
  have hs' : ∀ h, Summable fun z => dens (attemptKernel req attQ pad h) z ^ γ *
      dens (attemptKernel req attP pad h) z ^ (1 - γ) := by
    intro h
    cases hr : req h with
    | none => rw [attemptKernel_stop _ _ _ _ hr, attemptKernel_stop _ _ _ _ hr]
              exact (dens_pure_moment γ hγ0 pad).1
    | some tg => rw [attemptKernel_some _ _ _ _ _ hr, attemptKernel_some _ _ _ _ _ hr]; exact hs tg
  have hle := likMoment_seqDens_le γ hγ0 (fun h => dens (attemptKernel req attQ pad h))
    (fun h => dens (attemptKernel req attP pad h))
    (fun h z => ENNReal.toReal_nonneg) (fun h z => ENNReal.toReal_nonneg)
    (fun _ => M) (fun _ => by linarith) N [] hs' (by
      intro h _ _
      cases hr : req ([] ++ h) with
      | none => rw [attemptKernel_stop _ _ _ _ hr, attemptKernel_stop _ _ _ _ hr,
                  (dens_pure_moment γ hγ0 pad).2]; exact hM
      | some tg => rw [attemptKernel_some _ _ _ _ _ hr, attemptKernel_some _ _ _ _ _ hr]
                   exact hatt tg)
  refine hle.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_range]

/-- N-attempt transcript, divergence form (nats): per-attempt `D_γ ≤ X` gives `≤ N X`. -/
theorem transcript_renyiNat_le {T O : Type} {γ X : ℝ} (hγ : 1 < γ) (hX : 0 ≤ X)
    (req : List O → Option T) (attQ attP : T → PMF O) (pad : O) (N : ℕ)
    (hs : ∀ tg, Summable fun o => dens (attQ tg) o ^ γ * dens (attP tg) o ^ (1 - γ))
    (hac : ∀ tg, (attQ tg).support ⊆ (attP tg).support)
    (hatt : ∀ tg, renyiNatPMF γ (attQ tg) (attP tg) ≤ X) :
    renyiNatPMF γ (transcriptDist req attQ pad N) (transcriptDist req attP pad N) ≤ N * X := by
  have hγ0 : γ ≠ 0 := by linarith
  have hatt' : ∀ tg, likMoment γ (dens (attQ tg)) (dens (attP tg)) ≤ Real.exp ((γ - 1) * X) := by
    intro tg
    exact moment_le_of_renyiNatT hγ _ _ (likMoment_pos hγ _ _ (dens_isProb _)
      (dens_isProb _).nonneg (absCont_of_support _ _ (hac tg)) (hs tg)) (hatt tg)
  have hM : 1 ≤ Real.exp ((γ - 1) * X) := Real.one_le_exp (mul_nonneg (by linarith) hX)
  have h := transcript_moment_le hM req attQ attP pad N hs hatt'
  unfold renyiNatPMF
  apply renyiNatT_le_of_moment hγ (mul_nonneg (Nat.cast_nonneg N) hX) _ _
    (dens_isProb _).nonneg (dens_isProb _).nonneg
  refine h.trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]; ring_nf

/-! ## Data processing for deterministic maps -/

/-- Hölder on an event: `Q(E) ≤ M_E^{1/α} P(E)^{1-1/α}`, `M_E = Σ_E Q^α P^{1-α}`. -/
theorem holder_massOn {ι : Type*} {α : ℝ} (hα : 1 < α) (Q P : ι → ℝ) (hQ : ∀ i, 0 ≤ Q i)
    (hP : ∀ i, 0 ≤ P i) (hPs : Summable P) (hac : AbsCont Q P)
    (hs : Summable fun i => Q i ^ α * P i ^ (1 - α)) (E : Set ι) :
    massOn Q E ≤ (∑' i, E.indicator (fun i => Q i ^ α * P i ^ (1 - α)) i) ^ (1 / α) *
      (massOn P E) ^ (1 - 1 / α) := by
  classical
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  set q := Real.conjExponent α with hqdef
  have hpq : α.HolderConjugate q := Real.HolderConjugate.conjExponent hα
  have hq : q = α / (α - 1) := rfl
  set f : ι → ℝ := E.indicator (fun i => Q i * P i ^ ((1 - α) / α)) with hf
  set g : ι → ℝ := E.indicator (fun i => P i ^ ((α - 1) / α)) with hg
  have hf0 : ∀ i, 0 ≤ f i := fun i => by
    simp only [hf, Set.indicator]; split_ifs
    · exact mul_nonneg (hQ i) (Real.rpow_nonneg (hP i) _)
    · exact le_rfl
  have hg0 : ∀ i, 0 ≤ g i := fun i => by
    simp only [hg, Set.indicator]; split_ifs
    · exact Real.rpow_nonneg (hP i) _
    · exact le_rfl
  have hfα : ∀ i, f i ^ α = E.indicator (fun i => Q i ^ α * P i ^ (1 - α)) i := fun i => by
    simp only [hf, Set.indicator]; split_ifs
    · rw [Real.mul_rpow (hQ i) (Real.rpow_nonneg (hP i) _), ← Real.rpow_mul (hP i)]
      congr 2; field_simp
    · exact Real.zero_rpow hα0.ne'
  have hgq : ∀ i, g i ^ q = E.indicator P i := fun i => by
    simp only [hg, Set.indicator]; split_ifs
    · rw [← Real.rpow_mul (hP i), hq, show (α - 1) / α * (α / (α - 1)) = 1 by field_simp,
        Real.rpow_one]
    · exact Real.zero_rpow (by rw [hq]; positivity)
  have hfg : ∀ i, f i * g i = E.indicator Q i := fun i => by
    simp only [hf, hg, Set.indicator]; split_ifs
    · rcases (hP i).eq_or_lt with h0 | hpos
      · rw [hac i h0.symm]; ring
      · rw [mul_assoc, ← Real.rpow_add hpos, show (1 - α) / α + (α - 1) / α = 0 by ring,
          Real.rpow_zero, mul_one]
    · ring
  have hsf : Summable fun i => f i ^ α := by
    refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hf0 i) _) (fun i => ?_) hs
    rw [hfα]; simp only [Set.indicator]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (hQ i) _) (Real.rpow_nonneg (hP i) _)
  have hsg : Summable fun i => g i ^ q := by
    refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hg0 i) _) (fun i => ?_) hPs
    rw [hgq]; simp only [Set.indicator]; split_ifs
    · exact le_rfl
    · exact hP i
  have hH := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hf0 hg0 hsf hsg
  have hL : massOn Q E = ∑' i, f i * g i := by
    unfold massOn; exact tsum_congr fun i => (hfg i).symm
  have e1 : ∑' i, f i ^ α = ∑' i, E.indicator (fun i => Q i ^ α * P i ^ (1 - α)) i :=
    tsum_congr hfα
  have e2 : ∑' i, g i ^ q = massOn P E := by unfold massOn; exact tsum_congr hgq
  rw [hL, ← e1, ← e2, show 1 - 1 / α = 1 / q by rw [hq]; field_simp]
  exact hH

/-- The per-event moment inequality `Q(E)^α P(E)^{1-α} ≤ Σ_E Q^α P^{1-α}` (`Q ≪ P`). -/
theorem fiber_moment_le {ι : Type*} {α : ℝ} (hα : 1 < α) (Q P : ι → ℝ) (hQ : ∀ i, 0 ≤ Q i)
    (hP : ∀ i, 0 ≤ P i) (hPs : Summable P) (hac : AbsCont Q P)
    (hs : Summable fun i => Q i ^ α * P i ^ (1 - α)) (E : Set ι) :
    massOn Q E ^ α * massOn P E ^ (1 - α) ≤
      ∑' i, E.indicator (fun i => Q i ^ α * P i ^ (1 - α)) i := by
  have hH := holder_massOn hα Q P hQ hP hPs hac hs E
  set ME := ∑' i, E.indicator (fun i => Q i ^ α * P i ^ (1 - α)) i with hME
  have hME0 : 0 ≤ ME := tsum_nonneg fun i => Set.indicator_nonneg
    (fun j _ => mul_nonneg (Real.rpow_nonneg (hQ j) _) (Real.rpow_nonneg (hP j) _)) i
  have hQE : 0 ≤ massOn Q E := tsum_nonneg fun i => Set.indicator_nonneg (fun j _ => hQ j) i
  have hPE : 0 ≤ massOn P E := tsum_nonneg fun i => Set.indicator_nonneg (fun j _ => hP j) i
  have hα0 : 0 < α := by linarith
  have hb : 0 < 1 - 1 / α := by
    have : 1 / α < 1 := by rw [div_lt_one hα0]; exact hα
    linarith
  rcases hPE.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hb.ne', mul_zero] at hH
    have hz : massOn Q E = 0 := le_antisymm hH hQE
    rw [hz, Real.zero_rpow hα0.ne', zero_mul]
    exact hME0
  · have h1 : massOn Q E ^ α ≤ (ME ^ (1 / α) * massOn P E ^ (1 - 1 / α)) ^ α :=
      Real.rpow_le_rpow hQE hH hα0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hME0 _) (Real.rpow_nonneg hPE _), ← Real.rpow_mul hME0,
      ← Real.rpow_mul hPE, show 1 / α * α = 1 by field_simp,
      show (1 - 1 / α) * α = α - 1 by field_simp, Real.rpow_one] at h1
    calc massOn Q E ^ α * massOn P E ^ (1 - α)
        ≤ ME * massOn P E ^ (α - 1) * massOn P E ^ (1 - α) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hPE _)
      _ = ME := by
          rw [mul_assoc, ← Real.rpow_add hpos, show α - 1 + (1 - α) = 0 by ring,
            Real.rpow_zero, mul_one]

theorem pushR_eq_massOn {ι κ : Type*} (f : ι → κ) (Q : ι → ℝ) (o : κ) :
    pushR f Q o = massOn Q (f ⁻¹' {o}) := by
  classical
  unfold pushR massOn
  refine tsum_congr fun i => ?_
  by_cases h : f i = o
  · simp [Set.indicator, h]
  · have h' : ¬ o = f i := fun e => h e.symm
    simp [Set.indicator, h, h']

/-- Finite partial sums of the pushed moment are bounded by the moment. -/
theorem pushR_moment_partial {ι κ : Type*} {γ : ℝ} (hγ : 1 < γ) (f : ι → κ) (Q P : ι → ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hP : ∀ i, 0 ≤ P i) (hPs : Summable P)
    (hac : AbsCont Q P) (hs : Summable fun i => Q i ^ γ * P i ^ (1 - γ)) (u : Finset κ) :
    ∑ o ∈ u, pushR f Q o ^ γ * pushR f P o ^ (1 - γ) ≤ likMoment γ Q P := by
  classical
  set F : ι → ℝ := fun i => Q i ^ γ * P i ^ (1 - γ) with hFdef
  have hF0 : ∀ i, 0 ≤ F i := fun i => mul_nonneg (Real.rpow_nonneg (hQ i) _) (Real.rpow_nonneg (hP i) _)
  have step : ∀ o, pushR f Q o ^ γ * pushR f P o ^ (1 - γ) ≤
      ∑' i, (if f i = o then F i else 0) := by
    intro o
    rw [pushR_eq_massOn, pushR_eq_massOn]
    refine (fiber_moment_le hγ Q P hQ hP hPs hac hs _).trans (le_of_eq ?_)
    refine tsum_congr fun i => ?_
    by_cases h : f i = o <;> simp [Set.indicator, h, hFdef]
  have hsum_o : ∀ o, Summable (fun i => if f i = o then F i else 0) := fun o =>
    Summable.of_nonneg_of_le (fun i => by split_ifs; exact hF0 i; exact le_rfl)
      (fun i => by split_ifs; exact le_rfl; exact hF0 i) hs
  have hle : ∀ i, ∑ o ∈ u, (if f i = o then F i else 0) ≤ F i := by
    intro i
    rw [Finset.sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact hF0 i
  calc ∑ o ∈ u, pushR f Q o ^ γ * pushR f P o ^ (1 - γ)
      ≤ ∑ o ∈ u, ∑' i, (if f i = o then F i else 0) := Finset.sum_le_sum fun o _ => step o
    _ = ∑' i, ∑ o ∈ u, (if f i = o then F i else 0) :=
        (Summable.tsum_finsetSum fun o _ => hsum_o o).symm
    _ ≤ ∑' i, F i :=
        Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le
          (fun i => Finset.sum_nonneg fun o _ => by split_ifs; exact hF0 i; exact le_rfl) hle hs) hs

/-- Moment form, `γ > 1`, `Q ≪ P`. -/
theorem likMoment_pushR_le {ι κ : Type*} {γ : ℝ} (hγ : 1 < γ) (f : ι → κ) (Q P : ι → ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hP : ∀ i, 0 ≤ P i) (hQs : Summable Q) (hPs : Summable P)
    (hac : AbsCont Q P) (hs : Summable fun i => Q i ^ γ * P i ^ (1 - γ)) :
    likMoment γ (pushR f Q) (pushR f P) ≤ likMoment γ Q P := by
  exact tsum_le_of_sum_le' (tsum_nonneg fun i => mul_nonneg (Real.rpow_nonneg (hQ i) _)
    (Real.rpow_nonneg (hP i) _)) (pushR_moment_partial hγ f Q P hQ hP hPs hac hs)

/-- `PMF` form: `D_γ(f_*Q‖f_*P) ≤ D_γ(Q‖P)`. -/
theorem renyiNatPMF_map_le {ι κ : Type} {γ : ℝ} (hγ : 1 < γ) (f : ι → κ) (Q P : PMF ι)
    (hac : Q.support ⊆ P.support) (hs : Summable fun i => dens Q i ^ γ * dens P i ^ (1 - γ)) :
    renyiNatPMF γ (Q.map f) (P.map f) ≤ renyiNatPMF γ Q P := by
  have hQ := dens_isProb Q
  have hP := dens_isProb P
  have hacR := absCont_of_support Q P hac
  have hpart := pushR_moment_partial hγ f (dens Q) (dens P) hQ.nonneg hP.nonneg hP.summable hacR hs
  have hle : likMoment γ (pushR f (dens Q)) (pushR f (dens P)) ≤ likMoment γ (dens Q) (dens P) :=
    tsum_le_of_sum_le' (tsum_nonneg fun i => mul_nonneg (Real.rpow_nonneg (hQ.nonneg i) _)
      (Real.rpow_nonneg (hP.nonneg i) _)) hpart
  have hsumm : Summable (fun o => pushR f (dens Q) o ^ γ * pushR f (dens P) o ^ (1 - γ)) := by
    refine summable_of_sum_le (fun o => ?_) hpart
    rw [← dens_map, ← dens_map]
    exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hacM : (Q.map f).support ⊆ (P.map f).support := by
    rw [PMF.support_map, PMF.support_map]; exact Set.image_mono hac
  have hpos : 0 < likMoment γ (pushR f (dens Q)) (pushR f (dens P)) := by
    rw [← dens_map, ← dens_map] at hsumm ⊢
    exact likMoment_pos hγ _ _ (dens_isProb _) (dens_isProb _).nonneg
      (absCont_of_support _ _ hacM) hsumm
  unfold renyiNatPMF renyiNatT
  rw [dens_map, dens_map]
  exact (div_le_div_iff_of_pos_right (by linarith)).2 (Real.log_le_log hpos hle)

/-! ## Event transfer (Hölder) and the environment average (Jensen) -/

/-- Hölder event transfer (`distribution.tex`, proof of `lem:transfer`): if `D_α(Q‖P) ≤ d` bits, then
`Q(E) ≤ (2^d P(E))^{1-1/α}`. -/
theorem event_transfer {ι : Type*} {α d : ℝ} (hα : 1 < α) (Q P : ι → ℝ) (hQ : ∀ i, 0 ≤ Q i)
    (hP : ∀ i, 0 ≤ P i) (hPs : Summable P) (hac : AbsCont Q P)
    (hs : Summable fun i => Q i ^ α * P i ^ (1 - α)) (hd : renyiBitT α Q P ≤ d) (E : Set ι) :
    massOn Q E ≤ ((2 : ℝ) ^ d * massOn P E) ^ (1 - 1 / α) := by
  classical
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  set q := Real.conjExponent α with hqdef
  have hpq : α.HolderConjugate q := Real.HolderConjugate.conjExponent hα
  have hq : q = α / (α - 1) := rfl
  set f : ι → ℝ := E.indicator (fun i => Q i * P i ^ ((1 - α) / α)) with hf
  set g : ι → ℝ := E.indicator (fun i => P i ^ ((α - 1) / α)) with hg
  have hf0 : ∀ i, 0 ≤ f i := fun i => by
    simp only [hf, Set.indicator]; split_ifs
    · exact mul_nonneg (hQ i) (Real.rpow_nonneg (hP i) _)
    · exact le_rfl
  have hg0 : ∀ i, 0 ≤ g i := fun i => by
    simp only [hg, Set.indicator]; split_ifs
    · exact Real.rpow_nonneg (hP i) _
    · exact le_rfl
  have hfα : ∀ i, f i ^ α = E.indicator (fun i => Q i ^ α * P i ^ (1 - α)) i := fun i => by
    simp only [hf, Set.indicator]; split_ifs
    · rw [Real.mul_rpow (hQ i) (Real.rpow_nonneg (hP i) _), ← Real.rpow_mul (hP i)]
      congr 2; field_simp
    · exact Real.zero_rpow hα0.ne'
  have hgq : ∀ i, g i ^ q = E.indicator P i := fun i => by
    simp only [hg, Set.indicator]; split_ifs
    · rw [← Real.rpow_mul (hP i), hq, show (α - 1) / α * (α / (α - 1)) = 1 by field_simp,
        Real.rpow_one]
    · exact Real.zero_rpow (by rw [hq]; positivity)
  have hfg : ∀ i, f i * g i = E.indicator Q i := fun i => by
    simp only [hf, hg, Set.indicator]; split_ifs
    · rcases (hP i).eq_or_lt with h0 | hpos
      · rw [hac i h0.symm]; ring
      · rw [mul_assoc, ← Real.rpow_add hpos, show (1 - α) / α + (α - 1) / α = 0 by ring,
          Real.rpow_zero, mul_one]
    · ring
  have hsf : Summable fun i => f i ^ α := by
    refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hf0 i) _) (fun i => ?_) hs
    rw [hfα]; simp only [Set.indicator]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (hQ i) _) (Real.rpow_nonneg (hP i) _)
  have hsg : Summable fun i => g i ^ q := by
    refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hg0 i) _) (fun i => ?_) hPs
    rw [hgq]; simp only [Set.indicator]; split_ifs
    · exact le_rfl
    · exact hP i
  have hH := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hf0 hg0 hsf hsg
  have hL : massOn Q E = ∑' i, f i * g i := by
    unfold massOn; exact tsum_congr fun i => (hfg i).symm
  have hfsum : ∑' i, f i ^ α ≤ likMoment α Q P := by
    refine hsf.tsum_le_tsum (fun i => ?_) hs
    rw [hfα]; simp only [Set.indicator]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (hQ i) _) (Real.rpow_nonneg (hP i) _)
  have hgsum : ∑' i, g i ^ q = massOn P E := by unfold massOn; exact tsum_congr hgq
  have hM0 : 0 ≤ ∑' i, f i ^ α := tsum_nonneg fun i => Real.rpow_nonneg (hf0 i) _
  have hPE : 0 ≤ massOn P E := by
    unfold massOn; exact tsum_nonneg fun i => Set.indicator_nonneg (fun j _ => hP j) i
  have hmom : (∑' i, f i ^ α) ^ (1 / α) ≤ ((2 : ℝ) ^ d) ^ (1 - 1 / α) := by
    rcases hM0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity)]; positivity
    · have hMpos : 0 < likMoment α Q P := lt_of_lt_of_le hpos hfsum
      have hd' : renyiNatT α Q P ≤ d * Real.log 2 := by
        unfold renyiBitT at hd
        rwa [div_le_iff₀ (Real.log_pos (by norm_num))] at hd
      have hM := moment_le_of_renyiNatT hα Q P hMpos hd'
      have h2 : Real.exp ((α - 1) * (d * Real.log 2)) = (2 : ℝ) ^ ((α - 1) * d) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
      calc (∑' i, f i ^ α) ^ (1 / α) ≤ ((2 : ℝ) ^ ((α - 1) * d)) ^ (1 / α) :=
            Real.rpow_le_rpow hM0 (hfsum.trans (hM.trans h2.le)) (by positivity)
        _ = ((2 : ℝ) ^ d) ^ (1 - 1 / α) := by
            rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
            congr 1; field_simp
  rw [hL]
  calc ∑' i, f i * g i ≤ (∑' i, f i ^ α) ^ (1 / α) * (∑' i, g i ^ q) ^ (1 / q) := hH
    _ ≤ ((2 : ℝ) ^ d) ^ (1 - 1 / α) * (massOn P E) ^ (1 - 1 / α) := by
        rw [hgsum, show 1 / q = 1 - 1 / α by rw [hq]; field_simp]
        exact mul_le_mul_of_nonneg_right hmom (Real.rpow_nonneg hPE _)
    _ = ((2 : ℝ) ^ d * massOn P E) ^ (1 - 1 / α) :=
        (Real.mul_rpow (by positivity) hPE).symm

/-- `PMF` form of the event transfer. -/
theorem event_transfer_pmf {ι : Type} {α d : ℝ} (hα : 1 < α) (Q P : PMF ι)
    (hac : Q.support ⊆ P.support) (hs : Summable fun i => dens Q i ^ α * dens P i ^ (1 - α))
    (hd : renyiBitPMF α Q P ≤ d) (E : Set ι) :
    prob Q E ≤ ((2 : ℝ) ^ d * prob P E) ^ (1 - 1 / α) := by
  have hQ := dens_isProb Q
  have hP := dens_isProb P
  rw [prob_eq_massOn, prob_eq_massOn]
  exact event_transfer hα (dens Q) (dens P) hQ.nonneg hP.nonneg hP.summable
    (absCont_of_support Q P hac) hs hd E

/-- Jensen over the environment (keys, adversary coins): `x ↦ x^a` is concave for `0 ≤ a ≤ 1`,
so a pointwise transfer `q ω ≤ C p(ω)^a` averages to `E q ≤ C (E p)^a`. -/
theorem mix_transfer {Ω : Type} (μ : PMF Ω) (p q : Ω → ℝ) {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hp : ∀ ω, 0 ≤ p ω ∧ p ω ≤ 1) (hfix : ∀ ω, q ω ≤ C * p ω ^ a) :
    ∑' ω, dens μ ω * q ω ≤ C * (∑' ω, dens μ ω * p ω) ^ a := by
  have hμ := dens_isProb μ
  have hsp : Summable (fun ω => dens μ ω * p ω) :=
    Summable.of_nonneg_of_le (fun ω => mul_nonneg (hμ.nonneg ω) (hp ω).1)
      (fun ω => by nlinarith [hμ.nonneg ω, (hp ω).2, (hp ω).1]) hμ.summable
  have hpa1 : ∀ ω, p ω ^ a ≤ 1 := fun ω => Real.rpow_le_one (hp ω).1 (hp ω).2 ha0
  have hspa : Summable (fun ω => dens μ ω * p ω ^ a) :=
    Summable.of_nonneg_of_le (fun ω => mul_nonneg (hμ.nonneg ω) (Real.rpow_nonneg (hp ω).1 _))
      (fun ω => by nlinarith [hμ.nonneg ω, hpa1 ω]) hμ.summable
  set m := ∑' ω, dens μ ω * p ω with hm
  have hm0 : 0 ≤ m := tsum_nonneg fun ω => mul_nonneg (hμ.nonneg ω) (hp ω).1
  have hJ : ∑' ω, dens μ ω * p ω ^ a ≤ m ^ a := by
    rcases ha0.eq_or_lt with ha | ha
    · subst ha
      simp only [Real.rpow_zero, mul_one]
      rw [hμ.tsum_one]
    rcases hm0.eq_or_lt with hm0' | hmpos
    · have h0 : ∀ ω, dens μ ω * p ω ^ a = 0 := by
        intro ω
        have hle : dens μ ω * p ω ≤ m :=
          hsp.le_tsum ω (fun j _ => mul_nonneg (hμ.nonneg j) (hp j).1)
        have hz : dens μ ω * p ω = 0 :=
          le_antisymm (by linarith) (mul_nonneg (hμ.nonneg ω) (hp ω).1)
        rcases mul_eq_zero.1 hz with h | h
        · simp [h]
        · simp [h, Real.zero_rpow ha.ne']
      simp only [h0, tsum_zero]
      exact Real.rpow_nonneg hm0 _
    · have htan : ∀ ω, dens μ ω * p ω ^ a ≤
          dens μ ω * (m ^ a * (1 - a)) + dens μ ω * p ω * (m ^ a * a / m) := by
        intro ω
        have hs : -1 ≤ p ω / m - 1 := by
          have := div_nonneg (hp ω).1 hm0; linarith
        have hb := rpow_one_add_le_one_add_mul_self hs ha0 ha1
        rw [show 1 + (p ω / m - 1) = p ω / m by ring, Real.div_rpow (hp ω).1 hm0] at hb
        have hma : 0 < m ^ a := Real.rpow_pos_of_pos hmpos a
        have h1 : p ω ^ a ≤ m ^ a * (1 + a * (p ω / m - 1)) := by
          rw [div_le_iff₀ hma] at hb; linarith
        have e : m ^ a * (1 + a * (p ω / m - 1)) = m ^ a * (1 - a) + p ω * (m ^ a * a / m) := by
          field_simp; ring
        rw [e] at h1
        nlinarith [hμ.nonneg ω]
      have hs1 : Summable (fun ω => dens μ ω * (m ^ a * (1 - a))) := hμ.summable.mul_right _
      have hs2 : Summable (fun ω => dens μ ω * p ω * (m ^ a * a / m)) := hsp.mul_right _
      calc ∑' ω, dens μ ω * p ω ^ a
          ≤ ∑' ω, (dens μ ω * (m ^ a * (1 - a)) + dens μ ω * p ω * (m ^ a * a / m)) :=
            hspa.tsum_le_tsum htan (hs1.add hs2)
        _ = m ^ a * (1 - a) + m * (m ^ a * a / m) := by
            rw [hs1.tsum_add hs2, tsum_mul_right, tsum_mul_right, hμ.tsum_one, ← hm]; ring
        _ = m ^ a := by field_simp; ring
  by_cases hq : Summable (fun ω => dens μ ω * q ω)
  · calc ∑' ω, dens μ ω * q ω ≤ ∑' ω, C * (dens μ ω * p ω ^ a) :=
          hq.tsum_le_tsum (fun ω => by
            have := mul_le_mul_of_nonneg_left (hfix ω) (hμ.nonneg ω); linarith) (hspa.mul_left C)
      _ = C * ∑' ω, dens μ ω * p ω ^ a := tsum_mul_left
      _ ≤ C * m ^ a := mul_le_mul_of_nonneg_left hJ hC
  · rw [tsum_eq_zero_of_not_summable hq]
    exact mul_nonneg hC (Real.rpow_nonneg hm0 _)

/-! ## χ² and total variation -/

theorem exists_supported {α : Type} (q : List α → α → ℝ) (hq : ∀ h, IsProb (q h)) :
    ∀ (n : ℕ) (pre : List α), ∃ h : List α, h.length = n ∧
      Supported (fun g => {z | q g z ≠ 0}) pre h
  | 0, pre => ⟨[], rfl, supported_nil _ _⟩
  | n + 1, pre => by
    obtain ⟨z, hz⟩ : ∃ z, q pre z ≠ 0 := by
      by_contra hne
      push_neg at hne
      have := (hq pre).tsum_one
      simp [hne] at this
    obtain ⟨h, hl, hs⟩ := exists_supported q hq n (pre ++ [z])
    exact ⟨z :: h, by simp [hl], (supported_cons _ _ _ _).2 ⟨hz, hs⟩⟩

theorem tvDist_nonneg {ι : Type*} (Q P : ι → ℝ) : 0 ≤ tvDist Q P :=
  mul_nonneg (by norm_num) (tsum_nonneg fun i => abs_nonneg _)

theorem partial_seqDens_le_one {α : Type} (v : List α → α → ℝ) (hv : ∀ h, IsProb (v h))
    (m : ℕ) (pre : List α) (s : Finset (List α)) : ∑ x ∈ s, seqDens v m pre x ≤ 1 := by
  have h := partial_moment_le 1 one_ne_zero v v (fun h z => (hv h).nonneg z)
    (fun h z => (hv h).nonneg z) (fun h => by simpa using (hv h).summable) m pre (fun _ => 1)
    (fun _ => zero_le_one) (fun h _ _ => by
      unfold likMoment; simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
      exact (hv _).tsum_one.le) s
  simpa using h

theorem partial_tv_le {α : Type} (q v : List α → α → ℝ) (hq : ∀ h, IsProb (q h))
    (hv : ∀ h, IsProb (v h)) :
    ∀ (m : ℕ) (pre : List α) (δ : ℕ → ℝ), (∀ i < m, 0 ≤ δ i) →
      (∀ h : List α, h.length < m → Supported (fun g => {z | q g z ≠ 0}) pre h →
        tvDist (q (pre ++ h)) (v (pre ++ h)) ≤ δ h.length) →
      ∀ s : Finset (List α), ∑ x ∈ s, |seqDens q m pre x - seqDens v m pre x| ≤
        2 * ∑ i ∈ Finset.range m, δ i := by
  classical
  intro m
  induction m with
  | zero =>
    intro pre δ _ _ s
    have : ∀ x : List α, |seqDens q 0 pre x - seqDens v 0 pre x| = 0 := by
      intro x; cases x <;> simp [seqDens]
    simp [this]
  | succ m ih =>
    intro pre δ hδ hst s
    have hF0 : ∀ x, 0 ≤ |seqDens q (m + 1) pre x - seqDens v (m + 1) pre x| := fun x => abs_nonneg _
    have hnil : |seqDens q (m + 1) pre [] - seqDens v (m + 1) pre []| = 0 := by simp [seqDens]
    obtain ⟨H, T, hHT⟩ := sum_list_le_heads s _ hF0 hnil
    set X := 2 * ∑ i ∈ Finset.range m, δ (i + 1) with hX
    have hX0 : 0 ≤ X := by
      rw [hX]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi =>
        hδ (i + 1) (by simp at hi; omega))
    have hqn := fun z => (hq pre).nonneg z
    have hcons : ∀ z zs, |seqDens q (m + 1) pre (z :: zs) - seqDens v (m + 1) pre (z :: zs)| ≤
        |q pre z - v pre z| * seqDens v m (pre ++ [z]) zs +
        q pre z * |seqDens q m (pre ++ [z]) zs - seqDens v m (pre ++ [z]) zs| := by
      intro z zs
      rw [seqDens_succ_cons, seqDens_succ_cons]
      have hB := seqDens_nonneg v (fun h z => (hv h).nonneg z) m (pre ++ [z]) zs
      calc |q pre z * seqDens q m (pre ++ [z]) zs - v pre z * seqDens v m (pre ++ [z]) zs|
          = |(q pre z - v pre z) * seqDens v m (pre ++ [z]) zs +
              q pre z * (seqDens q m (pre ++ [z]) zs - seqDens v m (pre ++ [z]) zs)| := by
            congr 1; ring
        _ ≤ |(q pre z - v pre z) * seqDens v m (pre ++ [z]) zs| +
              |q pre z * (seqDens q m (pre ++ [z]) zs - seqDens v m (pre ++ [z]) zs)| :=
            abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hB, abs_of_nonneg (hqn z)]
    have hz : ∀ z, ∑ zs ∈ T, |seqDens q (m + 1) pre (z :: zs) - seqDens v (m + 1) pre (z :: zs)| ≤
        |q pre z - v pre z| + q pre z * X := by
      intro z
      calc _ ≤ ∑ zs ∈ T, (|q pre z - v pre z| * seqDens v m (pre ++ [z]) zs +
              q pre z * |seqDens q m (pre ++ [z]) zs - seqDens v m (pre ++ [z]) zs|) :=
            Finset.sum_le_sum fun zs _ => hcons z zs
        _ = |q pre z - v pre z| * ∑ zs ∈ T, seqDens v m (pre ++ [z]) zs +
              q pre z * ∑ zs ∈ T, |seqDens q m (pre ++ [z]) zs - seqDens v m (pre ++ [z]) zs| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ |q pre z - v pre z| * 1 + q pre z * X := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (partial_seqDens_le_one v hv m _ T) (abs_nonneg _)
            · by_cases hqz : q pre z = 0
              · simp [hqz]
              · apply mul_le_mul_of_nonneg_left _ (hqn z)
                apply ih (pre ++ [z]) (fun i => δ (i + 1)) (fun i hi => hδ (i + 1) (by omega))
                intro h hh hsup
                have := hst (z :: h) (by simp; omega) ((supported_cons _ _ _ _).2 ⟨hqz, hsup⟩)
                simpa [List.append_assoc] using this
        _ = _ := by ring
    have hsabs : Summable fun z => |q pre z - v pre z| :=
      ((hq pre).summable.sub (hv pre).summable).abs
    have h0 : ∑ z ∈ H, |q pre z - v pre z| ≤ 2 * δ 0 := by
      have h1 := hsabs.sum_le_tsum H (fun z _ => abs_nonneg _)
      have h2 := hst [] (by simp) (supported_nil _ _)
      simp only [List.append_nil, List.length_nil, tvDist] at h2
      linarith
    have hqH : ∑ z ∈ H, q pre z ≤ 1 := by
      have := (hq pre).summable.sum_le_tsum H (fun z _ => hqn z)
      rw [(hq pre).tsum_one] at this; exact this
    calc ∑ x ∈ s, |seqDens q (m + 1) pre x - seqDens v (m + 1) pre x|
        ≤ ∑ z ∈ H, ∑ zs ∈ T, |seqDens q (m + 1) pre (z :: zs) - seqDens v (m + 1) pre (z :: zs)| :=
          hHT
      _ ≤ ∑ z ∈ H, (|q pre z - v pre z| + q pre z * X) := Finset.sum_le_sum fun z _ => hz z
      _ = ∑ z ∈ H, |q pre z - v pre z| + (∑ z ∈ H, q pre z) * X := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ 2 * δ 0 + 1 * X := add_le_add h0 (mul_le_mul_of_nonneg_right hqH hX0)
      _ = 2 * ∑ i ∈ Finset.range (m + 1), δ i := by
          rw [hX, Finset.sum_range_succ']; ring

/-- TV chain (hybrid / coupling until the first disagreement): per-prefix distance at most
`δ (length)` at every prefix supported by `q` gives path distance `≤ Σ_{i<m} δ i`. -/
theorem tvDist_seqDens_le {α : Type} (q v : List α → α → ℝ) (hq : ∀ h, IsProb (q h))
    (hv : ∀ h, IsProb (v h)) (δ : ℕ → ℝ) (m : ℕ) (pre : List α)
    (hstep : ∀ h : List α, h.length < m → Supported (fun g => {z | q g z ≠ 0}) pre h →
      tvDist (q (pre ++ h)) (v (pre ++ h)) ≤ δ h.length) :
    tvDist (seqDens q m pre) (seqDens v m pre) ≤ ∑ i ∈ Finset.range m, δ i := by
  have hδ : ∀ i < m, 0 ≤ δ i := by
    intro i hi
    obtain ⟨h, hl, hs⟩ := exists_supported q hq i pre
    have := hstep h (by omega) hs
    rw [hl] at this
    exact (tvDist_nonneg _ _).trans this
  have hpart := partial_tv_le q v hq hv m pre δ hδ hstep
  unfold tvDist
  have h0 : 0 ≤ 2 * ∑ i ∈ Finset.range m, δ i :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi => hδ i (by simpa using hi))
  have := Real.tsum_le_of_sum_le (fun x => abs_nonneg _) hpart
  linarith

theorem summable_ite_of {ι : Type*} (c : ι → Prop) [DecidablePred c] (g : ι → ℝ)
    (hg0 : ∀ i, 0 ≤ g i) (hg : Summable g) : Summable fun i => if c i then g i else 0 :=
  Summable.of_nonneg_of_le (fun i => by split_ifs; exacts [hg0 i, le_rfl])
    (fun i => by split_ifs; exacts [le_rfl, hg0 i]) hg

theorem abs_tsum_le_of {ι : Type*} (g : ι → ℝ) (hg : Summable fun i => |g i|) :
    |∑' i, g i| ≤ ∑' i, |g i| := by
  have hn : Summable fun i => ‖g i‖ := hg.congr fun i => (Real.norm_eq_abs _).symm
  calc |∑' i, g i| = ‖∑' i, g i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i, ‖g i‖ := norm_tsum_le_tsum_norm hn
    _ = ∑' i, |g i| := tsum_congr fun i => Real.norm_eq_abs _

/-- Data processing for TV. -/
theorem tvDist_pushR_le {ι κ : Type*} (f : ι → κ) (Q P : ι → ℝ) (hQ : IsProb Q) (hP : IsProb P) :
    tvDist (pushR f Q) (pushR f P) ≤ tvDist Q P := by
  classical
  have hD : Summable fun i => |Q i - P i| := (hQ.summable.sub hP.summable).abs
  have hfib : ∀ o, |pushR f Q o - pushR f P o| ≤ ∑' i, (if o = f i then |Q i - P i| else 0) := by
    intro o
    have sQ := summable_ite_of (fun i => o = f i) Q hQ.nonneg hQ.summable
    have sP := summable_ite_of (fun i => o = f i) P hP.nonneg hP.summable
    have sA := summable_ite_of (fun i => o = f i) (fun i => |Q i - P i|) (fun i => abs_nonneg _) hD
    unfold pushR
    rw [← sQ.tsum_sub sP]
    have e : (fun i => (if o = f i then Q i else 0) - (if o = f i then P i else 0)) =
        fun i => if o = f i then Q i - P i else 0 := by
      funext i; split_ifs <;> ring
    rw [e]
    have e2 : (fun i => |(if o = f i then Q i - P i else 0)|) =
        fun i => if o = f i then |Q i - P i| else 0 := by
      funext i; split_ifs <;> simp
    have := abs_tsum_le_of (fun i => if o = f i then Q i - P i else 0) (by rw [e2]; exact sA)
    rwa [e2] at this
  have hpart : ∀ u : Finset κ, ∑ o ∈ u, |pushR f Q o - pushR f P o| ≤ ∑' i, |Q i - P i| := by
    intro u
    have hle : ∀ i, ∑ o ∈ u, (if o = f i then |Q i - P i| else 0) ≤ |Q i - P i| := by
      intro i
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact abs_nonneg _
    calc ∑ o ∈ u, |pushR f Q o - pushR f P o|
        ≤ ∑ o ∈ u, ∑' i, (if o = f i then |Q i - P i| else 0) := Finset.sum_le_sum fun o _ => hfib o
      _ = ∑' i, ∑ o ∈ u, (if o = f i then |Q i - P i| else 0) :=
          (Summable.tsum_finsetSum fun o _ =>
            summable_ite_of (fun i => o = f i) (fun i => |Q i - P i|) (fun i => abs_nonneg _) hD).symm
      _ ≤ ∑' i, |Q i - P i| :=
          Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le
            (fun i => Finset.sum_nonneg fun o _ => by split_ifs; exacts [abs_nonneg _, le_rfl]) hle hD) hD
  unfold tvDist
  have := Real.tsum_le_of_sum_le (fun o => abs_nonneg _) hpart
  linarith

/-- Two output maps that agree on a good event `G`: TV at most the mass of `¬G`. -/
theorem tvDist_pushR_disagree {ι κ : Type*} (f g : ι → κ) (μ : ι → ℝ) (hμ : IsProb μ)
    (G : Set ι) (hfg : ∀ i ∈ G, f i = g i) :
    tvDist (pushR f μ) (pushR g μ) ≤ massOn μ Gᶜ := by
  classical
  set B : ι → ℝ := fun i => 2 * Gᶜ.indicator μ i with hB
  have hB0 : ∀ i, 0 ≤ B i := fun i => mul_nonneg (by norm_num)
    (Set.indicator_nonneg (fun j _ => hμ.nonneg j) i)
  have hBs : Summable B := ((hμ.summable.indicator Gᶜ).mul_left 2)
  have hfib : ∀ o, |pushR f μ o - pushR g μ o| ≤
      ∑' i, |(if o = f i then μ i else 0) - (if o = g i then μ i else 0)| := by
    intro o
    have sF := summable_ite_of (fun i => o = f i) μ hμ.nonneg hμ.summable
    have sG := summable_ite_of (fun i => o = g i) μ hμ.nonneg hμ.summable
    unfold pushR
    rw [← sF.tsum_sub sG]
    exact abs_tsum_le_of _ (sF.sub sG).abs
  have hle : ∀ (u : Finset κ) i,
      ∑ o ∈ u, |(if o = f i then μ i else 0) - (if o = g i then μ i else 0)| ≤ B i := by
    intro u i
    by_cases hi : i ∈ G
    · have : ∀ o, |(if o = f i then μ i else 0) - (if o = g i then μ i else 0)| = 0 := by
        intro o; rw [hfg i hi]; simp
      simp only [this, Finset.sum_const_zero]; exact hB0 i
    · calc ∑ o ∈ u, |(if o = f i then μ i else 0) - (if o = g i then μ i else 0)|
          ≤ ∑ o ∈ u, ((if o = f i then μ i else 0) + (if o = g i then μ i else 0)) := by
            refine Finset.sum_le_sum fun o _ => ?_
            have a1 : 0 ≤ (if o = f i then μ i else 0) := by split_ifs; exacts [hμ.nonneg i, le_rfl]
            have a2 : 0 ≤ (if o = g i then μ i else 0) := by split_ifs; exacts [hμ.nonneg i, le_rfl]
            rw [abs_le]; constructor <;> linarith
        _ ≤ μ i + μ i := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
            apply add_le_add <;> split_ifs <;> first | exact le_rfl | exact hμ.nonneg i
        _ = B i := by simp [hB, Set.indicator, hi]; ring
  have hpart : ∀ u : Finset κ, ∑ o ∈ u, |pushR f μ o - pushR g μ o| ≤ ∑' i, B i := by
    intro u
    have hs : ∀ o ∈ u, Summable fun i => |(if o = f i then μ i else 0) - (if o = g i then μ i else 0)| :=
      fun o _ => ((summable_ite_of (fun i => o = f i) μ hμ.nonneg hμ.summable).sub
        (summable_ite_of (fun i => o = g i) μ hμ.nonneg hμ.summable)).abs
    calc ∑ o ∈ u, |pushR f μ o - pushR g μ o|
        ≤ ∑ o ∈ u, ∑' i, |(if o = f i then μ i else 0) - (if o = g i then μ i else 0)| :=
          Finset.sum_le_sum fun o _ => hfib o
      _ = ∑' i, ∑ o ∈ u, |(if o = f i then μ i else 0) - (if o = g i then μ i else 0)| :=
          (Summable.tsum_finsetSum hs).symm
      _ ≤ ∑' i, B i := Summable.tsum_le_tsum (hle u)
          (Summable.of_nonneg_of_le (fun i => Finset.sum_nonneg fun o _ => abs_nonneg _) (hle u) hBs) hBs
  have htot := Real.tsum_le_of_sum_le (fun o => abs_nonneg _) hpart
  have hBt : ∑' i, B i = 2 * massOn μ Gᶜ := by
    rw [hB, tsum_mul_left]; rfl
  unfold tvDist
  rw [hBt] at htot
  linarith

/-- Events: `|Q(E) - P(E)| ≤ TV(Q, P)`. -/
theorem massOn_le_add_tvDist {ι : Type*} (Q P : ι → ℝ) (hQ : IsProb Q) (hP : IsProb P)
    (E : Set ι) : massOn Q E ≤ massOn P E + tvDist Q P := by
  classical
  set D : ι → ℝ := fun i => Q i - P i with hDdef
  have hD : Summable D := hQ.summable.sub hP.summable
  have hDa : Summable fun i => |D i| := hD.abs
  have e1 : massOn Q E - massOn P E = ∑' i, E.indicator D i := by
    unfold massOn
    rw [← (hQ.summable.indicator E).tsum_sub (hP.summable.indicator E)]
    refine tsum_congr fun i => ?_
    by_cases hi : i ∈ E <;> simp [Set.indicator, hi, hDdef]
  have e2 : ∑' i, E.indicator D i + ∑' i, Eᶜ.indicator D i = 0 := by
    rw [← (hD.indicator E).tsum_add (hD.indicator Eᶜ)]
    simp only [Set.indicator_self_add_compl_apply]
    rw [hDdef, hQ.summable.tsum_sub hP.summable, hQ.tsum_one, hP.tsum_one, sub_self]
  have e3 : ∑' i, E.indicator (fun i => |D i|) i + ∑' i, Eᶜ.indicator (fun i => |D i|) i =
      ∑' i, |D i| := by
    rw [← (hDa.indicator E).tsum_add (hDa.indicator Eᶜ)]
    simp only [Set.indicator_self_add_compl_apply]
  have b1 : ∑' i, E.indicator D i ≤ ∑' i, E.indicator (fun i => |D i|) i :=
    (hD.indicator E).tsum_le_tsum (fun i => Set.indicator_le_indicator (le_abs_self _))
      (hDa.indicator E)
  have b2 : -∑' i, Eᶜ.indicator D i ≤ ∑' i, Eᶜ.indicator (fun i => |D i|) i := by
    rw [← tsum_neg]
    exact (hD.indicator Eᶜ).neg.tsum_le_tsum (fun i => by
      by_cases hi : i ∈ Eᶜ
      · simp only [Set.indicator_of_mem hi]; exact neg_le_abs _
      · simp [Set.indicator_of_notMem hi]) (hDa.indicator Eᶜ)
  unfold tvDist
  have : massOn Q E - massOn P E ≤ (1 / 2) * ∑' i, |D i| := by linarith
  simpa [hDdef] using (by linarith : massOn Q E ≤ massOn P E + (1 / 2) * ∑' i, |D i|)

/-- N-attempt transcript TV: per-target distance `≤ δ` gives `≤ N δ`. -/
theorem transcript_tv_le {T O : Type} {δ : ℝ} (hδ : 0 ≤ δ) (req : List O → Option T) (attQ attP : T → PMF O)
    (pad : O) (N : ℕ) (hatt : ∀ tg, tvPMF (attQ tg) (attP tg) ≤ δ) :
    tvPMF (transcriptDist req attQ pad N) (transcriptDist req attP pad N) ≤ N * δ := by
  unfold tvPMF transcriptDist
  rw [seqDist_dens_eq, seqDist_dens_eq]
  have h := tvDist_seqDens_le (fun h => dens (attemptKernel req attQ pad h))
    (fun h => dens (attemptKernel req attP pad h)) (fun h => dens_isProb _) (fun h => dens_isProb _)
    (fun _ => δ) N [] (by
      intro h _ _
      cases hr : req ([] ++ h) with
      | none =>
        rw [attemptKernel_stop _ _ _ _ hr, attemptKernel_stop _ _ _ _ hr]
        simp [tvDist, hδ]
      | some tg =>
        rw [attemptKernel_some _ _ _ _ _ hr, attemptKernel_some _ _ _ _ _ hr]
        exact hatt tg)
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## Products along paths and finite path sets -/

/-- Product of per-step factors `g (prefix) (draw)` along a path drawn after `pre`. -/
def prodAlong {α : Type} (g : List α → α → ℝ) : List α → List α → ℝ
  | _, [] => 1
  | pre, z :: zs => g pre z * prodAlong g (pre ++ [z]) zs

/-- The finite set of paths through prescribed finite prefix sets. -/
noncomputable def pathsOf (S : List ℤ → Finset ℤ) : ℕ → List ℤ → Finset (List ℤ)
  | 0, _ => {[]}
  | m + 1, pre => (S pre).biUnion fun z => (pathsOf S m (pre ++ [z])).image (List.cons z)

theorem mem_pathsOf (κ : List ℤ → ℤ → ℝ) (S : List ℤ → Finset ℤ)
    (hS : ∀ h z, κ h z ≠ 0 → z ∈ S h) :
    ∀ (m : ℕ) (pre x : List ℤ), seqDens κ m pre x ≠ 0 → x ∈ pathsOf S m pre := by
  intro m
  induction m with
  | zero =>
    intro pre x hx
    cases x with
    | nil => simp [pathsOf]
    | cons z zs => simp [seqDens] at hx
  | succ m ih =>
    intro pre x hx
    cases x with
    | nil => simp [seqDens] at hx
    | cons z zs =>
      rw [seqDens_succ_cons] at hx
      have h1 : κ pre z ≠ 0 := left_ne_zero_of_mul hx
      have h2 := right_ne_zero_of_mul hx
      simp only [pathsOf, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨z, hS _ _ h1, zs, ih _ _ h2, rfl⟩

end FalconQ64.Math
