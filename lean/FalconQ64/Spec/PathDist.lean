/-
Sequential path distributions with prefix-dependent kernels, and the N-attempt transcript.

Paper: `main_gaussian_transfer.tex` (Theorem `thm:adaptive-moment`: `m` integers sampled
successively, where the finite sets `S_i`, standard deviations, centers and weights may depend on
the preceding samples); `distribution.tex` (§`sec:direct-transfer` and the proof of `thm:main`: path
distributions `Q_direct`, `V_1`, `P`; adaptive requests; "pad an experiment that stops early with common
deterministic outputs"; §`sec:event-transfer`: same key distribution, request rule, fresh-salt
retry rule, output map, verifier and maximum number of attempts in all experiments).
No Rust function (probability model). The definitions were also checked in Python on finite
kernels with exact rationals.

Conventions:
* A prefix is the list of earlier draws IN DRAW ORDER (`pre ++ [z]` appends the new draw), so the
  draw at step `i` of a path `p` sees the prefix `p.take i`; this matches the traversal's
  `Walk.History = ℕ → ℤ` through `fun j => p.getD j 0` (centers are prefix functions,
  `Math.Walk.walk_center_prefix`).
* Distributions are `PMF` (values in `ℝ≥0∞`); `dens μ a = (μ a).toReal` converts once, at the boundary
  (`seqDist_toReal`), to the real densities used by `Math/RenyiPath.lean`.
* Probability over the sampler bytes is NOT modelled here: `Math.DirectCandidate` proves that a
  candidate read from a uniform pseudorandom stream (`Spec.streamDist`) has the attempt distribution built from `seqDist`.
  The SHAKE model stays a hypothesis of the Rust-level statements.
* `N` bounds the number of candidate attempts (including retries). A stopped
  experiment (`req h = none`) is padded with the common deterministic observation `pad`.
-/
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad

namespace FalconQ64.Spec.PathDist

open scoped ENNReal

/-! ## Sequential distributions -/

/-- A prefix-dependent kernel: the distribution of the next draw given the earlier draws (draw order). -/
abbrev Kernel (α : Type) := List α → PMF α

/-- The distribution of `m` successive draws after the prefix `pre`; the path is returned in draw order
(it does not contain `pre`). -/
noncomputable def seqDist {α : Type} (κ : Kernel α) : ℕ → List α → PMF (List α)
  | 0, _ => PMF.pure []
  | m + 1, pre => (κ pre).bind fun z => (seqDist κ m (pre ++ [z])).map (List.cons z)

/-- Real density of a sequential distribution with real kernel densities `k pre z`: the product of the
conditional densities along the path if it has length `m`, and `0` otherwise. -/
def seqDens {α : Type} (k : List α → α → ℝ) : ℕ → List α → List α → ℝ
  | 0, _, [] => 1
  | 0, _, _ :: _ => 0
  | _ + 1, _, [] => 0
  | m + 1, pre, z :: zs => k pre z * seqDens k m (pre ++ [z]) zs

/-- Real density of a `PMF` (`toReal` once, at the boundary). -/
noncomputable def dens {α : Type} (μ : PMF α) (a : α) : ℝ := (μ a).toReal

/-- A path `p` drawn after the prefix `pre` is supported by the prefix sets `S` if each draw lies
in the set attached to its own prefix. -/
def Supported {α : Type} (S : List α → Set α) (pre p : List α) : Prop :=
  ∀ i (hi : i < p.length), p[i] ∈ S (pre ++ p.take i)

/-! ## Basic facts (statements; trivial ones are proved) -/

theorem seqDens_succ_cons {α : Type} (k : List α → α → ℝ) (m : ℕ) (pre : List α) (z : α)
    (zs : List α) : seqDens k (m + 1) pre (z :: zs) = k pre z * seqDens k m (pre ++ [z]) zs := rfl

/-- The `ℝ≥0∞` form of the density lemma (no `toReal`). -/
theorem seqDist_apply {α : Type} (κ : Kernel α) (m : ℕ) (pre : List α) (z : α) (zs : List α) :
    seqDist κ (m + 1) pre (z :: zs) = κ pre z * seqDist κ m (pre ++ [z]) zs := by
  classical
  simp only [seqDist, PMF.bind_apply, PMF.map_apply, List.cons.injEq]
  rw [tsum_eq_single z]
  · congr 1
    rw [tsum_eq_single zs]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  · intro y hy
    simp [Ne.symm hy]

theorem seqDist_nil {α : Type} (κ : Kernel α) (m : ℕ) (pre : List α) :
    seqDist κ (m + 1) pre [] = 0 := by
  simp [seqDist, PMF.bind_apply, PMF.map_apply]

theorem seqDist_zero_apply {α : Type} (κ : Kernel α) (pre p : List α) :
    seqDist κ 0 pre p = if p = [] then 1 else 0 := by
  simp [seqDist, PMF.pure_apply]

/-- Density lemma: the `toReal` of the sequential distribution is the product of the conditional
densities. -/
theorem seqDist_toReal {α : Type} (κ : Kernel α) (m : ℕ) (pre p : List α) :
    dens (seqDist κ m pre) p = seqDens (fun h => dens (κ h)) m pre p := by
  induction m generalizing pre p with
  | zero =>
    cases p with
    | nil => simp [dens, seqDist_zero_apply, seqDens]
    | cons z zs => simp [dens, seqDist_zero_apply, seqDens]
  | succ m ih =>
    cases p with
    | nil => simp [dens, seqDist_nil, seqDens]
    | cons z zs =>
      rw [seqDens_succ_cons, ← ih]
      simp only [dens, seqDist_apply, ENNReal.toReal_mul]

/-- Paths of the sequential distribution have length `m`. -/
theorem seqDist_length {α : Type} (κ : Kernel α) (m : ℕ) (pre p : List α)
    (hp : p ∈ (seqDist κ m pre).support) : p.length = m := by
  induction m generalizing pre p with
  | zero =>
    rw [PMF.mem_support_iff, seqDist_zero_apply] at hp
    split_ifs at hp with h
    · simp [h]
    · exact absurd rfl hp
  | succ m ih =>
    cases p with
    | nil => exact absurd (seqDist_nil κ m pre) ((PMF.mem_support_iff _ _).1 hp)
    | cons z zs =>
      rw [PMF.mem_support_iff, seqDist_apply] at hp
      have h2 : seqDist κ m (pre ++ [z]) zs ≠ 0 := right_ne_zero_of_mul hp
      simp [ih (pre ++ [z]) zs ((PMF.mem_support_iff _ _).2 h2)]

/-- Paths of the sequential distribution are supported by the kernels' supports. -/
theorem seqDist_supported {α : Type} (κ : Kernel α) (m : ℕ) (pre p : List α)
    (hp : p ∈ (seqDist κ m pre).support) : Supported (fun h => (κ h).support) pre p := by
  induction m generalizing pre p with
  | zero =>
    rw [PMF.mem_support_iff, seqDist_zero_apply] at hp
    split_ifs at hp with h
    · subst h; intro i hi; simp at hi
    · exact absurd rfl hp
  | succ m ih =>
    cases p with
    | nil => exact absurd (seqDist_nil κ m pre) ((PMF.mem_support_iff _ _).1 hp)
    | cons z zs =>
      rw [PMF.mem_support_iff, seqDist_apply] at hp
      have h1 : κ pre z ≠ 0 := left_ne_zero_of_mul hp
      have h2 : seqDist κ m (pre ++ [z]) zs ≠ 0 := right_ne_zero_of_mul hp
      have IH := ih (pre ++ [z]) zs ((PMF.mem_support_iff _ _).2 h2)
      intro i hi
      cases i with
      | zero => simpa using h1
      | succ i =>
        have := IH i (by simpa using hi)
        simpa [List.take_succ_cons, List.append_assoc] using this

/-- Real kernel densities are nonnegative and the sequential density is a probability vector
when the kernels are (used to state the Rényi toolkit for real densities). -/
theorem seqDens_nonneg {α : Type} (k : List α → α → ℝ) (hk : ∀ h z, 0 ≤ k h z) (m : ℕ)
    (pre p : List α) : 0 ≤ seqDens k m pre p := by
  induction m generalizing pre p with
  | zero => cases p <;> simp [seqDens]
  | succ m ih =>
    cases p with
    | nil => simp [seqDens]
    | cons z zs => exact mul_nonneg (hk pre z) (ih _ _)

/-! ## The N-attempt transcript -/

/-- Kernel of one attempt in the transcript: the request rule `req` reads the earlier public
observations and returns the next target (`some tg`) or stops (`none`); a stopped experiment
outputs the common padding observation `pad`. -/
noncomputable def attemptKernel {T O : Type} (req : List O → Option T) (att : T → PMF O)
    (pad : O) : Kernel O :=
  fun hist => match req hist with
    | some tg => att tg
    | none => PMF.pure pad

/-- Distribution of the observed transcript of `N` attempts (retries included) with an adaptive request
rule; attempts are fresh given the target (`att tg`). -/
noncomputable def transcriptDist {T O : Type} (req : List O → Option T) (att : T → PMF O)
    (pad : O) (N : ℕ) : PMF (List O) :=
  seqDist (attemptKernel req att pad) N []

/-- The joint experiment: an environment `ω` (key and adversary coins) drawn from `μ`, then the
transcript distribution `tr ω`; the forgery event is a set of pairs `(ω, transcript)`. -/
noncomputable def experiment {Ω O : Type} (μ : PMF Ω) (tr : Ω → PMF (List O)) :
    PMF (Ω × List O) :=
  μ.bind fun ω => (tr ω).map (Prod.mk ω)

/-- Probability of an event under a `PMF`, as a real number. -/
noncomputable def prob {α : Type} (μ : PMF α) (E : Set α) : ℝ :=
  (μ.toOuterMeasure E).toReal

theorem attemptKernel_stop {T O : Type} (req : List O → Option T) (att : T → PMF O) (pad : O)
    (hist : List O) (h : req hist = none) : attemptKernel req att pad hist = PMF.pure pad := by
  simp [attemptKernel, h]

theorem attemptKernel_some {T O : Type} (req : List O → Option T) (att : T → PMF O) (pad : O)
    (hist : List O) (tg : T) (h : req hist = some tg) : attemptKernel req att pad hist = att tg := by
  simp [attemptKernel, h]

/-- Event probability in the joint experiment is the environment average of the conditional
event probabilities (real form). -/
theorem prob_experiment {Ω O : Type} (μ : PMF Ω) (tr : Ω → PMF (List O)) (E : Set (Ω × List O)) :
    prob (experiment μ tr) E = ∑' ω, dens μ ω * prob (tr ω) {t | (ω, t) ∈ E} := by
  unfold prob experiment dens
  rw [PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun ω => ?_
    rw [PMF.toOuterMeasure_map_apply, ENNReal.toReal_mul]
    rfl
  · intro ω
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [PMF.toOuterMeasure_apply]
        exact (ENNReal.tsum_le_tsum fun x =>
          Set.indicator_le_self' (fun _ _ => zero_le) x).trans (PMF.tsum_coe _).le))

end FalconQ64.Spec.PathDist
