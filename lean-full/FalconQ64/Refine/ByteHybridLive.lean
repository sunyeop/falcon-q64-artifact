/-
Intermediate hybrids require no termination or rejection-test hypotheses
beyond the calls already used by the independent-byte experiment.
-/
import FalconQ64.Refine.ByteHybridStop

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.FullRetry (rowDist)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

private theorem queryTapes_cons_iff (μ : PMF (List ℕ)) (q : ℕ)
    (row : ByteRow) (rows : List ByteRow) :
    row :: rows ∈ (queryTapes μ (q+1)).support ↔
      row ∈ (rowDist μ).support ∧ rows ∈ (queryTapes μ q).support := by
  rw [PMF.mem_support_iff, PMF.mem_support_iff, PMF.mem_support_iff]
  unfold queryTapes rowDist
  rw [seqDist_apply, Theorem5.k4_seqDist_const _ q ([] ++ [row]) [], mul_ne_zero_iff]

theorem byteChallengeRows_supported (hX : XofStreams p.X) (ω : Ω)
    (j q : ℕ) (obs : List Reply) (rows : List ByteRow)
    (hr : rows ∈ (queryTapes (tapes (p.experiment.key ω) 0) q).support) :
    p.byteChallengeRows p.labeledRow ω j obs rows ∈
      (queryTapes (tapes (p.experiment.key ω) 0) q).support := by
  induction j generalizing q obs rows with
  | zero =>
    have hl : rows.length = q := seqDist_length _ _ _ _ hr
    rw [byteChallengeRows_zero, hl]
    exact CheckedOutput.labelRows_supported _ p.X hX _ q _
  | succ j ih =>
    cases rows with
    | nil => simpa only [byteChallengeRows] using hr
    | cons row rows =>
      cases q with
      | zero =>
        have hl : (row :: rows).length = 0 := seqDist_length _ _ _ _ hr
        simp at hl
      | succ q =>
        rw [queryTapes_cons_iff] at hr
        rw [byteChallengeRows, queryTapes_cons_iff]
        exact ⟨hr.1, ih _ _ _ hr.2⟩

/-- Both endpoints of any one row comparison are supported by the
uniform experiment. This does not bound the ratios of probabilities. -/
theorem byteHybridLaw_support (hX : XofStreams p.X) (q j : ℕ) :
    (p.byteHybridLaw p.labeledRow q j).support ⊆ (p.experiment.environments q).support ∧
    (p.byteHybridLaw uniformRow q j).support ⊆ (p.experiment.environments q).support := by
  have hs (k : ℕ) : (p.byteHybridLaw p.labeledRow q k).support ⊆
      (p.experiment.environments q).support := by
    intro x hx
    rw [byteHybridLaw, PMF.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Experiment.environments, Spec.PathDist.experiment, PMF.support_bind] at hy ⊢
    obtain ⟨ω, hω, hy⟩ := Set.mem_iUnion₂.mp hy
    rw [PMF.support_map] at hy
    obtain ⟨rows, hr, rfl⟩ := hy
    refine Set.mem_iUnion₂.mpr ⟨ω, hω, ?_⟩
    rw [PMF.support_map]
    exact ⟨_, p.byteChallengeRows_supported hX ω k q [] rows hr, rfl⟩
  rw [← p.byteHybridLaw_step]
  exact ⟨hs _, hs _⟩

/-- A live challenge occurs at the appropriate reply count, with the
support witness needed by the public hash and test assumptions. -/
theorem byteChallenged_live (q j : ℕ) (x : Ω × List ByteRow)
    (hx : x ∈ (p.experiment.environments q).support)
    (hj : p.ByteChallenged x.1 j [] x.2) :
    ∃ obs, p.ByteLive q x.1 obs ∧ obs.length = j := by
  rw [Experiment.environments, Spec.PathDist.experiment, PMF.support_bind] at hx
  obtain ⟨ω, hω, hx⟩ := Set.mem_iUnion₂.mp hx
  rw [PMF.support_map] at hx
  obtain ⟨rows, hr, rfl⟩ := hx
  let μ := tapes (p.experiment.key ω) 0
  suffices ∀ k r obs rs, rs ∈ (queryTapes μ r).support → obs.length + r = q →
      Reach (tapedNext (p.byteReply ω) μ) (p.stop ω) obs →
      p.ByteChallenged ω k obs rs →
      ∃ ys, p.ByteLive q ω ys ∧ ys.length = obs.length + k by
    simpa only [List.length_nil, zero_add] using this j q [] rows hr (by simp) .start hj
  intro k
  induction k with
  | zero =>
    intro r obs rs hs hl live h
    cases rs with
    | nil => simp [ByteChallenged] at h
    | cons row rs =>
      have hl' : (row :: rs).length = r := seqDist_length _ _ _ _ hs
      rw [List.length_cons] at hl'
      rw [ByteChallenged] at h
      exact ⟨obs, ⟨hω, by omega, h, Or.inr live⟩, rfl⟩
  | succ k ih =>
    intro r obs rs hs hl live h
    cases rs with
    | nil => simp [ByteChallenged] at h
    | cons row rs =>
      rw [ByteChallenged] at h
      obtain ⟨hc, y, hy, h⟩ := h
      have hl' : (row :: rs).length = r := seqDist_length _ _ _ _ hs
      rw [List.length_cons] at hl'
      subst r
      rw [queryTapes_cons_iff] at hs
      obtain ⟨ys, hy', hlen⟩ := ih _ _ _ hs.2 (by simp; omega)
        (live.step hc ⟨row, hs.1, hy⟩) h
      exact ⟨ys, hy', by simp at hlen; omega⟩

/-- A budget q may be padded past a known upper limit m on live calls.
Only indices strictly below m require a source comparison. -/
theorem byteAdvantage_le_live_mul (q m : ℕ) (hm : m ≤ q)
    (E : Set (Option (Ω × List Reply)))
    (hs : ∀ ω obs, p.ByteLive q ω obs → obs.length < m)
    (ε : ℝ) (he : ∀ j < m, p.byteSingleAdvantage q j E ≤ ε) :
    p.byteAdvantage q E ≤ (m : ℝ) * ε := by
  refine p.byteAdvantage_le_prefix_mul q m hm E ?_ ε he
  intro x hx j hj _ hc
  obtain ⟨obs, hl, hlen⟩ := p.byteChallenged_live q j x hx hc
  exact (not_lt_of_ge hj) (hlen ▸ hs x.1 obs hl)

end FalconQ64.Refine.FullRust.Public
