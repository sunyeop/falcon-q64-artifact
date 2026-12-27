/-
Independent inputs in the full-paper implementation appendix. At every
physical draw the current 80-bit input remains uniform after observing
the entire prefix and the center computed from that prefix. The joint
law below includes histories of probability zero without division.
-/
import FalconQ64.Math.IndependentCandidate

set_option autoImplicit false

namespace FalconQ64.Math.IndependentCandidate

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.IndependentSigner (directStreamLen)
open FalconQ64.Spec.DirectGroup (uniformPMF)
open FalconQ64.Math.CandidateDist (fxCenter)
open FalconQ64.Math.DirectBlockDist (uniformPMF_apply uniformPMF_resample)
open FalconQ64.Math.DirectTransfer (bind_congr_support)
open scoped ENNReal

variable (S : Tables) (t : Storage.ExpandedKey) (tg : Target)

/-- Replay a prefix from the input vector. Only the first `j` coordinates
are inspected, including when the candidate straddles several refills. -/
noncomputable def history80 (x : Fin (2 * t.n) → Fin (2 ^ 80)) : ℕ → List ℤ
  | 0 => []
  | j + 1 =>
    let pre := history80 x j
    if hj : j < 2 * t.n then
      let c := fxCenter S t tg pre
      let w := t.leaves.getD (stepSlot t.n j) 0
      pre ++ [c / 2 ^ 64 + drawInput (Storage.degreeOf t.logn) (w, (c % 2 ^ 64).toNat)
        (pack80.symm (x ⟨j, hj⟩))]
    else pre

/-- The replay prefix agrees pointwise with the path of the driven walk. -/
theorem history80_on_tape (hn : t.n = 512 ∨ t.n = 1024) (u : List ℕ)
    (hu : u.length = directStreamLen t.n) (j : ℕ) (hj : j ≤ 2 * t.n) :
    history80 S t tg (linearTape80 (2 * t.n) u) j = (candPath S t tg u).take j := by
  obtain ⟨hzl, hz⟩ := (drive_input_trace S t hn tg u [] hu).2
  induction j with
  | zero => simp [history80]
  | succ j ih =>
    have h : j < 2 * t.n := hj
    rw [DirectCandidate.take_succ_getD _ _ (by rw [hzl]; exact h)]
    have e := hz ⟨j, h⟩
    dsimp only at e
    rw [e]
    simp only [history80, dite_eq_left h, ih h.le]

/-- Changing an input cannot affect any earlier output. -/
theorem history80_update (x : Fin (2 * t.n) → Fin (2 ^ 80)) (i : Fin (2 * t.n))
    (a : Fin (2 ^ 80)) (j : ℕ) (hj : j ≤ i.val) :
    history80 S t tg (Function.update x i a) j = history80 S t tg x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : j < 2 * t.n := lt_trans (show j < i.val from hj) i.isLt
    have hne : (⟨j, h⟩ : Fin (2 * t.n)) ≠ i := by
      intro heq
      have he : j = i.val := congrArg Fin.val heq
      omega
    simp only [history80, dite_eq_left h, Function.update_of_ne hne, ih (by omega)]

/-- A coordinate of a uniform array is independent of any observation
unchanged under replacement of that coordinate. -/
theorem coordinate_independent {α β : Type} [Fintype α] [Nonempty α] {N : ℕ} (i : Fin N)
    (f : (Fin N → α) → β) (hf : ∀ x a, f (Function.update x i a) = f x) :
    (uniformPMF (Fin N → α)).map (fun x => (f x, x i)) =
      ((uniformPMF (Fin N → α)).map f).bind fun y => (uniformPMF α).map (Prod.mk y) := by
  have hres := uniformPMF_resample (α := Fin N → α) (γ := α)
    (fun x a => Function.update x i a) (fun x => x i)
    (by intro x a; simp) (by intro x a; simp)
  conv_lhs => rw [← hres]
  rw [PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  rw [PMF.map_comp]
  refine congrArg (fun g => (uniformPMF α).map g) (funext fun a => ?_)
  simp only [Function.comp_apply, hf, Function.update_self]

private theorem map_on_support {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine bind_congr_support _ _ _ fun x hx => ?_
  simp only [Function.comp_apply, h x hx]

/-- The current input is fresh after any observation of the earlier
outputs. In particular the observation may include the center and slot. -/
theorem prior_observation_input {β : Type} (hn : t.n = 512 ∨ t.n = 1024)
    (i : Fin (2 * t.n)) (obs : List ℤ → β) :
    (streamDist (directStreamLen t.n)).map
        (fun u => (obs ((candPath S t tg u).take i), linearTape80 (2 * t.n) u i)) =
      ((streamDist (directStreamLen t.n)).map (fun u => obs ((candPath S t tg u).take i))).bind
        fun y => (uniformPMF (Fin (2 ^ 80))).map (Prod.mk y) := by
  let p := streamDist (directStreamLen t.n)
  let x := linearTape80 (2 * t.n)
  let f : (Fin (2 * t.n) → Fin (2 ^ 80)) → β := fun d => obs (history80 S t tg d i)
  have hu : p.map x = uniformPMF (Fin (2 * t.n) → Fin (2 ^ 80)) :=
    linearTape80_uniform (B := candBlocks t.n) (by
      rcases hn with h | h <;> rw [h] <;> rfl)
  have hf : ∀ d a, f (Function.update d i a) = f d := fun d a =>
    congrArg obs (history80_update S t tg d i a i le_rfl)
  have e : ∀ u ∈ p.support, f (x u) = obs ((candPath S t tg u).take i) :=
    fun u hs => congrArg obs (history80_on_tape S t tg hn u
      (StreamWalk.streamDist_support_length _ _ hs).1 i i.isLt.le)
  have h := coordinate_independent i f hf
  rw [← hu, PMF.map_comp, PMF.map_comp] at h
  rw [map_on_support p (f ∘ x) (fun u => obs ((candPath S t tg u).take i)) e] at h
  refine Eq.trans ?_ h
  refine map_on_support p _ _ fun u hs => ?_
  exact Prod.ext (e u hs).symm rfl

/-- The full ordered history and the resulting fixed-point center. -/
noncomputable def prior80 (i : Fin (2 * t.n)) (u : List ℕ) : List ℤ × ℤ :=
  let zs := (candPath S t tg u).take i
  (zs, fxCenter S t tg zs)

private theorem uniform_pair_apply {β : Type} {k : ℕ} (p : PMF β) (y : β) (a : Fin (2 ^ k)) :
    (p.bind fun z => (uniformPMF (Fin (2 ^ k))).map (Prod.mk z)) (y, a) =
      p y * ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  classical
  rw [PMF.bind_apply, tsum_eq_single y, PMF.map_apply, tsum_eq_single a]
  · simp [uniformPMF_apply]
  · intro b hb
    simp [Ne.symm hb]
  · intro z hz
    rw [PMF.map_apply]
    have h : ∀ b, (y, a) ≠ (z, b) := fun _ he => hz (Prod.mk.inj he).1.symm
    simp [h]

/-- Joint mass form of conditional uniformity. A history of mass zero
contributes zero on both sides. -/
theorem input_with_prior_mass (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n))
    (y : List ℤ × ℤ) (a : Fin (2 ^ 80)) :
    (streamDist (directStreamLen t.n)).map
        (fun u => (prior80 S t tg i u, linearTape80 (2 * t.n) u i)) (y, a) =
      (streamDist (directStreamLen t.n)).map (prior80 S t tg i) y *
        ((2 : ℝ≥0∞) ^ 80)⁻¹ := by
  classical
  have h := prior_observation_input S t tg hn i (fun zs => (zs, fxCenter S t tg zs))
  change (streamDist (directStreamLen t.n)).map
      (fun u => (prior80 S t tg i u, linearTape80 (2 * t.n) u i)) =
    ((streamDist (directStreamLen t.n)).map (prior80 S t tg i)).bind
      (fun z => (uniformPMF (Fin (2 ^ 80))).map (Prod.mk z)) at h
  rw [h, uniform_pair_apply]

/-- Conditioning on any positive-mass pair of earlier outputs and the
computed center gives exactly a uniform 80-bit input. -/
theorem input_given_history (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n))
    (y : List ℤ × ℤ) (hy : (streamDist (directStreamLen t.n)).map (prior80 S t tg i) y ≠ 0)
    (a : Fin (2 ^ 80)) :
    (streamDist (directStreamLen t.n)).map
        (fun u => (prior80 S t tg i u, linearTape80 (2 * t.n) u i)) (y, a) /
      (streamDist (directStreamLen t.n)).map (prior80 S t tg i) y =
        ((2 : ℝ≥0∞) ^ 80)⁻¹ := by
  rw [input_with_prior_mass S t tg hn i y a, mul_comm, div_eq_mul_inv, mul_assoc,
    ENNReal.mul_inv_cancel hy (PMF.apply_ne_top _ _), mul_one]

/-- Splitting the current independent input after observing the high
bits still leaves the low word uniform. -/
private theorem split_packed_input {α β : Type} (p : PMF α) (f : α → β)
    (x : α → Fin (2 ^ 80))
    (h : p.map (fun u => (f u, x u)) =
      (p.map f).bind fun y => (uniformPMF (Fin (2 ^ 80))).map (Prod.mk y)) :
    p.map (fun u => ((f u, (pack80.symm (x u)).1), (pack80.symm (x u)).2)) =
      (p.map (fun u => (f u, (pack80.symm (x u)).1))).bind
        fun y => (uniformPMF (Fin (2 ^ 64))).map (Prod.mk y) := by
  let q := (p.map f).bind fun y => (uniformPMF (Fin (2 ^ 16))).map (Prod.mk y)
  have hp : p.map (fun u => (f u, (pack80.symm (x u)).1)) = q := by
    let g : β × Fin (2 ^ 80) → β × Fin (2 ^ 16) := fun v => (v.1, (pack80.symm v.2).1)
    change p.map (g ∘ fun u => (f u, x u)) = _
    rw [← PMF.map_comp, h, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    rw [PMF.map_comp]
    change (uniformPMF (Fin (2 ^ 80))).map ((Prod.mk y ∘ Prod.fst) ∘ pack80.symm) = _
    rw [← PMF.map_comp, DirectBlockDist.uniformPMF_map_equiv,
      ← PMF.map_comp, DirectBlockDist.uniformPMF_map_fst]
  rw [hp]
  let g : β × Fin (2 ^ 80) → (β × Fin (2 ^ 16)) × Fin (2 ^ 64) :=
    fun v => ((v.1, (pack80.symm v.2).1), (pack80.symm v.2).2)
  change p.map (g ∘ fun u => (f u, x u)) = _
  unfold q
  rw [← PMF.map_comp, h, PMF.map_bind, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  rw [PMF.map_comp]
  let split : Input80 → (β × Fin (2 ^ 16)) × Fin (2 ^ 64) := fun z => ((y, z.1), z.2)
  change (uniformPMF (Fin (2 ^ 80))).map (split ∘ pack80.symm) = _
  rw [← PMF.map_comp, DirectBlockDist.uniformPMF_map_equiv, DirectBlockDist.uniformPMF_prod,
    PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [PMF.map_comp]
  rfl

/-- High and low parts of the input array at a physical position. -/
def parts80 {N : ℕ} (i : Fin N) (u : List ℕ) : Input80 :=
  pack80.symm (linearTape80 N u i)

theorem parts80_on_tape {N : ℕ} (i : Fin N) (u : List ℕ) :
    (parts80 i u).1.val = Storage.leValue
      ((List.range 2).map fun j => u.getD (highStart i + j) 0 % 256) ∧
    (parts80 i u).2.val = Storage.leValue
      ((List.range 8).map fun j => u.getD (lowStart i + j) 0 % 256) := by
  rw [parts80, linearTape80, Equiv.symm_apply_apply]
  exact ⟨prefix_on_tape u i, lowWord_on_tape u i⟩

/-- Include the high 16 bits currently used to select the cell. -/
noncomputable def priorPrefix80 (i : Fin (2 * t.n)) (u : List ℕ) : (List ℤ × ℤ) × Fin (2 ^ 16) :=
  (prior80 S t tg i u, (parts80 i u).1)

/-- A boundary decision given its cell and all previous outputs sees a
fresh 64-bit low word from the same physical position. -/
theorem low_given_prefix (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n))
    (y : (List ℤ × ℤ) × Fin (2 ^ 16))
    (hy : (streamDist (directStreamLen t.n)).map (priorPrefix80 S t tg i) y ≠ 0)
    (a : Fin (2 ^ 64)) :
    (streamDist (directStreamLen t.n)).map
        (fun u => (priorPrefix80 S t tg i u, (parts80 i u).2)) (y, a) /
      (streamDist (directStreamLen t.n)).map (priorPrefix80 S t tg i) y =
        ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
  let p := streamDist (directStreamLen t.n)
  have h : p.map (fun u => (priorPrefix80 S t tg i u, (parts80 i u).2)) =
      (p.map (priorPrefix80 S t tg i)).bind
        fun z => (uniformPMF (Fin (2 ^ 64))).map (Prod.mk z) :=
    split_packed_input p (prior80 S t tg i) (fun u => linearTape80 (2 * t.n) u i)
      (prior_observation_input S t tg hn i (fun zs => (zs, fxCenter S t tg zs)))
  rw [h, uniform_pair_apply, mul_comm, div_eq_mul_inv, mul_assoc,
    ENNReal.mul_inv_cancel hy (PMF.apply_ne_top _ _), mul_one]

/-- The distribution of the next step, before and after advancing one
position. This is the centered integer kernel of the manuscript at the
actual prefix, with all previous blocks retained. -/
theorem prefix_step (hn : t.n = 512 ∨ t.n = 1024) (j : ℕ) (hj : j < 2 * t.n) :
    (streamDist (directStreamLen t.n)).map (fun u => (candPath S t tg u).take (j + 1)) =
      ((streamDist (directStreamLen t.n)).map (fun u => (candPath S t tg u).take j)).bind
        fun pre => (IndependentSigner.directQKernel S t tg pre).map (fun z => pre ++ [z]) := by
  let i : Fin (2 * t.n) := ⟨j, hj⟩
  let next : List ℤ × Fin (2 ^ 80) → List ℤ := fun p =>
    let c := fxCenter S t tg p.1
    let w := t.leaves.getD (stepSlot t.n p.1.length) 0
    p.1 ++ [c / 2 ^ 64 + drawInput (Storage.degreeOf t.logn) (w, (c % 2 ^ 64).toNat)
      (pack80.symm p.2)]
  let p := streamDist (directStreamLen t.n)
  let pre : List ℕ → List ℤ := fun u => (candPath S t tg u).take j
  let q : List ℕ → List ℤ × Fin (2 ^ 80) := fun u => (pre u, linearTape80 (2 * t.n) u i)
  have hq : p.map q = (p.map pre).bind (fun y => (uniformPMF (Fin (2 ^ 80))).map (Prod.mk y)) :=
    prior_observation_input S t tg hn i id
  have hs : p.map (fun u => (candPath S t tg u).take (j + 1)) = p.map (next ∘ q) := by
    refine map_on_support p _ _ fun u hu => ?_
    obtain ⟨hzl, hz⟩ := (drive_input_trace S t hn tg u []
      (StreamWalk.streamDist_support_length _ _ hu).1).2
    have hpre : (pre u).length = j := by
      simp only [pre, List.length_take, hzl, min_eq_left hj.le]
    rw [DirectCandidate.take_succ_getD _ _ (by rw [hzl]; exact hj)]
    have e := hz i
    dsimp only [i] at e
    rw [e]
    simp only [Function.comp_apply, q, next, hpre]
    rfl
  rw [hs, ← PMF.map_comp, hq, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun zs => ?_)
  rw [PMF.map_comp]
  unfold IndependentSigner.directQKernel K
  dsimp only
  rw [← DirectBlockDist.uniformPMF_map_equiv pack80.symm, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

/-- The prefix law follows already from the array layout and the degree.
No preparation, admission or approximation hypothesis is used here. -/
theorem prefix_dist_of_degree (hn : t.n = 512 ∨ t.n = 1024) (j : ℕ) (hj : j ≤ 2 * t.n) :
    (streamDist (directStreamLen t.n)).map (fun u => (candPath S t tg u).take j) =
      PathDist.seqDist (IndependentSigner.directQKernel S t tg) j [] := by
  induction j with
  | zero =>
    simp only [List.take_zero, PathDist.seqDist]
    exact PMF.map_const _ _
  | succ j ih =>
    rw [prefix_step S t tg hn j hj, ih (by omega), DirectTransfer.seqDist_add _ 1 j]
    refine congrArg (PMF.bind _) (funext fun zs => ?_)
    simp only [List.nil_append, PathDist.seqDist, PMF.pure_map, PMF.map_bind]
    rw [← PMF.bind_pure_comp]
    rfl

/-- A second derivation of the independent candidate law by conditioning
on individual inputs. It uses only the two supported degrees and avoids
any appeal to block-level output laws. -/
theorem candPath_dist_of_degree (hn : t.n = 512 ∨ t.n = 1024) :
    (streamDist (directStreamLen t.n)).map (candPath S t tg) = IndependentSigner.distQd S t tg := by
  refine Eq.trans ?_ (prefix_dist_of_degree S t tg hn (2 * t.n) le_rfl)
  refine map_on_support _ _ _ fun u hu => ?_
  have hz := (drive_input_trace S t hn tg u []
    (StreamWalk.streamDist_support_length _ _ hu).1).2.1
  exact (List.take_of_length_le hz.le).symm

/-- Observe the integer path, count and residual byte stream of the
operational walk. On `.stop` or `.stuck` there is no successful observation. -/
def driveRead (u : List ℕ) : Option (List ℤ × ℕ × List ℕ) :=
  match drive (fxArith S t) t.n tg (IndependentSigner.directDraw (Storage.degreeOf t.logn) t.leaves)
      (IndependentSigner.directStart u) with
  | .ok _ zs s => some (zs, s.count, s.stream)
  | _ => none

/-- The actual driven traversal yields the specified integer law and an
independent suffix, with count exactly `2*n` and zero probability of `none`. -/
theorem driveRead_dist (hn : t.n = 512 ∨ t.n = 1024) (m : ℕ) :
    (streamDist (directStreamLen t.n + m)).map (driveRead S t tg) =
      (IndependentSigner.distQd S t tg).bind fun zs =>
        (streamDist m).map fun rest => some (zs, 2 * t.n, rest) := by
  rw [DirectCandidate.streamDist_add, PMF.map_bind, ← candPath_dist_of_degree S t tg hn, PMF.bind_map]
  refine bind_congr_support _ _ _ fun u hu => ?_
  rw [PMF.map_comp]
  refine congrArg (fun f => (streamDist m).map f) (funext fun rest => ?_)
  obtain ⟨out, s, hd, hs, hc⟩ := (drive_input_trace S t hn tg u rest
    (StreamWalk.streamDist_support_length _ _ hu).1).1
  simp only [Function.comp_apply, driveRead, hd, hs, hc]

open FalconQ64.Spec.IndependentSigner (directStreamAttempt attQd directAttemptTranscript)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.DirectSigner (AttemptCtx saltLen saltAtt)

/-- Exact candidate outcome and residual law for the independent sampler.
The distribution equality is unconditional on the expansion or center bounds. -/
theorem directStreamAttempt_splits_of_degree (hn : t.n = 512 ∨ t.n = 1024)
    (st : SignTarget) (m : ℕ) :
    (streamDist (directStreamLen t.n + m)).map (directStreamAttempt S t st) =
      (attQd S t st).bind fun o => (streamDist m).map (SignLoop.Attempt.done o) := by
  refine CandidateStream.splits (directStreamLen t.n) (directStreamAttempt S t) (attQd S t)
    (evalCandidate S t) (directStreamAttempt_eval S t hn) ?_ st m
  intro target
  unfold attQd
  rw [← candPath_dist_of_degree S t target.tg hn, PMF.map_comp]
  rfl

/-- One independent pseudorandom stream per attempt. `N` counts attempt
slots. Stopped transcripts are padded and a missing target records a retry. -/
theorem transcript_clause2_of_degree (hn : t.n = 512 ∨ t.n = 1024)
    (req : List CandidateOutcome → Option AttemptCtx) (N r : ℕ) :
    (Theorem5.callStreams N (saltLen + directStreamLen t.n + r)).map
        (fun tps => directAttemptTranscript S t req .retry (some .retry) N [] tps) =
      (PathDist.transcriptDist req (saltAtt (attQd S t)) .retry N).map some :=
  CandidateStream.attempt_dist (directStreamLen t.n) (directStreamAttempt S t) (attQd S t)
    req .retry r (directAttemptTranscript S t req .retry (some .retry)) (fun _ _ => rfl)
    (dat_none S t req .retry)
    (fun n hist ctx z rest hr hz => dat_some S t req .retry n hist ctx z rest r hr hn hz)
    (fun ctx => CandidateStream.attemptOut_dist (directStreamLen t.n) (directStreamAttempt S t)
      (attQd S t) (directStreamAttempt_splits_of_degree S t hn) ctx r)
    N [] N le_rfl

end FalconQ64.Math.IndependentCandidate
