/-
Classify the reconstruction step directly from a complete virtual traversal.
The active sampler and the extracted traversal are selected by the same
build profile. The proof uses no |z| bound and no assumption of walk
refinement. A false center-range check bypasses reconstruction.
-/
import FalconQ64.Refine.ReconstructionDomain
import FalconQ64.Refine.DirectOutput
import FalconQ64.Refine.ActiveSampler
import FalconQ64.Refine.ProfileCandidate
import FalconQ64.Math.FullTransferRegular

set_option autoImplicit false

namespace FalconQ64.Refine.ReconstructionStream

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.Output FalconQ64.Spec.PathDist
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap rangeFails)
open FalconQ64.Spec.WalkSampler (directStreamAttempt directDraw directStart directStreamRegular)
open FalconQ64.Spec.DirectSigner (directCodeTables resOf NoReconException)
open FalconQ64.Refine.DirectOutput
open FalconQ64.Refine.DirectOutput.Aux (iv)
open FalconQ64.Refine.ReconstructionDomain

def historyFits (n : ℕ) (cf ncf zs : List ℤ) : Prop :=
  fits (List.ofFn (histVec n zs).1) ncf ∧ fits (List.ofFn (histVec n zs).2) cf

def streamFits (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget) (tape : List ℕ) : Prop :=
  ∀ out zs s, drive (fxArith S t) t.n st.tg (directDraw (Storage.degreeOf t.logn) t.leaves)
      (directStart tape) = .ok out zs s →
    rangeFails (out.visits t.n) = false → historyFits t.n st.cf st.ncf zs

theorem historyFits_of_regular (n : ℕ) (cf ncf zs : List ℤ)
    (hc : cf.length = n) (hnc : ncf.length = n) (h : NoReconException n zs) :
    historyFits n cf ncf zs := by
  constructor
  · refine fits_of_bounds _ _ (by simp [hnc]) ?_
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    have := abs_lt.mp (h k).1
    omega
  · refine fits_of_bounds _ _ (by simp [hc]) ?_
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    have := abs_lt.mp (h k).2
    omega

theorem streamFits_of_regular (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget)
    (tape : List ℕ) (hc : st.cf.length = t.n) (hnc : st.ncf.length = t.n)
    (h : directStreamRegular S t st tape) : streamFits S t st tape :=
  fun out zs s hd _ => historyFits_of_regular _ _ _ _ hc hnc (h out zs s hd)

/-- The condition on the tape is necessary and sufficient after a
completed virtual walk. It is weaker than directStreamRegular. -/
theorem candidate_attempt_status
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : Spec.DirectSigner.KeyView key t)
    (hraw : FalconQ64.Refine.RawFG key t) {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (b : signing.AttemptBuffers) (smp : shake.Shake256Reader) (hb : BufOK t.n b)
    (htarget : Words 12289 (ivals b.target))
    (hc : (∀ x ∈ ivals b.cf, |x| ≤ 6144) ∧ ∀ x ∈ ivals b.ncf, |x| ≤ 6144)
    (tape : List ℕ) (hsrc : Spec.DirectSigner.streamDelivers smp tape) (salt : List ℕ)
    (o : CandidateOutcome) (rest : List ℕ)
    (hd : directStreamAttempt directCodeTables t ⟨salt, ivals b.target, ivals b.cf, ivals b.ncf⟩ tape =
      .done o rest) :
    let valid := streamFits directCodeTables t
        ⟨salt, ivals b.target, ivals b.cf, ivals b.ncf⟩ tape
    (valid → ∃ (r : Option Bool) (b' : signing.AttemptBuffers)
      (back : signing.AttemptBuffers → signing.AttemptBuffers) (sm' : shake.Shake256Reader),
      signing.sample_candidate key b smp = ok (r, b', back, sm') ∧
      codeOutcome t.logn salt r (ivals b'.z1) = o ∧ BufOK t.n b' ∧
      b'.salt = b.salt ∧ b'.target = b.target ∧ (∀ x, back x = x)) ∧
    (¬ valid → signing.sample_candidate key b smp = fail .integerOverflow) := by
  dsimp only
  have hin := hS.guarantee.in_range
  have hlog : 1 ≤ t.logn := by rcases hin.1 with h9 | h10 <;> omega
  have hn2 : t.n = 2 ^ (t.logn - 1 + 1) := by
    unfold Spec.Storage.ExpandedKey.n; congr 1; omega
  obtain ⟨hnl, hz0l, hz1l, htl, hcfl, hncfl, hscl, hbl⟩ := hb
  unfold directStreamAttempt at hd
  split at hd
  · rename_i out zs s hdr
    simp only [Spec.SignLoop.Attempt.done.injEq] at hd
    obtain ⟨ho, -⟩ := hd
    have hphase : streamFits directCodeTables t
        ⟨salt, ivals b.target, ivals b.cf, ivals b.ncf⟩ tape ↔
        (rangeFails (out.visits t.n) = false → historyFits t.n (ivals b.cf) (ivals b.ncf) zs) := by
      constructor
      · exact fun h => h out zs s hdr
      · intro h y ys u hdrive
        rw [hdr] at hdrive
        cases hdrive
        exact h
    have hw := (Math.Walk.virtual_walk_recurrence (fxArith directCodeTables t) (t.logn - 1) t.n hn2
      _ _ _ _ _ _ hdr).2
    have htg : (⟨salt, ivals b.target, ivals b.cf, ivals b.ncf⟩ : SignTarget).tg =
        ⟨resOf b.ncf, resOf b.cf⟩ := by
      rw [resOf_eq, resOf_eq]; rfl
    rw [htg] at hdr
    have hres : ∀ j, |resOf b.ncf j| ≤ 6144 ∧ |resOf b.cf j| ≤ 6144 := by
      intro j
      rw [resOf_eq, resOf_eq]
      constructor
      · show |(ivals b.ncf).getD j 0| ≤ 6144
        rw [List.getD_eq_getElem?_getD]
        rcases hj : (ivals b.ncf)[j]? with _ | x
        · simp
        · simpa using hc.2 x (List.mem_of_getElem? hj)
      · show |(ivals b.cf).getD j 0| ≤ 6144
        rw [List.getD_eq_getElem?_getD]
        rcases hj : (ivals b.cf)[j]? with _ | x
        · simp
        · simpa using hc.1 x (List.mem_of_getElem? hj)
    obtain ⟨w0, w1, buf', rng', hsp, -, hbl', hw0l, hw1l, hpt⟩ :=
      DirectWalkInst.direct_walk_refines_supported_holds key t hv hS b.ncf b.cf hncfl hcfl
        hres b.words hbl smp tape hsrc out zs s hdr
    have hvec : rangeFails (out.visits t.n) = false →
        w0.val.map (·.val) = List.ofFn (histVec t.n zs).1 ∧
          w1.val.map (·.val) = List.ofFn (histVec t.n zs).2 := fun hg =>
      histVec_of_pointwise t hin w0 w1 (hw0l.trans hncfl) (hw1l.trans hcfl) zs
        (fun i hi => (hpt i hi).trans (machineZ_good t.n out hg i _))
    have hpf : pairFits (if rangeFails (out.visits t.n) then none else some ())
        (iv w0.val) (iv w1.val) (iv b.cf.val) (iv b.ncf.val) ↔
        streamFits directCodeTables t ⟨salt, ivals b.target, ivals b.cf, ivals b.ncf⟩ tape := by
      rw [hphase]
      cases hg : rangeFails (out.visits t.n) with
      | true => simp [pairFits]
      | false =>
        obtain ⟨e0, e1⟩ := hvec hg
        change iv w0.val = _ at e0
        change iv w1.val = _ at e1
        rw [e0, e1]
        simp only [pairFits, Bool.false_eq_true, ↓reduceIte, true_implies]
        rfl
    obtain ⟨hok, hfail⟩ := sample_candidate_status key t hin hv hraw b smp
      ⟨htl, hcfl, hncfl, hz0l, hz1l, hscl⟩ htarget _ w0 w1 buf' rng' hsp
      ⟨hw0l.trans hncfl, hw1l.trans hcfl⟩ salt
    refine ⟨?_, fun h => hfail (mt hpf.mp h)⟩
    intro hs
    obtain ⟨⟨r, b', back, sm'⟩, hsc, _, hout, hb0, hb1, hbs, hbn, hbt, hbc, hbnc, hbw, hback⟩ :=
      exists_ok_of_spec (hok (hpf.mpr hs))
    change codeOutcome t.logn salt r (ivals b'.z1) =
      candidateOutcome t salt (ivals b.target) (ivals b.cf) (ivals b.ncf)
        ((if rangeFails (out.visits t.n) then none else some ()).map
          fun _ => (ivals w0, ivals w1)) at hout
    simp only at hb0 hb1 hbs hbn hbt hbc hbnc hbw hback
    have hcand : candidateMap directCodeTables t ⟨salt, ivals b.target, ivals b.cf, ivals b.ncf⟩ zs =
        candidateOutcome t salt (ivals b.target) (ivals b.cf) (ivals b.ncf)
          ((if rangeFails (out.visits t.n) then none else some ()).map
            fun _ => (ivals w0, ivals w1)) := by
      unfold candidateMap
      rw [hw]
      congr 1
      cases hg : rangeFails (out.visits t.n)
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, ivals, ivalsL, (hvec hg).1,
          (hvec hg).2]
      · simp
    refine ⟨r, b', back, sm', hsc, ?_, ⟨by rw [hbn]; exact hnl, hb0, hb1, by rw [hbt]; exact htl,
      hbc, hbnc, hbs, by rw [hbw, hbl', hbl]⟩,
      hbn, hbt, hback⟩
    rw [hout, ← hcand, ho]
  · cases hd
  · cases hd

open FalconQ64.Spec.WalkSampler (directStreamLen)
open FalconQ64.Math.GateEvents (signTargetOf cPoly)

/-- An arbitrary complete sampler tape, with no regularity assumption.
All target ranges here are derived from the hash coefficients. -/
theorem candidate_tape_status
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : Spec.DirectSigner.KeyView key t)
    (hraw : FalconQ64.Refine.RawFG key t) {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (b : signing.AttemptBuffers) (hb : BufOK t.n b) (salt : List ℕ) (c : Fin n → Fin 12289)
    (hst : (⟨salt, ivals b.target, ivals b.cf, ivals b.ncf⟩ : SignTarget) = signTargetOf t salt c)
    (smp : shake.Shake256Reader) (tape : List ℕ) (hsrc : Spec.DirectSigner.streamDelivers smp tape)
    (hlen : directStreamLen t.n ≤ tape.length) :
    let st := signTargetOf t salt c
    let valid := streamFits directCodeTables t st tape
    (valid → ∃ (r : Option Bool) (b' : signing.AttemptBuffers)
      (back : signing.AttemptBuffers → signing.AttemptBuffers) (sm' : shake.Shake256Reader),
      signing.sample_candidate key b smp = ok (r, b', back, sm') ∧
      codeOutcome t.logn salt r (ivals b'.z1) =
        ProfileCandidate.evalCandidate directCodeTables t st (tape.take (directStreamLen t.n)) ∧
      BufOK t.n b' ∧ b'.salt = b.salt ∧ b'.target = b.target ∧ (∀ x, back x = x)) ∧
    (¬ valid → signing.sample_candidate key b smp = fail .integerOverflow) := by
  obtain ⟨ht, hc, hnc⟩ := Math.GateEvents.signTargetOf_spec hS salt c
  rw [← hst] at ht hc hnc
  change ivals b.target = _ at ht
  change ivals b.cf = _ at hc
  change ivals b.ncf = _ at hnc
  have htarget : Words 12289 (ivals b.target) := by
    rw [ht]
    have hcanon := Math.FullReconstruction.targetWords_canonical hS.key.deg (cPoly c)
      (fun i => ⟨by simp [cPoly], by unfold cPoly; exact_mod_cast (c i).isLt⟩)
    intro x hx
    have := hcanon x hx
    omega
  have hs : (∀ x ∈ ivals b.cf, |x| ≤ 6144) ∧ ∀ x ∈ ivals b.ncf, |x| ≤ 6144 := by
    rw [hc, hnc]
    constructor <;> intro x hx <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    · rw [abs_le]
      unfold Math.GateEvents.a1Of cent
      split <;> omega
    · rw [abs_le]
      unfold Math.GateEvents.a0Of cent
      split <;> omega
  have hn : t.n = 512 ∨ t.n = 1024 := by
    rw [Math.CandidateDist.tn_eq hS]
    exact hS.key.deg
  have hd := ProfileCandidate.directStreamAttempt_eval directCodeTables t hn (signTargetOf t salt c)
    (tape.take (directStreamLen t.n)) (tape.drop (directStreamLen t.n))
    (by rw [List.length_take, Nat.min_eq_left hlen])
  rw [List.take_append_drop, ← hst] at hd
  rw [← hst]
  exact candidate_attempt_status key t hv hraw hS b smp hb htarget hs tape hsrc salt _ _ hd

end FalconQ64.Refine.ReconstructionStream
