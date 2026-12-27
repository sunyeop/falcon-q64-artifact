/-
Checked return domain of the extracted attempt on the active profile.
A completed virtual sampler may have an exceptional coordinate. Exactly
one tape test, independent of the retained buffers, then decides whether
the translated caller returns the word-level outcome or encounters the
checked subtraction in reconstruction.
-/
import FalconQ64.Refine.ReconstructionStream
import FalconQ64.Refine.FullRustReturn

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.Output FalconQ64.Spec.SignLoop
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.WalkSampler (directStreamAttempt directStreamLen)
open FalconQ64.Spec.DirectSigner (XofStreams directCodeTables attemptTarget saltLen signTargetAt
  ClearOk streamDelivers streamDelivers_read)
open FalconQ64.Math
open FalconQ64.Refine.DirectOutput
open FalconQ64.Refine.ReconstructionStream (candidate_attempt_status streamFits)
open RustForgery (PreparedKey attemptTargetUnbounded)

/-- No regularity premise on the direct traversal. The same input tape
decides between the two branches for every well-sized input buffer. -/
theorem sample_attempt_with_stream_status
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : Spec.DirectSigner.ClearOk)
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : Spec.DirectSigner.KeyView key t)
    (hraw : FalconQ64.Refine.RawFG key t) {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (mu : Std.Array Std.U8 64#usize) (I : SignInput)
    (hmu : Spec.DirectSigner.bytesOf mu.val = I.mu X)
    (b : signing.AttemptBuffers) (hb : BufOK t.n b) (K : ℕ) (z : List ℕ)
    (source : Result (shake.Shake256Reader × Slice Std.U8))
    (sampler : shake.Shake256Reader) (salt : Slice Std.U8)
    (hsource : source = ok (sampler, salt)) (hn1l : salt.length = 40)
    (hsalt : Spec.DirectSigner.bytesOf salt.val = z.take saltLen)
    (hsamp : Spec.DirectSigner.streamDelivers sampler (z.drop saltLen)) (st : SignTarget)
    (hst : attemptTarget X t K I (z.take saltLen) = some st)
    (o : CandidateOutcome) (rest : List ℕ)
    (hd : directStreamAttempt directCodeTables t st (z.drop saltLen) = .done o rest) :
    let valid := streamFits directCodeTables t st (z.drop saltLen)
    (valid → ∃ (r : Option Bool) (b' : signing.AttemptBuffers)
      (back : signing.AttemptBuffers → signing.AttemptBuffers),
      sampleAttemptWithStream key mu b source = ok (r, b', back) ∧
      Spec.DirectSigner.bytesOf b'.salt.val = st.salt ∧
      codeOutcome t.logn st.salt r (ivals b'.z1) = o ∧ BufOK t.n b' ∧ (∀ x, back x = x)) ∧
    (¬ valid → sampleAttemptWithStream key mu b source = fail .integerOverflow) := by
  dsimp only
  have hin := hS.guarantee.in_range
  have hnr := inRange_n t hin
  obtain ⟨_, hz0l, hz1l, htl, hcfl, hncfl, hscl, hbl⟩ := hb
  unfold attemptTarget at hst
  rcases hc : hashToPoint t.n K (X ((z.take saltLen) ++ I.mu X)) with _ | c
  · rw [hc] at hst; cases hst
  rw [hc] at hst
  simp only [Option.map_some, Option.some.injEq] at hst
  subst hst
  have hcr := Spec.SignLoop.hashToPoint_range _ _ _ _ hc
  have hsmall := signCenters_small t hin c hcr.1 hcr.2
  generalize he : sampleAttemptWithStream key mu b source = runResult
  unfold sampleAttemptWithStream at he
  rw [hsource, bind_ok] at he
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index,
    bind_ok, lift] at he
  obtain ⟨sr, hsr0, hsr⟩ := exists_ok_of_spec
    (xof_spec X hX (Array.make 2#usize [salt, mu.to_slice]).to_slice)
  change Aeneas.Std.bind (signing.xof (Array.make 2#usize [salt, mu.to_slice]).to_slice) _
    = runResult at he
  rw [hsr0, bind_ok] at he
  have e3 : ((Array.make 2#usize [salt, mu.to_slice]).to_slice.val.flatMap
      fun p => Spec.DirectSigner.bytesOf p.val) = (z.take saltLen) ++ I.mu X := by
    simp only [Array.val_to_slice, Array.make_val, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hsalt, hmu]
  rw [e3] at hsr
  obtain ⟨s4, h4, h4l, h4v⟩ := FalconQ64.Refine.StreamAux.hash_to_point_spec sr _ hsr b.target K c
    (by rw [htl]; exact hc)
  rw [h4, bind_ok] at he
  obtain ⟨d1, d2, h1, h2, hd2, hW2, hl2⟩ := sign_target_spec c
    (by rw [hcr.1]; exact hnr) hcr.2 s4 (by show ivalsL s4.val = _; exact h4v)
  rw [h1, bind_ok, h2, bind_ok] at he
  have hcrl : d2.length = t.n := by rw [hl2, hcr.1]
  obtain ⟨hrf, hrF⟩ := id hraw
  have hfl : t.f.length = t.n := hin.2.2.1
  have hFl : t.bigF.length = t.n := hin.2.2.2.1
  have hfbl : (FalconQ64.Refine.bytesOf key.f.val).length = t.n := by
    rw [← hfl, ← hrf, List.length_map]
  have hFbl : (FalconQ64.Refine.bytesOf key.big_f.val).length = t.n := by
    rw [← hFl, ← hrF, List.length_map]
  have hkf : ((FalconQ64.Refine.bytesOf key.f.val).take d2.length).map (Storage.signExtend 8) = t.f := by
    rw [hcrl, List.take_of_length_le (le_of_eq hfbl), hrf]
  have hkF : ((FalconQ64.Refine.bytesOf key.big_f.val).take d2.length).map (Storage.signExtend 8) =
      t.bigF := by
    rw [hcrl, List.take_of_length_le (le_of_eq hFbl), hrF]
  have hfl' : d2.length ≤ key.f.length := by
    rw [hcrl]; simp only [FalconQ64.Refine.bytesOf, List.length_map] at hfbl; simp only [Slice.length]; omega
  have hFl' : d2.length ≤ key.big_f.length := by
    rw [hcrl]; simp only [FalconQ64.Refine.bytesOf, List.length_map] at hFbl; simp only [Slice.length]; omega
  obtain ⟨ncf, hncf, hncfv, hncfl0⟩ := signing_centers_refines d2 key.big_f true t.bigF
    (by rw [hcrl]; exact hnr) hFl' hkF hW2 b.ncf (by rw [hncfl, hcrl])
  obtain ⟨cf1, hcf1, hcf1v, hcf1l0⟩ := signing_centers_refines d2 key.f false t.f
    (by rw [hcrl]; exact hnr) hfl' hkf hW2 b.cf (by rw [hcfl, hcrl])
  simp only [↓reduceIte, Bool.false_eq_true] at hncfv hcf1v
  rw [hncf, bind_ok, hcf1, bind_ok] at he
  have hcfe : ivals cf1 = (signCenters t c).1 := by
    show ivalsL cf1.val = _; rw [hcf1v, hd2]; rfl
  have hncfe : ivals ncf = (signCenters t c).2 := by
    show ivalsL ncf.val = _; rw [hncfv, hd2]; rfl
  have hst0 : signTargetAt t ((z.take saltLen)) c =
      ⟨(z.take saltLen), ivals d2, ivals cf1, ivals ncf⟩ := by
    rw [hd2, hcfe, hncfe]; rfl
  rw [hst0] at hd ⊢
  set b2 : signing.AttemptBuffers := { b with salt := salt, target := d2, cf := cf1, ncf := ncf }
    with hb2
  have hb2ok : BufOK t.n b2 := ⟨hn1l, hz0l, hz1l, hcrl,
    by simp only [Slice.length] at hcf1l0 ⊢; rw [hcf1l0]; exact hcrl,
    by simp only [Slice.length] at hncfl0 ⊢; rw [hncfl0]; exact hcrl, hscl, hbl⟩
  obtain ⟨hok, hf⟩ := candidate_attempt_status key t hv hraw hS b2 sampler hb2ok hW2
    ⟨by rw [hcfe]; exact hsmall.1, by rw [hncfe]; exact hsmall.2⟩
    _ hsamp (z.take saltLen) o rest hd
  rw [← he]
  constructor
  · intro h
    obtain ⟨r, b', back, sm', hsc, hout, hb'ok, hbn, _, hback⟩ := hok h
    obtain ⟨_, hclear'⟩ := hclear sm'
    refine ⟨r, b', back, ?_, ?_, hout, hb'ok, hback⟩
    · rw [hsc, bind_ok]
      change Aeneas.Std.bind (shake.Shake256Reader.clear sm') _ = _
      rw [hclear', bind_ok]
    · rw [hbn]
      exact hsalt
  · intro h
    rw [hf h, bind_fail]

/-- A successful return preserves all buffer lengths and the identity
of the borrow-back, including on histories outside the regular event. -/
theorem sample_attempt_with_stream_bufOK
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : Spec.DirectSigner.ClearOk)
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : Spec.DirectSigner.KeyView key t)
    (hraw : FalconQ64.Refine.RawFG key t) {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (mu : Std.Array Std.U8 64#usize) (I : SignInput)
    (hmu : Spec.DirectSigner.bytesOf mu.val = I.mu X)
    (b : signing.AttemptBuffers) (hb : BufOK t.n b) (K : ℕ) (z : List ℕ)
    (source : Result (shake.Shake256Reader × Slice Std.U8))
    (sampler : shake.Shake256Reader) (salt : Slice Std.U8)
    (hsource : source = ok (sampler, salt)) (hn1l : salt.length = 40)
    (hsalt : Spec.DirectSigner.bytesOf salt.val = z.take saltLen)
    (hsamp : Spec.DirectSigner.streamDelivers sampler (z.drop saltLen)) (st : SignTarget)
    (hst : attemptTarget X t K I (z.take saltLen) = some st)
    (o : CandidateOutcome) (rest : List ℕ)
    (hd : directStreamAttempt directCodeTables t st (z.drop saltLen) = .done o rest)
    (r : Option Bool) (b' : signing.AttemptBuffers) (back : signing.AttemptBuffers → signing.AttemptBuffers)
    (hret : sampleAttemptWithStream key mu b source = ok (r, b', back)) :
    BufOK t.n b' ∧ ∀ x, back x = x := by
  obtain ⟨hok, hf⟩ := sample_attempt_with_stream_status X hX hclear key t hv hraw hS mu I hmu b hb
    K z source sampler salt hsource hn1l hsalt hsamp st hst o rest hd
  by_cases h : streamFits directCodeTables t st (z.drop saltLen)
  · obtain ⟨r₁, b₁, back₁, he, _, _, hb₁, hback₁⟩ := hok h
    have eq := Result.ok_injective (he.symm.trans hret)
    cases eq
    exact ⟨hb₁, hback₁⟩
  · simp [hf h] at hret

variable {n : ℕ}

/-- A full tape and a finite hash witness suffice to complete the
mathematical traversal. No coordinate bound is needed. -/
theorem complete_witness (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (I : SignLoop.SignInput)
    (z : List ℕ) (hlen : saltLen + directStreamLen k.mathKey.t.n ≤ z.length)
    (ht : SignLoop.HashTerminates k.mathKey.t.n (X (z.take saltLen ++ I.mu X))) :
    ∃ K st rest,
      attemptTarget X k.mathKey.t K I (z.take saltLen) = some st ∧
      directStreamAttempt directCodeTables k.mathKey.t st (z.drop saltLen) =
        .done (FullRegular.attemptOut active directCodeTables k.mathKey.t
          (attemptTargetUnbounded X k.mathKey.t I) z) rest := by
  let t := k.mathKey.t
  obtain ⟨K, c, hc⟩ := ht
  change SignLoop.hashToPoint t.n K (X (z.take saltLen ++ I.mu X)) = some c at hc
  let st := signTargetAt t (z.take saltLen) c
  have hst : attemptTargetUnbounded X t I (z.take saltLen) = some st := by
    simp only [attemptTargetUnbounded, SignLoop.hashToPointUnbounded_eq_of_some hc,
      Option.map_some, st]
  have hK : attemptTarget X t K I (z.take saltLen) = some st := by
    simp only [attemptTarget, hc, Option.map_some, st]
  let u := (z.drop saltLen).take (directStreamLen t.n)
  let rest := (z.drop saltLen).drop (directStreamLen t.n)
  have hu : u.length = directStreamLen t.n := by
    change saltLen + directStreamLen t.n ≤ z.length at hlen
    simp only [u, List.length_take, List.length_drop]
    omega
  have hn : t.n = 512 ∨ t.n = 1024 := by
    change k.mathKey.t.n = 512 ∨ k.mathKey.t.n = 1024
    rw [CandidateDist.tn_eq k.mathKey.setup]
    exact k.mathKey.setup.key.deg
  have hd := ProfileCandidate.directStreamAttempt_eval directCodeTables t hn st u rest hu
  rw [show u ++ rest = z.drop saltLen from List.take_append_drop _ _] at hd
  refine ⟨K, st, rest, hK, ?_⟩
  change directStreamAttempt directCodeTables t st (z.drop saltLen) =
    .done (CandidateStream.attemptOut (directStreamAttempt directCodeTables t)
      (attemptTargetUnbounded X t I) z) rest
  simp only [CandidateStream.attemptOut, hst, hd, DirectCandidate.attemptOutcome]

/-- The branch depends only on the tape, request, and key. On success
even exceptional histories return the same word-level outcome for all
retained states. The second disjunct is the checked Aeneas failure. -/
theorem rawTrial_status (k : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hc : ClearOk) (a : Request) (domain : Std.Array Std.U8 8#usize)
    (ht : QueryHash.Terminates k.mathKey X (message X k domain a))
    (z : List ℕ) (hz : z ∈ (tapes k 0).support)
    (reader : shake.Shake256Reader) (hr : streamDelivers reader z) :
    (∀ s : State n, CorrectReturn n k.mathKey.t.logn (expected k X (a.input k.mathKey.t domain) z)
      (rawTrial k a s reader)) ∨
    (∀ s : State n, rawTrial k a s reader = fail .integerOverflow) := by
  let I := a.input k.mathKey.t domain
  have hl := (StreamWalk.streamDist_support_length _ _ hz).1
  change z.length = saltLen + directStreamLen k.mathKey.t.n + 0 at hl
  obtain ⟨K, st, rest, hK, hd⟩ :=
    complete_witness k X I z (by omega) (ht _ (salt_supported k hz))
  have hS := k.mathKey.setup
  rw [k.tables] at hS
  let valid := streamFits directCodeTables k.mathKey.t st (z.drop saltLen)
  have hbranch (s : State n) :
      (valid → CorrectReturn n k.mathKey.t.logn (expected k X I z) (rawTrial k a s reader)) ∧
      (¬ valid → rawTrial k a s reader = fail .integerOverflow) := by
    have hb : BufOK k.mathKey.t.n s.val := by
      rw [CandidateDist.tn_eq k.mathKey.setup]
      exact s.property
    obtain ⟨r, salt, he, hlen, hsalt, htail⟩ := streamDelivers_read hr s.val.salt
      (by rw [hb.1]; unfold saltLen at hl; omega)
    rw [show s.val.salt.length = saltLen from hb.1] at hsalt htail
    obtain ⟨hok, hf⟩ := sample_attempt_with_stream_status
      X hX hc _ _ k.view k.rawFG hS _ I (hashRequest_spec X hX _ _ k.view a domain).2
      s.val hb K z _ r salt he (hlen.trans hb.1) hsalt htail st hK _ rest hd
    refine ⟨fun h => ?_, hf⟩
    obtain ⟨v, b', back, hv, hbytes, ho, hb', hback⟩ := hok h
    rw [CandidateDist.tn_eq hS] at hb'
    refine ⟨(v, b', back), hv, hb', hback, ?_⟩
    change codeOutcome k.mathKey.t.logn (Spec.DirectSigner.bytesOf b'.salt.val) v (ivals b'.z1) = _
    rw [hbytes]
    exact ho
  by_cases h : valid
  · exact .inl fun s => (hbranch s).1 h
  · exact .inr fun s => (hbranch s).2 h

end FalconQ64.Refine.FullRust
