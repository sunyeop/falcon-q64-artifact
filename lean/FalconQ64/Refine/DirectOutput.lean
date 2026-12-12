/-
Clause (1) of `Spec.DirectSigner.theorem5_direct_rust`: the extracted
`signing.SigningKey.sign_in_domain` (with the caller's output buffer and workspace) runs the
Falcon+ attempt loop of the specification with the grouped direct leaf sampler. Attempt `a` of a
call (`sample_attempt`): the pseudorandom stream `SHAKE(hedged ‖ LEB128(a))` (`pseudorandom_stream`: the counter byte
and the rest of the label; the first 40 bytes are the salt, written into the signature), the
target `hash_to_point(SHAKE(salt ‖ mu))`, the centred products `signing_centers` (transforms modulo
`q` of the raw key bytes `f`, `F`, recomputed in every attempt), then a candidate on the rest of
the pseudorandom stream: `sample_pair` (the walk, hypothesis `direct_walk_refines_supported`),
`reconstruct_candidate` / `reduced_difference`, the candidate gate; the sampler reader is cleared
(`Shake256Reader::clear`, hypothesis `ClearOk`). `attempt_loop` repeats attempts until one is
accepted, with the checked counter `attempt.checked_add(1)`; `sign_buffers` splits the signature
and the workspace and encodes the accepted `z1`; `sign_in_domain` zeroes the signature area on a
failure. The per-call outputs are the call results of `Spec.DirectSigner.directAttemptTranscript`
under `StreamModel`, provided no attempt has a sampled coordinate `|z_i| ≥ 18433`
(`AttemptsRegular`: on such a coordinate the checked arithmetic of the reconstruction can
fail; the irregular attempts lie in `Math.GateEvents.bad`).

Rust: `implementation/rust/src/signing/mod.rs` (`attempt_label`, `pseudorandom_stream`,
`sign_in_domain`, `sign_buffers`, `attempt_loop`, `sample_attempt`, `sample_candidate`,
`hash_to_point`, `signing_centers`, `clear_bytes`, `clear_coefficients`, `clear_words`).
Extracted: `Generated/Funs`.

Structure:
* SHAKE: `xof_spec`, `read_spec`, `pseudorandom_stream_spec` under `Spec.DirectSigner.XofStreams`;
  `attempt_label_spec` (the label bytes are `attemptLabel a`); `hash_to_point` is
  `Refine.StreamAux.hash_to_point_spec`.
* `sign_target_spec`, `signCenters_small`: target transform and centred products
  (`Spec.SignLoop.signCenters`, which uses `keyWordsQ t.f`, `negKeyWordsQ t.bigF`; the code
  computes them from the raw bytes, equal by `Refine.RawFG`).
* `candidate_attempt`: `sample_candidate` is a `directStreamAttempt` on the pseudorandom stream that the sampler
  reader delivers; `sample_attempt_refines`: an attempt of the code is an attempt of the
  specification on the pseudorandom stream of its label; `attempt_loop_run`, `attempt_loop_spec`: the loop.
* `sign_buffers_spec`, `sid_triple`: the call around the loop (`mu`, `hedged`, encoding, zeroing).
* `attemptTranscript_steps`, `split_call`: the attempts of a call inside the per-attempt
  transcript; `direct_code_transcript`: clause (1); `theorem5_direct_clause1`: the same on the key
  of `prepare_key_q64` / `from_prepared` (`Refine.DirectSetup.prepare_signerSetup_key`).
* `Refine.Clause1.theorem5_direct_rust_clause1_holds`: clause (1) as stated in
  `Spec.DirectSigner.theorem5_direct_rust`, with the walk refinement supplied by
  `Refine.DirectWalkInst.direct_walk_refines_supported_holds`.
-/
import FalconQ64.Refine.DirectOutputAux
import FalconQ64.Refine.StreamAux
import FalconQ64.Refine.DirectSetup
import FalconQ64.Refine.DirectWalkInst
import FalconQ64.Spec.DirectSigner
import FalconQ64.Math.StreamWalk

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.DirectOutput
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.Output FalconQ64.Spec.SignLoop
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap rangeFails)
open FalconQ64.Spec.DirectSigner (Streams XofStreams
  directStreamAttempt directAttemptTranscript directDraw directStart DirectState directCodeTables
  direct_walk_refines_supported resOf callResults Adversary callInput codeReq StreamModel
  AttemptCtx attemptIndex attemptLabel attemptStreamPrefix attemptTarget attemptStream saltLen signTargetAt)

/-! ### The SHAKE hypothesis of the signer -/

theorem streams_read (r : shake.Shake256Reader) (f : ℕ → ℕ) (hr : ∀ k, Streams k r f)
    (buf : Slice Std.U8) :
    ∃ (r' : shake.Shake256Reader) (out : Slice Std.U8),
      shake.Shake256Reader.read r buf = ok (r', out) ∧ out.length = buf.length ∧
      Spec.DirectSigner.bytesOf out.val = prefixBytes f buf.length ∧
      ∀ k, Streams k r' (dropStream f buf.length) := by
  obtain ⟨r', out, h1, h2, h3, -⟩ := hr 1 buf
  refine ⟨r', out, h1, h2, h3, fun k => ?_⟩
  obtain ⟨r'', out', h1', -, -, h4⟩ := hr (k + 1) buf
  rw [h1] at h1'
  simp only [ok.injEq, Prod.mk.injEq] at h1'
  obtain ⟨rfl, rfl⟩ := h1'
  exact h4

theorem prefixBytes_take (f : ℕ → ℕ) (L a : ℕ) :
    (prefixBytes f L).take a = prefixBytes f (min a L) := by
  simp only [prefixBytes, ← List.map_take, List.take_range]

theorem prefixBytes_drop (f : ℕ → ℕ) (L a : ℕ) :
    (prefixBytes f L).drop a = prefixBytes (dropStream f a) (L - a) := by
  by_cases h : a ≤ L
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [prefixBytes_add, List.drop_left' (prefixBytes_length f a), Nat.add_sub_cancel_left]
  · rw [List.drop_eq_nil_of_le (by rw [prefixBytes_length]; omega),
      show L - a = 0 by omega]
    rfl

theorem xof_spec (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (parts : Slice (Slice Std.U8)) :
    signing.xof parts ⦃ r => ∀ k, Streams k r (X (parts.val.flatMap fun p => Spec.DirectSigner.bytesOf p.val)) ⦄ := by
  obtain ⟨r, h1, h2⟩ := hX parts
  rw [h1, WP.spec_ok]
  exact h2

theorem read_spec (r : shake.Shake256Reader) (f : ℕ → ℕ) (hr : ∀ k, Streams k r f)
    (buf : Slice Std.U8) :
    shake.Shake256Reader.read r buf ⦃ r' out => out.length = buf.length ∧
      Spec.DirectSigner.bytesOf out.val = prefixBytes f buf.length ∧ ∀ k, Streams k r' (dropStream f buf.length) ⦄ := by
  obtain ⟨r', out, h1, h2, h3, h4⟩ := streams_read r f hr buf
  rw [h1, WP.spec_ok]
  exact ⟨h2, h3, h4⟩

/-! ### Target transform and centred products (`alg:sign`) -/

section ExtToInt
open FalconQ64.Refine.DirectOutput.Aux
open FalconQ64.Refine.Gram (u32_wsub_val)

theorem mq_eti_body_val (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16)
    (hend : it.end.val ≤ d.length) :
    mq.ext_to_int_loop.body it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val (extWord modQ ((iv d.val).getD it.start.val 0)) ⦄ := by
  unfold mq.ext_to_int_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    step as ⟨i1, hi1⟩
    step with mq_word_val i1 as ⟨x, hx⟩
    step as ⟨i3, hi3, _⟩
    have hxb : x.val < 2 ^ 16 := by rw [hx]; unfold sigWord asUnsigned; omega
    have hand : (mq.Q &&& i3).val ≤ 12289 := by
      rw [UScalar.val_and, ← mqQ]; exact Nat.and_le_left
    step as ⟨i5, hi5⟩
    step as ⟨s, hs⟩
    try simp only [WP.spec_ok]
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, iv_getD d _ (by omega), ← hi1, store_val]
    congr 1
    unfold extWord
    simp only [hi5, UScalar.val_and, hi3, Nat.shiftRight_eq_div_pow, mqQ, hx, u32_wsub_val]
    rfl
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

end ExtToInt

theorem mq_ext_to_int_spec (d : Slice Std.I16) :
    ∃ r, mq.ext_to_int d = ok r ∧ ivals r = extToInt modQ (ivals d) := by
  have h := FalconQ64.Refine.DirectOutput.Aux.map_loop_full (fun it d => mq.ext_to_int_loop.body it d)
    (fun _ x => extWord modQ x) (fun _ _ => True) (fun it d h _ => mq_eti_body_val it d h) d
    (fun _ _ => trivial)
  unfold mq.ext_to_int mq.ext_to_int_loop
  obtain ⟨r, hr, hl, hv⟩ := FalconQ64.Refine.exists_ok_of_spec h
  refine ⟨r, hr, ?_⟩
  show FalconQ64.Refine.DirectOutput.Aux.iv r.val = _
  rw [hv, show d.length = (FalconQ64.Refine.DirectOutput.Aux.iv d.val).length by
    rw [FalconQ64.Refine.DirectOutput.Aux.iv_length], FalconQ64.Refine.DirectOutput.Aux.range_map_getD]
  rfl

theorem extWord_canon (v : ℕ) (hv : v < 12289) :
    1 ≤ extWord modQ (v : ℤ) ∧ extWord modQ (v : ℤ) ≤ ((modQ.Q : ℕ) : ℤ) := by
  have hq : ((modQ.Q : ℕ) : ℤ) = 12289 := rfl
  rw [hq]
  have h := FalconQ64.Math.Output.Aux.extWord_eq modQ (by norm_num) (by norm_num) (v : ℤ)
    (by omega) (by show (v : ℤ) < 12289; omega)
  rw [h]
  split_ifs with h0
  · exact ⟨by norm_num, le_refl _⟩
  · exact ⟨by omega, by omega⟩

theorem canon_extToInt (l : List ℕ) (h : ∀ x ∈ l, x < 12289) :
    FalconQ64.Math.Output.Aux.Canon modQ.Q (extToInt modQ (l.map fun x : ℕ => (x : ℤ))) := by
  intro x hx
  have hx' : x ∈ (l.map fun x : ℕ => (x : ℤ)).map (extWord modQ) := hx
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hx'
  obtain ⟨v, hv, hvy⟩ := List.mem_map.1 hy
  have hy' : y = (v : ℤ) := hvy.symm
  have hc := extWord_canon v (h v hv)
  rw [← hy'] at hc
  rw [hyx] at hc
  exact hc

/-- **sign_target_spec**: `ext_to_int` then `int_to_ntt` on the `hash_to_point` coefficients give
`targetWords c`, words in `[0, q]`. -/
theorem sign_target_spec (c : List ℕ) (hn : c.length = 512 ∨ c.length = 1024)
    (hc : ∀ x ∈ c, x < 12289) (d : Slice Std.I16) (hd : ivals d = c.map fun x : ℕ => (x : ℤ)) :
    ∃ d1 d2, mq.ext_to_int d = ok d1 ∧ mq.int_to_ntt d1 = ok d2 ∧
      ivals d2 = targetWords (c.map fun x : ℕ => (x : ℤ)) ∧ Words 12289 (ivals d2) ∧
      d2.length = c.length := by
  obtain ⟨d1, h1, hv1⟩ := mq_ext_to_int_spec d
  have hq : ((modQ.Q : ℕ) : ℤ) = 12289 := rfl
  have hc1 : FalconQ64.Math.Output.Aux.Canon modQ.Q (ivals d1) := by
    rw [hv1, hd]
    exact canon_extToInt c hc
  have hdl : d.val.length = c.length := by
    have := congrArg List.length hd
    simpa [ivals, ivalsL] using this
  have hl1 : d1.length = c.length := by
    have := congrArg List.length hv1
    simp only [ivals, ivalsL, List.length_map, extToInt] at this
    exact this.trans hdl
  obtain ⟨D, -, hD, hDl⟩ := FalconQ64.Refine.DirectOutput.Aux.pow_of_n _ hn
  have k := FalconQ64.Math.Output.Aux.intToNtt_spec modQ (Or.inl rfl) D (ivals d1)
    (by simp only [ivals, ivalsL, List.length_map]; rw [← hDl]; exact hl1) hc1
  obtain ⟨d2, h2, hvB⟩ := mq_int_to_ntt_spec d1 (by rw [hl1]; exact hn)
    (fun x hx => by have := hc1 x hx; rw [hq] at this; exact ⟨by omega, this.2⟩)
  have e3 : ivals d2 = targetWords (c.map fun x : ℕ => (x : ℤ)) := by
    rw [hvB, hv1, hd]; unfold targetWords; rfl
  have e4 : Words 12289 (ivals d2) := by
    rw [hvB]; intro x hx; have := k.2.1 x hx; rw [hq] at this; exact ⟨by omega, this.2⟩
  have e5 : d2.length = c.length := by
    have := congrArg List.length hvB
    simp only [ivals, ivalsL, List.length_map] at this
    exact this.trans (k.1.trans hDl.symm)
  exact ⟨d1, d2, h1, h2, e3, e4, e5⟩

section Words
open FalconQ64.Refine.DirectOutput.Aux FalconQ64.Math.Output.Aux

theorem ofFn_getD_eq {α : Type} (l : List α) (d : α) (n : ℕ) (h : l.length = n) :
    List.ofFn (fun j : Fin n => l.getD j.val d) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem cent_abs_le (x : ℤ) : |cent 12289 x| ≤ 6144 := by
  unfold cent
  have h0 := Int.emod_nonneg x (by norm_num : ((12289 : ℕ) : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < ((12289 : ℕ) : ℤ))
  push_cast at h0 h1 ⊢
  split_ifs with h <;> rw [abs_le] <;> constructor <;> omega

theorem inRange_n (t : Storage.ExpandedKey) (hin : Storage.InRange t) : t.n = 512 ∨ t.n = 1024 := by
  unfold Storage.ExpandedKey.n; rcases hin.1 with h | h <;> simp [h]

end Words

/-- **signCenters_cent** (with `Math.Output.signing_centers_spec`): `a₁ = cent_q(c f)`,
`a₀ = cent_q(−c F)` (`alg:sign`). -/
theorem signCenters_cent (t : Storage.ExpandedKey) (hin : Storage.InRange t) (c : List ℕ)
    (hl : c.length = t.n) (hc : ∀ x ∈ c, x < 12289) :
    signCenters t c =
      (List.ofFn fun k : Fin t.n => cent 12289
          (KeyDomain.negMul (fun j : Fin t.n => (c.getD j.val 0 : ℤ))
            (fun j : Fin t.n => t.f.getD j.val 0) k),
        List.ofFn fun k : Fin t.n => cent 12289
          (-KeyDomain.negMul (fun j : Fin t.n => (c.getD j.val 0 : ℤ))
            (fun j : Fin t.n => t.bigF.getD j.val 0) k)) := by
  have hn := inRange_n t hin
  obtain ⟨-, -, hfl, hFl, -, -, -, -, -, -, hfr, hFr, -⟩ := hin
  have h := FalconQ64.Math.Output.signing_centers_spec t.n hn
    (fun j : Fin t.n => (c.getD j.val 0 : ℤ)) (fun j : Fin t.n => t.f.getD j.val 0)
    (fun j : Fin t.n => t.bigF.getD j.val 0)
    (fun k => by
      have hk : k.val < c.length := by rw [hl]; exact k.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have := hc _ (List.getElem_mem hk)
      simp only [Option.getD_some]; constructor <;> omega)
    (fun k => by
      have hk : k.val < t.f.length := by rw [hfl]; exact k.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have := hfr _ (List.getElem_mem hk)
      simp only [Option.getD_some]; rw [abs_lt]; constructor <;> omega)
    (fun k => by
      have hk : k.val < t.bigF.length := by rw [hFl]; exact k.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have := hFr _ (List.getElem_mem hk)
      simp only [Option.getD_some]; rw [abs_lt]; constructor <;> omega)
  have e1 : List.ofFn (fun j : Fin t.n => (c.getD j.val 0 : ℤ)) = c.map fun x : ℕ => (x : ℤ) := by
    rw [← ofFn_getD_eq (c.map fun x : ℕ => (x : ℤ)) 0 t.n (by simp [hl])]
    congr 1; funext j
    simp [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases c[j.val]? <;> rfl
  rw [e1, ofFn_getD_eq t.f 0 t.n hfl, ofFn_getD_eq t.bigF 0 t.n hFl] at h
  unfold signCenters
  simp only
  rw [h.1, h.2]

theorem signCenters_small (t : Storage.ExpandedKey) (hin : Storage.InRange t) (c : List ℕ)
    (hl : c.length = t.n) (hc : ∀ x ∈ c, x < 12289) :
    (∀ x ∈ (signCenters t c).1, |x| ≤ 6144) ∧ (∀ x ∈ (signCenters t c).2, |x| ≤ 6144) := by
  rw [signCenters_cent t hin c hl hc]
  constructor
  · intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact cent_abs_le _
  · intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact cent_abs_le _

/-! ### The direct attempt: no outcome on the empty stream -/

theorem driveTree_ne_ok_first {α σ : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (draw : σ → ℕ → α → Draw σ) (s : σ) (hs : ∀ slot c z s', draw s slot c ≠ .ok z s') :
    ∀ (k d p : ℕ) (w : WalkPoly α) (R : SubOut α) (zs : List ℤ) (s' : σ),
      driveTree A n tree res draw k d p w s ≠ .ok R zs s' := by
  intro k
  induction k with
  | zero =>
    intro d p w R zs s' h
    simp only [driveTree] at h
    split at h
    · cases h
    · cases h
    · rename_i z0 s1 heq
      exact hs _ _ _ _ heq
  | succ k ih =>
    intro d p w R zs s' h
    simp only [driveTree] at h
    split at h
    · cases h
    · cases h
    · rename_i R1 zR s1 heq
      exact ih _ _ _ _ _ _ heq

theorem drive_ne_ok_first {α σ : Type} (A : Arith α) (n : ℕ) (tg : Target)
    (draw : σ → ℕ → α → Draw σ) (s : σ) (hs : ∀ slot c z s', draw s slot c ≠ .ok z s')
    (out : WalkOut α) (zs : List ℤ) (s' : σ) : drive A n tg draw s ≠ .ok out zs s' := by
  intro h
  simp only [drive] at h
  split at h
  · cases h
  · cases h
  · rename_i R zR s1 heq
    exact driveTree_ne_ok_first A n true tg.a1 draw s hs _ _ _ _ _ _ _ heq

/-- The direct sampler on the empty stream gives no integer (the first draw reads a block). -/
theorem directStreamAttempt_nil_ne_done (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget)
    (o : CandidateOutcome) (rest : List ℕ) : directStreamAttempt S t st [] ≠ .done o rest := by
  intro h
  unfold directStreamAttempt at h
  split at h
  · rename_i out zs r heq
    refine drive_ne_ok_first _ _ _ _ (directStart []) (fun slot c z s' => ?_) _ _ _ heq
    simp [directDraw, directStart, Spec.DirectGroup.blockBytes]
  · cases h
  · cases h

/-! ### Walk output and coefficient vectors -/

theorem machineZ_good (n : ℕ) (out : WalkOut ℤ) (hgood : rangeFails (out.visits n) = false)
    (i : ℕ) (z : ℤ) : machineZ ((out.centers n).getD i 0) z = z := by
  have key : intRangeOk ((out.centers n).getD i 0 / 2 ^ 64) := by
    rcases Math.Walk.mw_getD_mem_or (out.centers n) i 0 with h | h
    · simp only [WalkOut.centers, List.mem_map] at h
      obtain ⟨v, hv, hc⟩ := h
      unfold rangeFails at hgood
      have hv' := List.any_eq_false.mp hgood v hv
      simp only [WalkOut.centers]
      rw [← hc]
      simpa using hv'
    · rw [h]; decide
  unfold machineZ
  simp only [key, ↓reduceIte]

theorem histVec_of_pointwise (et : Storage.ExpandedKey) (hin : Storage.InRange et)
    (z0' z1' : Slice Std.I16) (hz0 : z0'.length = et.n) (hz1 : z1'.length = et.n) (zs : List ℤ)
    (hpt : ∀ i < 2 * et.n,
      (if i < et.n then (z1'.val.getD (stepCoord et.n i - et.n) 0#i16).val
        else (z0'.val.getD (stepCoord et.n i) 0#i16).val) = zs.getD i 0) :
    z0'.val.map (·.val) = List.ofFn (histVec et.n zs).1 ∧
      z1'.val.map (·.val) = List.ofFn (histVec et.n zs).2 := by
  have hlog : 1 ≤ et.logn := by rcases hin.1 with h | h <;> omega
  have hn : et.n = 2 ^ (et.logn - 1 + 1) := by
    unfold Storage.ExpandedKey.n; congr 1; omega
  generalize et.n = n at hn hz0 hz1 hpt ⊢
  generalize et.logn - 1 = L at hn
  have hh : n / 2 = 2 ^ L := by rw [hn, pow_succ]; simp
  have hhpos : 0 < 2 ^ L := Nat.two_pow_pos L
  have hn2 : n = 2 * (n / 2) := by rw [hh, hn, pow_succ]; ring
  simp only [Slice.length] at hz0 hz1
  constructor
  · apply List.ext_getElem
    · simp [hz0]
    · intro j h1 h2
      have hj : j < n := by simpa [hz0] using h1
      obtain ⟨hsc, hlt⟩ := Math.Walk.stepCoord_coordStep L n hn j (by omega)
      have hge : ¬ coordStep n j < n := by
        have : coordStep n j = n + (2 * (n / 2 - 1 - leafCoord n (j % (n / 2))) + j / (n / 2)) := by
          simp [coordStep, hj]
        rw [this]
        exact Nat.not_lt.mpr (Nat.le_add_right _ _)
      have e := hpt (coordStep n j) hlt
      simp only [hge, ↓reduceIte] at e
      rw [hsc, List.getD_eq_getElem _ _ (by omega)] at e
      simp only [List.getElem_map, List.getElem_ofFn, histVec]
      exact e
  · apply List.ext_getElem
    · simp [hz1]
    · intro j h1 h2
      have hj : j < n := by simpa [hz1] using h1
      obtain ⟨hsc, hlt⟩ := Math.Walk.stepCoord_coordStep L n hn (n + j) (by omega)
      have hlt' : coordStep n (n + j) < n := by
        have e1 : coordStep n (n + j) = 2 * (n / 2 - 1 - leafCoord n (j % (n / 2))) + j / (n / 2) := by
          simp [coordStep]
        have e2 : j / (n / 2) < 2 := Nat.div_lt_of_lt_mul (by omega)
        rw [e1]
        generalize j / (n / 2) = q at e2
        generalize leafCoord n (j % (n / 2)) = p
        omega
      have e := hpt (coordStep n (n + j)) hlt
      simp only [hlt', ↓reduceIte] at e
      rw [hsc, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by omega)] at e
      simp only [List.getElem_map, List.getElem_ofFn, histVec]
      exact e

/-- Slice residues are list residues. -/
theorem resOf_eq (z : Slice Std.I16) : resOf z = fun j => (ivals z).getD j 0 := by
  funext j
  simp only [resOf, ivals, ivalsL]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases z.val[j]? <;> rfl

/-! ### `attempt_label` -/

theorem or128 (x : ℕ) (hx : x < 128) : x ||| 128 = x + 128 := by
  have h : ∀ y : Fin 128, y.val ||| 128 = y.val + 128 := by decide
  exact h ⟨x, hx⟩

theorem take_set_succ {α : Type} (l : List α) (k : ℕ) (x : α) (hk : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
    omega
  · intro i h1 h2
    simp only [List.length_take, List.length_set] at h1
    rw [List.getElem_take, List.getElem_set]
    by_cases hi : i < k
    · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
      simp only [show k ≠ i by omega, if_false]
    · have hik : i = k := by omega
      subst hik
      rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
      simp

theorem attempt_label_body_cont (label : Std.Array Std.U8 10#usize) (rest : Std.U64)
    (len : Std.Usize) (h : 128 ≤ rest.val) (hl : len.val < 10) :
    ∃ label1 rest1 len1, signing.attempt_label_loop.body label rest len = ok (.cont (label1, rest1, len1)) ∧
      rest1.val = rest.val / 128 ∧ len1.val = len.val + 1 ∧
      (label1.val.take len1.val).map (·.val) =
        (label.val.take len.val).map (·.val) ++ [rest.val % 128 + 128] := by
  have hspec : signing.attempt_label_loop.body label rest len ⦃ r => ∃ label1 rest1 len1,
      r = .cont (label1, rest1, len1) ∧ rest1.val = rest.val / 128 ∧ len1.val = len.val + 1 ∧
      (label1.val.take len1.val).map (·.val) =
        (label.val.take len.val).map (·.val) ++ [rest.val % 128 + 128] ⦄ := by
    unfold signing.attempt_label_loop.body
    rw [if_pos (by scalar_tac)]
    simp only [lift, bind_ok]
    step as ⟨a, ha⟩
    step as ⟨rest1, hr1, _⟩
    step as ⟨len1, hl1⟩
    try simp only [WP.spec_ok]
    refine ⟨a, rest1, len1, rfl, ?_, hl1, ?_⟩
    · simp [hr1, Nat.shiftRight_eq_div_pow]
    · have hlen : len.val < label.val.length := by rw [Array.length_eq]; exact lt_of_lt_of_eq hl (by simp)
      rw [hl1, ha, Array.set_val_eq, take_set_succ _ _ _ hlen, List.map_append]
      simp only [List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq, and_true]
      rw [UScalar.val_or, UScalar.cast_val_eq, UScalar.val_and]
      have h127 : (127#u64 : Std.U64).val = 2 ^ 7 - 1 := by simp
      have h128 : (128#u8 : Std.U8).val = 128 := by simp
      rw [h127, h128, Nat.and_two_pow_sub_one_eq_mod]
      simp only [UScalarTy.U8_numBits_eq]
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num) : rest.val % 2 ^ 7 < 2 ^ 8)]
      exact or128 _ (by omega)
  obtain ⟨r, hr, p⟩ := FalconQ64.Refine.exists_ok_of_spec hspec
  obtain ⟨label1, rest1, len1, rfl, h1⟩ := p
  exact ⟨label1, rest1, len1, hr, h1⟩

theorem attempt_label_loop_done (label : Std.Array Std.U8 10#usize) (rest : Std.U64)
    (len : Std.Usize) (h : rest.val < 128) :
    signing.attempt_label_loop label rest len = ok (label, rest, len) := by
  have hb : signing.attempt_label_loop.body label rest len = ok (.done (label, rest, len)) := by
    unfold signing.attempt_label_loop.body
    rw [if_neg (by scalar_tac)]
  unfold signing.attempt_label_loop
  exact FalconQ64.Refine.StreamAux.loop_done _ _ _ hb

theorem attempt_label_loop_spec : ∀ (k : ℕ) (label : Std.Array Std.U8 10#usize) (rest : Std.U64)
    (len : Std.Usize), rest.val < 128 ^ (k + 1) → len.val + k < 10 →
    ∃ label' rest' len', signing.attempt_label_loop label rest len = ok (label', rest', len') ∧
      rest'.val < 128 ∧ len'.val < 10 ∧
      (label'.val.take len'.val).map (·.val) ++ [rest'.val] =
        (label.val.take len.val).map (·.val) ++ attemptLabel rest.val := by
  intro k
  induction k with
  | zero =>
    intro label rest len hr hl
    have h : rest.val < 128 := by simpa using hr
    refine ⟨label, rest, len, attempt_label_loop_done label rest len h, h, by omega, ?_⟩
    rw [Spec.DirectSigner.attemptLabel_small _ h]
  | succ k ih =>
    intro label rest len hr hl
    by_cases h : rest.val < 128
    · refine ⟨label, rest, len, attempt_label_loop_done label rest len h, h, by omega, ?_⟩
      rw [Spec.DirectSigner.attemptLabel_small _ h]
    · obtain ⟨label1, rest1, len1, hb, hr1, hl1, ht1⟩ :=
        attempt_label_body_cont label rest len (by omega) (by omega)
      obtain ⟨label', rest', len', h', h1, h2, h3⟩ := ih label1 rest1 len1
        (by
          rw [hr1]
          have : rest.val < 128 * 128 ^ (k + 1) := by rw [← pow_succ']; exact hr
          omega)
        (by omega)
      refine ⟨label', rest', len', ?_, h1, h2, ?_⟩
      · unfold signing.attempt_label_loop at h' ⊢
        rw [FalconQ64.Refine.StreamAux.loop_cont _ _ _ hb]
        exact h'
      · have e : attemptLabel rest.val = (rest.val % 128 + 128) :: attemptLabel (rest.val / 128) := by
          rw [attemptLabel, dif_neg h]
        rw [h3, ht1, hr1, e]
        simp

/-- **attempt_label_spec**: `attempt_label(a, label)` fills `label[..len]` with the unsigned
LEB128 encoding `attemptLabel a`. -/
theorem attempt_label_spec (attempt : Std.U64) (label : Std.Array Std.U8 10#usize) :
    ∃ (len : Std.Usize) (label' : Std.Array Std.U8 10#usize),
      signing.attempt_label attempt label = ok (len, label') ∧ len.val ≤ 10 ∧
      (label'.val.take len.val).map (·.val) = attemptLabel attempt.val := by
  have hb : attempt.val ≤ 18446744073709551615 := by scalar_tac
  obtain ⟨label1, rest, len, hloop, hr, hl, he⟩ := attempt_label_loop_spec 9 label attempt 0#usize
    (by norm_num; omega) (by simp)
  have hs : signing.attempt_label attempt label ⦃ p => p.1.val ≤ 10 ∧
      (p.2.val.take p.1.val).map (·.val) = attemptLabel attempt.val ⦄ := by
    unfold signing.attempt_label
    rw [hloop]
    simp only [bind_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨len1, hl1⟩
    try simp only [WP.spec_ok]
    refine ⟨by omega, ?_⟩
    have hlen : len.val < label1.val.length := by rw [Array.length_eq]; exact lt_of_lt_of_eq hl (by simp)
    rw [hl1, ha, Array.set_val_eq, take_set_succ _ _ _ hlen, List.map_append]
    have h0 : (label.val.take (0#usize : Std.Usize).val).map (·.val) = [] := by simp
    rw [h0, List.nil_append] at he
    rw [← he]
    simp only [List.map_cons, List.map_nil, UScalar.cast_val_eq, UScalarTy.U8_numBits_eq]
    rw [Nat.mod_eq_of_lt (by omega : rest.val < 2 ^ 8)]
  obtain ⟨⟨len', label'⟩, h1, h2, h3⟩ := FalconQ64.Refine.exists_ok_of_spec hs
  exact ⟨len', label', h1, h2, h3⟩

/-! ### A candidate -/

/-- The lengths of the attempt buffers that the signer splits from the output and the workspace. -/
def BufOK (n : ℕ) (b : signing.AttemptBuffers) : Prop :=
  b.salt.length = 40 ∧ b.z0.length = n ∧ b.z1.length = n ∧ b.target.length = n ∧
    b.cf.length = n ∧ b.ncf.length = n ∧ b.scratch.length = n ∧ b.words.length = 2 * n

/-- **candidate_attempt**: on attempt buffers of the right lengths with target and center slices,
and a sampler reader that delivers `tape`, a regular direct attempt of the specification that
completes with outcome `o` is `sample_candidate`: the code returns `r` and buffers `b'` with
`codeOutcome … r b'.z1 = o`. -/
theorem candidate_attempt (hwalk : direct_walk_refines_supported)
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
      .done o rest)
    (hreg : Spec.DirectSigner.directStreamRegular directCodeTables t
      ⟨salt, ivals b.target, ivals b.cf, ivals b.ncf⟩ tape) :
    ∃ (r : Option Bool) (b' : signing.AttemptBuffers)
      (back : signing.AttemptBuffers → signing.AttemptBuffers) (sm' : shake.Shake256Reader),
      signing.sample_candidate key b smp = ok (r, b', back, sm') ∧
      codeOutcome t.logn salt r (ivals b'.z1) = o ∧ BufOK t.n b' ∧
      b'.salt = b.salt ∧ b'.target = b.target ∧ (∀ x, back x = x) := by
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
    have hnoex := hreg out zs s hdr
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
      hwalk key t hv hS b.ncf b.cf hncfl hcfl hres b.words hbl smp tape hsrc out zs s hdr
    have hvec : rangeFails (out.visits t.n) = false →
        w0.val.map (·.val) = List.ofFn (histVec t.n zs).1 ∧
          w1.val.map (·.val) = List.ofFn (histVec t.n zs).2 := fun hg =>
      histVec_of_pointwise t hin w0 w1 (hw0l.trans hncfl) (hw1l.trans hcfl) zs
        (fun i hi => (hpt i hi).trans (machineZ_good t.n out hg i _))
    have hwz : (if rangeFails (out.visits t.n) then none else some ()) = some () →
        (∀ x ∈ ivals w0, |x| < 18433) ∧ (∀ x ∈ ivals w1, |x| < 18433) := by
      intro hsome
      have hg : rangeFails (out.visits t.n) = false := by
        cases hgv : rangeFails (out.visits t.n)
        · rfl
        · rw [hgv] at hsome; simp at hsome
      obtain ⟨e0, e1⟩ := hvec hg
      constructor
      · intro x hx
        have hx' : x ∈ List.ofFn (histVec t.n zs).1 := by rw [← e0]; exact hx
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx'
        exact (hnoex k).1
      · intro x hx
        have hx' : x ∈ List.ofFn (histVec t.n zs).2 := by rw [← e1]; exact hx
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx'
        exact (hnoex k).2
    obtain ⟨r, b', back, hsc, hout, hb0, hb1, hbs, hbn, hbt, hbc, hbnc, hbw, hback⟩ :=
      sample_candidate_refines_output_map key t hin hv hraw b smp
        ⟨htl, hcfl, hncfl, hz0l, hz1l, hscl⟩ htarget _ w0 w1 buf' rng' hsp
        ⟨hw0l.trans hncfl, hw1l.trans hcfl⟩ hwz salt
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
    refine ⟨r, b', back, rng', hsc, ?_, ⟨by rw [hbn]; exact hnl, hb0, hb1, by rw [hbt]; exact htl,
      hbc, hbnc, hbs, by rw [hbw, hbl', hbl]⟩,
      hbn, hbt, hback⟩
    rw [hout, ← hcand, ho]
  · cases hd
  · cases hd

/-! ### An attempt -/

theorem attemptLabel_big (a : ℕ) (h : 128 ≤ a) :
    attemptLabel a = (a % 128 + 128) :: attemptLabel (a / 128) := by
  rw [attemptLabel, dif_neg (by omega)]

/-- **pseudorandom_stream_spec**: `pseudorandom_stream(hedged, attempt, salt)` absorbs `hedged`, the counter
byte and the rest of the label (the bytes `LEB128(attempt)`), fills `salt` with the first bytes of
`SHAKE(hedged ‖ LEB128(attempt))` and returns a reader that delivers the bytes after them. -/
theorem pseudorandom_stream_spec (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (hedged : Std.Array Std.U8 40#usize) (attempt : Std.U64) (salt : Slice Std.U8) :
    signing.pseudorandom_stream hedged attempt salt ⦃ s n' =>
      n'.length = salt.length ∧
      Spec.DirectSigner.bytesOf n'.val =
        prefixBytes (X (Spec.DirectSigner.bytesOf hedged.val ++ attemptLabel attempt.val)) salt.length ∧
      ∀ k, Streams k s (dropStream (X (Spec.DirectSigner.bytesOf hedged.val ++ attemptLabel attempt.val))
        salt.length) ⦄ := by
  have hab : attempt.val ≤ 18446744073709551615 := by scalar_tac
  unfold signing.pseudorandom_stream
  refine WP.spec_bind (Pₘ := fun c : Std.U8 =>
    c.val = if attempt.val < 128 then attempt.val else attempt.val % 128 + 128) ?_ ?_
  · split
    · rename_i hlt
      have hlt' : attempt.val < 128 := by scalar_tac
      simp only [WP.spec_ok, if_pos hlt', UScalar.cast_val_eq, UScalarTy.U8_numBits_eq]
      omega
    · rename_i hlt
      have hlt' : ¬ attempt.val < 128 := by scalar_tac
      simp only [lift, bind_ok, WP.spec_ok, if_neg hlt']
      rw [UScalar.val_or, UScalar.val_and, UScalar.cast_val_eq]
      have h127 : (127#u8 : Std.U8).val = 2 ^ 7 - 1 := by simp
      have h128 : (128#u8 : Std.U8).val = 128 := by simp
      rw [h127, h128, Nat.and_two_pow_sub_one_eq_mod]
      simp only [UScalarTy.U8_numBits_eq]
      rw [or128 _ (Nat.mod_lt _ (by norm_num))]
      omega
  intro c hc
  refine WP.spec_bind (Pₘ := fun p : Std.Array Std.U8 10#usize × Std.Usize =>
    p.2.val ≤ 10 ∧ (p.1.val.take p.2.val).map (·.val) =
      if attempt.val < 128 then [] else attemptLabel (attempt.val / 128)) ?_ ?_
  · split
    · rename_i hge
      have hge' : ¬ attempt.val < 128 := by scalar_tac
      step as ⟨i, hi, _⟩
      have hiv : i.val = attempt.val / 128 := by rw [hi]; simp [Nat.shiftRight_eq_div_pow]
      obtain ⟨len, label', hlab, hlen, hlabv⟩ := attempt_label_spec i (Array.repeat 10#usize 0#u8)
      have t0 : signing.attempt_label i (Array.repeat 10#usize 0#u8) ⦃ a b => a = len ∧ b = label' ⦄ := by
        rw [hlab, WP.spec_ok]; exact ⟨rfl, rfl⟩
      step with t0 as ⟨len', label1', h1, h2⟩
      subst h1 h2
      try simp only [WP.spec_ok]
      rw [if_neg hge', ← hiv]
      exact ⟨hlen, hlabv⟩
    · rename_i hge
      have hge' : attempt.val < 128 := by scalar_tac
      simp only [WP.spec_ok, if_pos hge']
      exact ⟨by simp, by simp⟩
  rintro ⟨rest1, len⟩ ⟨hlen, hrv⟩
  simp only [lift, bind_ok]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec as ⟨s2, hs2, hs2l⟩
  step with xof_spec X hX as ⟨sr, hsr⟩
  have e : ((Array.make 3#usize [hedged.to_slice, (Array.make 1#usize [c]).to_slice, s2]).to_slice.val.flatMap
      fun p => Spec.DirectSigner.bytesOf p.val) = Spec.DirectSigner.bytesOf hedged.val ++ attemptLabel attempt.val := by
    simp only [Array.val_to_slice, Array.make_val, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hs2v : Spec.DirectSigner.bytesOf s2.val = (rest1.val.take len.val).map (·.val) := by
      rw [hs2]; simp [Spec.DirectSigner.bytesOf, List.slice, Array.to_slice]
    rw [hs2v, hrv]
    by_cases hlt : attempt.val < 128
    · rw [if_pos hlt, Spec.DirectSigner.attemptLabel_small _ hlt]
      simp [Spec.DirectSigner.bytesOf, hc, hlt]
    · rw [if_neg hlt, attemptLabel_big attempt.val (by omega)]
      simp [Spec.DirectSigner.bytesOf, hc, hlt]
  rw [e] at hsr
  step with read_spec sr _ hsr as ⟨sr', n', hl, hb, hst⟩
  exact ⟨hl, hb, hst⟩

/-- The attempt continuation with a supplied salt and sampler reader. The hash reader,
integer transforms, candidate, and clearing are the operations of `signing.sample_attempt`. -/
noncomputable def sampleAttemptWithStream (key : signing.SigningKey) (mu : Std.Array Std.U8 64#usize)
    (b : signing.AttemptBuffers) (source : Result (shake.Shake256Reader × Slice Std.U8)) :
    Result (Option Bool × signing.AttemptBuffers × (signing.AttemptBuffers → signing.AttemptBuffers)) := do
  let (sampler, s) ← source
  let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) s ()
  let s2 ← core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice Std.U8)) mu ()
  let s3 ← lift (Array.to_slice (Array.make 2#usize [s1, s2]))
  let sr ← signing.xof s3
  let s4 ← signing.hash_to_point sr b.target
  let s5 ← mq.ext_to_int s4
  let s6 ← mq.int_to_ntt s5
  let s7 ← signing.signing_centers s6 key.big_f true b.ncf
  let s8 ← signing.signing_centers s6 key.f false b.cf
  let (result, b1, back, sampler1) ← signing.sample_candidate key
    { b with salt := s, target := s6, cf := s8, ncf := s7 } sampler
  let _ ← shake.Shake256Reader.clear sampler1
  ok (result, b1, back)

/-- Specializing the stream source to the extracted SHAKE initialization gives the original Rust attempt. -/
theorem sample_attempt_eq_with_stream (key : signing.SigningKey) (mu : Std.Array Std.U8 64#usize)
    (hedged : Std.Array Std.U8 40#usize) (attempt : Std.U64) (b : signing.AttemptBuffers) :
    signing.sample_attempt key mu hedged attempt b =
      sampleAttemptWithStream key mu b (signing.pseudorandom_stream hedged attempt b.salt) := rfl

/-- Refinement of the same Rust continuation for any source delivering the specified bytes. -/
theorem sample_attempt_with_stream_refines (hwalk : direct_walk_refines_supported)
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
    (hreg : Spec.DirectSigner.directStreamRegular directCodeTables t st (z.drop saltLen)) :
    ∃ (r : Option Bool) (b' : signing.AttemptBuffers)
      (back : signing.AttemptBuffers → signing.AttemptBuffers),
      sampleAttemptWithStream key mu b source = ok (r, b', back) ∧
      Spec.DirectSigner.bytesOf b'.salt.val = st.salt ∧
      codeOutcome t.logn st.salt r (ivals b'.z1) = o ∧ BufOK t.n b' ∧ (∀ x, back x = x) := by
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
  have hspec : sampleAttemptWithStream key mu b source ⦃ res =>
      Spec.DirectSigner.bytesOf res.2.1.salt.val = z.take saltLen ∧
      codeOutcome t.logn (z.take saltLen) res.1 (ivals res.2.1.z1) = o ∧ BufOK t.n res.2.1 ∧
      (∀ x, res.2.2 x = x) ⦄ := by
    unfold sampleAttemptWithStream
    rw [hsource, bind_ok]
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index,
      bind_ok, lift]
    step with xof_spec X hX as ⟨sr, hsr⟩
    have e3 : ((Array.make 2#usize [salt, mu.to_slice]).to_slice.val.flatMap
        fun p => Spec.DirectSigner.bytesOf p.val) = (z.take saltLen) ++ I.mu X := by
      simp only [Array.to_slice, Array.make, Slice.from_val, List.append_nil]
      first
        | (rw [hsalt, hmu]; done)
        | (rw [hsalt, hmu]; rfl)
        | simp [Spec.DirectSigner.bytesOf, Array.to_slice, ← hsalt, ← hmu]
    rw [e3] at hsr
    obtain ⟨s4, h4, h4l, h4v⟩ := FalconQ64.Refine.StreamAux.hash_to_point_spec sr _ hsr b.target K c
      (by rw [htl]; exact hc)
    rw [h4, bind_ok]
    obtain ⟨d1, d2, h1, h2, hd2, hW2, hl2⟩ := sign_target_spec c
      (by rw [hcr.1]; exact hnr) hcr.2 s4 (by show ivalsL s4.val = _; exact h4v)
    rw [h1, bind_ok, h2, bind_ok]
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
    rw [hncf, bind_ok, hcf1, bind_ok]
    have hcfe : ivals cf1 = (signCenters t c).1 := by
      show ivalsL cf1.val = _; rw [hcf1v, hd2]; rfl
    have hncfe : ivals ncf = (signCenters t c).2 := by
      show ivalsL ncf.val = _; rw [hncfv, hd2]; rfl
    have hst0 : signTargetAt t ((z.take saltLen)) c =
        ⟨(z.take saltLen), ivals d2, ivals cf1, ivals ncf⟩ := by
      rw [hd2, hcfe, hncfe]; rfl
    rw [hst0] at hd hreg
    set b2 : signing.AttemptBuffers := { b with salt := salt, target := d2, cf := cf1, ncf := ncf }
      with hb2
    have hb2ok : BufOK t.n b2 := ⟨hn1l, hz0l, hz1l, hcrl,
      by simp only [Slice.length] at hcf1l0 ⊢; rw [hcf1l0]; exact hcrl,
      by simp only [Slice.length] at hncfl0 ⊢; rw [hncfl0]; exact hcrl, hscl, hbl⟩
    obtain ⟨r, b', back, sm', hsc, hout, hb'ok, hbn, -, hback⟩ :=
      candidate_attempt hwalk key t hv hraw hS b2 sampler hb2ok hW2
        ⟨by rw [hcfe]; exact hsmall.1, by rw [hncfe]; exact hsmall.2⟩
        _ hsamp ((z.take saltLen)) o rest hd hreg
    have hsc' : signing.sample_candidate key { b with salt := salt, target := d2, cf := cf1, ncf := ncf }
        sampler = ok (r, b', back, sm') := hsc
    rw [hsc']
    simp only [bind_ok]
    obtain ⟨r', hr'⟩ := hclear sm'
    show WP.spec (do let _ ← shake.Shake256Reader.clear sm'; ok (r, b', back)) _
    rw [hr']
    simp only [bind_ok, WP.spec_ok]
    exact ⟨by rw [hbn]; exact hsalt, hout, hb'ok, hback⟩
  obtain ⟨⟨r, b', back⟩, he, h1, h2, h3, h4⟩ := FalconQ64.Refine.exists_ok_of_spec hspec
  exact ⟨r, b', back, he, h1, h2, h3, h4⟩

/-- **sample_attempt_refines**: attempt number `attempt` of the code is the attempt of the
specification on the pseudorandom stream `attemptStreamPrefix X I attempt L` of its label: if the salt (the first
`saltLen` bytes) has the modelled target `st` and the regular direct attempt on the rest of the
stream completes with outcome `o`, then `sample_attempt` writes the salt into its buffer and returns `r`
with `codeOutcome … r b'.z1 = o`. The sampler reader is cleared at the end (`ClearOk`). -/
theorem sample_attempt_refines (hwalk : direct_walk_refines_supported)
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : Spec.DirectSigner.ClearOk)
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : Spec.DirectSigner.KeyView key t)
    (hraw : FalconQ64.Refine.RawFG key t) {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (mu : Std.Array Std.U8 64#usize) (hedged : Std.Array Std.U8 40#usize) (I : SignInput)
    (hmu : Spec.DirectSigner.bytesOf mu.val = I.mu X)
    (hhe : Spec.DirectSigner.bytesOf hedged.val = I.hedged X)
    (attempt : Std.U64) (b : signing.AttemptBuffers) (hb : BufOK t.n b) (K L : ℕ) (st : SignTarget)
    (hst : attemptTarget X t K I ((attemptStreamPrefix X I attempt.val L).take saltLen) = some st)
    (o : CandidateOutcome) (rest : List ℕ)
    (hd : directStreamAttempt directCodeTables t st ((attemptStreamPrefix X I attempt.val L).drop saltLen) =
      .done o rest)
    (hreg : Spec.DirectSigner.directStreamRegular directCodeTables t st
      ((attemptStreamPrefix X I attempt.val L).drop saltLen)) :
    ∃ (r : Option Bool) (b' : signing.AttemptBuffers)
      (back : signing.AttemptBuffers → signing.AttemptBuffers),
      signing.sample_attempt key mu hedged attempt b = ok (r, b', back) ∧
      Spec.DirectSigner.bytesOf b'.salt.val = st.salt ∧
      codeOutcome t.logn st.salt r (ivals b'.z1) = o ∧ BufOK t.n b' ∧ (∀ x, back x = x) := by
  have hL : saltLen ≤ L := by
    by_contra hcon
    rw [List.drop_eq_nil_of_le (by rw [Spec.DirectSigner.attemptStreamPrefix, prefixBytes_length]; omega)] at hd
    exact directStreamAttempt_nil_ne_done _ _ _ _ _ hd
  obtain ⟨⟨sampler, salt⟩, hsrc, hlen, hsalt, hstream⟩ := FalconQ64.Refine.exists_ok_of_spec
    (pseudorandom_stream_spec X hX hedged attempt b.salt)
  rw [hhe, hb.1] at hsalt hstream
  have ht : Spec.DirectSigner.bytesOf salt.val = (attemptStreamPrefix X I attempt.val L).take saltLen := by
    rw [hsalt, Spec.DirectSigner.attemptStreamPrefix, prefixBytes_take, Nat.min_eq_left hL]
    rfl
  have hr : Spec.DirectSigner.streamDelivers sampler ((attemptStreamPrefix X I attempt.val L).drop saltLen) := by
    rw [Spec.DirectSigner.attemptStreamPrefix, prefixBytes_drop]
    exact Spec.DirectSigner.streams_streamDelivers hstream _
  rw [sample_attempt_eq_with_stream]
  exact sample_attempt_with_stream_refines hwalk X hX hclear key t hv hraw hS mu I hmu b hb K _ _ _ _
    hsrc (hlen.trans hb.1) ht hr st hst o rest hd hreg

/-! ### The attempt loop (`attempt_loop`) -/

/-- The backward function that the attempt loop carries (the eight slices of the buffers). -/
abbrev BackT : Type :=
  signing.AttemptBuffers → (Slice Std.U8 × Slice Std.I16 × Slice Std.I16 × Slice Std.I16 ×
    Slice Std.I16 × Slice Std.I16 × Slice Std.I16 × Slice signing.fixed.TreeWord)

theorem codeOutcome_true_ne_retry (logn : ℕ) (salt : List ℕ) (s1 : List ℤ) :
    codeOutcome logn salt (some true) s1 ≠ .retry := by
  simp only [codeOutcome]
  split <;> simp

/-- What the call returns for the buffers of an accepted attempt. -/
def finalResult (logn : ℕ) (b : signing.AttemptBuffers) : Option (List ℕ) :=
  match codeOutcome logn (Spec.DirectSigner.bytesOf b.salt.val) (some true) (ivals b.z1) with
  | .accept sig => some sig
  | _ => none

theorem u64_checked_succ (a : Std.U64) (h : a.val + 1 < 2 ^ 64) :
    ∃ a1 : Std.U64, U64.checked_add a 1#u64 = some a1 ∧ a1.val = a.val + 1 := by
  have hs := U64.checked_add_bv_spec a 1#u64
  rcases hc : U64.checked_add a 1#u64 with _ | z
  · rw [hc] at hs; simp only [U64.max_eq] at hs; simp at hs; omega
  · rw [hc] at hs; exact ⟨z, rfl, by simpa using hs.2.1⟩

/-- **attempt_loop_run**: if attempts `a, …, a + m - 1` of the call are rejected and attempt `a + m`
completes with outcome `o ≠ retry` (each on the pseudorandom stream of its label and regular), and the counter
does not overflow, the loop returns `true` with the buffers whose result is the call result of `o`,
or `false` when that call result is a failure; it returns the backward function `back0` it was
given. -/
theorem attempt_loop_run (hwalk : direct_walk_refines_supported)
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : Spec.DirectSigner.ClearOk)
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : Spec.DirectSigner.KeyView key t)
    (hraw : FalconQ64.Refine.RawFG key t) {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (mu : Std.Array Std.U8 64#usize) (hedged : Std.Array Std.U8 40#usize) (I : SignInput)
    (hmu : Spec.DirectSigner.bytesOf mu.val = I.mu X)
    (hhe : Spec.DirectSigner.bytesOf hedged.val = I.hedged X)
    (K L : ℕ) (o : CandidateOutcome) (ho : o ≠ .retry) (expected : Option (List ℕ))
    (hexp : callResults [o] = [expected]) (back0 : BackT) :
    ∀ (m : ℕ) (back : BackT) (b : signing.AttemptBuffers) (a : Std.U64),
      (∀ x, back x = back0 x) → BufOK t.n b → a.val + m + 1 < 2 ^ 64 →
      (∀ k ≤ m, ∃ tg, attemptTarget X t K I ((attemptStreamPrefix X I (a.val + k) L).take saltLen) = some tg ∧
          (∃ rest, directStreamAttempt directCodeTables t tg
            ((attemptStreamPrefix X I (a.val + k) L).drop saltLen) = .done (if k < m then .retry else o) rest) ∧
          Spec.DirectSigner.directStreamRegular directCodeTables t tg
            ((attemptStreamPrefix X I (a.val + k) L).drop saltLen)) →
      signing.attempt_loop_loop back key.degree key.logn key.h key.f key.big_f key.root key.leaves
        key.nodes key.hashed_public key.hashed_fg mu hedged b a ⦃ res =>
        (∀ x, res.2.2 x = back0 x) ∧ BufOK t.n res.2.1 ∧
        (res.1 = true → finalResult t.logn res.2.1 = expected) ∧ (res.1 = false → expected = none) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro back b a hback hb hlt hk
    obtain ⟨tg, htg, ⟨rest, hd⟩, hreg⟩ := hk 0 le_rfl
    simp only [Nat.add_zero] at htg hd hreg
    rw [if_neg (Nat.lt_irrefl 0)] at hd
    obtain ⟨r, b', sab, hsa, hnb, hout, hb', hsab⟩ :=
      sample_attempt_refines hwalk X hX hclear key t hv hraw hS mu hedged I hmu hhe a b hb K L tg
        htg o rest hd hreg
    have hsa' : signing.sample_attempt
        { degree := key.degree, logn := key.logn, h := key.h, f := key.f, big_f := key.big_f,
          root := key.root, leaves := key.leaves, nodes := key.nodes,
          hashed_public := key.hashed_public, hashed_fg := key.hashed_fg } mu hedged a b =
        ok (r, b', sab) := hsa
    obtain ⟨a1, ha1, -⟩ := u64_checked_succ a (by omega)
    unfold signing.attempt_loop_loop
    cases r with
    | none =>
      have hbody : signing.attempt_loop_loop.body key.degree key.logn key.h key.f key.big_f key.root
          key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
          ok (.done (false, b', fun ab => back (sab ab))) := by
        unfold signing.attempt_loop_loop.body
        rw [hsa']
        simp only [bind_ok]
        rfl
      rw [FalconQ64.Refine.StreamAux.loop_done _ _ _ hbody, WP.spec_ok]
      refine ⟨fun x => by simp only [hsab, hback], hb', (fun h => by cases h), fun _ => ?_⟩
      have : o = .arithmeticFailure := hout.symm
      subst this
      simpa [callResults] using hexp.symm
    | some acc =>
      cases acc with
      | false => exact absurd hout.symm ho
      | true =>
        have hbody : signing.attempt_loop_loop.body key.degree key.logn key.h key.f key.big_f key.root
            key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
            ok (.done (true, b', fun ab => back (sab ab))) := by
          unfold signing.attempt_loop_loop.body
          rw [hsa']
          simp only [bind_ok, lift, ha1, ↓reduceIte]
          rfl
        rw [FalconQ64.Refine.StreamAux.loop_done _ _ _ hbody, WP.spec_ok]
        refine ⟨fun x => by simp only [hsab, hback], hb', fun _ => ?_, fun h => by cases h⟩
        simp only [finalResult]
        rw [hnb, hout]
        cases o with
        | retry => exact absurd rfl ho
        | accept sig => simpa [callResults] using hexp
        | arithmeticFailure => simpa [callResults] using hexp
  | succ m ih =>
    intro back b a hback hb hlt hk
    obtain ⟨tg, htg, ⟨rest, hd⟩, hreg⟩ := hk 0 (Nat.zero_le _)
    simp only [Nat.add_zero] at htg hd hreg
    rw [if_pos (Nat.zero_lt_succ m)] at hd
    obtain ⟨r, b', sab, hsa, -, hout, hb', hsab⟩ :=
      sample_attempt_refines hwalk X hX hclear key t hv hraw hS mu hedged I hmu hhe a b hb K L tg
        htg .retry rest hd hreg
    have hsa' : signing.sample_attempt
        { degree := key.degree, logn := key.logn, h := key.h, f := key.f, big_f := key.big_f,
          root := key.root, leaves := key.leaves, nodes := key.nodes,
          hashed_public := key.hashed_public, hashed_fg := key.hashed_fg } mu hedged a b =
        ok (r, b', sab) := hsa
    obtain ⟨a1, ha1, ha1v⟩ := u64_checked_succ a (by omega)
    cases r with
    | none => cases hout
    | some acc =>
      cases acc with
      | true => exact absurd hout (codeOutcome_true_ne_retry _ _ _)
      | false =>
        have hbody : signing.attempt_loop_loop.body key.degree key.logn key.h key.f key.big_f key.root
            key.leaves key.nodes key.hashed_public key.hashed_fg mu hedged back b a =
            ok (.cont (fun ab => back (sab ab), b', a1)) := by
          unfold signing.attempt_loop_loop.body
          rw [hsa']
          simp only [bind_ok, lift, ha1]
          rfl
        unfold signing.attempt_loop_loop
        rw [FalconQ64.Refine.StreamAux.loop_cont _ _ _ hbody]
        refine ih (fun ab => back (sab ab)) b' a1 (fun x => by simp only [hsab, hback]) hb'
          (by rw [ha1v]; omega) (fun k hkm => ?_)
        obtain ⟨tg', htg', ⟨rest', hd'⟩, hreg'⟩ := hk (k + 1) (by omega)
        rw [ha1v, show a.val + 1 + k = a.val + (k + 1) by omega]
        refine ⟨tg', htg', ⟨rest', ?_⟩, hreg'⟩
        rw [hd']
        congr 1
        by_cases hkm' : k < m
        · rw [if_pos hkm', if_pos (by omega)]
        · rw [if_neg hkm', if_neg (by omega)]

/-- **attempt_loop_spec**: `attempt_loop(key, mu, hedged, 0, b)` under the hypotheses of
`attempt_loop_run` for the attempts `0, …, m`; the backward function returns its argument. -/
theorem attempt_loop_spec (hwalk : direct_walk_refines_supported)
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : Spec.DirectSigner.ClearOk)
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : Spec.DirectSigner.KeyView key t)
    (hraw : FalconQ64.Refine.RawFG key t) {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (mu : Std.Array Std.U8 64#usize) (hedged : Std.Array Std.U8 40#usize) (I : SignInput)
    (hmu : Spec.DirectSigner.bytesOf mu.val = I.mu X)
    (hhe : Spec.DirectSigner.bytesOf hedged.val = I.hedged X)
    (K L : ℕ) (o : CandidateOutcome) (ho : o ≠ .retry) (expected : Option (List ℕ))
    (hexp : callResults [o] = [expected]) (m : ℕ) (hm : m + 1 < 2 ^ 64)
    (hk : ∀ k ≤ m, ∃ tg, attemptTarget X t K I ((attemptStreamPrefix X I k L).take saltLen) = some tg ∧
          (∃ rest, directStreamAttempt directCodeTables t tg
            ((attemptStreamPrefix X I k L).drop saltLen) = .done (if k < m then .retry else o) rest) ∧
          Spec.DirectSigner.directStreamRegular directCodeTables t tg
            ((attemptStreamPrefix X I k L).drop saltLen))
    (b : signing.AttemptBuffers) (hb : BufOK t.n b) :
    signing.attempt_loop key mu hedged 0#u64 b ⦃ res =>
      (∀ x, res.2.2 x = x) ∧ BufOK t.n res.2.1 ∧
      (res.1 = true → finalResult t.logn res.2.1 = expected) ∧ (res.1 = false → expected = none) ⦄ := by
  unfold signing.attempt_loop
  apply WP.spec_bind (attempt_loop_run hwalk X hX hclear key t hv hraw hS mu hedged I hmu hhe K L o ho
    expected hexp (fun ab => (ab.salt, ab.z0, ab.z1, ab.target, ab.cf, ab.ncf, ab.scratch, ab.words))
    m _ b 0#u64 (fun _ => rfl) hb (by simp; omega) (fun k hkm => by simpa using hk k hkm))
  rintro ⟨acc, b2, back⟩ ⟨hback, hb2, h1, h2⟩
  show WP.spec (ok _) _
  rw [WP.spec_ok]
  refine ⟨fun x => ?_, hb2, h1, h2⟩
  have hbx : back x = (x.salt, x.z0, x.z1, x.target, x.cf, x.ncf, x.scratch, x.words) := hback x
  simp only [hbx]
  try rfl

/-! ### Zeroing by assignment (`clear_bytes`, `clear_coefficients`, `clear_words`) -/

theorem clear_bytes_spec (x : Slice Std.U8) :
    signing.clear_bytes x ⦃ r => Spec.DirectSigner.bytesOf r.val = List.replicate x.length 0 ∧
      r.length = x.length ⦄ := by
  unfold signing.clear_bytes signing.clear_bytes_loop
  apply loop.spec_decr_nat (fun p => x.length + 1 - p.2.val)
    (fun p => p.2.val ≤ x.length ∧ p.1.length = x.length ∧
      Spec.DirectSigner.bytesOf p.1.val = List.replicate p.2.val 0 ++
        (Spec.DirectSigner.bytesOf x.val).drop p.2.val) _ _ (x, 0#usize) ?_ ⟨by simp, rfl, by simp⟩
  rintro ⟨o, k⟩ ⟨hk, hl, hv⟩
  dsimp only at hk hl hv ⊢
  unfold signing.clear_bytes_loop.body
  dsimp only
  split
  · rename_i hlt
    have hlt' : k.val < x.length := by
      have : k.val < (Slice.len o).val := hlt
      rw [Slice.len_val] at this; omega
    step as ⟨s, hs⟩
    step as ⟨k1, hk1⟩
    refine ⟨by omega, by rw [hs]; simpa [Slice.length] using hl, ?_, by omega⟩
    rw [hs, hk1]
    simp only [Spec.DirectSigner.bytesOf, Slice.set_val_eq, List.map_set] at hv ⊢
    rw [hv]
    have hA : (List.replicate k.val (0 : ℕ)).length = k.val := by simp
    rw [List.set_append_right _ _ (by rw [hA]), hA, Nat.sub_self,
      List.drop_eq_getElem_cons (by simp [Slice.length] at hlt' ⊢; omega), List.set_cons_zero,
      List.replicate_succ']
    simp only [List.append_assoc, List.singleton_append]
    rfl
  · rename_i hge
    have hge' : x.length ≤ k.val := by
      have : ¬ k.val < (Slice.len o).val := hge
      rw [Slice.len_val] at this; omega
    try simp only [WP.spec_ok]
    have hk' : k.val = x.length := by omega
    refine ⟨?_, hl⟩
    rw [hv, hk', List.drop_of_length_le (by simp [Spec.DirectSigner.bytesOf, Slice.length]),
      List.append_nil]

theorem clear_coefficients_ok (x : Slice Std.I16) : signing.clear_coefficients x ⦃ _ => True ⦄ := by
  unfold signing.clear_coefficients signing.clear_coefficients_loop
  apply loop.spec_decr_nat (fun p => x.length + 1 - p.2.val)
    (fun p => p.2.val ≤ x.length ∧ p.1.length = x.length) _ _ (x, 0#usize) ?_ ⟨by simp, rfl⟩
  rintro ⟨o, k⟩ ⟨hk, hl⟩
  dsimp only at hk hl ⊢
  unfold signing.clear_coefficients_loop.body
  dsimp only
  split
  · rename_i hlt
    have hlt' : k.val < x.length := by
      have : k.val < (Slice.len o).val := hlt
      rw [Slice.len_val] at this; omega
    step as ⟨s, hs⟩
    step as ⟨k1, hk1⟩
    exact ⟨by omega, by rw [hs]; simpa [Slice.length] using hl, by omega⟩
  · try simp only [WP.spec_ok]

theorem clear_words_ok (x : Slice signing.fixed.TreeWord) : signing.clear_words x ⦃ _ => True ⦄ := by
  unfold signing.clear_words signing.clear_words_loop
  apply loop.spec_decr_nat (fun p => x.length + 1 - p.2.val)
    (fun p => p.2.val ≤ x.length ∧ p.1.length = x.length) _ _ (x, 0#usize) ?_ ⟨by simp, rfl⟩
  rintro ⟨o, k⟩ ⟨hk, hl⟩
  dsimp only at hk hl ⊢
  unfold signing.clear_words_loop.body
  dsimp only
  split
  · rename_i hlt
    have hlt' : k.val < x.length := by
      have : k.val < (Slice.len o).val := hlt
      rw [Slice.len_val] at this; omega
    simp only [signing.fixed.TreeWord.Insts.CoreDefaultDefault.default, bind_ok]
    step as ⟨s, hs⟩
    step as ⟨k1, hk1⟩
    exact ⟨by omega, by rw [hs]; simpa [Slice.length] using hl, by omega⟩
  · try simp only [WP.spec_ok]

/-! ### `sign_buffers` -/

theorem encodeOpt_same (vals : List ℤ) (hv : FalconQ64.Math.Output.I16 vals) (o1 o2 : List ℕ)
    (h : o1.length = o2.length) : encodeOpt vals o1 = encodeOpt vals o2 := by
  rw [FalconQ64.Math.Output.Aux.encodeOpt_eq' vals o1 hv, FalconQ64.Math.Output.Aux.encodeOpt_eq' vals o2 hv, h]

theorem sigLength_val (t : Storage.ExpandedKey) (hin : Storage.InRange t) :
    Output.sigLength (Storage.degreeOf t.logn) = 41 + encCapacity (Storage.degreeOf t.logn) ∧
      (t.logn = 9 → Output.sigLength (Storage.degreeOf t.logn) = 666) ∧
      (t.logn = 10 → Output.sigLength (Storage.degreeOf t.logn) = 1280) := by
  rcases hin.1 with h | h <;> simp [h, Storage.degreeOf, Output.sigLength, encCapacity]

theorem usize_size : 2 ^ 32 ≤ Usize.size := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]

theorem n_val (key : signing.SigningKey) (t : Storage.ExpandedKey) (hin : Storage.InRange t)
    (hvl : key.logn.val = t.logn) (nn : Std.Usize)
    (hnn : nn.val = (1 <<< key.logn.val) % Usize.size) : nn.val = t.n := by
  have hsz := usize_size
  rw [hnn, hvl]; unfold Storage.ExpandedKey.n
  rcases hin.1 with h' | h' <;> rw [h'] <;> simp only [Nat.shiftLeft_eq] <;>
    rw [Nat.mod_eq_of_lt (by omega)] <;> simp

/-- **sign_buffers_spec**: `sign_buffers(key, mu, hedged, 0, signature, coefficients, words)`
splits the signature (header byte, salt, encoding) and the workspace (`z0`, `z1`, target, centers,
scratch, tree words), runs the attempt loop and, after an accepted attempt, writes the header
`0x30 + logn` and the encoding of `z1`; it returns `true` with the signature bytes when the call
result is a signature, and `false` when it is a failure. -/
theorem sign_buffers_spec (key : signing.SigningKey) (t : Storage.ExpandedKey)
    (hv : Spec.DirectSigner.KeyView key t) (hin : Storage.InRange t)
    (mu : Std.Array Std.U8 64#usize) (hedged : Std.Array Std.U8 40#usize)
    (signature : Slice Std.U8) (coefficients : Slice Std.I16) (words : Slice signing.fixed.TreeWord)
    (hsl : signature.length = Output.sigLength (Storage.degreeOf t.logn))
    (hcl : coefficients.length = 6 * t.n) (hwl : words.length = 2 * t.n)
    (expected : Option (List ℕ))
    (hloop : ∀ b, BufOK t.n b → signing.attempt_loop key mu hedged 0#u64 b ⦃ res =>
      (∀ x, res.2.2 x = x) ∧ BufOK t.n res.2.1 ∧
      (res.1 = true → finalResult t.logn res.2.1 = expected) ∧ (res.1 = false → expected = none) ⦄) :
    signing.SigningKey.sign_buffers key mu hedged 0#u64 signature coefficients words ⦃ r =>
      r.2.1.length = signature.length ∧
      (r.1 = true → expected = some (Spec.DirectSigner.bytesOf r.2.1.val)) ∧
      (r.1 = false → expected = none) ⦄ := by
  obtain ⟨hvl, -, hvd, -⟩ := hv
  have hnr := inRange_n t hin
  obtain ⟨hsig, h9, h10⟩ := sigLength_val t hin
  have hcap : 625 ≤ encCapacity (Storage.degreeOf t.logn) := by
    rcases hin.1 with h | h <;> simp [h, Storage.degreeOf, encCapacity]
  unfold signing.SigningKey.sign_buffers
  step as ⟨nn, hnn⟩
  · rw [hvl]; rcases hin.1 with h' | h' <;> rw [h'] <;>
      (rcases System.Platform.numBits_eq with h2 | h2 <;> simp [h2])
  have hnnv : nn.val = t.n := n_val key t hin hvl nn (by rw [hnn]; try rfl)
  step as ⟨p1_1, p1_2, sb, hp1a, hp1b, hp1c, hp1d, hsb⟩
  all_goals try omega
  step as ⟨p2_1, p2_2, sb1, hp2a, hp2b, hp2c, hp2d, hsb1⟩
  all_goals try omega
  step as ⟨p3_1, p3_2, sb2, hp3a, hp3b, hp3c, hp3d, hsb2⟩
  all_goals try omega
  step as ⟨p4_1, p4_2, sb3, hp4a, hp4b, hp4c, hp4d, hsb3⟩
  all_goals try omega
  step as ⟨p5_1, p5_2, sb4, hp5a, hp5b, hp5c, hp5d, hsb4⟩
  all_goals try omega
  step as ⟨p6_1, p6_2, sb5, hp6a, hp6b, hp6c, hp6d, hsb5⟩
  all_goals try omega
  step as ⟨p7_1, p7_2, sb6, hp7a, hp7b, hp7c, hp7d, hsb6⟩
  all_goals try omega
  have hbok : BufOK t.n
      { salt := p2_1, z0 := p3_1, z1 := p4_1, target := p5_1, cf := p6_1,
        ncf := p7_1, scratch := p7_2, words := words } := by
    refine ⟨hp2a, by rw [hp3a, hnnv], by rw [hp4a, hnnv], by rw [hp5a, hnnv], by rw [hp6a, hnnv],
      by rw [hp7a, hnnv], ?_, hwl⟩
    show p7_2.length = t.n
    rw [hp7b, hp6b, hp5b, hp4b, hp3b, hcl, hnnv]; omega
  step with hloop _ hbok as ⟨acc, b1, alb, hback, hb1, hacc1, hacc2⟩
  obtain ⟨hb1n, hb1z0, hb1z1, -, -, -, -, -⟩ := hb1
  have hbodyl : p2_2.length = encCapacity (Storage.degreeOf t.logn) := by
    rw [hp2b, hp1b, hsl, hsig]; omega
  split
  · rename_i hacc
    subst hacc
    simp only [lift, bind_ok]
    step as ⟨i1, hi1⟩
    step with Slice.update_spec as ⟨head1, hhead1⟩
    obtain ⟨o, body1, henc, hbl1, hm⟩ := encode_refines b1.z1 p2_2 (by rw [hb1z1]; rcases hnr with h | h <;> omega)
    rw [henc, bind_ok]
    show WP.spec (ok _) _
    rw [WP.spec_ok]
    dsimp only
    have hsalt' : (alb b1).salt = b1.salt := by rw [hback]
    rw [hsalt']
    have hfin := hacc1 rfl
    have hcl1 : ∀ s0 s1, s0.length = 1 → s1.length = signature.length - 1 →
        (sb (s0, s1)).val = s0.val ++ s1.val ∧ (sb (s0, s1)).length = signature.length :=
      fun s0 s1 h0 h1 => hsb s0 s1 (by rw [h0]; try rfl) h1
    have hl5 : (sb1 (b1.salt, body1)).val = b1.salt.val ++ body1.val ∧
        (sb1 (b1.salt, body1)).length = p1_2.length := hsb1 _ _ (by rw [hb1n]; try rfl)
          (by rw [hbl1, hp2b])
    have hh1 : head1.length = 1 := by rw [hhead1, Slice.set_length, hp1a]; try rfl
    obtain ⟨hsv, hsl'⟩ := hcl1 head1 (sb1 (b1.salt, body1)) hh1 (by rw [hl5.2, hp1b])
    refine ⟨hsl', ?_, ?_⟩
    · intro hsome
      have hos : o = some () := by
        cases o with
        | none => simp at hsome
        | some u => cases u; rfl
      have hI : FalconQ64.Math.Output.I16 (ivals b1.z1) := FalconQ64.Refine.DirectOutput.Aux.I16_iv b1.z1.val
      have hsame := encodeOpt_same (ivals b1.z1) hI (Spec.DirectSigner.bytesOf p2_2.val)
        (List.replicate (encCapacity (Storage.degreeOf t.logn)) 0)
        (by simp [Spec.DirectSigner.bytesOf, Slice.length] at hbodyl ⊢; exact hbodyl)
      rw [← hfin]
      unfold finalResult codeOutcome
      simp only []
      rw [← hsame]
      rw [hos] at hm
      split at hm
      · cases hm
      · rename_i bytes hE
        obtain ⟨-, hb⟩ := hm
        rw [show encodeOpt (ivals b1.z1) (Spec.DirectSigner.bytesOf p2_2.val) = some bytes from hE]
        try simp only []
        rw [hsv, hl5.1]
        simp only [Spec.DirectSigner.bytesOf, List.map_append, List.map_cons, List.map_nil,
          List.singleton_append]
        rw [hhead1, Slice.set_val_eq]
        obtain ⟨x0, hx0⟩ : ∃ x0, p1_1.val = [x0] := by
          have hl : p1_1.val.length = 1 := hp1a
          rcases h : p1_1.val with _ | ⟨x, _ | ⟨y, r⟩⟩
          · rw [h] at hl; simp at hl
          · exact ⟨x, rfl⟩
          · rw [h] at hl; simp at hl
        rw [hx0]
        have h0 : (0#usize : Std.Usize).val = 0 := by simp
        simp only [h0, List.set_cons_zero, List.map_cons, List.map_nil, List.singleton_append]
        rw [show i1.val = sigHeader t.logn by
          rw [hi1, UScalar.cast_val_eq]; simp only [UScalarTy.U8_numBits_eq]; rw [hvl]
          rcases hin.1 with h' | h' <;> rw [h'] <;> simp [sigHeader]]
        have hb' : body1.val.map (·.val) = bytes := hb
        rw [hb']
        simp only [List.cons_append]
    · intro hfalse
      have hon : o = none := by
        cases o with
        | none => rfl
        | some u => simp at hfalse
      rw [← hfin]
      unfold finalResult codeOutcome
      simp only []
      have hI : FalconQ64.Math.Output.I16 (ivals b1.z1) := FalconQ64.Refine.DirectOutput.Aux.I16_iv b1.z1.val
      rw [← encodeOpt_same (ivals b1.z1) hI (Spec.DirectSigner.bytesOf p2_2.val)
        (List.replicate (encCapacity (Storage.degreeOf t.logn)) 0)
        (by simp [Spec.DirectSigner.bytesOf, Slice.length] at hbodyl ⊢; exact hbodyl)]
      rw [hon] at hm
      split at hm
      · rename_i hE
        rw [show encodeOpt (ivals b1.z1) (Spec.DirectSigner.bytesOf p2_2.val) = none from hE]
      · exact absurd hm.1 (by simp)
  · rename_i hacc
    have hacc' : acc = false := by simpa using hacc
    subst hacc'
    simp only [WP.spec_ok]
    have hsalt' : (alb b1).salt = b1.salt := by rw [hback]
    rw [hsalt']
    have hl5 : (sb1 (b1.salt, p2_2)).length = p1_2.length :=
      (hsb1 _ _ (by rw [hb1n]; try rfl) hp2b).2
    refine ⟨(hsb p1_1 (sb1 (b1.salt, p2_2)) hp1a (by rw [hl5, hp1b])).2,
      (fun h => by cases h), fun _ => hacc2 rfl⟩

/-! ### `sign_in_domain` -/

/-- The Spec inputs of a call: the stored hashes of the record, the context, message, entropy
and domain bytes. -/
def signInput (t : Storage.ExpandedKey) (ctx msg seed : Slice Std.U8)
    (domain : Std.Array Std.U8 8#usize) : SignInput :=
  ⟨t.hashPub, t.seed, Spec.DirectSigner.bytesOf ctx.val, Spec.DirectSigner.bytesOf msg.val,
    Spec.DirectSigner.bytesOf seed.val, Spec.DirectSigner.bytesOf domain.val⟩

theorem setSlice_zero {α : Type} (s s' : List α) (h : s'.length ≤ s.length) :
    s.setSlice! 0 s' = s' ++ s.drop s'.length := by
  unfold List.setSlice!
  simp [Nat.min_eq_left h, List.take_of_length_le]

/-- **sid_triple**: the call `sign_in_domain(key, ctx, msg, seed, domain, 0, out, work)` on an
output of at least `sigLength` bytes and a workspace of the key's degree, given a triple for
`sign_buffers` with the call's `mu` and `hedged` on the split buffers: the signature area of `out`
holds the call result (`callOut`). -/
theorem sid_triple (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : Spec.DirectSigner.KeyView key t)
    (hin : Storage.InRange t)
    (ctx msg seed : Slice Std.U8) (domain : Std.Array Std.U8 8#usize) (hctx : ctx.length < 256)
    (out : Slice Std.U8) (work : signing.SignWorkspace)
    (hout : Output.sigLength (Storage.degreeOf t.logn) ≤ out.length)
    (hww : work.words.val.length = 2 * t.n) (hwc : work.coefficients.val.length = 6 * t.n)
    (expected : Option (List ℕ))
    (hbuf : ∀ (mu' : Std.Array Std.U8 64#usize) (hedged' : Std.Array Std.U8 40#usize)
      (signature : Slice Std.U8) (coefficients : Slice Std.I16) (words : Slice signing.fixed.TreeWord),
      Spec.DirectSigner.bytesOf mu'.val = (signInput t ctx msg seed domain).mu X →
      Spec.DirectSigner.bytesOf hedged'.val = (signInput t ctx msg seed domain).hedged X →
      signature.length = Output.sigLength (Storage.degreeOf t.logn) →
      coefficients.length = 6 * t.n → words.length = 2 * t.n →
      signing.SigningKey.sign_buffers key mu' hedged' 0#u64 signature coefficients words ⦃ r =>
        r.2.1.length = signature.length ∧
        (r.1 = true → expected = some (Spec.DirectSigner.bytesOf r.2.1.val)) ∧
        (r.1 = false → expected = none) ⦄) :
    signing.SigningKey.sign_in_domain key ctx msg seed domain 0#u64 out work ⦃ res =>
      Spec.DirectSigner.callOut (Output.sigLength (Storage.degreeOf t.logn)) expected res.1
        (Spec.DirectSigner.bytesOf out.val) (Spec.DirectSigner.bytesOf res.2.1.val) ⦄ := by
  obtain ⟨hvl, hvc, hvd, hvh, -, -, -, hvhp, hvseed⟩ := hv
  have hlog : t.logn = 9 ∨ t.logn = 10 := hin.1
  have hnr := inRange_n t hin
  obtain ⟨hsig, h9, h10⟩ := sigLength_val t hin
  set len := Output.sigLength (Storage.degreeOf t.logn) with hlen
  unfold signing.SigningKey.sign_in_domain
  step as ⟨nn, hnn⟩
  · rw [hvl]; rcases hin.1 with h' | h' <;> rw [h'] <;>
      (rcases System.Platform.numBits_eq with h2 | h2 <;> simp [h2])
  have hnnv : nn.val = t.n := n_val key t hin hvl nn (by rw [hnn]; try rfl)
  have hsl : ∃ v : Std.Usize, signing.signature_len key.logn = ok (some v) ∧ v.val = len := by
    unfold signing.signature_len
    rcases hlog with h' | h'
    · refine ⟨666#usize, ?_, by rw [h9 h']; rfl⟩
      rw [hvl, h']; rfl
    · refine ⟨1280#usize, ?_, by rw [h10 h']; rfl⟩
      rw [hvl, h']; rfl
  obtain ⟨val, hsv, hval⟩ := hsl
  rw [hsv]
  simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  have c1 : ¬ (Slice.len out < val) := by
    intro h; have : (Slice.len out).val < val.val := h; rw [Slice.len_val, hval] at this; omega
  rw [if_neg c1]
  step as ⟨i2, hi2⟩
  have c2 : ¬ ((alloc.vec.Vec.len work.words != i2) = true) := by
    rw [bne_iff_ne, not_not]; apply UScalar.eq_of_val_eq
    rw [hi2, hnnv]; simpa [alloc.vec.Vec.len] using hww
  rw [if_neg c2]
  step as ⟨i4, hi4⟩
  have c3 : ¬ ((alloc.vec.Vec.len work.coefficients != i4) = true) := by
    rw [bne_iff_ne, not_not]; apply UScalar.eq_of_val_eq
    rw [hi4, hnnv]; simpa [alloc.vec.Vec.len] using hwc
  rw [if_neg c3]
  have c4 : ¬ (Slice.len ctx > 255#usize) := by
    intro h; have : 255 < (Slice.len ctx).val := h; rw [Slice.len_val] at this; omega
  rw [if_neg c4]
  simp only [lift, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index,
    bind_ok]
  have hcl' : (UScalar.cast UScalarTy.U8 ctx.len).val = ctx.length := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.U8_numBits_eq, Slice.len_val]
    simp only [Slice.length] at hctx ⊢; omega
  set I := signInput t ctx msg seed domain with hI
  step with xof_spec X hX as ⟨sr, hsr⟩
  have e1 : ((Array.make 4#usize [key.hashed_public.to_slice,
      (Array.make 2#usize [0#u8, UScalar.cast UScalarTy.U8 ctx.len]).to_slice, ctx, msg]).to_slice.val.flatMap
      fun p => Spec.DirectSigner.bytesOf p.val) = I.hashPub ++ [0, I.ctx.length] ++ I.ctx ++ I.msg := by
    simp only [hI, signInput]
    simp only [Array.to_slice, Array.make, Slice.from_val, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    simp [Spec.DirectSigner.bytesOf, hcl', List.append_assoc] at hvhp ⊢
    exact hvhp
  rw [e1] at hsr
  dsimp only [Array.to_slice_mut]
  step with read_spec sr _ hsr as ⟨sr', s4, hl4, hb4, _⟩
  have hl4' : s4.val.length = 64 := by simpa [Array.to_slice] using hl4
  have hmu : Spec.DirectSigner.bytesOf s4.val = I.mu X := by
    simpa [Array.to_slice, SignInput.mu] using hb4
  have hmu' : Spec.DirectSigner.bytesOf ((Array.repeat 64#usize 0#u8).from_slice s4).val = I.mu X := by
    rw [Array.from_slice_val _ _ (by simp [hl4'])]; exact hmu
  step with xof_spec X hX as ⟨sr1, hsr1⟩
  have e2 : ((Array.make 4#usize [domain.to_slice, key.hashed_fg.to_slice,
      ((Array.repeat 64#usize 0#u8).from_slice s4).to_slice, seed]).to_slice.val.flatMap
      fun p => Spec.DirectSigner.bytesOf p.val) = I.domain ++ I.hashFg ++ I.mu X ++ I.entropy := by
    simp only [Array.to_slice, Array.make, Array.from_val, Slice.from_val, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rw [show Spec.DirectSigner.bytesOf (Array.repeat 64#usize 0#u8 |>.from_slice s4).val = I.mu X from hmu']
    simp [hI, signInput, hvseed, List.append_assoc]
  rw [e2] at hsr1
  step with read_spec sr1 _ hsr1 as ⟨sr1', s10, hl10, hb10, _⟩
  have hl10' : s10.val.length = 40 := by simpa [Array.to_slice] using hl10
  have hhe : Spec.DirectSigner.bytesOf ((Array.repeat 40#usize 0#u8).from_slice s10).val = I.hedged X := by
    rw [Array.from_slice_val _ _ (by simp [hl10'])]
    simpa [Array.to_slice, SignInput.hedged] using hb10
  have hvl' : val.val ≤ out.length := by rw [hval]; exact hout
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec as ⟨s11, imb, hs11, hs11l, himb⟩
  simp only [alloc.vec.Vec.deref_mut]
  step with hbuf _ _ s11 work.coefficients.slice work.words.slice hmu' hhe (by rw [hs11l, hval])
    (by simp only [Slice.length]; exact hwc) (by simp only [Slice.length]; exact hww) as
    ⟨written, s14, s15, s16, hs14l, hw1, hw2⟩
  step with clear_bytes_spec as ⟨s17, _, _⟩
  step with clear_coefficients_ok as ⟨s19, _⟩
  step with clear_words_ok as ⟨s21, _⟩
  have hbo : (Spec.DirectSigner.bytesOf out.val).length = out.length := by
    simp [Spec.DirectSigner.bytesOf, Slice.length]
  split
  · rename_i hwr
    simp only [WP.spec_ok]
    have hl14 : s14.val.length = len := by rw [← Slice.length, hs14l, hs11l, hval]
    have hset : Spec.DirectSigner.bytesOf (imb s14).val =
        Spec.DirectSigner.bytesOf s14.val ++ (Spec.DirectSigner.bytesOf out.val).drop len := by
      rw [himb, setSlice_zero _ _ (by rw [hl14]; simp only [Slice.length] at hout; omega)]
      simp [Spec.DirectSigner.bytesOf, hl14, List.map_drop]
    have hb14l : (Spec.DirectSigner.bytesOf s14.val).length = len := by
      simp [Spec.DirectSigner.bytesOf, hl14]
    refine ⟨?_, ?_⟩
    · rw [hset, List.drop_left' hb14l]
    · rw [hw1 hwr]
      refine ⟨by simp [hval], ?_⟩
      rw [hset, List.take_left' hb14l]
  · rename_i hwr
    have hwr' : written = false := by simpa using hwr
    have hexp := hw2 hwr'
    have hl14 : s14.val.length = len := by rw [← Slice.length, hs14l, hs11l, hval]
    have hset : (imb s14).val = s14.val ++ out.val.drop len := by
      rw [himb, setSlice_zero _ _ (by rw [hl14]; simp only [Slice.length] at hout; omega), hl14]
    have hout1l : (imb s14).length = out.length := by
      simp only [Slice.length]; rw [hset]; simp [hl14]; simp only [Slice.length] at hout; omega
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec as
      ⟨s22, imb1, hs22, hs22l, himb1⟩
    step with clear_bytes_spec as ⟨s23, hs23, hs23l⟩
    try simp only [WP.spec_ok]
    have hl23 : s23.val.length = len := by rw [← Slice.length, hs23l, hs22l, hval]
    have hz : Spec.DirectSigner.bytesOf (imb1 s23).val =
        List.replicate len 0 ++ (Spec.DirectSigner.bytesOf out.val).drop len := by
      rw [himb1, setSlice_zero _ _ (by rw [hl23, hset]; simp [hl14])]
      rw [hl23, hset, List.drop_left' hl14]
      simp only [Spec.DirectSigner.bytesOf, List.map_append, List.map_drop]
      have : s23.val.map (·.val) = List.replicate len 0 := by
        have h := hs23; rw [hs22l, hval] at h; exact h
      rw [this]
    rw [hexp]
    have hrl : (List.replicate len (0 : ℕ)).length = len := List.length_replicate
    refine ⟨?_, rfl, ?_⟩
    · rw [hz, List.drop_left' hrl]
    · rw [hz, List.take_left' hrl]

/-! ### The per-attempt transcript (clause (1)) -/

theorem callResults_append : ∀ a b : List CandidateOutcome,
    callResults (a ++ b) = callResults a ++ callResults b
  | [], b => rfl
  | .retry :: a, b => by
    simp only [List.cons_append, callResults]
    exact callResults_append a b
  | .accept sig :: a, b => by
    simp only [List.cons_append, callResults, callResults_append a b]
  | .arithmeticFailure :: a, b => by
    simp only [List.cons_append, callResults, callResults_append a b]

theorem callResults_replicate (m : ℕ) : callResults (List.replicate m .retry) = [] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ]; exact ih

theorem callResults_cons_ne (o : CandidateOutcome) (ho : o ≠ .retry) :
    ∃ r, ∀ l, callResults (o :: l) = r :: callResults l := by
  cases o with
  | retry => exact absurd rfl ho
  | accept sig => exact ⟨some sig, fun l => rfl⟩
  | arithmeticFailure => exact ⟨none, fun l => rfl⟩

theorem attemptIndex_snoc_retry (H : List CandidateOutcome) :
    attemptIndex (H ++ [.retry]) = attemptIndex H + 1 := by
  simp [attemptIndex, List.reverse_append, List.takeWhile_cons]

theorem attemptIndex_snoc_ne (H : List CandidateOutcome) (o : CandidateOutcome) (ho : o ≠ .retry) :
    attemptIndex (H ++ [o]) = 0 := by
  simp [attemptIndex, List.reverse_append, List.takeWhile_cons, ho]

theorem attemptIndex_append_replicate (H : List CandidateOutcome) (hH : attemptIndex H = 0) :
    ∀ i, attemptIndex (H ++ List.replicate i .retry) = i
  | 0 => by simpa using hH
  | i + 1 => by
    rw [List.replicate_succ', ← List.append_assoc, attemptIndex_snoc_retry,
      attemptIndex_append_replicate H hH i]

theorem nil_or_snoc {α : Type} (l : List α) : l = [] ∨ ∃ L b, l = L ++ [b] := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    right
    rcases ih with rfl | ⟨L, b, rfl⟩
    · exact ⟨[], x, rfl⟩
    · exact ⟨x :: L, b, rfl⟩

theorem attemptIndex_cons_zero (x : CandidateOutcome) (A : List CandidateOutcome)
    (hA : attemptIndex A = 0) (h : A ≠ [] ∨ x ≠ .retry) : attemptIndex (x :: A) = 0 := by
  rcases nil_or_snoc A with rfl | ⟨A', a, rfl⟩
  · rcases h with h | h
    · exact absurd rfl h
    · simpa using attemptIndex_snoc_ne [] x h
  · have ha : a ≠ .retry := by
      intro hr; subst hr; rw [attemptIndex_snoc_retry] at hA; omega
    rw [← List.cons_append]
    exact attemptIndex_snoc_ne _ a ha

/-- **split_call**: call `j` of an attempt list `os` occupies a block `retry^m, o` (`o ≠ retry`)
after a prefix `A` that ends a call (`attemptIndex A = 0`) and holds the first `j` call results. -/
theorem split_call : ∀ (os : List CandidateOutcome) (j : ℕ), j < (callResults os).length →
    ∃ (A : List CandidateOutcome) (m : ℕ) (o : CandidateOutcome) (B : List CandidateOutcome),
      os = A ++ (List.replicate m .retry ++ o :: B) ∧ o ≠ .retry ∧ attemptIndex A = 0 ∧
      callResults A = (callResults os).take j ∧
      ∃ r, (callResults os)[j]? = some r ∧ callResults [o] = [r]
  | [], j, hj => by simp [callResults] at hj
  | x :: os, j, hj => by
    by_cases hx : x = .retry
    · subst hx
      have hj' : j < (callResults os).length := by simpa [callResults] using hj
      obtain ⟨A, m, o, B, he, ho, hA, hc, r, hr, hro⟩ := split_call os j hj'
      by_cases hA0 : A = []
      · subst hA0
        refine ⟨[], m + 1, o, B, ?_, ho, rfl, by simpa [callResults] using hc, r,
          by simpa [callResults] using hr, hro⟩
        simp only [List.nil_append] at he ⊢
        rw [he, List.replicate_succ]
        rfl
      · refine ⟨.retry :: A, m, o, B, by rw [he]; rfl, ho,
          attemptIndex_cons_zero _ A hA (Or.inl hA0), by simpa [callResults] using hc, r,
          by simpa [callResults] using hr, hro⟩
    · obtain ⟨r0, hr0⟩ := callResults_cons_ne x hx
      rw [hr0] at hj
      cases j with
      | zero =>
        refine ⟨[], 0, x, os, by simp, hx, rfl, by simp [callResults], r0, by rw [hr0]; rfl, ?_⟩
        rw [hr0]; rfl
      | succ j' =>
        have hj' : j' < (callResults os).length := by simpa using hj
        obtain ⟨A, m, o, B, he, ho, hA, hc, r, hr, hro⟩ := split_call os j' hj'
        refine ⟨x :: A, m, o, B, by rw [he]; rfl, ho,
          attemptIndex_cons_zero x A hA (Or.inr hx), ?_, r, ?_, hro⟩
        · rw [hr0, hr0, hc]; rfl
        · rw [hr0]; simpa using hr

theorem take_split {α : Type} (A : List α) (R : α) (m : ℕ) (o : α) (B : List α) (k : ℕ)
    (hk : k ≤ m) :
    (A ++ (List.replicate m R ++ o :: B)).take (A.length + k) = A ++ List.replicate k R := by
  rw [List.take_length_add_append, List.take_append, List.take_replicate, Nat.min_eq_left hk,
    List.length_replicate, Nat.sub_eq_zero_of_le hk, List.take_zero, List.append_nil]

theorem get_split {α : Type} (A : List α) (R : α) (m : ℕ) (o : α) (B : List α) (k : ℕ)
    (hk : k ≤ m) :
    (A ++ (List.replicate m R ++ o :: B))[A.length + k]? = some (if k < m then R else o) := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · have hkm : k = m := by omega
    subst hkm
    rw [List.getElem?_append_right (by simp)]
    simp

/-- **attemptTranscript_steps**: for a request rule that always gives a context, a defined
strict per-attempt transcript of `N` attempts has length `N`, and attempt `p` reads the pseudorandom stream
`tps[p]`: its salt has a modelled target and the direct attempt on the rest of the pseudorandom stream completes
with outcome `os[p]`. -/
theorem attemptTranscript_steps (S : Tables) (t : Storage.ExpandedKey)
    (req : List CandidateOutcome → Option AttemptCtx) (hreq : ∀ hist, ∃ ctx, req hist = some ctx) :
    ∀ (N : ℕ) (hist : List CandidateOutcome) (tps : List (List ℕ)) (os : List CandidateOutcome),
      directAttemptTranscript S t req .retry none N hist tps = some os →
      os.length = N ∧ ∀ p (hp : p < os.length), ∃ T, tps[p]? = some T ∧
        ∃ ctx, req (hist ++ os.take p) = some ctx ∧ ∃ st, ctx (T.take saltLen) = some st ∧
          ∃ rest, directStreamAttempt S t st (T.drop saltLen) = .done os[p] rest := by
  intro N
  induction N with
  | zero =>
    intro hist tps os h
    simp only [directAttemptTranscript, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun p hp => absurd hp (by simp)⟩
  | succ N ih =>
    intro hist tps os h
    obtain ⟨ctx, hq⟩ := hreq hist
    simp only [directAttemptTranscript, hq] at h
    rcases hc : ctx ((tps.headD []).take saltLen) with _ | st
    · rw [hc] at h; simp at h
    · rw [hc] at h
      simp only at h
      rcases ha : directStreamAttempt S t st ((tps.headD []).drop saltLen) with ⟨o, rest⟩ | _ | _
      · rw [ha] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨os', h', rfl⟩ := h
        obtain ⟨hlen, hsteps⟩ := ih (hist ++ [o]) tps.tail os' h'
        have htps : tps ≠ [] := by
          rintro rfl
          simp only [List.headD_nil, List.drop_nil] at ha
          exact directStreamAttempt_nil_ne_done S t st o rest ha
        refine ⟨by simp [hlen], fun p hp => ?_⟩
        cases p with
        | zero =>
          refine ⟨tps.headD [], ?_, ctx, by simpa using hq, st, hc, rest, by simpa using ha⟩
          cases tps with
          | nil => exact absurd rfl htps
          | cons a l => rfl
        | succ p =>
          have hp' : p < os'.length := by simpa using hp
          obtain ⟨T, hT, ctx', hq', st', hc', rest', ha'⟩ := hsteps p hp'
          refine ⟨T, ?_, ctx', ?_, st', hc', rest', by simpa using ha'⟩
          · cases tps with
            | nil => exact absurd rfl htps
            | cons a l => simpa using hT
          · simpa [List.append_assoc] using hq'
      · rw [ha] at h; simp at h
      · rw [ha] at h; simp at h

/-- **direct_code_transcript** (clause (1) of `theorem5_direct_rust`, deterministic part): on a key
read by `from_prepared` from a record `t` with `SignerSetup` for the code's tables
(`Spec.DirectSigner.KeyView`, `RawFG`), under the SHAKE hypotheses and the walk refinement, if the
strict per-attempt transcript of `N < 2^64` attempts on the pseudorandom streams `tps` is `os`, the attempts'
pseudorandom streams are their SHAKE256 outputs (`StreamModel`) and no attempt has an exceptional coordinate
(`AttemptsRegular`), then every finished call `j` of the code writes the `j`-th call result
of `os` into the signature area of its output buffer (`callOut`). -/
theorem direct_code_transcript (hwalk : direct_walk_refines_supported)
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : Spec.DirectSigner.ClearOk)
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : Spec.DirectSigner.KeyView key t)
    (hraw : FalconQ64.Refine.RawFG key t) {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ}
    {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (domain : Std.Array Std.U8 8#usize) (adv : Adversary)
    (hctx : ∀ outs, (adv.next outs).1.length < 256) (K N : ℕ) :
    ∀ (L : ℕ) (tps : List (List ℕ)) (os : List CandidateOutcome), N < 2 ^ 64 →
      directAttemptTranscript directCodeTables t (codeReq X t (Spec.DirectSigner.bytesOf domain.val) adv K)
        .retry none N [] tps = some os →
      StreamModel X t (Spec.DirectSigner.bytesOf domain.val) adv L os tps →
      Spec.DirectSigner.AttemptsRegular directCodeTables t
        (codeReq X t (Spec.DirectSigner.bytesOf domain.val) adv K) tps os →
      ∀ j (hj : j < (callResults os).length) (ctx msg seed out : Slice Std.U8)
        (work : signing.SignWorkspace),
        Spec.DirectSigner.bytesOf ctx.val = (adv.next ((callResults os).take j)).1 →
        Spec.DirectSigner.bytesOf msg.val = (adv.next ((callResults os).take j)).2 →
        Spec.DirectSigner.bytesOf seed.val = adv.ent j →
        Output.sigLength (Storage.degreeOf t.logn) ≤ out.length →
        work.words.val.length = 2 * t.n → work.coefficients.val.length = 6 * t.n →
        ∃ res out' work',
          signing.SigningKey.sign_in_domain key ctx msg seed domain 0#u64 out work =
            ok (res, out', work') ∧
          Spec.DirectSigner.callOut (Output.sigLength (Storage.degreeOf t.logn)) (callResults os)[j] res
            (Spec.DirectSigner.bytesOf out.val) (Spec.DirectSigner.bytesOf out'.val) := by
  intro L tps os hN hos hmodel hregs j hj ctx msg seed out work hcx hmg hsd hout hww hwc
  have hin := hS.guarantee.in_range
  obtain ⟨hlen, hsteps⟩ := attemptTranscript_steps directCodeTables t
    (codeReq X t (Spec.DirectSigner.bytesOf domain.val) adv K) (fun hist => ⟨_, rfl⟩) N [] tps os hos
  obtain ⟨A, m, o, B, hsplit, ho, hA, hcA, r, hr, hro⟩ := split_call os j hj
  have hr' : r = (callResults os)[j] := by
    rw [List.getElem?_eq_getElem hj] at hr; exact (Option.some.inj hr).symm
  set I := callInput t (Spec.DirectSigner.bytesOf domain.val) adv ((callResults os).take j) with hIdef
  have hI : signInput t ctx msg seed domain = I := by
    rw [hIdef]
    unfold signInput callInput
    rw [hcx, hmg, hsd, List.length_take, Nat.min_eq_left hj.le]
  have hctx' : ctx.length < 256 := by
    have h1 := hctx ((callResults os).take j)
    rw [← hcx] at h1
    simpa [Spec.DirectSigner.bytesOf, Slice.length] using h1
  have hosl : os.length = A.length + (m + 1 + B.length) := by
    rw [hsplit]; simp only [List.length_append, List.length_replicate, List.length_cons]; omega
  have hk : ∀ k ≤ m, ∃ tg, attemptTarget X t K I ((attemptStreamPrefix X I k L).take saltLen) = some tg ∧
      (∃ rest, directStreamAttempt directCodeTables t tg ((attemptStreamPrefix X I k L).drop saltLen) =
        .done (if k < m then .retry else o) rest) ∧
      Spec.DirectSigner.directStreamRegular directCodeTables t tg ((attemptStreamPrefix X I k L).drop saltLen) := by
    intro k hkm
    have hp : A.length + k < os.length := by omega
    obtain ⟨T, hT, ctx', hctx'', st, hst, rest, hd⟩ := hsteps (A.length + k) hp
    have hreg := hregs (A.length + k) hp T hT ctx' (by simpa using hctx'') st hst
    have htake : os.take (A.length + k) = A ++ List.replicate k .retry := by
      rw [hsplit]; exact take_split A .retry m o B k hkm
    have hget : os[A.length + k] = if k < m then .retry else o := by
      have e := get_split A CandidateOutcome.retry m o B k hkm
      rw [← hsplit, List.getElem?_eq_getElem hp] at e
      exact Option.some.inj e
    have hcr : callResults (A ++ List.replicate k .retry) = (callResults os).take j := by
      rw [callResults_append, callResults_replicate, List.append_nil, hcA]
    simp only [codeReq, List.nil_append, htake, hcr, Option.some.injEq] at hctx''
    rw [← hIdef] at hctx''
    obtain ⟨hTlen, hTj⟩ := List.getElem?_eq_some_iff.1 hT
    have hmod := hmodel (A.length + k) hTlen
    rw [htake, hcr, attemptIndex_append_replicate A hA k, hTj, ← hIdef] at hmod
    rw [← hctx''] at hst
    refine ⟨st, by rw [hmod]; exact hst, ⟨rest, ?_⟩, by rw [hmod]; exact hreg⟩
    rw [hmod, ← hget]
    exact hd
  have hm : m + 1 < 2 ^ 64 := by omega
  have hexp : callResults [o] = [(callResults os)[j]] := by rw [← hr']; exact hro
  have htriple := sid_triple X hX key t hv hin ctx msg seed domain hctx' out work hout hww hwc
    ((callResults os)[j])
    (fun mu' hedged' sig coeffs words hmu hhe hsl hcl hwl => by
      rw [hI] at hmu hhe
      exact sign_buffers_spec key t hv hin mu' hedged' sig coeffs words hsl hcl hwl _
        (fun b hb => attempt_loop_spec hwalk X hX hclear key t hv hraw hS mu' hedged' I hmu hhe K L o
          ho _ hexp m hm hk b hb))
  obtain ⟨⟨res, out', work'⟩, hres, hp⟩ := FalconQ64.Refine.exists_ok_of_spec htriple
  exact ⟨res, out', work', hres, hp⟩

/-- **Clause (1) of `theorem5_direct_rust`** on the key of the code: for a key-domain input,
`prepare_key_q64` returns a record `t` that `from_prepared` reads as `key`, and for every
adversary the code's call outputs are the call results of the per-attempt transcript (regular
attempts, `callOut`). The hypotheses are those of `theorem5_direct_rust` plus the walk refinement
`direct_walk_refines_supported` (`Refine.DirectWalkInst`). -/
theorem theorem5_direct_clause1 (hwalk : direct_walk_refines_supported)
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : Spec.DirectSigner.ClearOk)
    (hP : Spec.DirectSigner.ShakeRefines (Spec.DirectSigner.prepXof X))
    (raw : Slice Std.U8) {n : ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
    (hE : KeyDomain.Encoded n (Spec.DirectSigner.bytesOf raw.val) f g F) (hM : KeyDomain.Matching n f g h)
    (hK : KeyDomain.KeyCond n f g F G)
    (hH : KeyDomain.storedHash n (Spec.DirectSigner.bytesOf raw.val) =
      Spec.DirectSigner.prepXof X (KeyDomain.encodePublic (KeyDomain.logn n) (List.ofFn h)) 64)
    (domain : Std.Array Std.U8 8#usize) (adv : Adversary)
    (hctx : ∀ outs, (adv.next outs).1.length < 256) (K N : ℕ) :
    ∃ v t key, preparation.prepare_key_q64 raw = ok (some v) ∧
      Spec.DirectSigner.bytesOf v.val = Storage.encode t ∧
      (∀ s : Slice Std.U8, s.val = v.val → signing.SigningKey.from_prepared s = ok (some key)) ∧
      (∀ (L : ℕ) (tps : List (List ℕ)) (os : List CandidateOutcome), N < 2 ^ 64 →
        directAttemptTranscript directCodeTables t
          (codeReq X t (Spec.DirectSigner.bytesOf domain.val) adv K) .retry none N [] tps = some os →
        StreamModel X t (Spec.DirectSigner.bytesOf domain.val) adv L os tps →
        Spec.DirectSigner.AttemptsRegular directCodeTables t
          (codeReq X t (Spec.DirectSigner.bytesOf domain.val) adv K) tps os →
        ∀ j (hj : j < (callResults os).length) (ctx msg seed out : Slice Std.U8)
          (work : signing.SignWorkspace),
          Spec.DirectSigner.bytesOf ctx.val = (adv.next ((callResults os).take j)).1 →
          Spec.DirectSigner.bytesOf msg.val = (adv.next ((callResults os).take j)).2 →
          Spec.DirectSigner.bytesOf seed.val = adv.ent j →
          Output.sigLength (Storage.degreeOf t.logn) ≤ out.length →
          work.words.val.length = 2 * t.n → work.coefficients.val.length = 6 * t.n →
          ∃ res out' work',
            signing.SigningKey.sign_in_domain key ctx msg seed domain 0#u64 out work =
              ok (res, out', work') ∧
            Spec.DirectSigner.callOut (Output.sigLength (Storage.degreeOf t.logn)) (callResults os)[j] res
              (Spec.DirectSigner.bytesOf out.val) (Spec.DirectSigner.bytesOf out'.val)) := by
  obtain ⟨v, t, key, hr, hv, hfrom, hkv, hraw, hS⟩ :=
    FalconQ64.Refine.DirectSetup.prepare_signerSetup_key (Spec.DirectSigner.prepXof X) hP raw
      hE hM hK hH
  exact ⟨v, t, key, hr, hv, hfrom,
    direct_code_transcript hwalk X hX hclear key t hkv hraw hS domain adv hctx K N⟩

end FalconQ64.Refine.DirectOutput

/-! ### Check: the statement proved is clause (1) of `theorem5_direct_rust` verbatim -/

namespace FalconQ64.Refine.Clause1

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap rangeFails)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.KeyDomain (Poly)

/-- `theorem5_direct_rust` (`Spec/DirectSigner.lean`) with conjuncts (2)-(4) removed; the text of
the remaining part is copied verbatim (same `open`s as `Spec/DirectSigner.lean`). -/
def theorem5_direct_rust_clause1 : Prop :=
  ∀ (X : List ℕ → ℕ → ℕ), XofStreams X → ClearOk → ShakeRefines (prepXof X) →
  ∀ (raw : Slice Std.U8) {n : ℕ} {f g F G : Poly n}
    {h : Fin n → ℕ},
    KeyDomain.Encoded n (bytesOf raw.val) f g F → KeyDomain.Matching n f g h →
    KeyDomain.KeyCond n f g F G →
    KeyDomain.storedHash n (bytesOf raw.val) =
      prepXof X (KeyDomain.encodePublic (KeyDomain.logn n) (List.ofFn h)) 64 →
  ∀ (domain : Std.Array Std.U8 8#usize) (adv : Adversary), (∀ outs, (adv.next outs).1.length < 256) →
  ∀ (K N r : ℕ), N < 2 ^ 64 →
    ∃ v t key, preparation.prepare_key_q64 raw = ok (some v) ∧
      bytesOf v.val = Storage.encode t ∧
      (∀ s : Slice Std.U8, s.val = v.val → signing.SigningKey.from_prepared s = ok (some key)) ∧
      -- (1) the code's calls are the call results of the per-attempt transcript
      (∀ (L : ℕ) (tps : List (List ℕ)) (os : List CandidateOutcome),
        directAttemptTranscript directCodeTables t (codeReq X t (bytesOf domain.val) adv K) .retry
          none N [] tps = some os →
        StreamModel X t (bytesOf domain.val) adv L os tps →
        AttemptsRegular directCodeTables t (codeReq X t (bytesOf domain.val) adv K) tps os →
        ∀ j (hj : j < (callResults os).length) (ctx msg seed out : Slice Std.U8)
          (work : signing.SignWorkspace),
          bytesOf ctx.val = (adv.next ((callResults os).take j)).1 →
          bytesOf msg.val = (adv.next ((callResults os).take j)).2 →
          bytesOf seed.val = adv.ent j →
          Output.sigLength (Storage.degreeOf t.logn) ≤ out.length →
          work.words.val.length = 2 * t.n → work.coefficients.val.length = 6 * t.n →
          ∃ res out' work',
            signing.SigningKey.sign_in_domain key ctx msg seed domain 0#u64 out work =
              ok (res, out', work') ∧
            callOut (Output.sigLength (Storage.degreeOf t.logn)) (callResults os)[j] res
              (bytesOf out.val) (bytesOf out'.val))

/-- **Clause (1) of `theorem5_direct_rust`**, under the walk refinement `direct_walk_refines_supported`. -/
theorem theorem5_direct_rust_clause1_of_walk (hwalk : direct_walk_refines_supported) :
    theorem5_direct_rust_clause1 := by
  intro X hX hclear hP raw n f g F G h hE hM hK hH domain adv hctx K N r hN
  obtain ⟨v, t, key, h1, h2, h3, h4⟩ := FalconQ64.Refine.DirectOutput.theorem5_direct_clause1 hwalk X
    hX hclear hP raw hE hM hK hH domain adv hctx K N
  exact ⟨v, t, key, h1, h2, h3, fun L tps os => h4 L tps os hN⟩

/-- **Clause (1) of `theorem5_direct_rust`**, with the walk refinement
`Refine.DirectWalkInst.direct_walk_refines_supported_holds`. -/
theorem theorem5_direct_rust_clause1_holds : theorem5_direct_rust_clause1 :=
  theorem5_direct_rust_clause1_of_walk
    FalconQ64.Refine.DirectWalkInst.direct_walk_refines_supported_holds

end FalconQ64.Refine.Clause1
