/-
Spec level: the pseudorandom stream ↔ transcript connection of the SamplerZAC signer (`Spec/DirectModel.lean`)
through ONE fixed-length candidate per attempt.

With `C = directStreamLen n = 376 · (2n/128)` (3008 / 6016 bytes):
* `evalCandidate S t st u`: the outcome of one candidate as a function of one byte string `u` of
  length `C`, block by block: block `b` is `Block376.ofList (u.drop (376 b))` and its 128 outputs
  are `liftZ H (runBlock deg (polOf H) blk)` (`DirectTransfer.polOf`: stored leaf word and both
  center words of each pair; `liftZ`: offsets to virtual integers), `H` the outputs of the earlier
  blocks; then the common output map `candidateMap` (range check of every visited center,
  reconstruction, gates, encoding).
* (1) `directStreamAttempt_eval` (deterministic): `|u| = C → directStreamAttempt S t st (u ++ rest) =
  .done (evalCandidate S t st u) rest`: exactly `C` bytes are consumed, 376 at every 128th draw
  (`directDraw`), the rest is untouched. There is no guard path in the oracle: `directDraw` draws
  and consumes at every visit whatever the center is (Rust masks a bad center, still draws and
  records it); the range check of all centers is applied at the end by `candidateMap`
  (`arithmeticFailure`).
* (2) `evalCandidate_dist`: `(streamDist C).map (evalCandidate S t st) = attQd S t st`, from the block
  form of the physical execution, `DirectBlockDist.uniform_block_dist_holds`,
  `DirectTransfer.qBlock_eq` and `DirectTransfer.distQd_blocks` (no new probabilistic walk).
* (3) `attempt_transcript_dist`: one independent uniform pseudorandom stream per attempt
  (`Math.Theorem5.callStreams N (saltLen + C + r)`). An attempt's pseudorandom stream splits into a uniform salt
  (first `saltLen` bytes) and an independent uniform remainder; the target is read from the call
  context at the salt, and one candidate reads the next `C` bytes. A salt without modelled target
  is a rejected attempt. Hence `attemptOut_dist`: the outcome of an attempt on its pseudorandom stream has the distribution
  `saltAtt (attQd S t) ctx`, and the attempt transcript `directAttemptTranscript … (some .retry)`
  has exactly the distribution `(transcriptDist req (saltAtt (attQd S t)) pad N).map some`, for every
  request rule with call contexts; `req = none` pads without reading a pseudorandom stream.
  `transcript_clause2` is clause (2) of `theorem5_direct_rust` at spec level (padding `.retry`).

Not here: the Rust refinement (`sign_in_domain` executes `directStreamAttempt`, clause (1) of
`theorem5_direct_rust`) and the SHAKE correspondence (`DirectSigner.StreamModel`), which stays
separate from the stream distribution.
-/
import FalconQ64.Math.CandidateStream

set_option autoImplicit false

namespace FalconQ64.Math.DirectCandidate

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.DirectSigner
open FalconQ64.Math.DirectTransfer
open FalconQ64.Math.StreamWalk (leafSlot leafC0 leafC1 leafOut nodeTL nodeOut driveTree_zero_eq
  driveTree_succ_eq)
open scoped ENNReal

/-! ### Driven traversals: the sequence of oracle calls -/

section Trace

variable {α σ : Type} (A : Arith α) (n : ℕ)

/-- A successful driven subtree is a chain of `2^(k+1)` oracle calls, at the slots and centers of
its visits, answering its drawn integers. -/
theorem driveTree_trace (tree : Bool) (res : ℕ → ℤ) (draw : σ → ℕ → α → Draw σ) (dv : Visit α)
    (k : ℕ) : ∀ (d p : ℕ) (t : WalkPoly α) (s s' : σ) (out : SubOut α) (zs : List ℤ),
      driveTree A n tree res draw k d p t s = .ok out zs s' →
      ∃ ss : ℕ → σ, ss 0 = s ∧ ss (2 ^ (k + 1)) = s' ∧ ∀ j < 2 ^ (k + 1),
        draw (ss j) (out.visits.getD j dv).slot (out.visits.getD j dv).center =
          .ok (zs.getD j 0) (ss (j + 1)) := by
  induction k with
  | zero =>
    intro d p t s s' out zs h
    rw [driveTree_zero_eq] at h
    rcases h0 : draw s (leafSlot n tree p) (leafC0 A n res p t) with ⟨z0, s1⟩ | _ | _ <;>
      rw [h0] at h <;> try (simp at h; done)
    dsimp only at h
    rcases h1 : draw s1 (leafSlot n tree p) (leafC1 A n res p t) with ⟨z1, s2⟩ | _ | _ <;>
      rw [h1] at h <;> try (simp at h; done)
    dsimp only at h
    cases h
    refine ⟨fun j => if j = 0 then s else if j = 1 then s1 else s', by simp, by simp,
      fun j hj => ?_⟩
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · simpa [leafOut] using h0
    · simpa [leafOut] using h1
  | succ k ih =>
    intro d p t s s' out zs h
    rw [driveTree_succ_eq] at h
    rcases hr : driveTree A n tree res draw k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2 s with
      ⟨R, zR, s1⟩ | _ | _ <;> rw [hr] at h <;> try (simp at h; done)
    dsimp only at h
    rcases hl : driveTree A n tree res draw k (d + 1) (2 * p) (nodeTL A tree k d p t R) s1 with
      ⟨L, zL, s2⟩ | _ | _ <;> rw [hl] at h <;> try (simp at h; done)
    dsimp only at h
    cases h
    obtain ⟨a1, a2⟩ := FalconQ64.Math.Walk.driveTree_len A n tree res draw _ _ _ _ _ _ _ _ hr
    obtain ⟨ssR, hR0, hR1, hRs⟩ := ih _ _ _ _ _ _ _ hr
    obtain ⟨ssL, hL0, hL1, hLs⟩ := ih _ _ _ _ _ _ _ hl
    have h2 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    have hpos : 0 < 2 ^ (k + 1) := by positivity
    refine ⟨fun j => if j < 2 ^ (k + 1) then ssR j else ssL (j - 2 ^ (k + 1)), ?_, ?_,
      fun j hj => ?_⟩
    · show (if 0 < 2 ^ (k + 1) then ssR 0 else ssL (0 - 2 ^ (k + 1))) = s
      rw [ite_eq_left hpos, hR0]
    · show (if 2 ^ (k + 1 + 1) < 2 ^ (k + 1) then ssR (2 ^ (k + 1 + 1))
        else ssL (2 ^ (k + 1 + 1) - 2 ^ (k + 1))) = s'
      rw [ite_eq_right (by omega), show 2 ^ (k + 1 + 1) - 2 ^ (k + 1) = 2 ^ (k + 1) by omega, hL1]
    · show draw (if j < 2 ^ (k + 1) then ssR j else ssL (j - 2 ^ (k + 1)))
          ((R.visits ++ L.visits).getD j dv).slot ((R.visits ++ L.visits).getD j dv).center =
        .ok ((zR ++ zL).getD j 0)
          (if j + 1 < 2 ^ (k + 1) then ssR (j + 1) else ssL (j + 1 - 2 ^ (k + 1)))
      by_cases hj1 : j < 2 ^ (k + 1)
      · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega), ite_eq_left hj1]
        by_cases hj2 : j + 1 < 2 ^ (k + 1)
        · rw [ite_eq_left hj2]; exact hRs j hj1
        · have e : j + 1 = 2 ^ (k + 1) := by omega
          rw [ite_eq_right hj2, show j + 1 - 2 ^ (k + 1) = 0 by omega, hL0, ← hR1, ← e]
          exact hRs j hj1
      · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
          a1, a2, ite_eq_right hj1, ite_eq_right (by omega),
          show j + 1 - 2 ^ (k + 1) = (j - 2 ^ (k + 1)) + 1 by omega]
        exact hLs _ (by omega)

/-- A successful driven traversal is a chain of `2n` oracle calls at the slots and centers of its
visits (traversal order), answering its drawn integers. -/
theorem drive_trace (L : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target) (draw : σ → ℕ → α → Draw σ)
    (s s' : σ) (out : WalkOut α) (zs : List ℤ) (h : drive A n tg draw s = .ok out zs s') :
    ∃ ss : ℕ → σ, ss 0 = s ∧ ss (2 * n) = s' ∧ ∀ i < 2 * n,
      draw (ss i) ((out.visits n).getD i ⟨0, 0, A.zero⟩).slot
        ((out.visits n).getD i ⟨0, 0, A.zero⟩).center = .ok (zs.getD i 0) (ss (i + 1)) := by
  obtain ⟨hL', -⟩ := FalconQ64.Math.Walk.mw_leafLevel L n hn
  have e : 2 ^ (leafLevel n + 1) = n := by rw [hL', ← hn]
  unfold drive at h
  rcases hr : driveTree A n true tg.a1 draw (leafLevel n) 0 0 (fun _ => A.zero) s with
    ⟨R, zR, s1⟩ | _ | _ <;> rw [hr] at h <;> try (simp at h; done)
  dsimp only at h
  rcases hl : driveTree A n false tg.a0 draw (leafLevel n) 0 0 (A.rootMul R.ret) s1 with
    ⟨Lt, zL, s2⟩ | _ | _ <;> rw [hl] at h <;> try (simp at h; done)
  dsimp only at h
  cases h
  obtain ⟨a1, a2⟩ := FalconQ64.Math.Walk.driveTree_len A n true tg.a1 draw _ _ _ _ _ _ _ _ hr
  rw [e] at a1 a2
  obtain ⟨ssR, hR0, hR1, hRs⟩ := driveTree_trace A n true tg.a1 draw ⟨0, 0, A.zero⟩ _ _ _ _ _ _ _ _ hr
  obtain ⟨ssL, hL0, hL1, hLs⟩ := driveTree_trace A n false tg.a0 draw ⟨0, 0, A.zero⟩ _ _ _ _ _ _ _ _ hl
  rw [e] at hR1 hRs hL1 hLs
  have hpos : 0 < n := by rw [hn]; positivity
  refine ⟨fun i => if i < n then ssR i else ssL (i - n), ?_, ?_, fun i hi => ?_⟩
  · show (if 0 < n then ssR 0 else ssL (0 - n)) = s
    rw [ite_eq_left hpos, hR0]
  · show (if 2 * n < n then ssR (2 * n) else ssL (2 * n - n)) = s'
    rw [ite_eq_right (by omega), show 2 * n - n = n by omega, hL1]
  · show draw (if i < n then ssR i else ssL (i - n))
        ((R.visits.map (fun v : Visit α => { v with coord := n + v.coord }) ++ Lt.visits).getD i
          ⟨0, 0, A.zero⟩).slot
        ((R.visits.map (fun v : Visit α => { v with coord := n + v.coord }) ++ Lt.visits).getD i
          ⟨0, 0, A.zero⟩).center =
      .ok ((zR ++ zL).getD i 0) (if i + 1 < n then ssR (i + 1) else ssL (i + 1 - n))
    by_cases hi1 : i < n
    · rw [List.getD_append _ _ _ _ (by simp [a2, hi1]), List.getD_append _ _ _ _ (by omega),
        ite_eq_left hi1, (StreamWalk.k3_getD_shift R.visits n i _).1, (StreamWalk.k3_getD_shift R.visits n i _).2]
      by_cases hi2 : i + 1 < n
      · rw [ite_eq_left hi2]; exact hRs i hi1
      · have e' : i + 1 = n := by omega
        rw [ite_eq_right hi2, show i + 1 - n = 0 by omega, hL0, ← hR1, ← e']
        exact hRs i hi1
    · rw [List.getD_append_right _ _ _ _ (by simp [a2]; omega),
        List.getD_append_right _ _ _ _ (by omega), List.length_map, a1, a2, ite_eq_right hi1,
        ite_eq_right (by omega), show i + 1 - n = (i - n) + 1 by omega]
      exact hLs _ (by omega)

/-- An oracle that answers from every good state below the bound, moving the counter by one,
lets the subtree succeed. -/
theorem driveTree_ok_of (tree : Bool) (res : ℕ → ℤ) (draw : σ → ℕ → α → Draw σ) (cnt : σ → ℕ)
    (G : σ → Prop) (bound : ℕ)
    (hstep : ∀ s slot c, G s → cnt s < bound →
      ∃ z s', draw s slot c = .ok z s' ∧ G s' ∧ cnt s' = cnt s + 1) (k : ℕ) :
    ∀ (d p : ℕ) (t : WalkPoly α) (s : σ), G s → cnt s + 2 ^ (k + 1) ≤ bound →
      ∃ out zs s', driveTree A n tree res draw k d p t s = .ok out zs s' ∧ G s' ∧
        cnt s' = cnt s + 2 ^ (k + 1) := by
  induction k with
  | zero =>
    intro d p t s hG hb
    simp only [zero_add, pow_one] at hb ⊢
    obtain ⟨z0, s1, h0, hG1, hc1⟩ := hstep s (leafSlot n tree p) (leafC0 A n res p t) hG (by omega)
    obtain ⟨z1, s2, h1, hG2, hc2⟩ := hstep s1 (leafSlot n tree p) (leafC1 A n res p t) hG1 (by omega)
    refine ⟨leafOut A n tree res p t z0 z1, [z0, z1], s2, ?_, hG2, by omega⟩
    rw [driveTree_zero_eq, h0]
    dsimp only
    rw [h1]
  | succ k ih =>
    intro d p t s hG hb
    have h2 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    have hk0 : 0 < 2 ^ k := by positivity
    have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    obtain ⟨R, zR, s1, hr, hG1, hc1⟩ := ih (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2 s hG
      (by omega)
    obtain ⟨L, zL, s2, hl, hG2, hc2⟩ := ih (d + 1) (2 * p) (nodeTL A tree k d p t R) s1 hG1
      (by omega)
    refine ⟨nodeOut A tree k d p t R L, zR ++ zL, s2, ?_, hG2, by omega⟩
    rw [driveTree_succ_eq, hr]
    dsimp only
    rw [hl]

theorem drive_ok_of (L : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target) (draw : σ → ℕ → α → Draw σ)
    (cnt : σ → ℕ) (G : σ → Prop) (bound : ℕ)
    (hstep : ∀ s slot c, G s → cnt s < bound →
      ∃ z s', draw s slot c = .ok z s' ∧ G s' ∧ cnt s' = cnt s + 1)
    (s : σ) (hG : G s) (hb : cnt s + 2 * n ≤ bound) :
    ∃ out zs s', drive A n tg draw s = .ok out zs s' ∧ G s' ∧ cnt s' = cnt s + 2 * n := by
  obtain ⟨hL', -⟩ := FalconQ64.Math.Walk.mw_leafLevel L n hn
  have e : 2 ^ (leafLevel n + 1) = n := by rw [hL', ← hn]
  obtain ⟨R, zR, s1, hr, hG1, hc1⟩ := driveTree_ok_of A n true tg.a1 draw cnt G bound hstep
    (leafLevel n) 0 0 (fun _ => A.zero) s hG (by omega)
  obtain ⟨Lt, zL, s2, hl, hG2, hc2⟩ := driveTree_ok_of A n false tg.a0 draw cnt G bound hstep
    (leafLevel n) 0 0 (A.rootMul R.ret) s1 hG1 (by omega)
  refine ⟨{ right := R, leftIn := A.rootMul R.ret, left := Lt }, zR ++ zL, s2, ?_, hG2, by omega⟩
  unfold drive
  rw [hr]
  dsimp only
  rw [hl]

end Trace

/-! ### The candidate as a function of one byte string -/

open FalconQ64.Math.CandidateDist (fxCenter)

section Candidate

variable (S : Tables) (t : Storage.ExpandedKey)

/-- Block `b` of a candidate string: its bytes `376 b … 376 b + 375` (`Block376.ofList`). -/
def blockAt (u : List ℕ) (b : ℕ) : Block376 := Block376.ofList (u.drop (blockBytes * b))

/-- The 128 virtual integers of one block after the outputs `H` of the earlier blocks: the block
distribution's pure run `runBlock` under the candidate's in-block policy `polOf H`, lifted by `liftZ H`
(offset `r ↦ ⌊c/2^64⌋ + r` at the computed center `c`). -/
noncomputable def blockOut (tg : Target) (H : List ℤ) (blk : Block376) : List ℤ :=
  liftZ S t tg H (runBlock (Storage.degreeOf t.logn) (polOf S t tg H) blk)

/-- `H` followed by the outputs of `B` blocks read from `u` (block by block, 376 bytes each). -/
noncomputable def candFrom (tg : Target) : ℕ → List ℤ → List ℕ → List ℤ :=
  CandidateStream.runBlocks (bytes := blockBytes) (blockOut S t tg)

/-- Blocks per candidate `2n/128` (8 or 16 blocks, `directStreamLen n = 376 · candBlocks n`). -/
def candBlocks (n : ℕ) : ℕ := 2 * n / positions

/-- The `2n` virtual integers of one candidate read from the string `u`. -/
noncomputable def candPath (tg : Target) (u : List ℕ) : List ℤ :=
  candFrom S t tg (candBlocks t.n) [] u

/-- **The outcome of one candidate as a function of one byte string `u`** (only the first
`directStreamLen t.n` bytes matter): the candidate's virtual integers, then the common output map
(range check of every visited center → `arithmeticFailure`; reconstruction, gates, encoding →
`retry` / `accept`). -/
noncomputable def evalCandidate (st : SignTarget) (u : List ℕ) : CandidateOutcome :=
  candidateMap S t st (candPath S t st.tg u)

theorem blockOut_length (tg : Target) (H : List ℤ) (blk : Block376) :
    (blockOut S t tg H blk).length = positions := by
  unfold blockOut liftZ
  rw [liftL_length, runBlock_length]
  rfl

theorem candFrom_snoc (tg : Target) (b : ℕ) : ∀ (H : List ℤ) (u : List ℕ),
    candFrom S t tg (b + 1) H u = candFrom S t tg b H u ++
      blockOut S t tg (candFrom S t tg b H u) (blockAt u b) :=
  CandidateStream.runBlocks_snoc (bytes := blockBytes) (blockOut S t tg) b

/-! #### One call of the oracle on a candidate string -/

/-- Number of blocks read before draw `i` of a candidate (`⌈i/128⌉`). -/
def blocksRead (i : ℕ) : ℕ := (i + (positions - 1)) / positions

/-- The oracle state during a candidate read from `u ++ rest`: the unread stream is `rest` behind the
unread blocks of `u`; inside a block the current block is block `count / 128` of `u`. -/
def CandInv (u rest : List ℕ) (s : DirectState) : Prop :=
  s.stream = u.drop (blockBytes * blocksRead s.count) ++ rest ∧
    (s.count % positions ≠ 0 → s.block = blockAt u (s.count / positions))

theorem ofList_take_append (l r : List ℕ) (h : blockBytes ≤ l.length) :
    Block376.ofList ((l ++ r).take blockBytes) = Block376.ofList l :=
  CandidateStream.ofList_take_append l r h

/-- Answer of `directDraw` (offset relative to `⌊c/2^64⌋`, counter after the draw) on a candidate
string: draw `count mod 128` of block `count / 128`, the counter reset at a fresh block. -/
def drawResult (deg : Degree) (leaves u : List ℕ) (s : DirectState) (slot : ℕ) (c : ℤ) : ℤ × ℕ :=
  one deg (c % 2 ^ 64).toNat (prefixOf (blockAt u (s.count / positions)) (s.count % positions))
    (scaledSquareOf (leaves.getD slot 0)) (scaleOf (leaves.getD slot 0))
    (blockAt u (s.count / positions)) (if s.count % positions = 0 then 0 else s.used)

/-- **One oracle call** on `u ++ rest`, `|u| = 376 B`, before the end of the candidate: it never
gets stuck; at a fresh block it reads exactly the next 376 bytes of `u`. -/
theorem directDraw_step (deg : Degree) (leaves u rest : List ℕ) (B : ℕ)
    (hu : u.length = blockBytes * B)
    (s : DirectState) (hs : CandInv u rest s) (hc : s.count < positions * B) (slot : ℕ) (c : ℤ) :
    directDraw deg leaves s slot c = .ok (c / 2 ^ 64 + (drawResult deg leaves u s slot c).1)
      ⟨u.drop (blockBytes * blocksRead (s.count + 1)) ++ rest, blockAt u (s.count / positions),
        (drawResult deg leaves u s slot c).2, s.count + 1⟩ := by
  obtain ⟨hcond, hb, hr⟩ := CandidateStream.read_step (p := positions) (by decide)
    u rest B hu s.count hc s.stream s.block hs.1 hs.2
  change (if s.count % positions = 0 then Block376.ofList (s.stream.take blockBytes) else s.block) =
    blockAt u (s.count / positions) at hb
  unfold directDraw drawResult
  dsimp only
  rw [ite_eq_right hcond, hb, hr]
  rfl

theorem candInv_step (u rest : List ℕ) (s : DirectState) (r : ℕ) :
    CandInv u rest ⟨u.drop (blockBytes * blocksRead (s.count + 1)) ++ rest,
      blockAt u (s.count / positions), r, s.count + 1⟩ := by
  refine ⟨rfl, fun h => ?_⟩
  show blockAt u (s.count / positions) = blockAt u ((s.count + 1) / positions)
  congr 1
  simp only [positions] at h ⊢
  omega

/-! #### The physical candidate is the block-wise candidate -/

/-- Answer of draw `i` of a candidate as a function of the drawn integers `zs` (for the center),
the counters `usd` and the string `u`. -/
noncomputable def physOne (tg : Target) (u : List ℕ) (zs : List ℤ) (usd : ℕ → ℕ) (i : ℕ) :
    ℤ × ℕ :=
  one (Storage.degreeOf t.logn) (fxCenter S t tg (zs.take i) % 2 ^ 64).toNat (prefixOf (blockAt u (i / positions))
      (i % positions))
    (scaledSquareOf (t.leaves.getD (stepSlot t.n i) 0)) (scaleOf (t.leaves.getD (stepSlot t.n i) 0))
    (blockAt u (i / positions)) (if i % positions = 0 then 0 else usd i)

theorem fxCenter_pair' (tg : Target) (L : ℕ) (hL : t.n = 2 ^ (L + 1)) (hh hh' : List ℤ)
    (hl : hh.length = hh'.length) (hlt : hh.length < 2 * t.n)
    (hag : ∀ j < hh.length - hh.length % 2, hh.getD j 0 = hh'.getD j 0) :
    fxCenter S t tg hh = fxCenter S t tg hh' := by
  unfold CandidateDist.fxCenter
  rw [← hl]
  show ((walk (fxArith S t) t.n tg fun j => hh.getD j 0).centers t.n).getD hh.length
      (fxArith S t).zero =
    ((walk (fxArith S t) t.n tg fun j => hh'.getD j 0).centers t.n).getD hh.length
      (fxArith S t).zero
  unfold WalkOut.centers
  have hd : (fxArith S t).zero = (⟨0, 0, (fxArith S t).zero⟩ : Visit ℤ).center := rfl
  rw [hd, List.getD_map, List.getD_map,
    walk_visit_pair (fxArith S t) L t.n hL tg _ _ hh.length hlt hag]

/-- The center of visit `i` of the traversal on `zs` is `fxCenter` of the first `i` integers. -/
theorem visit_center_eq (tg : Target) (L : ℕ) (hL : t.n = 2 ^ (L + 1)) (zs : List ℤ) (i : ℕ)
    (hi : i < 2 * t.n) (hil : i ≤ zs.length) :
    (((walk (fxArith S t) t.n tg fun j => zs.getD j 0).visits t.n).getD i
      ⟨0, 0, (fxArith S t).zero⟩).center = fxCenter S t tg (zs.take i) := by
  unfold CandidateDist.fxCenter
  rw [List.length_take, min_eq_left hil]
  show _ = ((walk (fxArith S t) t.n tg fun j => (zs.take i).getD j 0).centers t.n).getD i
    (fxArith S t).zero
  rw [StreamWalk.k3_centers_getD, FalconQ64.Math.Walk.walk_center_prefix (fxArith S t) L t.n hL tg _ _ i
    hi (fun j hj => (StreamWalk.k3_getD_take zs i j hj).symm)]

/-- The fixed-point walk of either sampler succeeds when its state
invariant guarantees one more draw. At every index the actual slot is the
public step slot, and the actual center is the center of the sampled prefix. -/
theorem drive_candidate_trace {σ : Type} (tg : Target) (L : ℕ) (hL : t.n = 2 ^ (L + 1))
    (draw : σ → ℕ → ℤ → Draw σ) (cnt : σ → ℕ) (G : σ → Prop)
    (hstep : ∀ s slot c, G s → cnt s < 2 * t.n →
      ∃ z s', draw s slot c = .ok z s' ∧ G s' ∧ cnt s' = cnt s + 1)
    (start : σ) (h0 : G start) (hc0 : cnt start = 0) :
    ∃ out zs s', ∃ ss : ℕ → σ,
      drive (fxArith S t) t.n tg draw start = .ok out zs s' ∧ G s' ∧
      cnt s' = cnt start + 2 * t.n ∧ zs.length = 2 * t.n ∧
      (∀ i ≤ 2 * t.n, cnt (ss i) = i ∧ G (ss i)) ∧
      (∀ i < 2 * t.n, draw (ss i) (stepSlot t.n i) (fxCenter S t tg (zs.take i)) =
        .ok (zs.getD i 0) (ss (i + 1))) := by
  obtain ⟨out, zs, s', hd, hG, hcnt⟩ := drive_ok_of (fxArith S t) t.n L hL tg
    draw cnt G (2 * t.n) hstep start h0 (by rw [hc0, Nat.zero_add])
  obtain ⟨hzl, hwalk⟩ :=
    FalconQ64.Math.Walk.virtual_walk_recurrence (fxArith S t) L t.n hL tg _ _ _ _ _ hd
  obtain ⟨ss, hs0, -, hss⟩ := drive_trace (fxArith S t) t.n L hL tg draw _ _ _ _ hd
  rw [← hwalk] at hss
  obtain ⟨-, hcoord⟩ :=
    FalconQ64.Math.Walk.walk_visit_coords (fxArith S t) L t.n hL tg (fun i => zs.getD i 0)
  have hj : ∀ i < 2 * t.n, draw (ss i) (stepSlot t.n i) (fxCenter S t tg (zs.take i)) =
      .ok (zs.getD i 0) (ss (i + 1)) := by
    intro i hi
    have ht := hss i hi
    rw [(hcoord i hi).2, visit_center_eq S t tg L hL zs i hi (by omega)] at ht
    exact ht
  refine ⟨out, zs, s', ss, hd, hG, hcnt, hzl, ?_, hj⟩
  · intro i
    induction i with
    | zero => intro _; rw [hs0]; exact ⟨hc0, h0⟩
    | succ i ih =>
      intro hi
      obtain ⟨hc, hI⟩ := ih (by omega)
      obtain ⟨_, _, he, hI', hc'⟩ := hstep (ss i) (stepSlot t.n i)
        (fxCenter S t tg (zs.take i)) hI (by omega)
      rw [(Draw.ok.inj ((hj i (by omega)).symm.trans he)).2]
      exact ⟨by rw [hc', hc], hI'⟩

theorem take_succ_getD (zs : List ℤ) (i : ℕ) (hi : i < zs.length) :
    zs.take (i + 1) = zs.take i ++ [zs.getD i 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  rfl

/-- Both members of a leaf pair use the same stored width. The second
center is fixed before either member of that pair has been drawn. -/
theorem pair_context (tg : Target) (L : ℕ) (hL : t.n = 2 ^ (L + 1))
    (zs : List ℤ) (hzl : zs.length = 2 * t.n) (i : ℕ)
    (hi : i + 1 < 2 * t.n) (heven : i % 2 = 0)
    (H prev : List ℤ) (hist : zs.take i = H ++ liftZ S t tg H prev) :
    polOf S t tg H prev = ⟨t.leaves.getD (stepSlot t.n i) 0,
      (fxCenter S t tg (zs.take i) % 2 ^ 64).toNat,
      (fxCenter S t tg (zs.take (i + 1)) % 2 ^ 64).toNat⟩ ∧
    stepSlot t.n (i + 1) = stepSlot t.n i := by
  have hlen : H.length + prev.length = i := by
    have e := congrArg List.length hist
    rw [List.length_take, hzl, min_eq_left (by omega), List.length_append, liftZ, liftL_length] at e
    exact e.symm
  have hcen : fxCenter S t tg (zs.take (i + 1)) = fxCenter S t tg (zs.take i ++ [0]) := by
    refine fxCenter_pair' S t tg L hL _ _ (by simp; omega) (by simp; omega) fun j hj => ?_
    simp only [List.length_take, hzl] at hj
    have hj' : j < i := by omega
    rw [StreamWalk.k3_getD_take _ _ _ (by omega), List.getD_append _ _ _ _ (by simp; omega),
      StreamWalk.k3_getD_take _ _ _ hj']
  constructor
  · unfold polOf
    rw [ite_eq_left (by omega), hlen, ← hist, hcen]
  · have hev : t.n % 2 = 0 := by rw [hL, pow_succ]; omega
    rw [← stepSlot_pair t.n (i + 1) hev]
    congr 1
    omega

/-- Lifting two successive offsets gives the next two virtual integers. -/
theorem take_pair (tg : Target) (zs : List ℤ) (i : ℕ) (hi : i + 1 < zs.length)
    (H prev : List ℤ) (hist : zs.take i = H ++ liftZ S t tg H prev)
    (a b : ℤ) (ha : zs.getD i 0 = fxCenter S t tg (zs.take i) / 2 ^ 64 + a)
    (hb : zs.getD (i + 1) 0 = fxCenter S t tg (zs.take (i + 1)) / 2 ^ 64 + b) :
    zs.take (i + 1 + 1) = H ++ liftZ S t tg H (prev ++ [a, b]) := by
  have e0 : zs.getD i 0 = stepZ S t tg (H ++ liftZ S t tg H prev) a := by
    rw [ha, ← hist]; rfl
  have hs : zs.take (i + 1) = H ++ liftZ S t tg H (prev ++ [a]) := by
    rw [take_succ_getD zs i (by omega), hist, e0]
    simp only [liftZ, liftL_append, List.append_assoc]
  have e1 : zs.getD (i + 1) 0 = stepZ S t tg (H ++ liftZ S t tg H (prev ++ [a])) b := by
    rw [hb, ← hs]; rfl
  rw [take_succ_getD zs (i + 1) hi, hs, e1, show prev ++ [a, b] = (prev ++ [a]) ++ [b] by simp]
  rw [liftZ, liftL_append (stepZ S t tg) H (prev ++ [a]), List.append_assoc]

/-- **Block form of the physical candidate**: integers `zs` produced draw by draw (`physOne`) are
the block-wise candidate `candFrom`: block `b` gives `liftZ H (runBlock (polOf H) (blockAt u b))`. -/
theorem zs_eq_candFrom (tg : Target) (L B : ℕ) (hL : t.n = 2 ^ (L + 1))
    (hB : 2 * t.n = positions * B) (u : List ℕ) (zs : List ℤ) (hzl : zs.length = 2 * t.n)
    (usd : ℕ → ℕ)
    (hz : ∀ i < 2 * t.n, zs.getD i 0 = fxCenter S t tg (zs.take i) / 2 ^ 64 +
      (physOne S t tg u zs usd i).1 ∧ usd (i + 1) = (physOne S t tg u zs usd i).2) :
    zs = candFrom S t tg B [] u := by
  have hp : positions = 128 := rfl
  have hblocks : ∀ b ≤ B, zs.take (positions * b) = candFrom S t tg b [] u := by
    intro b
    induction b with
    | zero => intro _; simp [candFrom, CandidateStream.runBlocks]
    | succ b ihb =>
      intro hb
      rw [candFrom_snoc, ← ihb (by omega)]
      obtain ⟨H, hH⟩ : ∃ H, H = zs.take (positions * b) := ⟨_, rfl⟩
      rw [← hH]
      have hHl : H.length = positions * b := by
        rw [hH, List.length_take, hzl]
        apply min_eq_left
        rw [hB]
        exact Nat.mul_le_mul_left _ (by omega)
      have hpair : ∀ m ≤ 64, zs.take (positions * b + 2 * m) =
          H ++ liftZ S t tg H (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).1 ∧
          (0 < m → usd (positions * b + 2 * m) = (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).2) := by
        intro m
        induction m with
        | zero => intro _; simp [runSteps, liftZ, liftL, hH]
        | succ m ihm =>
          intro hm
          obtain ⟨ih1, ih2⟩ := ihm (by omega)
          obtain ⟨i, hi⟩ : ∃ i, i = positions * b + 2 * m := ⟨_, rfl⟩
          rw [← hi] at ih1 ih2
          have hi2 : i + 1 < 2 * t.n := by rw [hB, hi, hp] at *; omega
          have hdiv : i / positions = b := by rw [hi, hp]; omega
          have hmod : i % positions = 2 * m := by rw [hi, hp]; omega
          have hdiv1 : (i + 1) / positions = b := by rw [hi, hp]; omega
          have hmod1 : (i + 1) % positions = 2 * m + 1 := by rw [hi, hp]; omega
          obtain ⟨prev, hprev⟩ : ∃ prev, prev = (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).1 :=
            ⟨_, rfl⟩
          obtain ⟨U, hUd⟩ : ∃ U, U = (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).2 := ⟨_, rfl⟩
          rw [← hprev] at ih1
          rw [← hUd] at ih2
          have hU : (if i % positions = 0 then 0 else usd i) = U := by
            rw [hmod]
            rcases Nat.eq_zero_or_pos m with h0 | h0
            · subst h0; rw [hUd]; rfl
            · rw [ite_eq_right (by omega), ih2 h0]
          obtain ⟨hπ, hslot⟩ := pair_context S t tg L hL zs hzl i hi2
            (by rw [hi, hp]; omega) H prev ih1
          obtain ⟨hz0, hu0⟩ := hz i (by omega)
          obtain ⟨hz1, hu1⟩ := hz (i + 1) hi2
          have hm64 : m < 64 := by omega
          have hphys0 : physOne S t tg u zs usd i = one (Storage.degreeOf t.logn)
              (polOf S t tg H prev).c0
              (prefixOf (blockAt u b) (2 * (m % 64))) (scaledSquareOf (polOf S t tg H prev).isigma)
              (scaleOf (polOf S t tg H prev).isigma) (blockAt u b) U := by
            rw [hπ]
            unfold physOne
            dsimp only
            rw [hU, hdiv, hmod, Nat.mod_eq_of_lt hm64]
          have hphys1 : physOne S t tg u zs usd (i + 1) = one (Storage.degreeOf t.logn)
              (polOf S t tg H prev).c1
              (prefixOf (blockAt u b) (2 * (m % 64) + 1))
              (scaledSquareOf (polOf S t tg H prev).isigma)
              (scaleOf (polOf S t tg H prev).isigma) (blockAt u b)
              (physOne S t tg u zs usd i).2 := by
            rw [hπ]
            unfold physOne
            dsimp only
            rw [ite_eq_right (by rw [hmod1]; omega), hu0, hdiv1, hmod1, Nat.mod_eq_of_lt hm64, hslot]
            rfl
          have htake2 := take_pair S t tg zs i (by omega) H prev ih1 _ _ hz0 hz1
          have hpairEq : pair (Storage.degreeOf t.logn) (polOf S t tg H prev).isigma (polOf S t tg H prev).c0
              (polOf S t tg H prev).c1 m (blockAt u b) U =
              (((physOne S t tg u zs usd i).1, (physOne S t tg u zs usd (i + 1)).1),
                (physOne S t tg u zs usd (i + 1)).2) := by
            unfold pair
            dsimp only
            rw [← hphys0, ← hphys1]
          have hrs : runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) (m + 1) =
              (prev ++ [(physOne S t tg u zs usd i).1, (physOne S t tg u zs usd (i + 1)).1],
                (physOne S t tg u zs usd (i + 1)).2) := by
            show ((runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).1 ++
                [(pair (Storage.degreeOf t.logn) (polOf S t tg H (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).1).isigma
                  (polOf S t tg H (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).1).c0
                  (polOf S t tg H (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).1).c1 m (blockAt u b)
                  (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).2).1.1,
                 (pair (Storage.degreeOf t.logn) (polOf S t tg H (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).1).isigma
                  (polOf S t tg H (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).1).c0
                  (polOf S t tg H (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).1).c1 m (blockAt u b)
                  (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).2).1.2],
                (pair (Storage.degreeOf t.logn) (polOf S t tg H (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).1).isigma
                  (polOf S t tg H (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).1).c0
                  (polOf S t tg H (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).1).c1 m (blockAt u b)
                  (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m).2).2) = _
            rw [← hprev, ← hUd, hpairEq]
          refine ⟨?_, fun _ => ?_⟩
          · rw [show positions * b + 2 * (m + 1) = i + 1 + 1 by omega, htake2, hrs]
          · rw [show positions * b + 2 * (m + 1) = i + 1 + 1 by omega, hu1, hrs]
      obtain ⟨h1, -⟩ := hpair 64 le_rfl
      unfold blockOut runBlock
      rw [show positions * (b + 1) = positions * b + 2 * 64 by rw [hp]; ring, h1]
  rw [← hblocks B le_rfl, List.take_of_length_le (by rw [hzl, hB])]

/-- A full sampler pseudorandom stream drives the candidate path and leaves the residual bytes. -/
theorem directStreamAttempt_path (hn : t.n = 512 ∨ t.n = 1024) (st : SignTarget) (u rest : List ℕ)
    (hu : u.length = directStreamLen t.n) :
    ∃ out s, drive (fxArith S t) t.n st.tg (directDraw (Storage.degreeOf t.logn) t.leaves)
      (directStart (u ++ rest)) = .ok out (candPath S t st.tg u) s ∧ s.stream = rest := by
  obtain ⟨L, hL, hB⟩ : ∃ L, t.n = 2 ^ (L + 1) ∧ 2 * t.n = positions * candBlocks t.n := by
    rcases hn with h | h
    · exact ⟨8, by simp [h], by simp [h, candBlocks, positions]⟩
    · exact ⟨9, by simp [h], by simp [h, candBlocks, positions]⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = candBlocks t.n := ⟨_, rfl⟩
  rw [← hBd] at hB
  have hu' : u.length = blockBytes * B := by rw [hu, hBd]; rfl
  have hstep : ∀ (s : DirectState) (slot : ℕ) (c : ℤ), CandInv u rest s → s.count < 2 * t.n →
      ∃ z s', directDraw (Storage.degreeOf t.logn) t.leaves s slot c = .ok z s' ∧
        CandInv u rest s' ∧ s'.count = s.count + 1 :=
    fun s slot c hs hc => ⟨_, _, directDraw_step (Storage.degreeOf t.logn) t.leaves u rest B hu' s hs
      (hB ▸ hc) slot c, candInv_step u rest s _, rfl⟩
  have h0 : CandInv u rest (directStart (u ++ rest)) :=
    ⟨by simp [directStart, blocksRead, positions], fun h => (h rfl).elim⟩
  obtain ⟨out, zs, s', ss, hd, hG, hcnt, hzl, hinv, hss⟩ := drive_candidate_trace S t st.tg L hL
    (directDraw (Storage.degreeOf t.logn) t.leaves) DirectState.count (CandInv u rest) hstep
    (directStart (u ++ rest)) h0 rfl
  have hz : ∀ i < 2 * t.n, zs.getD i 0 = fxCenter S t st.tg (zs.take i) / 2 ^ 64 +
      (physOne S t st.tg u zs (fun j => (ss j).used) i).1 ∧
      (ss (i + 1)).used = (physOne S t st.tg u zs (fun j => (ss j).used) i).2 := by
    intro i hi
    obtain ⟨hc, hI⟩ := hinv i hi.le
    have e := (hss i hi).symm.trans
      (directDraw_step (Storage.degreeOf t.logn) t.leaves u rest B hu' (ss i) hI
        (by rw [hc]; omega) _ _)
    obtain ⟨e1, e2⟩ := Draw.ok.inj e
    have hdr : drawResult (Storage.degreeOf t.logn) t.leaves u (ss i) (stepSlot t.n i) (fxCenter S t st.tg (zs.take i)) =
        physOne S t st.tg u zs (fun j => (ss j).used) i := by
      unfold drawResult physOne
      rw [hc]
    refine ⟨by rw [e1, hdr], ?_⟩
    rw [e2]
    exact congrArg Prod.snd hdr
  have hzs : zs = candPath S t st.tg u := by
    unfold candPath
    rw [← hBd]
    exact zs_eq_candFrom S t st.tg L B hL hB u zs hzl _ hz
  have htape : s'.stream = rest := by
    obtain ⟨ht, -⟩ := hG
    rw [ht, hcnt]
    have : blocksRead ((directStart (u ++ rest)).count + 2 * t.n) = B := by
      show ((0 + 2 * t.n) + (positions - 1)) / positions = B
      rw [hB]; simp only [positions]; omega
    rw [this, List.drop_eq_nil_of_le (by rw [hu']), List.nil_append]
  exact ⟨out, s', hzs ▸ hd, htape⟩

/-- **(1) Deterministic candidate.** On a pseudorandom stream whose first `directStreamLen t.n` bytes are `u`, one
candidate of the direct signer consumes exactly these bytes (376 at every 128th draw, also when
a center fails the range check: the oracle draws at every visit and `candidateMap` decides at the
end) and its outcome is `evalCandidate S t st u`; the rest of the pseudorandom stream is untouched. -/
theorem directStreamAttempt_eval (hn : t.n = 512 ∨ t.n = 1024) (st : SignTarget) (u rest : List ℕ)
    (hu : u.length = directStreamLen t.n) :
    directStreamAttempt S t st (u ++ rest) = .done (evalCandidate S t st u) rest := by
  obtain ⟨out, s, hd, hs⟩ := directStreamAttempt_path S t hn st u rest hu
  unfold directStreamAttempt
  rw [hd]
  simp only [hs, evalCandidate]

/-- All required sampler bytes are present. The outcome includes the
range test and the unconsumed suffix is exactly the remaining input. -/
theorem directStreamAttempt_of_length (hn : t.n = 512 ∨ t.n = 1024) (st : SignTarget)
    (tape : List ℕ) (hl : directStreamLen t.n ≤ tape.length) :
    directStreamAttempt S t st tape =
      .done (evalCandidate S t st (tape.take (directStreamLen t.n)))
        (tape.drop (directStreamLen t.n)) :=
  CandidateStream.run_prefix (directStreamLen t.n) (directStreamAttempt S t) (evalCandidate S t)
    (directStreamAttempt_eval S t hn) st tape hl

end Candidate

/-! ### (2) The distribution of one candidate on a uniform string -/

open FalconQ64.Spec.KeyDomain (Poly)

/-- `Block376.ofList` only reads the first 376 bytes. -/
theorem ofList_append (v w : List ℕ) (h : blockBytes ≤ v.length) :
    Block376.ofList (v ++ w) = Block376.ofList v :=
  CandidateStream.ofList_append v w h

/-- 376 uniform bytes, read as a block, are a uniform block. -/
theorem streamDist_block : (streamDist blockBytes).map Block376.ofList = uniformBlock :=
  CandidateStream.streamDist_block blockBytes

section Law

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- One block of the candidate on a uniform block has `Q_direct`'s block distribution (`qBlock`):
`uniform_block_dist_holds` and `DirectTransfer.qBlock_eq`. -/
theorem qBlock_eq_uniform (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (cs : List (List ℤ)) (hY : cs.flatten.length % positions = 0)
    (hlt : cs.flatten.length + positions ≤ 2 * t.n) :
    qBlock S t tg cs = uniformBlock.map (blockOut S t tg cs.flatten) := by
  have hb : blockOut S t tg cs.flatten =
      liftZ S t tg cs.flatten ∘ runBlock (Storage.degreeOf t.logn) (polOf S t tg cs.flatten) := by
    funext blk
    simp only [blockOut, Function.comp_apply]
  show (seqDist (directQKernel S t tg) positions (cs.flatten.map fun z => (z, suffixCount))).map
      (List.map Prod.fst) = _
  rw [qBlock_eq hS tg _ hY hlt, ← DirectBlockDist.uniform_block_dist_holds (Storage.degreeOf t.logn)
    (polOf S t tg cs.flatten),
    PMF.map_comp, hb]

/-- Block-wise distribution: `B` candidate blocks read from `376 B` uniform bytes, after the blocks `cs`,
have the distribution of `B` steps of `Q_direct`'s block kernel. -/
theorem candFrom_dist (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target)
    (B : ℕ) : ∀ cs : List (List ℤ), (∀ c ∈ cs, c.length = positions) →
      cs.flatten.length + positions * B ≤ 2 * t.n →
      (streamDist (blockBytes * B)).map (candFrom S t tg B cs.flatten) =
        (seqDist (qBlock S t tg) B cs).map (fun ps => cs.flatten ++ ps.flatten) :=
  CandidateStream.runBlocks_dist (bytes := blockBytes) positions (2 * t.n)
    (blockOut S t tg) (qBlock S t tg) (blockOut_length S t tg) (qBlock_eq_uniform hS tg) B

/-- The candidate path read from `directStreamLen t.n` uniform bytes has the distribution `distQd`. -/
theorem candPath_dist (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (tg : Target) :
    (streamDist (directStreamLen t.n)).map (candPath S t tg) = distQd S t tg := by
  have htn := CandidateDist.tn_eq hS
  have hB : 2 * t.n = positions * candBlocks t.n := by
    rw [htn]; rcases hS.key.deg with rfl | rfl <;> rfl
  have := candFrom_dist hS tg (candBlocks t.n) [] (by simp) (by simp [hB])
  rw [distQd_blocks S t tg (candBlocks t.n) hB]
  simp only [List.flatten_nil, List.nil_append] at this
  exact this

/-- **(2) Distribution of one candidate**: on a uniform string of `directStreamLen t.n` bytes the outcome
`evalCandidate` has exactly the attempt distribution `attQd` of the direct signer. -/
theorem evalCandidate_dist (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) :
    (streamDist (directStreamLen t.n)).map (evalCandidate S t st) = attQd S t st := by
  unfold attQd
  rw [← candPath_dist hS st.tg, PMF.map_comp]
  rfl

/-- **(1) + (2): one attempt splits a uniform pseudorandom stream** into one candidate (distribution `attQd`) and an
independent uniform remainder. -/
theorem directStreamAttempt_splits (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) (m : ℕ) :
    (streamDist (directStreamLen t.n + m)).map (directStreamAttempt S t st) =
      (attQd S t st).bind fun o => (streamDist m).map (SignLoop.Attempt.done o) :=
  CandidateStream.splits (directStreamLen t.n) (directStreamAttempt S t) (attQd S t)
    (evalCandidate S t)
    (directStreamAttempt_eval S t (by rw [CandidateDist.tn_eq hS]; exact hS.key.deg))
    (evalCandidate_dist hS) st m

/-- Marginal distribution of the computed candidate, including failures. -/
theorem directStreamAttempt_dist (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) (m : ℕ) :
    (streamDist (directStreamLen t.n + m)).map (attemptOutcome ∘ directStreamAttempt S t st) =
      attQd S t st :=
  CandidateStream.outcome_dist (directStreamLen t.n) (directStreamAttempt S t) (attQd S t)
    (directStreamAttempt_splits hS) st m

end Law

/-! ### (3) The attempt transcript: one independent pseudorandom stream per attempt -/

section Transcript

variable (S : Tables) (t : Storage.ExpandedKey) (req : List CandidateOutcome → Option AttemptCtx)
  (pad : CandidateOutcome)

/-- Target distribution of the remaining `N` attempts after the observations `hist`. -/
noncomputable def trDist (N : ℕ) (hist : List CandidateOutcome) :
    PMF (Option (List CandidateOutcome)) :=
  (seqDist (attemptKernel req (saltAtt (attQd S t)) pad) N hist).map some

theorem trDist_zero (hist : List CandidateOutcome) :
    trDist S t req pad 0 hist = PMF.pure (some []) :=
  CandidateStream.trDist_zero (attQd S t) req pad hist

theorem trDist_none {N : ℕ} {hist : List CandidateOutcome} (hr : req hist = none) :
    trDist S t req pad (N + 1) hist =
      (trDist S t req pad N (hist ++ [pad])).map (Option.map (pad :: ·)) :=
  CandidateStream.trDist_none (attQd S t) req pad hr

theorem trDist_some {N : ℕ} {hist : List CandidateOutcome} {ctx : AttemptCtx}
    (hr : req hist = some ctx) :
    trDist S t req pad (N + 1) hist =
      (saltAtt (attQd S t) ctx).bind fun o =>
        (trDist S t req pad N (hist ++ [o])).map (Option.map (o :: ·)) :=
  CandidateStream.trDist_some (attQd S t) req pad hr

/-- **The outcome of an attempt read from its pseudorandom stream `z`**: the salt is the first `saltLen` bytes,
the target comes from the call context at the salt, one candidate reads the following bytes; a
salt without modelled target is a rejected attempt. -/
noncomputable def attemptOut (ctx : AttemptCtx) (z : List ℕ) : CandidateOutcome :=
  match ctx (z.take saltLen) with
  | none => .retry
  | some st => attemptOutcome (directStreamAttempt S t st (z.drop saltLen))

theorem dat_none (N : ℕ) (hist : List CandidateOutcome) (tps : List (List ℕ))
    (hr : req hist = none) :
    directAttemptTranscript S t req pad (some .retry) (N + 1) hist tps =
      (directAttemptTranscript S t req pad (some .retry) N (hist ++ [pad]) tps).map (pad :: ·) := by
  simp only [directAttemptTranscript, hr]

/-- An attempt reads the first pseudorandom stream of the list (length `saltLen + C + r`) and records
`attemptOut`. -/
theorem dat_some (N : ℕ) (hist : List CandidateOutcome) (ctx : AttemptCtx) (z : List ℕ)
    (rest : List (List ℕ)) (r : ℕ) (hr : req hist = some ctx) (hn : t.n = 512 ∨ t.n = 1024)
    (hz : z.length = saltLen + directStreamLen t.n + r) :
    directAttemptTranscript S t req pad (some .retry) (N + 1) hist (z :: rest) =
      (directAttemptTranscript S t req pad (some .retry) N (hist ++ [attemptOut S t ctx z])
        rest).map (attemptOut S t ctx z :: ·) := by
  unfold attemptOut
  cases hc : ctx (z.take saltLen) with
  | none => simp only [directAttemptTranscript, hr, List.headD_cons, List.tail_cons, hc]
  | some st =>
    have hd := directStreamAttempt_of_length S t hn st (z.drop saltLen)
      (by rw [List.length_drop, hz]; omega)
    simp only [directAttemptTranscript, hr, List.headD_cons, List.tail_cons, hc, hd, attemptOutcome]

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}

/-- **Distribution of an attempt on its pseudorandom stream**: a uniform pseudorandom stream of `saltLen + C + r` bytes gives the outcome distribution
`saltAtt (attQd S t) ctx` (uniform salt, then the candidate at the salt's target; the candidate
bytes are independent of the salt). -/
theorem attemptOut_dist (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (ctx : AttemptCtx) (r : ℕ) :
    (streamDist (saltLen + directStreamLen t.n + r)).map (attemptOut S t ctx) =
      saltAtt (attQd S t) ctx :=
  CandidateStream.attemptOut_dist (directStreamLen t.n) (directStreamAttempt S t) (attQd S t)
    (directStreamAttempt_splits hS) ctx r

/-- Induction on the number of attempts: each attempt with a context reads the next independent
pseudorandom stream, `req = none` pads without reading. -/
theorem attempt_dist (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t) (r : ℕ) :
    ∀ (N : ℕ) (hist : List CandidateOutcome) (M : ℕ), N ≤ M →
      (seqDist (fun _ => streamDist (saltLen + directStreamLen t.n + r)) M []).map
          (fun tps => directAttemptTranscript S t req pad (some .retry) N hist tps) =
        trDist S t req pad N hist :=
  CandidateStream.attempt_dist (directStreamLen t.n) (directStreamAttempt S t) (attQd S t)
    req pad r (directAttemptTranscript S t req pad (some .retry)) (fun _ _ => rfl)
    (dat_none S t req pad)
    (fun N hist ctx z rest hr hz => dat_some S t req pad N hist ctx z rest r hr
      (by rw [CandidateDist.tn_eq hS]; exact hS.key.deg) hz)
    (fun ctx => attemptOut_dist S t hS ctx r)

/-- **(3) Exact transcript distribution on one independent uniform pseudorandom stream per attempt**: `N` pseudorandom streams of
`saltLen + directStreamLen n + r` bytes; each attempt with a call context reads the next pseudorandom stream (salt,
target from the context, one candidate), `req = none` pads; the attempt transcript then has exactly
the transcript distribution of the salted attempts `saltAtt (attQd S t)` (no fuel, no `none`). -/
theorem attempt_transcript_dist (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (N r : ℕ) :
    (Theorem5.callStreams N (saltLen + directStreamLen t.n + r)).map
        (fun tps => directAttemptTranscript S t req pad (some .retry) N [] tps) =
      (transcriptDist req (saltAtt (attQd S t)) pad N).map some := by
  unfold Theorem5.callStreams
  exact attempt_dist S t req pad hS r N [] N le_rfl

end Transcript

/-- **Clause (2) of `theorem5_direct_rust`, spec level**: for every table set `S`, every request
rule with call contexts and the padding `.retry`, given the signer setup of the prepared record
`t`: on one independent uniform pseudorandom stream of `saltLen + directStreamLen t.n + r` bytes per attempt, the
attempt transcript (a salt without modelled target recorded as `.retry`) has exactly the distribution
`(transcriptDist req (saltAtt (attQd S t)) .retry N).map some`. -/
theorem transcript_clause2 {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ}
    {S : Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
    {t : Storage.ExpandedKey} (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (N r : ℕ) :
    (Theorem5.callStreams N (saltLen + directStreamLen t.n + r)).map
        (fun tps => directAttemptTranscript S t req .retry (some .retry) N [] tps) =
      (transcriptDist req (saltAtt (attQd S t)) .retry N).map some :=
  attempt_transcript_dist S t req .retry hS N r

end FalconQ64.Math.DirectCandidate
