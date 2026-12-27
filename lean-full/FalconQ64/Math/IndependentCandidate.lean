/-
Independent80 candidate distribution for the sampler compiled with the
`independent80` Cargo feature. A candidate reads 2n/64 blocks. At each step
the high and low parts come from the same position in the current block.
The trace of a driven traversal, pairwise dependence of centers, block
composition and adaptive attempt composition are common to the variants.
-/
import FalconQ64.Spec.IndependentModel
import FalconQ64.Math.DirectCandidate
import FalconQ64.Math.IndependentTape

set_option autoImplicit false

namespace FalconQ64.Math.IndependentCandidate

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.IndependentGroup FalconQ64.Spec.IndependentSigner
open FalconQ64.Spec.DirectGroup (scaledSquareOf scaleOf)
open FalconQ64.Spec.DirectSigner (AttemptCtx saltAtt saltLen)
open FalconQ64.Math.DirectTransfer (liftZ liftL liftL_length liftL_append polOf stepZ
  seqDist_lift polOf_params seqDist_blocks)
open FalconQ64.Math.DirectCandidate (drive_candidate_trace pair_context take_pair)
export FalconQ64.Math.DirectCandidate (attemptOutcome streamDist_add)
open FalconQ64.Math.CandidateDist (fxCenter)

section Candidate

variable (S : Tables) (t : Storage.ExpandedKey)

/-- Lift each of the 64 offsets to a virtual integer at its computed center,
conditioning on the preceding blocks' outputs `H`. -/
noncomputable def blockOut (tg : Target) (H : List ℤ) (blk : Block640) : List ℤ :=
  liftZ S t tg H (runBlock (Storage.degreeOf t.logn) (polOf S t tg H) blk)

/-- `H` followed by the outputs of `B` blocks read from `u` (block by block, 640 bytes each). -/
noncomputable def candFrom (tg : Target) : ℕ → List ℤ → List ℕ → List ℤ :=
  CandidateStream.runBlocks (bytes := blockBytes) (blockOut S t tg)

/-- The 16 or 32 blocks required for one candidate. -/
def candBlocks (n : ℕ) : ℕ := 2 * n / positions

/-- The `2n` virtual integers of one candidate read from the string `u`. -/
noncomputable def candPath (tg : Target) (u : List ℕ) : List ℤ :=
  candFrom S t tg (candBlocks t.n) [] u

/-- Apply the same range, reconstruction, norm, encoding and rejection tests to the path. -/
noncomputable def evalCandidate (st : SignTarget) (u : List ℕ) : CandidateOutcome :=
  candidateMap S t st (candPath S t st.tg u)

theorem blockOut_length (tg : Target) (H : List ℤ) (blk : Block640) :
    (blockOut S t tg H blk).length = positions := by
  unfold blockOut liftZ
  rw [liftL_length, runBlock_length]
  rfl

theorem candFrom_snoc (tg : Target) (b : ℕ) : ∀ (H : List ℤ) (u : List ℕ),
    candFrom S t tg (b + 1) H u = candFrom S t tg b H u ++
      blockOut S t tg (candFrom S t tg b H u) (blockAt u b) :=
  CandidateStream.runBlocks_snoc (bytes := blockBytes) (blockOut S t tg) b

/-! #### One call of the oracle on a candidate string -/

/-- Number of blocks read before draw `i` of a candidate (`⌈i/64⌉`). -/
def blocksRead (i : ℕ) : ℕ := (i + (positions - 1)) / positions

/-- The oracle state during a candidate read from `u ++ rest`: the unread stream is `rest` behind the
unread blocks of `u`; inside a block the current block is block `count / 64` of `u`. -/
def CandInv (u rest : List ℕ) (s : DirectState) : Prop :=
  s.stream = u.drop (blockBytes * blocksRead s.count) ++ rest ∧
    (s.count % positions ≠ 0 → s.block = blockAt u (s.count / positions))

theorem ofList_take_append (l r : List ℕ) (h : blockBytes ≤ l.length) :
    Block640.ofList ((l ++ r).take blockBytes) = Block640.ofList l :=
  CandidateStream.ofList_take_append l r h

/-- On both the first and subsequent draws of a block, take the low word
at the physical draw index within the block. -/
def drawResult (deg : Degree) (leaves u : List ℕ) (s : DirectState) (slot : ℕ) (c : ℤ) : ℤ :=
  one deg (c % 2 ^ 64).toNat (prefixOf (blockAt u (s.count / positions)) (s.count % positions))
    (scaledSquareOf (leaves.getD slot 0)) (scaleOf (leaves.getD slot 0))
    (blockAt u (s.count / positions)) (s.count % positions)

/-- In a fixed candidate history even a boundary comparison reads only
the two disjoint byte intervals belonging to the given coordinate. -/
theorem drawResult_congr (deg : Degree) (leaves u v : List ℕ) (s : DirectState) (slot : ℕ) (c : ℤ)
    (hh : ∀ j < 2, u.getD (highStart s.count + j) 0 = v.getD (highStart s.count + j) 0)
    (hl : ∀ j < 8, u.getD (lowStart s.count + j) 0 = v.getD (lowStart s.count + j) 0) :
    drawResult deg leaves u s slot c = drawResult deg leaves v s slot c := by
  have ep : prefixOf (blockAt u (s.count / positions)) (s.count % positions) =
      prefixOf (blockAt v (s.count / positions)) (s.count % positions) := by
    rw [prefix_on_tape, prefix_on_tape]
    congr 1
    exact List.map_congr_left fun j hj => by rw [hh j (List.mem_range.mp hj)]
  have el : lowWord (blockAt u (s.count / positions)) (s.count % positions) =
      lowWord (blockAt v (s.count / positions)) (s.count % positions) := by
    rw [lowWord_on_tape, lowWord_on_tape]
    congr 1
    exact List.map_congr_left fun j hj => by rw [hl j (List.mem_range.mp hj)]
  unfold drawResult one
  rw [ep, el]

/-- The packed input seen at each physical draw is the entry in the
uniform product array of `tape80_product`. -/
theorem drawResult_input (deg : Degree) (leaves u : List ℕ) (s : DirectState) (slot : ℕ) (c : ℤ)
    (B : ℕ) (hc : s.count < positions * B) :
    drawResult deg leaves u s slot c =
      drawInput deg (leaves.getD slot 0, (c % 2 ^ 64).toNat)
        (pack80.symm (tape80 B u
          ⟨s.count / positions, by unfold positions at hc ⊢; omega⟩
          ⟨s.count % positions, Nat.mod_lt _ (by decide : 0 < positions)⟩)) := by
  rw [tape80, Equiv.symm_apply_apply]
  rfl

/-- The byte stream decomposition is preserved by every draw. -/
theorem directDraw_step (deg : Degree) (leaves u rest : List ℕ) (B : ℕ)
    (hu : u.length = blockBytes * B)
    (s : DirectState) (hs : CandInv u rest s) (hc : s.count < positions * B) (slot : ℕ) (c : ℤ) :
    directDraw deg leaves s slot c = .ok (c / 2 ^ 64 + drawResult deg leaves u s slot c)
      ⟨u.drop (blockBytes * blocksRead (s.count + 1)) ++ rest, blockAt u (s.count / positions),
        s.count + 1⟩ := by
  obtain ⟨hcond, hb, hr⟩ := CandidateStream.read_step (p := positions) (by decide)
    u rest B hu s.count hc s.stream s.block hs.1 hs.2
  change (if s.count % positions = 0 then Block640.ofList (s.stream.take blockBytes) else s.block) =
    blockAt u (s.count / positions) at hb
  unfold directDraw drawResult
  dsimp only
  rw [ite_eq_right hcond, hb, hr]
  rfl

theorem candInv_step (u rest : List ℕ) (s : DirectState) :
    CandInv u rest ⟨u.drop (blockBytes * blocksRead (s.count + 1)) ++ rest,
      blockAt u (s.count / positions), s.count + 1⟩ := by
  refine ⟨rfl, fun h => ?_⟩
  show blockAt u (s.count / positions) = blockAt u ((s.count + 1) / positions)
  congr 1
  simp only [positions] at h ⊢
  omega

/-! #### The physical candidate is the block-wise candidate -/

/-- Answer of draw `i` of a candidate as a function of the drawn integers `zs` (for the center),
and the sampler bytes `u`. -/
noncomputable def physOne (tg : Target) (u : List ℕ) (zs : List ℤ) (i : ℕ) :
    ℤ :=
  one (Storage.degreeOf t.logn) (fxCenter S t tg (zs.take i) % 2 ^ 64).toNat (prefixOf (blockAt u (i / positions))
      (i % positions))
    (scaledSquareOf (t.leaves.getD (stepSlot t.n i) 0)) (scaleOf (t.leaves.getD (stepSlot t.n i) 0))
    (blockAt u (i / positions)) (i % positions)

/-- Group the draw-by-draw recurrence into the 32 pairs of each block. -/
theorem zs_eq_candFrom (tg : Target) (L B : ℕ) (hL : t.n = 2 ^ (L + 1))
    (hB : 2 * t.n = positions * B) (u : List ℕ) (zs : List ℤ) (hzl : zs.length = 2 * t.n)
    (hz : ∀ i < 2 * t.n,
      zs.getD i 0 = fxCenter S t tg (zs.take i) / 2 ^ 64 + physOne S t tg u zs i) :
    zs = candFrom S t tg B [] u := by
  have hp : positions = 64 := rfl
  have hblocks : ∀ b ≤ B, zs.take (positions * b) = candFrom S t tg b [] u := by
    intro b
    induction b with
    | zero => intro _; simp [candFrom, CandidateStream.runBlocks]
    | succ b ihb =>
      intro hb
      rw [candFrom_snoc, ← ihb (by omega)]
      obtain ⟨H, hH⟩ : ∃ H, H = zs.take (positions * b) := ⟨_, rfl⟩
      rw [← hH]
      have hpair : ∀ m ≤ 32, zs.take (positions * b + 2 * m) =
          H ++ liftZ S t tg H (runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m) := by
        intro m
        induction m with
        | zero => intro _; simp [runSteps, liftZ, liftL, hH]
        | succ m ihm =>
          intro hm
          have ih := ihm (by omega)
          obtain ⟨i, hi⟩ : ∃ i, i = positions * b + 2 * m := ⟨_, rfl⟩
          rw [← hi] at ih
          have hi2 : i + 1 < 2 * t.n := by rw [hB, hi, hp]; omega
          let prev := runSteps (Storage.degreeOf t.logn) (polOf S t tg H) (blockAt u b) m
          obtain ⟨hπ, hslot⟩ := pair_context S t tg L hL zs hzl i hi2
            (by rw [hi, hp]; omega) H prev ih
          have hpairEq : pair (Storage.degreeOf t.logn) (polOf S t tg H prev).isigma
              (polOf S t tg H prev).c0 (polOf S t tg H prev).c1 m (blockAt u b) =
              (physOne S t tg u zs i, physOne S t tg u zs (i + 1)) := by
            have hdiv : i / positions = b := by rw [hi, hp]; omega
            have hmod : i % positions = 2 * m := by rw [hi, hp]; omega
            have hdiv1 : (i + 1) / positions = b := by rw [hi, hp]; omega
            have hmod1 : (i + 1) % positions = 2 * m + 1 := by rw [hi, hp]; omega
            rw [hπ]
            simp only [pair, physOne, Nat.mod_eq_of_lt (show m < 32 by omega), hslot,
              hdiv, hmod, hdiv1, hmod1]
          have ht := take_pair S t tg zs i (by omega) H prev ih _ _ (hz i (by omega)) (hz (i + 1) hi2)
          rw [show positions * b + 2 * (m + 1) = i + 1 + 1 by omega, ht]
          rw [runSteps]
          dsimp only [prev] at hpairEq ⊢
          rw [hpairEq]
      unfold blockOut runBlock
      rw [show positions * (b + 1) = positions * b + 2 * 32 by rw [hp]; ring, hpair 32 le_rfl]
  rw [← hblocks B le_rfl, List.take_of_length_le (by rw [hzl, hB])]

/-- Every draw uses the input at its own physical position in the uniform
array, even at a refill or when a previous draw needed a boundary test.
The center of draw `i` depends on the prefix of length `i`. -/
theorem drive_input_trace (hn : t.n = 512 ∨ t.n = 1024) (tg : Target) (u rest : List ℕ)
    (hu : u.length = directStreamLen t.n) :
    (∃ out s, drive (fxArith S t) t.n tg (directDraw (Storage.degreeOf t.logn) t.leaves)
      (directStart (u ++ rest)) = .ok out (candPath S t tg u) s ∧
        s.stream = rest ∧ s.count = 2 * t.n) ∧
    (candPath S t tg u).length = 2 * t.n ∧
    ∀ i : Fin (2 * t.n),
      (candPath S t tg u).getD i 0 =
        fxCenter S t tg ((candPath S t tg u).take i) / 2 ^ 64 +
          drawInput (Storage.degreeOf t.logn)
            (t.leaves.getD (stepSlot t.n i) 0,
              (fxCenter S t tg ((candPath S t tg u).take i) % 2 ^ 64).toNat)
            (pack80.symm (linearTape80 (2 * t.n) u i)) := by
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
      (hB ▸ hc) slot c, candInv_step u rest s, rfl⟩
  have h0 : CandInv u rest (directStart (u ++ rest)) :=
    ⟨by simp [directStart, blocksRead, positions], fun h => (h rfl).elim⟩
  obtain ⟨out, zs, s', ss, hd, hG, hcnt, hzl, hinv, hss⟩ := drive_candidate_trace S t tg L hL
    (directDraw (Storage.degreeOf t.logn) t.leaves) DirectState.count (CandInv u rest) hstep
    (directStart (u ++ rest)) h0 rfl
  have hz : ∀ i < 2 * t.n, zs.getD i 0 = fxCenter S t tg (zs.take i) / 2 ^ 64 +
      physOne S t tg u zs i := by
    intro i hi
    obtain ⟨hc, hI⟩ := hinv i hi.le
    have e := (hss i hi).symm.trans
      (directDraw_step (Storage.degreeOf t.logn) t.leaves u rest B hu' (ss i) hI
        (by rw [hc]; omega) _ _)
    rw [(Draw.ok.inj e).1]
    unfold drawResult physOne
    rw [hc]
  have hzs : zs = candPath S t tg u := by
    unfold candPath
    rw [← hBd]
    exact zs_eq_candFrom S t tg L B hL hB u zs hzl hz
  have htape : s'.stream = rest := by
    obtain ⟨ht, -⟩ := hG
    rw [ht, hcnt]
    have : blocksRead ((directStart (u ++ rest)).count + 2 * t.n) = B := by
      show ((0 + 2 * t.n) + (positions - 1)) / positions = B
      rw [hB]; simp only [positions]; omega
    rw [this, List.drop_eq_nil_of_le (by rw [hu']), List.nil_append]
  rw [← hzs]
  refine ⟨⟨out, s', hd, htape, by simpa only [directStart, Nat.zero_add] using hcnt⟩, hzl, ?_⟩
  intro i
  rw [hz i i.isLt, linearTape80, Equiv.symm_apply_apply]
  rfl

/-- Joint law of precisely the 80-bit inputs in `drive_input_trace`. -/
theorem candidate_inputs_product (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (x : Fin (2 * n) → Fin (2 ^ 80)) :
    (streamDist (directStreamLen n)).map (linearTape80 (2 * n)) x =
      ∏ i : Fin (2 * n), DirectGroup.uniformPMF (Fin (2 ^ 80)) (x i) :=
  linearTape80_product (B := candBlocks n) (by rcases hn with rfl | rfl <;> rfl) x

/-- A full sampler pseudorandom stream drives the candidate path and leaves the residual bytes. -/
theorem directStreamAttempt_path (hn : t.n = 512 ∨ t.n = 1024) (st : SignTarget) (u rest : List ℕ)
    (hu : u.length = directStreamLen t.n) :
    ∃ out s, drive (fxArith S t) t.n st.tg (directDraw (Storage.degreeOf t.logn) t.leaves)
      (directStart (u ++ rest)) = .ok out (candPath S t st.tg u) s ∧ s.stream = rest := by
  obtain ⟨out, s, hd, hs, _⟩ := (drive_input_trace S t hn st.tg u rest hu).1
  exact ⟨out, s, hd, hs⟩

/-- A candidate consumes exactly the required bytes, even on a range failure. -/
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

/-- `Block640.ofList` only reads the first 640 bytes. -/
theorem ofList_append (v w : List ℕ) (h : blockBytes ≤ v.length) :
    Block640.ofList (v ++ w) = Block640.ofList v :=
  CandidateStream.ofList_append v w h

/-- 640 uniform bytes, read as a block, are a uniform block. -/
theorem streamDist_block : (streamDist blockBytes).map Block640.ofList = uniformBlock :=
  CandidateStream.streamDist_block blockBytes

section Law

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- Convert the conditional offsets in a 64-draw block to virtual integers. -/
theorem qBlock_eq (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (Y : List ℤ) (hY : Y.length % positions = 0)
    (hlt : Y.length + positions ≤ 2 * t.n) :
    seqDist (directQKernel S t tg) positions Y =
      (blockDist (Storage.degreeOf t.logn) (polOf S t tg Y)).map (liftZ S t tg Y) := by
  symm
  refine seqDist_lift (blockKernel (Storage.degreeOf t.logn) (polOf S t tg Y))
    (directQKernel S t tg) (stepZ S t tg)
    (fun apre bpre => bpre = Y ++ liftZ S t tg Y apre) positions
    (fun apre bpre a hr _ _ => by rw [hr]; simp only [liftZ, liftL_append, List.append_assoc])
    ?_ positions [] Y (by simp [liftZ, liftL]) (by simp)
  intro apre bpre hr hl
  have hpar := polOf_params hS tg Y apre (by unfold positions at hY; omega) (by omega)
  have hlen : bpre.length = Y.length + apre.length := by simp [hr, liftZ, liftL_length]
  unfold directQKernel blockKernel
  dsimp only
  rw [hpar, hlen, ← hr]
  rfl

/-- At a block boundary the entire prior output sequence is retained. -/
noncomputable def qBlock (S : Tables) (t : Storage.ExpandedKey) (tg : Target) :
    Kernel (List ℤ) := fun cs => seqDist (directQKernel S t tg) positions cs.flatten

theorem qBlock_eq_uniform (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (cs : List (List ℤ)) (hY : cs.flatten.length % positions = 0)
    (hlt : cs.flatten.length + positions ≤ 2 * t.n) :
    qBlock S t tg cs = uniformBlock.map (blockOut S t tg cs.flatten) := by
  have hb : blockOut S t tg cs.flatten =
      liftZ S t tg cs.flatten ∘ runBlock (Storage.degreeOf t.logn) (polOf S t tg cs.flatten) := by
    funext blk
    simp only [blockOut, Function.comp_apply]
  unfold qBlock
  rw [qBlock_eq hS tg _ hY hlt, ← IndependentBlockDist.uniform_block_dist_holds
    (Storage.degreeOf t.logn) (polOf S t tg cs.flatten), PMF.map_comp, hb]

theorem distQd_blocks (S : Tables) (t : Storage.ExpandedKey) (tg : Target)
    (B : ℕ) (hB : 2 * t.n = positions * B) :
    distQd S t tg = (seqDist (qBlock S t tg) B []).map List.flatten := by
  unfold distQd
  rw [hB]
  exact seqDist_blocks (directQKernel S t tg) positions B []

/-- Block-wise distribution: `B` candidate blocks read from `640 B` uniform bytes, after the blocks `cs`,
have the distribution of `B` steps of `Q_independent80`'s block kernel. -/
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
`evalCandidate` has exactly the attempt distribution `attQd` of the independent80 signer. -/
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

/-- A fresh salt and independent sampler bytes for each attempt realize the
adaptive transcript, padding completed observations with `.retry`. -/
theorem transcript_clause2 {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ}
    {S : Tables} {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
    {t : Storage.ExpandedKey} (hS : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (req : List CandidateOutcome → Option AttemptCtx) (N r : ℕ) :
    (Theorem5.callStreams N (saltLen + directStreamLen t.n + r)).map
        (fun tps => directAttemptTranscript S t req .retry (some .retry) N [] tps) =
      (transcriptDist req (saltAtt (attQd S t)) .retry N).map some :=
  attempt_transcript_dist S t req .retry hS N r

end FalconQ64.Math.IndependentCandidate
