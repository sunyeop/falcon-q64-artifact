/-
The sampler-independent stream argument. A byte block is uniform under the
product stream law. Given a fixed-size block evaluator and its one-block law,
a sequence of blocks yields the corresponding adaptive law. The second part
composes the resulting candidate law with fresh salts and request-dependent
padding of an attempt window. The block lengths are parameters throughout.
-/
import FalconQ64.Math.DirectTransfer
import FalconQ64.Math.DirectBlockDist
import Mathlib.Data.List.GetD

set_option autoImplicit false

namespace FalconQ64.Math

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.DirectGroup (uniformPMF)
open FalconQ64.Spec.DirectSigner (AttemptCtx saltAtt saltLen)
open FalconQ64.Math.DirectTransfer (bind_congr_support flatten_length_of_blocks)
open scoped ENNReal

namespace DirectCandidate

/-- `a + b` uniform bytes are `a` uniform bytes followed by `b` independent uniform bytes. -/
theorem streamDist_add (a b : ℕ) :
    streamDist (a + b) = (streamDist a).bind fun u => (streamDist b).map (u ++ ·) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    show streamDist b = (PMF.pure []).bind _
    rw [PMF.pure_bind]
    simp only [List.nil_append]
    exact (PMF.map_id _).symm
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, streamDist_succ, streamDist_succ, ih, PMF.bind_bind]
    congr 1
    funext x
    rw [PMF.map_bind, PMF.bind_map]
    congr 1
    funext u
    rw [PMF.map_comp]
    rfl

/-- The outcome recorded for one candidate run (`.retry` off the successful runs, which do not
occur on pseudorandom streams of the right length). -/
def attemptOutcome : SignLoop.Attempt (List ℕ) → CandidateOutcome
  | .done o _ => o
  | _ => .retry

end DirectCandidate

namespace CandidateStream

open FalconQ64.Math.DirectCandidate (attemptOutcome streamDist_add)

abbrev Block (bytes : ℕ) := Fin bytes → Fin 256

/-- Read exactly the first `bytes` entries. The reduction modulo 256 is
inert on every input in the support of `streamDist`. -/
def readBytes (bytes : ℕ) (u : List ℕ) : Block bytes :=
  fun i => ⟨u.getD i 0 % 256, Nat.mod_lt _ (by norm_num)⟩

variable {bytes : ℕ}

theorem ofList_take_append (l r : List ℕ) (h : bytes ≤ l.length) :
    readBytes bytes ((l ++ r).take bytes) = readBytes bytes l := by
  funext j
  apply Fin.ext
  simp only [readBytes]
  rw [List.take_append_of_le_length h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (show (j : ℕ) < bytes from j.isLt)]

theorem ofList_append (v w : List ℕ) (h : bytes ≤ v.length) :
    readBytes bytes (v ++ w) = readBytes bytes v := by
  funext j
  apply Fin.ext
  simp only [readBytes]
  rw [List.getD_append _ _ _ _ (lt_of_lt_of_le j.isLt h)]

/-- A fixed number of uniform bytes, read as a block, are a uniform block. -/
theorem streamDist_block (bytes : ℕ) : (streamDist bytes).map (readBytes bytes) = uniformPMF (Block bytes) := by
  ext b
  rw [PMF.map_apply]
  obtain ⟨l0, hl0d⟩ : ∃ l0 : List ℕ, l0 = List.ofFn fun i : Fin bytes => ((b i : Fin 256) : ℕ) :=
    ⟨_, rfl⟩
  have hlen0 : l0.length = bytes := by rw [hl0d, List.length_ofFn]
  have hall0 : ∀ x ∈ l0, x < 256 := by
    rw [hl0d]
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact (b i).isLt
  have hl0 : readBytes bytes l0 = b := by
    funext i
    apply Fin.ext
    show l0.getD i 0 % 256 = (b i : ℕ)
    have hi : (i : ℕ) < l0.length := by rw [hlen0]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    subst hl0d
    rw [List.getElem_ofFn, Nat.mod_eq_of_lt (b i).isLt]
  rw [tsum_eq_single l0]
  · rw [ite_eq_left hl0.symm, streamDist_apply, ite_eq_left ⟨hlen0, hall0⟩]
    rw [DirectBlockDist.uniformPMF_apply]
    congr 1
    simp only [Block, Fintype.card_fun, Fintype.card_fin]
    push_cast; rfl
  · intro l hl
    split_ifs with hb
    · rw [streamDist_apply, ite_eq_right]
      rintro ⟨hlen, hall⟩
      apply hl
      apply List.ext_getElem (by rw [hlen, hlen0])
      intro i h1 h2
      have hi : i < bytes := by rw [hlen] at h1; exact h1
      have := congrArg (fun f : Block bytes => ((f ⟨i, hi⟩ : Fin 256) : ℕ)) hb
      simp only [readBytes] at this
      rw [List.getD_eq_getElem _ _ h1, Nat.mod_eq_of_lt (hall _ (List.getElem_mem h1))] at this
      subst hl0d
      rw [List.getElem_ofFn]
      exact this.symm
    · rfl

/-- Number of complete block reads started before coordinate `i`. -/
def blocksRead (p i : ℕ) : ℕ := (i + (p - 1)) / p

theorem blocksRead_succ {p : ℕ} (hp : 0 < p) (i : ℕ) :
    blocksRead p (i + 1) = i / p + 1 := by
  unfold blocksRead
  rw [show i + 1 + (p - 1) = i + p by omega, Nat.add_div_right _ hp]

theorem blocksRead_eq {p : ℕ} (hp : 0 < p) (i : ℕ) :
    blocksRead p i = if i % p = 0 then i / p else i / p + 1 := by
  cases i with
  | zero => simp [blocksRead, Nat.div_eq_of_lt (show p - 1 < p by omega)]
  | succ i =>
    rw [blocksRead_succ hp]
    split
    · rename_i h; rw [Nat.succ_div_of_mod_eq_zero h]
    · rename_i h; rw [Nat.succ_div_of_mod_ne_zero h]

/-- A fresh read removes exactly the next block from the sampler prefix.
Subsequent reads in its group reuse that block, leaving the suffix intact. -/
theorem read_step {p : ℕ} (hp : 0 < p) (u rest : List ℕ) (B : ℕ)
    (hu : u.length = bytes * B)
    (i : ℕ) (hi : i < p * B) (stream : List ℕ) (blk : Block bytes)
    (hs : stream = u.drop (bytes * blocksRead p i) ++ rest)
    (hb : i % p ≠ 0 → blk = readBytes bytes (u.drop (bytes * (i / p)))) :
    ¬ (i % p = 0 ∧ stream.length < bytes) ∧
    (if i % p = 0 then readBytes bytes (stream.take bytes) else blk) =
      readBytes bytes (u.drop (bytes * (i / p))) ∧
    (if i % p = 0 then stream.drop bytes else stream) =
      u.drop (bytes * blocksRead p (i + 1)) ++ rest := by
  rw [blocksRead_eq hp] at hs
  rw [blocksRead_succ hp]
  by_cases hf : i % p = 0
  · rw [ite_eq_left hf] at hs
    rw [ite_eq_left hf, ite_eq_left hf, hs]
    have hq : i / p < B := (Nat.div_lt_iff_lt_mul hp).2 (by rwa [Nat.mul_comm] at hi)
    have hlen : bytes ≤ (u.drop (bytes * (i / p))).length := by
      rw [List.length_drop, hu]
      have := Nat.mul_le_mul_left bytes (show i / p + 1 ≤ B by omega)
      rw [Nat.mul_succ] at this
      omega
    refine ⟨by rw [List.length_append]; omega, ofList_take_append _ _ hlen, ?_⟩
    rw [List.drop_append_of_le_length hlen, List.drop_drop, Nat.mul_succ]
  · rw [ite_eq_right hf] at hs
    rw [ite_eq_right hf, ite_eq_right hf]
    exact ⟨fun h => hf h.1, hb hf, hs⟩

/-- Run the block evaluator on consecutive byte blocks, appending each
block of virtual integers to the prefix used for the next one. -/
def runBlocks (f : List ℤ → Block bytes → List ℤ) : ℕ → List ℤ → List ℕ → List ℤ
  | 0, H, _ => H
  | B + 1, H, u => runBlocks f B (H ++ f H (readBytes bytes u)) (u.drop bytes)

theorem runBlocks_snoc (f : List ℤ → Block bytes → List ℤ) (b : ℕ) : ∀ (H : List ℤ) (u : List ℕ),
    runBlocks f (b + 1) H u = runBlocks f b H u ++
      f (runBlocks f b H u) (readBytes bytes (u.drop (bytes * b))) := by
  induction b with
  | zero => intro H u; simp [runBlocks]
  | succ b ih =>
    intro H u
    have h1 : runBlocks f (b + 1 + 1) H u = runBlocks f (b + 1)
        (H ++ f H (readBytes bytes u)) (u.drop bytes) := rfl
    have h2 : runBlocks f (b + 1) H u = runBlocks f b
        (H ++ f H (readBytes bytes u)) (u.drop bytes) := rfl
    have e : readBytes bytes ((u.drop bytes).drop (bytes * b)) =
        readBytes bytes (u.drop (bytes * (b + 1))) := by
      rw [List.drop_drop]; congr 2; ring
    rw [h1, ih, e, ← h2]

/-- The next block's output law may depend on all preceding outputs. The
one-block law is only needed on aligned prefixes inside this candidate. -/
theorem runBlocks_dist (positions total : ℕ)
    (f : List ℤ → Block bytes → List ℤ) (q : Kernel (List ℤ))
    (hLen : ∀ H blk, (f H blk).length = positions)
    (hLaw : ∀ cs : List (List ℤ), cs.flatten.length % positions = 0 →
      cs.flatten.length + positions ≤ total → q cs = (uniformPMF (Block bytes)).map (f cs.flatten))
    (B : ℕ) : ∀ cs : List (List ℤ), (∀ c ∈ cs, c.length = positions) →
      cs.flatten.length + positions * B ≤ total →
      (streamDist (bytes * B)).map (runBlocks f B cs.flatten) =
        (seqDist q B cs).map (fun ps => cs.flatten ++ ps.flatten) := by
  induction B with
  | zero =>
    intro cs _ _
    rw [Nat.mul_zero]
    simp [streamDist, seqDist, runBlocks, PMF.pure_map]
  | succ B ih =>
    intro cs hcs hlen
    have hY : cs.flatten.length % positions = 0 := by
      rw [flatten_length_of_blocks positions cs hcs]; simp
    have hlt : cs.flatten.length + positions ≤ total := by
      rw [Nat.mul_succ] at hlen; omega
    have hstep : ∀ blk : Block bytes,
        (streamDist (bytes * B)).map (runBlocks f B (cs.flatten ++ f cs.flatten blk)) =
          (seqDist q B (cs ++ [f cs.flatten blk])).map
            (fun ps => cs.flatten ++ f cs.flatten blk ++ ps.flatten) := by
      intro blk
      have hc' : ∀ c ∈ cs ++ [f cs.flatten blk], c.length = positions := by
        intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact hcs c hc
        · rw [List.mem_singleton] at hc; rw [hc]; exact hLen _ _
      have hf : (cs ++ [f cs.flatten blk]).flatten =
          cs.flatten ++ f cs.flatten blk := by
        rw [List.flatten_append, List.flatten_singleton]
      have hlen' : (cs ++ [f cs.flatten blk]).flatten.length + positions * B ≤
          total := by
        rw [hf, List.length_append, hLen]
        rw [Nat.mul_succ] at hlen
        omega
      have := ih (cs ++ [f cs.flatten blk]) hc' hlen'
      rw [hf] at this
      exact this
    rw [show bytes * (B + 1) = bytes + bytes * B by ring, streamDist_add, PMF.map_bind]
    rw [bind_congr_support _ _ (fun v => (streamDist (bytes * B)).map
        (runBlocks f B (cs.flatten ++ f cs.flatten (readBytes bytes v))))
      (fun v hv => by
        have hv' := (StreamWalk.streamDist_support_length _ _ hv).1
        rw [PMF.map_comp]
        refine congrArg (fun φ => (streamDist (bytes * B)).map φ) (funext fun w => ?_)
        show runBlocks f B (cs.flatten ++ f cs.flatten (readBytes bytes (v ++ w)))
          ((v ++ w).drop bytes) = _
        rw [List.drop_left' hv', ofList_append v w hv'.ge])]
    rw [show (fun v => (streamDist (bytes * B)).map
        (runBlocks f B (cs.flatten ++ f cs.flatten (readBytes bytes v)))) =
      (fun blk => (streamDist (bytes * B)).map
        (runBlocks f B (cs.flatten ++ f cs.flatten blk))) ∘ readBytes bytes
        from rfl, ← PMF.bind_map, streamDist_block, show (fun blk => (streamDist (bytes * B)).map
        (runBlocks f B (cs.flatten ++ f cs.flatten blk))) = _ from funext hstep]
    simp only [seqDist]
    rw [PMF.map_bind, hLaw cs hY hlt, PMF.bind_map]
    congr 1
    funext blk
    rw [Function.comp_apply, PMF.map_comp]
    congr 1
    funext ps
    simp [List.append_assoc]

section Attempts

variable (len : ℕ) (run : SignTarget → List ℕ → SignLoop.Attempt (List ℕ))
  (law : SignTarget → PMF CandidateOutcome)

/-- A complete sampler input cannot produce `.stuck` or `.stop`. -/
theorem run_prefix (ev : SignTarget → List ℕ → CandidateOutcome)
    (heval : ∀ st u rest, u.length = len → run st (u ++ rest) = .done (ev st u) rest)
    (st : SignTarget) (tape : List ℕ) (h : len ≤ tape.length) :
    run st tape = .done (ev st (tape.take len)) (tape.drop len) := by
  have he := heval st (tape.take len) (tape.drop len) (by rw [List.length_take, min_eq_left h])
  rwa [List.take_append_drop] at he

/-- A fixed cost candidate consumes a prefix of a uniform stream and
leaves an independent uniformly random remainder. -/
theorem splits (ev : SignTarget → List ℕ → CandidateOutcome)
    (heval : ∀ st u rest, u.length = len → run st (u ++ rest) = .done (ev st u) rest)
    (hd : ∀ st, (streamDist len).map (ev st) = law st)
    (st : SignTarget) (m : ℕ) :
    (streamDist (len + m)).map (run st) =
      (law st).bind fun o => (streamDist m).map (SignLoop.Attempt.done o) := by
  rw [streamDist_add, PMF.map_bind, ← hd st, PMF.bind_map]
  refine bind_congr_support _ _ _ fun u hu => ?_
  rw [PMF.map_comp]
  show (streamDist m).map (run st ∘ (u ++ ·)) =
    (streamDist m).map (SignLoop.Attempt.done (ev st u))
  congr 1
  funext w
  exact heval st u w (StreamWalk.streamDist_support_length _ _ hu).1

/-- A salt always occupies the first bytes of an attempt, even if an
individual target falls outside the modelled domain. -/
def attemptOut (ctx : AttemptCtx) (z : List ℕ) : CandidateOutcome :=
  match ctx (z.take saltLen) with
  | none => .retry
  | some st => attemptOutcome (run st (z.drop saltLen))

/-- The outcome marginal includes every rejection and arithmetic failure.
Only a fresh uniform suffix is discarded. -/
theorem outcome_dist
    (hsplit : ∀ st m, (streamDist (len + m)).map (run st) =
      (law st).bind fun o => (streamDist m).map (SignLoop.Attempt.done o))
    (st : SignTarget) (m : ℕ) :
    (streamDist (len + m)).map (attemptOutcome ∘ run st) = law st := by
  rw [← PMF.map_comp, hsplit st m, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (law st)]
  congr 1
  funext o
  rw [PMF.map_comp]
  exact StreamWalk.map_const' _ _

theorem attemptOut_dist
    (hsplit : ∀ st m, (streamDist (len + m)).map (run st) =
      (law st).bind fun o => (streamDist m).map (SignLoop.Attempt.done o))
    (ctx : AttemptCtx) (r : ℕ) :
    (streamDist (saltLen + len + r)).map (attemptOut run ctx) =
      saltAtt law ctx := by
  rw [Nat.add_assoc, streamDist_add, PMF.map_bind]
  unfold saltAtt
  refine bind_congr_support _ _ _ fun s hs => ?_
  have hsl := (StreamWalk.streamDist_support_length _ _ hs).1
  rw [PMF.map_comp]
  rcases hc : ctx s with _ | st
  · have e : attemptOut run ctx ∘ (s ++ ·) = fun _ => CandidateOutcome.retry := by
      funext v
      simp only [Function.comp_apply, attemptOut, List.take_left' hsl, hc]
    show _ = PMF.pure CandidateOutcome.retry
    rw [e]
    exact StreamWalk.map_const' _ _
  · have e : attemptOut run ctx ∘ (s ++ ·) = attemptOutcome ∘ run st := by
      funext v
      simp only [Function.comp_apply, attemptOut, List.take_left' hsl, List.drop_left' hsl, hc]
    show _ = law st
    rw [e]
    exact outcome_dist len run law hsplit st r

variable (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome)

/-- Target distribution of the remaining `N` attempts after the observations `hist`. -/
noncomputable def trDist (N : ℕ) (hist : List CandidateOutcome) :
    PMF (Option (List CandidateOutcome)) :=
  (seqDist (attemptKernel req (saltAtt law) pad) N hist).map some

theorem trDist_zero (hist : List CandidateOutcome) :
    trDist law req pad 0 hist = PMF.pure (some []) := by
  unfold trDist; simp [seqDist, PMF.pure_map]

theorem trDist_none {N : ℕ} {hist : List CandidateOutcome} (hr : req hist = none) :
    trDist law req pad (N + 1) hist =
      (trDist law req pad N (hist ++ [pad])).map (Option.map (pad :: ·)) := by
  unfold trDist
  simp only [seqDist]
  rw [attemptKernel_stop req _ pad hist hr, PMF.pure_bind, PMF.map_comp, PMF.map_comp]
  rfl

theorem trDist_some {N : ℕ} {hist : List CandidateOutcome} {ctx : AttemptCtx}
    (hr : req hist = some ctx) :
    trDist law req pad (N + 1) hist =
      (saltAtt law ctx).bind fun o =>
        (trDist law req pad N (hist ++ [o])).map (Option.map (o :: ·)) := by
  unfold trDist
  simp only [seqDist]
  rw [attemptKernel_some req _ pad hist ctx hr, PMF.map_bind]
  congr 1
  funext o
  rw [PMF.map_comp, PMF.map_comp]
  rfl

/-- Conditional on every history, a call with a request uses one new
stream, while padding a stopped transcript consumes none. -/
theorem attempt_dist (r : ℕ)
    (tr : ℕ → List CandidateOutcome → List (List ℕ) → Option (List CandidateOutcome))
    (hz : ∀ hist tps, tr 0 hist tps = some [])
    (hstop : ∀ N hist tps, req hist = none →
      tr (N+1) hist tps = (tr N (hist ++ [pad]) tps).map (pad :: ·))
    (hread : ∀ N hist ctx (z : List ℕ) rest, req hist = some ctx → z.length = saltLen + len + r →
      tr (N+1) hist (z :: rest) =
        (tr N (hist ++ [attemptOut run ctx z]) rest).map (attemptOut run ctx z :: ·))
    (hdist : ∀ ctx, (streamDist (saltLen + len + r)).map (attemptOut run ctx) = saltAtt law ctx) :
    ∀ (N : ℕ) (hist : List CandidateOutcome) (M : ℕ), N ≤ M →
      (seqDist (fun _ => streamDist (saltLen + len + r)) M []).map (tr N hist) =
        trDist law req pad N hist := by
  intro N
  induction N with
  | zero =>
    intro hist M _
    rw [trDist_zero]
    rw [show tr 0 hist = (fun _ => some []) from funext (hz hist)]
    exact StreamWalk.map_const' _ _
  | succ N ih =>
    intro hist M hM
    cases hr : req hist with
    | none =>
      rw [trDist_none law req pad hr, ← ih (hist ++ [pad]) M (by omega), PMF.map_comp]
      congr 1
      funext tps
      exact hstop N hist tps hr
    | some ctx =>
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rw [trDist_some law req pad hr, ← hdist ctx, PMF.bind_map]
      rw [show seqDist (fun _ => streamDist (saltLen + len + r)) (M' + 1) [] =
          (streamDist (saltLen + len + r)).bind
          (fun z => (seqDist (fun _ => streamDist (saltLen + len + r)) M' ([] ++ [z])).map
            (List.cons z)) from rfl,
        PMF.map_bind]
      refine bind_congr_support _ _ _ fun z hz => ?_
      have hzl := (StreamWalk.streamDist_support_length _ _ hz).1
      simp only [Function.comp_apply]
      rw [Theorem5.k4_seqDist_const (streamDist (saltLen + len + r)) M' ([] ++ [z]) [],
        PMF.map_comp,
        ← ih (hist ++ [attemptOut run ctx z]) M' (by omega), PMF.map_comp]
      congr 1
      funext tps
      exact hread N hist ctx z tps hr hzl

end Attempts

end CandidateStream
end FalconQ64.Math
