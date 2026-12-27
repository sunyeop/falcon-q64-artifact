/-
The operational model is also used in the full development. The numerical
bounds at the end of this file describe the earlier attempt budget.
`Cert.FullQueryLoss` gives the full-paper query bounds.

Rust signer (grouped direct leaf sampler, Falcon+ retry rule): the mathematical model of the signer
that the end-to-end statement `Spec.DirectSigner.theorem5_direct_rust` refers to. No Rust
declaration is used here (the code-level statements are in `Spec/DirectCode.lean` and
`Spec/DirectSigner.lean`). Paper: `signing.tex` Algorithm `alg:sign` and its paragraph on
retries; `gates.tex` Section `sec:signing-encodings`.

Signing call (`signing/mod.rs`, `sign_in_domain`, `sample_attempt`).
* `mu = SHAKE(hashed_public ‖ [0, |ctx|] ‖ ctx ‖ msg)`, `hedged = SHAKE(domain ‖ hashed_fg ‖ mu ‖ seed)`
  (`Spec.SignLoop.SignInput.mu`, `hedged`).
* Attempt `a = 0, 1, …` (Falcon+ retry rule): its pseudorandom stream is `SHAKE(hedged ‖ LEB128(a))`
  (`attempt_label`, `pseudorandom_stream`: the salt is read from the reader into the 40-byte salt, and
  the leaf sampler reads the following bytes from the same reader, 376 bytes per block); the target
  is `hash_to_point(SHAKE(salt ‖ mu))` and the two center vectors are recomputed from it
  (`hash_to_point`, `signing_centers`). A rejected candidate starts attempt `a + 1`; an accepted
  candidate returns `salt ‖ encode(z1)`; an integer-part failure returns `None`. Attempts are
  unbounded; the code's attempt index is a checked 64-bit counter (`checked_add(1)?`), so the
  attempt with index `2^64 - 1` fails even when its candidate is accepted.
* `attemptTarget` is the target of an attempt as a function of its salt; `hash_to_point` is modelled
  with a bound `K` on the number of HashToPoint output words (`SignLoop.hashToPoint`). An attempt
  whose target needs more than `K` words has no modelled target (`none`).

Per-attempt transcript. The adversary sees every attempt outcome (`.retry`, `.accept sig`,
`.arithmeticFailure`), so it observes signatures, failures and attempt counts. Each attempt reads
its own independent pseudorandom stream (`directAttemptTranscript`): its salt, the target from the call context,
then a candidate (`directStreamAttempt`, `directStreamLen n` sampler bytes). Its distribution
(`saltAtt att ctx`) is a uniform 40-byte salt followed by the candidate distribution `att` at the salt's
target; an attempt without modelled target counts as a rejected attempt. Every comparison distribution of the
forgery bound (`attV1`, the ideal `Math.Theorem5.attP`, the integer-reconstruction signer
`Math.IntegerReference.attInt`) is used with the same rule `saltAtt`.

Model of the leaf sampler: `sample_pair` starts a fresh `LeafGroup` (counter 0) per candidate; leaf
`k` of a half-tree has pair slot `(!off) & 63 = k mod 64` (`n/2` is a multiple of 64), so the
traversal step `i` of the candidate is draw `i mod 128` of block `i / 128`, and a block is read
from the reader (and pre-decoded) at every step `i ≡ 0 (mod 128)`: `directDraw` keeps
`(unread stream, block, used, count)`. A candidate reads `376 · (2n/128)` bytes (`directStreamLen`:
3008 / 6016). Distributions: `distQd` (the direct sampler, hidden reserve count reset at every block),
`distV1` (the Gaussian at the computed center and stored standard deviation conditioned on the forty offsets,
with unit weights in `directTreeData`), `Math.CandidateDist.distP` (ideal).
-/
import FalconQ64.Spec.DirectGroup
import FalconQ64.Spec.SignAttempt
import FalconQ64.Spec.Stream
import FalconQ64.Math.CandidateDist
import FalconQ64.Math.Theorem5
import FalconQ64.Math.ForgeryBound
import FalconQ64.Math.EventTransfer

set_option autoImplicit false

namespace FalconQ64.Spec.DirectSigner

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap rangeFails)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.KeyDomain (Poly)
open scoped ENNReal

/-! ### Signing calls -/

/-- The SHAKE model of key preparation: `xof p N` is the first `N` bytes of `X p`. -/
def prepXof (X : List ℕ → ℕ → ℕ) : Expand.Xof := fun p N => SignLoop.prefixBytes (X p) N

/-- Outputs of the calls in an attempt transcript: rejected attempts are not call results. -/
def callResults : List CandidateOutcome → List (Option (List ℕ))
  | [] => []
  | .retry :: os => callResults os
  | .accept sig :: os => some sig :: callResults os
  | .arithmeticFailure :: os => none :: callResults os

/-- An adaptive adversary: the context and message of the next call from the outputs so far, and
the entropy of call `j`. -/
structure Adversary where
  next : List (Option (List ℕ)) → List ℕ × List ℕ
  ent : ℕ → List ℕ

/-- Input of the next call after the outputs `outs`. -/
def callInput (t : Storage.ExpandedKey) (domain : List ℕ) (adv : Adversary)
    (outs : List (Option (List ℕ))) : SignLoop.SignInput :=
  ⟨t.hashPub, t.seed, (adv.next outs).1, (adv.next outs).2, adv.ent outs.length, domain⟩

/-! ### The Falcon+ retry rule -/

/-- Salt bytes at the start of every pseudorandom stream. -/
def saltLen : ℕ := 40

/-- `attempt_label`: unsigned LEB128 (seven bits per byte, low group first, the high bit set on
every byte but the last). -/
def attemptLabel (a : ℕ) : List ℕ :=
  if h : a < 128 then [a] else (a % 128 + 128) :: attemptLabel (a / 128)
termination_by a
decreasing_by omega

/-- The pseudorandom stream of attempt `a`: `SHAKE(hedged ‖ LEB128(a))` (`pseudorandom_stream`). -/
def attemptStream (X : List ℕ → ℕ → ℕ) (I : SignLoop.SignInput) (a : ℕ) : ℕ → ℕ :=
  X (I.hedged X ++ attemptLabel a)

/-- The first `L` bytes of the pseudorandom stream of attempt `a` (salt included). -/
def attemptStreamPrefix (X : List ℕ → ℕ → ℕ) (I : SignLoop.SignInput) (a L : ℕ) : List ℕ :=
  SignLoop.prefixBytes (attemptStream X I a) L

/-- The signing target of an attempt with salt `salt` and target coefficients `c`: the salt is
the salt of the signature, the centers are recomputed from `c` (`signing_centers`). -/
def signTargetAt (t : Storage.ExpandedKey) (salt c : List ℕ) : SignTarget :=
  ⟨salt, Output.targetWords (c.map fun x : ℕ => (x : ℤ)), (SignLoop.signCenters t c).1,
    (SignLoop.signCenters t c).2⟩

/-- The target of an attempt as a function of its salt: `hash_to_point(SHAKE(salt ‖ mu))` within
`K` words of the hash stream. -/
def attemptTarget (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (K : ℕ) (I : SignLoop.SignInput)
    (salt : List ℕ) : Option SignTarget :=
  (SignLoop.hashToPoint t.n K (X (salt ++ I.mu X))).map (signTargetAt t salt)

/-- Context of a signing call: the target of an attempt as a function of its salt. -/
abbrev AttemptCtx := List ℕ → Option SignTarget

/-- Request rule of the code's experiment: the context of the call that the next attempt belongs
to (the adversary's next call after the outputs of the attempts so far). -/
def codeReq (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (domain : List ℕ) (adv : Adversary)
    (K : ℕ) (hist : List CandidateOutcome) : Option AttemptCtx :=
  some (attemptTarget X t K (callInput t domain adv (callResults hist)))

/-- Index of the next attempt inside its call: the number of trailing rejected attempts. -/
def attemptIndex (hist : List CandidateOutcome) : ℕ :=
  (hist.reverse.takeWhile fun o => decide (o = .retry)).length

/-- The pseudorandom streams of the attempts are the SHAKE256 outputs of the code: attempt `j` of the run (outcomes
`os`) is attempt `attemptIndex (os.take j)` of the call with input
`callInput … (callResults (os.take j))`, and its pseudorandom stream `tps[j]` is the first `L` bytes of
`SHAKE(hedged ‖ LEB128(attemptIndex))`. -/
def StreamModel (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (domain : List ℕ) (adv : Adversary)
    (L : ℕ) (os : List CandidateOutcome) (tps : List (List ℕ)) : Prop :=
  ∀ j (hj : j < tps.length),
    attemptStreamPrefix X (callInput t domain adv (callResults (os.take j))) (attemptIndex (os.take j)) L =
      tps[j]

/-! ### The grouped direct leaf oracle (state interface) -/

/-- State of the leaf oracle during a candidate: unread part of the pseudorandom stream, current block, the
group's counter `used`, and the number of coordinates drawn so far in the candidate. -/
structure DirectState where
  stream : List ℕ
  block : Block376
  used : ℕ
  count : ℕ

/-- State at the start of a candidate (`LeafGroup::new`: zero bytes, `used = 0`). -/
def directStart (tape : List ℕ) : DirectState := ⟨tape, fun _ => 0, 0, 0⟩

/-- **The grouped direct leaf oracle** for `Spec.Walk.drive`: draw number `count` of the candidate
is draw `count mod 128` of the current block; at `count ≡ 0 (mod 128)` the next 376 bytes of the pseudorandom stream are
read and the counter reset (`LeafGroup::draw` at slot 0). Isigma word = the stored leaf word of `slot`;
center word = `c mod 2^64`; the virtual integer is `⌊c/2^64⌋ + output`. `.stuck` only if the pseudorandom stream
is too short. -/
def directDraw (deg : Degree) (leaves : List ℕ) (s : DirectState) (slot : ℕ) (c : ℤ) :
    Draw DirectState :=
  let fresh : Prop := s.count % positions = 0
  if fresh ∧ s.stream.length < blockBytes then .stuck
  else
    let blk := if fresh then Block376.ofList (s.stream.take blockBytes) else s.block
    let rest := if fresh then s.stream.drop blockBytes else s.stream
    let used := if fresh then 0 else s.used
    let w := leaves.getD slot 0
    let r := one deg (c % 2 ^ 64).toNat (prefixOf blk (s.count % positions)) (scaledSquareOf w)
      (scaleOf w) blk used
    .ok (c / 2 ^ 64 + r.1) ⟨rest, blk, r.2, s.count + 1⟩

/-- Bytes of the pseudorandom stream read by a candidate: `376 · (2n/128)`. -/
def directStreamLen (n : ℕ) : ℕ := blockBytes * (2 * n / positions)

/-- A candidate on the sampler bytes of a pseudorandom stream (the direct oracle of degree `degreeOf t.logn`; no fuel). -/
def directStreamAttempt (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget) (tape : List ℕ) :
    SignLoop.Attempt (List ℕ) :=
  match drive (fxArith S t) t.n st.tg (directDraw (Storage.degreeOf t.logn) t.leaves)
      (directStart tape) with
  | .ok _ zs s => .done (candidateMap S t st zs) s.stream
  | .stop => .stop
  | .stuck => .stuck

/-- No sampled coordinate of the candidate history `zs` has magnitude at least `18433` (the
first part of the exceptional event `Math.GateEvents.bad`). On such a history the code's
reconstruction (`mq2::signed_to_int`, `mq2::sub_poly`) has no checked-arithmetic failure. -/
def NoReconException (n : ℕ) (zs : List ℤ) : Prop :=
  ∀ k : Fin n, |(histVec n zs).1 k| < 18433 ∧ |(histVec n zs).2 k| < 18433

/-- A candidate on the sampler bytes of a pseudorandom stream is regular if the history of its traversal has no exceptional
coordinate (`NoReconException`). -/
def directStreamRegular (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget) (tape : List ℕ) :
    Prop :=
  ∀ out zs s, drive (fxArith S t) t.n st.tg (directDraw (Storage.degreeOf t.logn) t.leaves)
    (directStart tape) = .ok out zs s → NoReconException t.n zs

/-- Every attempt of an attempt list `os` on the pseudorandom streams `tps` is regular: for attempt `p` with
pseudorandom stream `T`, context `ctx` of the request rule and target `st` of its salt, the candidate on the rest
of `T` is regular. -/
def AttemptsRegular (S : Tables) (t : Storage.ExpandedKey)
    (req : List CandidateOutcome → Option AttemptCtx) (tps : List (List ℕ))
    (os : List CandidateOutcome) : Prop :=
  ∀ p, p < os.length → ∀ T, tps[p]? = some T → ∀ ctx, req (os.take p) = some ctx →
    ∀ st, ctx (T.take saltLen) = some st → directStreamRegular S t st (T.drop saltLen)

/-- **`N` attempts, one pseudorandom stream per attempt** (Falcon+): attempt `j` reads the pseudorandom stream `tps[j]`; its first
`saltLen` bytes are the salt, the target comes from the call context, then a candidate reads the
rest. `req = none` pads without reading a pseudorandom stream. An attempt whose target is not modelled records
`miss` (`none`: the transcript is undefined). -/
def directAttemptTranscript (S : Tables) (t : Storage.ExpandedKey)
    (req : List CandidateOutcome → Option AttemptCtx) (pad : CandidateOutcome)
    (miss : Option CandidateOutcome) :
    ℕ → List CandidateOutcome → List (List ℕ) → Option (List CandidateOutcome)
  | 0, _, _ => some []
  | N + 1, hist, tps =>
    match req hist with
    | none => (directAttemptTranscript S t req pad miss N (hist ++ [pad]) tps).map (pad :: ·)
    | some ctx =>
      match ctx ((tps.headD []).take saltLen) with
      | none =>
        match miss with
        | none => none
        | some o => (directAttemptTranscript S t req pad miss N (hist ++ [o]) tps.tail).map (o :: ·)
      | some st =>
        match directStreamAttempt S t st ((tps.headD []).drop saltLen) with
        | .done o _ =>
          (directAttemptTranscript S t req pad miss N (hist ++ [o]) tps.tail).map (o :: ·)
        | _ => none

/-- **A Falcon+ attempt**: a uniform salt of `saltLen` bytes, then the candidate distribution at its
target; an attempt without target is a rejected attempt. -/
noncomputable def saltAtt (att : SignTarget → PMF CandidateOutcome) (ctx : AttemptCtx) :
    PMF CandidateOutcome :=
  (streamDist saltLen).bind fun salt =>
    match ctx salt with
    | some st => att st
    | none => PMF.pure .retry

/-! ### Policy and support interfaces -/

/-- An in-block policy is admitted for a degree if every standard deviation is a valid stored leaf word
(`valid_entries` in `from_prepared`: `V₋ ≤ inv ≤ V₊`) and the two center words are `u64`. -/
def PolicyAdmitted (deg : Degree) (π : Policy) : Prop :=
  ∀ prev : List ℤ, (isigmaBounds deg).1 ≤ (π prev).isigma ∧
    (π prev).isigma ≤ (isigmaBounds deg).2 ∧ (π prev).c0 < 2 ^ 64 ∧ (π prev).c1 < 2 ^ 64

/-- The 37 outputs of a draw relative to `⌊c⌋`: `m ± r`, `m ∈ {0, 1}`, `r ≤ 18`
(`DirectGroup.oneCore_out_mem`), within the forty offsets. -/
def directOffsets : Finset ℤ := Finset.Icc (-18) 19

theorem directOffsets_subset : directOffsets ⊆ Math.offsets := by
  intro x hx
  simp only [directOffsets, Math.offsets, Finset.mem_Icc] at hx ⊢
  omega

/-! ### Distributions -/

/-- The comparison kernel of a block: the discrete Gaussian on `ℤ` at center `c/2^64` with
reciprocal standard deviation `w/2^64` (`σ = 2^64/w`, the stored standard deviation), parameters from `drawParams`. -/
noncomputable def gaussKernel (π : Policy) : PathDist.Kernel ℤ := fun prev =>
  let h := drawParams π prev
  Math.CandidateDist.gaussPMF ((h.2 : ℝ) / 2 ^ 64) ((h.1 : ℝ) / 2 ^ 64)

/-- `G_block`: 128 Gaussian draws with the same policy. -/
noncomputable def gaussBlockDist (π : Policy) : PMF (List ℤ) :=
  PathDist.seqDist (gaussKernel π) positions []

/-- Finite-support prefix data with unit weights: `S_h = ⌊c_h⌋ + [-19, 20]`, stored standard deviation,
computed center, ideal standard deviation and center (`Math.CandidateDist.adaptiveData`) and `w = 1`. -/
noncomputable def directTreeData (S : Tables) (t : Storage.ExpandedKey) {n : ℕ} (f g F G : Poly n)
    (tg : Target) : Math.Adaptive.PrefixData :=
  { Math.CandidateDist.adaptiveData S t f g F G tg with w := fun _ _ => 1 }

/-- `V1`'s kernel: the Gaussian at the computed center and stored standard deviation conditioned on the forty
offsets (`vKernel` of `directTreeData`, as a `PMF`). -/
noncomputable def v1Kernel (S : Tables) (t : Storage.ExpandedKey) {n : ℕ} (f g F G : Poly n)
    (tg : Target) : PathDist.Kernel ℤ := fun h =>
  Math.CandidateDist.normalizeOr
    (fun z => ENNReal.ofReal ((directTreeData S t f g F G tg).vWeight h z)) 0

/-- `V1`: the intermediate path distribution of a candidate. -/
noncomputable def distV1 (S : Tables) (t : Storage.ExpandedKey) {n : ℕ} (f g F G : Poly n)
    (tg : Target) : PMF (List ℤ) :=
  PathDist.seqDist (v1Kernel S t f g F G tg) (2 * t.n) []

/-- `Q_direct`'s kernel on (virtual integer, remaining reserve words): the computed fixed-point
center `c` of the step, the stored standard deviation of its slot, `k = 7` at the start of every block. -/
noncomputable def directQKernel (S : Tables) (t : Storage.ExpandedKey) (tg : Target) :
    PathDist.Kernel (ℤ × ℕ) := fun pre =>
  let i := pre.length
  let c := Math.CandidateDist.fxCenter S t tg (pre.map Prod.fst)
  let w := t.leaves.getD (stepSlot t.n i) 0
  let k := if i % positions = 0 then suffixCount else (pre.getLast?.map Prod.snd).getD suffixCount
  (K (Storage.degreeOf t.logn) (w, (c % 2 ^ 64).toNat) k).map fun zk => (c / 2 ^ 64 + zk.1, zk.2)

/-- `Q_direct`: the implemented path distribution of a candidate. -/
noncomputable def distQd (S : Tables) (t : Storage.ExpandedKey) (tg : Target) : PMF (List ℤ) :=
  (PathDist.seqDist (directQKernel S t tg) (2 * t.n) []).map (List.map Prod.fst)

/-- Candidate distributions through the common output map. -/
noncomputable def attQd (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget) : PMF CandidateOutcome :=
  (distQd S t st.tg).map (candidateMap S t st)

noncomputable def attV1 (S : Tables) (t : Storage.ExpandedKey) {n : ℕ} (f g F G : Poly n)
    (st : SignTarget) : PMF CandidateOutcome :=
  (distV1 S t f g F G st.tg).map (candidateMap S t st)

/-! ### Numbers -/

/-- Rényi order of the block bound: 1880 (Falcon-512), 3072 (Falcon-1024). -/
noncomputable def directBeta : Degree → ℝ
  | .n512 => 1880
  | .n1024 => 3072

/-- Rényi order of the tree comparison `D_γ(V1 ‖ P)`: 5120 (Falcon-512), 1664 (Falcon-1024). -/
def directGamma : Degree → ℕ
  | .n512 => 5120
  | .n1024 => 1664

/-- Per-coordinate target `δ = 2^-s` of the block bound, `s = 78.769` (Falcon-512) and
`s = 79.873` (Falcon-1024). The reserve recursion of the grouped sampler (`Cert.DirectReserve`,
fresh one-step factor `A = exp((β-1) u 2^-77)`, `u = 0.29 / 0.13`) stays below `2^-s`. -/
noncomputable def directDelta : Degree → ℝ
  | .n512 => (2 : ℝ) ^ (-(78769 : ℝ) / 1000)
  | .n1024 => (2 : ℝ) ^ (-(79873 : ℝ) / 1000)

/-- Numerator of the certified tree bound `X̂_γ = xNum / 2^180` at `γ = directGamma`
(the bounded-residual evaluation of `Cert.BoundedBudget` with the common tail at order `γ`). -/
def directXNum : Degree → ℕ
  | .n512 => 1420979548759274098458715218968721
  | .n1024 => 9278510381281497194449773798738517

/-- Integer-reconstruction exception probability `ε = 2^-871 / 2^-870` per candidate; its event is
`Math.GateEvents.bad` (`Math.IntegerReference.attP_attInt_tv`). -/
noncomputable def directEps (n : ℕ) : ℝ :=
  if n = 512 then (2 : ℝ) ^ (-(871 : ℝ)) else (2 : ℝ) ^ (-(870 : ℝ))

/-- `T = N X̂_γ / ln 2` bits, `X̂_γ = directXNum / 2^180`, `γ = directGamma`. -/
noncomputable def directT (n N : ℕ) : ℝ :=
  N * ((directXNum (Math.CandidateDist.degOf n) : ℝ) / 2 ^ 180) / Real.log 2

/-- `B = N · 2n · δ / ln 2` bits. -/
noncomputable def directB (n N : ℕ) : ℝ :=
  N * (2 * n) * directDelta (Math.CandidateDist.degOf n) / Real.log 2

/-- Forgery-exponent loss `(1-ab)λ + abT + bB + ab N 2^λ ε / ln 2` (`a = (γ-1)/γ`,
`b = (β-1)/β`, `γ = directGamma`), the first three terms being `Math.lossL γ β λ T B`. -/
noncomputable def directLoss (n N : ℕ) : ℝ :=
  let β := directBeta (Math.CandidateDist.degOf n)
  let γ : ℝ := directGamma (Math.CandidateDist.degOf n)
  let lam := Math.ForgeryBound.lamTable n
  Math.lossL γ β lam (directT n N) (directB n N) +
    ((γ - 1) / γ) * ((β - 1) / β) * N * (2 : ℝ) ^ lam * directEps n / Real.log 2

/-- The loss of `directLoss` at an arbitrary security level `λ`:
`(1-ab)λ + abT + bB + ab N 2^λ ε / ln 2`; `directLoss n N = directLossAt n N (lamTable n)`. -/
noncomputable def directLossAt (n N : ℕ) (lam : ℝ) : ℝ :=
  Math.lossL (directGamma (Math.CandidateDist.degOf n) : ℝ) (directBeta (Math.CandidateDist.degOf n))
      lam (directT n N) (directB n N) +
    (((directGamma (Math.CandidateDist.degOf n) : ℝ) - 1) / (directGamma (Math.CandidateDist.degOf n) : ℝ)) *
      ((directBeta (Math.CandidateDist.degOf n) - 1) / directBeta (Math.CandidateDist.degOf n)) * N *
      (2 : ℝ) ^ lam * directEps n / Real.log 2

theorem directLoss_eq_at (n N : ℕ) :
    directLoss n N = directLossAt n N (Math.ForgeryBound.lamTable n) := rfl

/-- Printed limits `0.171` / `0.448` bits. -/
noncomputable def directLossLimit (n : ℕ) : ℝ := if n = 512 then 171 / 1000 else 448 / 1000

/-! ### Target statements of the mathematical part -/

/-- **`uniform_block_dist`**: the distribution of a block under any in-block policy, for each degree. -/
def uniform_block_dist : Prop :=
  ∀ (deg : Degree) (π : Policy), uniformBlock.map (runBlock deg π) = blockDist deg π

/-- **`block_moment_bound`**: `exp(D_β(Q_block ‖ G_block)/128) - 1 < δ` (nats) for every
admitted policy (any earlier history is a parameter of `π`). -/
def block_moment_bound (deg : Degree) (β δ : ℝ) : Prop :=
  ∀ π : Policy, PolicyAdmitted deg π →
    Real.exp (Math.renyiNatPMF β (blockDist deg π) (gaussBlockDist π) / positions) - 1 < δ

/-- The instance: `β = 1880 / 3072`, `δ = 2^-78.769 / 2^-79.873`. -/
def block_moment_target : Prop :=
  ∀ deg : Degree, block_moment_bound deg (directBeta deg) (directDelta deg)

/-- **`direct_loss_numbers`** (proved in `Cert.DirectLoss`): for `N ≤ 2^64` attempts the loss is
below `0.171 / 0.448` bits. -/
def direct_loss_numbers : Prop :=
  ∀ n N : ℕ, (n = 512 ∨ n = 1024) → N ≤ 2 ^ 64 → directLoss n N < directLossLimit n

/-! ### Sanity lemmas -/

theorem attemptLabel_small (a : ℕ) (h : a < 128) : attemptLabel a = [a] := by
  rw [attemptLabel, dite_eq_left h]

theorem directDraw_count (deg : Degree) (leaves : List ℕ) (s : DirectState) (slot : ℕ) (c : ℤ)
    (z : ℤ) (s' : DirectState) (h : directDraw deg leaves s slot c = .ok z s') :
    s'.count = s.count + 1 := by
  unfold directDraw at h
  dsimp only at h
  split_ifs at h <;> cases h <;> rfl

end FalconQ64.Spec.DirectSigner
