/-
The independent80 sampler in the fixed-point traversal.
Each 64-draw block contains 128 prefix bytes followed by 512 low-word bytes.
There is no hidden reserve count. The signer's targets, retry rules, center
formulas, reconstruction and gates are shared with the 376-byte configuration.
-/
import FalconQ64.Spec.DirectModel
import FalconQ64.Spec.IndependentDist

set_option autoImplicit false

namespace FalconQ64.Spec.IndependentSigner

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.DirectGroup (scaledSquareOf scaleOf)
open FalconQ64.Spec.DirectSigner (NoReconException AttemptCtx saltLen)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.Output (CandidateOutcome)

/-- Unconsumed bytes, current input block and number of coordinates already sampled. -/
structure DirectState where
  stream : List ℕ
  block : Block640
  count : ℕ

def directStart (tape : List ℕ) : DirectState := ⟨tape, fun _ => 0, 0⟩

/-- Coordinate `i` in the candidate uses both the prefix and the low word at
position `i % 64` of block `i / 64`. The block is read at its first coordinate. -/
def directDraw (deg : Degree) (leaves : List ℕ) (s : DirectState) (slot : ℕ) (c : ℤ) :
    Draw DirectState :=
  let fresh : Prop := s.count % positions = 0
  if fresh ∧ s.stream.length < blockBytes then .stuck
  else
    let blk := if fresh then Block640.ofList (s.stream.take blockBytes) else s.block
    let rest := if fresh then s.stream.drop blockBytes else s.stream
    let w := leaves.getD slot 0
    let i := s.count % positions
    let r := one deg (c % 2 ^ 64).toNat (prefixOf blk i) (scaledSquareOf w)
      (scaleOf w) blk i
    .ok (c / 2 ^ 64 + r) ⟨rest, blk, s.count + 1⟩

theorem directDraw_count (deg : Degree) (leaves : List ℕ) (s : DirectState) (slot : ℕ) (c : ℤ)
    (z : ℤ) (s' : DirectState) (h : directDraw deg leaves s slot c = .ok z s') :
    s'.count = s.count + 1 := by
  unfold directDraw at h
  dsimp only at h
  split_ifs at h <;> cases h <;> rfl

/-- Number of sampler bytes consumed per candidate, excluding the salt. -/
def directStreamLen (n : ℕ) : ℕ := blockBytes * (2 * n / positions)

theorem directStreamLen_eq (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    directStreamLen n = 20 * n := by
  rcases hn with rfl | rfl <;> rfl

def directStreamAttempt (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget) (tape : List ℕ) :
    SignLoop.Attempt (List ℕ) :=
  match drive (fxArith S t) t.n st.tg (directDraw (Storage.degreeOf t.logn) t.leaves)
      (directStart tape) with
  | .ok _ zs s => .done (candidateMap S t st zs) s.stream
  | .stop => .stop
  | .stuck => .stuck

def directStreamRegular (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget) (tape : List ℕ) :
    Prop :=
  ∀ out zs s, drive (fxArith S t) t.n st.tg (directDraw (Storage.degreeOf t.logn) t.leaves)
    (directStart tape) = .ok out zs s → NoReconException t.n zs

def AttemptsRegular (S : Tables) (t : Storage.ExpandedKey)
    (req : List CandidateOutcome → Option AttemptCtx) (tps : List (List ℕ))
    (os : List CandidateOutcome) : Prop :=
  ∀ p, p < os.length → ∀ T, tps[p]? = some T → ∀ ctx, req (os.take p) = some ctx →
    ∀ st, ctx (T.take saltLen) = some st → directStreamRegular S t st (T.drop saltLen)

/-- Attempt window. A stopped observer is padded without consuming another stream.
A missing target has the supplied interpretation `miss`. -/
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

/-- At each computed center use an independent uniform 80-bit input.
The distributional proof identifies this idealization with the 640-byte reads. -/
noncomputable def directQKernel (S : Tables) (t : Storage.ExpandedKey) (tg : Target) :
    PathDist.Kernel ℤ := fun pre =>
  let c := Math.CandidateDist.fxCenter S t tg pre
  let w := t.leaves.getD (stepSlot t.n pre.length) 0
  (K (Storage.degreeOf t.logn) (w, (c % 2 ^ 64).toNat)).map fun z => c / 2 ^ 64 + z

noncomputable def distQd (S : Tables) (t : Storage.ExpandedKey) (tg : Target) : PMF (List ℤ) :=
  PathDist.seqDist (directQKernel S t tg) (2 * t.n) []

noncomputable def attQd (S : Tables) (t : Storage.ExpandedKey) (st : SignTarget) : PMF CandidateOutcome :=
  (distQd S t st.tg).map (candidateMap S t st)

end FalconQ64.Spec.IndependentSigner
