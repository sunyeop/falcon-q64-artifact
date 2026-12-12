/-
End-to-end target of the Rust signer (grouped direct leaf sampler, Falcon+ retry rule):
the SHAKE hypotheses of the code and the statement `theorem5_direct_rust` (a `def … : Prop`,
nothing is assumed). The mathematical model of the signer is `Spec/DirectModel.lean`, the
code-level interface (`KeyView`, the reader relations `Streams` / `streamDelivers`,
`directCodeTables`, the leaf-sampler statements) is `Spec/DirectCode.lean`.
The stored public-key hash is copied by key preparation without a check; the statement takes
`stored hash = SHAKE256(encoded public key)` as a hypothesis (key registration).

The statement is proved as `Refine.Theorem5Direct.theorem5_direct_rust_holds` from
`Refine.DirectOutput.direct_code_transcript` (clause 1), `Math.DirectCandidate.transcript_clause2`
(clause 2), `Math.DirectTransfer.direct_transcript_QdV1_target`, `Math.DirectTree.direct_transcript_V1P`
(clause 3) and `Cert.DirectLoss.direct_loss_numbers_holds` (clause 4).
-/
import FalconQ64.Spec.DirectCode
import FalconQ64.Math.GateEvents

set_option autoImplicit false

namespace FalconQ64.Spec.DirectSigner

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap rangeFails)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.KeyDomain (Poly)
open scoped ENNReal

/-! ### The SHAKE hypotheses -/

/-- The SHAKE hypothesis of the signer: `signing::xof(parts)` returns a reader that delivers the
stream `X` of the concatenated parts. -/
def XofStreams (X : List ℕ → ℕ → ℕ) : Prop :=
  ∀ parts : Slice (Slice Std.U8), ∃ r, signing.xof parts = ok r ∧
    ∀ k, Streams k r (X (parts.val.flatMap fun p => bytesOf p.val))

/-- The SHAKE hypothesis of key preparation: `preparation::shake::<N>(data)` returns the first
`N` bytes of `xof data`. -/
def ShakeRefines (xof : Expand.Xof) : Prop :=
  ∀ (N : Std.Usize) (data : Slice Std.U8),
    ∃ out : Std.Array Std.U8 N, preparation.shake N data = ok out ∧
      bytesOf out.val = xof (bytesOf data.val) N.val

/-- The SHAKE hypothesis on `Shake256Reader::clear` (opaque in the extraction): it returns. The
cleared reader is not read again (`sample_attempt` drops it). -/
def ClearOk : Prop := ∀ r : shake.Shake256Reader, ∃ r', shake.Shake256Reader.clear r = ok r'

/-! ### Call outputs -/

/-- The signature area `out[..len]` after a call: on a signature `sig` the call returns
`Some(len)` and the area holds `sig`; on a failure it returns `None` and the area is zero. The
bytes after the area are not written. -/
def callOut (len : ℕ) (expected : Option (List ℕ)) (r : Option Std.Usize) (out out' : List ℕ) : Prop :=
  out'.drop len = out.drop len ∧
  match expected with
  | some sig => r.map (·.val) = some len ∧ out'.take len = sig
  | none => r = none ∧ out'.take len = List.replicate len 0

/-- A history outside the exceptional event `Math.GateEvents.bad` (for any key and target) has
no exceptional coordinate, so the probability of an irregular attempt is at most the probability
of `bad` (`ε` per attempt in `Math.IntegerReference`). -/
theorem noReconException_of_not_bad {n : ℕ} (f g F G : Poly n) (c : Fin n → Fin 12289)
    (zs : List ℤ) (h : zs ∉ Math.GateEvents.bad f g F G c) : NoReconException n zs := by
  intro k
  by_contra hk
  apply h
  left
  refine ⟨k, ?_⟩
  rw [not_and_or] at hk
  rcases hk with hk | hk
  · left; exact le_of_not_gt hk
  · right; exact le_of_not_gt hk

/-! ### The target statement -/

/-- **`theorem5_direct_rust`**: a SHAKE model `X`; for a key-domain input `prepare_key_q64` returns
a record `t` that `from_prepared` reads as `key`, and for every adversary and `N < 2^64` attempts
(Falcon+ rule: attempt `a` of a call reads its own pseudorandom stream `SHAKE(hedged ‖ LEB128(a))`, salt first;
the bound `N < 2^64` keeps the code's `u64` attempt counter, whose increment is checked, from
overflowing):
(1) the code's call outputs are the call results of the per-attempt transcript
    `directAttemptTranscript` on the attempts' pseudorandom streams (`StreamModel`), for every output buffer
    of at least `sigLength` bytes and a workspace of the key's degree (`callOut`), provided no
    attempt has a sampled coordinate `|z_i| ≥ 18433` (`AttemptsRegular`; the irregular
    attempts lie in `Math.GateEvents.bad`, `noReconException_of_not_bad`);
(2) on independent uniform pseudorandom streams the distribution of this transcript equals the transcript distribution
    of the salted direct attempts `saltAtt (attQd …)` (an attempt reads `saltLen + directStreamLen n`
    bytes);
(3) `D_β(Q_direct ‖ V1) ≤ B` and `D_γ(V1 ‖ P) ≤ T` bits for the code's request rule, both sides with
    the per-attempt salt (`γ = directGamma`);
(4) the forgery-exponent loss is below `0.171 / 0.448` bits. -/
def theorem5_direct_rust : Prop :=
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
              (bytesOf out.val) (bytesOf out'.val)) ∧
      -- (2) exact transcript distribution on uniform pseudorandom streams
      (Math.Theorem5.callStreams N (saltLen + directStreamLen t.n + r)).map
          (fun tps => directAttemptTranscript directCodeTables t
            (codeReq X t (bytesOf domain.val) adv K) .retry (some .retry) N [] tps) =
        (PathDist.transcriptDist (codeReq X t (bytesOf domain.val) adv K)
          (saltAtt (attQd directCodeTables t)) .retry N).map some ∧
      -- (3) the two Rényi bounds (bits)
      Math.renyiBitPMF (directBeta (Math.CandidateDist.degOf n))
          (PathDist.transcriptDist (codeReq X t (bytesOf domain.val) adv K)
            (saltAtt (attQd directCodeTables t)) .retry N)
          (PathDist.transcriptDist (codeReq X t (bytesOf domain.val) adv K)
            (saltAtt (attV1 directCodeTables t f g F G)) .retry N) ≤ directB n N ∧
      Math.renyiBitPMF (directGamma (Math.CandidateDist.degOf n))
          (PathDist.transcriptDist (codeReq X t (bytesOf domain.val) adv K)
            (saltAtt (attV1 directCodeTables t f g F G)) .retry N)
          (PathDist.transcriptDist (codeReq X t (bytesOf domain.val) adv K)
            (saltAtt (Math.Theorem5.attP directCodeTables t f g F G)) .retry N) ≤ directT n N ∧
      -- (4) the loss
      directLoss n N < directLossLimit n

end FalconQ64.Spec.DirectSigner
