/-
The earlier Theorem 5 counts attempts. For the query budget, retry
counts and both Rust profiles, use `Refine/FullStatement.lean`.

`Spec.DirectSigner.theorem5_direct_rust` for the Rust signer (fresh salt per attempt as in
Falcon+, SamplerZAC leaf sampler), with no hypotheses beyond those in its statement.

Ingredients.
* Key and setup: `Refine.DirectSetup.prepare_signerSetup_key` (`prepare_key_q64` returns a record
  `t` that `from_prepared` reads as `key`, `KeyView`, the raw `f`/`F` bytes, `Math.SignerSetup`
  with the tables of the code).
* (1) `Refine.DirectOutput.direct_code_transcript` (the extracted `sign_in_domain`,
  `signing/mod.rs`, runs the per-attempt transcript; attempt `a` reads
  `SHAKE(hedged ‖ LEB128(a))`, salt first) with the walk refinement
  `Refine.DirectWalkInst.direct_walk_refines_supported_holds` (`sample_pair` against the virtual
  traversal with the SamplerZAC leaf oracle).
* (2) `Math.DirectCandidate.transcript_clause2` (exact transcript distribution on independent uniform
  pseudorandom streams).
* (3) `Math.DirectTransfer.direct_transcript_QdV1_target` with the block bound
  `Math.DirectBlockClosed.block_moment_target_holds`, and `Math.DirectTree.direct_transcript_V1P`.
* (4) `Cert.DirectLoss.direct_loss_numbers_holds` (stated for `N ≤ 2^64`, used at `N < 2^64`).

Corollary: `direct_forgery_bound` is `Math.DirectTransfer.direct_forgery_transfer_numbers` with the
block bound and the loss numbers discharged; its only hypothesis is the ideal security bound of the
integer-reconstruction experiment with the same fresh-salt rule. `prepare_returnedKey` packages the
record of `prepare_key_q64` as a `Math.ForgeryBound.ReturnedKey` with the tables of the code.
-/
import FalconQ64.Refine.DirectOutput
import FalconQ64.Spec.DirectSigner
import FalconQ64.Refine.DirectWalkInst
import FalconQ64.Refine.DirectSetup
import FalconQ64.Math.DirectCandidate
import FalconQ64.Math.DirectRegular
import FalconQ64.Math.DirectTransfer
import FalconQ64.Math.DirectTree
import FalconQ64.Math.DirectBlockClosed
import FalconQ64.Cert.DirectLoss

set_option autoImplicit false

namespace FalconQ64.Refine.Theorem5Direct

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget)

/-- **`theorem5_direct_rust`**: for a SHAKE model `X` and a key-domain input, `prepare_key_q64`
returns a record that `from_prepared` reads as `key`, and for every adversary and `N < 2^64`
attempts (1) the code's calls are the call results of the per-attempt transcript, (2) on
independent uniform pseudorandom streams this transcript has exactly the distribution of the salted direct
attempts, (3) `D_β(Q_direct ‖ V1) ≤ B` and `D_γ(V1 ‖ P) ≤ T` bits, (4) the loss is below
`0.171 / 0.448` bits. -/
theorem theorem5_direct_rust_holds : FalconQ64.Spec.DirectSigner.theorem5_direct_rust := by
  intro X hX hclear hP raw n f g F G h hE hM hK hH domain adv hctx K N r hN
  obtain ⟨v, t, key, hr, hv, hfrom, hkv, hraw, hS⟩ :=
    DirectSetup.prepare_signerSetup_key (prepXof X) hP raw hE hM hK hH
  refine ⟨v, t, key, hr, hv, hfrom, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun L tps os => DirectOutput.direct_code_transcript
      DirectWalkInst.direct_walk_refines_supported_holds X hX hclear key t hkv hraw hS domain adv
      hctx K N L tps os hN
  · exact Math.DirectCandidate.transcript_clause2 hS (codeReq X t (bytesOf domain.val) adv K) N r
  · exact Math.DirectTransfer.direct_transcript_QdV1_target hS
      (Math.DirectBlockClosed.block_moment_target_holds _) _ _ N
  · exact Math.DirectTree.direct_transcript_V1P hS _ _ N
  · exact Cert.DirectLoss.direct_loss_numbers_holds n N hK.deg hN.le

/-- The record returned by `prepare_key_q64` on a key-domain input, packaged as a
`Math.ForgeryBound.ReturnedKey` (its `SignerSetup` uses the tables of the code,
`directCodeTables`), together with the signing key that `from_prepared` reads from it. -/
theorem prepare_returnedKey (X : List ℕ → ℕ → ℕ) (hP : ShakeRefines (prepXof X))
    (raw : Slice Std.U8) {n : ℕ} {f g F G : KeyDomain.Poly n}
    {h : Fin n → ℕ}
    (hE : KeyDomain.Encoded n (bytesOf raw.val) f g F) (hM : KeyDomain.Matching n f g h)
    (hK : KeyDomain.KeyCond n f g F G)
    (hH : KeyDomain.storedHash n (bytesOf raw.val) =
      prepXof X (KeyDomain.encodePublic (KeyDomain.logn n) (List.ofFn h)) 64) :
    ∃ v, ∃ key, ∃ k : Math.ForgeryBound.ReturnedKey n,
      preparation.prepare_key_q64 raw = ok (some v) ∧
      bytesOf v.val = Storage.encode k.t ∧
      (∀ s : Slice Std.U8, s.val = v.val → signing.SigningKey.from_prepared s = ok (some key)) ∧
      KeyView key k.t ∧ k.S = directCodeTables ∧ k.f = f ∧ k.g = g ∧ k.F = F ∧ k.G = G := by
  obtain ⟨v, t, key, hr, hv, hfrom, hkv, -, hS⟩ :=
    DirectSetup.prepare_signerSetup_key (prepXof X) hP raw hE hM hK hH
  exact ⟨v, key, ⟨_, _, _, _, _, _, f, g, F, G, h, t, hS⟩, hr, hv, hfrom, hkv,
    rfl, rfl, rfl, rfl, rfl⟩

/-- **Forgery-probability corollary** (`Math.DirectTransfer.direct_forgery_transfer_numbers` with
`block_moment_target_holds` and `direct_loss_numbers_holds`): for any key distribution with
`SignerSetup` (e.g. the records of `prepare_returnedKey`), any request rule (contexts of the
fresh-salt rule, `AttemptCtx`) and `N < 2^64` attempts, if the integer-reconstruction experiment with
the same fresh-salt rule has forgery probability at most `2^-λ` for a security level
`λ ≤ 128` (Falcon-512) / `λ ≤ 256` (Falcon-1024) (`λ ≤ ForgeryBound.lamTable n`, any real `λ`), the
direct signer's experiment has forgery probability at most `2^-(λ - 0.171)` / `2^-(λ - 0.448)`. -/
theorem direct_forgery_bound (n : ℕ) (hn : n = 512 ∨ n = 1024) {Ω : Type} (μ : PMF Ω)
    (key : Ω → Math.ForgeryBound.ReturnedKey n) (req : Ω → List CandidateOutcome → Option AttemptCtx)
    (pad : CandidateOutcome) (N : ℕ) (hN : N < 2 ^ 64) (Fset : Set (Ω × List CandidateOutcome))
    (lam : ℝ) (hlam : lam ≤ Math.ForgeryBound.lamTable n)
    (hideal : prob (experiment μ fun ω => transcriptDist (req ω)
        (saltAtt (Math.IntegerReference.attInt (key ω).S (key ω).t (key ω).f (key ω).g (key ω).F
          (key ω).G)) pad N) Fset ≤ (2 : ℝ) ^ (-lam)) :
    prob (experiment μ fun ω => transcriptDist (req ω) (saltAtt (attQd (key ω).S (key ω).t)) pad N)
        Fset ≤ (2 : ℝ) ^ (-(lam - directLossLimit n)) :=
  Math.DirectTransfer.direct_forgery_transfer_numbers n hn μ key req pad N hN.le Fset
    (Math.DirectBlockClosed.block_moment_target_holds _)
    Cert.DirectLoss.direct_loss_numbers_holds lam hlam hideal

/-- `direct_forgery_bound` at `λ = 128` (Falcon-512) / `λ = 256` (Falcon-1024). -/
theorem direct_forgery_bound_table (n : ℕ) (hn : n = 512 ∨ n = 1024) {Ω : Type} (μ : PMF Ω)
    (key : Ω → Math.ForgeryBound.ReturnedKey n) (req : Ω → List CandidateOutcome → Option AttemptCtx)
    (pad : CandidateOutcome) (N : ℕ) (hN : N < 2 ^ 64) (Fset : Set (Ω × List CandidateOutcome))
    (hideal : prob (experiment μ fun ω => transcriptDist (req ω)
        (saltAtt (Math.IntegerReference.attInt (key ω).S (key ω).t (key ω).f (key ω).g (key ω).F
          (key ω).G)) pad N) Fset ≤ (2 : ℝ) ^ (-Math.ForgeryBound.lamTable n)) :
    prob (experiment μ fun ω => transcriptDist (req ω) (saltAtt (attQd (key ω).S (key ω).t)) pad N)
        Fset ≤ (2 : ℝ) ^ (-(Math.ForgeryBound.lamTable n - directLossLimit n)) :=
  direct_forgery_bound n hn μ key req pad N hN Fset _ le_rfl hideal

/-- The observable call outputs of the translated signer agree with a spec attempt transcript. -/
def CallsAgree (key : signing.SigningKey) (t : Storage.ExpandedKey) (domain : Std.Array Std.U8 8#usize)
    (adv : Adversary) (os : List CandidateOutcome) : Prop :=
  ∀ j (hj : j < (callResults os).length) (ctx msg seed out : Slice Std.U8)
    (work : signing.SignWorkspace),
    bytesOf ctx.val = (adv.next ((callResults os).take j)).1 →
    bytesOf msg.val = (adv.next ((callResults os).take j)).2 →
    bytesOf seed.val = adv.ent j →
    Output.sigLength (Storage.degreeOf t.logn) ≤ out.length →
    work.words.val.length = 2 * t.n → work.coefficients.val.length = 6 * t.n →
    ∃ res out' work', signing.SigningKey.sign_in_domain key ctx msg seed domain 0#u64 out work =
      ok (res, out', work') ∧
      callOut (Output.sigLength (Storage.degreeOf t.logn)) (callResults os)[j] res
        (bytesOf out.val) (bytesOf out'.val)

/-- On independent uniform pseudorandom streams the irregularity exception has probability at
most `2^-1719`. Outside it, the translated signing calls agree with the spec on streams for which
`StreamModel` holds and the targets are defined. -/
theorem theorem5_direct_rust_except_irregular_holds
    (X : List ℕ → ℕ → ℕ) (hX : XofStreams X) (hclear : ClearOk) (hP : ShakeRefines (prepXof X))
    (raw : Slice Std.U8) {n : ℕ} {f g F G : KeyDomain.Poly n} {h : Fin n → ℕ}
    (hE : KeyDomain.Encoded n (bytesOf raw.val) f g F) (hM : KeyDomain.Matching n f g h)
    (hK : KeyDomain.KeyCond n f g F G)
    (hH : KeyDomain.storedHash n (bytesOf raw.val) =
      prepXof X (KeyDomain.encodePublic (KeyDomain.logn n) (List.ofFn h)) 64)
    (domain : Std.Array Std.U8 8#usize) (adv : Adversary)
    (hctx : ∀ outs, (adv.next outs).1.length < 256) (K N r : ℕ) (hN : N < 2 ^ 64) :
    ∃ v t key, preparation.prepare_key_q64 raw = ok (some v) ∧
      bytesOf v.val = Storage.encode t ∧
      (∀ s : Slice Std.U8, s.val = v.val → signing.SigningKey.from_prepared s = ok (some key)) ∧
      let L := saltLen + directStreamLen t.n + r
      let streams := Math.Theorem5.callStreams N L
      let req hist := attemptTarget X t K (callInput t (bytesOf domain.val) adv (callResults hist))
      let bad : Set (List (List ℕ)) := {tps | Math.DirectRegular.IrregularStreams directCodeTables t req N [] tps}
      prob streams bad ≤ (2 : ℝ) ^ (-(1719 : ℝ)) ∧
      ∀ tps ∈ streams.support, tps ∉ bad → ∀ os,
        directAttemptTranscript directCodeTables t (codeReq X t (bytesOf domain.val) adv K) .retry
          none N [] tps = some os →
        StreamModel X t (bytesOf domain.val) adv L os tps → CallsAgree key t domain adv os := by
  obtain ⟨v, t, key, hr, hv, hfrom, hkv, hraw, hS⟩ :=
    DirectSetup.prepare_signerSetup_key (prepXof X) hP raw hE hM hK hH
  refine ⟨v, t, key, hr, hv, hfrom, ?_⟩
  dsimp only
  constructor
  · exact Math.DirectRegular.irregularStreams_le hS _ r N hN.le fun hist salt st hs =>
      Math.DirectRegular.attemptTarget_signTargetOf hS X K _ salt st hs
  · intro tps hs hgood os hos hmodel
    have hlen : tps.length = N := seqDist_length _ _ _ _ hs
    have hstreams : ∀ z ∈ tps, z.length = saltLen + directStreamLen t.n + r := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      exact (Math.StreamWalk.streamDist_support_length _ _ (seqDist_supported _ _ _ _ hs i hi)).1
    have hn : t.n = 512 ∨ t.n = 1024 := by rw [Math.CandidateDist.tn_eq hS]; exact hK.deg
    have hregular := Math.DirectRegular.attemptsRegular_of_not_irregular hn _ r N tps hlen.ge
      hstreams os hos hgood
    exact DirectOutput.direct_code_transcript
      DirectWalkInst.direct_walk_refines_supported_holds X hX hclear key t hkv hraw hS domain adv
      hctx K N _ tps os hN hos hmodel hregular
/-- A change of at most `2^-1719` in the event probability fits within the stated loss limit,
throughout the range of ideal security levels. -/
theorem direct_forgery_bound_with_exception (n : ℕ) (hn : n = 512 ∨ n = 1024) {Ω : Type} (μ : PMF Ω)
    (key : Ω → Math.ForgeryBound.ReturnedKey n) (req : Ω → List CandidateOutcome → Option AttemptCtx)
    (pad : CandidateOutcome) (N : ℕ) (hN : N < 2 ^ 64) (Fset : Set (Ω × List CandidateOutcome))
    (lam : ℝ) (hlam : lam ≤ Math.ForgeryBound.lamTable n)
    (hideal : prob (experiment μ fun ω => transcriptDist (req ω)
        (saltAtt (Math.IntegerReference.attInt (key ω).S (key ω).t (key ω).f (key ω).g (key ω).F
          (key ω).G)) pad N) Fset ≤ (2 : ℝ) ^ (-lam))
    (p : ℝ)
    (hp : p ≤ prob (experiment μ fun ω => transcriptDist (req ω)
      (saltAtt (attQd (key ω).S (key ω).t)) pad N) Fset + (2 : ℝ) ^ (-(1719 : ℝ))) :
    p ≤ (2 : ℝ) ^ (-(lam - directLossLimit n)) := by
  have hgap : directLoss n N ≤ directLossLimit n - 1 / 4096 := by
    rcases hn with rfl | rfl
    · have h := Cert.DirectLoss.direct_loss_512_sharp N hN.le
      norm_num [directLossLimit] at *
      linarith
    · have h := Cert.DirectLoss.direct_loss_1024_sharp N hN.le
      norm_num [directLossLimit] at *
      linarith
  have hlevel : lam ≤ 256 := by
    rcases hn with rfl | rfl <;> norm_num [Math.ForgeryBound.lamTable] at hlam ⊢ <;> linarith
  have hlimit : 0 ≤ directLossLimit n - 1 / 4096 := by
    unfold directLossLimit; split_ifs <;> norm_num
  let q := (2 : ℝ) ^ (-(lam - (directLossLimit n - 1 / 4096)))
  have hq : (2 : ℝ) ^ (-(256 : ℝ)) ≤ q :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlog := Real.log_two_gt_d9
  have hgrow : 1 + (1 / 8192 : ℝ) ≤ (2 : ℝ) ^ (1 / 4096 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    linarith [Real.add_one_le_exp (Real.log 2 * (1 / 4096 : ℝ))]
  have htail : (2 : ℝ) ^ (-(1719 : ℝ)) ≤ q * (1 / 8192 : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ (-(269 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (2 : ℝ) ^ (-(256 : ℝ)) * (1 / 8192 : ℝ) := by
        rw [show -(269 : ℝ) = -256 + (-13) by norm_num, Real.rpow_add (by norm_num)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (by norm_num)
  have hloss : directLossAt n N lam ≤ directLossLimit n - 1 / 4096 := by
    refine (Math.DirectTransfer.directLossAt_mono n N hlam).trans ?_
    rwa [← directLoss_eq_at]
  have hf := Math.DirectTransfer.direct_forgery_transfer n μ key req pad N Fset
    (Math.DirectBlockClosed.block_moment_target_holds _) lam hideal
  have hf' := hf.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hloss]) :
    (2 : ℝ) ^ (-(lam - directLossAt n N lam)) ≤ q)
  calc
    _ ≤ q + (2 : ℝ) ^ (-(1719 : ℝ)) := hp.trans (add_le_add hf' le_rfl)
    _ ≤ q * (1 + (1 / 8192 : ℝ)) := by linarith [htail]
    _ ≤ q * (2 : ℝ) ^ (1 / 4096 : ℝ) := mul_le_mul_of_nonneg_left hgrow (by dsimp [q]; positivity)
    _ = _ := by
      dsimp [q]
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
end FalconQ64.Refine.Theorem5Direct
