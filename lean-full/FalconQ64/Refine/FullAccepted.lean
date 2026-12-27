/-
Accepted replies from the unmodified public signer. No distributional
hypotheses or reconstruction exclusions are needed here. The same public
polynomial is used on exact and modular paths.
-/
import FalconQ64.Math.FullAcceptedStream
import FalconQ64.Refine.IntegerGame
import FalconQ64.Refine.CheckedExactCall

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Accepted

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.KeyDomain (nttSlot)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.DirectSigner (saltLen directCodeTables XofStreams ClearOk prepXof bytesOf)
open FalconQ64.Math.CheckedCalls (reply returned firstStop)
open FalconQ64.Math.FullAccepted (Valid)
open FalconQ64.Refine.CheckedExact (Tapes count response labels Hashes)
open FalconQ64.Refine.RustForgery (PreparedKey)

variable {n : ℕ} {X : List ℕ → ℕ → ℕ}

private theorem returned_sig (m : ℕ) (o : CandidateOutcome) (sig : List ℕ)
    (he : returned m o = some sig) : m + 1 < 2^64 ∧ o = .accept sig := by
  by_cases hl : m + 1 < 2^64 <;> cases o <;> simp_all [returned]

/-- Signature acceptance pins down both the attempt and a nonterminal
counter. Even the last counter is run, but its signature cannot escape. -/
theorem trial_at (t : Storage.ExpandedKey) (I : SignLoop.SignInput) (zs : Tapes) (m : ℕ)
    (sig : List ℕ) (hy : response X t I zs = some (some sig, m)) :
    m = count X t I zs ∧ m + 1 < 2^64 ∧
    ProfileCandidate.attemptOut directCodeTables t (RustForgery.attemptTargetUnbounded X t I)
      (zs m) = .accept sig := by
  have hf : ¬ CheckedExact.fault X t I (zs (count X t I zs)) := by
    intro f
    cases ((CheckedExact.response_none X t I zs).mpr f).symm.trans hy
  rw [response, ite_eq_right hf] at hy
  have hpair := Option.some.inj hy
  unfold reply at hpair
  obtain ⟨ho, hx⟩ := Prod.mk.inj hpair
  change count X t I zs = m at hx
  subst m
  refine ⟨rfl, ?_⟩
  change returned (count X t I zs) (CheckedExact.trial X t I zs (count X t I zs)) = some sig at ho
  rw [CheckedExact.trial, ite_eq_right hf] at ho
  exact returned_sig _ _ _ ho

/-- This covers every tape of the prescribed length, including the
fresh uniform experiment and the labeled bytes of SHAKE. -/
theorem response_valid (k : PreparedKey n) (h : Fin n → ZMod 12289)
    (hh : ∀ i, (k.mathKey.h i : ZMod 12289) = nttSlot n h i)
    (I : SignLoop.SignInput) (zs : Tapes) (m : ℕ) (sig : List ℕ)
    (hz : ∀ i < 2^64, zs i ∈ (tapes k 0).support)
    (hy : response X k.mathKey.t I zs = some (some sig, m)) :
    m = count X k.mathKey.t I zs ∧ m + 1 < 2^64 ∧ Valid h X (I.mu X) sig := by
  obtain ⟨hm, hb, ha⟩ := trial_at _ _ _ _ _ hy
  have hs := hz m (by omega)
  have hl := (Math.StreamWalk.streamDist_support_length _ _ hs).1
  have hr := (Math.StreamWalk.streamDist_support_length _ _ (salt_supported k hs)).2
  exact ⟨hm, hb, Math.FullAccepted.fixed active directCodeTables k.mathKey h hh X
    (I.mu X) (zs m) sig (by rw [hl]; omega) hr ha⟩

def pair (a : CheckedOutput.Request) : Math.FullIdeal.Pair := (bytesOf a.msg.val, bytesOf a.ctx.val)

theorem message {x : KeyInput n X} {k : PreparedKey n} (hi : Installed x k)
    (a : CheckedOutput.Request) :
    (a.input k.mathKey.t).mu X = x.basis.representative X (pair a) := by
  have hp : k.mathKey.t.hashPub = prepXof X x.basis.pk 64 := by
    rw [k.mathKey.setup.guarantee.hashPub_eq, hi.input]
    exact x.hash
  change SignLoop.prefixBytes
    (X (k.mathKey.t.hashPub ++ [0, (pair a).2.length] ++ (pair a).2 ++ (pair a).1)) 64 = _
  rw [hp]
  rfl

/-- Read back an actual successful return without requiring an
operational witness or a probabilistic assumption on the tape. -/
theorem observe_accepted (k : PreparedKey n) (hX : XofStreams X) (hc : ClearOk)
    (a : CheckedOutput.Request) (raw : Slice Std.U8)
    (v sig : alloc.vec.Vec Std.U8) (hv : preparation.prepare_key_q64 raw = ok (some v))
    (hk : signing.SigningKey.from_prepared v.slice = ok (some k.runtimeKey))
    (hs : signing.sign_prepared v.slice a.ctx a.msg a.seed = ok (some sig)) :
    let t := k.mathKey.t
    let I := a.input t
    let zs := labels X t I
    Hashes X t I zs → ∃ m,
      CheckedOutput.Operational raw a (some (bytesOf sig.val), m) ∧
      response X t I zs = some (some (bytesOf sig.val), m) := by
  intro t I zs hh
  obtain ⟨he, hf⟩ := (CheckedExact.original k X hX hc a hh).result hX raw v hv hk
  rw [WithSource.execute_original] at he
  cases hy : response X t I zs with
  | none =>
    obtain ⟨w, _, _, _, hw, _, _, _, _, hfail⟩ := hf hy
    have ev := Option.some.inj (Result.ok_injective (hw.symm.trans hv))
    subst w
    rw [WithSource.sign_prepared_original] at hfail
    exact (vis_not_ok (hfail.symm.trans hs)).elim
  | some y =>
    have hoper := CheckedOutput.execute_eq_some.mp (he.trans hy)
    have hsig : y.1 = some (bytesOf sig.val) := by
      obtain ⟨w, _, _, _, r, hw, _, _, _, _, hr, hb⟩ := hoper
      have ev := Option.some.inj (Result.ok_injective (hw.symm.trans hv))
      subst w
      have eq := Result.ok_injective (hr.symm.trans hs)
      rw [← hb, eq]
      rfl
    refine ⟨y.2, ?_, ?_⟩
    · rw [← hsig]
      exact hoper
    · rw [← hsig]

/-- The common polynomial relates the two kinds of signer, on every
returned signature. `original` uses only reached hash termination. -/
structure Agreement (x : KeyInput n X) (k : PreparedKey n)
    (h : Fin n → ZMod 12289) : Prop where
  equations : x.basis.PublicEquations h
  ideal : ∀ M sig, CandidateOutcome.accept sig ∈ (x.basis.attempt X M).support → Valid h X M sig
  fixed : ∀ (a : CheckedOutput.Request) (zs : Tapes) (m : ℕ) (sig : List ℕ),
    (∀ i < 2^64, zs i ∈ (tapes k 0).support) →
    response X k.mathKey.t (a.input k.mathKey.t) zs = some (some sig, m) →
    Valid h X (x.basis.representative X (pair a)) sig
  original : ∀ (a : CheckedOutput.Request) (v sig : alloc.vec.Vec Std.U8),
    preparation.prepare_key_q64 x.raw = ok (some v) →
    signing.sign_prepared v.slice a.ctx a.msg a.seed = ok (some sig) →
    let t := k.mathKey.t
    let I := a.input t
    let zs := labels X t I
    Hashes X t I zs →
      Valid h X (x.basis.representative X (pair a)) (bytesOf sig.val) ∧
      count X t I zs + 1 < 2^64 ∧
      CheckedOutput.Operational x.raw a (some (bytesOf sig.val), count X t I zs)

theorem agreement {x : KeyInput n X} {k : PreparedKey n} (hi : Installed x k)
    (hX : XofStreams X) (hc : ClearOk) (h : Fin n → ZMod 12289) (hp : x.basis.PublicEquations h) :
    Agreement x k h := by
  have hh : ∀ i, (k.mathKey.h i : ZMod 12289) = nttSlot n h i := by
    rw [hi.polynomials.2.2.2.2]
    exact hp.slots
  refine ⟨hp, Math.FullAccepted.ideal x.conditions.deg hp X, ?_, ?_⟩
  · intro a zs m sig hz hy
    rw [← message hi a]
    exact (response_valid k h hh _ zs m sig hz hy).2.2
  · intro a v sig hv hs t I zs hhash
    obtain ⟨w, hw⟩ := hi.code
    have ew := Option.some.inj (Result.ok_injective (hw.allocated.symm.trans hv))
    subst w
    obtain ⟨m, ho, hy⟩ := observe_accepted k hX hc a x.raw v sig hv (hw.reader v.slice rfl) hs hhash
    obtain ⟨hm, hb, he⟩ := response_valid k h hh I zs m _ (CheckedOutput.label_supported k X hX a) hy
    rw [← message hi a, ← hm]
    exact ⟨he, hb, ho⟩

end FalconQ64.Refine.FullRust.Accepted
