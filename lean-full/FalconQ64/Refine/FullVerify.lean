/-
Apply the public format and gate check to signatures from the
translated entry point and to each adaptive transcript.
-/
import FalconQ64.Math.FullPublicSignature
import FalconQ64.Refine.FullAcceptedHistory
import FalconQ64.Refine.FullPublicHash

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk bytesOf)
open FalconQ64.Math.FullPublicSignature (verify registered)
open FalconQ64.Math.FullAccepted (Throughout)
open FalconQ64.Refine.RustQueries (Reply)
open FalconQ64.Refine.RustForgery (PreparedKey)
open FalconQ64.Refine.FullExpansion (ExternalPrefix)
open FalconQ64.Refine.CheckedExact (count labels Hashes)

variable {n : ℕ} {X : Math.FullIdeal.Xof} {K R : Type}

theorem Forgery.Query.request_bytes (a : Forgery.Query) :
    Math.FullPublicSignature.Request a.pair := by
  refine ⟨?_, FixedBuffers.bytesOf_lt _, FixedBuffers.bytesOf_lt _⟩
  change (bytesOf a.ctx.val).length < 256
  rw [bytesOf, List.length_map]
  exact a.valid

namespace Accepted

theorem termination {x : KeyInput n X} {k : PreparedKey n}
    (hi : Installed x k) (hX : XofStreams X) (a : CheckedOutput.Request)
    (ht : Math.FullPublicTest.terminates n X (Math.FullPublicSignature.representative X x.basis.pk (pair a))) :
    let t := k.mathKey.t
    let I := a.input t
    Hashes X t I (labels X t I) := by
  have hm : Math.QueryHash.Terminates k.mathKey X ((a.input k.mathKey.t).mu X) := by
    rw [message hi a]
    exact (Math.FullPublicTest.termination_iff k.mathKey X _).mp ht
  intro t I i hi'
  have hi' := lt_of_le_of_lt hi' (CheckedExact.count_lt _ _ _ _)
  exact hm _ (salt_supported k (CheckedOutput.label_supported k X hX a i hi'))

theorem request_bytes (a : CheckedOutput.Request) :
    Math.FullPublicSignature.Request (pair a) :=
  Forgery.Query.request_bytes ⟨a.msg, a.ctx, a.valid⟩

end Accepted

/-- No assumption on the distribution of signing bytes, the hash test
advantage, or exclusion of exceptional paths. Only termination is
required for hashing this message with the possible 40-byte salts. -/
theorem KeyInput.verify_prepared (x : KeyInput n X) (hp : ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) (a : CheckedOutput.Request)
    (ht : Math.FullPublicTest.terminates n X (Math.FullPublicSignature.representative X x.basis.pk (Accepted.pair a)))
    (v sig : alloc.vec.Vec Std.U8)
    (hv : preparation.prepare_key_q64 x.raw = ok (some v))
    (hs : signing.sign_prepared v.slice a.ctx a.msg a.seed = ok (some sig)) :
    verify n X x.basis.pk (Accepted.pair a) (bytesOf sig.val) ∧
    ∃ m, m + 1 < 2^64 ∧ CheckedOutput.Operational x.raw a (some (bytesOf sig.val), m) := by
  obtain ⟨h, hh⟩ := x.basis.public_equations x.conditions x.unit
  have hi := install_spec hp.refines x
  have ha := Accepted.agreement hi hX hc h hh
  obtain ⟨hvalid, hcount, ho⟩ :=
    ha.original a v sig hv hs (Accepted.termination hi hX a ht)
  exact ⟨(registered x.conditions.deg hh (Accepted.request_bytes a) X _).mpr hvalid,
    _, hcount, ho⟩

/-- A key-level guarantee for the original allocating entry points. -/
def KeyInput.SignedOutputs (x : KeyInput n X) : Prop :=
  ∀ (a : CheckedOutput.Request),
    Math.FullPublicTest.terminates n X (Math.FullPublicSignature.representative X
      x.basis.pk (Accepted.pair a)) →
    ∀ v sig : alloc.vec.Vec Std.U8,
      preparation.prepare_key_q64 x.raw = ok (some v) →
      signing.sign_prepared v.slice a.ctx a.msg a.seed = ok (some sig) →
      verify n X x.basis.pk (Accepted.pair a) (bytesOf sig.val) ∧
      ∃ m, m + 1 < 2^64 ∧ CheckedOutput.Operational x.raw a (some (bytesOf sig.val), m)

theorem KeyInput.signed_outputs (x : KeyInput n X) (hp : ExternalPrefix X)
    (hX : XofStreams X) (hc : ClearOk) : x.SignedOutputs :=
  x.verify_prepared hp hX hc

namespace Forgery.Game

/-- An accepted response verifies on the public key and the query
chosen from precisely the history available on that call. -/
def Verifies (g : Game K R n) (ω : K × R) (pre : List Reply) (y : Reply) : Prop :=
  ∀ sig, y.1 = some sig →
    verify n g.X (g.pk ω.1) (g.adversary.ask (g.pk ω.1) ω.2 pre).pair sig

structure VerifiedSignatures (g : Game K R n) (q : ℕ) (ω : K × R) : Prop where
  ideal : ∀ ys, Math.FullIdeal.weight (g.integer.attempts ω) (g.integer.stop ω) q [] ys ≠ 0 →
    Throughout (g.Verifies ω) ys
  fresh : ∀ ys, some (ω, ys) ∈ (g.api.freshBytes q).support → Throughout (g.Verifies ω) ys
  deployed : ∀ ys, some (ω, ys) ∈ (g.api.deployed q).support → Throughout (g.Verifies ω) ys

theorem PublicReplies.verifies {g : Game K R n} {q : ℕ} {ω : K × R}
    {h : Fin n → ZMod 12289} (p : g.PublicReplies q ω h) :
    g.VerifiedSignatures q ω := by
  have hv : ∀ pre sig, Accepted.Parsed h g.X (g.integer.message ω pre) sig →
      verify n g.X (g.pk ω.1) (g.adversary.ask (g.pk ω.1) ω.2 pre).pair sig := by
    intro pre sig ha
    have ha' := (g.adversary.ask (g.pk ω.1) ω.2 pre).request_bytes
    exact (Math.FullPublicSignature.registered (g.key ω.1).conditions.deg
      p.accepted.equations ha' g.X sig).mpr ha.valid
  constructor
  · intro ys hy pre y post e sig es
    obtain ⟨w, he, ha⟩ := p.ideal ys hy pre y post e
    rw [Option.some.inj (es.symm.trans he)]
    exact hv _ _ ha
  · intro ys hy pre y post e sig es
    exact hv _ _ ((p.fresh ys hy pre y post e).2 sig es).1
  · intro ys hy pre y post e sig es
    exact hv _ _ ((p.deployed ys hy pre y post e).2 sig es).1

theorem verified_signatures (g : Game K R n) (hX : XofStreams g.X) (hc : ClearOk)
    (q : ℕ) (h : g.api.HashCalls q) (ω : K × R) : g.VerifiedSignatures q ω := by
  obtain ⟨_, hp⟩ := g.public_replies hX hc q h ω
  exact hp.verifies

end Forgery.Game
end FalconQ64.Refine.FullRust
