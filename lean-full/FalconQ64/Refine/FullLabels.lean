/-
Appendix F.2. The inputs to all three SHAKE computations are explicit
at the registered key. Only byte equality is asserted about labels.
-/
import FalconQ64.Math.FullAttemptLabel
import FalconQ64.Refine.FullAccepted

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Labels

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.SignLoop (prefixBytes prefixBytes_length dropStream)
open FalconQ64.Spec.KeyDomain (fieldLen)
open FalconQ64.Spec.DirectSigner (bytesOf XofStreams Streams attemptLabel attemptStreamPrefix
  saltLen streamDelivers)
open FalconQ64.Math.FullAttemptLabel (parse)
open FalconQ64.Refine.RustForgery (PreparedKey)

variable {X : List ℕ → ℕ → ℕ} {n : ℕ}

/-- First hash the two encoded fields, then the fixed tag, that digest,
the public representative and the entropy argument to this call. -/
def hedgeBytes (x : KeyInput n X) (a : CheckedOutput.Request) : List ℕ :=
  let fg := Storage.segment (bytesOf x.raw.val) 1 (2 * fieldLen n)
  let M := x.basis.representative X (Accepted.pair a)
  prefixBytes (X ([70,78,68,83,65,90,65,67] ++ prefixBytes (X fg) 40 ++ M ++
    bytesOf a.seed.val)) 40

def streamInput (x : KeyInput n X) (a : CheckedOutput.Request) (j : ℕ) : List ℕ :=
  hedgeBytes x a ++ attemptLabel j

theorem hedged {x : KeyInput n X} {k : PreparedKey n} (hi : Installed x k)
    (a : CheckedOutput.Request) : (a.input k.mathKey.t).hedged X = hedgeBytes x a := by
  have hg : (a.input k.mathKey.t).hashFg =
      prefixBytes (X (Storage.segment (bytesOf x.raw.val) 1 (2 * fieldLen n))) 40 :=
    hi.admission.guarantee.seed_eq
  have hd : (a.input k.mathKey.t).domain = [70,78,68,83,65,90,65,67] :=
    SignEntry.domain_bytes
  have hent : (a.input k.mathKey.t).entropy = bytesOf a.seed.val := by
    simp only [CheckedOutput.Request.input, CheckedOutput.Request.raw, Request.input,
      Std.Array.to_slice, Slice.from_val]
    rfl
  rw [SignLoop.SignInput.hedged, hg, hd, Accepted.message hi a, hent]
  rfl

theorem label_bytes (i : Std.U64) (b : Std.Array Std.U8 10#usize) :
    ∃ len b', signing.attempt_label i b = ok (len,b') ∧ len.val ≤ 10 ∧
      ∀ tail, parse (bytesOf (b'.val.take len.val) ++ tail) = some (i.val, tail) := by
  obtain ⟨len, b', hr, hl, hm⟩ := DirectOutput.attempt_label_spec i b
  refine ⟨len, b', hr, hl, fun tail => ?_⟩
  change parse ((b'.val.take len.val).map (·.val) ++ tail) = _
  rw [hm]
  exact Math.FullAttemptLabel.parse_label _ _

/-- A concrete reader after the salt, with every finite continuation
available at the correct offset of the same stream. -/
def AfterSalt (x : KeyInput n X) (a : CheckedOutput.Request)
    (he : Std.Array Std.U8 40#usize) : Prop :=
  ∀ (j : Std.U64) (buf : Slice Std.U8), buf.length = saltLen →
    ∃ sr out, signing.pseudorandom_stream he j buf = ok (sr, out) ∧
      out.length = saltLen ∧
      bytesOf out.val = prefixBytes (X (streamInput x a j.val)) saltLen ∧
      ∀ L, streamDelivers sr (prefixBytes (dropStream (X (streamInput x a j.val)) saltLen) L)

theorem after_salt (x : KeyInput n X) (hX : XofStreams X) (a : CheckedOutput.Request)
    (he : Std.Array Std.U8 40#usize) (hh : bytesOf he.val = hedgeBytes x a) :
    AfterSalt x a he := by
  intro j buf hl
  obtain ⟨⟨sr,out⟩, hsrc, hlen, hs, hr⟩ := exists_ok_of_spec
    (DirectOutput.pseudorandom_stream_spec X hX he j buf)
  change Spec.DirectSigner.bytesOf he.val = hedgeBytes x a at hh
  rw [hh, hl] at hs hr
  exact ⟨sr,out,hsrc,hlen.trans hl,hs,fun L => DirectSigner.streams_streamDelivers hr L⟩

structure Formatting (x : KeyInput n X) (k : PreparedKey n) : Prop where
  distinct : ∀ a b i j, streamInput x a i = streamInput x b j ↔
    hedgeBytes x a = hedgeBytes x b ∧ i = j
  messages : ∀ u v m s : List ℕ, k.mathKey.t.hashPub ++ [0,u.length] ++ u ++ m =
    k.mathKey.t.hashPub ++ [0,v.length] ++ v ++ s ↔ u = v ∧ m = s
  counters : ∀ (i : Std.U64) (b : Std.Array Std.U8 10#usize),
    ∃ len b', signing.attempt_label i b = ok (len,b') ∧ len.val ≤ 10 ∧
      ∀ tail, parse (bytesOf (b'.val.take len.val) ++ tail) = some (i.val, tail)
  streams : ∀ a : CheckedOutput.Request, ∃ mu he,
    hashRequest k.runtimeKey a.raw = ok mu ∧
    bytesOf mu.val = x.basis.representative X (Accepted.pair a) ∧
    CheckedOutput.hedge k.runtimeKey a mu = ok he ∧ bytesOf he.val = hedgeBytes x a ∧
    AfterSalt x a he ∧
    ∀ j L, attemptStreamPrefix X (a.input k.mathKey.t) j L =
      prefixBytes (X (streamInput x a j)) L

theorem formatting {x : KeyInput n X} {k : PreparedKey n} (hi : Installed x k)
    (hX : XofStreams X) : Formatting x k := by
  refine ⟨fun a b i j => Math.FullAttemptLabel.stream_input (w := hedgeBytes x a)
    (v := hedgeBytes x b) (prefixBytes_length _ _) (prefixBytes_length _ _) i j,
    Math.FullAttemptLabel.message_input _, label_bytes, ?_⟩
  intro a
  obtain ⟨hr, hm⟩ := hashRequest_spec X hX _ _ k.view a.raw SignEntry.domain
  obtain ⟨he, hhe, hh⟩ := CheckedOutput.hedge_spec k X hX a _ hm
  rw [hedged hi a] at hh
  refine ⟨_, he, hr, hm.trans (Accepted.message hi a), hhe, hh, after_salt x hX a he hh, ?_⟩
  intro j L
  rw [attemptStreamPrefix, DirectSigner.attemptStream, hedged hi a]
  rfl

end FalconQ64.Refine.FullRust.Labels
