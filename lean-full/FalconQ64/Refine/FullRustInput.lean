/-
The representation of a valid context, message and entropy input. We
evaluate the message hash by the very xof/read operations in sign_in_domain.
Only the sampling reader is replaced in the fresh-randomness experiment.
-/
import FalconQ64.Spec.DirectSignerCommon

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (bytesOf XofStreams KeyView)

/-- The context-length precondition enforced by sign_in_domain.
The wrappers of the public API also check the entropy length. -/
structure Request where
  ctx : Slice Std.U8
  msg : Slice Std.U8
  seed : Slice Std.U8
  hctx : ctx.length < 256

def Request.input (a : Request) (t : Storage.ExpandedKey) (domain : Std.Array Std.U8 8#usize) :
    SignLoop.SignInput :=
  ⟨t.hashPub, t.seed, bytesOf a.ctx.val, bytesOf a.msg.val, bytesOf a.seed.val, bytesOf domain.val⟩

def hashParts (key : signing.SigningKey) (a : Request) : Slice (Slice Std.U8) :=
  (Array.make 4#usize [key.hashed_public.to_slice,
    (Array.make 2#usize [0#u8, UScalar.cast UScalarTy.U8 a.ctx.len]).to_slice,
    a.ctx, a.msg]).to_slice

noncomputable def hashRequest (key : signing.SigningKey) (a : Request) :
    Result (Std.Array Std.U8 64#usize) := do
  let sr ← signing.xof (hashParts key a)
  let mu := Array.repeat 64#usize 0#u8
  let (_, s4) ← shake.Shake256Reader.read sr mu.to_slice
  ok (mu.from_slice s4)

/-- This default branch is never taken under XofStreams. -/
noncomputable def representative (key : signing.SigningKey) (a : Request) :
    Std.Array Std.U8 64#usize := by
  classical
  exact if h : ∃ mu, hashRequest key a = ok mu then h.choose else Array.repeat 64#usize 0#u8

theorem hashRequest_spec (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (key : signing.SigningKey) (t : Storage.ExpandedKey) (hv : KeyView key t)
    (a : Request) (domain : Std.Array Std.U8 8#usize) :
    hashRequest key a = ok (representative key a) ∧
    bytesOf (representative key a).val = (a.input t domain).mu X := by
  obtain ⟨_, _, _, _, _, _, _, hvhp, _⟩ := hv
  have hctx := a.hctx
  have hc : (UScalar.cast UScalarTy.U8 a.ctx.len).val = a.ctx.length := by
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.U8_numBits_eq, Slice.len_val]
    simp only [Slice.length] at hctx ⊢
    omega
  obtain ⟨sr, hx, hs⟩ := hX (hashParts key a)
  let I := a.input t domain
  have he : ((hashParts key a).val.flatMap fun p => bytesOf p.val) =
      I.hashPub ++ [0, I.ctx.length] ++ I.ctx ++ I.msg := by
    simp only [I, Request.input, hashParts, Array.to_slice, Array.make, Slice.from_val]
    simp [bytesOf, hc, List.append_assoc] at hvhp ⊢
    exact hvhp
  rw [he] at hs
  let buf := Array.repeat 64#usize 0#u8
  obtain ⟨_, out, hr, hl, hb, _⟩ := hs 1 buf.to_slice
  have hrun : hashRequest key a = ok (buf.from_slice out) := by
    unfold hashRequest
    rw [hx]
    simp only [bind_ok]
    rw [hr, bind_ok]
    rfl
  have hlen : out.val.length = 64 := by simpa [buf, Array.to_slice] using hl
  have hw : ∃ mu, hashRequest key a = ok mu := ⟨_, hrun⟩
  have hh : representative key a = buf.from_slice out := by
    unfold representative
    rw [dite_eq_left hw]
    exact Result.ok_injective (hw.choose_spec.symm.trans hrun)
  rw [hh]
  refine ⟨hrun, ?_⟩
  change bytesOf (buf.from_slice out).val = I.mu X
  rw [Array.from_slice_val _ _ (by simp [hlen])]
  simpa [buf, Array.to_slice, SignLoop.SignInput.mu] using hb

/-- Concrete well-sized initial buffers for the two possible degrees.
The refinement of one attempt works with arbitrary prior contents. -/
def buffersAt (n m : Std.Usize) : signing.AttemptBuffers :=
  let c := (Array.repeat n 0#i16).to_slice
  let w := (Array.repeat m (⟨0#u64, 0#i32⟩ : signing.fixed.TreeWord)).to_slice
  ⟨(Array.repeat 40#usize 0#u8).to_slice, c, c, c, c, c, c, w⟩

def initialBuffers (n : ℕ) : signing.AttemptBuffers :=
  if n = 512 then buffersAt 512#usize 1024#usize else buffersAt 1024#usize 2048#usize

theorem initial_lengths (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    let b := initialBuffers n
    b.salt.length = 40 ∧ b.z0.length = n ∧ b.z1.length = n ∧ b.target.length = n ∧
    b.cf.length = n ∧ b.ncf.length = n ∧ b.scratch.length = n ∧ b.words.length = 2 * n := by
  rcases hn with rfl | rfl <;> unfold initialBuffers <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, buffersAt, Slice.length, Array.to_slice,
      Slice.from_val, Array.repeat_val, List.length_replicate] <;> decide

end FalconQ64.Refine.FullRust
