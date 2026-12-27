/-
The two extracted signers use the same expanded key view, SHAKE reader model,
fixed tables and interval starts. The Rust block types and sampling statements
are supplied separately by the selected sampler.
-/
import FalconQ64.Spec.DirectCutoff
import FalconQ64.Spec.SignLoop
import FalconQ64.Spec.Walk
import FalconQ64.Generated.Funs

set_option autoImplicit false

namespace FalconQ64.Spec.DirectSigner

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.DirectGroup

/-! ### Key -/

/-- Values of a list of bytes. -/
def bytesOf (l : List Std.U8) : List ℕ := l.map (·.val)

/-- The degree of the code's `scalar::Degree`. -/
def specDegree : scalar.Degree → Spec.Degree
  | .N512 => .n512
  | .N1024 => .n1024

/-- The decoded signing key holds the fields of the expanded record `t`, which is in the compact
format (the format that `SigningKey::from_prepared` reads). The two hashes are the arrays that the
key borrows from the end of the record. -/
def KeyView (k : signing.SigningKey) (t : Storage.ExpandedKey) : Prop :=
  k.logn.val = t.logn ∧ t.compact = true ∧ specDegree k.degree = Storage.degreeOf t.logn ∧
  bytesOf k.h.val = t.h.flatMap Storage.hCell ∧
  bytesOf k.root.val = t.roots.flatMap Storage.rootCell ∧
  bytesOf k.leaves.val = t.leaves.flatMap (Storage.leafCell t.compact) ∧
  bytesOf k.nodes.val = t.nodes.flatMap (Storage.nodeCell t.compact) ∧
  bytesOf k.hashed_public.val = t.hashPub ∧ bytesOf k.hashed_fg.val = t.seed

/-! ### Reader delivery -/

/-- `Streams k r f`: the reader `r` delivers the byte stream `f` for the next `k` reads of any
lengths. -/
def Streams : ℕ → shake.Shake256Reader → (ℕ → ℕ) → Prop
  | 0, _, _ => True
  | k + 1, r, f => ∀ buf : Slice Std.U8, ∃ (r' : shake.Shake256Reader) (out : Slice Std.U8),
      shake.Shake256Reader.read r buf = ok (r', out) ∧ out.length = buf.length ∧
      bytesOf out.val = SignLoop.prefixBytes f buf.length ∧ Streams k r' (SignLoop.dropStream f buf.length)

/-- `readerDelivers m r tape`: the next `m` reads of `r`, as long as each fits into the unread
part of `tape`, return the next bytes of `tape` (output length = buffer length). -/
def readerDelivers : ℕ → shake.Shake256Reader → List ℕ → Prop
  | 0, _, _ => True
  | m + 1, r, tape => ∀ buf : Slice Std.U8, buf.length ≤ tape.length →
      ∃ (r' : shake.Shake256Reader) (out : Slice Std.U8),
        shake.Shake256Reader.read r buf = ok (r', out) ∧ out.length = buf.length ∧
        bytesOf out.val = tape.take buf.length ∧ readerDelivers m r' (tape.drop buf.length)

/-- The reader delivers the finite stream `tape` for any number of reads inside it: the modelling
assumption "SHAKE output = stream" of the leaf sampler. -/
def streamDelivers (r : shake.Shake256Reader) (tape : List ℕ) : Prop :=
  ∀ m, readerDelivers m r tape

/-- The read step: a read that fits into the stream returns its next bytes, and the new reader
delivers the rest of the stream. -/
theorem streamDelivers_read {r : shake.Shake256Reader} {tape : List ℕ} (h : streamDelivers r tape)
    (buf : Slice Std.U8) (hb : buf.length ≤ tape.length) :
    ∃ (r' : shake.Shake256Reader) (out : Slice Std.U8),
      shake.Shake256Reader.read r buf = ok (r', out) ∧ out.length = buf.length ∧
      bytesOf out.val = tape.take buf.length ∧ streamDelivers r' (tape.drop buf.length) := by
  obtain ⟨r', out, hr, hl, hv, -⟩ := h 1 buf hb
  refine ⟨r', out, hr, hl, hv, fun m => ?_⟩
  obtain ⟨r'', out'', hr', -, -, hm⟩ := h (m + 1) buf hb
  rw [hr] at hr'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hr')
  exact hm

theorem length_prefixBytes (f : ℕ → ℕ) (L : ℕ) : (SignLoop.prefixBytes f L).length = L := by
  simp [SignLoop.prefixBytes]

theorem prefixBytes_take (f : ℕ → ℕ) {k L : ℕ} (hk : k ≤ L) :
    (SignLoop.prefixBytes f L).take k = SignLoop.prefixBytes f k := by
  apply List.ext_getElem
  · simp [length_prefixBytes]; omega
  · intro i h1 h2
    simp [SignLoop.prefixBytes]

theorem prefixBytes_drop (f : ℕ → ℕ) (k L : ℕ) :
    (SignLoop.prefixBytes f L).drop k = SignLoop.prefixBytes (SignLoop.dropStream f k) (L - k) := by
  apply List.ext_getElem
  · simp [length_prefixBytes]
  · intro i h1 h2
    simp [SignLoop.prefixBytes, SignLoop.dropStream]

/-- A reader that delivers the infinite stream `f` delivers every finite prefix of it. -/
theorem streams_streamDelivers {r : shake.Shake256Reader} {f : ℕ → ℕ} (h : ∀ k, Streams k r f)
    (L : ℕ) : streamDelivers r (SignLoop.prefixBytes f L) := by
  intro m
  induction m generalizing r f L with
  | zero => trivial
  | succ m ih =>
    intro buf hb
    rw [length_prefixBytes] at hb
    obtain ⟨r', out, hr, hl, hv, -⟩ := h 1 buf
    refine ⟨r', out, hr, hl, ?_, ?_⟩
    · rw [hv, prefixBytes_take f hb]
    · rw [prefixBytes_drop]
      apply ih
      intro k
      obtain ⟨r'', out'', hr', -, -, hk⟩ := h (k + 1) buf
      rw [hr] at hr'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hr')
      exact hk

/-- The centred residues held in `z`. -/
def resOf (z : Slice Std.I16) : ℕ → ℤ := fun j => (z.val.getD j 0#i16).val

/-! ### Tables -/

/-- The public tables of the code: `signing::fixed::SIN` as 8-byte words, `SLOPE` as signed
96-bit words. -/
def sineTable (i : ℕ) : ℕ :=
  Storage.leValue (((signing.fixed.SIN.val.map (·.val)).drop (8 * i)).take 8)

def slopeTable (i : ℕ) : ℤ :=
  Storage.signExtend 96 (Storage.leValue (((signing.fixed.SLOPE.val.map (·.val)).drop (12 * i)).take 12))

def directCodeTables : Tables := ⟨sineTable, slopeTable⟩

/-- The interval layout used by `decode_block` for a degree (`STARTS_512` / `STARTS_1024`). -/
def startsArray : Degree → Std.Array Std.U32 36#usize
  | .n512 => direct_group.STARTS_512
  | .n1024 => direct_group.STARTS_1024

/-- The offset byte of interval `j`: the signed offset `(j odd ? 1 : -1) · (18 - j/2)` in two's
complement (radius on the near side, `256 - radius` on the far side). -/
def offsetByte (j : ℕ) : ℕ := if j % 2 = 1 then 18 - j / 2 else 256 - (18 - j / 2)

theorem offsetByte_lt (j : ℕ) (hj : j < 36) : offsetByte j < 256 := by
  unfold offsetByte; split_ifs <;> omega

end FalconQ64.Spec.DirectSigner
