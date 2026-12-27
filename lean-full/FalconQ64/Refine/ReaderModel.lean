/-
A realizability witness for the external XOF interface.  The ideal reader has
an infinite byte stream and a cursor.  A fresh tape initializes a cursor
independently of the deterministic XOF on public inputs.

All buffer and result types below are the actual Aeneas types.  Only the
external state types and operations are parameters.  The last section
instantiates them with the opaque declarations of each extraction.
-/
import FalconQ64.Refine.FullRustQueries

set_option autoImplicit false

namespace FalconQ64.Refine.ReaderModel

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (bytesOf prepXof)
open FalconQ64.Math.StreamWalk (streamDist_support_length)

abbrev Oracle := List ℕ → ℕ → ℕ

def Bytes (t : List ℕ) : Prop := ∀ b ∈ t, b < 256

/-- Only byte strings can reach the XOF through the interface. -/
def ByteValued (X : Oracle) : Prop := ∀ p, Bytes p → ∀ i, X p i < 256

theorem bytesOf_valid (data : Slice Std.U8) : Bytes (bytesOf data.val) := by
  intro b hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
  scalar_tac

theorem concat_valid (parts : Slice (Slice Std.U8)) :
    Bytes (parts.val.flatMap fun p => bytesOf p.val) := by
  intro b hb
  obtain ⟨p, _, h⟩ := List.mem_flatMap.mp hb
  exact bytesOf_valid p b h

structure Cursor where
  data : ℕ → Std.U8
  offset : ℕ

namespace Cursor

def ofStream (f : ℕ → ℕ) : Cursor :=
  ⟨fun i => UScalar.ofNatCore (ty := .U8) (f i % 256) (Nat.mod_lt _ (by decide)), 0⟩

/-- A zero after the tape makes the function total. Delivery only asks for
reads fitting in the remaining tape. -/
def load (t : List ℕ) : Cursor := ofStream (fun i => t.getD i 0)

def expose (r : Cursor) : ℕ → ℕ := fun i => (r.data (r.offset + i)).val

def advance (r : Cursor) (n : ℕ) : Cursor := { r with offset := r.offset + n }

def fill (r : Cursor) (buf : Slice Std.U8) : Slice Std.U8 :=
  Slice.from ((List.range buf.length).map (fun i => r.data (r.offset + i))) (by
    rw [List.length_map, List.length_range]
    exact buf.property)

theorem fill_length (r : Cursor) (buf : Slice Std.U8) : (fill r buf).length = buf.length := by
  simp [fill, Slice.length]

theorem fill_bytes (r : Cursor) (buf : Slice Std.U8) :
    bytesOf (fill r buf).val = SignLoop.prefixBytes (expose r) buf.length := by
  simp [bytesOf, fill, SignLoop.prefixBytes, expose, List.map_map, Function.comp_def]

theorem expose_advance (r : Cursor) (n : ℕ) :
    expose (advance r n) = SignLoop.dropStream (expose r) n := by
  funext i
  simp [expose, advance, SignLoop.dropStream, Nat.add_assoc]

theorem expose_ofStream (f : ℕ → ℕ) (hf : ∀ i, f i < 256) : expose (ofStream f) = f := by
  funext i
  simp only [expose, ofStream, Nat.zero_add, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (hf i)]

theorem load_prefix (t : List ℕ) (ht : Bytes t) :
    SignLoop.prefixBytes (expose (load t)) t.length = t := by
  apply List.ext_getElem
  · exact DirectSigner.length_prefixBytes _ _
  · intro i _ hi
    simp only [SignLoop.prefixBytes, List.getElem_map, List.getElem_range,
      expose, load, ofStream, Nat.zero_add, UScalar.ofNatCore_val_eq,
      List.getD_eq_getElem _ _ hi, Nat.mod_eq_of_lt (ht _ (List.getElem_mem hi))]

end Cursor

/-- Exactly the external operations used in the reader contracts and
the extracted preparation function. -/
structure Interface (R H : Type) where
  read : R → Slice Std.U8 → Result (R × Slice Std.U8)
  clear : R → Result R
  xof : Slice (Slice Std.U8) → Result R
  start : Result H
  update : H → Slice Std.U8 → Result H
  finish : H → Result R

variable {R H : Type}

namespace Interface

variable (I : Interface R H)

/-- The same program as preparation.shake, with its external calls
factored out. See external_prepare below for definitional equality. -/
def prepare (N : Std.Usize) (data : Slice Std.U8) : Result (Array Std.U8 N) := do
  let hasher ← I.start
  let hasher1 ← I.update hasher data
  let output := Array.repeat N 0#u8
  let sr ← I.finish hasher1
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut output)
  let (_, s1) ← I.read sr s
  ok (to_slice_mut_back s1)

def Streams : ℕ → R → (ℕ → ℕ) → Prop
  | 0, _, _ => True
  | k + 1, r, f => ∀ buf : Slice Std.U8, ∃ (r' : R) (out : Slice Std.U8),
      I.read r buf = ok (r', out) ∧ out.length = buf.length ∧
      bytesOf out.val = SignLoop.prefixBytes f buf.length ∧ Streams k r' (SignLoop.dropStream f buf.length)

def readerDelivers : ℕ → R → List ℕ → Prop
  | 0, _, _ => True
  | m + 1, r, tape => ∀ buf : Slice Std.U8, buf.length ≤ tape.length →
      ∃ (r' : R) (out : Slice Std.U8),
        I.read r buf = ok (r', out) ∧ out.length = buf.length ∧
        bytesOf out.val = tape.take buf.length ∧ readerDelivers m r' (tape.drop buf.length)

def streamDelivers (r : R) (tape : List ℕ) : Prop := ∀ m, I.readerDelivers m r tape

def XofStreams (X : Oracle) : Prop :=
  ∀ parts : Slice (Slice Std.U8), ∃ r, I.xof parts = ok r ∧
    ∀ k, I.Streams k r (X (parts.val.flatMap fun p => bytesOf p.val))

def ClearOk : Prop := ∀ r, ∃ r', I.clear r = ok r'

def ShakeRefines (X : Oracle) : Prop :=
  ∀ (N : Std.Usize) (data : Slice Std.U8),
    ∃ out : Std.Array Std.U8 N, I.prepare N data = ok out ∧
      bytesOf out.val = prepXof X (bytesOf data.val) N.val

theorem on_prefix {m : ℕ} {r : R} {f : ℕ → ℕ} (h : I.Streams m r f) (L : ℕ) :
    I.readerDelivers m r (SignLoop.prefixBytes f L) := by
  induction m generalizing r f L with
  | zero => trivial
  | succ m ih =>
    intro buf hb
    rw [DirectSigner.length_prefixBytes] at hb
    obtain ⟨r', out, hr, hl, hv, hs⟩ := h buf
    refine ⟨r', out, hr, hl, ?_, ?_⟩
    · rw [hv, DirectSigner.prefixBytes_take f hb]
    · rw [DirectSigner.prefixBytes_drop]
      exact ih hs _

end Interface

def ideal (X : Oracle) : Interface Cursor (List ℕ) where
  read r buf := ok (r.advance buf.length, r.fill buf)
  clear _ := ok (Cursor.load [])
  xof parts := ok (Cursor.ofStream (X (parts.val.flatMap fun p => bytesOf p.val)))
  start := ok []
  update h d := ok (h ++ bytesOf d.val)
  finish h := ok (Cursor.ofStream (X h))

/-- A successful model observation must be matched by a successful
implementation observation. No inversion of an opaque computation is needed. -/
def Matches {A B : Type} (rel : A → B → Prop) (x : Result A) (y : Result B) : Prop :=
  ∀ b, y = ok b → ∃ a, x = ok a ∧ rel a b

/-- A local simulation of the six primitive operations. The two relations
can ignore implementation state. No property about a sequence of reads or
the result of the preparation program is assumed. -/
structure Simulation (I : Interface R H) (X : Oracle) where
  reader : R → Cursor → Prop
  hasher : H → List ℕ → Prop
  read : ∀ r c, reader r c → ∀ buf,
    Matches (fun a b => reader a.1 b.1 ∧ a.2 = b.2) (I.read r buf) ((ideal X).read c buf)
  clear : ∀ r c, Matches (fun _ _ => True) (I.clear r) ((ideal X).clear c)
  xof : ∀ parts, Matches reader (I.xof parts) ((ideal X).xof parts)
  start : Matches hasher I.start (ideal X).start
  update : ∀ h l, hasher h l → ∀ d, Matches hasher (I.update h d) ((ideal X).update l d)
  finish : ∀ h l, hasher h l → Matches reader (I.finish h) ((ideal X).finish l)

def identity (X : Oracle) : Simulation (ideal X) X where
  reader := Eq
  hasher := Eq
  read := by
    intro r c h buf b hb
    subst c
    exact ⟨b, hb, rfl, rfl⟩
  clear := fun _ _ b hb => ⟨b, hb, trivial⟩
  xof := fun _ b hb => ⟨b, hb, rfl⟩
  start := fun b hb => ⟨b, hb, rfl⟩
  update := by
    intro h l e d b hb
    subst l
    exact ⟨b, hb, rfl⟩
  finish := by
    intro h l e b hb
    subst l
    exact ⟨b, hb, rfl⟩

namespace Simulation

variable {I : Interface R H} {X : Oracle} (S : Simulation I X)

theorem read_ok {r : R} {c : Cursor} (hr : S.reader r c) (buf : Slice Std.U8) :
    ∃ r', I.read r buf = ok (r', c.fill buf) ∧ S.reader r' (c.advance buf.length) := by
  obtain ⟨⟨r', out⟩, h, hs, he⟩ := S.read r c hr buf (c.advance buf.length, c.fill buf) rfl
  change out = c.fill buf at he
  exact ⟨r', he ▸ h, hs⟩

/-- One local read equation suffices for every adaptively chosen sequence
of buffers, including zero-length buffers and buffers with old contents. -/
theorem streams (k : ℕ) {r : R} {c : Cursor} (hr : S.reader r c) :
    I.Streams k r c.expose := by
  induction k generalizing r c with
  | zero => trivial
  | succ k ih =>
    intro buf
    obtain ⟨r', h, hs⟩ := S.read_ok hr buf
    refine ⟨r', c.fill buf, h, c.fill_length buf, c.fill_bytes buf, ?_⟩
    rw [← Cursor.expose_advance]
    exact ih hs

theorem delivers {r : R} {t : List ℕ} (ht : Bytes t) (hr : S.reader r (Cursor.load t)) :
    I.streamDelivers r t := by
  intro m
  have h := I.on_prefix (S.streams m hr) t.length
  rwa [Cursor.load_prefix t ht] at h

include S in
theorem clearOk : I.ClearOk := by
  intro r
  obtain ⟨r', h, _⟩ := S.clear r (Cursor.load []) (Cursor.load []) rfl
  exact ⟨r', h⟩

include S in
theorem xofStreams (hX : ByteValued X) : I.XofStreams X := by
  intro parts
  let p := parts.val.flatMap fun d => bytesOf d.val
  obtain ⟨r, h, hr⟩ := S.xof parts (Cursor.ofStream (X p)) rfl
  refine ⟨r, h, fun k => ?_⟩
  have hh := S.streams k hr
  rwa [Cursor.expose_ofStream _ (hX p (concat_valid parts))] at hh

include S in
theorem shakeRefines (hX : ByteValued X) : I.ShakeRefines X := by
  intro N data
  obtain ⟨h, hstart, hh⟩ := S.start [] rfl
  obtain ⟨h', hupdate, hh'⟩ := S.update h [] hh data (bytesOf data.val) rfl
  let c := Cursor.ofStream (X (bytesOf data.val))
  obtain ⟨r, hfinish, hr⟩ := S.finish h' _ hh' c rfl
  let a := Array.repeat N 0#u8
  let buf := Array.to_slice a
  have hl : buf.length = N.val := by
    rw [Slice.length, show buf = Array.to_slice a from rfl, Array.val_to_slice]
    exact a.property
  obtain ⟨r', hread, _⟩ := S.read_ok hr buf
  refine ⟨Array.from_slice a (c.fill buf), ?_, ?_⟩
  · simp only [Interface.prepare, hstart, bind_ok, hupdate, hfinish, lift, Array.to_slice_mut]
    change (do let (_, s1) ← I.read r buf; ok (a.from_slice s1)) = _
    rw [hread]
    exact bind_ok (r', c.fill buf) (fun p => ok (a.from_slice p.2))
  · rw [Array.from_slice_val _ _ (by rw [← Slice.length, Cursor.fill_length, hl]),
      Cursor.fill_bytes, prepXof, show c.expose = X (bytesOf data.val) from
        Cursor.expose_ofStream _ (hX _ (bytesOf_valid data)), hl]

end Simulation

/-- All four requirements, simultaneously at one interface and for one
oracle. The length is arbitrary, so both Rust sampler tape sizes are covered. -/
structure Contracts (I : Interface R H) (X : Oracle) (feed : List ℕ → R) : Prop where
  preparation : I.ShakeRefines X
  xof : I.XofStreams X
  clear : I.ClearOk
  tapes : ∀ L t, t ∈ (streamDist L).support → I.streamDelivers (feed t) t

theorem Simulation.contracts {I : Interface R H} {X : Oracle} (S : Simulation I X)
    (hX : ByteValued X) (feed : List ℕ → R)
    (hf : ∀ t, Bytes t → S.reader (feed t) (Cursor.load t)) : Contracts I X feed where
  preparation := S.shakeRefines hX
  xof := S.xofStreams hX
  clear := S.clearOk
  tapes L t ht := by
    have hb := (streamDist_support_length L t ht).2
    exact S.delivers hb (hf t hb)

theorem ideal_contracts (X : Oracle) (hX : ByteValued X) :
    Contracts (ideal X) X Cursor.load :=
  (identity X).contracts hX Cursor.load (fun _ _ => rfl)

/-- Unconditional realizability for every function returning bytes. The
function need not be random. Randomness resides in the choice of tapes. -/
theorem simultaneous (F : List ℕ → ℕ → Std.U8) :
    let X : Oracle := fun p i => (F p i).val
    Contracts (ideal X) X Cursor.load := by
  apply ideal_contracts
  intro p _ i
  scalar_tac

variable {n : ℕ} {Ω : Type}

/-- The exact tape requirement of an experiment, with the length allowed
to depend on the external environment. -/
def Interface.ReaderFor (I : Interface R H) (L : Ω → ℕ) (feed : List ℕ → R) : Prop :=
  ∀ ω t, t ∈ (streamDist (L ω)).support → I.streamDelivers (feed t) t

theorem simultaneous_for (F : List ℕ → ℕ → Std.U8) (L : Ω → ℕ) :
    let X : Oracle := fun p i => (F p i).val
    (ideal X).ShakeRefines X ∧ (ideal X).XofStreams X ∧ (ideal X).ClearOk ∧
      (ideal X).ReaderFor L Cursor.load := by
  have hc := simultaneous F
  exact ⟨hc.preparation, hc.xof, hc.clear, fun ω => hc.tapes (L ω)⟩

/-- Observation of the byte sequence determines the whole Aeneas slice. -/
theorem slice_ext {a b : Slice Std.U8} (h : bytesOf a.val = bytesOf b.val) : a = b := by
  have hinj : Function.Injective bytesOf := by
    intro x y e
    induction x generalizing y with
    | nil => cases y <;> simp [bytesOf] at e ⊢
    | cons i x ih =>
      cases y with
      | nil => simp [bytesOf] at e
      | cons j y =>
        obtain ⟨hij, ht⟩ := List.cons.inj e
        exact congrArg₂ List.cons (UScalar.eq_of_val_eq hij) (ih ht)
  exact Slice.ext _ _ (hinj h)

/-- Determinism lets one reuse the same successor for all future budgets. -/
theorem Interface.next {I : Interface R H} {r : R} {t : List ℕ}
    (h : I.streamDelivers r t) (buf : Slice Std.U8) (hb : buf.length ≤ t.length) :
    ∃ r' out, I.read r buf = ok (r', out) ∧
      bytesOf out.val = t.take buf.length ∧ I.streamDelivers r' (t.drop buf.length) := by
  obtain ⟨r', out, hr, _, hv, _⟩ := h 1 buf hb
  refine ⟨r', out, hr, hv, fun m => ?_⟩
  obtain ⟨r'', out', hr', _, _, hd⟩ := h (m + 1) buf hb
  rw [hr] at hr'
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hr')
  exact hd

/-- An observation relation for the fresh random tapes. A read has to
match only while its buffer fits in the remaining budget. In particular
the padding used in the mathematical cursor never constrains a reader
after the last requested byte. -/
structure TapeRun (I : Interface R H) (L : Ω → ℕ) (feed : List ℕ → R) where
  related : R → Cursor → ℕ → Prop
  initial : ∀ ω t, t ∈ (streamDist (L ω)).support → related (feed t) (Cursor.load t) t.length
  read : ∀ r c n, related r c n → ∀ buf : Slice Std.U8, buf.length ≤ n →
    ∃ r', I.read r buf = ok (r', c.fill buf) ∧
      related r' (c.advance buf.length) (n - buf.length)

namespace TapeRun

variable {I : Interface R H} {L : Ω → ℕ} {feed : List ℕ → R}

theorem delivers (T : TapeRun I L feed) {r : R} {c : Cursor} {n : ℕ}
    (h : T.related r c n) : I.streamDelivers r (SignLoop.prefixBytes c.expose n) := by
  intro m
  induction m generalizing r c n with
  | zero => trivial
  | succ m ih =>
    intro buf hb
    rw [DirectSigner.length_prefixBytes] at hb
    obtain ⟨r', hr, hs⟩ := T.read r c n h buf hb
    refine ⟨r', c.fill buf, hr, c.fill_length buf, ?_, ?_⟩
    · rw [Cursor.fill_bytes, DirectSigner.prefixBytes_take _ hb]
    · rw [DirectSigner.prefixBytes_drop, ← Cursor.expose_advance]
      exact ih hs

theorem readerFor (T : TapeRun I L feed) : I.ReaderFor L feed := by
  intro ω t ht
  have h := T.delivers (T.initial ω t ht)
  rwa [Cursor.load_prefix t (streamDist_support_length _ _ ht).2] at h

/-- Conversely the full history property induces a local simulation.
This proves that the bounded relation imposes no extra restriction. -/
def ofReaderFor (h : I.ReaderFor L feed) : TapeRun I L feed where
  related r c n := I.streamDelivers r (SignLoop.prefixBytes c.expose n)
  initial ω t ht := by
    rw [Cursor.load_prefix t (streamDist_support_length _ _ ht).2]
    exact h ω t ht
  read r c n hr buf hb := by
    have hb' : buf.length ≤ (SignLoop.prefixBytes c.expose n).length := by
      rwa [DirectSigner.length_prefixBytes]
    obtain ⟨r', out, he, hv, hd⟩ := Interface.next hr buf hb'
    have eq : out = c.fill buf := by
      apply slice_ext
      rw [hv, DirectSigner.prefixBytes_take _ hb, Cursor.fill_bytes]
    refine ⟨r', eq ▸ he, ?_⟩
    rwa [DirectSigner.prefixBytes_drop, ← Cursor.expose_advance] at hd

theorem nonempty_iff : Nonempty (TapeRun I L feed) ↔ I.ReaderFor L feed :=
  ⟨fun ⟨T⟩ => T.readerFor, fun h => ⟨ofReaderFor h⟩⟩

end TapeRun

def Simulation.tapeRun {I : Interface R H} {X : Oracle} (S : Simulation I X)
    (L : Ω → ℕ) (feed : List ℕ → R)
    (hf : ∀ ω t, t ∈ (streamDist (L ω)).support → S.reader (feed t) (Cursor.load t)) :
    TapeRun I L feed where
  related r c _ := S.reader r c
  initial := hf
  read _ _ _ h buf _ := S.read_ok h buf

def idealTapeRun (X : Oracle) (L : Ω → ℕ) : TapeRun (ideal X) L Cursor.load :=
  (identity X).tapeRun L Cursor.load (fun _ _ _ => rfl)

/-- The existing opaque Aeneas interface. No implementation of an opaque
operation is postulated or changed by the ideal-model construction. -/
noncomputable def external : Interface shake.Shake256Reader shake.Shake256 where
  read := shake.Shake256Reader.read
  clear := shake.Shake256Reader.clear
  xof := signing.xof
  start := shake.Shake256.Insts.CoreDefaultDefault.default
  update := shake.Shake256.update
  finish := shake.Shake256.finalize_xof

theorem external_prepare (N : Std.Usize) (data : Slice Std.U8) :
    external.prepare N data = preparation.shake N data := rfl

theorem external_streams_iff (k : ℕ) (r : shake.Shake256Reader) (f : ℕ → ℕ) :
    external.Streams k r f ↔ DirectSigner.Streams k r f := by
  induction k generalizing r f with
  | zero => rfl
  | succ k ih =>
    simp only [Interface.Streams, DirectSigner.Streams, ih]
    rfl

theorem external_readerDelivers_iff (m : ℕ) (r : shake.Shake256Reader) (t : List ℕ) :
    external.readerDelivers m r t ↔ DirectSigner.readerDelivers m r t := by
  induction m generalizing r t with
  | zero => rfl
  | succ m ih =>
    simp only [Interface.readerDelivers, DirectSigner.readerDelivers, ih]
    rfl

theorem external_streamDelivers_iff (r : shake.Shake256Reader) (t : List ℕ) :
    external.streamDelivers r t ↔ DirectSigner.streamDelivers r t := by
  exact forall_congr' (fun m => external_readerDelivers_iff m r t)

theorem external_xofStreams_iff (X : Oracle) :
    external.XofStreams X ↔ DirectSigner.XofStreams X := by
  simp only [Interface.XofStreams, DirectSigner.XofStreams, external_streams_iff]
  rfl

theorem external_clearOk_iff : external.ClearOk ↔ DirectSigner.ClearOk := Iff.rfl

theorem external_shakeRefines_iff (X : Oracle) :
    external.ShakeRefines X ↔ DirectSigner.ShakeRefines (prepXof X) := Iff.rfl

theorem original_contracts {X : Oracle} (S : Simulation external X) (hX : ByteValued X) :
    DirectSigner.ShakeRefines (prepXof X) ∧ DirectSigner.XofStreams X ∧ DirectSigner.ClearOk :=
  ⟨(external_shakeRefines_iff X).mp (S.shakeRefines hX),
   (external_xofStreams_iff X).mp (S.xofStreams hX),
   external_clearOk_iff.mp S.clearOk⟩

noncomputable def lengths (e : FullRust.Experiment Ω n) (ω : Ω) : ℕ :=
  DirectSigner.saltLen + WalkSampler.directStreamLen (e.key ω).mathKey.t.n

theorem external_reader_iff (e : FullRust.Experiment Ω n) (feed : List ℕ → shake.Shake256Reader) :
    external.ReaderFor (lengths e) feed ↔ ∃ r : e.Reader, r.get = feed := by
  constructor
  · intro h
    exact ⟨⟨feed, fun ω t ht => (external_streamDelivers_iff _ _).mp (h ω t ht)⟩, rfl⟩
  · rintro ⟨r, rfl⟩ ω t ht
    exact (external_streamDelivers_iff _ _).mpr (r.delivers ω t ht)

/-- Equivalence with the unmodified experiment field, including the
exact chosen lengths of the sampler selected by the current build. -/
theorem external_tapeRun_iff (e : FullRust.Experiment Ω n) (feed : List ℕ → shake.Shake256Reader) :
    Nonempty (TapeRun external (lengths e) feed) ↔ ∃ r : e.Reader, r.get = feed :=
  TapeRun.nonempty_iff.trans (external_reader_iff e feed)

structure Source (e : FullRust.Experiment Ω n) where
  feed : List ℕ → shake.Shake256Reader
  run : TapeRun external (lengths e) feed

def Source.toReader {e : FullRust.Experiment Ω n} (src : Source e) : e.Reader where
  get := src.feed
  delivers ω t ht := (external_streamDelivers_iff _ _).mp (src.run.readerFor ω t ht)

/-- One public XOF simulation and a local bounded simulation of the
fresh tapes suffice for all original contracts simultaneously. -/
theorem original_reader (e : FullRust.Experiment Ω n) (S : Simulation external e.X)
    (hX : ByteValued e.X) (src : Source e) :
    DirectSigner.ShakeRefines (prepXof e.X) ∧ DirectSigner.XofStreams e.X ∧
      DirectSigner.ClearOk ∧ ∃ r : e.Reader, r.get = src.feed := by
  obtain ⟨hp, hx, hc⟩ := original_contracts S hX
  exact ⟨hp, hx, hc, src.toReader, rfl⟩

open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Math
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open RustQueries (Reply)

/-- Construct the public experiment without taking its preparation
contract as input. This derives it from the four preparation primitives. -/
def experiment {X : Oracle} (S : Simulation external X) (hX : ByteValued X)
    (coins : PMF Ω) (input : Ω → FullRust.KeyInput n X)
    (domain : Std.Array Std.U8 8#usize) (ask : Ω → List Reply → FullRust.Request)
    (stop : Ω → FullQueryProcess.Stop) : FullRust.Experiment Ω n where
  coins := coins
  X := X
  preparation := (original_contracts S hX).1
  input := input
  domain := domain
  ask := ask
  stop := stop

/-- The extraction theorem with the primitive simulation and supported
input states in place of the externally stated XOF and reader contracts.
The public hash hypotheses and ideal signer bound remain explicit. -/
theorem combined (e : FullRust.Experiment Ω n) (hn : n = 512 ∨ n = 1024)
    (S : Simulation external e.X) (hX : ByteValued e.X) (src : Source e)
    (h : e.HashAssumptions) (initial : Ω → FullRust.State n)
    (q : ℕ) (hq : q ≤ 2^64) (F : Set (Ω × List Reply))
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (e.idealQueries h q) F ≤ (2 : ℝ)^(-lam)) :
    (∀ ω, FullRust.Installed (e.input ω) (e.key ω)) ∧
    (∀ ω obs s, FullRetry.CheckedSuccess n (e.steps src.toReader ω obs 0) s) ∧
    prob (e.rustQueries src.toReader initial q) F ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  obtain ⟨_, hx, hc⟩ := original_contracts S hX
  exact e.combined hn hx hc h src.toReader initial q hq F lam hlam hideal

end FalconQ64.Refine.ReaderModel
