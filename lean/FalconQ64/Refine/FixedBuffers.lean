/-
`Refine.FixedBuffers`: the buffer-level tree operations of the
signer implement the machine words of `Spec/Fixed.lean`.

Rust: `signing/fixed.rs` (`split_into`, `split_body`, `restore`,
`merge_corrected`, `merge_add`, `merge_sub`, `merge_body`, `correct`, `correct_body`).
Extracted (`Generated/Funs`): `split_body_loop`, `split_body`, `split_into`, `restore`,
`merge_body_loop0/1`, `merge_body`, `merge_add`, `merge_sub`, `merge_corrected`,
`correct_body_loop`, `correct_body`, `correct`.

Per-word facts (the tree-word operations `add`, `sub`, `neg`, `half`, `mul_ufrac`, the `i128`
operations `word`, `mul`, `pack`, `unpack`, and the table reads `sine`, `slope_word`,
`gamma_word`, `read_root`) are proved in `Refine.FixedLimb`. Here they
are explicit hypotheses (`WordOps`, `SineTable`, `WideOps`, `SlopeTable`, and per-call
hypotheses on `gamma_word` / `read_root`), never axioms; instantiating them gives
hypothesis-free theorems.

`correct_body` follows the C operation order (each product stored with `pack`, then `add` / `sub`
on stored words); `pk_sub_eq`, `pk_add_eq`, `sub_pk_eq` show that this gives the words of
`Spec.Fixed.correctSlot`.

Pattern: `∃ r, f args = ok r ∧ <r in terms of Spec.Fixed>`. A slice of tree words is read through
`twAt` (the value `int·2^64 + frac` of word `i`).
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.Fixed
import FalconQ64.Math.Storage

open Aeneas Aeneas.Std Result

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace FalconQ64.Refine.FixedBuffers
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk

/-! ## Values of tree words and slices -/

/-- The value of an extracted tree word: `int·2^64 + frac` (`Spec.Fixed.unpack`). -/
def twVal (w : signing.fixed.TreeWord) : ℤ := Spec.Fixed.unpack ⟨w.frac.val, w.int.val⟩

/-- Word `i` of a slice of tree words (zero word past the end). -/
def twAt (s : Slice signing.fixed.TreeWord) (i : ℕ) : ℤ := twVal (s.val.getD i ⟨0#u64, 0#i32⟩)

/-! ## The per-word facts used here (hypotheses) -/

/-- Tree-word operations of `fixed.rs` (each is `pack(op(unpack a, unpack b))`). -/
structure WordOps : Prop where
  add : ∀ a b : signing.fixed.TreeWord,
    ∃ r, signing.fixed.add a b = ok r ∧ twVal r = Spec.Fixed.add (twVal a) (twVal b)
  sub : ∀ a b : signing.fixed.TreeWord,
    ∃ r, signing.fixed.sub a b = ok r ∧ twVal r = Spec.Fixed.sub (twVal a) (twVal b)
  neg : ∀ a : signing.fixed.TreeWord,
    ∃ r, signing.fixed.neg a = ok r ∧ twVal r = Spec.Fixed.neg (twVal a)
  half : ∀ a : signing.fixed.TreeWord,
    ∃ r, signing.fixed.half a = ok r ∧ twVal r = Spec.Fixed.half (twVal a)
  mulUfrac : ∀ (a : signing.fixed.TreeWord) (b : Std.U64),
    ∃ r, signing.fixed.mul_ufrac a b = ok r ∧ twVal r = Spec.Fixed.mulUfrac (twVal a) b.val

/-- The sine table `SIN` read by `sine(i)` is `S.sine`. -/
structure SineTable (S : Tables) : Prop where
  sine : ∀ i : Std.Usize, i.val < 512 → ∃ r, signing.fixed.sine i = ok r ∧ r.val = S.sine i.val

/-- The `i128` operations of `fixed.rs` used by `correct_body` and `mul_root`. -/
structure WideOps : Prop where
  word : ∀ a : Std.I128, ∃ r, signing.fixed.word a = ok r ∧ r.val = Spec.Fixed.word a.val
  mul : ∀ a b : Std.I128, Spec.Fixed.InWord a.val → Spec.Fixed.InWord b.val →
    ∃ r, signing.fixed.mul a b = ok r ∧ r.val = Spec.Fixed.mul a.val b.val
  pack : ∀ x : Std.I128, ∃ w, signing.fixed.pack x = ok w ∧ twVal w = Spec.Fixed.pk x.val
  unpack : ∀ w : signing.fixed.TreeWord, ∃ r, signing.fixed.unpack w = ok r ∧ r.val = twVal w

/-- The slope table `SLOPE` read by `slope_word(j)` is `S.slope` (96-bit words). -/
structure SlopeTable (S : Tables) : Prop where
  slope : ∀ j : Std.Usize, j.val < 512 →
    ∃ r, signing.fixed.slope_word j = ok r ∧ r.val = S.slope j.val
  inWord : ∀ j < 512, Spec.Fixed.InWord (S.slope j)
  /-- Slot 1 (the only slot of a four-word node) is on the direct axis, so its partner slope is
  never read. -/
  one : ¬ swapped S 1

/-- Bytes of a slice (the same definition as `Spec.DirectSigner.bytesOf` of `Spec/DirectCode.lean`). -/
def bytesOf (l : List Std.U8) : List ℕ := l.map (·.val)

/-- The byte decoders of the key cells: `gamma_word` (8-byte cell, signed, doubled;
`Spec.Storage.nodeOnline true ∘ readNode true`; = `FixedLimb.fixed_gamma_word_spec`) and
`read_root` (10-byte cell, sign-extended; `Spec.Storage.readRoot`). -/
structure ByteReads : Prop where
  gamma : ∀ (gamma : Slice Std.U8) (i : Std.Usize), 8 * (i.val + 1) ≤ gamma.length →
    ∃ r, signing.fixed.gamma_word gamma i = ok r ∧
      r.val = Spec.Storage.nodeOnline true
        (Spec.Storage.readNode true (Spec.Storage.segment (bytesOf gamma.val) (8 * i.val) 8))
  root : ∀ cell : Slice Std.U8, 10 ≤ cell.length →
    ∃ r, read_root cell = ok r ∧ r.val = Spec.Storage.readRoot (bytesOf cell.val)

theorem bytesOf_lt (l : List Std.U8) : ∀ b ∈ bytesOf l, b < 256 := by
  intro b hb
  unfold bytesOf at hb
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
  exact x.hBounds

theorem segment_bytes_lt (l : List Std.U8) (o len : ℕ) :
    ∀ b ∈ Spec.Storage.segment (bytesOf l) o len, b < 256 :=
  fun b hb => bytesOf_lt l b (FalconQ64.Math.Storage.mem_segment hb)

/-- A decoded node cell is a 96-bit word (`|m| < 2^95`, compact words doubled stay below
`2^64`). -/
theorem nodeOnline_readNode_inWord (c : Bool) (cell : List ℕ) (hb : ∀ b ∈ cell, b < 256) :
    Spec.Fixed.InWord (Spec.Storage.nodeOnline c (Spec.Storage.readNode c cell)) := by
  have hw := FalconQ64.Math.Storage.leValue_take_lt cell hb (Spec.Storage.slotBytes c)
  have hr := FalconQ64.Math.Storage.signExtend_range (Spec.Storage.nodeBits c)
    (by cases c <;> simp [Spec.Storage.nodeBits, Spec.Storage.slotBytes]) _ hw
  unfold Spec.Fixed.InWord Spec.Storage.nodeOnline Spec.Storage.readNode
  cases c
  · simp only [Spec.Storage.nodeBits, Spec.Storage.slotBytes, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    norm_num at hr ⊢; omega
  · simp only [Spec.Storage.nodeBits, Spec.Storage.slotBytes, ↓reduceIte] at hr ⊢
    norm_num at hr ⊢; omega

/-! ## Generic facts -/

theorem triple_of_exists {α : Type} {m : Result α} {p : α → Prop} (h : ∃ r, m = ok r ∧ p r) :
    m ⦃ p ⦄ := by
  obtain ⟨r, hr, hp⟩ := h
  rw [hr, WP.spec_ok]; exact hp

theorem exists_of_triple {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ v, m = ok v ∧ p v := by
  cases m using Result.cases with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

theorem word_bounds (x : ℤ) : -2 ^ 95 ≤ Spec.Fixed.word x ∧ Spec.Fixed.word x < 2 ^ 95 := by
  unfold Spec.Fixed.word
  have h1 := Int.le_bmod (x := x) (m := 2 ^ 96) (by norm_num)
  have h2 := Int.bmod_lt (x := x) (m := 2 ^ 96) (by norm_num)
  norm_num at h1 h2 ⊢; omega

theorem word_of_inWord (x : ℤ) (h1 : -2 ^ 95 ≤ x) (h2 : x < 2 ^ 95) : Spec.Fixed.word x = x := by
  unfold Spec.Fixed.word
  apply Int.bmod_eq_of_le <;> norm_num <;> omega

/-- `unpack(pack x) = word x`. -/
theorem pk_eq_word (x : ℤ) : Spec.Fixed.pk x = Spec.Fixed.word x := by
  unfold Spec.Fixed.pk Spec.Fixed.pack Spec.Fixed.unpack Spec.Fixed.word
  simp only
  have h0 := Int.emod_nonneg x (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
  rw [Int.toNat_of_nonneg h0]
  simp only [Int.bmod_def]
  norm_num
  split_ifs <;> omega

theorem twVal_bounds (w : signing.fixed.TreeWord) : -2 ^ 95 ≤ twVal w ∧ twVal w < 2 ^ 95 := by
  unfold twVal Spec.Fixed.unpack
  have h1 := w.int.hmin; have h2 := w.int.hmax; have h3 := w.frac.hBounds
  simp only [I32.min, I32.max, UScalarTy.U64_numBits_eq] at *
  norm_num at *; omega

theorem pk_twVal (w : signing.fixed.TreeWord) : Spec.Fixed.pk (twVal w) = twVal w := by
  rw [pk_eq_word, word_of_inWord _ (twVal_bounds w).1 (twVal_bounds w).2]

theorem eq_pk_of (w : signing.fixed.TreeWord) (x : ℤ) (h : twVal w = x) :
    twVal w = Spec.Fixed.pk x := by
  rw [← h, pk_twVal]

theorem add_eq_pk (a b : ℤ) : Spec.Fixed.add a b = Spec.Fixed.pk (a + b) := by
  rw [pk_eq_word] <;> try rfl

theorem sub_eq_pk (a b : ℤ) : Spec.Fixed.sub a b = Spec.Fixed.pk (a - b) := by
  rw [pk_eq_word] <;> try rfl

/-! ## Slices -/

def dTW : signing.fixed.TreeWord := ⟨0#u64, 0#i32⟩

/-- `simp` set for the small `usize` literals of the extracted code. -/
theorem usize_lit :
    (0#usize : Std.Usize).val = 0 ∧ (1#usize : Std.Usize).val = 1 ∧ (2#usize : Std.Usize).val = 2 ∧
    (3#usize : Std.Usize).val = 3 ∧ (8#usize : Std.Usize).val = 8 ∧ (12#usize : Std.Usize).val = 12 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem twAt_eq (s : Slice signing.fixed.TreeWord) (k : ℕ) :
    twAt s k = twVal ((s.val[k]?).getD dTW) := by
  unfold twAt dTW; rw [List.getD_eq_getElem?_getD]

theorem twAt_lt (s : Slice signing.fixed.TreeWord) (k : ℕ) (hk : k < s.val.length) :
    twAt s k = twVal (s.val[k]) := by
  rw [twAt_eq, List.getElem?_eq_getElem hk]
  try rfl

theorem slice_getElem? (l : List signing.fixed.TreeWord) (a b q : ℕ) (hq : q < b - a) :
    (l.slice a b)[q]? = l[a + q]? := by
  unfold List.slice
  rw [List.getElem?_take_of_lt hq, List.getElem?_drop]

theorem twAt_slice (s u : Slice signing.fixed.TreeWord) (a b q r : ℕ) (hu : u.val = s.val.slice a b)
    (hq : q < b - a) (hr : a + q = r) : twAt u q = twAt s r := by
  rw [twAt_eq, twAt_eq, hu, slice_getElem? _ _ _ _ hq, hr]

theorem twAt_take (u s : Slice signing.fixed.TreeWord) (n : ℕ) (hu : u.val = s.val.take n) (q : ℕ)
    (hq : q < n) : twAt u q = twAt s q := by
  rw [twAt_eq, twAt_eq, hu, List.getElem?_take_of_lt hq]

theorem twAt_drop (u s : Slice signing.fixed.TreeWord) (n : ℕ) (hu : u.val = s.val.drop n) (q : ℕ) :
    twAt u q = twAt s (n + q) := by
  rw [twAt_eq, twAt_eq, hu, List.getElem?_drop]

theorem twAt_append (u a b : Slice signing.fixed.TreeWord) (hu : u.val = a.val ++ b.val) (q : ℕ) :
    twAt u q = if q < a.length then twAt a q else twAt b (q - a.length) := by
  rw [twAt_eq, twAt_eq, twAt_eq, hu]
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa [Slice.length] using h)]
  · rw [List.getElem?_append_right (by simp only [Slice.length] at h; omega)]
    try rfl

theorem twAt_setSlice (s : Slice signing.fixed.TreeWord) (j : ℕ) (l : List signing.fixed.TreeWord) (k : ℕ)
    (hl : j + l.length ≤ s.length) :
    twAt (s.setSlice! j l) k =
      if j ≤ k ∧ k < j + l.length then twVal ((l[k - j]?).getD dTW) else twAt s k := by
  rw [twAt_eq, twAt_eq, Slice.setSlice!_val]
  split_ifs with h
  · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨h.1, by omega, by simp only [Slice.length] at hl; omega⟩]
  · push_neg at h
    by_cases hk : k < j
    · rw [List.setSlice!_getElem?_prefix _ _ _ _ hk]
    · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega)]

theorem twAt_sset (s : Slice signing.fixed.TreeWord) (i : Std.Usize) (x : signing.fixed.TreeWord)
    (hi : i.val < s.length) (k : ℕ) :
    twAt (s.set i x) k = if k = i.val then twVal x else twAt s k := by
  rw [twAt_eq, twAt_eq, Slice.set_val_eq]
  by_cases hk : k = i.val
  · subst hk; rw [if_pos rfl, List.getElem?_set_self (by simpa [Slice.length] using hi)] <;> try rfl
  · rw [if_neg hk, List.getElem?_set_ne (Ne.symm hk)]

theorem set2_eq (l : List signing.fixed.TreeWord) (hl : l.length = 2) (a b : signing.fixed.TreeWord) :
    ((l.set 0 a).set 1 b) = [a, b] := by
  match l, hl with
  | [_, _], _ => rfl

theorem set4_eq (l : List signing.fixed.TreeWord) (hl : l.length = 4) (a b c d : signing.fixed.TreeWord) :
    ((((l.set 0 a).set 1 b).set 2 c).set 3 d) = [a, b, c, d] := by
  match l, hl with
  | [_, _, _, _], _ => rfl

theorem twAt_setSlice2 (s : Slice signing.fixed.TreeWord) (j : ℕ) (a b : signing.fixed.TreeWord)
    (hj : j + 2 ≤ s.length) (q : ℕ) :
    twAt (s.setSlice! j [a, b]) q =
      if q = j then twVal a else if q = j + 1 then twVal b else twAt s q := by
  rw [twAt_setSlice _ _ _ _ (by simpa using hj)]
  simp only [List.length_cons, List.length_nil]
  by_cases h0 : q = j
  · subst h0; simp
  · by_cases h1 : q = j + 1
    · subst h1; simp
    · rw [if_neg (by omega), if_neg h0, if_neg h1]

theorem twAt_setSlice4 (s : Slice signing.fixed.TreeWord) (j : ℕ) (a b c d : signing.fixed.TreeWord)
    (hj : j + 4 ≤ s.length) (q : ℕ) :
    twAt (s.setSlice! j [a, b, c, d]) q =
      if q = j then twVal a else if q = j + 1 then twVal b else if q = j + 2 then twVal c
      else if q = j + 3 then twVal d else twAt s q := by
  rw [twAt_setSlice _ _ _ _ (by simpa using hj)]
  simp only [List.length_cons, List.length_nil]
  by_cases h0 : q = j
  · subst h0; simp
  · by_cases h1 : q = j + 1
    · subst h1; simp
    · by_cases h2 : q = j + 2
      · subst h2; simp
      · by_cases h3 : q = j + 3
        · subst h3; simp
        · rw [if_neg (by omega), if_neg h0, if_neg h1, if_neg h2, if_neg h3]

/-! ## Split -/

section Split
variable {S : Tables}
open Spec.Fixed

theorem splitSlot_two (S : Tables) (t : WalkPoly ℤ) :
    splitSlot S (2 * 2) t 0 =
    (pk (half (add (t 0) (t 1))), pk (half (add (t 2) (t 3))),
     pk (half (add (mulUfrac (sub (t 0) (t 1)) (S.sine 1)) (mulUfrac (sub (t 2) (t 3)) (S.sine 1)))),
     pk (half (sub (mulUfrac (sub (t 2) (t 3)) (S.sine 1)) (mulUfrac (sub (t 0) (t 1)) (S.sine 1))))) := by
  rfl

theorem splitSlot_even (S : Tables) (hn qn i : ℕ) (hq : 2 * qn = hn) (h4 : 4 ≤ hn) (hev : i % 2 = 0)
    (t : WalkPoly ℤ) :
    splitSlot S (2 * hn) t i =
    (pk (half (add (t (2 * i)) (t (2 * i + 1)))), pk (half (add (t (hn + 2 * i)) (t (hn + 2 * i + 1)))),
     pk (half (add (mulUfrac (sub (t (2 * i)) (t (2 * i + 1))) (S.sine (hn - 1 - i / 2)))
        (mulUfrac (sub (t (hn + 2 * i)) (t (hn + 2 * i + 1))) (S.sine (qn + i / 2))))),
     pk (half (sub (mulUfrac (sub (t (hn + 2 * i)) (t (hn + 2 * i + 1))) (S.sine (hn - 1 - i / 2)))
        (mulUfrac (sub (t (2 * i)) (t (2 * i + 1))) (S.sine (qn + i / 2)))))) := by
  unfold splitSlot
  have e1 : 2 * hn / 2 = hn := by omega
  have e2 : 2 * hn / 4 = qn := by omega
  simp only [e1, e2, if_neg (show hn ≠ 2 by omega), show i - i % 2 = i by omega, if_pos hev]

theorem splitSlot_odd (S : Tables) (hn qn i : ℕ) (hq : 2 * qn = hn) (h4 : 4 ≤ hn) (hev : i % 2 = 0)
    (t : WalkPoly ℤ) :
    splitSlot S (2 * hn) t (i + 1) =
    (pk (half (add (t (2 * i + 2)) (t (2 * i + 3)))), pk (half (add (t (hn + 2 * i + 2)) (t (hn + 2 * i + 3)))),
     pk (half (sub (mulUfrac (sub (t (hn + 2 * i + 2)) (t (hn + 2 * i + 3))) (S.sine (hn - 1 - i / 2)))
        (mulUfrac (sub (t (2 * i + 2)) (t (2 * i + 3))) (S.sine (qn + i / 2))))),
     pk (half (neg (add (mulUfrac (sub (t (2 * i + 2)) (t (2 * i + 3))) (S.sine (hn - 1 - i / 2)))
        (mulUfrac (sub (t (hn + 2 * i + 2)) (t (hn + 2 * i + 3))) (S.sine (qn + i / 2))))))) := by
  unfold splitSlot
  have e1 : 2 * hn / 2 = hn := by omega
  have e2 : 2 * hn / 4 = qn := by omega
  simp only [e1, e2, if_neg (show hn ≠ 2 by omega), show i + 1 - (i + 1) % 2 = i by omega,
    if_neg (show ¬ (i + 1) % 2 = 0 by omega), show 2 * (i + 1) = 2 * i + 2 by ring,
    show 2 * i + 2 + 1 = 2 * i + 3 by ring, show hn + (2 * i + 2) = hn + 2 * i + 2 by ring,
    show hn + 2 * i + 2 + 1 = hn + 2 * i + 3 by ring]

end Split

namespace SplitLoop

/-- Invariant of the two-lane loop of `split_body` at step `i`: the input halves `f_re`, `f_im`
are read only; slots `k < i` of the four destinations hold `splitSlot`. -/
def Inv (S : Tables) (hn qn : ℕ) (t : WalkPoly ℤ) (ar ai gr gi : Slice signing.fixed.TreeWord)
    (i : ℕ) : Prop :=
  ar.length = qn ∧ ai.length = qn ∧ gr.length = qn ∧ gi.length = qn ∧ i % 2 = 0 ∧ i ≤ qn ∧
  (∀ k < i, twAt ar k = (Spec.Fixed.splitSlot S (2 * hn) t k).1 ∧
    twAt ai k = (Spec.Fixed.splitSlot S (2 * hn) t k).2.1 ∧
    twAt gr k = (Spec.Fixed.splitSlot S (2 * hn) t k).2.2.1 ∧
    twAt gi k = (Spec.Fixed.splitSlot S (2 * hn) t k).2.2.2)

set_option maxHeartbeats 4000000 in
theorem body {S : Tables} (W : WordOps) (T : SineTable S) (hn qn : Std.Usize)
    (hq : 2 * qn.val = hn.val) (hqe : qn.val % 2 = 0) (h4 : 4 ≤ hn.val) (h512 : hn.val ≤ 512)
    (t : WalkPoly ℤ) (fr fi : Slice signing.fixed.TreeWord) (hfr : fr.length = hn.val)
    (hfi : fi.length = hn.val) (efr : ∀ j < hn.val, twAt fr j = t j)
    (efi : ∀ j < hn.val, twAt fi j = t (hn.val + j))
    (ar ai gr gi : Slice signing.fixed.TreeWord) (i : Std.Usize)
    (hI : Inv S hn.val qn.val t ar ai gr gi i.val) :
    signing.fixed.split_body_loop.body hn qn fr fi ar ai gr gi i ⦃ r => match r with
      | .done (a, b, c, d) => Inv S hn.val qn.val t a b c d qn.val
      | .cont (a, b, c, d, i') => Inv S hn.val qn.val t a b c d i'.val ∧
          qn.val - i'.val < qn.val - i.val ⦄ := by
  obtain ⟨hl1, hl2, hl3, hl4, hev, hiq, hdone⟩ := hI
  have hA := fun a b => triple_of_exists (W.add a b)
  have hS := fun a b => triple_of_exists (W.sub a b)
  have hN := fun a => triple_of_exists (W.neg a)
  have hH := fun a => triple_of_exists (W.half a)
  have hM := fun a b => triple_of_exists (W.mulUfrac a b)
  have hSin := fun (i : Std.Usize) (h : i.val < 512) => triple_of_exists (T.sine i h)
  unfold signing.fixed.split_body_loop.body
  step as ⟨i1, hi1⟩
  split_ifs with hlt
  · have hlt' : i1.val < qn.val := by scalar_tac
    have hi2 : i.val + 2 ≤ qn.val := by omega
    have hsz : 2 ^ 32 ≤ Usize.size := by scalar_tac
    step*
    all_goals try (rcases System.Platform.numBits_eq with h | h <;> simp [h]; done)
    all_goals try (have hj : j.val = 2 * i.val := by
                    rw [j_post, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring)
    all_goals try (rw [hj]; scalar_tac)
    all_goals try (simp only [i6_post, hj, hfr]; omega)
    all_goals try (simp only [i6_post, hj, hfi]; omega)
    all_goals try (simp only [Slice.length] at *; omega)
    have hi3 : i3.val = i.val / 2 := by rw [i3_post, Nat.shiftRight_eq_div_pow]; try rfl
    have esr : s_re.val = S.sine (hn.val - 1 - i.val / 2) := by
      rw [s_re_post, i4_post, i2_post, hi3]
    have esi : s_im.val = S.sine (qn.val + i.val / 2) := by rw [s_im_post, i5_post, hi3]
    have hx : x.val.length = 4 := by have := x_post1; simp only [Slice.length] at this; omega
    have hy : y.val.length = 4 := by have := y_post1; simp only [Slice.length] at this; omega
    have gx : ∀ r (hr : r < 4), twVal (x.val[r]'(by omega)) = t (2 * i.val + r) := by
      intro r hr
      rw [← twAt_lt _ _ (by omega), twAt_slice fr x j i6 r (2 * i.val + r) x_post (by omega) (by omega),
        efr _ (by omega)]
    have gy : ∀ r (hr : r < 4), twVal (y.val[r]'(by omega)) = t (hn.val + 2 * i.val + r) := by
      intro r hr
      rw [← twAt_lt _ _ (by omega), twAt_slice fi y j i6 r (2 * i.val + r) y_post (by omega) (by omega),
        efi _ (by omega), Nat.add_assoc]
    have ea : twVal a = t (2 * i.val) := by rw [a_post]; exact gx 0 (by omega)
    have eb : twVal b = t (2 * i.val + 1) := by rw [b_post]; exact gx 1 (by omega)
    have ec : twVal c = t (hn.val + 2 * i.val) := by rw [c_post]; exact gy 0 (by omega)
    have ed : twVal d = t (hn.val + 2 * i.val + 1) := by rw [d_post]; exact gy 1 (by omega)
    have ea1 : twVal a1 = t (2 * i.val + 2) := by rw [a1_post]; exact gx 2 (by omega)
    have eb1 : twVal b1 = t (2 * i.val + 3) := by rw [b1_post]; exact gx 3 (by omega)
    have ec1 : twVal c1 = t (hn.val + 2 * i.val + 2) := by rw [c1_post]; exact gy 2 (by omega)
    have ed1 : twVal d1 = t (hn.val + 2 * i.val + 3) := by rw [d1_post]; exact gy 3 (by omega)
    have hpl : p.val.length = 2 := by have := p_post1; simp only [Slice.length] at this; omega
    have hql : q.val.length = 2 := by have := q_post1; simp only [Slice.length] at this; omega
    have hul : u.val.length = 2 := by have := u_post1; simp only [Slice.length] at this; omega
    have hvl : v.val.length = 2 := by have := v_post1; simp only [Slice.length] at this; omega
    have hsv : s.val = [tw, tw6] := by
      rw [s_post, p1_post, Slice.set_val_eq, Slice.set_val_eq]; exact set2_eq _ hpl _ _
    have hsv1 : s1.val = [tw1, tw7] := by
      rw [s1_post, q1_post, Slice.set_val_eq, Slice.set_val_eq]; exact set2_eq _ hql _ _
    have hsv2 : s2.val = [tw3, tw9] := by
      rw [s2_post, u1_post, Slice.set_val_eq, Slice.set_val_eq]; exact set2_eq _ hul _ _
    have hsv3 : s3.val = [tw5, tw12] := by
      rw [s3_post, v1_post, Slice.set_val_eq, Slice.set_val_eq]; exact set2_eq _ hvl _ _
    have kr : ∀ qq, twAt (index_mut_back s) qq =
        if qq = i.val then twVal tw else if qq = i.val + 1 then twVal tw6 else twAt ar qq := by
      intro qq; rw [p_post2, hsv]; exact twAt_setSlice2 _ _ _ _ (by omega) qq
    have ki : ∀ qq, twAt (index_mut_back1 s1) qq =
        if qq = i.val then twVal tw1 else if qq = i.val + 1 then twVal tw7 else twAt ai qq := by
      intro qq; rw [q_post2, hsv1]; exact twAt_setSlice2 _ _ _ _ (by omega) qq
    have kg : ∀ qq, twAt (index_mut_back2 s2) qq =
        if qq = i.val then twVal tw3 else if qq = i.val + 1 then twVal tw9 else twAt gr qq := by
      intro qq; rw [u_post2, hsv2]; exact twAt_setSlice2 _ _ _ _ (by omega) qq
    have kgi : ∀ qq, twAt (index_mut_back3 s3) qq =
        if qq = i.val then twVal tw5 else if qq = i.val + 1 then twVal tw12 else twAt gi qq := by
      intro qq; rw [v_post2, hsv3]; exact twAt_setSlice2 _ _ _ _ (by omega) qq
    have hE := splitSlot_even S hn.val qn.val i.val hq h4 hev t
    have hO := splitSlot_odd S hn.val qn.val i.val hq h4 hev t
    refine ⟨⟨by rw [p_post2, Slice.setSlice!_length]; exact hl1,
      by rw [q_post2, Slice.setSlice!_length]; exact hl2,
      by rw [u_post2, Slice.setSlice!_length]; exact hl3,
      by rw [v_post2, Slice.setSlice!_length]; exact hl4,
      by omega, by omega, ?_⟩, by omega⟩
    intro k hk
    rw [i7_post] at hk
    rw [kr, ki, kg, kgi]
    rcases (by omega : k < i.val ∨ k = i.val ∨ k = i.val + 1) with hk' | hk' | hk'
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hdone k hk'
    · subst hk'
      rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, hE]
      refine ⟨eq_pk_of _ _ ?_, eq_pk_of _ _ ?_, eq_pk_of _ _ ?_, eq_pk_of _ _ ?_⟩
      · rw [tw_post, t_re_post, ea, eb]
      · rw [tw1_post, t_im_post, ec, ed]
      · rw [tw3_post, tw2_post, t0_post, t1_post, u_re_post, u_im_post, ea, eb, ec, ed, esr, esi]
      · rw [tw5_post, tw4_post, t3_post, t2_post, u_re_post, u_im_post, ea, eb, ec, ed, esr, esi]
    · subst hk'
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl,
        if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl, hO]
      refine ⟨eq_pk_of _ _ ?_, eq_pk_of _ _ ?_, eq_pk_of _ _ ?_, eq_pk_of _ _ ?_⟩
      · rw [tw6_post, t_re1_post, ea1, eb1]
      · rw [tw7_post, t_im1_post, ec1, ed1]
      · rw [tw9_post, tw8_post, t11_post, t01_post, u_re1_post, u_im1_post, ea1, eb1, ec1, ed1, esr, esi]
      · rw [tw12_post, tw11_post, tw10_post, t21_post, t31_post, u_re1_post, u_im1_post,
          ea1, eb1, ec1, ed1, esr, esi]
  · have hlt' : ¬ i1.val < qn.val := by scalar_tac
    have hiq' : i.val = qn.val := by omega
    simp only [WP.spec_ok]
    refine ⟨hl1, hl2, hl3, hl4, by omega, le_refl _, fun k hk => hdone k (by omega)⟩

theorem loop_spec {S : Tables} (W : WordOps) (T : SineTable S) (hn qn : Std.Usize)
    (hq : 2 * qn.val = hn.val) (hqe : qn.val % 2 = 0) (h4 : 4 ≤ hn.val) (h512 : hn.val ≤ 512)
    (t : WalkPoly ℤ) (fr fi : Slice signing.fixed.TreeWord) (hfr : fr.length = hn.val)
    (hfi : fi.length = hn.val) (efr : ∀ j < hn.val, twAt fr j = t j)
    (efi : ∀ j < hn.val, twAt fi j = t (hn.val + j))
    (ar ai gr gi : Slice signing.fixed.TreeWord)
    (hI : Inv S hn.val qn.val t ar ai gr gi 0) :
    signing.fixed.split_body_loop hn qn fr fi ar ai gr gi 0#usize ⦃ r =>
      Inv S hn.val qn.val t r.1 r.2.1 r.2.2.1 r.2.2.2 qn.val ⦄ := by
  unfold signing.fixed.split_body_loop
  apply loop.spec_decr_nat (fun p => qn.val - p.2.2.2.2.val)
    (fun p => Inv S hn.val qn.val t p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.val)
  · rintro ⟨a, b, c, d, i⟩ hI'
    apply WP.spec_mono (body W T hn qn hq hqe h4 h512 t fr fi hfr hfi efr efi a b c d i hI')
    rintro (⟨a', b', c', d', i'⟩ | ⟨a', b', c', d'⟩) hr
    · exact hr
    · exact hr
  · exact hI

end SplitLoop

/-- The two output slots of `Spec.Fixed.split` (`m = 2 hn` coordinates). -/
theorem split_fst (S : Tables) (hn qn : ℕ) (hq : 2 * qn = hn) (t : WalkPoly ℤ) (i : ℕ) :
    (Spec.Fixed.split S (2 * hn) t).1 i =
      if i < qn then (Spec.Fixed.splitSlot S (2 * hn) t i).1
      else (Spec.Fixed.splitSlot S (2 * hn) t (i - qn)).2.1 := by
  unfold Spec.Fixed.split; simp only [show 2 * hn / 4 = qn by omega]

theorem split_snd (S : Tables) (hn qn : ℕ) (hq : 2 * qn = hn) (t : WalkPoly ℤ) (i : ℕ) :
    (Spec.Fixed.split S (2 * hn) t).2 i =
      if i < qn then (Spec.Fixed.splitSlot S (2 * hn) t i).2.2.1
      else (Spec.Fixed.splitSlot S (2 * hn) t (i - qn)).2.2.2 := by
  unfold Spec.Fixed.split; simp only [show 2 * hn / 4 = qn by omega]

set_option maxHeartbeats 4000000 in
/-- **`split_body`** (`fixed.rs`): for `hn = f0.len()` equal to 2 (the size-4 path) or a multiple
of 4 up to 512 (the two-lane path), `f` of `2 hn` words is left unchanged and the destinations
`f0`, `f1` receive the even and odd child of `Spec.Fixed.split`. -/
theorem split_body_triple {S : Tables} (W : WordOps) (T : SineTable S)
    (f f0 f1 : Slice signing.fixed.TreeWord) (hn : ℕ)
    (hhn : hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512))
    (hf : f.length = 2 * hn) (hf0 : f0.length = hn) (hf1 : f1.length = hn) :
    signing.fixed.split_body f f0 f1 ⦃ r => r.1.length = hn ∧ r.2.length = hn ∧
      ∀ i < hn, twAt r.1 i = (Spec.Fixed.split S (2 * hn) (twAt f)).1 i ∧
        twAt r.2 i = (Spec.Fixed.split S (2 * hn) (twAt f)).2 i ⦄ := by
  have hA := fun a b => triple_of_exists (W.add a b)
  have hS := fun a b => triple_of_exists (W.sub a b)
  have hH := fun a => triple_of_exists (W.half a)
  have hM := fun a b => triple_of_exists (W.mulUfrac a b)
  have hSin := fun (i : Std.Usize) (h : i.val < 512) => triple_of_exists (T.sine i h)
  have hN : f0.len.val = hn := by rw [Slice.len_val, hf0]
  subst hN
  have hf0' : f0.val.length = f0.len.val := by rw [Slice.len_val]; try rfl
  have hfl : f.val.length = 2 * f0.len.val := hf
  have hf1l : f1.val.length = f0.len.val := hf1
  unfold signing.fixed.split_body
  step*
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  · -- the size-4 path
    have h2 : f0.len.val = 2 := by
      have := UScalar.val_eq_of_eq ‹f0.len = 2#usize›; simpa using this
    have g : ∀ r (hr : r < 4), twVal (f.val[r]'(by omega)) = twAt f r := by
      intro r hr; rw [← twAt_lt _ _ (by omega)]
    have v0 : twVal f_0 = twAt f 0 := by rw [f_0_post]; exact g 0 (by omega)
    have v1 : twVal f_1 = twAt f 1 := by rw [f_1_post]; exact g 1 (by omega)
    have v2 : twVal f_2 = twAt f 2 := by rw [f_2_post]; exact g 2 (by omega)
    have v3 : twVal f_3 = twAt f 3 := by rw [f_3_post]; exact g 3 (by omega)
    have key0 : ∀ q, twAt f02 q = if q = 1 then twVal tw1 else if q = 0 then twVal tw else twAt f0 q := by
      intro q
      rw [f02_post, twAt_sset _ _ _ (by simp [f01_post, Slice.length, usize_lit]; omega), f01_post,
        twAt_sset _ _ _ (by simp only [Slice.length, usize_lit]; omega)]
      rfl
    have key1 : ∀ q, twAt f12 q = if q = 1 then twVal tw5 else if q = 0 then twVal tw3 else twAt f1 q := by
      intro q
      rw [f12_post, twAt_sset _ _ _ (by simp [f11_post, Slice.length, usize_lit]; omega), f11_post,
        twAt_sset _ _ _ (by simp only [Slice.length, usize_lit]; omega)]
      rfl
    simp only [usize_lit] at *
    refine ⟨by simp [f02_post, f01_post]; omega, by simp [f12_post, f11_post]; omega, fun i hi => ?_⟩
    rw [key0, key1, split_fst S 2 1 (by norm_num), split_snd S 2 1 (by norm_num)]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [show ¬ (0 : ℕ) = 1 by decide, if_true, if_false, show (0 : ℕ) < 1 by decide,
        splitSlot_two]
      refine ⟨eq_pk_of _ _ ?_, eq_pk_of _ _ ?_⟩
      · rw [tw_post, t_re_post, v0, v1]
      · rw [tw3_post, tw2_post, t0_post, t1_post, u_re_post, u_im_post, v0, v1, v2, v3, s_post]
    · simp only [if_true, show ¬ (1 : ℕ) < 1 by decide, if_false, Nat.sub_self, splitSlot_two]
      refine ⟨eq_pk_of _ _ ?_, eq_pk_of _ _ ?_⟩
      · rw [tw1_post, t_im_post, v2, v3]
      · rw [tw5_post, tw4_post, t0_post, t1_post, u_re_post, u_im_post, v0, v1, v2, v3, s_post]
  · -- the two-lane path
    have hne : f0.len.val ≠ 2 := fun h => ‹¬f0.len = 2#usize› ((UScalar.eq_equiv _ _).2 (by rw [h] <;> try rfl))
    obtain ⟨hm4, h4, h512⟩ := hhn.resolve_left hne
    have hqv : qn.val = f0.len.val / 2 := by rw [qn_post, Nat.shiftRight_eq_div_pow, pow_one]
    have hq : 2 * qn.val = f0.len.val := by omega
    apply WP.spec_bind (SplitLoop.loop_spec W T f0.len qn hq (by omega) h4 h512 (twAt f) f_re f_im
      f_re_post (by rw [f_re_post1, hf]; omega)
      (fun j hj => twAt_take f_re f _ f_re_post2 j hj) (fun j _ => twAt_drop f_im f _ f_re_post3 j)
      a_re a_im g_re g_im
      ⟨a_re_post, by rw [a_re_post1, hf0]; omega, g_re_post, by rw [g_re_post1, hf1]; omega,
        rfl, by omega, fun k hk => absurd hk (by omega)⟩)
    rintro ⟨a, b, c, d⟩ hI
    obtain ⟨hl1, hl2, hl3, hl4, -, -, hdone⟩ := hI
    dsimp only at hl1 hl2 hl3 hl4 hdone ⊢
    obtain ⟨hbv, hbl⟩ := a_re_post4 a b hl1 (by rw [hl2, hf0]; omega)
    obtain ⟨hcv, hcl⟩ := g_re_post4 c d hl3 (by rw [hl4, hf1]; omega)
    refine (WP.spec_ok (split_at_mut_back (a, b), split_at_mut_back1 (c, d))).2 ?_
    dsimp only
    refine ⟨by rw [hbl, hf0], by rw [hcl, hf1], fun i hi => ?_⟩
    rw [twAt_append _ a b hbv, twAt_append _ c d hcv, hl1, hl3, split_fst S _ qn.val hq,
      split_snd S _ qn.val hq]
    by_cases hiq : i < qn.val
    · rw [if_pos hiq, if_pos hiq, if_pos hiq, if_pos hiq]
      exact ⟨(hdone i hiq).1, (hdone i hiq).2.2.1⟩
    · rw [if_neg hiq, if_neg hiq, if_neg hiq, if_neg hiq]
      exact ⟨(hdone (i - qn.val) (by omega)).2.1, (hdone (i - qn.val) (by omega)).2.2.2⟩

/-- `split_body` in the `∃ … = ok …` form. -/
theorem split_body_spec {S : Tables} (W : WordOps) (T : SineTable S)
    (f f0 f1 : Slice signing.fixed.TreeWord) (hn : ℕ)
    (hhn : hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512))
    (hf : f.length = 2 * hn) (hf0 : f0.length = hn) (hf1 : f1.length = hn) :
    ∃ g0 g1, signing.fixed.split_body f f0 f1 = ok (g0, g1) ∧ g0.length = hn ∧ g1.length = hn ∧
      ∀ i < hn, twAt g0 i = (Spec.Fixed.split S (2 * hn) (twAt f)).1 i ∧
        twAt g1 i = (Spec.Fixed.split S (2 * hn) (twAt f)).2 i := by
  obtain ⟨⟨g0, g1⟩, h, hp⟩ := exists_of_triple (split_body_triple W T f f0 f1 hn hhn hf hf0 hf1)
  exact ⟨g0, g1, h, hp⟩

/-- **`split_into`** (`fixed.rs`): the non-inlined copy of `split_body`. -/
theorem split_into_spec {S : Tables} (W : WordOps) (T : SineTable S)
    (f f0 f1 : Slice signing.fixed.TreeWord) (hn : ℕ)
    (hhn : hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512))
    (hf : f.length = 2 * hn) (hf0 : f0.length = hn) (hf1 : f1.length = hn) :
    ∃ g0 g1, signing.fixed.split_into f f0 f1 = ok (g0, g1) ∧ g0.length = hn ∧ g1.length = hn ∧
      ∀ i < hn, twAt g0 i = (Spec.Fixed.split S (2 * hn) (twAt f)).1 i ∧
        twAt g1 i = (Spec.Fixed.split S (2 * hn) (twAt f)).2 i := by
  unfold signing.fixed.split_into
  exact split_body_spec W T f f0 f1 hn hhn hf hf0 hf1

/-! ## Merge -/

/-- The left child restored with the correction `corr` (`restore` on every word): `add_back`
adds the correction back (`Spec.Fixed.adjust false`), otherwise it is subtracted. This is the
`A.add` / `A.sub` of `Spec.Fixed.fixedArith`, undoing `adjust_branch`. -/
def restored (add_back : Bool) (f0 corr : WalkPoly ℤ) : WalkPoly ℤ := fun i =>
  Spec.Fixed.adjust (!add_back) (f0 i) (corr i)

theorem restore_triple (W : WordOps) (l c : signing.fixed.TreeWord) (add_back : Bool) :
    signing.fixed.restore l c add_back ⦃ r =>
      twVal r = Spec.Fixed.adjust (!add_back) (twVal l) (twVal c) ⦄ := by
  unfold signing.fixed.restore Spec.Fixed.adjust
  cases add_back
  · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
    apply triple_of_exists
    obtain ⟨r, h, hv⟩ := W.sub l c
    exact ⟨r, h, by rw [hv, sub_eq_pk]⟩
  · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
    apply triple_of_exists
    obtain ⟨r, h, hv⟩ := W.add l c
    exact ⟨r, h, by rw [hv, add_eq_pk]⟩

theorem twVal_slice_get (s u : Slice signing.fixed.TreeWord) (a b r : ℕ)
    (hu : u.val = s.val.slice a b) (hr : r < b - a) {h : r < u.val.length} :
    twVal (u.val[r]'h) = twAt s (a + r) := by
  rw [← twAt_lt _ _ h, twAt_slice s u a b r (a + r) hu hr rfl]

section MergeSlots
open Spec.Fixed

theorem mergeSlot_two (S : Tables) (f0 f1 : WalkPoly ℤ) :
    mergeSlot S (2 * 2) f0 f1 0 =
    (pk (add (f0 0) (mulUfrac (sub (f1 0) (f1 1)) (S.sine 1))),
     pk (sub (f0 0) (mulUfrac (sub (f1 0) (f1 1)) (S.sine 1))),
     pk (add (f0 1) (mulUfrac (add (f1 0) (f1 1)) (S.sine 1))),
     pk (sub (f0 1) (mulUfrac (add (f1 0) (f1 1)) (S.sine 1)))) := by
  rfl

theorem mergeSlot_even (S : Tables) (hn qn i : ℕ) (hq : 2 * qn = hn) (h4 : 4 ≤ hn) (hev : i % 2 = 0)
    (f0 f1 : WalkPoly ℤ) :
    mergeSlot S (2 * hn) f0 f1 i =
    (pk (add (f0 i) (sub (mulUfrac (f1 i) (S.sine (hn - 1 - i / 2)))
        (mulUfrac (f1 (qn + i)) (S.sine (qn + i / 2))))),
     pk (sub (f0 i) (sub (mulUfrac (f1 i) (S.sine (hn - 1 - i / 2)))
        (mulUfrac (f1 (qn + i)) (S.sine (qn + i / 2))))),
     pk (add (f0 (qn + i)) (add (mulUfrac (f1 i) (S.sine (qn + i / 2)))
        (mulUfrac (f1 (qn + i)) (S.sine (hn - 1 - i / 2))))),
     pk (sub (f0 (qn + i)) (add (mulUfrac (f1 i) (S.sine (qn + i / 2)))
        (mulUfrac (f1 (qn + i)) (S.sine (hn - 1 - i / 2)))))) := by
  unfold mergeSlot
  have e1 : 2 * hn / 2 = hn := by omega
  have e2 : 2 * hn / 4 = qn := by omega
  simp only [e1, e2, if_neg (show hn ≠ 2 by omega), show i - i % 2 = i by omega, if_pos hev]

theorem mergeSlot_odd (S : Tables) (hn qn i : ℕ) (hq : 2 * qn = hn) (h4 : 4 ≤ hn) (hev : i % 2 = 0)
    (f0 f1 : WalkPoly ℤ) :
    mergeSlot S (2 * hn) f0 f1 (i + 1) =
    (pk (sub (f0 (i + 1)) (add (mulUfrac (f1 (i + 1)) (S.sine (qn + i / 2)))
        (mulUfrac (f1 (qn + i + 1)) (S.sine (hn - 1 - i / 2))))),
     pk (add (f0 (i + 1)) (add (mulUfrac (f1 (i + 1)) (S.sine (qn + i / 2)))
        (mulUfrac (f1 (qn + i + 1)) (S.sine (hn - 1 - i / 2))))),
     pk (add (f0 (qn + i + 1)) (sub (mulUfrac (f1 (i + 1)) (S.sine (hn - 1 - i / 2)))
        (mulUfrac (f1 (qn + i + 1)) (S.sine (qn + i / 2))))),
     pk (sub (f0 (qn + i + 1)) (sub (mulUfrac (f1 (i + 1)) (S.sine (hn - 1 - i / 2)))
        (mulUfrac (f1 (qn + i + 1)) (S.sine (qn + i / 2)))))) := by
  unfold mergeSlot
  have e1 : 2 * hn / 2 = hn := by omega
  have e2 : 2 * hn / 4 = qn := by omega
  simp only [e1, e2, if_neg (show hn ≠ 2 by omega), show i + 1 - (i + 1) % 2 = i by omega,
    if_neg (show ¬ (i + 1) % 2 = 0 by omega), Nat.add_assoc]

theorem merge_lo (S : Tables) (hn : ℕ) (f0 f1 : WalkPoly ℤ) (k : ℕ) (hk : 2 * k + 1 < hn) :
    merge S (2 * hn) f0 f1 (2 * k) = (mergeSlot S (2 * hn) f0 f1 k).1 ∧
    merge S (2 * hn) f0 f1 (2 * k + 1) = (mergeSlot S (2 * hn) f0 f1 k).2.1 := by
  unfold merge
  have e1 : 2 * hn / 2 = hn := by omega
  simp only [e1, if_pos (show 2 * k < hn by omega), if_pos hk, show 2 * k / 2 = k by omega,
    show (2 * k + 1) / 2 = k by omega, show 2 * k % 2 = 0 by omega,
    show (2 * k + 1) % 2 = 1 by omega]
  exact ⟨rfl, rfl⟩

theorem merge_hi (S : Tables) (hn : ℕ) (f0 f1 : WalkPoly ℤ) (k : ℕ) :
    merge S (2 * hn) f0 f1 (hn + 2 * k) = (mergeSlot S (2 * hn) f0 f1 k).2.2.1 ∧
    merge S (2 * hn) f0 f1 (hn + 2 * k + 1) = (mergeSlot S (2 * hn) f0 f1 k).2.2.2 := by
  unfold merge
  have e1 : 2 * hn / 2 = hn := by omega
  simp only [e1, if_neg (show ¬ hn + 2 * k < hn by omega), if_neg (show ¬ hn + 2 * k + 1 < hn by omega),
    show hn + 2 * k - hn = 2 * k by omega, show hn + 2 * k + 1 - hn = 2 * k + 1 by omega,
    show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, show 2 * k % 2 = 0 by omega,
    show (2 * k + 1) % 2 = 1 by omega]
  exact ⟨rfl, rfl⟩

end MergeSlots

namespace MergeLoop0

/-- Invariant of the first loop of `merge_body` (upper half, ascending): slots `k < i` of the
upper half hold the imaginary parts of `mergeSlot`. The lower half is only read. -/
def Inv (S : Tables) (hn qn : ℕ) (F0 F1 : WalkPoly ℤ) (up : Slice signing.fixed.TreeWord) (i : ℕ) :
    Prop :=
  up.length = hn ∧ i % 2 = 0 ∧ i ≤ qn ∧
  ∀ k < i, twAt up (2 * k) = (Spec.Fixed.mergeSlot S (2 * hn) F0 F1 k).2.2.1 ∧
    twAt up (2 * k + 1) = (Spec.Fixed.mergeSlot S (2 * hn) F0 F1 k).2.2.2

set_option maxHeartbeats 4000000 in
theorem body {S : Tables} (W : WordOps) (T : SineTable S) (add_back : Bool) (hn qn : Std.Usize)
    (hq : 2 * qn.val = hn.val) (hqe : qn.val % 2 = 0) (h4 : 4 ≤ hn.val) (h512 : hn.val ≤ 512)
    (A C F1 : WalkPoly ℤ)
    (lower a1 gr gi : Slice signing.fixed.TreeWord) (hlo : lower.length = hn.val)
    (ha1 : a1.length = qn.val) (hgr : gr.length = qn.val) (hgi : gi.length = qn.val)
    (elo : ∀ j < hn.val, twAt lower j = C j) (ea1 : ∀ j < qn.val, twAt a1 j = A (qn.val + j))
    (egr : ∀ j < qn.val, twAt gr j = F1 j) (egi : ∀ j < qn.val, twAt gi j = F1 (qn.val + j))
    (up : Slice signing.fixed.TreeWord) (i : Std.Usize)
    (hI : Inv S hn.val qn.val (restored add_back A C) F1 up i.val) :
    signing.fixed.merge_body_loop0.body add_back hn qn lower a1 gr gi up i ⦃ r => match r with
      | .done up' => Inv S hn.val qn.val (restored add_back A C) F1 up' qn.val
      | .cont (up', i') => Inv S hn.val qn.val (restored add_back A C) F1 up' i'.val ∧
          qn.val - i'.val < qn.val - i.val ⦄ := by
  obtain ⟨hl, hev, hiq, hdone⟩ := hI
  have hA := fun a b => triple_of_exists (W.add a b)
  have hS := fun a b => triple_of_exists (W.sub a b)
  have hM := fun a b => triple_of_exists (W.mulUfrac a b)
  have hR := restore_triple W
  have hSin := fun (i : Std.Usize) (h : i.val < 512) => triple_of_exists (T.sine i h)
  unfold signing.fixed.merge_body_loop0.body
  step as ⟨i1, hi1⟩
  split_ifs with hlt
  · have hlt' : i1.val < qn.val := by scalar_tac
    have hi2 : i.val + 2 ≤ qn.val := by omega
    have hsz : 2 ^ 32 ≤ Usize.size := by scalar_tac
    step*
    all_goals try (rcases System.Platform.numBits_eq with h | h <;> simp [h]; done)
    all_goals try (have hj : i6.val = 2 * i.val := by
                    rw [i6_post, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring)
    all_goals try (rw [hj]; scalar_tac)
    all_goals try (simp only [i7_post, hj, hl]; omega)
    all_goals try (simp only [Slice.length, usize_lit] at *; omega)
    all_goals try (have hol : o_im.length = 4 := by rw [o_im_post1, i7_post]; omega
                   simp only [o_im3_post, o_im2_post, o_im1_post, Slice.length, Slice.set_val_eq,
                     List.length_set, usize_lit] at hol ⊢
                   omega)
    have hi3 : i3.val = i.val / 2 := by rw [i3_post, Nat.shiftRight_eq_div_pow]; try rfl
    have esr : s_re.val = S.sine (hn.val - 1 - i.val / 2) := by
      rw [s_re_post, i4_post, i2_post, hi3]
    have esi : s_im.val = S.sine (qn.val + i.val / 2) := by rw [s_im_post, i5_post, hi3]
    have ex : twVal x = F1 i.val := by
      rw [x_post, twVal_slice_get gr u i.val i10.val 0 u_post (by omega), egr _ (by omega)] <;> try rfl
    have ex1 : twVal x1 = F1 (i.val + 1) := by
      rw [x1_post, twVal_slice_get gr u i.val i10.val 1 u_post (by omega), egr _ (by omega)]
    have ey : twVal y = F1 (qn.val + i.val) := by
      rw [y_post, twVal_slice_get gi v i.val i10.val 0 v_post (by omega), egi _ (by omega)] <;> try rfl
    have ey1 : twVal y1 = F1 (qn.val + i.val + 1) := by
      rw [y1_post, twVal_slice_get gi v i.val i10.val 1 v_post (by omega), egi _ (by omega)] <;> try rfl
    have etw : twVal tw = A (qn.val + i.val) := by
      rw [tw_post, twVal_slice_get a1 q i.val i10.val 0 q_post (by omega), ea1 _ (by omega)] <;> try rfl
    have etw4 : twVal tw4 = A (qn.val + i.val + 1) := by
      rw [tw4_post, twVal_slice_get a1 q i.val i10.val 1 q_post (by omega), ea1 _ (by omega)] <;> try rfl
    have etw1 : twVal tw1 = C (qn.val + i.val) := by
      rw [tw1_post, twVal_slice_get lower c i8.val i9.val 0 c_post (by omega), elo _ (by omega),
        i8_post] <;> try rfl
    have etw5 : twVal tw5 = C (qn.val + i.val + 1) := by
      rw [tw5_post, twVal_slice_get lower c i8.val i9.val 1 c_post (by omega), elo _ (by omega),
        i8_post]
    have hol : o_im.val.length = 4 := by have := o_im_post1; simp only [Slice.length] at this; omega
    have hsv : s.val = [tw2, tw3, tw6, tw7] := by
      rw [s_post, o_im3_post, o_im2_post, o_im1_post, Slice.set_val_eq, Slice.set_val_eq,
        Slice.set_val_eq, Slice.set_val_eq]
      exact set4_eq _ hol _ _ _ _
    have ku : ∀ qq, twAt (index_mut_back s) qq =
        if qq = 2 * i.val then twVal tw2 else if qq = 2 * i.val + 1 then twVal tw3
        else if qq = 2 * i.val + 2 then twVal tw6 else if qq = 2 * i.val + 3 then twVal tw7
        else twAt up qq := by
      intro qq; rw [o_im_post2, hsv, hj]; exact twAt_setSlice4 _ _ _ _ _ _ (by omega) qq
    have hE := mergeSlot_even S hn.val qn.val i.val hq h4 hev (restored add_back A C) F1
    have hO := mergeSlot_odd S hn.val qn.val i.val hq h4 hev (restored add_back A C) F1
    refine ⟨⟨by rw [o_im_post2, Slice.setSlice!_length]; exact hl, by omega, by omega, ?_⟩,
      by omega⟩
    intro k hk
    rw [i10_post] at hk
    rw [ku, ku]
    rcases (by omega : k < i.val ∨ k = i.val ∨ k = i.val + 1) with hk' | hk' | hk'
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hdone k hk'
    · subst hk'
      rw [if_pos rfl, if_neg (by omega), if_pos rfl, hE]
      refine ⟨eq_pk_of _ _ ?_, eq_pk_of _ _ ?_⟩
      · rw [tw2_post, a_im_post, b_im_post, t2_post, t3_post, ex, ey, etw, etw1, esr, esi] <;> try rfl
      · rw [tw3_post, a_im_post, b_im_post, t2_post, t3_post, ex, ey, etw, etw1, esr, esi] <;> try rfl
    · subst hk'
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega), hO]
      refine ⟨eq_pk_of _ _ ?_, eq_pk_of _ _ ?_⟩
      · rw [tw6_post, a_im1_post, b_im1_post, t0_post, t1_post, ex1, ey1, etw4, etw5, esr, esi] <;> try rfl
      · rw [tw7_post, a_im1_post, b_im1_post, t0_post, t1_post, ex1, ey1, etw4, etw5, esr, esi] <;> try rfl
  · have hlt' : ¬ i1.val < qn.val := by scalar_tac
    have hiq' : i.val = qn.val := by omega
    simp only [WP.spec_ok]
    exact ⟨hl, by omega, le_refl _, fun k hk => hdone k (by omega)⟩

theorem loop_spec {S : Tables} (W : WordOps) (T : SineTable S) (add_back : Bool) (hn qn : Std.Usize)
    (hq : 2 * qn.val = hn.val) (hqe : qn.val % 2 = 0) (h4 : 4 ≤ hn.val) (h512 : hn.val ≤ 512)
    (A C F1 : WalkPoly ℤ)
    (lower a1 gr gi : Slice signing.fixed.TreeWord) (hlo : lower.length = hn.val)
    (ha1 : a1.length = qn.val) (hgr : gr.length = qn.val) (hgi : gi.length = qn.val)
    (elo : ∀ j < hn.val, twAt lower j = C j) (ea1 : ∀ j < qn.val, twAt a1 j = A (qn.val + j))
    (egr : ∀ j < qn.val, twAt gr j = F1 j) (egi : ∀ j < qn.val, twAt gi j = F1 (qn.val + j))
    (up : Slice signing.fixed.TreeWord) (hup : up.length = hn.val) :
    signing.fixed.merge_body_loop0 add_back hn qn lower up a1 gr gi 0#usize ⦃ up' =>
      Inv S hn.val qn.val (restored add_back A C) F1 up' qn.val ⦄ := by
  unfold signing.fixed.merge_body_loop0
  apply loop.spec_decr_nat (fun p => qn.val - p.2.val)
    (fun p => Inv S hn.val qn.val (restored add_back A C) F1 p.1 p.2.val)
  · rintro ⟨u, i⟩ hI'
    apply WP.spec_mono (body W T add_back hn qn hq hqe h4 h512 A C F1 lower a1 gr gi hlo ha1 hgr hgi
      elo ea1 egr egi u i hI')
    rintro (⟨u', i'⟩ | u') hr
    · exact hr
    · exact hr
  · exact ⟨hup, rfl, by simp, fun k hk => absurd hk (by simp)⟩

end MergeLoop0

namespace MergeLoop1

/-- Invariant of the second loop of `merge_body` (lower half, descending) at counter `k`: the
words below `2k` are untouched (they still hold the corrections, in particular the unread ones
at positions `< k`), and slots `k ≤ k' < qn` hold the real parts of `mergeSlot`. -/
def Inv (S : Tables) (hn qn : ℕ) (F0 F1 C : WalkPoly ℤ) (lo : Slice signing.fixed.TreeWord) (k : ℕ) :
    Prop :=
  lo.length = hn ∧ k % 2 = 0 ∧ k ≤ qn ∧
  (∀ j < 2 * k, j < hn → twAt lo j = C j) ∧
  ∀ k', k ≤ k' → k' < qn → twAt lo (2 * k') = (Spec.Fixed.mergeSlot S (2 * hn) F0 F1 k').1 ∧
    twAt lo (2 * k' + 1) = (Spec.Fixed.mergeSlot S (2 * hn) F0 F1 k').2.1

set_option maxHeartbeats 4000000 in
theorem body {S : Tables} (W : WordOps) (T : SineTable S) (add_back : Bool) (hn qn : Std.Usize)
    (hq : 2 * qn.val = hn.val) (hqe : qn.val % 2 = 0) (h4 : 4 ≤ hn.val) (h512 : hn.val ≤ 512)
    (A C F1 : WalkPoly ℤ)
    (a0 gr gi : Slice signing.fixed.TreeWord)
    (ha0 : a0.length = qn.val) (hgr : gr.length = qn.val) (hgi : gi.length = qn.val)
    (ea0 : ∀ j < qn.val, twAt a0 j = A j)
    (egr : ∀ j < qn.val, twAt gr j = F1 j) (egi : ∀ j < qn.val, twAt gi j = F1 (qn.val + j))
    (lo : Slice signing.fixed.TreeWord) (k : Std.Usize)
    (hI : Inv S hn.val qn.val (restored add_back A C) F1 C lo k.val) :
    signing.fixed.merge_body_loop1.body add_back hn qn a0 gr gi lo k ⦃ r => match r with
      | .done lo' => Inv S hn.val qn.val (restored add_back A C) F1 C lo' 0
      | .cont (lo', k') => Inv S hn.val qn.val (restored add_back A C) F1 C lo' k'.val ∧
          k'.val < k.val ⦄ := by
  obtain ⟨hl, hev, hkq, hun, hdone⟩ := hI
  have hA := fun a b => triple_of_exists (W.add a b)
  have hS := fun a b => triple_of_exists (W.sub a b)
  have hM := fun a b => triple_of_exists (W.mulUfrac a b)
  have hR := restore_triple W
  have hSin := fun (i : Std.Usize) (h : i.val < 512) => triple_of_exists (T.sine i h)
  unfold signing.fixed.merge_body_loop1.body
  split_ifs with hlt
  · have hk2 : 2 ≤ k.val := by scalar_tac
    have hsz : 2 ^ 32 ≤ Usize.size := by scalar_tac
    step*
    all_goals try (rcases System.Platform.numBits_eq with h | h <;> simp [h]; done)
    all_goals try (have hj : i7.val = 2 * i.val := by
                    rw [i7_post, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring)
    all_goals try (rw [hj]; scalar_tac)
    all_goals try (simp only [i8_post, hj, hl]; omega)
    all_goals try (simp only [Slice.length, usize_lit] at *; omega)
    all_goals try (have hol : o_re.length = 4 := by rw [o_re_post1, i8_post]; omega
                   simp only [o_re3_post, o_re2_post, o_re1_post, Slice.length, Slice.set_val_eq,
                     List.length_set, usize_lit] at hol ⊢
                   omega)
    have hiv : i.val = k.val - 2 := by rw [i_post]
    have hi2 : i2.val = i.val / 2 := by rw [i2_post, Nat.shiftRight_eq_div_pow]; try rfl
    have esr : s_re.val = S.sine (hn.val - 1 - i.val / 2) := by
      rw [s_re_post, i3_post, i1_post, hi2]
    have esi : s_im.val = S.sine (qn.val + i.val / 2) := by rw [s_im_post, i4_post, hi2]
    have ex : twVal x = F1 i.val := by
      rw [x_post, twVal_slice_get gr u i.val i5.val 0 u_post (by omega), egr _ (by omega)] <;> try rfl
    have ex1 : twVal x1 = F1 (i.val + 1) := by
      rw [x1_post, twVal_slice_get gr u i.val i5.val 1 u_post (by omega), egr _ (by omega)]
    have ey : twVal y = F1 (qn.val + i.val) := by
      rw [y_post, twVal_slice_get gi v i.val i5.val 0 v_post (by omega), egi _ (by omega)] <;> try rfl
    have ey1 : twVal y1 = F1 (qn.val + i.val + 1) := by
      rw [y1_post, twVal_slice_get gi v i.val i5.val 1 v_post (by omega), egi _ (by omega)] <;> try rfl
    have etw : twVal tw = A i.val := by
      rw [tw_post, twVal_slice_get a0 p i.val i5.val 0 p_post (by omega), ea0 _ (by omega)] <;> try rfl
    have etw2 : twVal tw2 = A (i.val + 1) := by
      rw [tw2_post, twVal_slice_get a0 p i.val i5.val 1 p_post (by omega), ea0 _ (by omega)]
    have etw1 : twVal tw1 = C i.val := by
      rw [tw1_post, ← twAt_lt _ _ (by simp only [Slice.length] at hl; omega), hun _ (by omega) (by omega)]
    have etw3 : twVal tw3 = C (i.val + 1) := by
      rw [tw3_post, ← twAt_lt _ _ (by simp only [Slice.length] at hl; omega), i6_post,
        hun _ (by omega) (by omega)]
    have hol : o_re.val.length = 4 := by have := o_re_post1; simp only [Slice.length] at this; omega
    have hsv : s.val = [tw4, tw5, tw6, tw7] := by
      rw [s_post, o_re3_post, o_re2_post, o_re1_post, Slice.set_val_eq, Slice.set_val_eq,
        Slice.set_val_eq, Slice.set_val_eq]
      exact set4_eq _ hol _ _ _ _
    have kl : ∀ qq, twAt (index_mut_back s) qq =
        if qq = 2 * i.val then twVal tw4 else if qq = 2 * i.val + 1 then twVal tw5
        else if qq = 2 * i.val + 2 then twVal tw6 else if qq = 2 * i.val + 3 then twVal tw7
        else twAt lo qq := by
      intro qq; rw [o_re_post2, hsv, hj]; exact twAt_setSlice4 _ _ _ _ _ _ (by omega) qq
    have hev' : i.val % 2 = 0 := by omega
    have hE := mergeSlot_even S hn.val qn.val i.val hq h4 hev' (restored add_back A C) F1
    have hO := mergeSlot_odd S hn.val qn.val i.val hq h4 hev' (restored add_back A C) F1
    refine ⟨⟨by rw [o_re_post2, Slice.setSlice!_length]; exact hl, hev', by omega, ?_, ?_⟩, by omega⟩
    · intro j hj1 hj2
      rw [kl, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hun j (by omega) hj2
    · intro k' hk1 hk2
      rw [kl, kl]
      rcases (by omega : k' = i.val ∨ k' = i.val + 1 ∨ k.val ≤ k') with hk' | hk' | hk'
      · subst hk'
        rw [if_pos rfl, if_neg (by omega), if_pos rfl, hE]
        refine ⟨eq_pk_of _ _ ?_, eq_pk_of _ _ ?_⟩
        · rw [tw4_post, a_re0_post, b_re_post, t0_post, t1_post, ex, ey, etw, etw1, esr, esi] <;> try rfl
        · rw [tw5_post, a_re0_post, b_re_post, t0_post, t1_post, ex, ey, etw, etw1, esr, esi] <;> try rfl
      · subst hk'
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega), hO]
        refine ⟨eq_pk_of _ _ ?_, eq_pk_of _ _ ?_⟩
        · rw [tw6_post, a_re1_post, b_re1_post, t2_post, t3_post, ex1, ey1, etw2, etw3, esr, esi] <;>
            try rfl
        · rw [tw7_post, a_re1_post, b_re1_post, t2_post, t3_post, ex1, ey1, etw2, etw3, esr, esi] <;>
            try rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hdone k' hk' hk2
  · have hk1 : k.val ≤ 1 := by scalar_tac
    have hk0 : k.val = 0 := by omega
    simp only [WP.spec_ok]
    rw [hk0] at hun hdone
    exact ⟨hl, rfl, by omega, hun, hdone⟩

theorem loop_spec {S : Tables} (W : WordOps) (T : SineTable S) (add_back : Bool) (hn qn : Std.Usize)
    (hq : 2 * qn.val = hn.val) (hqe : qn.val % 2 = 0) (h4 : 4 ≤ hn.val) (h512 : hn.val ≤ 512)
    (A C F1 : WalkPoly ℤ)
    (a0 gr gi : Slice signing.fixed.TreeWord)
    (ha0 : a0.length = qn.val) (hgr : gr.length = qn.val) (hgi : gi.length = qn.val)
    (ea0 : ∀ j < qn.val, twAt a0 j = A j)
    (egr : ∀ j < qn.val, twAt gr j = F1 j) (egi : ∀ j < qn.val, twAt gi j = F1 (qn.val + j))
    (lo : Slice signing.fixed.TreeWord) (hlo : lo.length = hn.val)
    (elo : ∀ j < hn.val, twAt lo j = C j) :
    signing.fixed.merge_body_loop1 add_back hn qn lo a0 gr gi qn ⦃ lo' =>
      Inv S hn.val qn.val (restored add_back A C) F1 C lo' 0 ⦄ := by
  unfold signing.fixed.merge_body_loop1
  apply loop.spec_decr_nat (fun p => p.2.val)
    (fun p => Inv S hn.val qn.val (restored add_back A C) F1 C p.1 p.2.val)
  · rintro ⟨l, k⟩ hI'
    apply WP.spec_mono (body W T add_back hn qn hq hqe h4 h512 A C F1 a0 gr gi ha0 hgr hgi
      ea0 egr egi l k hI')
    rintro (⟨l', k'⟩ | l') hr
    · exact hr
    · exact hr
  · exact ⟨hlo, hqe, le_refl _, fun j _ hj => elo j hj,
      fun k' hk1 hk2 => absurd hk2 (by dsimp only at hk1; omega)⟩

end MergeLoop1

theorem twAt_list4 (s : Slice signing.fixed.TreeWord) (a b c d : signing.fixed.TreeWord)
    (h : s.val = [a, b, c, d]) :
    twAt s 0 = twVal a ∧ twAt s 1 = twVal b ∧ twAt s 2 = twVal c ∧ twAt s 3 = twVal d := by
  simp only [twAt_eq, h]
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **`merge_body`** (`fixed.rs`): for `hn = f0.len()` equal to 2 or a multiple of 4 up to 512,
`f` (`2 hn` words, its first half holding the correction of the left child) is overwritten with
the merge of the restored left child `restored add_back f0 corr` and the right child `f1`. The
upper half is written first; the lower half is written in descending order, and each correction
word is read before it is overwritten (`MergeLoop1.Inv`). -/
theorem merge_body_triple {S : Tables} (W : WordOps) (T : SineTable S)
    (f f0 f1 : Slice signing.fixed.TreeWord) (add_back : Bool) (hn : ℕ)
    (hhn : hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512))
    (hf : f.length = 2 * hn) (hf0 : f0.length = hn) (hf1 : f1.length = hn) :
    signing.fixed.merge_body f f0 f1 add_back ⦃ f' => f'.length = 2 * hn ∧
      ∀ i < 2 * hn, twAt f' i =
        Spec.Fixed.merge S (2 * hn) (restored add_back (twAt f0) (twAt f)) (twAt f1) i ⦄ := by
  have hA := fun a b => triple_of_exists (W.add a b)
  have hS := fun a b => triple_of_exists (W.sub a b)
  have hM := fun a b => triple_of_exists (W.mulUfrac a b)
  have hR := restore_triple W
  have hSin := fun (i : Std.Usize) (h : i.val < 512) => triple_of_exists (T.sine i h)
  have hN : f0.len.val = hn := by rw [Slice.len_val, hf0]
  subst hN
  have hf0' : f0.val.length = f0.len.val := by rw [Slice.len_val]; try rfl
  have hfl : f.val.length = 2 * f0.len.val := hf
  have hf1l : f1.val.length = f0.len.val := hf1
  unfold signing.fixed.merge_body
  step*
  all_goals try (rcases System.Platform.numBits_eq with h | h <;> simp [h]; done)
  · -- index 3 of the size-4 path
    have h2 : f0.len.val = 2 := by
      have := UScalar.val_eq_of_eq ‹f0.len = 2#usize›; simpa using this
    simp only [f4_post, f3_post, f2_post, Slice.length, Slice.set_val_eq, List.length_set, usize_lit]
    omega
  · -- the size-4 path
    have h2 : f0.len.val = 2 := by
      have := UScalar.val_eq_of_eq ‹f0.len = 2#usize›; simpa using this
    have g : ∀ (s : Slice signing.fixed.TreeWord) r (hr : r < s.val.length), twVal (s.val[r]'hr) = twAt s r := by
      intro s r hr; rw [← twAt_lt _ _ hr]
    have e0 : twVal tw = twAt f0 0 := by rw [tw_post]; exact g _ 0 (by omega)
    have e1 : twVal tw1 = twAt f 0 := by rw [tw1_post]; exact g _ 0 (by omega)
    have e2 : twVal tw2 = twAt f0 1 := by rw [tw2_post]; exact g _ 1 (by omega)
    have e3 : twVal tw3 = twAt f 1 := by rw [tw3_post]; exact g _ 1 (by omega)
    have ex : twVal x = twAt f1 0 := by rw [x_post]; exact g _ 0 (by omega)
    have ey : twVal y = twAt f1 1 := by rw [y_post]; exact g _ 1 (by omega)
    have hsv : f'.val = [tw6, tw7, tw8, tw9] := by
      rw [f'_post, f4_post, f3_post, f2_post, Slice.set_val_eq, Slice.set_val_eq,
        Slice.set_val_eq, Slice.set_val_eq]
      exact set4_eq _ (by omega) _ _ _ _
    obtain ⟨k0, k1, k2, k3⟩ := twAt_list4 f' _ _ _ _ hsv
    simp only [usize_lit]
    refine ⟨by simp only [Slice.length, hsv, List.length_cons, List.length_nil], fun i hi => ?_⟩
    have mlo := merge_lo S 2 (restored add_back (twAt f0) (twAt f)) (twAt f1) 0 (by norm_num)
    have mhi := merge_hi S 2 (restored add_back (twAt f0) (twAt f)) (twAt f1) 0
    have mt := mergeSlot_two S (restored add_back (twAt f0) (twAt f)) (twAt f1)
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at mlo mhi
    rw [mt] at mlo mhi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [k0, mlo.1]; apply eq_pk_of
      rw [tw6_post, a_re_post, b_re_post, tw4_post, e0, e1, ex, ey, s_post] <;> try rfl
    · rw [k1, mlo.2]; apply eq_pk_of
      rw [tw7_post, a_re_post, b_re_post, tw4_post, e0, e1, ex, ey, s_post] <;> try rfl
    · rw [k2, mhi.1]; apply eq_pk_of
      rw [tw8_post, a_im_post, b_im_post, tw5_post, e2, e3, ex, ey, s_post] <;> try rfl
    · rw [k3, mhi.2]; apply eq_pk_of
      rw [tw9_post, a_im_post, b_im_post, tw5_post, e2, e3, ex, ey, s_post] <;> try rfl
  · have hne : f0.len.val ≠ 2 := fun h => ‹¬f0.len = 2#usize› ((UScalar.eq_equiv _ _).2 (by rw [h]; rfl))
    obtain ⟨hm4, h4, h512⟩ := hhn.resolve_left hne
    apply (UScalar.eq_equiv _ _).2
    rw [Slice.len_val, Slice.len_val, lower_post1]; omega
  · have hne : f0.len.val ≠ 2 := fun h => ‹¬f0.len = 2#usize› ((UScalar.eq_equiv _ _).2 (by rw [h]; rfl))
    obtain ⟨hm4, h4, h512⟩ := hhn.resolve_left hne
    have hqv : qn.val = f0.len.val / 2 := by rw [qn_post, Nat.shiftRight_eq_div_pow, pow_one]
    apply (UScalar.eq_equiv _ _).2
    rw [Slice.len_val, a0_post1]; omega
  · -- the general path: upper half, then lower half
    have hne : f0.len.val ≠ 2 := fun h => ‹¬f0.len = 2#usize› ((UScalar.eq_equiv _ _).2 (by rw [h]; rfl))
    obtain ⟨hm4, h4, h512⟩ := hhn.resolve_left hne
    have hqv : qn.val = f0.len.val / 2 := by rw [qn_post, Nat.shiftRight_eq_div_pow, pow_one]
    have hq : 2 * qn.val = f0.len.val := by omega
    have elo : ∀ j < f0.len.val, twAt lower j = twAt f j := fun j hj => twAt_take lower f _ lower_post2 j hj
    have ea0 : ∀ j < qn.val, twAt a0 j = twAt f0 j := fun j hj => twAt_take a0 f0 _ a0_post2 j hj
    have ea1 : ∀ j < qn.val, twAt a1 j = twAt f0 (qn.val + j) := fun j _ => twAt_drop a1 f0 _ a0_post3 j
    have egr : ∀ j < qn.val, twAt g_re j = twAt f1 j := fun j hj => twAt_take g_re f1 _ g_re_post2 j hj
    have egi : ∀ j < qn.val, twAt g_im j = twAt f1 (qn.val + j) :=
      fun j _ => twAt_drop g_im f1 _ g_re_post3 j
    apply WP.spec_bind (MergeLoop0.loop_spec W T add_back f0.len qn hq (by omega) h4 h512
      (twAt f0) (twAt f) (twAt f1) lower a1 g_re g_im lower_post (by rw [a0_post1, hf0]; omega)
      g_re_post (by rw [g_re_post1, hf1]; omega) elo ea1 egr egi upper (by rw [lower_post1, hf]; omega))
    intro up hup
    apply WP.spec_bind (MergeLoop1.loop_spec W T add_back f0.len qn hq (by omega) h4 h512
      (twAt f0) (twAt f) (twAt f1) a0 g_re g_im a0_post (by rw [g_re_post]) (by rw [g_re_post1, hf1]; omega)
      ea0 egr egi lower lower_post elo)
    intro lo hlo
    obtain ⟨hul, -, -, hud⟩ := hup
    obtain ⟨hll, -, -, -, hld⟩ := hlo
    obtain ⟨hbv, hbl⟩ := lower_post4 lo up hll (by rw [hul, hf]; omega)
    rw [WP.spec_ok]
    refine ⟨by rw [hbl, hf], fun i hi => ?_⟩
    rw [twAt_append _ lo up hbv, hll]
    obtain ⟨k', hk' | hk'⟩ := Nat.even_or_odd' i
    · subst hk'
      by_cases hlt : 2 * k' < f0.len.val
      · rw [if_pos hlt, (merge_lo S _ _ _ k' (by omega)).1]
        exact (hld k' (by omega) (by omega)).1
      · rw [if_neg hlt]
        obtain ⟨m, hm⟩ : ∃ m, k' = qn.val + m := ⟨k' - qn.val, by omega⟩
        subst hm
        rw [show 2 * (qn.val + m) = f0.len.val + 2 * m by omega,
          show f0.len.val + 2 * m - f0.len.val = 2 * m by omega, (merge_hi S _ _ _ m).1]
        exact (hud m (by omega)).1
    · subst hk'
      by_cases hlt : 2 * k' + 1 < f0.len.val
      · rw [if_pos hlt, (merge_lo S _ _ _ k' hlt).2]
        exact (hld k' (by omega) (by omega)).2
      · rw [if_neg hlt]
        obtain ⟨m, hm⟩ : ∃ m, k' = qn.val + m := ⟨k' - qn.val, by omega⟩
        subst hm
        rw [show 2 * (qn.val + m) + 1 = f0.len.val + 2 * m + 1 by omega,
          show f0.len.val + 2 * m + 1 - f0.len.val = 2 * m + 1 by omega, (merge_hi S _ _ _ m).2]
        exact (hud m (by omega)).2

/-- `merge_body` in the `∃ … = ok …` form. -/
theorem merge_body_spec {S : Tables} (W : WordOps) (T : SineTable S)
    (f f0 f1 : Slice signing.fixed.TreeWord) (add_back : Bool) (hn : ℕ)
    (hhn : hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512))
    (hf : f.length = 2 * hn) (hf0 : f0.length = hn) (hf1 : f1.length = hn) :
    ∃ f', signing.fixed.merge_body f f0 f1 add_back = ok f' ∧ f'.length = 2 * hn ∧
      ∀ i < 2 * hn, twAt f' i =
        Spec.Fixed.merge S (2 * hn) (restored add_back (twAt f0) (twAt f)) (twAt f1) i :=
  exists_of_triple (merge_body_triple W T f f0 f1 add_back hn hhn hf hf0 hf1)

/-- **`merge_add`** (`fixed.rs`): `merge_body` with `add_back = true`. -/
theorem merge_add_spec {S : Tables} (W : WordOps) (T : SineTable S)
    (f f0 f1 : Slice signing.fixed.TreeWord) (hn : ℕ)
    (hhn : hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512))
    (hf : f.length = 2 * hn) (hf0 : f0.length = hn) (hf1 : f1.length = hn) :
    ∃ f', signing.fixed.merge_add f f0 f1 = ok f' ∧ f'.length = 2 * hn ∧
      ∀ i < 2 * hn, twAt f' i =
        Spec.Fixed.merge S (2 * hn) (restored true (twAt f0) (twAt f)) (twAt f1) i := by
  unfold signing.fixed.merge_add
  exact merge_body_spec W T f f0 f1 true hn hhn hf hf0 hf1

/-- **`merge_sub`** (`fixed.rs`): `merge_body` with `add_back = false`. -/
theorem merge_sub_spec {S : Tables} (W : WordOps) (T : SineTable S)
    (f f0 f1 : Slice signing.fixed.TreeWord) (hn : ℕ)
    (hhn : hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512))
    (hf : f.length = 2 * hn) (hf0 : f0.length = hn) (hf1 : f1.length = hn) :
    ∃ f', signing.fixed.merge_sub f f0 f1 = ok f' ∧ f'.length = 2 * hn ∧
      ∀ i < 2 * hn, twAt f' i =
        Spec.Fixed.merge S (2 * hn) (restored false (twAt f0) (twAt f)) (twAt f1) i := by
  unfold signing.fixed.merge_sub
  exact merge_body_spec W T f f0 f1 false hn hhn hf hf0 hf1

/-- **`merge_corrected`** (`fixed.rs`): restore the left child `f0` with the correction held in
the first half of `f` (add it back when `add_back`, i.e. on the right polynomial tree; subtract
it otherwise), then merge with `f1` into `f`. -/
theorem merge_corrected_spec {S : Tables} (W : WordOps) (T : SineTable S)
    (f f0 f1 : Slice signing.fixed.TreeWord) (add_back : Bool) (hn : ℕ)
    (hhn : hn = 2 ∨ (hn % 4 = 0 ∧ 4 ≤ hn ∧ hn ≤ 512))
    (hf : f.length = 2 * hn) (hf0 : f0.length = hn) (hf1 : f1.length = hn) :
    ∃ f', signing.fixed.merge_corrected f f0 f1 add_back = ok f' ∧ f'.length = 2 * hn ∧
      ∀ i < 2 * hn, twAt f' i =
        Spec.Fixed.merge S (2 * hn) (restored add_back (twAt f0) (twAt f)) (twAt f1) i := by
  unfold signing.fixed.merge_corrected
  cases add_back
  · simp only [Bool.false_eq_true, if_false]
    exact merge_sub_spec W T f f0 f1 hn hhn hf hf0 hf1
  · simp only [if_true]
    exact merge_add_spec W T f f0 f1 hn hhn hf hf0 hf1

/-! ## Correction -/

/-- Triple forms of the `i128` facts, with the 96-bit range of each result. -/
theorem mul_triple (Wd : WideOps) (a b : Std.I128) (ha1 : -2 ^ 95 ≤ a.val) (ha2 : a.val < 2 ^ 95)
    (hb1 : -2 ^ 95 ≤ b.val) (hb2 : b.val < 2 ^ 95) :
    signing.fixed.mul a b ⦃ r => r.val = Spec.Fixed.mul a.val b.val ∧ -2 ^ 95 ≤ r.val ∧ r.val < 2 ^ 95 ⦄ := by
  obtain ⟨r, h, hv⟩ := Wd.mul a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
  rw [h, WP.spec_ok, hv]
  exact ⟨rfl, word_bounds _⟩

theorem word_triple (Wd : WideOps) (a : Std.I128) :
    signing.fixed.word a ⦃ r => r.val = Spec.Fixed.word a.val ∧ -2 ^ 95 ≤ r.val ∧ r.val < 2 ^ 95 ⦄ := by
  obtain ⟨r, h, hv⟩ := Wd.word a
  rw [h, WP.spec_ok, hv]
  exact ⟨rfl, word_bounds _⟩

theorem unpack_triple (Wd : WideOps) (w : signing.fixed.TreeWord) :
    signing.fixed.unpack w ⦃ r => r.val = twVal w ∧ -2 ^ 95 ≤ r.val ∧ r.val < 2 ^ 95 ⦄ := by
  obtain ⟨r, h, hv⟩ := Wd.unpack w
  rw [h, WP.spec_ok, hv]
  exact ⟨rfl, twVal_bounds w⟩

theorem slope_triple {S : Tables} (Sl : SlopeTable S) (j : Std.Usize) (hj : j.val < 512) :
    signing.fixed.slope_word j ⦃ r => r.val = S.slope j.val ∧ -2 ^ 95 ≤ r.val ∧ r.val < 2 ^ 95 ⦄ := by
  obtain ⟨r, h, hv⟩ := Sl.slope j hj
  rw [h, WP.spec_ok, hv]
  exact ⟨rfl, Sl.inWord _ hj⟩

/-- `word` only depends on the residue modulo `2^96`. -/
theorem word_mod (x : ℤ) : Spec.Fixed.word x % 2 ^ 96 = x % 2 ^ 96 := by
  unfold Spec.Fixed.word; simp only [Int.bmod_def]; norm_num; split_ifs <;> omega

theorem word_congr' (x y : ℤ) (h : x % 2 ^ 96 = y % 2 ^ 96) : Spec.Fixed.word x = Spec.Fixed.word y := by
  unfold Spec.Fixed.word; simp only [Int.bmod_def]; norm_num at h ⊢; rw [h]

/-- A stored product followed by a stored sum or difference is the wrapped exact expression
(the C operation order of `correct_body`: `rx` operations on stored words). -/
theorem pk_sub_eq (m a : ℤ) : Spec.Fixed.sub (Spec.Fixed.pk m) a = Spec.Fixed.word (m - a) := by
  unfold Spec.Fixed.sub; rw [pk_eq_word]; apply word_congr'; have := word_mod m; omega

theorem pk_add_eq (m a : ℤ) : Spec.Fixed.add (Spec.Fixed.pk m) a = Spec.Fixed.word (m + a) := by
  unfold Spec.Fixed.add; rw [pk_eq_word]; apply word_congr'; have := word_mod m; omega

theorem sub_pk_eq (a m : ℤ) : Spec.Fixed.sub a (Spec.Fixed.pk m) = Spec.Fixed.word (a - m) := by
  unfold Spec.Fixed.sub; rw [pk_eq_word]; apply word_congr'; have := word_mod m; omega

/-- For an even `h`, adding `h` commutes with flipping the low bit. -/
theorem add_xor_one (h i : ℕ) (hh : h % 2 = 0) : h + (i ^^^ 1) = (h + i) ^^^ 1 := by
  have he : Even h := Nat.even_iff.2 hh
  rcases Nat.even_or_odd i with hi | hi
  · rw [Nat.xor_one_of_even hi, Nat.xor_one_of_even (he.add hi)]; ring
  · have h1 : 1 ≤ i := hi.pos
    rw [Nat.xor_one_of_odd hi, Nat.xor_one_of_odd (he.add_odd hi)]; omega

namespace CorrectLoop

/-- Invariant of the loop of `correct_body`: slots `i < start` of both destination halves hold
`correctSlot`. -/
def Inv (S : Tables) (t : Storage.ExpandedKey) (d p : ℕ) (r : WalkPoly ℤ) (h : ℕ)
    (it : core.ops.range.Range Std.Usize) (dr di : Slice signing.fixed.TreeWord) : Prop :=
  it.end.val = h ∧ it.start.val ≤ h ∧ dr.length = h ∧ di.length = h ∧
  ∀ i < it.start.val, twAt dr i = (Spec.Fixed.correctSlot S t (4 * h) d p r i).1 ∧
    twAt di i = (Spec.Fixed.correctSlot S t (4 * h) d p r i).2

set_option maxHeartbeats 4000000 in
theorem body {S : Tables} (W : WordOps) (Wd : WideOps) (Sl : SlopeTable S) (t : Storage.ExpandedKey) (d p : ℕ)
    (r : WalkPoly ℤ) (gamma : Slice Std.U8) (hw : Std.Usize) (hh : hw.val ≤ 256)
    (hpar : hw.val = 1 ∨ hw.val % 2 = 0)
    (ar ai : Slice signing.fixed.TreeWord) (har : ar.length = hw.val) (hai : ai.length = hw.val)
    (ear : ∀ i < hw.val, twAt ar i = r i) (eai : ∀ i < hw.val, twAt ai i = r (hw.val + i))
    (hGam : ∀ i : Std.Usize, i.val < hw.val → signing.fixed.gamma_word gamma i ⦃ v =>
      v.val = nodeWord t d p i.val ∧ -2 ^ 95 ≤ v.val ∧ v.val < 2 ^ 95 ⦄)
    (it : core.ops.range.Range Std.Usize) (dr di : Slice signing.fixed.TreeWord)
    (hI : Inv S t d p r hw.val it dr di) :
    signing.fixed.correct_body_loop.body gamma hw ar ai it dr di ⦃ res => match res with
      | .done (dr', di') => Inv S t d p r hw.val it dr' di' ∧ it.start.val = hw.val
      | .cont (it', dr', di') => Inv S t d p r hw.val it' dr' di' ∧
          it'.end.val - it'.start.val < it.end.val - it.start.val ⦄ := by
  obtain ⟨he, hs, hl1, hl2, hdone⟩ := hI
  have hMul := mul_triple Wd
  have hWord := word_triple Wd
  have hUnp := unpack_triple Wd
  have hSl := slope_triple Sl
  have hPack := fun x => triple_of_exists (Wd.pack x)
  have hAdd := fun a b => triple_of_exists (W.add a b)
  have hSub := fun a b => triple_of_exists (W.sub a b)
  unfold signing.fixed.correct_body_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, it1⟩ ⟨ho, hs1, he1⟩
    subst ho
    step*
    have hi1 : i1.val = 2 ^ 64 := by
      rw [i1_post, I128.size_def, I128.numBits_def, IScalarTy.I128_numBits_eq]; decide
    have hj512 : j.val < 512 := by omega
    have hre : re.val = r it.start.val := by
      rw [re_post, tw_post, ← twAt_lt _ _ (by simp only [Slice.length] at har; omega), ear _ (by omega)]
    have him : im.val = r (hw.val + it.start.val) := by
      rw [im_post, tw1_post, ← twAt_lt _ _ (by simp only [Slice.length] at hai; omega), eai _ (by omega)]
    have hsl : S.slope (hw.val + it.start.val) = slope.val := by rw [slope_post, j_post]
    -- on the swapped axis the node has at least two slots, so `h` is even
    have hev : swapped S (hw.val + it.start.val) → hw.val % 2 = 0 := by
      intro hsw
      rcases hpar with h1 | h2
      · exfalso
        apply Sl.one
        rw [show (1 : ℕ) = hw.val + it.start.val by omega]; exact hsw
      · exact h2
    have finish : ∀ (tw2 tw3 : signing.fixed.TreeWord),
        twVal tw2 = (Spec.Fixed.correctSlot S t (4 * hw.val) d p r it.start.val).1 →
        twVal tw3 = (Spec.Fixed.correctSlot S t (4 * hw.val) d p r it.start.val).2 →
        Inv S t d p r hw.val it1 (dr.set it.start tw2) (di.set it.start tw3) ∧
          it1.end.val - it1.start.val < it.end.val - it.start.val := by
      intro tw2 tw3 v2 v3
      refine ⟨⟨by rw [he1]; exact he, by omega, by simp [hl1], by simp [hl2], fun i hi => ?_⟩,
        by rw [hs1, he1]; omega⟩
      rw [hs1] at hi
      rw [twAt_sset _ _ _ (by omega), twAt_sset _ _ _ (by omega)]
      by_cases hi' : i = it.start.val
      · subst hi'; rw [if_pos rfl, if_pos rfl]; exact ⟨v2, v3⟩
      · rw [if_neg hi', if_neg hi']; exact hdone i (by omega)
    by_cases c1 : slope.val < -2 ^ 64
    · have hsw : swapped S (hw.val + it.start.val) := Or.inl (by rw [hsl]; exact c1)
      have hev' := hev hsw
      rw [if_pos (by scalar_tac)]
      step as ⟨ix, hix, hixb⟩
      have hix' : ix.val = it.start.val ^^^ 1 := by rw [hix]; simp
      have hidx : hw.val + ix.val = (hw.val + it.start.val) ^^^ 1 := by
        rw [hix']; exact add_xor_one _ _ hev'
      have hjx512 : (hw.val + it.start.val) ^^^ 1 < 512 :=
        Nat.xor_lt_two_pow (n := 9) (by norm_num; omega) (by norm_num)
      step as ⟨jx, hjx⟩
      have hjx' : jx.val = (hw.val + it.start.val) ^^^ 1 := by rw [hjx, hidx]
      step as ⟨alt, halt, halt1, halt2⟩
      step as ⟨m1, hm1, hm1a, hm1b⟩
      step as ⟨p1, hp1⟩
      step as ⟨x1, hx1⟩
      step as ⟨m2, hm2, hm2a, hm2b⟩
      step as ⟨p2, hp2⟩
      step as ⟨y1, hy1⟩
      have ex : twVal x1 = Spec.Fixed.word (Spec.Fixed.mul re.val alt.val - im.val) := by
        rw [hx1, hp1, hm1, ← im_post, pk_sub_eq]
      have ey : twVal y1 = Spec.Fixed.word (Spec.Fixed.mul im.val alt.val + re.val) := by
        rw [hy1, hp2, hm2, ← re_post, pk_add_eq]
      step*
      rw [s_post, s1_post]
      apply finish
      · unfold Spec.Fixed.correctSlot
        simp only [show 4 * hw.val / 4 = hw.val by omega]
        rw [if_pos hsw]
        rw [tw2_post, i4_post, i3_post, ex, halt, hjx', hre, him, v_post]
      · unfold Spec.Fixed.correctSlot
        simp only [show 4 * hw.val / 4 = hw.val by omega]
        rw [if_pos hsw]
        rw [tw3_post, i6_post, i5_post, ey, halt, hjx', hre, him, v_post]
    · rw [if_neg (by scalar_tac)]
      by_cases c2 : 2 ^ 64 < slope.val
      · have hsw : swapped S (hw.val + it.start.val) := Or.inr (by rw [hsl]; exact c2)
        have hev' := hev hsw
        rw [if_pos (by scalar_tac)]
        step as ⟨ix, hix, hixb⟩
        have hix' : ix.val = it.start.val ^^^ 1 := by rw [hix]; simp
        have hidx : hw.val + ix.val = (hw.val + it.start.val) ^^^ 1 := by
          rw [hix']; exact add_xor_one _ _ hev'
        have hjx512 : (hw.val + it.start.val) ^^^ 1 < 512 :=
          Nat.xor_lt_two_pow (n := 9) (by norm_num; omega) (by norm_num)
        step as ⟨jx, hjx⟩
        have hjx' : jx.val = (hw.val + it.start.val) ^^^ 1 := by rw [hjx, hidx]
        step as ⟨alt, halt, halt1, halt2⟩
        step as ⟨m1, hm1, hm1a, hm1b⟩
        step as ⟨p1, hp1⟩
        step as ⟨x1, hx1⟩
        step as ⟨m2, hm2, hm2a, hm2b⟩
        step as ⟨p2, hp2⟩
        step as ⟨y1, hy1⟩
        have ex : twVal x1 = Spec.Fixed.word (Spec.Fixed.mul re.val alt.val - im.val) := by
          rw [hx1, hp1, hm1, ← im_post, pk_sub_eq]
        have ey : twVal y1 = Spec.Fixed.word (Spec.Fixed.mul im.val alt.val + re.val) := by
          rw [hy1, hp2, hm2, ← re_post, pk_add_eq]
        step*
        rw [s_post, s1_post]
        apply finish
        · unfold Spec.Fixed.correctSlot
          simp only [show 4 * hw.val / 4 = hw.val by omega]
          rw [if_pos hsw]
          rw [tw2_post, i4_post, i3_post, ex, halt, hjx', hre, him, v_post]
        · unfold Spec.Fixed.correctSlot
          simp only [show 4 * hw.val / 4 = hw.val by omega]
          rw [if_pos hsw]
          rw [tw3_post, i6_post, i5_post, ey, halt, hjx', hre, him, v_post]
      · rw [if_neg (by scalar_tac)]
        step as ⟨m1, hm1, hm1a, hm1b⟩
        step as ⟨p1, hp1⟩
        step as ⟨x1, hx1⟩
        step as ⟨m2, hm2, hm2a, hm2b⟩
        step as ⟨p2, hp2⟩
        step as ⟨y1, hy1⟩
        have ex : twVal x1 = Spec.Fixed.word (Spec.Fixed.mul im.val slope.val + re.val) := by
          rw [hx1, hp1, hm1, ← re_post, pk_add_eq]
        have ey : twVal y1 = Spec.Fixed.word (im.val - Spec.Fixed.mul re.val slope.val) := by
          rw [hy1, hp2, hm2, ← im_post, sub_pk_eq]
        step*
        have hns : ¬ swapped S (hw.val + it.start.val) := by
          rw [Spec.Walk.swapped, hsl]; exact fun hh => hh.elim c1 c2
        rw [s_post, s1_post]
        apply finish
        · unfold Spec.Fixed.correctSlot
          simp only [show 4 * hw.val / 4 = hw.val by omega]
          rw [if_neg hns]
          rw [tw2_post, i4_post, i3_post, ex, slope_post, j_post, hre, him, v_post]
        · unfold Spec.Fixed.correctSlot
          simp only [show 4 * hw.val / 4 = hw.val by omega]
          rw [if_neg hns]
          rw [tw3_post, i6_post, i5_post, ey, slope_post, j_post, hre, him, v_post]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, it1⟩ ⟨ho, _⟩
    subst ho
    refine (WP.spec_ok _).2 ?_
    exact ⟨⟨he, hs, hl1, hl2, hdone⟩, by omega⟩

end CorrectLoop

set_option maxHeartbeats 4000000 in
/-- **`correct_body`** (`fixed.rs`): `a` holds the sampled right child (`2 h` words, real parts
first), `gamma` the `h` stored multiplier cells of node `(d, p)` (8 bytes each; the hypothesis
`hgamma` says that they decode to `nodeWord t d p`); `dst` (`2 h` words) receives the correction
`Spec.Fixed.correct S t (4 h) d p (twAt a)`. Per slot, `|slope| > 1` takes the alternative axis
with the partner slope `slope_word(h + (i ^ 1))`, which is slope `j ^ 1` (`j = h + i`) because `h`
is even whenever this axis occurs (`hpar`, `SlopeTable.one`). -/
theorem correct_body_triple {S : Tables} (W : WordOps) (Wd : WideOps) (Sl : SlopeTable S) (B : ByteReads)
    (dst a : Slice signing.fixed.TreeWord) (gamma : Slice Std.U8)
    (t : Storage.ExpandedKey) (d p hw : ℕ) (hh : hw ≤ 256) (hpar : hw = 1 ∨ hw % 2 = 0)
    (ha : a.length = 2 * hw) (hdst : dst.length = 2 * hw) (hgl : 8 * hw ≤ gamma.length)
    (hgamma : ∀ i < hw, Spec.Storage.nodeOnline true
        (Spec.Storage.readNode true (Spec.Storage.segment (bytesOf gamma.val) (8 * i) 8)) =
          nodeWord t d p i) :
    signing.fixed.correct_body dst a gamma ⦃ dst' => dst'.length = 2 * hw ∧
      ∀ i < 2 * hw, twAt dst' i = Spec.Fixed.correct S t (4 * hw) d p (twAt a) i ⦄ := by
  have hGam : ∀ i : Std.Usize, i.val < hw → signing.fixed.gamma_word gamma i ⦃ v =>
      v.val = nodeWord t d p i.val ∧ -2 ^ 95 ≤ v.val ∧ v.val < 2 ^ 95 ⦄ := by
    intro i hi
    have hle : 8 * (i.val + 1) ≤ gamma.length := le_trans (Nat.mul_le_mul_left _ (by omega)) hgl
    obtain ⟨r, hr, hv⟩ := B.gamma gamma i hle
    rw [hr, WP.spec_ok, ← hgamma _ hi, ← hv]
    refine ⟨rfl, ?_⟩
    rw [hv]; exact nodeOnline_readNode_inWord _ _ (segment_bytes_lt _ _ _)
  unfold signing.fixed.correct_body
  step*
  all_goals try (apply (UScalar.eq_equiv _ _).2
                 simp only [Slice.len_val, a_re_post1, d_re_post, d_re_post1, h_post, ha, hdst]
                 omega)
  have hhv : h.val = hw := by rw [h_post, Slice.len_val, ha]; omega
  unfold signing.fixed.correct_body_loop
  apply WP.spec_bind (loop.spec_decr_nat (fun q => q.1.end.val - q.1.start.val)
    (fun q => CorrectLoop.Inv S t d p (twAt a) h.val q.1 q.2.1 q.2.2)
    (fun q => CorrectLoop.Inv S t d p (twAt a) h.val { start := h, «end» := h } q.1 q.2) _
    _ ?_ ?_)
  · rintro ⟨r1, r2⟩ hr
    obtain ⟨-, -, hl1, hl2, hdone⟩ := hr
    dsimp only at hl1 hl2 hdone
    obtain ⟨hbv, hbl⟩ := d_re_post4 r1 r2 hl1 (by rw [hl2, hdst]; omega)
    refine (WP.spec_ok _).2 ⟨by rw [hbl, hdst], fun i hi => ?_⟩
    rw [twAt_append _ r1 r2 hbv, hl1]
    unfold Spec.Fixed.correct
    simp only [show 4 * hw / 4 = h.val by omega]
    rw [show 4 * hw = 4 * h.val by omega]
    by_cases hih : i < h.val
    · rw [if_pos hih, if_pos hih]; exact (hdone i hih).1
    · rw [if_neg hih, if_neg hih]
      exact (hdone (i - h.val) (by first | omega | (dsimp only; omega) | (simp; omega))).2
  · rintro ⟨it, dr, di⟩ hI
    apply WP.spec_mono (CorrectLoop.body W Wd Sl t d p (twAt a) gamma h (by omega) (by rw [hhv]; exact hpar)
      a_re a_im (by rw [a_re_post]) (by rw [a_re_post1, ha]; omega)
      (fun i hi => twAt_take a_re a _ a_re_post2 i hi) (fun i _ => twAt_drop a_im a _ a_re_post3 i)
      (fun i hi => hGam i (by omega)) it dr di hI)
    rintro (⟨it', dr', di'⟩ | ⟨dr', di'⟩) hr
    · exact hr
    · obtain ⟨⟨he, -, hl1, hl2, hdone⟩, hst⟩ := hr
      exact ⟨rfl, le_refl _, hl1, hl2, fun i hi => hdone i (by dsimp only at hi; omega)⟩
  · exact ⟨rfl, by simp, by rw [d_re_post], by rw [d_re_post1, hdst]; omega,
      fun i hi => absurd hi (by simp)⟩

/-- `correct_body` in the `∃ … = ok …` form. -/
theorem correct_body_spec {S : Tables} (W : WordOps) (Wd : WideOps) (Sl : SlopeTable S) (B : ByteReads)
    (dst a : Slice signing.fixed.TreeWord) (gamma : Slice Std.U8)
    (t : Storage.ExpandedKey) (d p h : ℕ) (hh : h ≤ 256) (hpar : h = 1 ∨ h % 2 = 0)
    (ha : a.length = 2 * h) (hdst : dst.length = 2 * h) (hgl : 8 * h ≤ gamma.length)
    (hgamma : ∀ i < h, Spec.Storage.nodeOnline true
        (Spec.Storage.readNode true (Spec.Storage.segment (bytesOf gamma.val) (8 * i) 8)) =
          nodeWord t d p i) :
    ∃ dst', signing.fixed.correct_body dst a gamma = ok dst' ∧ dst'.length = 2 * h ∧
      ∀ i < 2 * h, twAt dst' i = Spec.Fixed.correct S t (4 * h) d p (twAt a) i :=
  exists_of_triple (correct_body_triple W Wd Sl B dst a gamma t d p h hh hpar ha hdst hgl hgamma)

/-- **`correct`** (`fixed.rs`): the non-inlined call of `correct_body`. -/
theorem correct_spec {S : Tables} (W : WordOps) (Wd : WideOps) (Sl : SlopeTable S) (B : ByteReads)
    (dst a : Slice signing.fixed.TreeWord) (gamma : Slice Std.U8)
    (t : Storage.ExpandedKey) (d p h : ℕ) (hh : h ≤ 256) (hpar : h = 1 ∨ h % 2 = 0)
    (ha : a.length = 2 * h) (hdst : dst.length = 2 * h) (hgl : 8 * h ≤ gamma.length)
    (hgamma : ∀ i < h, Spec.Storage.nodeOnline true
        (Spec.Storage.readNode true (Spec.Storage.segment (bytesOf gamma.val) (8 * i) 8)) =
          nodeWord t d p i) :
    ∃ dst', signing.fixed.correct dst a gamma = ok dst' ∧ dst'.length = 2 * h ∧
      ∀ i < 2 * h, twAt dst' i = Spec.Fixed.correct S t (4 * h) d p (twAt a) i := by
  unfold signing.fixed.correct
  exact correct_body_spec W Wd Sl B dst a gamma t d p h hh hpar ha hdst hgl hgamma

end FalconQ64.Refine.FixedBuffers
