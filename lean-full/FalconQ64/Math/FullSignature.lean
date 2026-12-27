/-
Read the bytes specified in Appendix F.2, least significant bit first.
The decoder is a mathematical consumer of the output. Its round trip is
proved from the published encoding, including unary digits and padding.
-/
import FalconQ64.Math.FullAcceptedStream

set_option autoImplicit false

namespace FalconQ64.Math.FullSignature

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Spec.KeyDomain (logn Poly)
open FalconQ64.Spec.DirectSigner (saltLen)
open FalconQ64.Math.Output.Aux (bv bv_div bv_mod bv_range_testBit packBits_eq flatMap_len)
open FalconQ64.Math.FullIdeal (Xof Encodes recover)
open FalconQ64.Math.FullAccepted (Valid)

variable {n : ℕ}

def bit (b i : ℕ) : Bool := decide (b / 2 ^ i % 2 = 1)

def unpack (xs : List ℕ) : List Bool :=
  (List.range (8 * xs.length)).map fun i => bit (xs.getD (i / 8) 0) (i % 8)

private theorem first_bit (B : List Bool) : bit (bv B) 0 = B.getD 0 false := by
  cases B with
  | nil => rfl
  | cons b bs =>
    cases b <;> simp [bit, bv, Nat.add_mul_mod_self_left]

theorem bit_value (B : List Bool) (i : ℕ) : bit (bv B) i = B.getD i false := by
  have e := first_bit (B.drop i)
  rw [← bv_div] at e
  simpa [bit, List.getD_eq_getElem?_getD] using e

theorem unpack_pack (B : List Bool) (L : ℕ) (hlen : B.length ≤ 8 * L) :
    unpack (packBits B L) = B ++ List.replicate (8 * L - B.length) false := by
  rw [unpack, packBits_eq]
  simp only [List.length_map, List.length_range]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_append, List.length_replicate]
    omega
  intro i hi hj
  simp only [List.length_map, List.length_range] at hi
  have hk : i / 8 < L := by omega
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using hk), Option.getD_some, List.getElem_map,
    List.getElem_range, bv_div, bv_mod, bit_value]
  have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hr, List.getElem?_drop,
    show 8 * (i / 8) + i % 8 = i by omega]
  by_cases h : i < B.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some, List.getElem_append_left h]
  · rw [List.getElem?_eq_none (by omega), List.getElem_append_right (by omega),
      List.getElem_replicate]
    rfl

def unary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | true :: bs => some (0, bs)
  | false :: bs => (unary bs).map fun p => (p.1 + 1, p.2)

theorem unary_read (q : ℕ) (tail : List Bool) :
    unary (List.replicate q false ++ true :: tail) = some (q, tail) := by
  induction q with
  | zero => rfl
  | succ q ih => simp [List.replicate_succ, unary, ih]

def coefficient : List Bool → Option (ℤ × List Bool)
  | [] => none
  | sign :: bs => do
    if bs.length < 7 then none else
    let (q, rest) ← unary (bs.drop 7)
    let mag := bv (bs.take 7) + 128 * q
    if sign && mag == 0 then none else
    some (if sign then -(mag : ℤ) else (mag : ℤ), rest)

theorem coefficient_read (x : ℤ) (tail : List Bool) :
    coefficient (coeffBits x ++ tail) = some (x, tail) := by
  let lo := (List.range 7).map x.natAbs.testBit
  let high := List.replicate (x.natAbs / 128) false ++ true :: tail
  have hl : lo.length = 7 := by simp [lo]
  have ht : coeffBits x ++ tail = decide (x < 0) :: (lo ++ high) := by
    simp [coeffBits, lo, high]
  have hm : bv lo + 128 * (x.natAbs / 128) = x.natAbs := by
    rw [show bv lo = x.natAbs % 2^7 from bv_range_testBit _ 7]
    omega
  rw [ht, coefficient, ite_eq_right (by rw [List.length_append, hl]; omega),
    List.drop_left' hl, List.take_left' hl]
  rw [show unary high = some (x.natAbs / 128, tail) from unary_read _ _]
  change (if decide (x < 0) && (bv lo + 128 * (x.natAbs / 128) == 0) then none else
    some (if decide (x < 0) then -((bv lo + 128 * (x.natAbs / 128) : ℕ) : ℤ)
      else ((bv lo + 128 * (x.natAbs / 128) : ℕ) : ℤ), tail)) = _
  rw [hm]
  by_cases hx : x < 0
  · have hz : x.natAbs ≠ 0 := by omega
    simp [hx, hz, abs_of_neg hx]
  · simp [hx, abs_of_nonneg (not_lt.mp hx)]

def vector : ℕ → List Bool → Option (List ℤ × List Bool)
  | 0, bs => some ([], bs)
  | n+1, bs => do
    let (x, rest) ← coefficient bs
    let (xs, pad) ← vector n rest
    some (x :: xs, pad)

theorem vector_read (v : List ℤ) (rest : List Bool) :
    vector v.length (v.flatMap coeffBits ++ rest) = some (v, rest) := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_cons, List.append_assoc, vector, coefficient_read]
    change (do
      let (ys, pad) ← vector xs.length (xs.flatMap coeffBits ++ rest)
      some (x :: ys, pad)) = _
    rw [ih]
    rfl

/-- The two length and header checks are public. Any nonzero padding or
failure to decode a coefficient causes rejection. -/
def decode (n : ℕ) (sig : List ℕ) : Option (List ℤ) := do
  if sig.length != sigLength (Storage.degreeOf (logn n)) ||
      sig.head? != some (sigHeader (logn n)) then none else
  let (v, pad) ← vector n (unpack (sig.drop (1 + saltLen)))
  if pad.all (· == false) then some v else none

theorem fits (deg : Degree) (a v : List ℤ) (hg : paperGates deg a v = true) :
    (v.flatMap coeffBits).length ≤ 8 * encCapacity deg := by
  simp only [paperGates, Bool.and_eq_true, decide_eq_true_eq] at hg
  rw [flatMap_len]
  change Output.encBits v ≤ _
  rw [Output.encBits_eq, hg.1.1.1.2]
  have h : 9 * degreeN deg + (Kn deg - 1) = 8 * encCapacity deg := by cases deg <;> rfl
  omega

theorem decode_roundtrip (r : List ℕ) (hr : r.length = saltLen) (a : List ℤ) (s₂ : Poly n)
    (hg : paperGates (Storage.degreeOf (logn n)) a (List.ofFn s₂) = true) :
    decode n (sigHeader (logn n) :: r ++
      encodePaper (List.ofFn s₂) (encCapacity (Storage.degreeOf (logn n)))) =
        some (List.ofFn s₂) := by
  let deg := Storage.degreeOf (logn n)
  let bs := (List.ofFn s₂).flatMap coeffBits
  let body := packBits bs (encCapacity deg)
  let tag := sigHeader (logn n)
  have hl : body.length = encCapacity deg := by simp [body, packBits]
  have he : (tag :: r ++ body).length = sigLength deg := by
    rw [List.length_append, List.length_cons, hl, hr]
    cases deg <;> rfl
  have hd : (tag :: r ++ body).drop (1 + saltLen) = body := by
    exact List.drop_left' (by rw [List.length_cons, hr]; rfl)
  let pad := List.replicate (8 * encCapacity deg - bs.length) false
  have hv : vector n (unpack body) = some (List.ofFn s₂, pad) := by
    rw [show unpack body = bs ++ pad from unpack_pack _ _ (fits deg a _ hg)]
    have ht := vector_read (List.ofFn s₂) pad
    rw [List.length_ofFn] at ht
    exact ht
  change decode n (tag :: r ++ body) = _
  have h₀ : (tag :: r ++ body).head? = some (sigHeader (logn n)) := rfl
  have h₁ : (tag :: r ++ body).length = sigLength (Storage.degreeOf (logn n)) := he
  have hp : pad.all (· == false) = true := by
    rw [List.all_eq_true]
    intro b hb
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hb
    rfl
  have header : ((tag :: r ++ body).length != sigLength (Storage.degreeOf (logn n)) ||
      (tag :: r ++ body).head? != some (sigHeader (logn n))) = false := by
    rw [h₁, h₀]
    simp
  simp only [decode, header, Bool.false_eq_true, ite_false, hd, hv]
  change (if pad.all (· == false) then some (List.ofFn s₂) else none) = _
  rw [ite_eq_left hp]

/-- The decoded coefficient vector is unique. The verifier can recover
the salt, hash target and first component without seeing the walk. -/
theorem public_reads {X : Xof} {h : Fin n → ZMod 12289} {M sig : List ℕ}
    (hv : Valid h X M sig) :
    let r := (sig.drop 1).take saltLen
    ∃ c : Fin n → Fin 12289,
      SignLoop.hashToPointUnbounded n (X (r ++ M)) = some (QueryRetry.Decoder.ofTarget c) ∧
      ∃! s₂ : Poly n, decode n sig = some (List.ofFn s₂) ∧
        paperGates (Storage.degreeOf (logn n)) (List.ofFn (recover h c s₂)) (List.ofFn s₂) = true := by
  intro r
  obtain ⟨_, _, hr, c, hx, s₂, hg, he⟩ := hv
  have hd : decode n sig = some (List.ofFn s₂) :=
    (congrArg (decode n) he).trans (decode_roundtrip r hr _ s₂ hg)
  refine ⟨c, hx, s₂, ⟨hd, hg⟩, ?_⟩
  rintro v ⟨hd', _⟩
  exact List.ofFn_injective (Option.some.inj (hd'.symm.trans hd))

end FalconQ64.Math.FullSignature
