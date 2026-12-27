/-
Distributional statements about the independent80 extraction, derived from
the pointwise Rust refinements and the uniform-block theorem. A block is
decoded once. Its 32 calls to draw_pair may use parameters depending on every
previous pair of outputs. The byte input is the sole source of randomness.
-/
import FalconQ64.Refine.IndependentGroup
import FalconQ64.Math.IndependentBlockDist

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentLaw

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec (Degree)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.DirectGroup (Policy scaledSquareOf scaleOf)
open FalconQ64.Refine.IndependentGroup

/-- Realize an abstract block as the input array of the extracted decoder. -/
def byteArray (b : Block640) : Std.Array Std.U8 640#usize :=
  Std.Array.make 640#usize
    (List.ofFn fun i : Fin 640 => Std.U8.ofNatCore (b i).val (b i).isLt)
    (by rw [List.length_ofFn]; rfl)

theorem ofArray_byteArray (b : Block640) : Block640.ofArray (byteArray b) = b := by
  funext i
  apply Fin.ext
  change ((byteArray b).val.map (·.val)).getD i.val 0 % 256 = (b i).val
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [byteArray, Std.Array.make_val, List.getElem_map, List.getElem_ofFn,
    Std.U8.ofNatCore_val_eq, Nat.mod_eq_of_lt (b i).isLt]

/-- Every valid input array is represented by a block. -/
theorem byteArray_ofArray (a : Std.Array Std.U8 640#usize) :
    byteArray (Block640.ofArray a) = a := by
  apply Std.Array.ext
  rw [byteArray, Std.Array.make_val]
  apply List.ext_getElem
  · rw [List.length_ofFn]
    simp
  · intro i h1 h2
    rw [List.getElem_ofFn]
    apply UScalar.eq_of_val_eq
    rw [Std.U8.ofNatCore_val_eq]
    have hi : i < 640 := by simpa using h2
    simpa only [Block640.byte, hi, _root_.dite_true] using ofArray_byte a i hi

def byteEquiv : Block640 ≃ Std.Array Std.U8 640#usize where
  toFun := byteArray
  invFun := Block640.ofArray
  left_inv := ofArray_byteArray
  right_inv := byteArray_ofArray

open scoped ENNReal in
/-- The concrete input law gives each Rust byte array mass 2^(-5120). -/
theorem byteArray_uniform (a : Std.Array Std.U8 640#usize) :
    uniformBlock.map byteArray a = ((2 : ℝ≥0∞) ^ 5120)⁻¹ := by
  have hcard : Fintype.card Block640 = 2 ^ 5120 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  rw [PMF.map_apply, tsum_eq_single (Block640.ofArray a)]
  · rw [byteArray_ofArray]
    simp only [ite_true, uniformBlock, FalconQ64.Math.DirectBlockDist.uniformPMF_apply,
      hcard, Nat.cast_pow, Nat.cast_ofNat]
  · intro b hb
    have hne : a ≠ byteArray b := fun h => hb (by rw [h, ofArray_byteArray])
    simp [hne]

def logn : Degree → Std.Usize
  | .n512 => 9#usize
  | .n1024 => 10#usize

theorem logn_spec (deg : Degree) :
    ((logn deg).val = 9 ∨ (logn deg).val = 10) ∧
    FalconQ64.Spec.Storage.degreeOf (logn deg).val = deg := by
  cases deg <;> simp [logn, FalconQ64.Spec.Storage.degreeOf]

abbrev Centers := Std.Array Std.U64 2#usize
abbrev Cells := Std.Array Std.U32 64#usize
abbrev Outputs := Std.Array Std.I32 2#usize

def center (cs : Centers) (j : ℕ) : ℕ := (cs.val.getD j 0#u64).val
def signedPair (r : Outputs) : ℤ × ℤ :=
  ((r.val.getD 0 0#i32).val, (r.val.getD 1 0#i32).val)

/-- The concrete pair experiment first decodes cells from the same block.
All Aeneas failure and divergence outcomes remain observable. -/
def decodedPair (deg : Degree) (w : Std.U64) (cs : Centers) (slot : Std.Usize)
    (init : Cells) (b : Block640) : Result (ℤ × ℤ) := do
  let cells ← direct_group.decode_block (byteArray b) (logn deg) init
  let out ← direct_group.draw_pair w cs slot (byteArray b) cells
  ok (signedPair out)

theorem decodedPair_eq (deg : Degree) (w : Std.U64) (cs : Centers) (slot : Std.Usize)
    (init : Cells) (b : Block640) :
    decodedPair deg w cs slot init b =
      ok (pair deg w.val (center cs 0) (center cs 1) slot.val b) := by
  obtain ⟨cells, hdecode, hc⟩ := decode_block_spec_holds (byteArray b) (logn deg) init (logn_spec deg).1
  rw [(logn_spec deg).2] at hc
  obtain ⟨out, hdraw, h0, h1⟩ := draw_pair_spec_holds deg w cs slot (byteArray b) cells hc
  rw [ofArray_byteArray] at h0 h1
  unfold decodedPair
  rw [hdecode, bind_ok, hdraw, bind_ok]
  exact congrArg ok (Prod.ext h0 h1)

def decodedPosition (deg : Degree) (w : Std.U64) (cs : Centers) (slot : Std.Usize)
    (j : Fin 2) (init : Cells) (b : Block640) : Result ℤ := do
  let z ← decodedPair deg w cs slot init b
  ok (if j.val = 0 then z.1 else z.2)

/-- Each extracted component uses the two header bytes and the eight low
bytes of exactly the same position. The array of cells is initialized arbitrarily. -/
theorem decodedPosition_eq (deg : Degree) (w : Std.U64) (cs : Centers) (slot : Std.Usize)
    (j : Fin 2) (init : Cells) (b : Block640) :
    let i := 2 * (slot.val % 32) + j.val
    decodedPosition deg w cs slot j init b =
      ok (oneCore deg (center cs j.val) (prefixOf b i) (scaledSquareOf w.val)
        (scaleOf w.val) (lowWord b i)) := by
  unfold decodedPosition
  rw [decodedPair_eq, bind_ok]
  fin_cases j <;> rfl

/-- Noninterference for decoded outputs. The two blocks and the initial
descriptor arrays may differ arbitrarily outside the ten bytes of this draw. -/
theorem other_bytes_irrelevant (deg : Degree) (w : Std.U64) (cs : Centers)
    (slot : Std.Usize) (j : Fin 2) (init₁ init₂ : Cells) (x y : Block640)
    (hp : ∀ k < 2, x.byte (2 * (2 * (slot.val % 32) + j.val) + k) =
                       y.byte (2 * (2 * (slot.val % 32) + j.val) + k))
    (hl : ∀ k < 8, x.byte (prefixBytes + 8 * (2 * (slot.val % 32) + j.val) + k) =
                       y.byte (prefixBytes + 8 * (2 * (slot.val % 32) + j.val) + k)) :
    decodedPosition deg w cs slot j init₁ x = decodedPosition deg w cs slot j init₂ y := by
  have h : prefixOf x (2 * (slot.val % 32) + j.val) =
           prefixOf y (2 * (slot.val % 32) + j.val) := by
    unfold prefixOf Block640.le
    congr 1
    exact List.map_congr_left fun _ hk => hp _ (List.mem_range.mp hk)
  rw [decodedPosition_eq, decodedPosition_eq, h, lowWord_congr hl]

/-- Under a uniform block the decoded Rust pair has the product of two
independent one-step laws, with all mass on successful outcomes. -/
theorem decodedPair_dist (deg : Degree) (w : Std.U64) (cs : Centers)
    (slot : Std.Usize) (init : Cells) :
    uniformBlock.map (decodedPair deg w cs slot init) =
      ((K deg (w.val, center cs 0)).bind fun z =>
        (K deg (w.val, center cs 1)).map (Prod.mk z)).map Result.ok := by
  rw [← FalconQ64.Math.IndependentBlockDist.uniform_pair_dist_holds deg w.val
        (center cs 0) (center cs 1) (slot.val % 32) (Nat.mod_lt _ (by norm_num)),
      PMF.map_comp]
  apply congrArg (fun f => uniformBlock.map f)
  funext b
  rw [decodedPair_eq]
  simp only [Function.comp_apply, pair, Nat.mod_mod]

/-- Totality is proved before observing an integer, so a failed or diverging
extraction cannot silently acquire an integer default. -/
theorem decodedPosition_ok (deg : Degree) (w : Std.U64) (cs : Centers)
    (slot : Std.Usize) (j : Fin 2) (init : Cells) (b : Block640) :
    ∃ z, decodedPosition deg w cs slot j init b = ok z :=
  ⟨_, decodedPosition_eq deg w cs slot j init b⟩

/-- The unique returned integer of the extracted call at the chosen position. -/
noncomputable def returnedValue (deg : Degree) (w : Std.U64) (cs : Centers)
    (slot : Std.Usize) (j : Fin 2) (init : Cells) (b : Block640) : ℤ :=
  (decodedPosition_ok deg w cs slot j init b).choose

theorem returnedValue_spec (deg : Degree) (w : Std.U64) (cs : Centers)
    (slot : Std.Usize) (j : Fin 2) (init : Cells) (b : Block640) :
    decodedPosition deg w cs slot j init b = ok (returnedValue deg w cs slot j init b) :=
  (decodedPosition_ok deg w cs slot j init b).choose_spec

/-- Every position of an independently sampled Rust block has the one-step
law used in Proposition 2. All other header and low bytes are marginalized. -/
theorem returnedValue_dist (deg : Degree) (w : Std.U64) (cs : Centers)
    (slot : Std.Usize) (j : Fin 2) (init : Cells) :
    uniformBlock.map (returnedValue deg w cs slot j init) =
      K deg (w.val, center cs j.val) := by
  let i : Fin 64 := ⟨2 * (slot.val % 32) + j.val, by omega⟩
  let k : Fin 64 := if i = 0 then 1 else 0
  have hne : i ≠ k := by
    by_cases h : i = 0 <;> simp [k, h]
  let observe (b : Block640) := (decodeBlock b i, decodeBlock b k)
  have hpos : returnedValue deg w cs slot j init =
      drawInput deg (w.val, center cs j.val) ∘ (Prod.fst ∘ observe) := by
    funext b
    exact Result.ok_injective ((returnedValue_spec deg w cs slot j init b).symm.trans
      (decodedPosition_eq deg w cs slot j init b))
  have hpair : uniformBlock.map observe = FalconQ64.Spec.DirectGroup.uniformPMF (Input80 × Input80) :=
    FalconQ64.Math.IndependentBlockDist.decode_two i k hne
  rw [hpos, ← PMF.map_comp, ← PMF.map_comp, hpair, FalconQ64.Math.DirectBlockDist.uniformPMF_map_fst]
  rfl

theorem decodedPosition_dist (deg : Degree) (w : Std.U64) (cs : Centers)
    (slot : Std.Usize) (j : Fin 2) (init : Cells) :
    uniformBlock.map (decodedPosition deg w cs slot j init) =
      (K deg (w.val, center cs j.val)).map Result.ok := by
  rw [← returnedValue_dist deg w cs slot j init, PMF.map_comp]
  apply congrArg (fun f => uniformBlock.map f)
  exact funext (returnedValue_spec deg w cs slot j init)

/-- The input here is the actual fixed-length array type from Aeneas. -/
def rustPair (deg : Degree) (w : Std.U64) (cs : Centers) (slot : Std.Usize)
    (init : Cells) (a : Std.Array Std.U8 640#usize) : Result (ℤ × ℤ) := do
  let cells ← direct_group.decode_block a (logn deg) init
  let out ← direct_group.draw_pair w cs slot a cells
  ok (signedPair out)

theorem rustPair_eq (deg : Degree) (w : Std.U64) (cs : Centers) (slot : Std.Usize)
    (init : Cells) (a : Std.Array Std.U8 640#usize) :
    rustPair deg w cs slot init a =
      ok (pair deg w.val (center cs 0) (center cs 1) slot.val (Block640.ofArray a)) := by
  have h := decodedPair_eq deg w cs slot init (Block640.ofArray a)
  unfold decodedPair at h
  rw [byteArray_ofArray] at h
  exact h

theorem rustPair_dist (deg : Degree) (w : Std.U64) (cs : Centers)
    (slot : Std.Usize) (init : Cells) :
    (uniformBlock.map byteArray).map (rustPair deg w cs slot init) =
      ((K deg (w.val, center cs 0)).bind fun z =>
        (K deg (w.val, center cs 1)).map (Prod.mk z)).map Result.ok := by
  rw [PMF.map_comp]
  exact decodedPair_dist deg w cs slot init

/-! ### An adaptive block of 32 calls -/

abbrev WordPolicy := List ℤ → Std.U64 × Centers

def policy (π : WordPolicy) : Policy := fun pre =>
  let words := π pre
  ⟨words.1.val, center words.2 0, center words.2 1⟩

/-- Slot index passed to the Rust function in an unrolled block. -/
def slotWord (t : ℕ) : Std.Usize :=
  Std.Usize.ofNatCore (t % 32) (by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega)

theorem slotWord_val (t : ℕ) (ht : t < 32) : (slotWord t).val = t := by
  rw [slotWord, Std.Usize.ofNatCore_val_eq, Nat.mod_eq_of_lt ht]

def extractedSteps (π : WordPolicy) (b : Block640) (cells : Cells) : ℕ → Result (List ℤ)
  | 0 => ok []
  | t + 1 => do
    let pre ← extractedSteps π b cells t
    let words := π pre
    let z ← direct_group.draw_pair words.1 words.2 (slotWord t) (byteArray b) cells
    ok (pre ++ [(signedPair z).1, (signedPair z).2])

theorem extractedSteps_eq (deg : Degree) (π : WordPolicy) (b : Block640) (cells : Cells)
    (hc : FalconQ64.Spec.IndependentSigner.CellsDecoded deg (byteArray b) cells) :
    ∀ t, t ≤ 32 → extractedSteps π b cells t = ok (runSteps deg (policy π) b t)
  | 0, _ => rfl
  | t+1, ht => by
    let words := π (runSteps deg (policy π) b t)
    obtain ⟨z, hz, h0, h1⟩ :=
      draw_pair_spec_holds deg words.1 words.2 (slotWord t) (byteArray b) cells hc
    rw [ofArray_byteArray, slotWord_val _ (by omega)] at h0 h1
    rw [extractedSteps, extractedSteps_eq deg π b cells hc t (by omega), bind_ok]
    dsimp only
    rw [hz, bind_ok, runSteps]
    dsimp only [policy, center, signedPair]
    rw [h0, h1]

def extractedBlock (deg : Degree) (π : WordPolicy) (init : Cells)
    (b : Block640) : Result (List ℤ) := do
  let cells ← direct_group.decode_block (byteArray b) (logn deg) init
  extractedSteps π b cells 32

theorem extractedBlock_eq (deg : Degree) (π : WordPolicy) (init : Cells) (b : Block640) :
    extractedBlock deg π init b = ok (runBlock deg (policy π) b) := by
  obtain ⟨cells, hdecode, hc⟩ := decode_block_spec_holds (byteArray b) (logn deg) init (logn_spec deg).1
  rw [(logn_spec deg).2] at hc
  rw [extractedBlock, hdecode, bind_ok]
  exact extractedSteps_eq deg π b cells hc 32 (by norm_num)

/-- A single decode followed by all 32 sequential pair calls has exactly
the adaptive law of 64 independent inputs. No counter or conditional
independence hypothesis is needed for the low words. -/
theorem extractedBlock_dist (deg : Degree) (π : WordPolicy) (init : Cells) :
    uniformBlock.map (extractedBlock deg π init) =
      (blockDist deg (policy π)).map Result.ok := by
  rw [← FalconQ64.Math.IndependentBlockDist.uniform_block_dist_holds deg (policy π),
      PMF.map_comp]
  apply congrArg (fun f => uniformBlock.map f)
  funext b
  exact extractedBlock_eq deg π init b

end FalconQ64.Refine.IndependentLaw
