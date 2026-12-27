/-
Execute one complete shared block through the extracted decoder and pair function.
The policy chooses the next two centres and common width from the emitted history.
The loop here specifies the schedule of those calls, with a separate proof for the
actual Rust tree traversal in DirectWalkInst.
-/
import FalconQ64.Refine.DirectGroup

set_option autoImplicit false

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.DirectGroupBlock

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.DirectSigner (CellsDecoded)
open FalconQ64.Refine.DirectGroup

/-- Exactly the input-width conditions for converting the policy to Rust words.
No Gaussian or independence hypothesis enters this deterministic statement. -/
def WordInputs (π : Policy) : Prop :=
  ∀ xs, (π xs).isigma < 2 ^ 64 ∧ (π xs).c0 < 2 ^ 64 ∧ (π xs).c1 < 2 ^ 64

def word (x : ℕ) : Std.U64 := ⟨BitVec.ofNat _ x⟩

theorem word_val (x : ℕ) (hx : x < 2 ^ 64) : (word x).val = x := by
  show (BitVec.ofNat UScalarTy.U64.numBits x).toNat = x
  rw [BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hx]

def slotIndex (i : ℕ) : Std.Usize := ⟨BitVec.ofNat _ i⟩

theorem slotIndex_val (i : ℕ) (hi : i < 64) : (slotIndex i).val = i := by
  show (BitVec.ofNat UScalarTy.Usize.numBits i).toNat = i
  rw [BitVec.toNat_ofNat, UScalarTy.Usize_numBits_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

def params (p : PairInput) : Std.Array Std.U64 2#usize :=
  Array.make 2#usize [word p.c0, word p.c1] (by rfl)

def bytes (b : Block376) : Std.Array Std.U8 376#usize :=
  Array.make 376#usize (List.ofFn fun i : Fin 376 =>
    UScalar.ofNatCore (ty := .U8) (b i).val (b i).isLt) (by rw [List.length_ofFn]; rfl)

theorem bytes_view (b : Block376) : Block376.ofArray (bytes b) = b := by
  funext i
  apply Fin.ext
  change ((bytes b).val.map (·.val)).getD i.val 0 % 256 = (b i).val
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  simp only [bytes, Array.make_val, List.getElem_ofFn, UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt (b i).isLt

def logn : Degree → Std.Usize
  | .n512 => 9#usize
  | .n1024 => 10#usize

theorem degree_of_logn (d : Degree) : Storage.degreeOf (logn d).val = d := by
  cases d <;> simp [Storage.degreeOf, logn]

/-- All state used by the next call comes from the previous machine output. -/
noncomputable def runPairs (π : Policy) (buf : Std.Array Std.U8 376#usize)
    (cells : Std.Array Std.U32 128#usize) : ℕ → Result (List ℤ × Std.U32)
  | 0 => ok ([], 0#u32)
  | t + 1 => do
    let prev ← runPairs π buf cells t
    let p := π prev.1
    let next ← direct_group.draw_pair (word p.isigma) (params p) (slotIndex t) buf cells prev.2
    ok (prev.1 ++ [(next.1.val.getD 0 0#i32).val, (next.1.val.getD 1 0#i32).val], next.2)

/-- At most two boundary prefixes occur in one pair. -/
theorem pair_used (deg : Degree) (p : PairInput) (t : ℕ) (b : Block376) (u : ℕ) :
    (pair deg p.isigma p.c0 p.c1 t b u).2 ≤ u + 2 := by
  have h := (one_used deg p.c0 (prefixOf b (2 * (t % 64)))
    (scaledSquareOf p.isigma) (scaleOf p.isigma) b u).2
  exact (one_used _ _ _ _ _ _ _).2.trans (Nat.add_le_add_right h 1)

/-- Simultaneous output and counter refinement. The counter is bounded even
after seven words have been consumed. -/
theorem runPairs_ok (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (buf : Std.Array Std.U8 376#usize) (cells : Std.Array Std.U32 128#usize)
    (hc : CellsDecoded deg buf cells) (t : ℕ) (ht : t ≤ 64) :
    ∃ u : Std.U32, runPairs π buf cells t = ok ((runSteps deg π (Block376.ofArray buf) t).1, u) ∧
      u.val = (runSteps deg π (Block376.ofArray buf) t).2 ∧ u.val ≤ 2 * t := by
  induction t with
  | zero => exact ⟨0#u32, rfl, rfl, by simp⟩
  | succ t ih =>
    obtain ⟨u, hr, hu, hul⟩ := ih (by omega)
    let b := Block376.ofArray buf
    let xs := (runSteps deg π b t).1
    let p := π xs
    obtain ⟨hw, h0, h1⟩ := hπ xs
    obtain ⟨z, u', hz, hz0, hz1, hu'⟩ :=
      draw_pair_spec_holds deg (word p.isigma) (params p) (slotIndex t) buf cells u hc (by omega)
    have ec0 : ((params p).val.getD 0 0#u64).val = p.c0 := word_val p.c0 h0
    have ec1 : ((params p).val.getD 1 0#u64).val = p.c1 := word_val p.c1 h1
    rw [word_val p.isigma hw, ec0, ec1, slotIndex_val t (by omega), hu] at hz0 hz1 hu'
    refine ⟨u', ?_, ?_, ?_⟩
    · rw [runPairs, hr, bind_ok]
      dsimp only
      rw [hz, bind_ok, runSteps]
      dsimp only
      rw [hz0, hz1]
    · rw [runSteps]
      exact hu'
    · rw [hu']
      exact (pair_used deg p t b _).trans (by rw [← hu]; omega)

/-- Run the actual decoder once and 64 calls to `draw_pair` from a zero counter. -/
noncomputable def execute (deg : Degree) (π : Policy) (b : Block376) : Result (List ℤ) := do
  let cells ← direct_group.decode_block (bytes b) (logn deg) (Array.repeat 128#usize 0#u32)
  let (xs, _) ← runPairs π (bytes b) cells 64
  ok xs

theorem execute_ok (deg : Degree) (π : Policy) (hπ : WordInputs π) (b : Block376) :
    execute deg π b = ok (runBlock deg π b) := by
  obtain ⟨cells, hd, hc⟩ := decode_block_spec_holds (bytes b) (logn deg)
    (Array.repeat 128#usize 0#u32) (by cases deg <;> simp [logn])
  rw [degree_of_logn] at hc
  obtain ⟨u, hr, -, -⟩ := runPairs_ok deg π hπ _ _ hc 64 le_rfl
  unfold execute
  rw [hd, bind_ok, hr, bind_ok, bytes_view]
  rfl

/-- The probability of a failure or a malformed block is zero for every input
law. This is a functional property of the Rust calls, independent of uniformity. -/
theorem execute_failure_zero (deg : Degree) (π : Policy) (hπ : WordInputs π) (μ : PMF Block376) :
    PathDist.prob (μ.map (execute deg π)) {r | ¬ ∃ xs, r = ok xs ∧ xs.length = 128} = 0 := by
  have he : execute deg π ⁻¹' {r | ¬ ∃ xs, r = ok xs ∧ xs.length = 128} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro b hb
    exact hb ⟨_, execute_ok deg π hπ b, runBlock_length deg π b⟩
  rw [PathDist.prob, PMF.toOuterMeasure_map_apply, he]
  simp

/-- The block's output is defined by the success witness of the extracted calls.
No result is supplied for a failed execution. -/
noncomputable def outputs (deg : Degree) (π : Policy) (hπ : WordInputs π) (b : Block376) : List ℤ :=
  Classical.choose (show ∃ xs, execute deg π b = ok xs from ⟨_, execute_ok deg π hπ b⟩)

theorem outputs_spec (deg : Degree) (π : Policy) (hπ : WordInputs π) (b : Block376) :
    execute deg π b = ok (outputs deg π hπ b) :=
  Classical.choose_spec (show ∃ xs, execute deg π b = ok xs from ⟨_, execute_ok deg π hπ b⟩)

theorem outputs_eq (deg : Degree) (π : Policy) (hπ : WordInputs π) :
    outputs deg π hπ = runBlock deg π :=
  funext fun b => Result.ok_injective ((outputs_spec deg π hπ b).symm.trans (execute_ok deg π hπ b))

theorem outputs_length (deg : Degree) (π : Policy) (hπ : WordInputs π) (b : Block376) :
    (outputs deg π hπ b).length = 128 := by
  rw [outputs_eq, runBlock_length]

end FalconQ64.Refine.DirectGroupBlock
