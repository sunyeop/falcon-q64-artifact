/-
Separate the external SHAKE read from the computation of the shared block.
This version starts with LeafGroup.new and quantifies over arbitrary reader
states. The factorisation includes read failures or divergence. It makes no
assumption about the reader's output distribution.
-/
import FalconQ64.Refine.DirectGroupDist

set_option autoImplicit false
open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.DirectGroupSource

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.PathDist
open FalconQ64.Refine.DirectGroupBlock FalconQ64.Refine.DirectGroupReader

private theorem uncurry_pair {α β γ : Type} (f : α → β → γ) (p : α × β) :
    Aeneas.Std.uncurry f p = f p.1 p.2 := by cases p; rfl

/-- For any positive number of pairs up to 64, the extracted reader code
performs exactly one read and one decode, both before the first pair. -/
theorem readerSteps_factor (π : Policy) (g : signing.LeafGroup) (r : shake.Shake256Reader)
    (t : ℕ) (ht0 : 0 < t) (ht : t ≤ 64) :
    readerSteps π g r t = (do
      let z ← shake.Shake256Reader.read r (Array.to_slice g.bytes)
      let b := Array.from_slice g.bytes z.2
      let cells ← direct_group.decode_block b g.logn g.cells
      let out ← runPairs π b cells t
      ok (out.1, {g with bytes := b, cells := cells, used := out.2}, z.1)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      have hz : slotIndex 0 = 0#usize := rfl
      simp only [readerSteps, runPairs, hz, signing.LeafGroup.draw, lift, Array.to_slice_mut,
        ite_true, uncurry_pair, Std.bind_assoc, bind_ok]
    | succ t =>
      have hn : slotIndex (t+1) ≠ 0#usize := by
        intro he
        have := slotIndex_val (t+1) (by omega)
        rw [he, show (0#usize : Std.Usize).val = 0 from rfl] at this
        omega
      rw [readerSteps, ih (by omega) (by omega)]
      simp only [runPairs, signing.LeafGroup.draw, hn, ite_false, uncurry_pair, Std.bind_assoc, bind_ok]

/-- A complete block from a newly constructed Rust leaf group. -/
noncomputable def sample (deg : Degree) (π : Policy) (r : shake.Shake256Reader) :
    Result (List ℤ) := do
  let g ← signing.LeafGroup.new (logn deg)
  observe π g r

/-- The external read, with the exact slice update performed by the Rust code. -/
noncomputable def readBlock (r : shake.Shake256Reader) : Result Block376 := do
  let buf := Array.repeat 376#usize 0#u8
  let z ← shake.Shake256Reader.read r (Array.to_slice buf)
  ok (Block376.ofArray (Array.from_slice buf z.2))

/-- Ordinary length-correct reader behavior suffices to identify the block.
No constraints are placed on the unread suffix. -/
theorem readBlock_read (r r' : shake.Shake256Reader) (s : Slice Std.U8)
    (hr : shake.Shake256Reader.read r (Array.to_slice (Array.repeat 376#usize 0#u8)) = ok (r', s))
    (hl : s.length = blockBytes) :
    readBlock r = ok (Block376.ofList (DirectSigner.bytesOf s.val)) := by
  have hav : (Array.from_slice (Array.repeat 376#usize 0#u8) s).val = s.val :=
    Array.from_slice_val _ _ (by rw [← Slice.length, hl]; rfl)
  simp only [readBlock, hr, bind_ok, Block376.ofArray, hav, DirectSigner.bytesOf]

theorem readBlock_stream (r : shake.Shake256Reader) (tape : List ℕ)
    (hr : DirectSigner.streamDelivers r tape) (hlen : blockBytes ≤ tape.length) :
    readBlock r = ok (Block376.ofList (tape.take blockBytes)) := by
  have hn' (buf : Std.Array Std.U8 376#usize) : (Array.to_slice buf).length = blockBytes := by
    simp [Array.to_slice, blockBytes]
  have hn := hn' (Array.repeat 376#usize 0#u8)
  obtain ⟨r', out, hread, hl, hv, -⟩ :=
    DirectSigner.streamDelivers_read hr _ (hn.le.trans hlen)
  rw [hn] at hl hv
  rw [readBlock_read r r' out hread hl, hv]

theorem sample_eq (deg : Degree) (π : Policy) (hπ : WordInputs π) (r : shake.Shake256Reader) :
    sample deg π r = (readBlock r >>= execute deg π) := by
  simp only [sample, signing.LeafGroup.new, observe, bind_ok, readBlock,
    readerSteps_factor π _ _ 64 (by norm_num) le_rfl, bind_tc_eq, Std.bind_assoc]
  apply congrArg
  funext z
  let buf := Array.from_slice (Array.repeat 376#usize 0#u8) z.2
  obtain ⟨cells, hd, hc⟩ := DirectGroup.decode_block_spec_holds buf (logn deg)
    (Array.repeat 128#usize 0#u32) (by cases deg <;> simp [logn])
  rw [degree_of_logn] at hc
  obtain ⟨u, hr, -, -⟩ := runPairs_ok deg π hπ _ _ hc 64 le_rfl
  rw [hd, bind_ok, hr, bind_ok, execute_ok deg π hπ]
  rfl

theorem sample_stream (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (r : shake.Shake256Reader) (f : ℕ → ℕ) (hf : ∀ k, DirectSigner.Streams k r f) :
    sample deg π r = ok (runBlock deg π (Block376.ofList (SignLoop.prefixBytes f blockBytes))) := by
  have hs := DirectSigner.streams_streamDelivers hf blockBytes
  have hl := DirectSigner.length_prefixBytes f blockBytes
  rw [sample_eq _ _ hπ, readBlock_stream r _ hs hl.ge, List.take_of_length_le hl.le,
    bind_tc_ok, execute_ok _ _ hπ]

/-- A failed or malformed result can occur exactly when the read itself
does not return successfully. No uniformity or stream assumption is needed. -/
theorem sample_success_iff (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (r : shake.Shake256Reader) :
    (∃ xs, sample deg π r = ok xs ∧ xs.length = 128) ↔ ∃ b, readBlock r = ok b := by
  rw [sample_eq _ _ hπ]
  cases readBlock r with
  | ret b =>
    change (∃ xs, (ok b >>= execute deg π) = ok xs ∧ xs.length = 128) ↔ ∃ a, ok b = ok a
    rw [bind_tc_ok]
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, execute_ok _ _ hπ b, runBlock_length _ _ _⟩⟩
  | vis e k =>
    change (∃ xs, (Result.vis e k >>= execute deg π) = ok xs ∧ xs.length = 128) ↔
      ∃ a, Result.vis e k = ok a
    simp
  | div =>
    change (∃ xs, (Result.div >>= execute deg π) = ok xs ∧ xs.length = 128) ↔
      ∃ a : Block376, Result.div = ok a
    simp

theorem sample_failure_eq (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (μ : PMF shake.Shake256Reader) :
    prob (μ.map (sample deg π)) {r | ¬ ∃ xs, r = ok xs ∧ xs.length = 128} =
      prob (μ.map readBlock) {r | ¬ ∃ b, r = ok b} := by
  have he : sample deg π ⁻¹' {r | ¬ ∃ xs, r = ok xs ∧ xs.length = 128} =
      readBlock ⁻¹' {r | ¬ ∃ b, r = ok b} := by
    ext r
    exact not_congr (sample_success_iff _ _ hπ r)
  simp only [prob, PMF.toOuterMeasure_map_apply, he]

/-- A law on reader states induces the same output as its delivered blocks.
There is no need to choose a distinct reader for each possible block. -/
theorem sample_law (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (μ : PMF shake.Shake256Reader) (ν : PMF Block376)
    (hμ : μ.map readBlock = ν.map ok) :
    μ.map (sample deg π) = ν.map (execute deg π) := by
  let f : Result Block376 → Result (List ℤ) := fun z => z >>= execute deg π
  have he : sample deg π = f ∘ readBlock := funext (sample_eq _ _ hπ)
  rw [he, ← PMF.map_comp, hμ, PMF.map_comp]
  apply congrArg (fun k => ν.map k)
  funext b
  exact bind_ok b (execute deg π)

theorem sample_uniform (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (μ : PMF shake.Shake256Reader) (hμ : μ.map readBlock = uniformBlock.map ok) :
    μ.map (sample deg π) = (blockDist deg π).map ok := by
  rw [sample_law _ _ hπ μ _ hμ, execute_uniform _ _ hπ]

end FalconQ64.Refine.DirectGroupSource
