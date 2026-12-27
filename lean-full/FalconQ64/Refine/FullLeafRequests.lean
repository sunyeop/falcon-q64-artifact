/-
The eighth-request bound for the extracted shared sampler. Keep the
actual u32 request count together with the 128 outputs. The byte-level
theorems have no reader assumption. The reader theorems state the
external input law separately.
-/
import FalconQ64.Refine.DirectGroupSource
import FalconQ64.Math.FullLeafRequests

set_option autoImplicit false
open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.FullLeafRequests

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (streamDelivers)
open FalconQ64.Spec.Storage (degreeOf)
open DirectGroupBlock DirectGroupReader
open DirectGroupSource (readBlock readerSteps_factor)

noncomputable section

/-- One extracted decode followed by 64 extracted pair calls, preserving
the output list and the counter returned by the last call. -/
def decoded (deg : Degree) (π : Policy) (b : Block376) : Result (List ℤ × ℕ) := do
  let cells ← direct_group.decode_block (bytes b) (logn deg) (Array.repeat 128#usize 0#u32)
  let out ← runPairs π (bytes b) cells 64
  ok (out.1, out.2.val)

theorem decoded_eq (deg : Degree) (π : Policy) (hπ : WordInputs π) (b : Block376) :
    decoded deg π b = ok (runSteps deg π b 64) := by
  obtain ⟨cells, hd, hc⟩ := DirectGroup.decode_block_spec_holds (bytes b) (logn deg)
    (Array.repeat 128#usize 0#u32) (by cases deg <;> simp [logn])
  rw [degree_of_logn] at hc
  obtain ⟨u, hr, hu, -⟩ := runPairs_ok deg π hπ _ _ hc 64 le_rfl
  rw [bytes_view] at hr hu
  rw [decoded, hd, bind_ok, hr, bind_ok]
  exact congrArg (fun n => ok ((runSteps deg π b 64).1, n)) hu

def atLeast (k : ℕ) : Set (Result (List ℤ × ℕ)) :=
  {r | ∃ out, r = ok out ∧ k ≤ out.2}

def malformed : Set (Result (List ℤ × ℕ)) :=
  {r | ¬ ∃ out, r = ok out ∧ out.1.length = 128 ∧ out.2 ≤ 128}

/-- Even an exhausted reserve cannot cause a failed call, bad length,
or out-of-range counter, on any law of input bytes. -/
theorem decoded_failure_zero (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (ν : PMF Block376) : prob (ν.map (decoded deg π)) malformed = 0 := by
  have he : decoded deg π ⁻¹' malformed = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun b hb => ?_
    exact hb ⟨_, decoded_eq deg π hπ b, runSteps_length deg π b 64, counter_bound deg π b 64⟩
  rw [prob, PMF.toOuterMeasure_map_apply, he]
  simp

theorem decoded_probability_eq (deg : Degree) (π : Policy) (hπ : WordInputs π) (k : ℕ) :
    prob (uniformBlock.map (decoded deg π)) (atLeast k) =
      dens (uniformBlock.map (fun b => decide (k ≤ (runSteps deg π b 64).2))) true := by
  have he : decoded deg π ⁻¹' atLeast k =
      (fun b => decide (k ≤ (runSteps deg π b 64).2)) ⁻¹' ({true} : Set Bool) := by
    ext b
    simp [atLeast, decoded_eq deg π hπ]
    constructor
    · rintro ⟨xs, n, he, hn⟩
      rw [he]
      exact hn
    · exact fun hn => ⟨(runSteps deg π b 64).1, (runSteps deg π b 64).2, rfl, hn⟩
  rw [prob, PMF.toOuterMeasure_map_apply, he, ← PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_singleton]
  rfl

theorem decoded_probability (deg : Degree) (π : Policy) (hπ : WordInputs π) (k : ℕ) :
    prob (uniformBlock.map (decoded deg π)) (atLeast k) ≤
      (Nat.choose 128 k : ℝ) * (36 / 2 ^ 20) ^ k := by
  rw [decoded_probability_eq _ _ hπ]
  exact Math.FullLeafRequests.probability deg π k

theorem decoded_eighth (deg : Degree) (π : Policy) (hπ : WordInputs π) :
    prob (uniformBlock.map (decoded deg π)) (atLeast 8) < 1 / 2 ^ 78 := by
  rw [decoded_probability_eq _ _ hπ]
  exact Math.FullLeafRequests.eighth deg π

/-- The same observation after the 64 extracted LeafGroup.draw calls
on a reader. Slot zero resets the old counter and replaces the buffer. -/
def reader (π : Policy) (g : signing.LeafGroup) (r : shake.Shake256Reader) :
    Result (List ℤ × ℕ) := do
  let out ← readerSteps π g r 64
  ok (out.1, out.2.1.used.val)

theorem reader_eq (π : Policy) (hπ : WordInputs π) (g : signing.LeafGroup)
    (r : shake.Shake256Reader) (b : Block376) (tail : List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10) (hr : streamDelivers r (tapeOf b ++ tail)) :
    reader π g r = decoded (degreeOf g.logn.val) π b := by
  obtain ⟨g', r', he, -, -, -, -, hu⟩ := readerBlock_eq π hπ g r b tail hg hr
  rw [reader, he, bind_ok, decoded_eq _ _ hπ]
  exact congrArg (fun n => ok (runBlock (degreeOf g.logn.val) π b, n)) hu

theorem reader_eighth (π : Policy) (hπ : WordInputs π) (g : signing.LeafGroup)
    (source : Block376 → shake.Shake256Reader) (tail : Block376 → List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hr : ∀ b, streamDelivers (source b) (tapeOf b ++ tail b)) :
    prob (uniformBlock.map (fun b => reader π g (source b))) (atLeast 8) < 1 / 2 ^ 78 := by
  have he : (fun b => reader π g (source b)) = decoded (degreeOf g.logn.val) π :=
    funext fun b => reader_eq π hπ g _ b _ hg (hr b)
  rw [he]
  exact decoded_eighth _ _ hπ

/-- A fresh extracted leaf group, retaining its final request count. -/
def sample (deg : Degree) (π : Policy) (r : shake.Shake256Reader) :
    Result (List ℤ × ℕ) := do
  let g ← signing.LeafGroup.new (logn deg)
  reader π g r

/-- This factorization preserves the external read result, including
failure and divergence. No distributional hypothesis enters the proof. -/
theorem sample_eq (deg : Degree) (π : Policy) (hπ : WordInputs π) (r : shake.Shake256Reader) :
    sample deg π r = (readBlock r >>= decoded deg π) := by
  simp only [sample, signing.LeafGroup.new, reader, bind_ok, readBlock,
    readerSteps_factor π _ _ 64 (by norm_num) le_rfl, bind_tc_eq, Std.bind_assoc]
  apply congrArg
  funext z
  let buf := Array.from_slice (Array.repeat 376#usize 0#u8) z.2
  obtain ⟨cells, hd, hc⟩ := DirectGroup.decode_block_spec_holds buf (logn deg)
    (Array.repeat 128#usize 0#u32) (by cases deg <;> simp [logn])
  rw [degree_of_logn] at hc
  obtain ⟨u, hr, hu, -⟩ := runPairs_ok deg π hπ _ _ hc 64 le_rfl
  rw [hd, bind_ok, hr, bind_ok, decoded_eq deg π hπ]
  exact congrArg (fun n => ok ((runSteps deg π (Block376.ofArray buf) 64).1, n)) hu

theorem sample_law (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (μ : PMF shake.Shake256Reader) (ν : PMF Block376)
    (hμ : μ.map readBlock = ν.map ok) :
    μ.map (sample deg π) = ν.map (decoded deg π) := by
  let f : Result Block376 → Result (List ℤ × ℕ) := fun z => z >>= decoded deg π
  have he : sample deg π = f ∘ readBlock := funext (sample_eq _ _ hπ)
  rw [he, ← PMF.map_comp, hμ, PMF.map_comp]
  apply congrArg (fun k => ν.map k)
  funext b
  exact bind_ok b (decoded deg π)

theorem sample_success_iff (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (r : shake.Shake256Reader) :
    (∃ out, sample deg π r = ok out ∧ out.1.length = 128 ∧ out.2 ≤ 128) ↔
      ∃ b, readBlock r = ok b := by
  rw [sample_eq _ _ hπ]
  cases readBlock r with
  | ret b =>
    change (∃ out, (ok b >>= decoded deg π) = ok out ∧ out.1.length = 128 ∧ out.2 ≤ 128) ↔
      ∃ a, ok b = ok a
    rw [bind_tc_ok]
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ =>
      ⟨_, decoded_eq deg π hπ b, runSteps_length deg π b 64, counter_bound deg π b 64⟩⟩
  | vis e k =>
    change (∃ out, (Result.vis e k >>= decoded deg π) = ok out ∧ out.1.length = 128 ∧
      out.2 ≤ 128) ↔ ∃ a, Result.vis e k = ok a
    simp
  | div =>
    change (∃ out, (Result.div >>= decoded deg π) = ok out ∧ out.1.length = 128 ∧
      out.2 ≤ 128) ↔ ∃ a : Block376, Result.div = ok a
    simp

/-- With no law assumed for the external reader, failure has exactly
the probability of an unsuccessful initial block read. -/
theorem sample_failure_eq (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (μ : PMF shake.Shake256Reader) :
    prob (μ.map (sample deg π)) malformed =
      prob (μ.map readBlock) {r | ¬ ∃ b, r = ok b} := by
  have he : sample deg π ⁻¹' malformed = readBlock ⁻¹' {r | ¬ ∃ b, r = ok b} := by
    ext r
    exact not_congr (sample_success_iff _ _ hπ r)
  simp only [prob, PMF.toOuterMeasure_map_apply, he]

theorem sample_failure_zero (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (μ : PMF shake.Shake256Reader) (ν : PMF Block376)
    (hμ : μ.map readBlock = ν.map ok) :
    prob (μ.map (sample deg π)) malformed = 0 := by
  rw [sample_law _ _ hπ _ _ hμ]
  exact decoded_failure_zero _ _ hπ _

/-- The only distributional assumption at the SHAKE interface is that
the successful 376-byte read has the uniform block law. -/
theorem sample_eighth (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (μ : PMF shake.Shake256Reader) (hμ : μ.map readBlock = uniformBlock.map ok) :
    prob (μ.map (sample deg π)) (atLeast 8) < 1 / 2 ^ 78 := by
  rw [sample_law _ _ hπ _ _ hμ]
  exact decoded_eighth _ _ hπ

end
end FalconQ64.Refine.FullLeafRequests
