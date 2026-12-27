/-
The observable output history alone need not determine how many reserve
words remain. Keep both components when relating the extracted functions to
the hidden-state kernel. This applies at every pair boundary in the block.
-/
import FalconQ64.Refine.DirectGroupReader
import FalconQ64.Math.DirectBlockDist

set_option autoImplicit false
open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.DirectGroupRemaining

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.DirectSigner (streamDelivers)
open FalconQ64.Spec.PathDist
open FalconQ64.Spec.Storage (degreeOf)
open FalconQ64.Math.DirectBlockDist
open FalconQ64.Refine.DirectGroupBlock FalconQ64.Refine.DirectGroupReader

/-- Keep the actual remaining reserve count, saturated at zero. -/
noncomputable def decoded (deg : Degree) (π : Policy) (t : ℕ) (b : Block376) :
    Result (List ℤ × ℕ) := do
  let cells ← direct_group.decode_block (bytes b) (logn deg) (Array.repeat 128#usize 0#u32)
  let (xs, u) ← runPairs π (bytes b) cells t
  ok (xs, remaining u.val)

/-- The same observation at the reader interface after at least one pair.
Slot zero resets the counter of the incoming group. -/
noncomputable def fromReader (π : Policy) (g : signing.LeafGroup) (t : ℕ)
    (r : shake.Shake256Reader) : Result (List ℤ × ℕ) := do
  let (xs, g', _) ← readerSteps π g r t
  ok (xs, remaining g'.used.val)

/-- A path records the reserve count after each draw. -/
def summarize (zs : List (ℤ × ℕ)) : Result (List ℤ × ℕ) := ok (zs.map Prod.fst, kAfter zs 7)

theorem decoded_eq (deg : Degree) (π : Policy) (hπ : WordInputs π) (t : ℕ) (ht : t ≤ 64)
    (b : Block376) :
    decoded deg π t b = ok ((runSteps deg π b t).1, remaining (runSteps deg π b t).2) := by
  obtain ⟨cells, hd, hc⟩ := DirectGroup.decode_block_spec_holds (bytes b) (logn deg)
    (Array.repeat 128#usize 0#u32) (by cases deg <;> simp [logn])
  rw [degree_of_logn] at hc
  obtain ⟨u, hr, hu, -⟩ := runPairs_ok deg π hπ _ _ hc t ht
  rw [bytes_view] at hr hu
  rw [decoded, hd, bind_ok, hr, bind_ok]
  exact congrArg (fun i => ok ((runSteps deg π b t).1, remaining i)) hu

theorem fromReader_eq (π : Policy) (hπ : WordInputs π) (g : signing.LeafGroup)
    (r : shake.Shake256Reader) (b : Block376) (tail : List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10) (hr : streamDelivers r (tapeOf b ++ tail))
    (t : ℕ) (ht0 : 0 < t) (ht : t ≤ 64) :
    fromReader π g t r = decoded (degreeOf g.logn.val) π t b := by
  obtain ⟨g', r', he, -, -, hb⟩ := readerSteps_eq π hπ g r b tail hg hr t ht
  rw [fromReader, he, bind_ok, decoded_eq _ π hπ t ht]
  exact congrArg (fun i => ok ((runSteps (degreeOf g.logn.val) π b t).1, remaining i))
    (hb ht0.ne').2.2

/-- Exact joint law, before forgetting the reserve count. -/
theorem decoded_uniform (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (t : ℕ) (ht : t ≤ 64) :
    uniformBlock.map (decoded deg π t) =
      (seqDist (blockKernel deg π) (2 * t) []).map summarize := by
  have he : decoded deg π t = summarize ∘ run deg π (2 * t) [] 0 7 ∘ decodeBlock := by
    funext b
    obtain ⟨hx, hk⟩ := runSteps_eq deg π b t ht
    rw [decoded_eq _ _ hπ _ ht, hx, hk]
    rfl
  rw [he, ← PMF.map_comp, ← PMF.map_comp, decode_uniform,
    run_dist deg π (2 * t) [] 0 7 (by omega) (by omega) rfl]

theorem fromReader_uniform (π : Policy) (hπ : WordInputs π) (g : signing.LeafGroup)
    (reader : Block376 → shake.Shake256Reader) (tail : Block376 → List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hr : ∀ b, streamDelivers (reader b) (tapeOf b ++ tail b))
    (t : ℕ) (ht0 : 0 < t) (ht : t ≤ 64) :
    uniformBlock.map (fun b => fromReader π g t (reader b)) =
      (seqDist (blockKernel (degreeOf g.logn.val) π) (2 * t) []).map summarize := by
  rw [← decoded_uniform _ _ hπ _ ht]
  apply congrArg (fun f => uniformBlock.map f)
  exact funext fun b => fromReader_eq π hπ g _ b _ hg (hr b) _ ht0 ht

/-- For each possible observed prefix, the posterior of the reserve count
is obtained by summing over all compatible hidden paths. For a zero-mass
prefix the displayed quotient is zero by Lean's division convention. -/
theorem remaining_given_outputs (deg : Degree) (π : Policy) (hπ : WordInputs π)
    (t : ℕ) (ht : t ≤ 64) (xs : List ℤ) (k : ℕ) :
    let ν := uniformBlock.map (decoded deg π t)
    let μ := seqDist (blockKernel deg π) (2 * t) []
    prob ν {r | r = ok (xs, k)} / prob ν {r | ∃ j, r = ok (xs, j)} =
      prob μ {zs | zs.map Prod.fst = xs ∧ kAfter zs 7 = k} /
        prob μ {zs | zs.map Prod.fst = xs} := by
  dsimp only
  have h₁ : summarize ⁻¹' {r | r = ok (xs, k)} =
      {zs | zs.map Prod.fst = xs ∧ kAfter zs 7 = k} := by
    ext zs
    simp [summarize]
  have h₂ : summarize ⁻¹' {r | ∃ j, r = ok (xs, j)} = {zs | zs.map Prod.fst = xs} := by
    ext zs
    simp [summarize]
  rw [decoded_uniform _ _ hπ _ ht]
  simp only [prob, PMF.toOuterMeasure_map_apply, h₁, h₂]

end FalconQ64.Refine.DirectGroupRemaining
