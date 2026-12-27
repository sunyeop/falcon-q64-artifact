/-
Shape and product law of the finite tape array in the deterministic
query experiment. This auxiliary result distinguishes the supply of
possible tapes from the number of attempts actually executed.
-/
import FalconQ64.Math.FullQueryExecution

set_option autoImplicit false

namespace FalconQ64.Math.FullQueryProcess

open FalconQ64.Spec.PathDist

variable {α : Type}

/-- Every supplied row contains all possible attempts, including the
one whose counter check can only return a failure. -/
theorem queryTapes_shape (tape : PMF α) (q : ℕ) (xs : List (List α))
    (hx : xs ∈ (queryTapes tape q).support) :
    xs.length = q ∧ ∀ zs ∈ xs, zs.length = 2^64 ∧ ∀ z ∈ zs, z ∈ tape.support := by
  unfold queryTapes at hx
  refine ⟨seqDist_length _ _ _ _ hx, ?_⟩
  intro zs hzs
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hzs
  have hr : xs[i] ∈ (seqDist (fun _ => tape) (lastCounter+1) []).support :=
    seqDist_supported _ _ _ _ hx i hi
  refine ⟨(seqDist_length _ _ _ _ hr).trans (by decide +kernel), ?_⟩
  intro z hz
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
  exact seqDist_supported _ _ _ _ hr j hj

private theorem iid_mass (p : PMF α) (xs pre : List α) :
    seqDist (fun _ => p) xs.length pre xs = (xs.map (fun x => p x)).prod := by
  induction xs generalizing pre with
  | nil => simp [seqDist, PMF.pure_apply]
  | cons x xs ih =>
    rw [List.length_cons, seqDist_apply, ih, List.map_cons, List.prod_cons]

/-- Joint point mass is exactly a product of one-attempt probabilities,
even when the execution ignores some of the supplied tapes. -/
theorem queryTapes_mass (tape : PMF α) (xs : List (List α))
    (h : ∀ zs ∈ xs, zs.length = 2^64) :
    queryTapes tape xs.length xs = (xs.flatten.map (fun z => tape z)).prod := by
  unfold queryTapes
  rw [iid_mass]
  induction xs with
  | nil => simp
  | cons zs xs ih =>
    have hl : lastCounter+1 = zs.length :=
      (show lastCounter+1 = 2^64 by decide +kernel).trans (h zs (by simp)).symm
    rw [List.map_cons, List.prod_cons, List.flatten_cons, List.map_append, List.prod_append,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    congr 1
    rw [hl, iid_mass]

end FalconQ64.Math.FullQueryProcess
