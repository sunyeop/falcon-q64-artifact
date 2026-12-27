/-
The degree-n leaves are visited in a 2n-step order. Recover the same
uniform relative-error witness for every visit, and make explicit that
both numerical and ideal centers depend only on the preceding history.
-/
import FalconQ64.Math.FullExpansionSetup
import FalconQ64.Math.IdealGeometry

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain FalconQ64.Spec.Walk
open FalconQ64.Math.IdealGeometry (stepSigma stepSigma_ge stepSigma_le ig_stepSlot_lt)
open FalconQ64.Spec.Storage (ExpandedKey)

variable {n : ℕ} {f g F G : Poly n} {xof : Expand.Xof} {tabs : Expand.Tables}
  {κ : ℕ → ℝ} {raw : List ℕ} {t : ExpandedKey} {S : Spec.Walk.Tables}

/-- A common δσ for the entire key, independent of target, history and step. -/
def WidthEstimate (t : ExpandedKey) (f g : Poly n) : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ δ < sigmaCanonBound n ∧ δ < sigmaErrBound n ∧
    ∀ i < 2 * n, 5 / 4 ≤ stepSigma f g i ∧ stepSigma f g i ≤ 2 ∧
      127 / 100 ≤ storedSigma t i ∧ storedSigma t i ≤ 1821 / 1000 ∧
      |storedSigma t i / stepSigma f g i - 1| ≤ δ

theorem Admission.widths (ha : Admission xof tabs κ raw f g F G t)
    (hK : KeyCond n f g F G) : WidthEstimate t f g := by
  have hn : 2 ≤ n := by have := hK.deg; omega
  let e := fun i => |storedSigma t i / stepSigma f g i - 1|
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image (Finset.range (2 * n)) e
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hslot (i : ℕ) (hi : i < 2 * n) := ig_stepSlot_lt n i hn hi
  have hjs := hslot j (Finset.mem_range.mp hj)
  have hw : 0 < stepSigma f g j := (ha.sigma_relative _ hjs).1
  refine ⟨e j, abs_nonneg _, ?_, ?_, ?_⟩
  · unfold e storedSigma
    rw [ha.degree]
    exact (ha.sigma_relative _ hjs).2
  · have h := ha.guarantee.sigma_error _ hjs
    unfold e storedSigma
    rw [ha.degree, show 2 ^ 64 / (t.leaves.getD (stepSlot n j) 0 : ℝ) / stepSigma f g j - 1 =
      (2 ^ 64 / (t.leaves.getD (stepSlot n j) 0 : ℝ) - stepSigma f g j) / stepSigma f g j by
        rw [sub_div, div_self hw.ne'], abs_div, abs_of_pos hw, div_lt_iff₀ hw]
    exact h
  · intro i hi
    refine ⟨stepSigma_ge hK i hi, stepSigma_le hK i hi, ?_, ?_, hm i (Finset.mem_range.mpr hi)⟩
    · unfold storedSigma
      rw [ha.degree]
      exact (ha.guarantee.sigma_range _ (hslot i hi)).1
    · unfold storedSigma
      rw [ha.degree]
      exact (ha.guarantee.sigma_range _ (hslot i hi)).2

private theorem center_prefix {α : Type} (A : Arith α) (hn : n = 512 ∨ n = 1024)
    (tg : Target) (z z' : History) (i : ℕ) (hi : i < 2 * n)
    (hz : ∀ j < i, z j = z' j) (d : α) :
    ((walk A n tg z).centers n).getD i d = ((walk A n tg z').centers n).getD i d := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, n = 2 ^ (L+1) := by
    rcases hn with rfl | rfl
    · exact ⟨8, by decide⟩
    · exact ⟨9, by decide⟩
  have h := Math.Walk.walk_center_prefix A L n hL tg z z' i hi hz
  have hlen (zz : History) : i < ((walk A n tg zz).visits n).length := by
    rw [(Math.Walk.walk_visit_coords A L n hL tg zz).1]
    exact hi
  rw [Theorem1.t1_getD_lt _ _ _ (hlen z), Theorem1.t1_getD_lt _ _ _ (hlen z')] at h
  unfold WalkOut.centers
  rw [Theorem1.t1_getD_lt _ _ _ (by rw [List.length_map]; exact hlen z),
    Theorem1.t1_getD_lt _ _ _ (by rw [List.length_map]; exact hlen z'),
    List.getElem_map, List.getElem_map, h]

/-- Both histories can be arbitrary total integer-valued functions.
Only the finite prefix before i is required to agree. -/
def Causal (S : Spec.Walk.Tables) (t : ExpandedKey) (f g F G : Poly n) : Prop :=
  ∀ (tg : Target) (z z' : History) (i : ℕ), i < 2 * n → (∀ j < i, z j = z' j) →
    (cFx S t tg z).getD i 0 = (cFx S t tg z').getD i 0 ∧
    (cIdeal (Math.Walk.idealTreeOf f g F G) n tg z).getD i 0 =
      (cIdeal (Math.Walk.idealTreeOf f g F G) n tg z').getD i 0

theorem Admission.causal (ha : Admission xof tabs κ raw f g F G t)
    (hn : n = 512 ∨ n = 1024) (S : Spec.Walk.Tables) : Causal S t f g F G := by
  intro tg z z' i hi hz
  constructor
  · unfold cFx
    rw [ha.degree]
    exact center_prefix _ hn tg z z' i hi hz 0
  · exact center_prefix _ hn tg z z' i hi hz 0

/-- The common numerical premises for sequential changes of measure.
They are independent of which sampler consumes the random stream. -/
structure Traversal (S : Spec.Walk.Tables) (t : ExpandedKey) (f g F G : Poly n) : Prop where
  widths : WidthEstimate t f g
  centers : CenterEstimate S t f g F G
  causal : Causal S t f g F G

theorem Admission.traversal (ha : Admission xof tabs κ raw f g F G t)
    (hk : KeyCond n f g F G) (hc : CenterEstimate S t f g F G) :
    Traversal S t f g F G :=
  ⟨ha.widths hk, hc, ha.causal hk.deg S⟩

end FalconQ64.Math.FullExpansion
