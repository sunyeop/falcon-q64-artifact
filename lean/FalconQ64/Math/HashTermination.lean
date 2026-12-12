/-
Almost-sure termination of the ideal hash-to-point rejection loop. The stream law is
the infinite product of uniform bytes. For the simultaneous oracle result it suffices
that each fixed input has this stream law.
-/
import FalconQ64.Spec.UnboundedHash
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn

namespace FalconQ64.Math.HashTermination

open FalconQ64.Spec.SignLoop
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Uniform counting measure on the byte values, represented as naturals. -/
noncomputable def uniformByte : Measure ℕ :=
  uniformOn {b | b < 256}

instance : IsProbabilityMeasure uniformByte :=
  isProbabilityMeasure_uniformOn (Set.finite_lt_nat _) ⟨0, by decide⟩

/-- The joint law of a stream of independent uniform bytes. -/
noncomputable def iidByteStream : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ => uniformByte

instance : IsProbabilityMeasure iidByteStream := by
  unfold iidByteStream
  infer_instance

private theorem coeffLength_succ_of_accept (f : ℕ → ℕ) (k : ℕ)
    (h : f (2 * k) + 256 * f (2 * k + 1) < hashBound) :
    (hashCoeffs (prefixBytes f (2 * (k + 1)))).length =
      (hashCoeffs (prefixBytes f (2 * k))).length + 1 := by
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, prefixBytes_add,
    hashCoeffs_append _ _ (by rw [prefixBytes_length]; omega)]
  have hp : prefixBytes (dropStream f (2 * k)) 2 = [f (2 * k), f (2 * k + 1)] := rfl
  simp [hp, hashCoeffs, leWords, h]

/-- Infinitely many accepted little-endian words suffice for every finite target length. -/
theorem hashTerminates_of_frequently_accept (f : ℕ → ℕ)
    (h : ∃ᶠ k in atTop, f (2 * k) + 256 * f (2 * k + 1) < hashBound) :
    ∀ n, HashTerminates n f := by
  have enough : ∀ n, ∃ k, n ≤ (hashCoeffs (prefixBytes f (2 * k))).length := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨l, hkl, hl⟩ := frequently_atTop.mp h k
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
      obtain ⟨e, he⟩ := hashCoeffs_mono f k d
      refine ⟨k + d + 1, ?_⟩
      rw [coeffLength_succ_of_accept f _ hl, he, List.length_append]
      omega
  intro n
  obtain ⟨k, hk⟩ := enough n
  exact ⟨k, (hashCoeffs (prefixBytes f (2 * k))).take n, by simp [hashToPoint, hk]⟩

private theorem ae_byte_lt : ∀ᵐ b ∂uniformByte, b < 256 := by
  rw [ae_iff_measure_eq (p := fun b : ℕ => b < 256) (by measurability), measure_univ]
  exact uniformOn_self (Set.finite_lt_nat 256) ⟨0, by decide⟩

private theorem uniformByte_zero_ne_zero : uniformByte {0} ≠ 0 := by
  intro h
  have hempty := (uniformOn_eq_zero_iff (s := {b : ℕ | b < 256}) (t := {0})
    (Set.finite_lt_nat _)).1 h
  have hmem : 0 ∈ {b : ℕ | b < 256} ∩ {0} := ⟨by decide, by simp⟩
  rw [hempty] at hmem
  exact hmem

/-- An iid uniform byte stream yields enough accepted words almost surely, for all `n`
on the same full-measure set. A zero high byte is a sufficient acceptance event. -/
theorem ae_hashTerminates_iidByteStream :
    ∀ᵐ f ∂iidByteStream, ∀ n, HashTerminates n f := by
  let X (k : ℕ) (f : ℕ → ℕ) := f (2 * k + 1)
  let s (k : ℕ) := X k ⁻¹' ({0} : Set ℕ)
  have hX : ∀ k, Measurable (X k) := fun k => measurable_pi_apply (2 * k + 1)
  have hs : ∀ k, MeasurableSet (s k) :=
    fun k => hX k (measurableSet_singleton 0)
  have hi : iIndepFun X iidByteStream := by
    have hind : iIndepFun (fun (j : ℕ) (f : ℕ → ℕ) => f j) iidByteStream :=
      iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
    refine hind.precomp (g := fun k => 2 * k + 1) ?_
    intro a b h
    change 2 * a + 1 = 2 * b + 1 at h
    omega
  have his : iIndepSet s iidByteStream :=
    (iIndepSet_iff_meas_biInter hs).2 fun T =>
      (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hi) T
        (sets := fun _ => {0}) (fun _ _ => measurableSet_singleton 0)
  have hmap (j : ℕ) :
      iidByteStream.map (fun f => f j) = uniformByte :=
    Measure.infinitePi_map_eval (fun _ => uniformByte) j
  have hmass (k : ℕ) : iidByteStream (s k) = uniformByte {0} := by
    rw [← hmap (2 * k + 1), Measure.map_apply (hX k) (measurableSet_singleton 0)]
  have hsum : (∑' k, iidByteStream (s k)) = ∞ := by
    simp_rw [hmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero uniformByte_zero_ne_zero
  have hlimsup : MeasurableSet (limsup s atTop) := MeasurableSet.measurableSet_limsup hs
  have hfreq : ∀ᵐ f ∂iidByteStream, f ∈ limsup s atTop := by
    rw [ae_iff_measure_eq (p := fun f => f ∈ limsup s atTop) hlimsup.nullMeasurableSet, measure_univ]
    exact measure_limsup_eq_one hs his hsum
  have hbytes : ∀ᵐ f ∂iidByteStream, ∀ j, f j < 256 := by
    refine ae_all_iff.2 fun j => ?_
    have hj : Measurable (fun f : ℕ → ℕ => f j) := measurable_pi_apply j
    refine ae_of_ae_map (μ := iidByteStream) (p := fun b : ℕ => b < 256) hj.aemeasurable ?_
    rw [hmap]
    exact ae_byte_lt
  filter_upwards [hfreq, hbytes] with f hf hb
  apply hashTerminates_of_frequently_accept
  apply (mem_limsup_iff_frequently_mem.mp hf).mono
  intro k hk
  change f (2 * k + 1) = 0 at hk
  rw [hk]
  have hlow := hb (2 * k)
  unfold hashBound
  omega

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On any source probability space, a stream with the iid uniform byte law terminates
almost surely. -/
theorem ae_hashTerminates_of_hasLaw {F : Ω → ℕ → ℕ}
    (hF : HasLaw F iidByteStream μ) :
    ∀ᵐ ω ∂μ, ∀ n, HashTerminates n (F ω) := by
  apply ae_of_ae_map (p := fun f => ∀ n, HashTerminates n f) hF.aemeasurable
  rw [hF.map_eq]
  exact ae_hashTerminates_iidByteStream

/-- Each fixed input need only have the iid stream law. Countability of finite inputs
gives a single full-measure set on which every input and every finite degree terminate. -/
theorem ae_hashTerminates_all_inputs (X : Ω → List ℕ → ℕ → ℕ)
    (hX : ∀ input, HasLaw (fun ω => X ω input) iidByteStream μ) :
    ∀ᵐ ω ∂μ, ∀ (input : List ℕ) (n : ℕ), HashTerminates n (X ω input) :=
  ae_all_iff.2 fun input => ae_hashTerminates_of_hasLaw (hX input)

/-- In particular, both the input and the requested degree can depend on the oracle
outcome, as they do in adaptive executions. -/
theorem ae_hashTerminates_adaptive (X : Ω → List ℕ → ℕ → ℕ)
    (hX : ∀ input, HasLaw (fun ω => X ω input) iidByteStream μ)
    (query : Ω → List ℕ) (degree : Ω → ℕ) :
    ∀ᵐ ω ∂μ, HashTerminates (degree ω) (X ω (query ω)) :=
  (ae_hashTerminates_all_inputs X hX).mono fun ω hω => hω (query ω) (degree ω)

/-- The ideal oracle with independent iid uniform byte streams for each finite input. -/
noncomputable def iidByteOracle : Measure (List ℕ → ℕ → ℕ) :=
  Measure.infinitePi fun _ => iidByteStream

instance : IsProbabilityMeasure iidByteOracle := by
  unfold iidByteOracle
  infer_instance

theorem ae_hashTerminates_iidByteOracle :
    ∀ᵐ X ∂iidByteOracle, ∀ (input : List ℕ) (n : ℕ), HashTerminates n (X input) :=
  ae_hashTerminates_all_inputs id fun input =>
    (measurePreserving_eval_infinitePi (fun _ => iidByteStream) input).hasLaw

/-- The simultaneous termination premise for a fixed degree. -/
theorem ae_hashTerminates_iidByteOracle_atDegree (n : ℕ) :
    ∀ᵐ X ∂iidByteOracle, ∀ query : List ℕ, HashTerminates n (X query) :=
  ae_hashTerminates_iidByteOracle.mono fun _ h query => h query n

end FalconQ64.Math.HashTermination
