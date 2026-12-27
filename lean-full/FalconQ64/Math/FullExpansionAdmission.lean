/-
Full paper b4413e1, Theorem 1. The input is an encoded private key.
The expansion computes h. No public-key or stored-hash correctness assumption
is needed for the admission result, including the zero rejection probability.
-/
import FalconQ64.Math.FullExpansionKeys
import FalconQ64.Math.FullExpansionNorm
import FalconQ64.Math.Theorem1
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Probability.ProbabilityMassFunction.Constructions

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion

open FalconQ64.Spec FalconQ64.Spec.KeyDomain FalconQ64.Spec.Expand
open FalconQ64.Spec.Storage (ExpandedKey)
open FalconQ64.Math.Theorem1 (SeedBytes PhaseClose PhaseBounded Guarantee)

/-- The input domain, with no assumption on the last 64 bytes other than encoding. -/
def Valid (raw : List ℕ) : Prop :=
  ∃ (n : ℕ) (f g F G : Poly n), Encoded n raw f g F ∧ UnitModQ f ∧ KeyCond n f g F G

/-- Appendix A. Length in bytes of the compact encoding. -/
def keyBytes (n : ℕ) := 105 + (2 * logn n + 20) * n

theorem keyBytes_eq {n : ℕ} (hn : n = 512 ∨ n = 1024) :
    Spec.Storage.expandedKeyLen (logn n) 8 = keyBytes n := by
  rcases hn with rfl | rfl <;> decide +kernel

theorem keyBytes_512 : keyBytes 512 = 19561 := by decide +kernel
theorem keyBytes_1024 : keyBytes 1024 = 41065 := by decide +kernel

/-- Expansion guarantees for the computed public key. This includes the root
component errors and node coefficient errors against the ideal tree. -/
structure Admission (xof : Xof) (tabs : Tables) (κ : ℕ → ℝ) (raw : List ℕ)
    {n : ℕ} (f g F G : Poly n) (t : ExpandedKey) : Prop where
  prepared : prepare xof tabs true raw = some t
  guarantee : Guarantee κ true f g F G (publicKey n f g)
    (storedHash n raw) (expansionSeed xof raw (fieldLen n)) t
  degree : t.n = n
  bytes : (Spec.Storage.encode t).length = keyBytes n
  decoded : Spec.Storage.decode (Spec.Storage.encode t) = some t

variable {xof : Xof} {tabs : Tables} {κ : ℕ → ℝ}
  {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {t : ExpandedKey}

/-- The exact word interval in Table prep-width, with the index in the
original degree and the correct row of the table. -/
theorem Admission.leaf_range (ha : Admission xof tabs κ raw f g F G t) (i : ℕ) (hi : i < n) :
    (isigmaBounds (Spec.Storage.degreeOf (logn n))).1 ≤ t.leaves.getD i 0 ∧
      t.leaves.getD i 0 ≤ (isigmaBounds (Spec.Storage.degreeOf (logn n))).2 := by
  obtain ⟨_, _, _, _, _, hlen, _, _, _, _, _, _, _, hleaves, _⟩ := ha.guarantee.in_range
  have hlt : i < t.leaves.length := by rw [hlen, ha.degree]; exact hi
  rw [← ha.guarantee.logn_eq, Theorem1.t1_getD_lt _ _ _ hlt]
  exact hleaves _ (List.getElem_mem _)

/-- The strict relative error used before Theorem 3. The ideal width
is positive, so cancellation is valid on every leaf of either degree. -/
theorem Admission.sigma_relative (ha : Admission xof tabs κ raw f g F G t)
    (i : ℕ) (hi : i < n) :
    0 < idealLeafSigma (Math.Spectrum.slotDiag f g) n i ∧
    |2 ^ 64 / (t.leaves.getD i 0 : ℝ) / idealLeafSigma (Math.Spectrum.slotDiag f g) n i - 1| <
      sigmaCanonBound n := by
  have h := ha.guarantee.sigma_canon_strict i hi
  set w := idealLeafSigma (Math.Spectrum.slotDiag f g) n i
  have hc : 0 ≤ sigmaCanonBound n := by unfold sigmaCanonBound; split_ifs <;> positivity
  have hw : 0 < w := by
    by_contra! hw
    exact (not_lt_of_ge (abs_nonneg _)) (lt_of_lt_of_le h (mul_nonpos_of_nonneg_of_nonpos hc hw))
  refine ⟨hw, ?_⟩
  rw [show 2 ^ 64 / (t.leaves.getD i 0 : ℝ) / w - 1 =
    (2 ^ 64 / (t.leaves.getD i 0 : ℝ) - w) / w by
      rw [sub_div, div_self hw.ne'], abs_div, abs_of_pos hw, div_lt_iff₀ hw]
  exact h

/-- Theorem 1. Only the integer expansion tables and the byte contract
for the seed are needed. The public key is computed from f and g. -/
theorem theorem1 (hX : SeedBytes xof) (hT : Cert.Twiddle.TwiddleClose tabs.twiddle)
    (hC : tabs.selfadj = Math.SelfAdjoint.refConsts) (hP : PhaseBounded tabs.phase)
    (hκ : PhaseClose tabs.phase κ)
    (hE : Encoded n raw f g F) (hu : UnitModQ f) (hK : KeyCond n f g F G) :
    ∃ t, Admission xof tabs κ raw f g F G t := by
  have hM := Math.Gram.matching_publicKey f g ((unit_iff_slots hE.deg f).mp hu)
  obtain ⟨t, hp, hg⟩ := Theorem1.theorem1 xof hX tabs hT hC hP κ hκ true hE hM hK
  refine ⟨t, hp, hg, ?_, ?_, Math.Storage.decode_encode t hg.in_range hg.compact_eq⟩
  · unfold ExpandedKey.n
    rw [hg.logn_eq]
    exact Theorem1.t1_two_pow_log2 hE.deg
  · rw [Math.Storage.encode_length t hg.in_range, hg.logn_eq, hg.compact_eq]
    exact keyBytes_eq hE.deg

/-- The sufficient conditions with S written as the spectral mean. -/
theorem admission_of_means (hX : SeedBytes xof) (hT : Cert.Twiddle.TwiddleClose tabs.twiddle)
    (hC : tabs.selfadj = Math.SelfAdjoint.refConsts) (hP : PhaseBounded tabs.phase)
    (hκ : PhaseClose tabs.phase κ)
    (hE : Encoded n raw f g F) (hu : UnitModQ f)
    (hd : negMul f G - negMul g F = qConst n)
    (hF : ∀ i, |F i| ≤ 127) (hG : ∀ i, |G i| ≤ 127)
    (hS : Smean n f g ≤ 16822) (hR : Tmean n f g ≤ 16823) :
    ∃ t, Admission xof tabs κ raw f g F G t := by
  rw [KeyCondition.Smean_eq hE.deg] at hS
  refine theorem1 hX hT hC hP hκ hE hu ⟨hE.deg, hd, hF, hG, ?_, ?_⟩
  · unfold Sstar
    exact_mod_cast hS
  · simpa [Tstar] using hR

/-- The exact ideal-generator corollary and Theorem 1, for a correctly
encoded key meeting the coefficient, invertibility and NTRU tests. -/
theorem admission_of_exact (hX : SeedBytes xof) (hT : Cert.Twiddle.TwiddleClose tabs.twiddle)
    (hC : tabs.selfadj = Math.SelfAdjoint.refConsts) (hP : PhaseBounded tabs.phase)
    (hκ : PhaseClose tabs.phase κ)
    (hE : Encoded n raw f g F) (hu : UnitModQ f)
    (hd : negMul f G - negMul g F = qConst n)
    (hF : ∀ i, |F i| ≤ 127) (hG : ∀ i, |G i| ≤ 127)
    (ht : ExactNormTest f g) : ∃ t, Admission xof tabs κ raw f g F G t :=
  theorem1 hX hT hC hP hκ hE hu (keyCond_of_exact hE.deg hd hF hG ht)

/-- Under *any* probability mass function supported on the key domain
the probability of additional numerical rejection is zero. -/
theorem no_rejection (hX : SeedBytes xof) (hT : Cert.Twiddle.TwiddleClose tabs.twiddle)
    (hC : tabs.selfadj = Math.SelfAdjoint.refConsts) (hP : PhaseBounded tabs.phase)
    (hκ : PhaseClose tabs.phase κ)
    (μ : PMF (List ℕ)) (valid : ∀ raw ∈ μ.support, Valid raw) :
    (μ.map (prepare xof tabs true)) none = 0 := by
  by_contra hn
  have hh := (PMF.mem_support_iff _ _).mpr hn
  rw [PMF.support_map] at hh
  obtain ⟨raw, hraw, hnone⟩ := hh
  obtain ⟨n, f, g, F, G, hE, hu, hK⟩ := valid raw hraw
  obtain ⟨t, ha⟩ := theorem1 hX hT hC hP hκ hE hu hK
  rw [ha.prepared] at hnone
  contradiction

end FalconQ64.Math.FullExpansion
