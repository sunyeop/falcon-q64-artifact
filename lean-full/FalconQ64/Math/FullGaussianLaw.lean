/-
Theorem 4 as a statement about two sequential probability laws. Parameters
are arbitrary functions of the preceding integers. This interface has no
finite support field. It proves that both supports consist of *all* paths
of length m and that the likelihood moment converges.
-/
import FalconQ64.Math.FullGaussianPath

set_option autoImplicit false

namespace FalconQ64.Math.FullGaussian

open FalconQ64.Spec.PathDist

/-- Full conditional support only matters before the last draw. -/
theorem support_of_positive (κ : Kernel ℤ) (m : ℕ)
    (hκ : ∀ h : List ℤ, h.length < m → ∀ z, 0 < dens (κ h) z) :
    (seqDist κ m []).support = {z | z.length = m} := by
  have mem : ∀ n (h z : List ℤ), h.length + n = m → z.length = n →
      z ∈ (seqDist κ n h).support := by
    intro n
    induction n with
    | zero =>
      intro h z _ hz
      rw [List.length_eq_zero_iff] at hz
      subst z
      rw [PMF.mem_support_iff, seqDist_zero_apply]
      simp
    | succ n ih =>
      intro h z hh hz
      cases z with
      | nil => simp at hz
      | cons i is =>
        rw [PMF.mem_support_iff, seqDist_apply]
        exact mul_ne_zero ((PMF.mem_support_iff _ _).1
          ((dens_ne_zero_iff _ _).1 (hκ h (by omega) i).ne'))
          ((PMF.mem_support_iff _ _).1
            (ih (h++[i]) is (by simp; omega) (by simpa using hz)))
  exact Set.Subset.antisymm (fun z hz => seqDist_length κ m [] z hz)
    (fun z hz => mem m [] z (by simp) hz)

/-- The conditional Gaussian parameters specify the density on entire
paths, even if the kernel has arbitrary values after the last draw. -/
private theorem seq_density (κ : Kernel ℤ) (q : List ℤ → ℤ → ℝ) (m : ℕ)
    (hκ : ∀ h : List ℤ, h.length < m → ∀ z, dens (κ h) z = q h z) :
    dens (seqDist κ m []) = seqDens q m [] := by
  have go : ∀ n (h z : List ℤ), h.length + n = m →
      seqDens (fun p => dens (κ p)) n h z = seqDens q n h z := by
    intro n
    induction n with
    | zero => intro h z _; cases z <;> rfl
    | succ n ih =>
      intro h z hh
      cases z with
      | nil => rfl
      | cons i is =>
        rw [seqDens_succ_cons, seqDens_succ_cons, hκ h (by omega) i,
          ih (h++[i]) is (by simp; omega)]
  rw [seqDist_dens_eq]
  exact funext fun z => go m [] z (by simp)

/-- **Theorem 4**, probability mass function formulation. The two
conditional PMFs at every prefix are given by their Gaussian densities.
The labels t and s denote the computed and the ideal standard deviations,
respectively. The coefficient a i is fixed independently of the path. -/
theorem sequential_gaussians_pmf (V P : Kernel ℤ) (m : ℕ)
    (t s μ μ₀ : List ℤ → ℝ) (γ ε b A : ℝ) (a : ℕ → ℝ)
    (hV : ∀ h : List ℤ, h.length < m → ∀ z,
      dens (V h) z = discreteGaussian (μ h) (1 / t h) z)
    (hP : ∀ h : List ℤ, h.length < m → ∀ z,
      dens (P h) z = discreteGaussian (μ₀ h) (1 / s h) z)
    (hγ : 1 < γ) (hb : 0 ≤ b)
    (ha : ∀ i < m, 0 ≤ a i) (hA : ∑ i ∈ Finset.range m, a i ≤ A)
    (ht : ∀ h : List ℤ, h.length < m → 127/100 ≤ t h)
    (hs : ∀ h : List ℤ, h.length < m → 0 < s h)
    (hR : ∀ h : List ℤ, h.length < m → |t h ^ 2 / s h ^ 2 - 1| ≤ ε)
    (hW : ∀ z : List ℤ, z.length = m →
      ∑ i ∈ Finset.range m, ((μ (z.take i) - μ₀ (z.take i)) / t (z.take i))^2 ≤
        b + ∑ i ∈ Finset.range m, a i * (((z.getD i 0 : ℤ) : ℝ) - μ (z.take i))^2 / t (z.take i)^2)
    (he : γ * ε ≤ 1 / 2 ^ 20) (hsmall : (γ-1)*k γ*C*A ≤ u₀) :
    let v := seqDist V m []
    let p := seqDist P m []
    v.support = {z | z.length = m} ∧ p.support = {z | z.length = m} ∧
    Summable (fun z => dens v z ^ γ * dens p z ^ (1-γ)) ∧
      renyiNatPMF γ v p ≤ (γ+1)/2 * C * (b + C*A + m*ε^2/2) := by
  intro v p
  refine ⟨support_of_positive V m ?_, support_of_positive P m ?_, ?_⟩
  · intro h hh z
    rw [hV h hh]
    exact discreteGaussian_pos (one_div_ne_zero (show 0 < t h by linarith [ht h hh]).ne') z
  · intro h hh z
    rw [hP h hh]
    exact discreteGaussian_pos (one_div_ne_zero (hs h hh).ne') z
  · -- Only the four parameter functions are read by the comparison.
    let X : Adaptive.PrefixData :=
      { S := fun _ => ∅, w := fun _ _ => 1, t := t, c := μ, s := s, c0 := μ₀ }
    have hv : dens v = seqDens (fullKernel X) m [] := seq_density V _ m hV
    have hp : dens p = seqDens X.pKernel m [] := seq_density P _ m hP
    unfold renyiNatPMF
    rw [hv, hp]
    refine sequential_gaussians X m γ ε b A a hγ hb ha hA ht hs hR ?_ he hsmall
    intro z hz
    simpa only [Adaptive.PrefixData.W, Adaptive.PrefixData.Δ, Adaptive.PrefixData.quad,
      Adaptive.PrefixData.x, X, hz, div_pow, ← mul_div_assoc] using hW z hz

end FalconQ64.Math.FullGaussian
