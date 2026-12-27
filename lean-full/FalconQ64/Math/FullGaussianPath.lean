/-
Path moments over all integer lists of a prescribed length. We bound the
conditional exponential kernels by one at every reached prefix, then use
the weighted arithmetic-geometric mean inequality on their products.
This is the normalized form of the Hölder step in Theorem 4.
-/
import FalconQ64.Math.FullGaussianStep

set_option autoImplicit false

namespace FalconQ64.Math.FullGaussian

open FalconQ64.Spec.PathDist
open FalconQ64.Math.Adaptive
noncomputable section

/-- Gaussian kernel on ℤ. The auxiliary fields S and w of PrefixData
are ignored throughout the full-support comparison. -/
def fullKernel (X : PrefixData) (h : List ℤ) : ℤ → ℝ :=
  discreteGaussian (X.c h) (1 / X.t h)

/-- Theorem 4 upper bound X in nats. -/
def bound (m : ℕ) (γ ε b A : ℝ) : ℝ :=
  (γ+1) / 2 * C * (b + C*A + m*ε^2/2)

/-- A path with a wrong length has zero density. -/
private theorem wrong_length (q : List ℤ → ℤ → ℝ) (m : ℕ) (pre z : List ℤ)
    (hl : z.length ≠ m) : seqDens q m pre z = 0 := by
  induction m generalizing pre z with
  | zero => cases z <;> simp_all [seqDens]
  | succ m ih =>
    cases z with
    | nil => rfl
    | cons y ys =>
      rw [seqDens_succ_cons, ih _ _ (by simpa using hl), mul_zero]

/-- A product of conditional subprobability densities has mass at most one.
The finite test sets here range over arbitrary sets of paths in ℤᵐ. -/
private theorem path_subprob (f : List ℤ → ℤ → ℝ) (m : ℕ)
    (h0 : ∀ h z, 0 ≤ f h z)
    (hstep : ∀ h : List ℤ, h.length < m → Summable (f h) ∧ ∑' z, f h z ≤ 1) :
    Summable (seqDens f m []) ∧ ∑' z, seqDens f m [] z ≤ 1 := by
  classical
  have hpart : ∀ n (h : List ℤ), h.length + n = m → ∀ s : Finset (List ℤ),
      ∑ z ∈ s, seqDens f n h z ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro h _ s
      have empty (z : List ℤ) : seqDens f 0 h z = if z = [] then 1 else 0 := by
        cases z <;> simp [seqDens]
      simp only [empty, Finset.sum_ite_eq']
      split_ifs <;> norm_num
    | succ n ih =>
      intro h hl s
      obtain ⟨H,T,ht⟩ := sum_list_le_heads s (seqDens f (n+1) h)
        (seqDens_nonneg f h0 _ _) rfl
      obtain ⟨sm, mass⟩ := hstep h (by omega)
      refine ht.trans ((Finset.sum_le_sum (g := f h) ?_).trans
        ((sm.sum_le_tsum H (fun z _ => h0 h z)).trans mass))
      intro z _
      simp only [seqDens_succ_cons, ← Finset.mul_sum]
      exact mul_le_of_le_one_right (h0 h z) (ih (h++[z]) (by simp; omega) T)
  have hn := seqDens_nonneg f h0 m []
  exact ⟨summable_of_sum_le hn (hpart m [] (by simp)),
    Real.tsum_le_of_sum_le hn (hpart m [] (by simp))⟩

private def pathSum (f : List ℤ → ℤ → ℝ) (z : List ℤ) : ℝ :=
  ∑ i ∈ Finset.range z.length, f (z.take i) (z.getD i 0)

private theorem path_exp (f q : List ℤ → ℤ → ℝ) (m : ℕ) (p : List ℤ)
    (hl : p.length = m)
    (h : ∀ y : List ℤ, y.length < m → ∀ z, q y z = Real.exp (f y z)) :
    seqDens q m [] p = Real.exp (pathSum f p) := by
  have prod (l pre : List ℤ) : seqDens q l.length pre l = prodAlong q pre l := by
    induction l generalizing pre with
    | nil => rfl
    | cons z zs ih =>
      rw [List.length_cons, seqDens_succ_cons, prodAlong, ih]
  rw [← hl, prod, prodAlong_eq_prod, pathSum, Real.exp_sum]
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [List.nil_append]
  apply h
  rw [List.length_take]
  exact (min_le_left _ _).trans_lt ((Finset.mem_range.mp hi).trans_eq hl)

private def expKernel (f : List ℤ → ℤ → ℝ) (h : List ℤ) (z : ℤ) : ℝ := Real.exp (f h z)

private def logKernel (q : List ℤ → ℤ → ℝ) (h : List ℤ) (z : ℤ) : ℝ := Real.log (q h z)

/-- Hölder with two normalized path products. This proof also establishes
summability of the likelihood moment before taking its logarithm. -/
private theorem path_holder (q p f g : List ℤ → ℤ → ℝ) (m : ℕ) (γ D : ℝ)
    (hγ : 1 < γ) (hD : 0 ≤ D)
    (hq : ∀ h z, 0 ≤ q h z) (hp : ∀ h z, 0 ≤ p h z)
    (hpos : ∀ h : List ℤ, h.length < m → ∀ z, 0 < q h z ∧ 0 < p h z)
    (hf : ∀ h : List ℤ, h.length < m →
      Summable (expKernel f h) ∧ ∑' z, expKernel f h z ≤ 1)
    (hg : ∀ h : List ℤ, h.length < m →
      Summable (expKernel g h) ∧ ∑' z, expKernel g h z ≤ 1)
    (hpath : ∀ z : List ℤ, z.length = m →
      γ * pathSum (logKernel q) z + (1-γ) * pathSum (logKernel p) z ≤
        (γ-1) * D + ((γ-1)/γ * pathSum f z + 1/γ * pathSum g z)) :
    Summable (fun z => seqDens q m [] z ^ γ * seqDens p m [] z ^ (1-γ)) ∧
      renyiNatT γ (seqDens q m []) (seqDens p m []) ≤ D := by
  let F := seqDens (expKernel f) m []
  let G := seqDens (expKernel g) m []
  let a := (γ-1)/γ
  let b := 1/γ
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ-1 := by linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a+b = 1 := by dsimp [a,b]; field_simp; ring
  have hnF (z) : 0 ≤ F z := seqDens_nonneg _ (fun _ _ => (Real.exp_pos _).le) _ _ _
  have hnG (z) : 0 ≤ G z := seqDens_nonneg _ (fun _ _ => (Real.exp_pos _).le) _ _ _
  obtain ⟨sf,mf⟩ : Summable F ∧ ∑' z, F z ≤ 1 :=
    path_subprob _ m (fun _ _ => (Real.exp_pos _).le) hf
  obtain ⟨sg,mg⟩ : Summable G ∧ ∑' z, G z ≤ 1 :=
    path_subprob _ m (fun _ _ => (Real.exp_pos _).le) hg
  have point (z : List ℤ) :
      seqDens q m [] z ^ γ * seqDens p m [] z ^ (1-γ) ≤
        Real.exp ((γ-1)*D) * (a * F z + b * G z) := by
    by_cases hl : z.length = m
    · have hQ := path_exp (logKernel q) q m z hl (fun h hh i =>
        (Real.exp_log (hpos h hh i).1).symm)
      have hP := path_exp (logKernel p) p m z hl (fun h hh i =>
        (Real.exp_log (hpos h hh i).2).symm)
      have hF : F z = Real.exp (pathSum f z) := path_exp f _ m z hl (fun _ _ _ => rfl)
      have hG : G z = Real.exp (pathSum g z) := path_exp g _ m z hl (fun _ _ _ => rfl)
      rw [hQ, hP, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, mul_comm _ γ,
        mul_comm _ (1-γ), hF, hG]
      refine (Real.exp_le_exp.2 (hpath z hl)).trans ?_
      rw [Real.exp_add]
      have h := convexOn_exp.2 (Set.mem_univ (pathSum f z)) (Set.mem_univ (pathSum g z)) ha hb hab
      simp only [smul_eq_mul] at h
      exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    · rw [wrong_length q m [] z hl, Real.zero_rpow hγ0.ne', zero_mul]
      exact mul_nonneg (Real.exp_pos _).le
        (add_nonneg (mul_nonneg ha (hnF z)) (mul_nonneg hb (hnG z)))
  have nonneg (z) : 0 ≤ seqDens q m [] z ^ γ * seqDens p m [] z ^ (1-γ) :=
    mul_nonneg (Real.rpow_nonneg (seqDens_nonneg q hq _ _ _) _)
      (Real.rpow_nonneg (seqDens_nonneg p hp _ _ _) _)
  have major := ((sf.mul_left a).add (sg.mul_left b)).mul_left (Real.exp ((γ-1)*D))
  have sm := Summable.of_nonneg_of_le nonneg point major
  refine ⟨sm, renyiNatT_le_of_moment hγ hD _ _ (seqDens_nonneg q hq m [])
    (seqDens_nonneg p hp m []) ((sm.tsum_le_tsum point major).trans ?_)⟩
  rw [tsum_mul_left, (sf.mul_left a).tsum_add (sg.mul_left b), tsum_mul_left, tsum_mul_left]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    ((add_le_add (mul_le_of_le_one_right ha mf) (mul_le_of_le_one_right hb mg)).trans_eq hab)

private def likelihood (X : PrefixData) (γ ε : ℝ) (h : List ℤ) (z : ℤ) : ℝ :=
  logKernel (fullKernel X) h z +
    γ * (logKernel (fullKernel X) h z - logKernel X.pKernel h z) -
    k γ * C * (X.Δ h ^ 2 + ε^2/2)

private def residual (X : PrefixData) (γ : ℝ) (a : ℕ → ℝ) (h : List ℤ) (z : ℤ) : ℝ :=
  logKernel (fullKernel X) h z +
    ((γ-1) * k γ * C) * (a h.length * X.x h z ^ 2 - C * a h.length)

private theorem normalized (f g : ℤ → ℝ) (x : ℝ)
    (heq : ∀ z, f z = Real.exp (-x) * g z)
    (sm : Summable g) (hm : ∑' z, g z ≤ Real.exp x) :
    Summable f ∧ ∑' z, f z ≤ 1 := by
  rw [funext heq, tsum_mul_left]
  exact ⟨sm.mul_left _, (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])⟩

private theorem likelihood_subprob (X : PrefixData) (h : List ℤ) (γ ε : ℝ)
    (hγ : 1 < γ) (ht : 127/100 ≤ X.t h) (hs : 0 < X.s h) (hr : |X.R h - 1| ≤ ε)
    (he : γ * ε ≤ 1 / 2 ^ 20) :
    Summable (expKernel (likelihood X γ ε) h) ∧ ∑' z, expKernel (likelihood X γ ε) h z ≤ 1 := by
  obtain ⟨sm,upper⟩ := single_draw γ ε (X.c h) (X.c0 h) (X.t h) (X.s h) hγ ht hs hr he
  have ht0 : 0 < X.t h := by linarith
  have hq (z : ℤ) : 0 < fullKernel X h z := discreteGaussian_pos (by positivity) z
  have hp (z : ℤ) : 0 < X.pKernel h z := discreteGaussian_pos (by positivity) z
  refine normalized _ _ _ ?_ sm upper
  intro z
  rw [show tiltedMass (discreteGaussian (X.c h) (1/X.t h))
        (discreteGaussian (X.c0 h) (1/X.s h)) (γ+1) z =
      tiltedMass (fullKernel X h) (X.pKernel h) (γ+1) z from rfl,
    tiltedMass_exp hq hp, ← Real.exp_add]
  unfold expKernel likelihood
  congr 1
  dsimp only [logKernel, logRatio, PrefixData.Δ]
  ring

private theorem residual_subprob (X : PrefixData) (h : List ℤ) (γ : ℝ) (a : ℕ → ℝ)
    (ht : 127/100 ≤ X.t h)
    (ha : 0 ≤ (γ-1)*k γ*C*a h.length) (hle : (γ-1)*k γ*C*a h.length ≤ u₀) :
    Summable (expKernel (residual X γ a) h) ∧ ∑' z, expKernel (residual X γ a) h z ≤ 1 := by
  obtain ⟨sm,upper⟩ := square_exp_moment (X.c h) (X.t h) _ (by linarith) ha hle
  have ht0 : 0 < X.t h := by linarith
  refine normalized _ _ _ ?_ sm upper
  intro z
  have hg : discreteGaussian (X.c h) (1/X.t h) z =
      Real.exp (logKernel (fullKernel X) h z) :=
    (Real.exp_log (discreteGaussian_pos (by positivity) z)).symm
  rw [hg, ← Real.exp_add, ← Real.exp_add]
  unfold expKernel residual
  congr 1
  unfold nu PrefixData.x
  ring

private theorem likelihood_sum (X : PrefixData) (γ ε : ℝ) (z : List ℤ) :
    pathSum (likelihood X γ ε) z =
      pathSum (logKernel (fullKernel X)) z +
        γ * (pathSum (logKernel (fullKernel X)) z - pathSum (logKernel X.pKernel) z) -
          k γ * C * (X.W z + z.length * ε^2 / 2) := by
  unfold pathSum likelihood PrefixData.W
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private theorem residual_sum (X : PrefixData) (γ : ℝ) (a : ℕ → ℝ) (z : List ℤ) :
    pathSum (residual X γ a) z =
      pathSum (logKernel (fullKernel X)) z +
        ((γ-1)*k γ*C) * (X.quad a z - C * ∑ i ∈ Finset.range z.length, a i) := by
  have hi : ∀ i ∈ Finset.range z.length, (z.take i).length = i := by
    intro i hi; rw [List.length_take, min_eq_left (Finset.mem_range.mp hi).le]
  unfold pathSum residual PrefixData.quad
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 3
  · refine Finset.sum_congr rfl fun i h => ?_
    rw [hi i h]
  · exact congrArg (C * ·) (Finset.sum_congr rfl fun i h => by rw [hi i h])

private theorem holder_algebra (m : ℕ) (γ ε b A S W Q lq lp : ℝ)
    (hγ : 1 < γ) (hS : S ≤ A) (hW : W ≤ b + Q) :
    γ*lq + (1-γ)*lp ≤
      (γ-1)*bound m γ ε b A + ((γ-1)/γ * (lq + γ*(lq-lp) - k γ*C*(W + m*ε^2/2)) +
        1/γ * (lq + ((γ-1)*k γ*C)*(Q-C*S))) := by
  have hg : 0 < γ := by linarith
  have hg' : 0 < γ-1 := by linarith
  have hc := C_pos
  let L := (γ-1)*((γ+1)/2)*C
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hle : W - Q + C*S + m*ε^2/2 ≤ b + C*A + m*ε^2/2 := by
    linarith [mul_le_mul_of_nonneg_left hS hc.le]
  calc
    _ = L * (W - Q + C*S + m*ε^2/2) + ((γ-1)/γ *
        (lq + γ*(lq-lp) - k γ*C*(W + m*ε^2/2)) +
        1/γ * (lq + ((γ-1)*k γ*C)*(Q-C*S))) := by
      unfold L k
      field_simp
      ring
    _ ≤ _ := add_le_add_left ((mul_le_mul_of_nonneg_left hle hL).trans_eq
      (by unfold L bound; ring)) _

/-- **Theorem 4 (full paper)** on every integer path of length m.
The hypotheses on transitions are needed only at prefixes of length less than m.
They impose no restriction on the integers in the prefix, on future residuals,
or on the center displacement. The first conclusion rules out a divergent
series being interpreted as a zero likelihood moment. -/
theorem sequential_gaussians (X : PrefixData) (m : ℕ) (γ ε b A : ℝ) (a : ℕ → ℝ)
    (hγ : 1 < γ) (hb : 0 ≤ b)
    (ha : ∀ i < m, 0 ≤ a i) (hA : ∑ i ∈ Finset.range m, a i ≤ A)
    (ht : ∀ h : List ℤ, h.length < m → 127/100 ≤ X.t h)
    (hs : ∀ h : List ℤ, h.length < m → 0 < X.s h)
    (hR : ∀ h : List ℤ, h.length < m → |X.R h - 1| ≤ ε)
    (hW : ∀ z : List ℤ, z.length = m → X.W z ≤ b + X.quad a z)
    (he : γ * ε ≤ 1 / 2 ^ 20) (hsmall : (γ-1)*k γ*C*A ≤ u₀) :
    Summable (fun z => seqDens (fullKernel X) m [] z ^ γ * seqDens X.pKernel m [] z ^ (1-γ)) ∧
      renyiNatT γ (seqDens (fullKernel X) m []) (seqDens X.pKernel m []) ≤ bound m γ ε b A := by
  have hc := C_pos
  have hg : 0 < γ := by linarith
  have hg' : 0 < γ-1 := by linarith
  have hk : 0 ≤ (γ-1)*k γ*C := by unfold k; positivity
  have hai : ∀ i ∈ Finset.range m, 0 ≤ a i := fun i hi => ha i (Finset.mem_range.mp hi)
  have hA0 : 0 ≤ A := (Finset.sum_nonneg hai).trans hA
  have hbnd : 0 ≤ bound m γ ε b A := by unfold bound; positivity
  refine path_holder _ _ (likelihood X γ ε) (residual X γ a) m γ _ hγ hbnd
    (fun h z => discreteGaussian_nonneg' _ _ _) (fun h z => discreteGaussian_nonneg' _ _ _)
    ?_ (fun h hl => likelihood_subprob X h γ ε hγ (ht _ hl) (hs _ hl) (hR _ hl) he) ?_ ?_
  · intro h hl z
    have ht0 : 0 < X.t h := by linarith [ht h hl]
    exact ⟨discreteGaussian_pos (one_div_ne_zero ht0.ne') _,
      discreteGaussian_pos (one_div_ne_zero (hs h hl).ne') _⟩
  · intro h hl
    have hle : a h.length ≤ A :=
      (Finset.single_le_sum hai (Finset.mem_range.mpr hl)).trans hA
    exact residual_subprob X h γ a (ht h hl) (mul_nonneg hk (ha _ hl))
      ((mul_le_mul_of_nonneg_left hle hk).trans hsmall)
  · intro z hz
    rw [likelihood_sum, residual_sum, hz]
    exact holder_algebra m γ ε b A _ _ _ _ _ hγ hA (hW z hz)

end

end FalconQ64.Math.FullGaussian
