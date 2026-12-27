/-
Both analyses use the single-draw sums below. The full-paper proof
conditions on the remaining words and applies convexity in
`Math.FullBlock.F_mixture`. The potential argument in this file
belongs to the earlier block bound.

The earlier argument exposes the reserve state in the comparison experiment.

* The comparison experiment gets the hidden state attached identically (`hiddenAt`): draw
  `z ~ g` (the Gaussian of `gaussKernel`), then `k' ~ K(h,k)(z, ·) / q_k(z)` (`hiddenStep`, an
  arbitrary normalised transition — the point mass at `k` — where `q_k(z) = 0`). Its output
  marginal is `gaussKernel` (`hiddenAt_map_fst`), so `gaussBlockDist = hiddenGaussDist` with `k`
  forgotten (`gaussBlockDist_eq`).
* One-step likelihood ratio: `K(h,k)(z,k') / hidden(z,k') = q_k(z) / g(z)` (`term_eq`).
* Per step (uniformly over admitted isigma words/centers): moment with reserve available
  `stepMoment deg β h 1 ≤ A`, its boundary prefix part `boundaryMoment deg β h 1 ≤ H`, exhausted-state moment
  `stepMoment deg β h 0 ≤ E` (`K(h,k)` for `k ≥ 1` is `K(h,1)` relabelled, `K_succ_eq`).
  Then the extended path moment is at most `reserveF A H E 128 7`, the recurrence of
  `checks/kernels/samplerzac.py::group_deltas` (`F(0,k)=1`, `F(t+1,0)=E F(t,0)`,
  `F(t+1,k)=A F(t,k)+H(F(t,k-1)-F(t,k))`), via the potential chain rule `potential_moment`.
* Data processing to the outputs (`Math.renyiNatPMF_map_le`) and the numeric hypothesis
  `F(128,7) < (1+δ)^(128(β-1))` give `DirectSigner.block_moment_bound deg β δ`
  (`block_moment_of_bounds`).

No Rust function (probability model). Python counterpart: `checks/kernels/samplerzac.py`
(`group_deltas`: `active` = `A`, `hit` = `H`, `exhausted` = `E`).
-/
import FalconQ64.Math.DirectBlockDist
import FalconQ64.Math.RenyiPath

set_option autoImplicit false

namespace FalconQ64.Math.DirectBlockMoment

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.DirectSigner FalconQ64.Spec.PathDist
open FalconQ64.Math.DirectBlockDist
open scoped ENNReal

/-! ### Definitions -/

/-- The comparison distribution of one draw (as in `DirectSigner.gaussKernel`): the discrete Gaussian at
center `c / 2^64` with reciprocal standard deviation `w / 2^64`, `h = (w, c)`. -/
noncomputable def gaussAt (h : ℕ × ℕ) : PMF ℤ :=
  Math.CandidateDist.gaussPMF ((h.2 : ℝ) / 2 ^ 64) ((h.1 : ℝ) / 2 ^ 64)

/-- The output marginal `q_k` of `K(h, k)`. -/
noncomputable def outDist (deg : Degree) (h : ℕ × ℕ) (k : ℕ) : PMF ℤ := (K deg h k).map Prod.fst

/-- One-step moment `Σ_z q_k(z)^β g(z)^(1-β)` (`k ≥ 1`: reserve available, bound `A`;
`k = 0`: exhausted, bound `E`). -/
noncomputable def stepMoment (deg : Degree) (β : ℝ) (h : ℕ × ℕ) (k : ℕ) : ℝ :=
  Math.likMoment β (dens (outDist deg h k)) (dens (gaussAt h))

/-- Boundary prefix part of the one-step moment: `Σ_z K(h,k)(z, k-1) (q_k(z)/g(z))^(β-1)` (bound `H`; it
bounds the boundary prefix part of the moment, not the boundary prefix probability). -/
noncomputable def boundaryMoment (deg : Degree) (β : ℝ) (h : ℕ × ℕ) (k : ℕ) : ℝ :=
  ∑' z : ℤ, dens (K deg h k) (z, k - 1) *
    (dens (outDist deg h k) z ^ (β - 1) * dens (gaussAt h) z ^ (1 - β))

/-- The reserve recurrence of `samplerzac.py::group_deltas`. -/
noncomputable def reserveF (A H E : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t + 1, 0 => E * reserveF A H E t 0
  | t + 1, k + 1 => A * reserveF A H E t (k + 1) + H * (reserveF A H E t k - reserveF A H E t (k + 1))

/-- The hidden transition of the comparison experiment: `k' ~ K(h,k)(z,·)/q_k(z)`, the point mass
at `k` when `q_k(z) = 0`. -/
noncomputable def hiddenStep (deg : Degree) (h : ℕ × ℕ) (k : ℕ) (z : ℤ) : PMF ℕ :=
  Math.CandidateDist.normalizeOr (fun k' => K deg h k (z, k')) k

/-- One step of the comparison experiment with the hidden state attached: `z ~ g`, then
`k' ~ hiddenStep`. -/
noncomputable def hiddenAt (deg : Degree) (h : ℕ × ℕ) (k : ℕ) : PMF (ℤ × ℕ) :=
  (gaussAt h).bind fun z => (hiddenStep deg h k z).map fun k' => (z, k')

/-- The hidden-state comparison kernel (parameters as `blockKernel`). -/
noncomputable def hiddenGaussKernel (deg : Degree) (π : Policy) : Kernel (ℤ × ℕ) := fun pre =>
  hiddenAt deg (drawParams π (pre.map Prod.fst)) (lastK pre)

/-- The comparison block with the hidden state attached. -/
noncomputable def hiddenGaussDist (deg : Degree) (π : Policy) : PMF (List (ℤ × ℕ)) :=
  seqDist (hiddenGaussKernel deg π) positions []

/-! ### The recurrence -/

theorem reserveF_props {A H E : ℝ} (hH : 0 ≤ H) (hHA : H ≤ A) (hAE : A ≤ E) : ∀ t,
    (∀ k, 0 ≤ reserveF A H E t k) ∧ (∀ k, reserveF A H E t (k + 1) ≤ reserveF A H E t k)
  | 0 => ⟨fun k => by simp [reserveF], fun k => by simp [reserveF]⟩
  | t + 1 => by
    obtain ⟨h0, hm⟩ := reserveF_props hH hHA hAE t
    have hA : 0 ≤ A := hH.trans hHA
    have hE : 0 ≤ E := hA.trans hAE
    refine ⟨fun k => ?_, fun k => ?_⟩
    · cases k with
      | zero => simp only [reserveF]; exact mul_nonneg hE (h0 0)
      | succ k =>
        simp only [reserveF]
        nlinarith [mul_nonneg (sub_nonneg.2 hHA) (h0 (k + 1)), mul_nonneg hH (h0 k)]
    · cases k with
      | zero =>
        simp only [reserveF]
        nlinarith [mul_nonneg (sub_nonneg.2 hHA) (sub_nonneg.2 (hm 0)),
          mul_nonneg (sub_nonneg.2 hAE) (h0 0)]
      | succ k =>
        simp only [reserveF]
        nlinarith [mul_nonneg (sub_nonneg.2 hHA) (sub_nonneg.2 (hm (k + 1))),
          mul_nonneg hH (sub_nonneg.2 (hm k))]

/-! ### Potential chain rule for sequential distributions -/

/-- Finite partial sums of the path moment are bounded by a potential `V` (remaining steps,
prefix) with `V 0 ≥ 1` and the one-step supermartingale inequality. -/
theorem potential_partial {α : Type} (γ : ℝ) (hγ : γ ≠ 0) (q p : List α → α → ℝ)
    (hq : ∀ h z, 0 ≤ q h z) (hp : ∀ h z, 0 ≤ p h z) (V : ℕ → List α → ℝ)
    (hV : ∀ pre, 1 ≤ V 0 pre)
    (hstep : ∀ t pre (s : Finset α),
      ∑ a ∈ s, q pre a ^ γ * p pre a ^ (1 - γ) * V t (pre ++ [a]) ≤ V (t + 1) pre) :
    ∀ (m : ℕ) (pre : List α) (s : Finset (List α)),
      ∑ x ∈ s, seqDens q m pre x ^ γ * seqDens p m pre x ^ (1 - γ) ≤ V m pre := by
  classical
  intro m
  induction m with
  | zero =>
    intro pre s
    have hF : ∀ x : List α, seqDens q 0 pre x ^ γ * seqDens p 0 pre x ^ (1 - γ) =
        if x = [] then 1 else 0 := by
      intro x
      cases x with
      | nil => simp [seqDens]
      | cons z zs => simp [seqDens, Real.zero_rpow hγ]
    simp only [hF, Finset.sum_ite_eq']
    split_ifs
    · exact hV pre
    · exact zero_le_one.trans (hV pre)
  | succ m ih =>
    intro pre s
    have hF0 : ∀ x, 0 ≤ seqDens q (m + 1) pre x ^ γ * seqDens p (m + 1) pre x ^ (1 - γ) :=
      fun x => mul_nonneg (Real.rpow_nonneg (seqDens_nonneg q hq _ _ _) _)
        (Real.rpow_nonneg (seqDens_nonneg p hp _ _ _) _)
    have hnil : seqDens q (m + 1) pre [] ^ γ * seqDens p (m + 1) pre [] ^ (1 - γ) = 0 := by
      simp [seqDens, Real.zero_rpow hγ]
    obtain ⟨H, T, hHT⟩ := Math.sum_list_le_heads s _ hF0 hnil
    have hcons : ∀ z zs, seqDens q (m + 1) pre (z :: zs) ^ γ *
        seqDens p (m + 1) pre (z :: zs) ^ (1 - γ) =
        (q pre z ^ γ * p pre z ^ (1 - γ)) *
          (seqDens q m (pre ++ [z]) zs ^ γ * seqDens p m (pre ++ [z]) zs ^ (1 - γ)) := by
      intro z zs
      rw [seqDens_succ_cons, seqDens_succ_cons,
        Real.mul_rpow (hq _ _) (seqDens_nonneg q hq _ _ _),
        Real.mul_rpow (hp _ _) (seqDens_nonneg p hp _ _ _)]
      ring
    calc ∑ x ∈ s, seqDens q (m + 1) pre x ^ γ * seqDens p (m + 1) pre x ^ (1 - γ)
        ≤ ∑ z ∈ H, ∑ zs ∈ T, seqDens q (m + 1) pre (z :: zs) ^ γ *
            seqDens p (m + 1) pre (z :: zs) ^ (1 - γ) := hHT
      _ ≤ ∑ z ∈ H, q pre z ^ γ * p pre z ^ (1 - γ) * V m (pre ++ [z]) := by
          refine Finset.sum_le_sum fun z _ => ?_
          simp only [hcons, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (ih (pre ++ [z]) T)
            (mul_nonneg (Real.rpow_nonneg (hq _ _) _) (Real.rpow_nonneg (hp _ _) _))
      _ ≤ V (m + 1) pre := hstep m pre H

/-- Potential chain rule: summability and the bound of the path moment. -/
theorem potential_moment {α : Type} (γ : ℝ) (hγ : γ ≠ 0) (q p : List α → α → ℝ)
    (hq : ∀ h z, 0 ≤ q h z) (hp : ∀ h z, 0 ≤ p h z) (V : ℕ → List α → ℝ)
    (hV : ∀ pre, 1 ≤ V 0 pre)
    (hstep : ∀ t pre (s : Finset α),
      ∑ a ∈ s, q pre a ^ γ * p pre a ^ (1 - γ) * V t (pre ++ [a]) ≤ V (t + 1) pre)
    (m : ℕ) (pre : List α) :
    Summable (fun x => seqDens q m pre x ^ γ * seqDens p m pre x ^ (1 - γ)) ∧
      Math.likMoment γ (seqDens q m pre) (seqDens p m pre) ≤ V m pre := by
  have hpart := potential_partial γ hγ q p hq hp V hV hstep m pre
  have hF0 : ∀ x, 0 ≤ seqDens q m pre x ^ γ * seqDens p m pre x ^ (1 - γ) :=
    fun x => mul_nonneg (Real.rpow_nonneg (seqDens_nonneg q hq _ _ _) _)
      (Real.rpow_nonneg (seqDens_nonneg p hp _ _ _) _)
  have hV0 : 0 ≤ V m pre := by simpa using hpart ∅
  exact ⟨summable_of_sum_le hF0 hpart, tsum_le_of_sum_le' hV0 hpart⟩

/-- Support of sequential distributions is monotone in the kernels' supports. -/
theorem seqDist_ne_zero_mono {α : Type} (κ κ' : Kernel α)
    (h : ∀ pre a, κ pre a ≠ 0 → κ' pre a ≠ 0) :
    ∀ (m : ℕ) (pre x : List α), seqDist κ m pre x ≠ 0 → seqDist κ' m pre x ≠ 0
  | 0, pre, x, hx => by rw [seqDist_zero_apply] at hx ⊢; exact hx
  | m + 1, pre, [], hx => absurd (seqDist_nil κ m pre) hx
  | m + 1, pre, z :: zs, hx => by
    rw [seqDist_apply] at hx ⊢
    exact mul_ne_zero (h _ _ (left_ne_zero_of_mul hx))
      (seqDist_ne_zero_mono κ κ' h m _ _ (right_ne_zero_of_mul hx))

/-- Forgetting the hidden component commutes with sequential composition when the kernels'
first marginals agree. -/
theorem seqDist_map_fst {α β : Type} (κh : Kernel (α × β)) (κ : Kernel α)
    (hκ : ∀ pre, (κh pre).map Prod.fst = κ (pre.map Prod.fst)) :
    ∀ (m : ℕ) (pre : List (α × β)),
      (seqDist κh m pre).map (List.map Prod.fst) = seqDist κ m (pre.map Prod.fst)
  | 0, pre => by simp [seqDist, PMF.pure_map]
  | m + 1, pre => by
    simp only [seqDist]
    rw [PMF.map_bind]
    have e : ∀ a : α × β, ((seqDist κh m (pre ++ [a])).map (List.cons a)).map (List.map Prod.fst) =
        (seqDist κ m (pre.map Prod.fst ++ [a.1])).map (List.cons a.1) := by
      intro a
      rw [PMF.map_comp]
      have e1 : (List.map Prod.fst ∘ List.cons a) = List.cons a.1 ∘ List.map Prod.fst := by
        funext l; simp
      rw [e1, ← PMF.map_comp, seqDist_map_fst κh κ hκ m (pre ++ [a])]
      simp
    simp only [e]
    rw [← hκ pre, PMF.bind_map]
    rfl

/-! ### One step: the kernel `K` and the hidden comparison step -/

theorem outDist_apply_eq (deg : Degree) (h : ℕ × ℕ) (k : ℕ) (z : ℤ) : outDist deg h k z = ∑' k', K deg h k (z, k') := by
  rw [outDist, PMF.map_apply]
  rw [tsum_prod']
  rw [tsum_eq_single z]
  · simp
  · intro z' hz'
    simp [Ne.symm hz']

theorem K_le_outDist (deg : Degree) (h : ℕ × ℕ) (k : ℕ) (z : ℤ) (k' : ℕ) : K deg h k (z, k') ≤ outDist deg h k z := by
  rw [outDist_apply_eq]
  exact le_tsum (fun k'' => K deg h k (z, k'')) k'

/-- Support of `K`: outputs come from `oneCore`, and `k` stays or decreases by one. -/
theorem K_mem_support (deg : Degree) (h : ℕ × ℕ) (k : ℕ) (a : ℤ × ℕ) (ha : a ∈ (K deg h k).support) :
    (∃ x s : ℕ, a.1 = (oneCore deg h.2 x (scaledSquareOf h.1) (scaleOf h.1) s).1) ∧
      (a.2 = k ∨ a.2 + 1 = k) := by
  unfold K at ha
  split_ifs at ha with hk
  · rw [PMF.support_map] at ha
    obtain ⟨x, -, rfl⟩ := ha
    exact ⟨⟨x, reserveSentinel, rfl⟩, Or.inl hk.symm⟩
  · rw [PMF.support_map] at ha
    obtain ⟨ps, -, rfl⟩ := ha
    refine ⟨⟨ps.1, ps.2, rfl⟩, ?_⟩
    dsimp only
    split <;> omega

theorem dens_ne_zero_mem {α : Type} (μ : PMF α) (a : α) (h : dens μ a ≠ 0) : a ∈ μ.support :=
  (Math.dens_ne_zero_iff μ a).1 h

theorem K_fst_mem (deg : Degree) (h : ℕ × ℕ) (hc : h.2 < 2 ^ 64) (k : ℕ) (a : ℤ × ℕ) (ha : dens (K deg h k) a ≠ 0) :
    a.1 ∈ Finset.Icc (-18 : ℤ) 19 := by
  obtain ⟨⟨x, s, hx⟩, -⟩ := K_mem_support deg h k a (dens_ne_zero_mem _ _ ha)
  have := oneCore_out_mem deg h.2 x (scaledSquareOf h.1) (scaleOf h.1) s hc
  rw [Finset.mem_Icc, hx]
  exact this

theorem K_snd (deg : Degree) (h : ℕ × ℕ) (k : ℕ) (a : ℤ × ℕ) (ha : dens (K deg h k) a ≠ 0) :
    a.2 = k ∨ a.2 + 1 = k :=
  (K_mem_support deg h k a (dens_ne_zero_mem _ _ ha)).2

theorem outDist_mem (deg : Degree) (h : ℕ × ℕ) (hc : h.2 < 2 ^ 64) (k : ℕ) (z : ℤ) (hz : dens (outDist deg h k) z ≠ 0) :
    z ∈ Finset.Icc (-18 : ℤ) 19 := by
  have hs := dens_ne_zero_mem _ _ hz
  rw [outDist, PMF.support_map] at hs
  obtain ⟨a, ha, rfl⟩ := hs
  exact K_fst_mem deg h hc k a ((Math.dens_ne_zero_iff _ _).2 ha)

/-- The hidden comparison step at a point where `q_k(z) > 0`. -/
theorem hiddenAt_apply (deg : Degree) (h : ℕ × ℕ) (k : ℕ) (z : ℤ) (k' : ℕ) (hq : outDist deg h k z ≠ 0) :
    hiddenAt deg h k (z, k') = gaussAt h z * (K deg h k (z, k') * (outDist deg h k z)⁻¹) := by
  unfold hiddenAt
  rw [PMF.bind_apply, tsum_eq_single z]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single k']
    · rw [ite_eq_left rfl]
      have hsum : (∑' k'', K deg h k (z, k'')) = outDist deg h k z := (outDist_apply_eq deg h k z).symm
      have hc : (∑' k'', K deg h k (z, k'')) ≠ 0 ∧ (∑' k'', K deg h k (z, k'')) ≠ ⊤ :=
        ⟨hsum ▸ hq, hsum ▸ PMF.apply_ne_top _ _⟩
      unfold hiddenStep Math.CandidateDist.normalizeOr
      rw [dite_eq_left hc, PMF.normalize_apply, hsum]
    · intro b hb
      rw [ite_eq_right]
      intro he
      exact hb (Prod.mk.inj he).2.symm
  · intro z' hz'
    rw [PMF.map_apply]
    have : ∀ b, (z, k') ≠ (z', b) := fun b he => hz' (Prod.mk.inj he).1.symm
    simp [this]

theorem hiddenAt_ne_zero (deg : Degree) (h : ℕ × ℕ) (k : ℕ) (a : ℤ × ℕ) (hg : gaussAt h a.1 ≠ 0)
    (hK : K deg h k a ≠ 0) : hiddenAt deg h k a ≠ 0 := by
  obtain ⟨z, k'⟩ := a
  have hq : outDist deg h k z ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hK) (K_le_outDist _ _ _ _ _))
  rw [hiddenAt_apply deg h k z k' hq]
  exact mul_ne_zero hg (mul_ne_zero hK (ENNReal.inv_ne_zero.2 (PMF.apply_ne_top _ _)))

/-- Output marginal of the hidden comparison step: the Gaussian. -/
theorem hiddenAt_map_fst (deg : Degree) (h : ℕ × ℕ) (k : ℕ) : (hiddenAt deg h k).map Prod.fst = gaussAt h := by
  unfold hiddenAt
  rw [PMF.map_bind]
  have e : ∀ z, ((hiddenStep deg h k z).map fun k' => (z, k')).map Prod.fst = PMF.pure z := by
    intro z
    rw [PMF.map_comp]
    exact PMF.map_const _ z
  simp only [e]
  exact PMF.bind_pure _

theorem term_real {Kr qr gr β : ℝ} (hK : 0 < Kr) (hq : 0 < qr) (hg : 0 < gr) :
    Kr ^ β * (gr * (Kr * qr⁻¹)) ^ (1 - β) = Kr * (qr ^ (β - 1) * gr ^ (1 - β)) := by
  rw [Real.mul_rpow hg.le (mul_nonneg hK.le (inv_nonneg.2 hq.le)),
    Real.mul_rpow hK.le (inv_nonneg.2 hq.le), Real.inv_rpow hq.le,
    show β - 1 = -(1 - β) by ring, Real.rpow_neg hq.le]
  have h1 : Kr ^ β * Kr ^ (1 - β) = Kr := by
    rw [← Real.rpow_add hK]
    simp
  calc Kr ^ β * (gr ^ (1 - β) * (Kr ^ (1 - β) * (qr ^ (1 - β))⁻¹))
      = (Kr ^ β * Kr ^ (1 - β)) * ((qr ^ (1 - β))⁻¹ * gr ^ (1 - β)) := by ring
    _ = Kr * ((qr ^ (1 - β))⁻¹ * gr ^ (1 - β)) := by rw [h1]

/-- **One-step likelihood ratio**: `K^β hidden^(1-β) = K · (q_k/g)^(β-1)`. -/
theorem term_eq (deg : Degree) (h : ℕ × ℕ) (k : ℕ) (β : ℝ) (hβ : 1 < β) (a : ℤ × ℕ) (hg : gaussAt h a.1 ≠ 0) :
    dens (K deg h k) a ^ β * dens (hiddenAt deg h k) a ^ (1 - β) =
      dens (K deg h k) a * (dens (outDist deg h k) a.1 ^ (β - 1) * dens (gaussAt h) a.1 ^ (1 - β)) := by
  by_cases hK : K deg h k a = 0
  · simp [dens, hK, Real.zero_rpow (by linarith : β ≠ 0)]
  · obtain ⟨z, k'⟩ := a
    have hle := K_le_outDist deg h k z k'
    have hq : outDist deg h k z ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hK) hle)
    have hKr : 0 < dens (K deg h k) (z, k') := ENNReal.toReal_pos hK (PMF.apply_ne_top _ _)
    have hqr : 0 < dens (outDist deg h k) z := ENNReal.toReal_pos hq (PMF.apply_ne_top _ _)
    have hgr : 0 < dens (gaussAt h) z := ENNReal.toReal_pos hg (PMF.apply_ne_top _ _)
    have hd : dens (hiddenAt deg h k) (z, k') =
        dens (gaussAt h) z * (dens (K deg h k) (z, k') * (dens (outDist deg h k) z)⁻¹) := by
      simp only [dens, hiddenAt_apply deg h k z k' hq, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [hd]
    exact term_real hKr hqr hgr

/-- Partial fibre sums of a joint distribution are bounded by the first marginal. -/
theorem fiber_le (μ : PMF (ℤ × ℕ)) (z : ℤ) (u : Finset (ℤ × ℕ)) :
    ∑ a ∈ u.filter (fun a => a.1 = z), dens μ a ≤ dens (μ.map Prod.fst) z := by
  unfold dens
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a)]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.map_apply]
  calc ∑ a ∈ u.filter (fun a => a.1 = z), μ a
      = ∑ a ∈ u.filter (fun a => a.1 = z), (if z = a.1 then μ a else 0) :=
        Finset.sum_congr rfl fun a ha => by rw [ite_eq_left (Finset.mem_filter.1 ha).2.symm]
    _ ≤ _ := (sum_le_tsum _).trans (le_of_eq (tsum_congr fun a => by congr))

/-! ### `K(h, k)` for `k ≥ 1` is `K(h, 1)` relabelled -/

theorem K_succ_eq (deg : Degree) (h : ℕ × ℕ) (k₀ : ℕ) : K deg h (k₀ + 1) = (K deg h 1).map fun a => (a.1, a.2 + k₀) := by
  rw [K, ite_eq_right (Nat.succ_ne_zero k₀), K, ite_eq_right one_ne_zero, PMF.map_comp]
  congr 1
  funext ps
  by_cases ht : (oneCore deg h.2 ps.1 (scaledSquareOf h.1) (scaleOf h.1) ps.2).2 = true
  · simp [ht]
  · simp [ht]
    omega

theorem outDist_succ (deg : Degree) (h : ℕ × ℕ) (k₀ : ℕ) : outDist deg h (k₀ + 1) = outDist deg h 1 := by
  rw [outDist, K_succ_eq, PMF.map_comp]
  rfl

theorem K_succ_boundary (deg : Degree) (h : ℕ × ℕ) (k₀ : ℕ) (z : ℤ) : K deg h (k₀ + 1) (z, k₀) = K deg h 1 (z, 0) := by
  rw [K_succ_eq, PMF.map_apply, tsum_eq_single (z, 0)]
  · simp
  · intro a ha
    have : (z, k₀) ≠ (a.1, a.2 + k₀) := by
      intro he
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      exact ha (Prod.ext h1.symm (by simp; omega))
    simp [this]

theorem stepMoment_succ (deg : Degree) (β : ℝ) (h : ℕ × ℕ) (k₀ : ℕ) :
    stepMoment deg β h (k₀ + 1) = stepMoment deg β h 1 := by
  simp only [stepMoment, outDist_succ]

theorem boundaryMoment_succ (deg : Degree) (β : ℝ) (h : ℕ × ℕ) (k₀ : ℕ) :
    boundaryMoment deg β h (k₀ + 1) = boundaryMoment deg β h 1 := by
  unfold boundaryMoment
  congr 1
  funext z
  simp only [dens, Nat.add_sub_cancel, Nat.sub_self, K_succ_boundary, outDist_succ]

/-! ### The one-step potential inequality -/

/-- A finite sum of the output likelihood factors at an arbitrary reserve size. -/
theorem step_sum_le {β : ℝ} (hβ : 1 < β) (deg : Degree) (h : ℕ × ℕ) (k : ℕ)
    (hc : h.2 < 2 ^ 64) (s : Finset (ℤ × ℕ)) :
    let ρ : ℤ → ℝ := fun z => dens (outDist deg h k) z ^ (β - 1) * dens (gaussAt h) z ^ (1 - β)
    ∑ a ∈ s, dens (K deg h k) a * ρ a.1 ≤ stepMoment deg β h k := by
  classical
  dsimp only
  have hβ0 : β ≠ 0 := by linarith
  set ρ : ℤ → ℝ := fun z => dens (outDist deg h k) z ^ (β - 1) * dens (gaussAt h) z ^ (1 - β) with hρ
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  -- summability (outputs lie in `[-18, 19]`)
  have hqq : ∀ x : ℝ, 0 ≤ x → x * x ^ (β - 1) = x ^ β := by
    intro x hx
    have := Real.rpow_add' hx (show (1 : ℝ) + (β - 1) ≠ 0 by linarith)
    rw [Real.rpow_one, show 1 + (β - 1) = β by ring] at this
    exact this.symm
  have hsM : Summable fun z => dens (outDist deg h k) z ^ β * dens (gaussAt h) z ^ (1 - β) := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (-18 : ℤ) 19)
    intro z hz
    have h0 : dens (outDist deg h k) z = 0 := by
      by_contra hne; exact hz (outDist_mem deg h hc k z hne)
    simp [h0, Real.zero_rpow hβ0]
  -- the full sum is below the one-step moment
  have hM : ∑ a ∈ s, dens (K deg h k) a * ρ a.1 ≤ stepMoment deg β h k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := s.image Prod.fst)
      (fun a ha => Finset.mem_image_of_mem _ ha)]
    calc ∑ z ∈ s.image Prod.fst, ∑ a ∈ s.filter (fun a => a.1 = z), dens (K deg h k) a * ρ a.1
        = ∑ z ∈ s.image Prod.fst, (∑ a ∈ s.filter (fun a => a.1 = z), dens (K deg h k) a) * ρ z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.1 ha).2]
      _ ≤ ∑ z ∈ s.image Prod.fst, dens (outDist deg h k) z * ρ z :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (fiber_le _ z s) (hρ0 z)
      _ = ∑ z ∈ s.image Prod.fst, dens (outDist deg h k) z ^ β * dens (gaussAt h) z ^ (1 - β) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hρ, ← mul_assoc, hqq (dens (outDist deg h k) z) ENNReal.toReal_nonneg]
      _ ≤ stepMoment deg β h k := hsM.sum_le_tsum _ (fun z _ => mul_nonneg
          (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  exact hM

/-- The same finite sum restricted to requests. -/
theorem request_sum_le (β : ℝ) (deg : Degree) (h : ℕ × ℕ) (k₀ : ℕ)
    (hc : h.2 < 2 ^ 64) (s : Finset (ℤ × ℕ)) :
    let ρ : ℤ → ℝ := fun z => dens (outDist deg h (k₀ + 1)) z ^ (β - 1) * dens (gaussAt h) z ^ (1 - β)
    ∑ a ∈ s.filter (fun a => a.2 = k₀), dens (K deg h (k₀ + 1)) a * ρ a.1 ≤
      boundaryMoment deg β h (k₀ + 1) := by
  classical
  dsimp only
  set ρ : ℤ → ℝ := fun z => dens (outDist deg h (k₀ + 1)) z ^ (β - 1) * dens (gaussAt h) z ^ (1 - β) with hρ
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hsT : Summable fun z => dens (K deg h (k₀ + 1)) (z, k₀) * ρ z := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (-18 : ℤ) 19)
    intro z hz
    have h0 : dens (K deg h (k₀ + 1)) (z, k₀) = 0 := by
      by_contra hne; exact hz (K_fst_mem deg h hc _ (z, k₀) hne)
    simp [h0]
  have hTs : ∑ a ∈ s.filter (fun a => a.2 = k₀), dens (K deg h (k₀ + 1)) a * ρ a.1 ≤
      boundaryMoment deg β h (k₀ + 1) := by
    have e : ∑ a ∈ s.filter (fun a => a.2 = k₀), dens (K deg h (k₀ + 1)) a * ρ a.1 =
        ∑ z ∈ (s.filter (fun a => a.2 = k₀)).image Prod.fst, dens (K deg h (k₀ + 1)) (z, k₀) * ρ z := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨z, k'⟩ := a
        have h2 : k' = k₀ := (Finset.mem_filter.1 ha).2
        subst h2
        rfl
      · intro x hx y hy hxy
        exact Prod.ext hxy ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm)
    rw [e]
    have ht : boundaryMoment deg β h (k₀ + 1) = ∑' z, dens (K deg h (k₀ + 1)) (z, k₀) * ρ z := by
      simp only [boundaryMoment, Nat.add_sub_cancel, hρ]
    rw [ht]
    exact hsT.sum_le_tsum _ (fun z _ => mul_nonneg ENNReal.toReal_nonneg (hρ0 z))
  exact hTs

theorem step_bound {β A H E : ℝ} (hβ : 1 < β) (hH : 0 ≤ H) (hHA : H ≤ A) (hAE : A ≤ E)
    (deg : Degree) (h : ℕ × ℕ) (k : ℕ) (hc : h.2 < 2 ^ 64) (hg : ∀ z, gaussAt h z ≠ 0)
    (hA : stepMoment deg β h 1 ≤ A) (hT : boundaryMoment deg β h 1 ≤ H) (hE : stepMoment deg β h 0 ≤ E)
    (t : ℕ) (s : Finset (ℤ × ℕ)) :
    ∑ a ∈ s, dens (K deg h k) a ^ β * dens (hiddenAt deg h k) a ^ (1 - β) * reserveF A H E t a.2 ≤
      reserveF A H E (t + 1) k := by
  classical
  obtain ⟨hF0, hFm⟩ := reserveF_props hH hHA hAE t
  set ρ : ℤ → ℝ := fun z => dens (outDist deg h k) z ^ (β - 1) * dens (gaussAt h) z ^ (1 - β)
  have hterm : ∀ a : ℤ × ℕ, dens (K deg h k) a ^ β * dens (hiddenAt deg h k) a ^ (1 - β) =
      dens (K deg h k) a * ρ a.1 := fun a => term_eq deg h k β hβ a (hg a.1)
  simp only [hterm]
  have hM := step_sum_le hβ deg h k hc s
  cases k with
  | zero =>
    have e : ∀ a ∈ s, dens (K deg h 0) a * ρ a.1 * reserveF A H E t a.2 =
        dens (K deg h 0) a * ρ a.1 * reserveF A H E t 0 := by
      intro a _
      by_cases ha : dens (K deg h 0) a = 0
      · simp [ha]
      · have : a.2 = 0 := by rcases K_snd deg h 0 a ha with h1 | h1 <;> omega
        rw [this]
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
    calc (∑ a ∈ s, dens (K deg h 0) a * ρ a.1) * reserveF A H E t 0
        ≤ stepMoment deg β h 0 * reserveF A H E t 0 := mul_le_mul_of_nonneg_right hM (hF0 0)
      _ ≤ E * reserveF A H E t 0 := mul_le_mul_of_nonneg_right hE (hF0 0)
      _ = reserveF A H E (t + 1) 0 := rfl
  | succ k₀ =>
    have hTs := request_sum_le β deg h k₀ hc s
    have e : ∀ a ∈ s, dens (K deg h (k₀ + 1)) a * ρ a.1 * reserveF A H E t a.2 =
        dens (K deg h (k₀ + 1)) a * ρ a.1 * reserveF A H E t (k₀ + 1) +
          (if a.2 = k₀ then dens (K deg h (k₀ + 1)) a * ρ a.1 else 0) *
            (reserveF A H E t k₀ - reserveF A H E t (k₀ + 1)) := by
      intro a _
      by_cases ha : dens (K deg h (k₀ + 1)) a = 0
      · simp [ha]
      · rcases K_snd deg h (k₀ + 1) a ha with h1 | h1
        · rw [h1, ite_eq_right (by omega)]
          ring
        · have h2 : a.2 = k₀ := by omega
          rw [h2, ite_eq_left rfl]
          ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.sum_filter]
    have hd : 0 ≤ reserveF A H E t k₀ - reserveF A H E t (k₀ + 1) := sub_nonneg.2 (hFm k₀)
    rw [stepMoment_succ] at hM
    rw [boundaryMoment_succ] at hTs
    calc (∑ a ∈ s, dens (K deg h (k₀ + 1)) a * ρ a.1) * reserveF A H E t (k₀ + 1) +
          (∑ a ∈ s.filter (fun a => a.2 = k₀), dens (K deg h (k₀ + 1)) a * ρ a.1) *
            (reserveF A H E t k₀ - reserveF A H E t (k₀ + 1))
        ≤ stepMoment deg β h 1 * reserveF A H E t (k₀ + 1) +
            boundaryMoment deg β h 1 * (reserveF A H E t k₀ - reserveF A H E t (k₀ + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_right hM (hF0 _)) (mul_le_mul_of_nonneg_right hTs hd)
      _ ≤ A * reserveF A H E t (k₀ + 1) + H * (reserveF A H E t k₀ - reserveF A H E t (k₀ + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_right hA (hF0 _)) (mul_le_mul_of_nonneg_right hT hd)
      _ = reserveF A H E (t + 1) (k₀ + 1) := rfl

/-! ### The block -/

theorem drawParams_admitted {deg : Degree} {π : Policy} (hπ : PolicyAdmitted deg π)
    (prev : List ℤ) :
    (isigmaBounds deg).1 ≤ (drawParams π prev).1 ∧
      (drawParams π prev).1 ≤ (isigmaBounds deg).2 ∧ (drawParams π prev).2 < 2 ^ 64 := by
  obtain ⟨h1, h2, h3, h4⟩ := hπ (prev.take (prev.length - prev.length % 2))
  unfold drawParams
  refine ⟨h1, h2, ?_⟩
  dsimp only
  split_ifs
  · exact h3
  · exact h4

theorem isigmaBounds_pos (deg : Degree) : 0 < (isigmaBounds deg).1 := by
  cases deg <;> norm_num [isigmaBounds]

theorem gaussAt_ne_zero (h : ℕ × ℕ) (hw : 0 < h.1) (z : ℤ) : gaussAt h z ≠ 0 := by
  have hv : ((h.1 : ℝ) / 2 ^ 64) ≠ 0 := by
    have : (0 : ℝ) < h.1 := by exact_mod_cast hw
    positivity
  exact (PMF.mem_support_iff _ _).1 (Math.CandidateDist.k4_gaussPMF_support _ _ hv z)

theorem blockKernel_eq (deg : Degree) (π : Policy) (pre : List (ℤ × ℕ)) :
    blockKernel deg π pre = K deg (drawParams π (pre.map Prod.fst)) (lastK pre) := rfl

theorem hiddenGaussKernel_eq (deg : Degree) (π : Policy) (pre : List (ℤ × ℕ)) :
    hiddenGaussKernel deg π pre = hiddenAt deg (drawParams π (pre.map Prod.fst)) (lastK pre) := rfl

theorem hiddenGaussKernel_map_fst (deg : Degree) (π : Policy) (pre : List (ℤ × ℕ)) :
    (hiddenGaussKernel deg π pre).map Prod.fst = gaussKernel π (pre.map Prod.fst) :=
  hiddenAt_map_fst _ _ _

/-- The comparison block is the hidden-state comparison block with `k` forgotten. -/
theorem gaussBlockDist_eq (deg : Degree) (π : Policy) :
    gaussBlockDist π = (hiddenGaussDist deg π).map (List.map Prod.fst) :=
  (seqDist_map_fst (hiddenGaussKernel deg π) (gaussKernel π) (hiddenGaussKernel_map_fst deg π) positions
    []).symm

/-- **The abstract block moment theorem** (`block_moment_of_bounds`): per-step bounds `A` (moment
with a reserve word available), `H` (its boundary prefix part), `E` (exhausted moment), uniformly over admitted
isigma words and center words, and the numeric fact `F(128,7) < (1+δ)^(128(β-1))` give the
statement `block_moment_bound deg β δ`. -/
theorem block_moment_of_bounds (deg : Degree) {β δ A H E : ℝ} (hβ : 1 < β) (hδ : 0 < δ)
    (hH : 0 ≤ H) (hHA : H ≤ A) (hAE : A ≤ E)
    (hA : ∀ w c : ℕ, (isigmaBounds deg).1 ≤ w → w ≤ (isigmaBounds deg).2 →
      c < 2 ^ 64 → stepMoment deg β (w, c) 1 ≤ A)
    (hT : ∀ w c : ℕ, (isigmaBounds deg).1 ≤ w → w ≤ (isigmaBounds deg).2 →
      c < 2 ^ 64 → boundaryMoment deg β (w, c) 1 ≤ H)
    (hE : ∀ w c : ℕ, (isigmaBounds deg).1 ≤ w → w ≤ (isigmaBounds deg).2 →
      c < 2 ^ 64 → stepMoment deg β (w, c) 0 ≤ E)
    (hF : reserveF A H E 128 7 < (1 + δ) ^ ((128 : ℝ) * (β - 1))) :
    block_moment_bound deg β δ := by
  intro π hπ
  have hβ0 : β ≠ 0 := by linarith
  have hg : ∀ (pre : List (ℤ × ℕ)) z, gaussAt (drawParams π (pre.map Prod.fst)) z ≠ 0 :=
    fun pre z => gaussAt_ne_zero _
      (lt_of_lt_of_le (isigmaBounds_pos deg) (drawParams_admitted hπ _).1) z
  have hstep : ∀ t (pre : List (ℤ × ℕ)) (s : Finset (ℤ × ℕ)),
      ∑ a ∈ s, dens (blockKernel deg π pre) a ^ β * dens (hiddenGaussKernel deg π pre) a ^ (1 - β) *
        reserveF A H E t (lastK (pre ++ [a])) ≤ reserveF A H E (t + 1) (lastK pre) := by
    intro t pre s
    simp only [lastK_append]
    obtain ⟨h1, h2, h3⟩ := drawParams_admitted hπ (pre.map Prod.fst)
    rw [blockKernel_eq, hiddenGaussKernel_eq]
    exact step_bound hβ hH hHA hAE deg _ (lastK pre) h3 (hg pre) (hA _ _ h1 h2 h3) (hT _ _ h1 h2 h3)
      (hE _ _ h1 h2 h3) t s
  have hmom := potential_moment β hβ0 (fun pre => dens (blockKernel deg π pre))
    (fun pre => dens (hiddenGaussKernel deg π pre)) (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ _ => ENNReal.toReal_nonneg) (fun t pre => reserveF A H E t (lastK pre))
    (fun pre => le_of_eq (by simp [reserveF])) hstep 128 []
  have hk7 : lastK ([] : List (ℤ × ℕ)) = 7 := rfl
  rw [hk7] at hmom
  have hQd : dens (seqDist (blockKernel deg π) 128 []) =
      seqDens (fun h => dens (blockKernel deg π h)) 128 [] := Math.seqDist_dens_eq _ _ _
  have hGd : dens (seqDist (hiddenGaussKernel deg π) 128 []) =
      seqDens (fun h => dens (hiddenGaussKernel deg π h)) 128 [] := Math.seqDist_dens_eq _ _ _
  have hs : Summable fun x => dens (seqDist (blockKernel deg π) 128 []) x ^ β *
      dens (seqDist (hiddenGaussKernel deg π) 128 []) x ^ (1 - β) := by
    rw [hQd, hGd]; exact hmom.1
  have hmomQ : Math.likMoment β (dens (seqDist (blockKernel deg π) 128 []))
      (dens (seqDist (hiddenGaussKernel deg π) 128 [])) ≤ reserveF A H E 128 7 := by
    rw [hQd, hGd]; exact hmom.2
  have hac : (seqDist (blockKernel deg π) 128 []).support ⊆ (seqDist (hiddenGaussKernel deg π) 128 []).support := by
    intro x hx
    rw [PMF.mem_support_iff] at hx ⊢
    refine seqDist_ne_zero_mono _ _ (fun pre a ha => ?_) 128 [] x hx
    rw [blockKernel_eq] at ha
    rw [hiddenGaussKernel_eq]
    exact hiddenAt_ne_zero deg (drawParams π (pre.map Prod.fst)) (lastK pre) a (hg pre a.1) ha
  have hdp := Math.renyiNatPMF_map_le hβ (List.map Prod.fst) _ _ hac hs
  have hbl : blockDist deg π = (seqDist (blockKernel deg π) 128 []).map (List.map Prod.fst) := rfl
  have hgl : gaussBlockDist π = (seqDist (hiddenGaussKernel deg π) 128 []).map (List.map Prod.fst) :=
    gaussBlockDist_eq deg π
  rw [← hbl, ← hgl] at hdp
  have hpos : 0 < Math.likMoment β (dens (seqDist (blockKernel deg π) 128 []))
      (dens (seqDist (hiddenGaussKernel deg π) 128 [])) :=
    Math.likMoment_pos hβ _ _ (Math.dens_isProb _) (Math.dens_isProb _).nonneg
      (Math.absCont_of_support _ _ hac) hs
  have hF0 : 0 < reserveF A H E 128 7 := lt_of_lt_of_le hpos hmomQ
  have hlog1 := Real.log_le_log hpos hmomQ
  have hlog2 : Real.log (reserveF A H E 128 7) < 128 * (β - 1) * Real.log (1 + δ) := by
    have := Real.log_lt_log hF0 hF
    rwa [Real.log_rpow (by linarith)] at this
  have hD : Math.renyiNatPMF β (seqDist (blockKernel deg π) 128 []) (seqDist (hiddenGaussKernel deg π) 128 []) <
      128 * Real.log (1 + δ) := by
    unfold Math.renyiNatPMF Math.renyiNatT
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hD' : Math.renyiNatPMF β (blockDist deg π) (gaussBlockDist π) / (positions : ℝ) <
      Real.log (1 + δ) := by
    rw [show (positions : ℝ) = 128 by norm_num [positions], div_lt_iff₀ (by norm_num)]
    linarith
  have := Real.exp_lt_exp.2 hD'
  rw [Real.exp_log (by linarith)] at this
  linarith

/-- The instance `β = 1880 / 3072`, `δ = directDelta deg = 2^-78.769 / 2^-79.873`, from
per-degree constants `A, H, E` (`Cert.DirectMoment`) and the numeric fact on `F(128, 7)`
(`Cert.DirectReserve`). -/
theorem block_moment_target_of_bounds
    (h : ∀ deg : Degree, ∃ A H E : ℝ, 0 ≤ H ∧ H ≤ A ∧ A ≤ E ∧
      (∀ w c : ℕ, (isigmaBounds deg).1 ≤ w → w ≤ (isigmaBounds deg).2 →
        c < 2 ^ 64 → stepMoment deg (directBeta deg) (w, c) 1 ≤ A) ∧
      (∀ w c : ℕ, (isigmaBounds deg).1 ≤ w → w ≤ (isigmaBounds deg).2 →
        c < 2 ^ 64 → boundaryMoment deg (directBeta deg) (w, c) 1 ≤ H) ∧
      (∀ w c : ℕ, (isigmaBounds deg).1 ≤ w → w ≤ (isigmaBounds deg).2 →
        c < 2 ^ 64 → stepMoment deg (directBeta deg) (w, c) 0 ≤ E) ∧
      reserveF A H E 128 7 < (1 + directDelta deg) ^ ((128 : ℝ) * (directBeta deg - 1))) :
    block_moment_target := by
  intro deg
  obtain ⟨A, H, E, hH, hHA, hAE, hA, hT, hE, hF⟩ := h deg
  have hβ : 1 < directBeta deg := by cases deg <;> norm_num [directBeta]
  have hδ : 0 < directDelta deg := by
    cases deg <;> exact Real.rpow_pos_of_pos (by norm_num) _
  exact block_moment_of_bounds deg hβ hδ hH hHA hAE hA hT hE hF

end FalconQ64.Math.DirectBlockMoment
