/-
Per-target total variation for the bounded test of candidate rejection.
The order-α likelihood moment controls a quadratic deviation through the
tangent inequality for r ↦ r^(α-1), valid for α ≥ 2.
-/
import FalconQ64.Math.DirectBlockClosed
import FalconQ64.Math.DirectTransfer
import FalconQ64.Cert.DirectLoss

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace FalconQ64.Math.QueryTV

open FalconQ64.Spec FalconQ64.Spec.PathDist FalconQ64.Spec.DirectSigner
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Math.CandidateDist (degOf degOf_512 degOf_1024 k4_summable_of_finite)

/-- Linear lower bound in the two masses and their absolute difference. -/
private theorem tangent {q p α : ℝ} (s : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hac : p = 0 → q = 0) (ha : 2 ≤ α) :
    α * q + ((1-α) * (1 + s^2)) * p + ((α-1) * (2*s)) * |q-p| ≤
      q ^ α * p ^ (1-α) := by
  rcases hp.eq_or_lt with h0 | hp'
  · have h := hac h0.symm
    rw [h, ← h0, Real.zero_rpow (by linarith : α ≠ 0)]
    simp
  have hsq : (q-p) + 2*s * |q-p| - s^2*p ≤ q * (q/p-1) := by
    apply (mul_le_mul_iff_of_pos_right hp').mp
    rw [mul_assoc q, sub_mul (q/p), div_mul_cancel₀ _ hp'.ne']
    have h := sq_nonneg (|q-p| - s*p)
    rw [sub_sq, sq_abs] at h
    nlinarith only [h]
  have hbern := one_add_mul_self_le_rpow_one_add
    (s := q/p-1) (by linarith [div_nonneg hq hp]) (p := α-1) (by linarith)
  rw [show 1 + (q/p-1) = q/p by ring] at hbern
  have hqpow : q * q ^ (α-1) = q ^ α := by
    have h := Real.rpow_add_of_nonneg hq (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : 0 ≤ α-1)
    rw [show 1 + (α-1) = α by ring, Real.rpow_one] at h
    exact h.symm
  calc
    _ ≤ q * (1 + (α-1) * (q/p-1)) := by
      linarith only [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ α-1)]
    _ ≤ q * (q/p) ^ (α-1) := mul_le_mul_of_nonneg_left hbern hq
    _ = _ := by
      rw [Real.div_rpow hq hp, ← mul_div_assoc, hqpow, div_eq_mul_inv,
        show 1-α = -(α-1) by ring, Real.rpow_neg hp]

/-- The total variation is at most d if α ≥ 2, D_α ≤ 2d² in nats and 2(α-1)d² ≤ 1/2. -/
theorem tv_of_summable {ι : Type} (Q P : PMF ι) (α d : ℝ)
    (ha : 2 ≤ α) (hd : 0 < d) (hsmall : (α-1) * (2*d^2) ≤ 1/2)
    (hs : Summable fun i => dens Q i ^ α * dens P i ^ (1-α))
    (hac : Q.support ⊆ P.support)
    (hD : renyiNatPMF α Q P ≤ 2*d^2) : tvPMF Q P ≤ d := by
  have hQ := dens_isProb Q
  have hP := dens_isProb P
  have hcont := absCont_of_support Q P hac
  have ha' : 1 < α := by linarith
  have hpos := likMoment_pos ha' _ _ hQ hP.nonneg hcont hs
  have hu := moment_le_of_renyiNatT ha' _ _ hpos hD
  have hupper : likMoment α (dens Q) (dens P) ≤ 1 + 2*((α-1)*(2*d^2)) := by
    set u := (α-1)*(2*d^2)
    have hu0 : 0 ≤ u := mul_nonneg (by linarith) (by positivity)
    have hu1 : u < 1 := by linarith
    refine (hu.trans (Real.exp_bound_div_one_sub_of_interval hu0 hu1)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-u)]
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hsmall)]
  have hs1 := hQ.summable.mul_left α
  have hs2 := hP.summable.mul_left ((1-α)*(1+(2*d)^2))
  have hs3 := (hQ.summable.sub hP.summable).abs.mul_left ((α-1)*(2*(2*d)))
  have hsum := ((hs1.add hs2).add hs3).tsum_le_tsum
    (fun i => tangent (2*d) (hQ.nonneg i) (hP.nonneg i) (hcont i) ha) hs
  rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
    tsum_mul_left, hQ.tsum_one, hP.tsum_one] at hsum
  have htotal := hsum.trans hupper
  unfold tvPMF tvDist
  apply (mul_le_mul_iff_of_pos_left
    (show 0 < (α-1)*d from mul_pos (by linarith) hd)).mp
  linarith only [htotal]

private theorem tv_of_moment {ι : Type} (Q P : PMF ι) (α d : ℝ)
    (ha : 2 ≤ α) (hd : 0 < d) (hsmall : (α-1) * (2*d^2) ≤ 1/2)
    (hf : Q.support.Finite) (hac : Q.support ⊆ P.support)
    (hD : renyiNatPMF α Q P ≤ 2*d^2) : tvPMF Q P ≤ d :=
  tv_of_summable Q P α d ha hd hsmall
    (k4_summable_of_finite Q P hf (by linarith : 0 < α)) hac hD

theorem tv_triangle {ι : Type} (Q V P : PMF ι) :
    tvPMF Q P ≤ tvPMF Q V + tvPMF V P := by
  have hQ := (dens_isProb Q).summable
  have hV := (dens_isProb V).summable
  have hP := (dens_isProb P).summable
  unfold tvPMF tvDist
  rw [← mul_add, ← (hQ.sub hV).abs.tsum_add (hV.sub hP).abs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (hQ.sub hP).abs.tsum_le_tsum
    (fun i => abs_sub_le (dens Q i) (dens V i) (dens P i))
    ((hQ.sub hV).abs.add (hV.sub hP).abs)

private noncomputable def d : ℝ := 31 / 2^39

private theorem block_le (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    2 * (n : ℝ) * directDelta (degOf n) ≤ 2*d^2 := by
  rcases hn with rfl | rfl
  · rw [degOf_512]
    refine (mul_le_mul_of_nonneg_left Cert.DirectLoss.directDelta_le_512
      (by positivity : 0 ≤ 2 * ((512 : ℕ) : ℝ))).trans ?_
    norm_num [d, Cert.DirectLoss.deltaUp512]
  · rw [degOf_1024]
    refine (mul_le_mul_of_nonneg_left Cert.DirectLoss.directDelta_le_1024
      (by positivity : 0 ≤ 2 * ((1024 : ℕ) : ℝ))).trans ?_
    norm_num [d, Cert.DirectLoss.deltaUp1024]

private theorem tree_le (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    (directXNum (degOf n) : ℝ) / 2^180 ≤ 2*d^2 := by
  rcases hn with rfl | rfl <;> norm_num [degOf_512, degOf_1024, directXNum, d]

private theorem block_tv {n : ℕ} (k : ForgeryBound.ReturnedKey n) (st : SignTarget) :
    tvPMF (attQd k.S k.t st) (attV1 k.S k.t k.f k.g k.F k.G st) ≤ d := by
  have hβ := DirectTransfer.directBeta_gt (degOf n)
  have h := DirectTransfer.attQd_renyi k.setup _ _ hβ
    (DirectTransfer.directDelta_nonneg _) (DirectBlockClosed.block_moment_target_holds _) st
  refine tv_of_moment _ _ _ _ ?_ (by norm_num [d]) ?_
    (DirectTransfer.attQd_finite _ _ _) (DirectTransfer.attQd_sub_V1 k.setup st)
    (h.trans (block_le n k.setup.key.deg))
  · cases degOf n <;> norm_num [directBeta]
  · cases degOf n <;> norm_num [directBeta, d]

private theorem tree_tv {n : ℕ} (k : ForgeryBound.ReturnedKey n) (st : SignTarget) :
    tvPMF (attV1 k.S k.t k.f k.g k.F k.G st)
      (Theorem5.attP k.S k.t k.f k.g k.F k.G st) ≤ d := by
  have hn := k.setup.key.deg
  have hγ := DirectTransfer.directGamma_gt (degOf n)
  let c := Cert.DirectTreeBound.consts (degOf n)
  obtain ⟨hs, _, hupper⟩ := Cert.DirectTreeBound.tree_certificate n hn
  have hk := Cert.DirectTreeBound.geometry n hn
  have h : renyiNatPMF (directGamma (degOf n)) (attV1 k.S k.t k.f k.g k.F k.G st)
      (Theorem5.attP k.S k.t k.f k.g k.F k.G st) ≤ 2*d^2 := by
    unfold attV1 Theorem5.attP
    refine (renyiNatPMF_map_le hγ _ _ _ (DirectTree.distV1_support k.setup st.tg)
      (k4_summable_of_finite _ _ (DirectTree.distV1_finite _ _ _ _ _ _ _) (by linarith))).trans ?_
    exact ((DirectTree.candidate_tree_renyi_unit k.setup st.tg c hk le_rfl hs).trans hupper).trans
      (tree_le n hn)
  refine tv_of_moment _ _ _ _ ?_ (by norm_num [d]) ?_ (DirectTree.attV1_finite _ _ _ _ _ _ _)
    (DirectTree.attV1_support k.setup st) h
  · cases degOf n <;> norm_num [directGamma]
  · cases degOf n <;> norm_num [directGamma, d]

/-- Uniform in the fixed key and signing target, including integer reconstruction. -/
theorem attQd_attInt_tv {n : ℕ} (k : ForgeryBound.ReturnedKey n) (st : SignTarget) :
    tvPMF (attQd k.S k.t st) (IntegerReference.attInt k.S k.t k.f k.g k.F k.G st) ≤
      1 / 2^33 := by
  have hε : d + (d + GateEvents.epsTable n) ≤ 1 / 2^33 := by
    unfold GateEvents.epsTable
    split <;> norm_num [d]
  refine (tv_triangle _ (attV1 k.S k.t k.f k.g k.F k.G st) _).trans ?_
  refine (add_le_add (block_tv k st) ((tv_triangle _
    (Theorem5.attP k.S k.t k.f k.g k.F k.G st) _).trans ?_)).trans hε
  exact add_le_add (tree_tv k st) (IntegerReference.attP_attInt_tv k.setup st)

end FalconQ64.Math.QueryTV
