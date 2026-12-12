/-
Tree comparison of the direct signer at the order `γ = Spec.DirectSigner.directGamma`
(5120 for Falcon-512, 1664 for Falcon-1024): the common omitted-support bound (constants of
`Cert.CommonTail`) and the bounded-residual evaluation with the circuit of `Cert.Budget`, both at
the standard deviation `(V₋/2^64)√(1 - (γ-1)ε)` of the order `γ`, which is Theorem `thm:adaptive-moment`'s standard-deviation hypothesis
`w ≤ (V₋/2^64)√D` with `D = 1 - (γ-1)ε`.
The printed inputs `b, A, δ, e` are those of `Cert.Budget` (`bNumOf`, `aNumOf`, `dNumOf`, `eNum`);
the claimed bound is `Spec.DirectSigner.directXNum` (`X̂_γ = xNum / 2^180`). Every number is
checked by the Lean kernel; the maximum-exponent check is `kY < 2^-48` (Theorem `thm:adaptive-moment`'s premise is
`kY < 1`).

Main statements:
* `geometry`: `AdaptiveGeometry n (consts (degOf n))`.
* `enclosures`, `tree_certificate`: `γ(γ-1)/2 · Y(U) < 2^-48` and
  `0 ≤ boundedBound (2n) 16 ≤ directXNum / 2^180`.
-/
import FalconQ64.Spec.DirectModel
import FalconQ64.Cert.CommonTail
import FalconQ64.Math.BoundedAdaptiveConsts

namespace FalconQ64.Cert.DirectTreeBound

open FalconQ64.Spec FalconQ64.Math FalconQ64.Math.Adaptive FalconQ64.Math.CandidateDist
open FalconQ64.Spec.Output (degreeN)
open FalconQ64.Cert.Online (Box boxScale)
open FalconQ64.Cert.Budget (Data)
open FalconQ64.Cert.Budget.Eval
open FalconQ64.Cert.Budget.BoxL
open FalconQ64.Spec.DirectSigner (directGamma directXNum)

noncomputable section

set_option maxRecDepth 10000

/-- Evaluation data of a degree: order `directGamma`, the printed inputs of `Cert.Budget` and the
claimed bound `directXNum` (the witness fields `xiNum`, `xiExp` are not used by the
bounded-residual bound). -/
def data (dg : Degree) : Data :=
  { dg := dg, gamma := directGamma dg, bNum := Budget.bNumOf dg, aNum := Budget.aNumOf dg,
    dNum := Budget.dNumOf dg, eNum := Budget.eNum, xiNum := 1, xiExp := 0, xNum := directXNum dg }

/-! ### The common tail at the reciprocal standard deviation of the order `γ` -/

def wB (dg : Degree) := vtauB (data dg)
def w (dg : Degree) := (wB dg).val
def wsq (dg : Degree) := Box.mul (wB dg) (wB dg)
def gap (dg : Degree) := Budget.BoxX.expNeg (Box.mul
  (Box.frac ((41*2^18)^2-4*(20*2^18-1)^2) (8*2^36)) (wsq dg))
def ratio (dg : Degree) := Budget.BoxX.expNeg (Box.mul
  (Box.frac (41*2^18-2) (2*2^18)) (wsq dg))
def tauB (dg : Degree) := Box.mul (Box.div (Box.mul (Box.frac 16 15) (wB dg)) z0)
  (Budget.BoxX.expNeg (Box.div (Box.mul (Box.mul CommonTail.near CommonTail.near) (wsq dg)) (nat 2)))
def τ (dg : Degree) := (tauB dg).val
def tB (dg : Degree) := Box.div (tauB dg) (Box.sub Box.one (tauB dg))
def kB (dg : Degree) := Box.inv (Box.mul (Box.sub Box.one (Box.mul (nat (data dg).gamma) (eB (data dg))))
  (Box.sub Box.one (tauB dg)))

/-- Theorem `thm:adaptive-moment`'s constants at the order `directGamma dg` (the field `ξ` is not used by the
bounded-residual bound). -/
def consts (dg : Degree) : Consts where
  γ := directGamma dg
  ε := certEps dg
  ℓ := -Real.log (1-certE)
  τ := τ dg
  ξ := 1
  tStar := τ dg/(1-τ dg)
  b := certB dg
  A := certA dg
  aStar := certA dg
  K := Budget.kHat (directGamma dg) certE (τ dg)

theorem gamma_ge (dg : Degree) : 2 ≤ directGamma dg := by cases dg <;> decide

theorem one_lt_gamma (dg : Degree) : (1 : ℝ) < directGamma dg := by
  cases dg <;> norm_num [directGamma]

theorem gamma_e (dg : Degree) : (directGamma dg : ℝ) * certE < 1 := by
  cases dg <;> norm_num [directGamma, certE, Budget.eNum]

theorem denom_pos (dg : Degree) : 0 < (consts dg).D := by
  change 0 < 1 - max 1 ((directGamma dg : ℝ)-1) * certEps dg
  cases dg <;> norm_num [directGamma, certEps, certDelta, Budget.dNumOf]

theorem eps_data (dg : Degree) : (eps (data dg)).val = certEps dg := by
  rw [eps_val]; rfl

theorem denom_val (dg : Degree) : (dD (data dg)).val = (consts dg).D := by
  have he := eps_data dg
  have hm : (mW (data dg) : ℝ) = max 1 ((directGamma dg : ℝ)-1) := by
    cases dg <;> norm_num [data, mW, directGamma]
  have hp := denom_pos dg
  change 0 < 1 - max 1 ((directGamma dg : ℝ)-1) * certEps dg at hp
  change (dD (data dg)).val = 1 - max 1 ((directGamma dg : ℝ)-1) * certEps dg
  rw [dD,sub_val_of_le _ _ (by rw [one_val,mul_val,nat_val,hm,he]; linarith),
    one_val,mul_val,nat_val,hm,he]

theorem w_eq (dg : Degree) :
    w dg = ((isigmaBounds dg).1 : ℝ) / 2 ^ 64 * Real.sqrt (consts dg).D := by
  change (vtauB (data dg)).val = _
  rw [vtauB,mul_val,sqrt_val,denom_val dg,frac_val]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rfl

private def checkSigma (dg : Degree) :=
  (Box.mul CommonTail.near (wB dg)).valid && decide (boxScale ≤ (Box.mul CommonTail.near (wB dg)).low) &&
  (gap dg).valid && decide ((gap dg).high*16 ≤ boxScale) &&
  (ratio dg).valid && decide ((ratio dg).high*512 ≤ boxScale) &&
  (tauB dg).valid && decide ((tauB dg).high < boxScale)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sigmas_ok (dg : Degree) : checkSigma dg = true := by cases dg <;> decide +kernel

private theorem near_val : CommonTail.near.val = 20-CommonTail.η := by
  norm_num [CommonTail.near,frac_val,CommonTail.η]

private theorem small (x : Box) (n : ℕ) (hn : 0<n) (hx : x.valid=true) (hh : x.high*n ≤ boxScale) :
    x.val ≤ 1/(n:ℝ) := by
  apply (enc x hx).2.trans
  rw [div_le_div_iff₀ Budget.BoxX.boxScale_posR (by exact_mod_cast hn), one_mul]
  exact_mod_cast hh

private theorem tail_value (dg : Degree) : τ dg = commonTail CommonTail.η (w dg) := by
  simp only [τ,tauB,mul_val,div_val,frac_val,z0_val,expNeg_val,near_val,wsq,nat_val,commonTail,w]
  push_cast; ring_nf

theorem tau_lt (dg : Degree) : τ dg < 1 := by
  have h := sigmas_ok dg
  simp only [checkSigma,Bool.and_eq_true,decide_eq_true_eq] at h
  exact lt_one_of_high _ h.1.2 h.2

private theorem support (dg : Degree) : OmittedAtMost CommonTail.η (w dg) (τ dg) := by
  have h := sigmas_ok dg
  simp only [checkSigma,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hmv, hmh⟩, hfv⟩, hfh⟩, hrv⟩, hrh⟩, _⟩, _⟩ := h
  have hm := one_le_of_low _ hmv hmh
  rw [mul_val, near_val, mul_comm] at hm
  change 1 ≤ w dg*(20-CommonTail.η) at hm
  have hw : 0 < w dg := by nlinarith only [hm, show CommonTail.η = 1/2^18 from rfl]
  have hf := small _ 16 (by decide) hfv hfh
  have hr := small _ 512 (by decide) hrv hrh
  have hf' : (gap dg).val = Real.exp (-(((41/2:ℝ)^2-(20-CommonTail.η)^2)*(w dg)^2)/2) := by
    simp only [gap,expNeg_val,mul_val,frac_val,wsq,w,CommonTail.η]
    apply congrArg Real.exp
    norm_num
    ring
  have hr' : (ratio dg).val = Real.exp (-((41-2*CommonTail.η)*(w dg)^2)/2) := by
    simp only [ratio,expNeg_val,mul_val,frac_val,wsq,w,CommonTail.η]
    apply congrArg Real.exp
    norm_num
    ring
  rw [hf'] at hf; rw [hr'] at hr
  intro I v c hlow hhigh hl hu
  rw [tail_value]
  exact common_omitted_mass I CommonTail.η (w dg) v c (by norm_num [CommonTail.η])
    (by norm_num [CommonTail.η]) hw hlow hhigh hm
    (by exact_mod_cast hf) (by exact_mod_cast hr) hl hu

/-- **Theorem `thm:adaptive-moment`'s geometry at the order `directGamma`.** -/
theorem geometry (n : ℕ) (hn : n=512 ∨ n=1024) : AdaptiveGeometry n (consts (degOf n)) := by
  let dg := degOf n
  have he0 : 0 ≤ certE := by unfold certE; positivity
  have he1 : certE < 1 := by norm_num [certE,Budget.eNum]
  have hγe := gamma_e dg
  have ht := tau_lt dg
  have ht0 : 0 ≤ τ dg := (tauB dg).nonneg
  have hδ : sigmaCanonBound n ≤ certDelta dg := by
    have := Budget.sigmaCanonBound_le dg
    rw [degreeN_degOf n hn] at this; exact this
  have hw0 : 0 ≤ sigmaCanonBound n := by unfold sigmaCanonBound; split_ifs <;> positivity
  have hb : CenterError.bTable n ≤ certB dg := by
    have := Budget.bTable_le dg; rw [degreeN_degOf n hn] at this; exact this
  have ha : CenterError.aTable n ≤ certA dg := by
    have := Budget.aTable_le dg; rw [degreeN_degOf n hn] at this; exact this
  have hA0 : 0 ≤ certA dg := by unfold certA; positivity
  have h16 : (20 / tMin dg)^2 ≤ 256 := by cases dg <;> norm_num [tMin,isigmaBounds]
  have hU : Real.sqrt (certB dg + 256*certA dg) ≤ (1:ℝ)/2^33 := by
    rw [Real.sqrt_le_left (by positivity)]
    cases dg <;> norm_num [certB,certA,Budget.bNumOf,Budget.aNumOf]
  have hdisp : dispBound n dg ≤ 1/2^33 := by
    apply le_trans ?_ hU; apply Real.sqrt_le_sqrt
    exact add_le_add hb (mul_le_mul h16 ha (by unfold CenterError.aTable; split_ifs <;> positivity) (by norm_num))
  have htmax : tMax dg ≤ 2 := by cases dg <;> norm_num [tMax,isigmaBounds]
  have ht0' : 0 ≤ tMax dg := by unfold tMax; positivity
  have hd0 : 0 ≤ dispBound n dg := Real.sqrt_nonneg _
  have hdisp' : tMax dg * dispBound n dg ≤ 2*(1/2^33) :=
    mul_le_mul htmax hdisp hd0 (by norm_num)
  have hF : max 1 ((directGamma dg:ℝ)-1)*(1+certEps dg)/(consts dg).D ≤ 8192 := by
    change max 1 ((directGamma dg:ℝ)-1)*(1+certEps dg)/(1-max 1 ((directGamma dg:ℝ)-1)*certEps dg) ≤ 8192
    cases dg <;> norm_num [directGamma,certEps,certDelta,Budget.dNumOf]
  refine {
    gamma_gt := one_lt_gamma dg, eps_ge := ?_, width_ok := ?_, ell_ge := ?_,
    b_ge := hb, A_ge := ha, D_pos := denom_pos dg, tau_nonneg := ht0, tau_lt := ht,
    K_ge := Budget.kHat_ge (γ := (directGamma dg:ℝ)) (e := certE) (τ := τ dg)
      (one_lt_gamma dg).le he0 hγe ht0 ht,
    eta := ⟨CommonTail.η,w dg,(by norm_num [CommonTail.η]),(by norm_num [CommonTail.η]),?_,?_,
      (w_eq dg).le,support dg⟩ }
  · change 2*sigmaCanonBound n + sigmaCanonBound n ^2 ≤ 2*certDelta dg+certDelta dg^2
    exact add_le_add (by linarith) (pow_le_pow_left₀ hw0 hδ _)
  · change (5/4:ℝ)^2 * (1+max 1 ((directGamma dg:ℝ)-1)*certEps dg) ≤ (tMin dg)^2
    cases dg <;> norm_num [directGamma,tMin,isigmaBounds,certEps,certDelta,Budget.dNumOf]
  · apply neg_le_neg
    exact Real.log_le_log (by linarith) (sub_le_sub_left Budget.scalarE_le _)
  · exact hdisp'.trans (by norm_num [CommonTail.η])
  · exact (mul_le_mul hF hdisp' (mul_nonneg ht0' hd0) (by norm_num)).trans (by norm_num [CommonTail.η])

theorem weight_signs (dg : Degree) :
    0 ≤ certE ∧ certE < 1 ∧ 0 ≤ certEps dg ∧ 0 ≤ (consts dg).tStar :=
  ⟨by unfold certE; positivity, by norm_num [certE,Budget.eNum], by unfold certEps certDelta; positivity,
   div_nonneg (tauB dg).nonneg (by linarith only [tau_lt dg])⟩

theorem ellB_val (dg : Degree) : (ell (data dg)).val = Budget.ellHat certE := by
  have he : (eB (data dg)).val = certE := by rw [eB_val]; rfl
  rw [ell,div_val,sub_val_of_le _ _ (by rw [one_val,he]; norm_num [certE,Budget.eNum]),he,one_val]
  rfl

theorem tB_val (dg : Degree) : (tB dg).val = τ dg/(1-τ dg) := by
  rw [tB,div_val,sub_val_of_le _ _ (by rw [one_val]; exact (tau_lt dg).le),one_val]
  rfl

theorem kB_val (dg : Degree) : (kB dg).val = (consts dg).K := by
  have hg : (data dg).gamma = directGamma dg := rfl
  have he : (eB (data dg)).val = certE := by rw [eB_val]; rfl
  have hγe := gamma_e dg
  rw [kB, inv_val, mul_val, sub_val_of_le _ _ (by rw [one_val,mul_val,nat_val,hg,he]; exact hγe.le),
      sub_val_of_le _ _ (by rw [one_val]; exact (tau_lt dg).le),one_val,mul_val,nat_val,hg,he]
  exact (one_div _).symm

/-! ### The bounded-residual evaluation (common tail at the order `γ`) -/

private def sq (x : Box) := Box.mul x x

private def bq (dg : Degree) := Box.add
  (Box.div (Box.mul (eps (data dg)) (Box.sqrt (Box.mul (kB dg) c4))) (Box.mul (nat 2) (dD (data dg))))
  (Box.div (ell (data dg)) (nat 2))
private def bp (dg : Degree) := Box.sqrt (Box.div (Box.mul (Box.mul (kB dg) c2)
  (sq (Box.add Box.one (eps (data dg))))) (Box.mul (sq (dD (data dg))) (dD (data dg))))
private def bu (dg : Degree) := Box.add (bB (data dg)) (Box.mul (nat 256) (aB (data dg)))
private def bMean (dg : Degree) := Box.add (bB (data dg)) (Box.mul (aB (data dg)) (sq (Box.add
  (Box.sqrt (Box.div (Box.mul (kB dg) c2) (dD (data dg))))
  (Box.div (Box.mul (Box.mul (nat ((data dg).gamma-1)) (Box.add Box.one (eps (data dg))))
    (Box.sqrt (bu dg))) (dD (data dg))))))
private def bm (dg : Degree) := nat (2 * degreeN dg)
private def yB (dg : Degree) (v : Box) := sq (Box.add (Box.mul (bp dg) (Box.sqrt v))
  (Box.mul (bq dg) (Box.sqrt (bm dg))))
private def maxExponent (dg : Degree) :=
  Box.mul (Box.frac ((data dg).gamma * ((data dg).gamma-1)) 2) (yB dg (bu dg))
private def bound (dg : Degree) := Box.add (Box.mul (bm dg) (tB dg))
  (Box.div (Box.mul (Box.frac (data dg).gamma 2) (yB dg (bMean dg)))
    (Box.sub Box.one (maxExponent dg)))

private def checkBounded (dg : Degree) : Bool :=
  (maxExponent dg).valid && (bound dg).valid &&
    decide ((maxExponent dg).high * 2^48 < boxScale) &&
    decide ((bound dg).high ≤ (data dg).xNum)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_rows (dg : Degree) : checkBounded dg = true := by
  cases dg <;> decide +kernel

private lemma div_val' (a b : Box) : (Box.div a b).val = a.val/b.val := rfl
private lemma sq_val (a : Box) : (sq a).val = a.val^2 := by simp [sq, pow_two]

/-- **Outward interval evaluation** of the bounded-residual expression at the order `directGamma`:
maximum exponent `< 2^-48` and `0 ≤ boundedBound ≤ directXNum / 2^180`. -/
theorem enclosures (dg : Degree) :
    let k := consts dg
    let m := 2 * degreeN dg
    k.γ*(k.γ-1)/2*k.boundedY m (k.boundedU 16) < 1 / 2^48 ∧
      0 ≤ k.boundedBound m 16 ∧ k.boundedBound m 16 ≤ (directXNum dg : ℝ) / 2 ^ 180 := by
  classical
  have hwb : (bB (data dg)).val = certB dg := by rw [bB_val]; rfl
  have hwa : (aB (data dg)).val = certA dg := by rw [aB_val]; rfl
  have hweps := eps_data dg
  let k := consts dg
  let k' : Consts := { k with ℓ := Budget.ellHat certE }
  have hD : (dD (data dg)).val = k.D := denom_val dg
  have he : (ell (data dg)).val = Budget.ellHat certE := ellB_val dg
  have ht : (tB dg).val = k.tStar := tB_val dg
  have hK : (kB dg).val = k.K := kB_val dg
  have hc2 : c2.val = Math.gaussC2 := by
    simp only [c2, Budget.BoxL.add_val, Budget.BoxL.one_val, Budget.BoxL.frac_val]
    norm_num [Math.gaussC2]
  have hc4 : c4.val = Math.gaussC4 := by
    simp only [c4, Budget.BoxL.add_val, nat_val, Budget.BoxL.frac_val]
    norm_num [Math.gaussC4]
  have hgNat : 1 ≤ directGamma dg := le_trans (by norm_num) (gamma_ge dg)
  have hdeg : (data dg).gamma = directGamma dg := rfl
  have hgm : (((data dg).gamma - 1 : ℕ) : ℝ) = (directGamma dg : ℝ)-1 := by
    rw [hdeg, Nat.cast_sub hgNat, Nat.cast_one]
  have hM : (bm dg).val = ((2 * degreeN dg : ℕ) : ℝ) := by rw [bm, nat_val]
  have hp : (bp dg).val = k'.boundedP := by
    simp only [bp, Budget.BoxL.sqrt_val, div_val', Budget.BoxL.mul_val,
      Budget.BoxL.add_val, Budget.BoxL.one_val, sq_val, hK, hD, hc2, hweps]
    unfold Consts.boundedP
    congr 2
  have hu : (bu dg).val = k'.boundedU 16 := by
    simp only [bu, Budget.BoxL.add_val, Budget.BoxL.mul_val, nat_val, hwb, hwa]
    norm_num [k', k, consts, Consts.boundedU]
  have hq : (bq dg).val = k'.boundedQ := by
    simp only [bq, Budget.BoxL.add_val, Budget.BoxL.mul_val, Budget.BoxL.sqrt_val, div_val',
      hweps, hK, hc4, nat_val, hD, he]
    rfl
  have hB : (bMean dg).val = k'.boundedB 16 := by
    simp only [bMean, Budget.BoxL.add_val, Budget.BoxL.mul_val, sq_val, Budget.BoxL.sqrt_val, div_val',
      hK, hD, hu, hc2, hgm, nat_val, Budget.BoxL.one_val, hweps, hwb, hwa]
    rfl
  have hY (v : Box) : (yB dg v).val = k'.boundedY (2 * degreeN dg) v.val := by
    simp only [yB, sq_val, Budget.BoxL.add_val, Budget.BoxL.mul_val, Budget.BoxL.sqrt_val, hM, hp, hq]
    rfl
  have hMax : (maxExponent dg).val =
      k.γ*(k.γ-1)/2*k'.boundedY (2*degreeN dg) (k'.boundedU 16) := by
    simp only [maxExponent, Budget.BoxL.mul_val, Budget.BoxL.frac_val, Nat.cast_mul, hdeg,
      Nat.cast_sub hgNat, Nat.cast_one, hY, hu]
    rfl
  have hcheck := check_rows dg
  simp only [checkBounded, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hmv, hxv⟩, hmh⟩, hxh⟩ := hcheck
  have hmS : ((maxExponent dg).high : ℝ) * (2:ℝ)^48 < boxScale := by exact_mod_cast hmh
  have hl : (maxExponent dg).val < 1/2^48 := by
    apply (Budget.BoxL.enc _ hmv).2.trans_lt
    rw [div_lt_div_iff₀ Budget.BoxX.boxScale_posR (by positivity)]; simpa only [one_mul] using hmS
  have hbh : (bound dg).val = k'.boundedBound (2 * degreeN dg) 16 := by
    simp only [bound, Budget.BoxL.add_val, Budget.BoxL.mul_val, div_val', Budget.BoxL.frac_val,
      Budget.BoxL.sub_val_of_le Box.one (maxExponent dg) (by
        rw [Budget.BoxL.one_val]; linarith only [hl]), Budget.BoxL.one_val,
      hM, ht, hdeg, hY, hB, hMax]
    rfl
  have hscale : ((boxScale : ℕ) : ℝ) = (2 : ℝ) ^ 180 := by norm_num [boxScale]
  have hx : k'.boundedBound (2 * degreeN dg) 16 ≤ (directXNum dg : ℝ) / 2 ^ 180 := by
    rw [← hbh, ← hscale]
    apply (Budget.BoxL.enc _ hxv).2.trans
    apply div_le_div_of_nonneg_right _ Budget.BoxX.boxScale_posR.le
    exact_mod_cast hxh
  let mN := 2 * degreeN dg
  obtain ⟨he0, he1, hε0, ht0⟩ := weight_signs dg
  have hDin : 0 < k.D := denom_pos dg
  have hl0 : Real.log (1-certE) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hq0 : 0 ≤ k.boundedQ := by
    unfold Consts.boundedQ
    exact add_nonneg (div_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _)) (by positivity))
      (by change 0 ≤ -Real.log (1-certE)/2; linarith)
  have hqq : k.boundedQ ≤ k'.boundedQ := by
    unfold Consts.boundedQ
    exact add_le_add_right (div_le_div_of_nonneg_right (Budget.ell_le he0 he1) (by norm_num : (0:ℝ) ≤ 2)) _
  have hYm (v : ℝ) : k.boundedY mN v ≤ k'.boundedY mN v := by
    unfold Consts.boundedY
    have hs := Real.sqrt_nonneg (mN:ℝ)
    have hpm : 0 ≤ k.boundedP * Real.sqrt v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact pow_le_pow_left₀ (add_nonneg hpm (mul_nonneg hq0 hs))
      (add_le_add_right (mul_le_mul_of_nonneg_right hqq hs) _) _
  have hk0 : 0 ≤ k.γ*(k.γ-1)/2 := by
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (by change (1:ℝ) ≤ directGamma dg; exact_mod_cast hgNat))) (by norm_num)
  have hmax' := mul_le_mul_of_nonneg_left (hYm (k.boundedU 16)) hk0
  rw [hMax] at hl
  have hcap := lt_of_le_of_lt hmax' hl
  have hden : 0 < 1-k.γ*(k.γ-1)/2*k'.boundedY mN (k'.boundedU 16) := by
    have : (1:ℝ)/2^48 ≤ 1 := by norm_num
    linarith only [hl, this]
  have hden' : 0 < 1-k.γ*(k.γ-1)/2*k.boundedY mN (k.boundedU 16) := by
    have : (1:ℝ)/2^48 ≤ 1 := by norm_num
    linarith only [hcap, this]
  have hγ0 : 0 ≤ k.γ/2 := by change 0 ≤ (directGamma dg:ℝ)/2; positivity
  have hY0 : 0 ≤ k.boundedY mN (k.boundedB 16) := sq_nonneg _
  have hmono : k.boundedBound mN 16 ≤ k'.boundedBound mN 16 := by
    unfold Consts.boundedBound
    apply add_le_add_right
    exact div_le_div₀ (mul_nonneg hγ0 (sq_nonneg _)) (mul_le_mul_of_nonneg_left (hYm _) hγ0) hden
      (sub_le_sub_left hmax' 1)
  have h0 : 0 ≤ k.boundedBound mN 16 := by
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) ht0) (div_nonneg (mul_nonneg hγ0 hY0) hden'.le)
  exact ⟨hcap, h0, hmono.trans hx⟩

/-- **The certificate of the direct tree comparison** (degree form of `enclosures`): Theorem `thm:adaptive-moment`'s
premise `kY < 1` (in fact `< 2^-48`) and
`0 ≤ boundedBound (2n) 16 ≤ directXNum / 2^180`. -/
theorem tree_certificate (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    let k := consts (degOf n)
    k.γ*(k.γ-1)/2 * k.boundedY (2*n) (k.boundedU 16) < 1 ∧
    0 ≤ k.boundedBound (2*n) 16 ∧
      k.boundedBound (2*n) 16 ≤ (directXNum (degOf n) : ℝ) / 2 ^ 180 := by
  have h := enclosures (degOf n)
  rw [degreeN_degOf n hn] at h
  obtain ⟨hsmall, h0, hx⟩ := h
  exact ⟨hsmall.trans (by norm_num), h0, hx⟩

end

end FalconQ64.Cert.DirectTreeBound
