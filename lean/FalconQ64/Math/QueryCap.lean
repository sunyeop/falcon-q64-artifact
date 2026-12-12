/-
Product-distribution bounds for the coefficient cap and the encoding budget.
The atom enclosures connect the discrete Gaussian to the packed polynomial
certificates in Cert.ProductGrid.
-/
import FalconQ64.Math.QueryGeometry
import FalconQ64.Cert.ProductGrid
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option exponentiation.threshold 2000

namespace FalconQ64.Math.GateNumbers

open FalconQ64.Spec (Degree)
open FalconQ64.Spec.Output (degreeN normLimit Kn)
open FalconQ64.Spec.PathDist (prob)

open FalconQ64.Math.GateEvents (prodDist capFail normFail overflowCapPass epsTable)

open FalconQ64.Cert.ProductGrid (scaleN rateLo rateHi factLo factHi atomLoN atomHiN overflowHi
  capFailHi lengthMass boundDigit logN atom)

theorem degreeN_eq (d : Degree) : degreeN d = 2 ^ logN d := by cases d <;> rfl

/-! ### Scalar atoms -/

/-- The scalar atom of `prodDist n σ_sig`: `D_{ℤ,s}(z)` (inverse width `1/s`). -/
noncomputable def scalarAtom (d : Degree) (z : ℤ) : ℝ :=
  discreteGaussian 0 (1 / sigmaSig (degreeN d)) z

private def tr6 (x : ℚ) := ∑ j ∈ Finset.range 6,x^j/(j.factorial:ℚ)
private def err6 (x : ℚ) := |x|^6*(7/(720*6))

private theorem exp_enclosure (x : ℚ) (h : |x|≤1) :
    ((tr6 x-err6 x:ℚ):ℝ)≤Real.exp (x:ℝ) ∧ Real.exp (x:ℝ)≤((tr6 x+err6 x:ℚ):ℝ) := by
  have hx : |(x:ℝ)|≤1 := by exact_mod_cast h
  have b := abs_le.mp (Real.exp_bound hx (by decide : 0<6))
  have poly : (tr6 x:ℝ)=∑ j ∈ Finset.range 6,(x:ℝ)^j/(j.factorial:ℝ) := by simp [tr6]
  have e : (err6 x:ℝ)=|(x:ℝ)|^6*((((6:ℕ).succ:ℕ):ℝ)/(((6:ℕ).factorial:ℝ)*((6:ℕ):ℝ))) := by
    norm_num [err6,Nat.factorial]
  rw [←poly,←e] at b
  push_cast; constructor <;> linarith only [b.1,b.2]

/-- `10^22 e^{−1/(2s²)}` between the integer rates (6-term Taylor, `Real.exp_bound`). -/
theorem rate_bounds (d : Degree) :
    (rateLo d : ℝ) / scaleN ≤ Real.exp (-1 / (2 * sigmaSig (degreeN d) ^ 2)) ∧
      Real.exp (-1 / (2 * sigmaSig (degreeN d) ^ 2)) ≤ (rateHi d : ℝ) / scaleN := by
  let a : ℚ := (-1/2)/(sLo d)^2
  let b : ℚ := (-1/2)/(sHi d)^2
  obtain ⟨r1, r2⟩ := sigmaSig_bounds d
  have hL : 0<(sLo d:ℝ) := by cases d <;> norm_num [sLo]
  have sp : 0 < sigmaSig (degreeN d) := hL.trans_le r1
  have form : -1 / (2 * sigmaSig (degreeN d) ^ 2) = (-1/2) * (sigmaSig (degreeN d) ^ 2)⁻¹ := by
    field_simp
  have LL := pow_le_pow_left₀ hL.le r1 2
  have UU := pow_le_pow_left₀ sp.le r2 2
  have bindL : (a:ℝ) ≤ -1 / (2 * sigmaSig (degreeN d) ^ 2) := by
    rw [form]; dsimp [a]; push_cast
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left (inv_anti₀ (sq_pos_of_pos hL) LL) (by norm_num)
  have bindU : -1 / (2 * sigmaSig (degreeN d) ^ 2) ≤ (b:ℝ) := by
    rw [form]; dsimp [b]; push_cast
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left (inv_anti₀ (sq_pos_of_pos sp) UU) (by norm_num)
  have ha : |a|≤1 := by cases d <;> decide +kernel
  have hb : |b|≤1 := by cases d <;> decide +kernel
  have closeL : ((rateLo d:ℕ):ℚ)/(scaleN:ℕ)≤tr6 a-err6 a := by cases d <;> decide +kernel
  have closeU : tr6 b+err6 b≤((rateHi d:ℕ):ℚ)/(scaleN:ℕ) := by cases d <;> decide +kernel
  have l := (Rat.cast_le (K:=ℝ)).2 closeL
  have u := (Rat.cast_le (K:=ℝ)).2 closeU
  push_cast at l u
  have aL := (exp_enclosure a ha).1
  have bU := (exp_enclosure b hb).2
  push_cast at aL bU
  constructor
  · exact l.trans (aL.trans (Real.exp_le_exp.mpr bindL))
  · exact (Real.exp_le_exp.mpr bindU).trans (bU.trans u)

private theorem sqrt2pi_bounds :
    2.5066282746310005023 ≤ Real.sqrt (2 * Real.pi) ∧ Real.sqrt (2 * Real.pi) ≤ 2.5066282746310005025 := by
  constructor
  · apply (Real.le_sqrt (by norm_num) (by positivity : (0:ℝ)≤2*Real.pi)).2
    linarith only [Real.pi_gt_d20]
  · apply Real.sqrt_le_iff.mpr; constructor
    · norm_num
    · linarith only [Real.pi_lt_d20]

/-- `δ_θ` as an explicit rational. -/
private theorem deltaTheta_eq : deltaTheta = 2 * (1 / 2 ^ 43) / (1 - 1 / 2 ^ 43) := by
  unfold deltaTheta poissonQ0; rfl

/-- `10^22 / gaussNorm 0 (1/s)` between the integer factors (`gaussNorm_bounds`, `√(2π)` from
`Real.pi_gt_d20` / `Real.pi_lt_d20`). -/
theorem factor_bounds (d : Degree) :
    (factLo d : ℝ) / scaleN ≤ 1 / gaussNorm 0 (1 / sigmaSig (degreeN d)) ∧
      1 / gaussNorm 0 (1 / sigmaSig (degreeN d)) ≤ (factHi d : ℝ) / scaleN := by
  obtain ⟨r1, r2⟩ := sigmaSig_bounds d
  have hσ := (sigmaSig_range d).1
  obtain ⟨g1, g2⟩ := gaussNorm_bounds 0 (sigmaSig (degreeN d)) hσ
  obtain ⟨c1, c2⟩ := sqrt2pi_bounds
  have sp : 0 < sigmaSig (degreeN d) := by linarith
  have hδ0 : 0 ≤ deltaTheta := by rw [deltaTheta_eq]; norm_num
  have hδ1 : deltaTheta < 1 := by rw [deltaTheta_eq]; norm_num
  have hsN : (0:ℝ) < (scaleN : ℝ) := by norm_num [scaleN]
  have hlo : (1 - deltaTheta) * (2.5066282746310005023 * (sLo d : ℝ)) ≤
      gaussNorm 0 (1 / sigmaSig (degreeN d)) :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul c1 r1 (by cases d <;> norm_num [sLo])
      (Real.sqrt_nonneg _)) (by linarith)) g1
  have hhi : gaussNorm 0 (1 / sigmaSig (degreeN d)) ≤
      (1 + deltaTheta) * (2.5066282746310005025 * (sHi d : ℝ)) :=
    le_trans g2 (mul_le_mul_of_nonneg_left (mul_le_mul c2 r2 sp.le (by norm_num)) (by linarith))
  have gpos : 0 < gaussNorm 0 (1 / sigmaSig (degreeN d)) := by
    refine lt_of_lt_of_le ?_ hlo
    apply mul_pos (by linarith); cases d <;> norm_num [sLo]
  constructor
  · rw [div_le_div_iff₀ hsN gpos, one_mul]
    calc (factLo d : ℝ) * gaussNorm 0 (1 / sigmaSig (degreeN d))
        ≤ (factLo d : ℝ) * ((1 + deltaTheta) * (2.5066282746310005025 * (sHi d : ℝ))) :=
          mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)
      _ ≤ scaleN := by rw [deltaTheta_eq]; cases d <;> norm_num [factLo, sHi, scaleN]
  · rw [div_le_div_iff₀ gpos hsN, one_mul]
    calc (scaleN : ℝ) ≤ (factHi d : ℝ) * ((1 - deltaTheta) * (2.5066282746310005023 * (sLo d : ℝ))) := by
          rw [deltaTheta_eq]; cases d <;> norm_num [factHi, sLo, scaleN]
      _ ≤ (factHi d : ℝ) * gaussNorm 0 (1 / sigmaSig (degreeN d)) :=
          mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)

/-- The scalar atom as normaliser times a power of the rate. -/
private theorem scalarAtom_eq (d : Degree) (z : ℤ) :
    scalarAtom d z = (1 / gaussNorm 0 (1 / sigmaSig (degreeN d))) *
      Real.exp (-1 / (2 * sigmaSig (degreeN d) ^ 2)) ^ (z.natAbs * z.natAbs) := by
  unfold scalarAtom discreteGaussian gaussWeight
  rw [← Real.exp_nat_mul]
  have sq : ((z.natAbs * z.natAbs : ℕ) : ℝ) = (z : ℝ) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, ← pow_two, sq_abs]
  rw [sq]
  have sp : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  rw [div_eq_mul_one_div (Real.exp _)]
  rw [mul_comm]
  congr 2
  field_simp
  ring

/-- Every atom on `[-840, 840]` lies between the integer atoms (`qpow_lower`, `qpow_upper`,
`rounded_lower`, `rounded_upper`). -/
theorem atom_bounds (d : Degree) (z : ℤ) (hz : z.natAbs ≤ 840) :
    (atomLoN d z.natAbs : ℝ) / scaleN ≤ scalarAtom d z ∧
      scalarAtom d z ≤ (atomHiN d z.natAbs : ℝ) / scaleN := by
  have size : z.natAbs*z.natAbs<2^20 := lt_of_le_of_lt (Nat.mul_le_mul hz hz) (by decide)
  have rate := rate_bounds d
  have factor := factor_bounds d
  have up : scaleN≠0 := by decide
  have lower := Cert.ProductGrid.qpow_lower _ up 20 _ size _ _ rate.1
  have upper := Cert.ProductGrid.qpow_upper _ up 20 _ size _ _ (Real.exp_pos _).le rate.2
  have f0 : (0:ℝ) ≤ (factLo d : ℝ) / scaleN := by positivity
  rw [scalarAtom_eq]
  exact ⟨(Cert.ProductGrid.rounded_lower _ _ _ up).trans
      (mul_le_mul factor.1 lower (by positivity) (f0.trans factor.1)),
    (mul_le_mul factor.2 upper (by positivity) (by positivity)).trans
      (Cert.ProductGrid.rounded_upper _ _ _ up)⟩

/-! ### Product-law events as finite sums -/

/-- Lists whose entries are all within the cap `|y| ≤ 840`. -/
def capped : Set (List ℤ) := {l | ∀ y ∈ l, y.natAbs ≤ 840}

/-- Product of the atom weights expanded over capped words. -/
noncomputable def wordSum (w : ℤ → ℝ) : ℕ → (List ℤ → ℝ) → ℝ
  | 0, f => f []
  | k+1, f => ∑ i : Fin 1681, w (atom i) * wordSum w k (fun tail => f (atom i :: tail))

theorem wordSum_congr (w : ℤ → ℝ) (k : ℕ) (f g : List ℤ → ℝ)
    (h : ∀ xs, xs.length = k → xs ∈ capped → f xs = g xs) :
    wordSum w k f = wordSum w k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl (by simp [capped])
  | succ k ih =>
    simp only [wordSum]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply ih
    intro xs hk hc
    apply h
    · simp [hk]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Cert.ProductGrid.atom_capped i
      · exact hc y hy

theorem wordSum_eq_finite (w : ℤ → ℝ) (k : ℕ) (f : List ℤ → ℝ) :
    wordSum w k f = ∑ x : Cert.ProductGrid.Word k,
      Cert.ProductGrid.listWeight w (Cert.ProductGrid.decode k x) * f (Cert.ProductGrid.decode k x) := by
  induction k generalizing f with
  | zero =>
    change f [] = ∑ x : Unit, Cert.ProductGrid.listWeight w [] * f []
    simp [Cert.ProductGrid.listWeight]
  | succ k ih =>
    change _ = ∑ x : Fin 1681 × Cert.ProductGrid.Word k,
      Cert.ProductGrid.listWeight w (atom x.1 :: Cert.ProductGrid.decode k x.2) *
        f (atom x.1 :: Cert.ProductGrid.decode k x.2)
    rw [Fintype.sum_prod_type]
    simp only [wordSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp [Cert.ProductGrid.listWeight, mul_assoc]

theorem wordSum_one (w : ℤ → ℝ) (k : ℕ) :
    wordSum w k (fun _ => 1) = (∑ i : Fin 1681, w (atom i)) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [wordSum, ih]
    rw [← Finset.sum_mul, pow_succ, mul_comm]

theorem wordSum_append (w : ℤ → ℝ) (a b : ℕ) (f : List ℤ → ℝ) :
    wordSum w (a + b) f = wordSum w a (fun x => wordSum w b (fun y => f (x ++ y))) := by
  induction a generalizing f with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [wordSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    rfl

/-- `Σ ⌊|y|/128⌋` as a list sum is `ProductGrid.digits`. -/
theorem digits_eq (y : List ℤ) : ((y.map fun t => t.natAbs / 128).sum) = Cert.ProductGrid.digits y := by
  induction y with
  | nil => rfl
  | cons a y ih => simp [Cert.ProductGrid.digits, ih]

/-- One draw of the constant-kernel sequential law (real form). -/
theorem prob_seq_succ (s : ℝ) (hs : 0 < s) (m : ℕ) (pre : List ℤ) (E : Set (List ℤ)) :
    prob (Spec.PathDist.seqDist (fun _ => CandidateDist.gaussPMF 0 (1 / s)) (m + 1) pre) E =
      ∑' z : ℤ, discreteGaussian 0 (1 / s) z *
        prob (Spec.PathDist.seqDist (fun _ => CandidateDist.gaussPMF 0 (1 / s)) m (pre ++ [z]))
          {l | z :: l ∈ E} := by
  unfold prob
  rw [show Spec.PathDist.seqDist (fun _ => CandidateDist.gaussPMF 0 (1 / s)) (m + 1) pre =
    (CandidateDist.gaussPMF 0 (1 / s)).bind (fun z =>
      (Spec.PathDist.seqDist (fun _ => CandidateDist.gaussPMF 0 (1 / s)) m (pre ++ [z])).map
        (List.cons z)) from rfl]
  rw [PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq]
  · congr 1; funext z
    rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply]
    congr 1
    exact CandidateDist.gaussPMF_dens 0 (1 / s) (by positivity) z
  · intro z
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ?_
    rw [PMF.toOuterMeasure_apply]; exact PMF.tsum_coe_indicator_ne_top _ _

/-- The constant-kernel law of `m` draws on a capped event is the capped word expansion. -/
theorem prob_seq_capped (s : ℝ) (hs : 0 < s) (m : ℕ) :
    ∀ (pre : List ℤ) (E : Set (List ℤ)), E ⊆ capped →
      prob (Spec.PathDist.seqDist (fun _ => CandidateDist.gaussPMF 0 (1 / s)) m pre) E =
        wordSum (discreteGaussian 0 (1 / s)) m (E.indicator fun _ => 1) := by
  induction m with
  | zero =>
    intro pre E _
    unfold prob
    rw [show Spec.PathDist.seqDist (fun _ => CandidateDist.gaussPMF 0 (1 / s)) 0 pre = PMF.pure [] from rfl,
      PMF.toOuterMeasure_pure_apply]
    simp only [wordSum]
    split <;> rename_i h <;> simp [h]
  | succ m ih =>
    intro pre E hE
    rw [prob_seq_succ s hs]
    have hzero : ∀ z : ℤ, z ∉ Finset.univ.image atom →
        discreteGaussian 0 (1 / s) z *
          prob (Spec.PathDist.seqDist (fun _ => CandidateDist.gaussPMF 0 (1 / s)) m (pre ++ [z]))
            {l | z :: l ∈ E} = 0 := by
      intro z hz
      have hbig : 840 < z.natAbs := by
        by_contra hc
        apply hz
        refine Finset.mem_image.mpr ⟨⟨(z + 840).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
        unfold atom; simp; omega
      have hempty : {l | z :: l ∈ E} = (∅ : Set (List ℤ)) := by
        ext l; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hl; have := hE hl z (List.mem_cons_self ..); omega
      rw [hempty]; simp [prob]
    rw [tsum_eq_sum hzero, Finset.sum_image (fun i _ j _ h => by
      unfold atom at h; exact Fin.ext (by omega))]
    simp only [wordSum]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [ih (pre ++ [atom i]) {l | atom i :: l ∈ E} (fun l hl y hy => hE hl y (List.mem_cons_of_mem _ hy))]
    exact congrArg _ (funext fun l => rfl)

/-- Cap failure under `2n` i.i.d. atoms: `1 − (Σ_{|k|≤840} D(k))^{2n}` (independence of the
constant-kernel `seqDist`). -/
theorem prob_capFail (n : ℕ) (s : ℝ) (hs : 0 < s) :
    prob (prodDist n s) capFail =
      1 - (∑ i : Fin 1681, discreteGaussian 0 (1 / s) (atom i)) ^ (2 * n) := by
  have hcomp : capFail = cappedᶜ := by
    ext x; simp [GateEvents.capFail, capped]
  have hadd : prob (prodDist n s) capped + prob (prodDist n s) cappedᶜ = 1 := by
    unfold prob
    rw [← ENNReal.toReal_add]
    · rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
      simp [PMF.tsum_coe]
    · rw [PMF.toOuterMeasure_apply]; exact PMF.tsum_coe_indicator_ne_top _ _
    · rw [PMF.toOuterMeasure_apply]; exact PMF.tsum_coe_indicator_ne_top _ _
  have hcap : prob (prodDist n s) capped = (∑ i : Fin 1681, discreteGaussian 0 (1 / s) (atom i)) ^ (2 * n) := by
    rw [prodDist, prob_seq_capped s hs (2 * n) [] capped le_rfl, ← wordSum_one]
    apply wordSum_congr
    intro xs _ hc
    simp [hc]
  rw [hcomp]; linarith

/-- The event `overflowCapPass` (cap passes, `Σ ⌊|s1_j|/128⌋ ≥ K_n`) is the packed
polynomial mass `lengthMass n (K_n − 1)` of the atoms (`length_mass`, first block `x.take n`,
second block `x.drop n`; `|−y| = |y|`). -/
theorem prob_overflowCapPass (d : Degree) (s : ℝ) (hs : 0 < s) :
    prob (prodDist (degreeN d) s) (overflowCapPass (degreeN d) d) =
      lengthMass (degreeN d) (boundDigit d) (discreteGaussian 0 (1 / s)) := by
  have hsub : overflowCapPass (degreeN d) d ⊆ capped := by
    intro x hx y hy
    have h := hx.1
    simp only [GateEvents.capFail, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at h
    exact h y hy
  have hK : ∀ t : ℕ, Kn d ≤ t ↔ boundDigit d < t := by
    intro t; cases d <;> simp [Kn, boundDigit] <;> omega
  rw [prodDist, prob_seq_capped s hs _ [] _ hsub, two_mul, wordSum_append,
    Cert.ProductGrid.length_mass, Fintype.sum_prod_type]
  have inner : ∀ x : List ℤ, x.length = degreeN d → x ∈ capped →
      wordSum (discreteGaussian 0 (1 / s)) (degreeN d)
          (fun y => (overflowCapPass (degreeN d) d).indicator (fun _ => (1 : ℝ)) (x ++ y)) =
        wordSum (discreteGaussian 0 (1 / s)) (degreeN d)
          (fun y => if boundDigit d < Cert.ProductGrid.digits y then 1 else 0) := by
    intro x hx hcx
    apply wordSum_congr
    intro y _ hcy
    have hmem : x ++ y ∈ overflowCapPass (degreeN d) d ↔ boundDigit d < Cert.ProductGrid.digits y := by
      simp only [GateEvents.overflowCapPass, GateEvents.digitFail, GateEvents.capFail, Set.mem_ofPred_eq]
      rw [List.drop_left' hx, digits_eq, ← hK]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rintro ⟨t, ht, hlt⟩
        rcases List.mem_append.mp ht with ht | ht
        · have := hcx t ht; omega
        · have := hcy t ht; omega
    by_cases hb : boundDigit d < Cert.ProductGrid.digits y
    · simp [hmem.mpr hb, hb]
    · have hn : x ++ y ∉ overflowCapPass (degreeN d) d := fun h => hb (hmem.mp h)
      simp [hb, hn]
  rw [wordSum_congr _ _ _ _ inner, wordSum_eq_finite]
  apply Finset.sum_congr rfl
  intro x _
  rw [wordSum_eq_finite, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp

/-- Coefficient-cap failure under the product distribution. -/
theorem capFail_le (d : Degree) :
    prob (prodDist (degreeN d) (sigmaSig (degreeN d))) capFail ≤ (capFailHi d : ℝ) := by
  have hs : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  rw [prob_capFail _ _ hs]
  have h := Cert.ProductGrid.capFail_upper d (scalarAtom d) (fun z hz => (atom_bounds d z hz).1)
  rw [← degreeN_eq] at h
  exact h

/-- Encoding overflow with the coefficient cap satisfied. -/
theorem overflowCapPass_le (d : Degree) :
    prob (prodDist (degreeN d) (sigmaSig (degreeN d))) (overflowCapPass (degreeN d) d) ≤
      (overflowHi d : ℝ) := by
  have hs : 0 < sigmaSig (degreeN d) := by linarith [(sigmaSig_range d).1]
  rw [prob_overflowCapPass d _ hs]
  have h := Cert.ProductGrid.overflow_upper d (scalarAtom d)
    (fun z => (discreteGaussian_pos (one_div_ne_zero hs.ne') z).le)
    (fun z hz => (atom_bounds d z hz).2)
  rw [← degreeN_eq] at h
  exact h

private theorem delta_lt_one : deltaTheta < 1 := by rw [deltaTheta_eq]; norm_num

/-- What the coset averaging produces (`ϑ_s = gaussNorm/(√(2π)s)`, density bound of `distP`)
is below `cPlus` (`gaussNorm_bounds`). -/
theorem ratio_le_cPlus (n : ℕ) (σ : ℝ) (hσ : 5 / 4 ≤ σ) :
    (gaussNorm 0 (1 / σ) / (Real.sqrt (2 * Real.pi) * σ) / (1 - deltaTheta)) ^ (2 * n) ≤ cPlus n := by
  have hσ0 : 0 < σ := by linarith
  have hS : 0 < Real.sqrt (2 * Real.pi) * σ := by positivity
  have h1 : 0 < 1 - deltaTheta := by linarith [delta_lt_one]
  obtain ⟨g1, g2⟩ := gaussNorm_bounds 0 σ hσ
  have hg0 : 0 ≤ gaussNorm 0 (1 / σ) :=
    le_trans (mul_nonneg (by linarith [delta_lt_one]) hS.le) g1
  unfold cPlus
  apply pow_le_pow_left₀ (div_nonneg (div_nonneg hg0 hS.le) h1.le)
  apply div_le_div_of_nonneg_right _ h1.le
  rw [div_le_iff₀ hS]; exact g2

end FalconQ64.Math.GateNumbers
