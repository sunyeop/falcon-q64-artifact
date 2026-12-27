/-
Lifting all five local inequalities to a concatenation of sibling
runs.  No condition is imposed on their inputs or histories.
-/
import FalconQ64.Math.FullExpansionLevelLaw

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Level

open FalconQ64.Cert.Online (tauR)
open FalconQ64.Math.WalkError (tauR_nonneg hyp_mono hyp_scale hyp_add)

noncomputable section

variable {a b c d x y z : ℝ} {n k j : ℕ}

theorem pair_nonneg (x y : ℝ) : 0 ≤ pair x y := Real.sqrt_nonneg _

theorem pair_sq (x y : ℝ) : pair x y ^ 2 = x ^ 2 + y ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem pair_swap (x y : ℝ) : pair x y = pair y x := by unfold pair; rw [add_comm]

theorem pair_left (x y : ℝ) (hx : 0 ≤ x) : x ≤ pair x y := WalkError.le_hyp_left _ _ hx

theorem pair_right (x y : ℝ) (hy : 0 ≤ y) : y ≤ pair x y :=
  (pair_left y x hy).trans_eq (pair_swap _ _)

theorem pair_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ c) (hy : b ≤ d) :
    pair a b ≤ pair c d := hyp_mono ha hb hx hy

theorem pair_scale (hz : 0 ≤ z) (a b : ℝ) : pair (z*a) (z*b) = z * pair a b :=
  hyp_scale _ _ _ hz

theorem pair_add (a b c d : ℝ) : pair (a+c) (b+d) ≤ pair a b + pair c d :=
  hyp_add _ _ _ _

theorem pair_zero (hx : 0 ≤ x) : pair x 0 = x := by simp [pair, Real.sqrt_sq hx]

theorem pair_one : pair 1 1 = Real.sqrt 2 := by norm_num [pair]

/-- Coordinatewise evaluation of any nonnegative linear expression
commutes with concatenation up to a triangle inequality. -/
structure Joined (a b c : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  le : pair a b ≤ c

theorem joined (ha : 0 ≤ a) (hb : 0 ≤ b) : Joined a b (pair a b) := ⟨ha, hb, le_rfl⟩

theorem Joined.add (ha : Joined a b c) (hx : Joined x y z) :
    Joined (a+x) (b+y) (c+z) :=
  ⟨add_nonneg ha.left hx.left, add_nonneg ha.right hx.right,
   (pair_add _ _ _ _).trans (add_le_add ha.le hx.le)⟩

theorem Joined.scale (hz : 0 ≤ z) (ha : Joined a b c) : Joined (z*a) (z*b) (z*c) :=
  ⟨mul_nonneg hz ha.left, mul_nonneg hz ha.right,
   (pair_scale hz _ _).trans_le (mul_le_mul_of_nonneg_left ha.le hz)⟩

theorem Joined.lower (ha : Joined a b c) (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ a) (h2 : y ≤ b) :
    pair x y ≤ c := (pair_mono hx hy h1 h2).trans ha.le

theorem Joined.split (hh : Joined a b c) (ht : Joined x y z) :
    Joined (splitNoise a x) (splitNoise b y) (splitNoise c z) :=
  (ht.scale tauR_nonneg).add (hh.scale (mul_nonneg (Real.sqrt_nonneg _) tauR_nonneg))

theorem positive_join (a b : Norms) : Positive (join a b) :=
  ⟨pair_nonneg .., pair_nonneg .., pair_nonneg .., pair_nonneg .., pair_nonneg ..⟩

theorem Leaf.combine {r s : Norms} (hr : Positive r) (hs : Positive s)
    (hh : Joined a b c) (ha : Leaf n a r) (hb : Leaf n b s) : Leaf n c (join r s) :=
  ⟨((joined hr.E hs.E).scale (by norm_num : (0:ℝ) ≤ 1821/1000)).lower hr.U hs.U ha.U hb.U,
   (hh.scale tauR_nonneg).lower hr.V hs.V ha.V hb.V,
   ((hh.scale tauR_nonneg).scale (gain_nonneg n 0)).lower hr.ρ hs.ρ ha.ρ hb.ρ⟩

theorem Step.combine {r s R S : Norms} (hr : Positive r) (hs : Positive s)
    (hR : Positive R) (hS : Positive S) (hh : Joined a b c)
    (ha : Step n j a r R) (hb : Step n j b s S) : Step n j c (join r s) (join R S) := by
  have tu := joined hR.U hS.U
  have tt := joined hr.T hs.T
  have tv := joined hR.V hS.V
  have tr := joined hR.ρ hS.ρ
  have sp := hh.split tt
  have noise := hh.scale (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) tauR_nonneg)
  have u := (tu.scale (add_nonneg (shear_nonneg j) tauR_nonneg)).add
    (hh.scale (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) tauR_nonneg))
  have t := ((tt.add sp).add (tu.scale (ell_nonneg j))).add noise
  have v := ((tv.add sp).add (tu.scale tauR_nonneg)).add noise
  have g := ((sp.scale (shear_nonneg j)).add (tv.scale (ell_nonneg j))).add noise
  have ρ := tr.add (g.scale (gain_nonneg n j))
  exact ⟨congrArg₂ pair ha.E hb.E, u.lower hr.U hs.U ha.U hb.U, t.lower hR.T hS.T ha.T hb.T,
    v.lower hr.V hs.V ha.V hb.V, ρ.lower hr.ρ hs.ρ ha.ρ hb.ρ⟩

theorem Law.combine {r s : Profile} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : Law n k x r) (hb : Law n k y s) :
    Law n k (pair x y) (fun i => join (r i) (s i)) :=
  ⟨fun _ _ => positive_join _ _,
   ha.leaf.combine (ha.pos 0 (by omega)) (hb.pos 0 (by omega))
     ((joined hx hy).scale (count_nonneg k 0)) hb.leaf,
   fun i hi => (ha.step i hi).combine (ha.pos _ hi) (hb.pos _ hi) (ha.pos _ hi.le)
     (hb.pos _ hi.le) ((joined hx hy).scale (count_nonneg k (i+1))) (hb.step i hi)⟩

end

end FalconQ64.Math.FullExpansion.Level
