/-
Full version b4413e1, "A uniform hashed point". Every integer point has a
unique pair (target, full history). The two signs in GateEvents.xList are
opposite to the manuscript's. The final point theorem states the result
also for the manuscript's (b-z)B.
-/
import FalconQ64.Math.QueryGeometry
import FalconQ64.Math.FullReconstruction

set_option autoImplicit false

namespace FalconQ64.Math.FullUniform

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.Output
open FalconQ64.Spec.KeyDomain (Poly negMul qConst KeyCond Matching)
open FalconQ64.Math.Output.Aux
open FalconQ64.Math.GateEvents
open FalconQ64.Math.TargetCoset

variable {n : ℕ}

/-- The inverse traversal permutes all 2n integer coordinates. -/
theorem histVec_surjective (hn : n = 512 ∨ n = 1024) (u v : Poly n) :
    ∃ zs : List ℤ, zs.length = 2 * n ∧ histVec n zs = (u, v) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n = 2 ^ (d + 1) := by
    rcases hn with rfl | rfl
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
  let w (j : ℕ) := if h : j < n then u ⟨j, h⟩
    else if h' : j - n < n then v ⟨j-n, h'⟩ else 0
  let zs := (List.range (2 * n)).map fun i => w (stepCoord n i)
  have hl : zs.length = 2 * n := by simp [zs]
  have hg (j : ℕ) (hj : j < 2 * n) : zs.getD (coordStep n j) 0 = w j := by
    obtain ⟨he, hb⟩ := Math.Walk.stepCoord_coordStep d n hd j hj
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hb)]
    simp only [zs, List.getElem_map, List.getElem_range, he]
  refine ⟨zs, hl, Prod.ext ?_ ?_⟩
  · funext i
    change zs.getD (coordStep n i.val) 0 = u i
    rw [hg _ (by omega)]
    simp [w, i.isLt]
  · funext i
    change zs.getD (coordStep n (n+i.val)) 0 = v i
    rw [hg _ (by omega)]
    simp [w, i.isLt]

/-- Equality of the two adjugate coordinates implies equality of the
integer points. Multiplication by q cancels over ℤ. -/
private theorem adjugate_injective (f g F G x y x' y' : Poly n)
    (hntru : negMul f G - negMul g F = qConst n)
    (hf : negMul x f + negMul y g = negMul x' f + negMul y' g)
    (hF : negMul x F + negMul y G = negMul x' F + negMul y' G) : (x, y) = (x', y') := by
  let A : NR ℤ n := f
  let B : NR ℤ n := g
  let C : NR ℤ n := F
  let D : NR ℤ n := G
  let qN : NR ℤ n := qConst n
  let X : NR ℤ n := x
  let Y : NR ℤ n := y
  let U : NR ℤ n := x'
  let V : NR ℤ n := y'
  have hN : A * D - B * C = qN := hntru
  have h1 : X*A + Y*B = U*A + V*B := hf
  have h2 : X*C + Y*D = U*C + V*D := hF
  have cancel (a b : NR ℤ n) (he : a*qN = b*qN) : a = b := by
    funext i
    have hx : negMul a (qConst n) = negMul b (qConst n) := he
    have hx := (negMul_qConst (n := n) a).symm.trans (hx.trans (negMul_qConst (n := n) b))
    exact Int.eq_of_mul_eq_mul_left (by norm_num : (12289 : ℤ) ≠ 0) (congrFun hx i)
  refine Prod.ext (cancel X U ?_) (cancel Y V ?_)
  · calc
      X*qN = (X*A+Y*B)*D - (X*C+Y*D)*B := by rw [← hN]; ring
      _ = U*qN := by rw [h1, h2, ← hN]; ring
  · calc
      Y*qN = (X*C+Y*D)*A - (X*A+Y*B)*C := by rw [← hN]; ring
      _ = V*qN := by rw [h1, h2, ← hN]; ring

/-- The public congruence applied at residue zero gives the relation
between the two columns of the basis for every integer multiplier. -/
private theorem column_relation (f g F G : Poly n) (h : Fin n → ℕ)
    (hk : KeyCond n f g F G) (hm : Matching n f g h) (H : NR (ZMod 12289) n)
    (he : ∀ i, (h i : ZMod 12289) = KeyDomain.nttSlot n H i) (u v : Poly n) :
    cM 12289 (negMul u f + negMul v F) * H = cM 12289 (negMul u g + negMul v G) := by
  have h0 : ∀ k : Fin n, (0 : Poly n) k = cent 12289 (-negMul (0 : Poly n) F k) := by
    simp [negMul_zero_left, cent]
  have h1 : ∀ k : Fin n, (0 : Poly n) k = cent 12289 (negMul (0 : Poly n) f k) := by
    simp [negMul_zero_left, cent]
  have hx := FullReconstruction.verifier_congruence hk.deg f g F G h hk.ntru hm H he
    0 0 0 u v h0 h1
  have hp : FullReconstruction.point f g F G 0 0 u v =
      (-(negMul u g + negMul v G), negMul u f + negMul v F) := by
    ext <;> simp [FullReconstruction.point, negMul_zero_left]
  rw [hp] at hx
  have hZ : cM 12289 (0 : Poly n) = 0 := by funext i; simp [cM]; rfl
  change cM 12289 (-(negMul u g + negMul v G)) +
    cM 12289 (negMul u f + negMul v F) * H = cM 12289 (0 : Poly n) at hx
  rw [cM_neg, hZ] at hx
  exact (neg_add_eq_zero.mp hx).symm

/-- Recover the unique target represented by an integer point (x,y)
in the signaturePoint convention. Its public residue is -(x+yh). -/
private theorem residues (f g F G : Poly n) (h : Fin n → ℕ)
    (hk : KeyCond n f g F G) (hm : Matching n f g h) (x y : Poly n) :
    ∃ c : Fin n → Fin 12289,
      (∀ i, (12289 : ℤ) ∣ (a0Of F c - (negMul x F + negMul y G)) i) ∧
      (∀ i, (12289 : ℤ) ∣ (negMul x f + negMul y g + a1Of f c) i) := by
  obtain ⟨H, he⟩ := FullReconstruction.public_polynomial hk.deg h
  let qH : NR (ZMod 12289) n := H
  have h1 : cM 12289 y * cM 12289 f * qH = cM 12289 y * cM 12289 g := by
    have hc := column_relation f g F G h hk hm qH he y 0
    rwa [negMul_zero_left, negMul_zero_left, add_zero, add_zero, cM_mul, cM_mul] at hc
  have h2 : cM 12289 y * cM 12289 F * qH = cM 12289 y * cM 12289 G := by
    have hc := column_relation f g F G h hk hm qH he 0 y
    rwa [negMul_zero_left, negMul_zero_left, zero_add, zero_add, cM_mul, cM_mul] at hc
  let B := -(cM 12289 x + cM 12289 y * qH)
  let c : Fin n → Fin 12289 := fun i => ⟨(B i).val, (B i).val_lt⟩
  have hc : cM 12289 (cPoly c) = B := by
    funext i
    change ((((B i).val : ℕ) : ℤ) : ZMod 12289) = B i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have ha : cM 12289 (a0Of F c) = -cM 12289 (negMul (cPoly c) F) := by
    funext i
    simp [a0Of, NR_neg, cM, cent_cast]
  have hb : cM 12289 (a1Of f c) = cM 12289 (negMul (cPoly c) f) := by
    funext i
    exact cent_cast _ _
  refine ⟨c, ?_, ?_⟩
  · apply (cM_eq_zero_iff 12289 _).mp
    rw [cM_sub, ha, cM_add, cM_mul, cM_mul, cM_mul, hc, ← h2]
    unfold B
    ring
  · apply (cM_eq_zero_iff 12289 _).mp
    rw [cM_add, cM_add, hb, cM_mul, cM_mul, cM_mul, hc, ← h1]
    unfold B
    ring

/-- No restriction on the two integer polynomials. The adjugate
identities recover z even when the integer coordinates are large. -/
theorem signaturePoint_surjective (f g F G : Poly n) (h : Fin n → ℕ)
    (hk : KeyCond n f g F G) (hm : Matching n f g h) (x y : Poly n) :
    ∃ (c : Fin n → Fin 12289) (u v : Poly n),
      signaturePoint f g F G (a0Of F c) (a1Of f c) u v = (x, y) := by
  obtain ⟨c, h0, h1⟩ := residues f g F G h hk hm x y
  choose u hu using h0
  choose v hv using h1
  refine ⟨c, u, v, ?_⟩
  obtain ⟨i1, i2⟩ := coset_congruences f g F G hk.ntru (cPoly c) (a0Of F c) (a1Of f c)
    (a6_a0_cong F c) (a6_a1_cong f c) u v
  apply adjugate_injective f g F G
    (signaturePoint f g F G (a0Of F c) (a1Of f c) u v).1
    (signaturePoint f g F G (a0Of F c) (a1Of f c) u v).2 x y hk.ntru
  · rw [i1]
    funext k
    have h := hv k
    simp only [Pi.add_apply] at h ⊢
    omega
  · rw [i2]
    funext k
    have h := hu k
    simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
    omega

private theorem as_poly (xs : List ℤ) (hl : xs.length = n) :
    ∃ u : Poly n, List.ofFn u = xs := by
  subst n
  exact ⟨xs.get, List.ofFn_get xs⟩

theorem xList_surjective (f g F G : Poly n) (h : Fin n → ℕ)
    (hk : KeyCond n f g F G) (hm : Matching n f g h) (x : List ℤ) (hx : x.length = 2*n) :
    ∃ (c : Fin n → Fin 12289) (zs : List ℤ), zs.length = 2*n ∧ xList f g F G c zs = x := by
  obtain ⟨x₀, he₀⟩ := as_poly (n := n) (x.take n) (by rw [List.length_take, hx]; omega)
  obtain ⟨x₁, he₁⟩ := as_poly (n := n) (x.drop n) (by rw [List.length_drop, hx]; omega)
  obtain ⟨c, u, v, he⟩ := signaturePoint_surjective f g F G h hk hm x₀ x₁
  obtain ⟨zs, hl, hz⟩ := histVec_surjective hk.deg u v
  refine ⟨c, zs, hl, ?_⟩
  simp only [xList, hz, he, he₀, he₁, List.take_append_drop]

abbrev FullPath (n : ℕ) := (Fin n → Fin 12289) × {zs : List ℤ // zs.length = 2*n}

/-- Target and full path are recovered uniquely from a point list. -/
theorem xList_bijective (f g F G : Poly n) (h : Fin n → ℕ)
    (hk : KeyCond n f g F G) (hm : Matching n f g h) :
    Function.Bijective (fun p : FullPath n =>
      (⟨xList f g F G p.1 p.2.1, xList_length _ _ _ _ _ _⟩ :
        {x : List ℤ // x.length = 2*n})) := by
  constructor
  · rintro ⟨c, zs⟩ ⟨c', zs'⟩ he
    obtain ⟨h1, h2⟩ := xList_injective f g F G h hk hm c c' zs.1 zs'.1 zs.2 zs'.2
      (congrArg Subtype.val he)
    exact Prod.ext h1 (Subtype.ext h2)
  · rintro ⟨x, hx⟩
    obtain ⟨c, zs, hl, he⟩ := xList_surjective f g F G h hk hm x hx
    exact ⟨(c, ⟨zs, hl⟩), Subtype.ext he⟩

/-- Exact change of variables. Surjectivity is needed for a lower bound. -/
theorem coset_sum_eq (f g F G : Poly n) (h : Fin n → ℕ) (hkey : KeyCond n f g F G)
    (hmatch : Matching n f g h) (Φ : List ℤ → ℝ)
    (hΦL : ∀ x, x.length ≠ 2 * n → Φ x = 0) (hΦs : Summable Φ) :
    ∑ c : Fin n → Fin 12289,
        ∑' zs : List ℤ, (if zs.length = 2 * n then Φ (xList f g F G c zs) else 0) =
      ∑' x : List ℤ, Φ x := by
  classical
  let e : (Fin n → Fin 12289) × {zs : List ℤ | zs.length = 2 * n} → List ℤ :=
    fun p => xList f g F G p.1 p.2.1
  have he : Function.Injective e := by
    rintro ⟨c, z⟩ ⟨c', z'⟩ hcz
    obtain ⟨h1, h2⟩ := xList_injective f g F G h hkey hmatch c c' z.1 z'.1 z.2 z'.2 hcz
    subst h1
    exact Prod.ext rfl (Subtype.ext h2)
  have hs : Summable fun p => Φ (e p) := hΦs.comp_injective he
  have hinner : ∀ c : Fin n → Fin 12289,
      ∑' zs : List ℤ, (if zs.length = 2 * n then Φ (xList f g F G c zs) else 0) =
        ∑' z : {zs : List ℤ | zs.length = 2 * n}, Φ (e (c, z)) := by
    intro c
    show _ = ∑' z : {zs : List ℤ | zs.length = 2 * n}, Φ (xList f g F G c z.1)
    rw [tsum_subtype {zs : List ℤ | zs.length = 2 * n} (fun zs => Φ (xList f g F G c zs))]
    refine tsum_congr fun zs => ?_
    by_cases hz : zs.length = 2 * n <;> simp [Set.indicator, hz]
  have hrow : ∀ c, Summable fun z : {zs : List ℤ | zs.length = 2 * n} => Φ (e (c, z)) :=
    fun c => hs.comp_injective (fun z1 z2 hz => (Prod.mk.inj hz).2)
  calc ∑ c : Fin n → Fin 12289,
        ∑' zs : List ℤ, (if zs.length = 2 * n then Φ (xList f g F G c zs) else 0)
      = ∑ c, ∑' z : {zs : List ℤ | zs.length = 2 * n}, Φ (e (c, z)) :=
        Finset.sum_congr rfl fun c _ => hinner c
    _ = ∑' c, ∑' z : {zs : List ℤ | zs.length = 2 * n}, Φ (e (c, z)) := (tsum_fintype _).symm
    _ = ∑' p, Φ (e p) := (hs.tsum_prod' hrow).symm
    _ = ∑' x, Φ x := by
      apply he.tsum_eq
      intro x hx
      obtain ⟨c, zs, hl, heq⟩ := xList_surjective f g F G h hkey hmatch x
        (by by_contra hn; exact hx (hΦL x hn))
      exact ⟨(c, ⟨zs, hl⟩), heq⟩

/-- The paper uses the opposite sign to GateEvents.xList. -/
def paperList (f g F G : Poly n) (c : Fin n → Fin 12289) (zs : List ℤ) : List ℤ :=
  let X := FullReconstruction.point f g F G (a0Of F c) (a1Of f c)
    (histVec n zs).1 (histVec n zs).2
  List.ofFn X.1 ++ List.ofFn X.2

theorem paperList_eq (f g F G : Poly n) (c : Fin n → Fin 12289) (zs : List ℤ) :
    paperList f g F G c zs = (xList f g F G c zs).map Neg.neg := by
  simp [paperList, xList, FullReconstruction.signaturePoint_eq, List.map_ofFn,
    Function.comp_def]

/-- Every integer point corresponds to exactly one pair (c,z), in the sign
convention (b-z)B from the full version. -/
theorem paperList_unique (f g F G : Poly n) (h : Fin n → ℕ)
    (hk : KeyCond n f g F G) (hm : Matching n f g h) (x : List ℤ) (hx : x.length = 2*n) :
    ∃! p : FullPath n, paperList f g F G p.1 p.2.1 = x := by
  obtain ⟨c, zs, hl, he⟩ := xList_surjective f g F G h hk hm (x.map Neg.neg)
    (by simp [hx])
  refine ⟨(c, ⟨zs, hl⟩), ?_, ?_⟩
  · simp [paperList_eq, he, List.map_map]
  · rintro ⟨c', zs'⟩ hu
    have he' := congrArg (List.map Neg.neg) hu
    simp [paperList_eq, List.map_map] at he'
    obtain ⟨h1, h2⟩ := xList_injective f g F G h hk hm c' c zs'.1 zs zs'.2 hl
      (he'.trans he.symm)
    exact Prod.ext h1 (Subtype.ext h2)

end FalconQ64.Math.FullUniform
