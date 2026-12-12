/-
Geometry of the integer reference when averaging over signing targets.
The map from targets and paths to lattice points is injective. A product formula
for the path standard deviations gives a pointwise density bound.
-/
import FalconQ64.Math.IntegerReference
set_option autoImplicit false

namespace FalconQ64.Math.GateEvents

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly negMul)
open FalconQ64.Spec.Output (CandidateOutcome cent signaturePoint reconstructInteger paperGates
  normLimit Kn targetWords)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Math.CandidateDist (gaussPMF)

/-- `s0 = X0` of a point list. -/
def sBlock0 (n : ℕ) (x : List ℤ) : List ℤ := x.take n

/-- `s1 = −X1` of a point list. -/
def sBlock1 (n : ℕ) (x : List ℤ) : List ℤ := (x.drop n).map fun y => -y

/-- Coefficient cap violated: some `|x_j| > 840` (`‖(s0, s1)‖_∞ ≤ 840` fails). -/
def capFail : Set (List ℤ) := {x | ∃ y ∈ x, 840 < y.natAbs}

/-- Norm test violated: `‖x‖² > L_n` (`‖(s0, s1)‖² = ‖X‖²`). -/
def normFail (deg : Degree) : Set (List ℤ) := {x | (normLimit deg : ℤ) < (x.map (· ^ 2)).sum}

/-- Encoding budget exceeded: `Σ_j ⌊|s1_j|/128⌋ ≥ K_n` on the `s1` block. -/
def digitFail (n : ℕ) (deg : Degree) : Set (List ℤ) :=
  {x | Kn deg ≤ ((x.drop n).map fun y => y.natAbs / 128).sum}

/-- Both coefficient caps pass and the encoding requires at least K_n extra bits. -/
def overflowCapPass (n : ℕ) (deg : Degree) : Set (List ℤ) :=
  {x | x ∉ capFail ∧ x ∈ digitFail n deg}

/-- The paper's gates fail on the integer reconstruction `(s0, s1) = (X0, −X1)`. -/
def gateFail (n : ℕ) (deg : Degree) : Set (List ℤ) :=
  {x | paperGates deg (sBlock0 n x) (sBlock1 n x) = false}

/-! ### The product reference law -/

/-- `2n` i.i.d. scalar discrete Gaussians `D_{ℤ,s}` (center 0, width `s`): the comparison law of
the uniform-target averages (`Prod_s`). -/
noncomputable def prodDist (n : ℕ) (s : ℝ) : PMF (List ℤ) :=
  seqDist (fun _ => gaussPMF 0 (1 / s)) (2 * n) []

/-- On lists of length `2n` the gates fail iff the coefficient cap, the norm, or the digit count
under the cap fails. -/
theorem gateFail_eq (n : ℕ) (deg : Degree) (hn : Spec.Output.degreeN deg = n) (x : List ℤ)
    (hx : x.length = 2 * n) :
    x ∈ gateFail n deg ↔ x ∈ capFail ∨ x ∈ normFail deg ∨ x ∈ overflowCapPass n deg := by
  classical
  have hl0 : (sBlock0 n x).length = Spec.Output.degreeN deg := by
    simp only [sBlock0, List.length_take, hx, hn]; omega
  have hl1 : (sBlock1 n x).length = Spec.Output.degreeN deg := by
    simp only [sBlock1, List.length_map, List.length_drop, hx, hn]; omega
  have hsplit : x = sBlock0 n x ++ (x.drop n) := (List.take_append_drop n x).symm
  have hnorm : ((sBlock0 n x).map (· ^ 2)).sum + ((sBlock1 n x).map (· ^ 2)).sum =
      (x.map (· ^ 2)).sum := by
    conv_rhs => rw [hsplit]
    simp [sBlock1, List.map_append, List.sum_append, Function.comp_def]
  have hcap : ((sBlock0 n x ++ sBlock1 n x).all fun y => decide (y.natAbs ≤ 840)) = true ↔
      ∀ y ∈ x, y.natAbs ≤ 840 := by
    rw [List.all_eq_true]
    simp only [decide_eq_true_eq]
    constructor
    · intro hall y hy
      rw [hsplit, List.mem_append] at hy
      rcases hy with hy | hy
      · exact hall y (List.mem_append_left _ hy)
      · have := hall (-y) (List.mem_append_right (sBlock0 n x)
          (List.mem_map_of_mem (f := fun y : ℤ => -y) hy))
        simpa using this
    · intro hall y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact hall y (List.mem_of_mem_take hy)
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        simpa using hall z (List.mem_of_mem_drop hz)
  have hdig : ((sBlock1 n x).map fun y => y.natAbs / 128).sum =
      ((x.drop n).map fun y => y.natAbs / 128).sum := by
    simp [sBlock1, Function.comp_def]
  have hpg : paperGates deg (sBlock0 n x) (sBlock1 n x) = true ↔
      (x.map (· ^ 2)).sum ≤ (Spec.Output.normLimit deg : ℤ) ∧ (∀ y ∈ x, y.natAbs ≤ 840) ∧
        ((x.drop n).map fun y => y.natAbs / 128).sum < Spec.Output.Kn deg := by
    unfold paperGates
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, hcap]
    simp only [decide_eq_true_eq, hl0, hl1, true_and, hnorm, hdig]
    tauto
  have e : x ∈ gateFail n deg ↔ ¬ (paperGates deg (sBlock0 n x) (sBlock1 n x) = true) := by
    simp [gateFail]
  rw [e, hpg]
  simp only [capFail, normFail, overflowCapPass, digitFail, Set.mem_ofPred_eq]
  constructor
  · intro hng
    by_cases hB : ∀ y ∈ x, y.natAbs ≤ 840
    · by_cases hA : (x.map (· ^ 2)).sum ≤ (Spec.Output.normLimit deg : ℤ)
      · right; right
        refine ⟨fun ⟨y, hy, hy'⟩ => by have := hB y hy; omega, ?_⟩
        by_contra hC; exact hng ⟨hA, hB, by omega⟩
      · right; left; omega
    · left; push Not at hB; exact hB
  · rintro (⟨y, hy, hy'⟩ | hA | ⟨-, hC⟩) ⟨h1, h2, h3⟩
    · have := h2 y hy; omega
    · omega
    · omega

end FalconQ64.Math.GateEvents

namespace FalconQ64.Math.TargetCoset

open FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly negMul qConst KeyCond Matching)
open FalconQ64.Spec.Output (signaturePoint)
open FalconQ64.Math.GateEvents
open FalconQ64.Spec.PathDist

variable {n : ℕ}

theorem prob_map_preimage {α β : Type} (μ : PMF α) (f : α → β) (O : Set β) :
    prob (μ.map f) O = prob μ (f ⁻¹' O) := by
  unfold prob; rw [PMF.toOuterMeasure_map_apply]

/-! ### Coset identities -/

open FalconQ64.Math.Output.Aux (NR negMul_qConst exact_div_core cent_cast cM cM_mul) in
/-- Both coset identities for any residues `a0 ≡ −cF`, `a1 ≡ cf (mod q)`. -/
theorem coset_congruences (f g F G : Poly n) (hntru : negMul f G - negMul g F = qConst n)
    (c a0 a1 : Poly n) (hc0 : ∀ k, a0 k ≡ -negMul c F k [ZMOD 12289])
    (hc1 : ∀ k, a1 k ≡ negMul c f k [ZMOD 12289]) (z0 z1 : Poly n) :
    negMul (signaturePoint f g F G a0 a1 z0 z1).1 f +
        negMul (signaturePoint f g F G a0 a1 z0 z1).2 g = (fun k => 12289 * z1 k - a1 k) ∧
      negMul (signaturePoint f g F G a0 a1 z0 z1).1 F +
        negMul (signaturePoint f g F G a0 a1 z0 z1).2 G = (fun k => a0 k - 12289 * z0 k) := by
  obtain ⟨dB, dA⟩ := exact_div_core n f g F G hntru c a0 a1 hc0 hc1
  set A := negMul a0 f + negMul a1 F with hA
  set B := negMul a0 g + negMul a1 G with hB
  set K : Fin n → ℤ := fun k => A k / 12289 with hK
  set K' : Fin n → ℤ := fun k => B k / 12289 with hK'
  have eK : ∀ k, A k = 12289 * K k := fun k => (Int.mul_ediv_cancel' (dA k)).symm
  have eK' : ∀ k, B k = 12289 * K' k := fun k => (Int.mul_ediv_cancel' (dB k)).symm
  have hX1 : (signaturePoint f g F G a0 a1 z0 z1).1 =
      fun k => (negMul z0 g + negMul z1 G) k - K' k := by
    funext k; simp [signaturePoint, hK', hB, KeyDomain.q]
  have hX2 : (signaturePoint f g F G a0 a1 z0 z1).2 =
      fun k => -(negMul z0 f + negMul z1 F) k + K k := by
    funext k; simp [signaturePoint, hK, hA, KeyDomain.q]
  let fN : NR ℤ n := f
  let gN : NR ℤ n := g
  let FN : NR ℤ n := F
  let GN : NR ℤ n := G
  let z0N : NR ℤ n := z0
  let z1N : NR ℤ n := z1
  let a0N : NR ℤ n := a0
  let a1N : NR ℤ n := a1
  let KN : NR ℤ n := K
  let K'N : NR ℤ n := K'
  let qN : NR ℤ n := qConst n
  let X0N : NR ℤ n := (signaturePoint f g F G a0 a1 z0 z1).1
  let X1N : NR ℤ n := (signaturePoint f g F G a0 a1 z0 z1).2
  have eX0 : X0N = z0N * gN + z1N * GN - K'N := by
    funext k
    show (signaturePoint f g F G a0 a1 z0 z1).1 k = negMul z0 g k + negMul z1 G k - K' k
    rw [hX1]; rfl
  have eX1 : X1N = -(z0N * fN + z1N * FN) + KN := by
    funext k
    show (signaturePoint f g F G a0 a1 z0 z1).2 k = -(negMul z0 f k + negMul z1 F k) + K k
    rw [hX2]; rfl
  have hN : fN * GN - gN * FN = qN := by funext k; exact congrFun hntru k
  have hqC : ∀ x : NR ℤ n, x * qN = (12289 : ℤ) • x := by
    intro x; funext k
    exact congrFun (negMul_qConst (x : Fin n → ℤ)) k
  have hAK : a0N * fN + a1N * FN = (12289 : ℤ) • KN := by funext k; exact eK k
  have hBK : a0N * gN + a1N * GN = (12289 : ℤ) • K'N := by funext k; exact eK' k
  have cancel : ∀ x y : NR ℤ n, (12289 : ℤ) • x = (12289 : ℤ) • y → x = y := by
    intro x y hxy
    funext k
    have := congrArg (fun w : NR ℤ n => (w : Fin n → ℤ) k) hxy
    change (12289 : ℤ) * (x : Fin n → ℤ) k = 12289 * (y : Fin n → ℤ) k at this
    exact Int.eq_of_mul_eq_mul_left (by norm_num) this
  have hKK : K'N * fN - KN * gN = a1N := by
    refine cancel _ _ ?_
    rw [smul_sub, ← smul_mul_assoc, ← smul_mul_assoc, ← hAK, ← hBK, ← hqC, ← hN]
    ring
  have hKK2 : KN * GN - K'N * FN = a0N := by
    refine cancel _ _ ?_
    rw [smul_sub, ← smul_mul_assoc, ← smul_mul_assoc, ← hAK, ← hBK, ← hqC, ← hN]
    ring
  have i1 : X0N * fN + X1N * gN = (12289 : ℤ) • z1N - a1N := by
    rw [eX0, eX1, ← hKK, ← hqC, ← hN]; ring
  have i2 : X0N * FN + X1N * GN = a0N - (12289 : ℤ) • z0N := by
    rw [eX0, eX1, ← hKK2, ← hqC, ← hN]; ring
  refine ⟨?_, ?_⟩
  · funext k
    have := congrArg (fun w : NR ℤ n => (w : Fin n → ℤ) k) i1
    exact this
  · funext k
    have := congrArg (fun w : NR ℤ n => (w : Fin n → ℤ) k) i2
    exact this

open FalconQ64.Math.Output.Aux in
open FalconQ64.Spec.Output (modQ modP) in
/-- `cent_q(cf)` determines `c` (`f` is a unit modulo `q`: `Matching.f_unit`). -/
theorem target_eq_of_a1Of_eq (f g F G : Poly n) (h : Fin n → ℕ) (hkey : KeyCond n f g F G)
    (hmatch : Matching n f g h) (c c' : Fin n → Fin 12289)
    (ha : ∀ k, a1Of f c k = a1Of f c' k) : c = c' := by
  obtain ⟨d, rfl, hd1, hd⟩ := Math.Output.pow_of_hn n hkey.deg
  have hQ : modQ = modQ ∨ modQ = modP := Or.inl rfl
  have := prime_fact modQ hQ
  have hc : cM 12289 (negMul (cPoly c) f) = cM 12289 (negMul (cPoly c') f) := by
    funext k
    have := congrArg (fun x : ℤ => (x : ZMod 12289)) (ha k)
    simp only [a1Of, cent_cast] at this
    exact this
  have hev : ∀ p < 2 ^ d, evS (modQ.root : ZMod modQ.Q) d (cM 12289 (cPoly c)) p =
      evS (modQ.root : ZMod modQ.Q) d (cM 12289 (cPoly c')) p := by
    intro p hp
    have hf0 : evS (modQ.root : ZMod modQ.Q) d (cM 12289 f) p ≠ 0 := by
      have := hmatch.f_unit ⟨p, hp⟩
      rw [nttSlot_eq_evS d hd] at this
      exact this
    have e1 := evS_negMul _ (modQ.root : ZMod modQ.Q) (root_pow modQ hQ) d hd
      (cM 12289 (cPoly c)) (cM 12289 f) p
    have e2 := evS_negMul _ (modQ.root : ZMod modQ.Q) (root_pow modQ hQ) d hd
      (cM 12289 (cPoly c')) (cM 12289 f) p
    have h2 : evS (modQ.root : ZMod modQ.Q) d (negMul (cM 12289 (cPoly c)) (cM 12289 f)) p =
        evS (modQ.root : ZMod modQ.Q) d (negMul (cM 12289 (cPoly c')) (cM 12289 f)) p := by
      have h4 := congrArg (fun x : Fin (2 ^ d) → ZMod 12289 => evS (modQ.root : ZMod modQ.Q) d x p) hc
      rw [cM_mul, cM_mul] at h4
      exact h4
    rw [e1, e2] at h2
    exact mul_right_cancel₀ hf0 h2
  have hcM := evS_inj modQ hQ d hd _ _ hev
  funext k
  have h3 := congrFun hcM k
  simp only [cM, cPoly, Int.cast_natCast] at h3
  rw [ZMod.natCast_eq_natCast_iff'] at h3
  exact Fin.ext (by rwa [Nat.mod_eq_of_lt (c k).isLt, Nat.mod_eq_of_lt (c' k).isLt] at h3)

/-- The point list has length `2n`. -/
theorem xList_length (f g F G : Poly n) (c : Fin n → Fin 12289) (zs : List ℤ) :
    (xList f g F G c zs).length = 2 * n := by
  simp [xList]; omega

/-- Polynomial-level injectivity: `X` determines the target and the two blocks of `z`. -/
theorem signaturePoint_injective (f g F G : Poly n) (h : Fin n → ℕ) (hkey : KeyCond n f g F G)
    (hmatch : Matching n f g h) (c c' : Fin n → Fin 12289) (z0 z1 z0' z1' : Poly n)
    (heq : signaturePoint f g F G (a0Of F c) (a1Of f c) z0 z1 =
      signaturePoint f g F G (a0Of F c') (a1Of f c') z0' z1') :
    c = c' ∧ z0 = z0' ∧ z1 = z1' := by
  classical
  obtain ⟨i1, i2⟩ := coset_congruences f g F G hkey.ntru (cPoly c) (a0Of F c) (a1Of f c)
    (a6_a0_cong F c) (a6_a1_cong f c) z0 z1
  obtain ⟨i1', i2'⟩ := coset_congruences f g F G hkey.ntru (cPoly c') (a0Of F c') (a1Of f c')
    (a6_a0_cong F c') (a6_a1_cong f c') z0' z1'
  rw [heq] at i1 i2
  have e1 : ∀ k, 12289 * z1 k - a1Of f c k = 12289 * z1' k - a1Of f c' k :=
    fun k => congrFun (i1.symm.trans i1') k
  have ha1 : ∀ k, a1Of f c k = a1Of f c' k := by
    intro k
    have b1 := a6_cent_bound (negMul (cPoly c) f k)
    have b2 := a6_cent_bound (negMul (cPoly c') f k)
    have := e1 k
    simp only [a1Of] at this ⊢
    omega
  have hz1 : z1 = z1' := funext fun k => by have := e1 k; rw [ha1 k] at this; omega
  have hcc : c = c' := target_eq_of_a1Of_eq f g F G h hkey hmatch c c' ha1
  subst hcc
  have hz0 : z0 = z0' := funext fun k => by
    have := congrFun (i2.symm.trans i2') k
    omega
  exact ⟨rfl, hz0, hz1⟩

/-- `histVec` is injective on histories of length `2n` (`Math.Walk.coordStep_stepCoord`). -/
theorem histVec_injective (hn : n = 512 ∨ n = 1024) (zs zs' : List ℤ) (hl : zs.length = 2 * n)
    (hl' : zs'.length = 2 * n) (heq : histVec n zs = histVec n zs') : zs = zs' := by
  obtain ⟨d, rfl, hd1, hd⟩ := Math.Output.pow_of_hn n hn
  have hL : 2 ^ d = 2 ^ (d - 1 + 1) := by congr 1; omega
  apply List.ext_getElem (by rw [hl, hl'])
  intro i h1 h2
  have hi : i < 2 * 2 ^ d := by rw [← hl]; exact h1
  have hk : stepCoord (2 ^ d) i < 2 * 2 ^ d :=
    List.mem_range.1 ((Math.Walk.stepCoord_perm (d - 1) (2 ^ d) hL).subset
      (List.mem_map_of_mem (List.mem_range.2 hi)))
  have hck : coordStep (2 ^ d) (stepCoord (2 ^ d) i) = i :=
    Math.Walk.coordStep_stepCoord (d - 1) (2 ^ d) hL i hi
  have key : zs.getD (coordStep (2 ^ d) (stepCoord (2 ^ d) i)) 0 =
      zs'.getD (coordStep (2 ^ d) (stepCoord (2 ^ d) i)) 0 := by
    by_cases hkn : stepCoord (2 ^ d) i < 2 ^ d
    · have := congrFun (congrArg Prod.fst heq) ⟨stepCoord (2 ^ d) i, hkn⟩
      simpa [histVec] using this
    · have := congrFun (congrArg Prod.snd heq) ⟨stepCoord (2 ^ d) i - 2 ^ d, by omega⟩
      simp only [histVec] at this
      rwa [show 2 ^ d + (stepCoord (2 ^ d) i - 2 ^ d) = stepCoord (2 ^ d) i by omega] at this
  rw [hck, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at key
  exact key

/-- **Injectivity**: `(c, zs) ↦ X(zs, c)` is injective on histories of length `2n`. -/
theorem xList_injective (f g F G : Poly n) (h : Fin n → ℕ) (hkey : KeyCond n f g F G)
    (hmatch : Matching n f g h) (c c' : Fin n → Fin 12289) (zs zs' : List ℤ)
    (hl : zs.length = 2 * n) (hl' : zs'.length = 2 * n)
    (heq : xList f g F G c zs = xList f g F G c' zs') : c = c' ∧ zs = zs' := by
  simp only [xList] at heq
  obtain ⟨h1, h2⟩ := List.append_inj heq (by simp)
  have e1 := List.ofFn_injective h1
  have e2 := List.ofFn_injective h2
  obtain ⟨hc, h0, h1'⟩ := signaturePoint_injective f g F G h hkey hmatch c c' _ _ _ _
    (Prod.ext e1 e2)
  exact ⟨hc, histVec_injective hkey.deg zs zs' hl hl' (Prod.ext h0 h1')⟩

/-- Disjoint cosets bound the sum of a nonnegative summable Φ over targets and paths
by its sum over all point lists. -/
theorem coset_sum_le (f g F G : Poly n) (h : Fin n → ℕ) (hkey : KeyCond n f g F G)
    (hmatch : Matching n f g h) (Φ : List ℤ → ℝ) (hΦ0 : ∀ x, 0 ≤ Φ x) (hΦs : Summable Φ) :
    ∑ c : Fin n → Fin 12289,
        ∑' zs : List ℤ, (if zs.length = 2 * n then Φ (xList f g F G c zs) else 0) ≤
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
    _ ≤ ∑' x, Φ x := tsum_comp_le_tsum_of_inj hΦs hΦ0 he

end FalconQ64.Math.TargetCoset

namespace FalconQ64.Math.IdealGeometry

open FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly negMul KeyCond)
open FalconQ64.Math.Spectrum (slotDiag)

variable {n : ℕ} {f g F G : Poly n}

/-- `Π_{j < 2m} h(⌊j/2⌋) = Π_{p < m} h(p)²`. -/
theorem prod_split_halves (h : ℕ → ℝ) (m : ℕ) :
    ∏ j ∈ Finset.range (2 * m), h (j / 2) = ∏ p ∈ Finset.range m, h p ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega]
    ring

/-- **Width product.** `Π_j σ_j = σ_sig^{2n}/q^n` (each leaf slot is visited twice, widths
`σ_sig/√D` and `σ_sig √D/q`; equivalently `Π ‖V_j‖ = |det 𝓑| = q^n`). -/
theorem sigma_product (hK : KeyCond n f g F G) :
    ∏ j ∈ Finset.range (2 * n), stepSigma f g j = sigmaSig n ^ (2 * n) / 12289 ^ n := by
  obtain ⟨L, hn2, -, hnL, -⟩ := ig_rootMeans hK
  obtain ⟨M, hM⟩ : ∃ M, n / 2 = M := ⟨_, rfl⟩
  have hnM : n = 2 * M := by omega
  have hs := i2g_sigma_pos hK
  have hDpos : ∀ p < M, 0 < idealLeaf (slotDiag f g) (n / 2) p := fun p hp =>
    lt_of_lt_of_le (by norm_num) (ig_leaf_bounds hK p (by omega)).1
  have hw_lo : ∀ p < M, idealLeafSigma (slotDiag f g) n p =
      sigmaSig n / Real.sqrt (idealLeaf (slotDiag f g) (n / 2) p) := by
    intro p hp; unfold idealLeafSigma; rw [ite_eq_left (by omega)]
  have hw_hi : ∀ p < M, idealLeafSigma (slotDiag f g) n (M + (M - 1 - p)) =
      sigmaSig n * Real.sqrt (idealLeaf (slotDiag f g) (n / 2) p) / 12289 := by
    intro p hp; unfold idealLeafSigma; rw [ite_eq_right (by omega), show n - 1 - (M + (M - 1 - p)) = p by omega]
  have hslot1 : ∀ j < n, stepSlot n j = M + (M - 1 - j / 2) := by
    intro j hj; unfold stepSlot stepPos; split_ifs; simp only []; omega
  have hslot2 : ∀ j < n, stepSlot n (n + j) = M - 1 - j / 2 := by
    intro j hj; unfold stepSlot stepPos; split_ifs <;> simp only [] <;> omega
  have e1 : ∏ j ∈ Finset.range n, idealLeafSigma (slotDiag f g) n (stepSlot n j) =
      ∏ p ∈ Finset.range M, (sigmaSig n * Real.sqrt (idealLeaf (slotDiag f g) (n / 2) p) / 12289) ^ 2 := by
    calc ∏ j ∈ Finset.range n, idealLeafSigma (slotDiag f g) n (stepSlot n j)
        = ∏ j ∈ Finset.range (2 * M), (fun p => idealLeafSigma (slotDiag f g) n (M + (M - 1 - p))) (j / 2) := by
          rw [← hnM]
          exact Finset.prod_congr rfl fun j hj => by rw [hslot1 j (Finset.mem_range.1 hj)]
      _ = ∏ p ∈ Finset.range M, idealLeafSigma (slotDiag f g) n (M + (M - 1 - p)) ^ 2 :=
          prod_split_halves (fun p => idealLeafSigma (slotDiag f g) n (M + (M - 1 - p))) M
      _ = _ := Finset.prod_congr rfl fun p hp => by rw [hw_hi p (Finset.mem_range.1 hp)]
  have e2 : ∏ j ∈ Finset.range n, idealLeafSigma (slotDiag f g) n (stepSlot n (n + j)) =
      ∏ p ∈ Finset.range M, (sigmaSig n / Real.sqrt (idealLeaf (slotDiag f g) (n / 2) p)) ^ 2 := by
    calc ∏ j ∈ Finset.range n, idealLeafSigma (slotDiag f g) n (stepSlot n (n + j))
        = ∏ j ∈ Finset.range (2 * M), (fun p => idealLeafSigma (slotDiag f g) n (M - 1 - p)) (j / 2) := by
          rw [← hnM]
          exact Finset.prod_congr rfl fun j hj => by rw [hslot2 j (Finset.mem_range.1 hj)]
      _ = ∏ p ∈ Finset.range M, idealLeafSigma (slotDiag f g) n (M - 1 - p) ^ 2 :=
          prod_split_halves (fun p => idealLeafSigma (slotDiag f g) n (M - 1 - p)) M
      _ = ∏ p ∈ Finset.range M, idealLeafSigma (slotDiag f g) n p ^ 2 :=
          Finset.prod_range_reflect (fun p => idealLeafSigma (slotDiag f g) n p ^ 2) M
      _ = _ := Finset.prod_congr rfl fun p hp => by rw [hw_lo p (Finset.mem_range.1 hp)]
  have hterm : ∀ p ∈ Finset.range M,
      (sigmaSig n * Real.sqrt (idealLeaf (slotDiag f g) (n / 2) p) / 12289) ^ 2 *
        (sigmaSig n / Real.sqrt (idealLeaf (slotDiag f g) (n / 2) p)) ^ 2 =
      sigmaSig n ^ 4 / 12289 ^ 2 := by
    intro p hp
    have hD := hDpos p (Finset.mem_range.1 hp)
    have hsq := Real.sq_sqrt hD.le
    have hr := Real.sqrt_pos.2 hD
    rw [div_pow, mul_pow, div_pow, hsq]
    field_simp
  unfold stepSigma
  rw [two_mul, Finset.prod_range_add, e1, e2, ← Finset.prod_mul_distrib, Finset.prod_congr rfl hterm,
    Finset.prod_const, Finset.card_range, div_pow, ← pow_mul, ← pow_mul,
    show n + n = 4 * M by omega, show (12289 : ℝ) ^ n = 12289 ^ (2 * M) by rw [← hnM]]

end FalconQ64.Math.IdealGeometry

namespace FalconQ64.Math.IdealDensity

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly KeyCond)
open FalconQ64.Math.IdealGeometry
open FalconQ64.Math.CandidateDist (distP)
open scoped ENNReal

/-- The reference density `q^n e^{−‖x‖²/2s²}/(√(2π) s)^{2n}`, `s = σ_sig`. -/
noncomputable def refDens (n : ℕ) (x : Vec2 n) : ℝ :=
  (12289 : ℝ) ^ n * Real.exp (-sq2 x / (2 * sigmaSig n ^ 2)) /
    (Real.sqrt (2 * Real.pi) * sigmaSig n) ^ (2 * n)

variable {n : ℕ} {f g F G : Poly n}
/-- The density of `distP` is the product of the leaf Gaussians at the ideal centers of the full
history (KeyCond only; `CandidateDist.distP_dens` is the `SignerSetup` form). -/
theorem distP_dens_prod (hK : KeyCond n f g F G) (tg : Target) (zs : List ℤ) (hl : zs.length = 2 * n) :
    dens (distP f g F G tg) zs = ∏ j ∈ Finset.range (2 * n),
      discreteGaussian ((idealCenters f g F G tg (histFn zs)).getD j 0) (1 / stepSigma f g j)
        (zs.getD j 0) := by
  unfold dens
  rw [i2_distP_apply, ite_eq_left hl, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have hlen : (zs.take i).length = i := by simp only [List.length_take]; omega
  rw [i2_kernel_apply hK tg _ (by omega), ENNReal.toReal_ofReal
      (discreteGaussian_pos (one_div_ne_zero (i2_sigma_pos hK _ (by omega)).ne') _).le,
    i2KC_take hK tg zs i hi' (by omega), hlen]

/-- With the energy identity: `dens = e^{−‖X‖²/2s²}/Π_j Z_j`. -/
theorem distP_dens_exp (hK : KeyCond n f g F G) (tg : Target) (zs : List ℤ) (hl : zs.length = 2 * n) :
    dens (distP f g F G tg) zs =
      Real.exp (-sq2 (xOf f g F G tg zs) / (2 * sigmaSig n ^ 2)) /
        ∏ j ∈ Finset.range (2 * n),
          gaussNorm ((idealCenters f g F G tg (histFn zs)).getD j 0) (1 / stepSigma f g j) := by
  rw [distP_dens_prod hK tg zs hl]
  simp only [discreteGaussian]
  rw [Finset.prod_div_distrib]
  congr 1
  have hs := i2_sigmaSig_pos hK
  rw [show xOf f g F G tg zs = sigPointR f g F G tg (histFn zs) from rfl,
    energy_identity hK tg (histFn zs)]
  simp only [gaussWeight]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hσ := i2_sigma_pos hK j (Finset.mem_range.1 hj)
  unfold resid histFn
  field_simp

/-- **Density of `distP`.** On histories of length `2n`:
`(1+δ_θ)^{−2n} q^n e^{−‖X‖²/2s²}/(√(2π)s)^{2n} ≤ dens(distP)(z) ≤ (1−δ_θ)^{−2n} q^n e^{−‖X‖²/2s²}/(√(2π)s)^{2n}`. -/
theorem distP_dens_bounds (hK : KeyCond n f g F G) (tg : Target) (zs : List ℤ) (hl : zs.length = 2 * n) :
    refDens n (xOf f g F G tg zs) / (1 + deltaTheta) ^ (2 * n) ≤ dens (distP f g F G tg) zs ∧
      dens (distP f g F G tg) zs ≤ refDens n (xOf f g F G tg zs) / (1 - deltaTheta) ^ (2 * n) := by
  rw [distP_dens_exp hK tg zs hl]
  have hs := i2_sigmaSig_pos hK
  obtain ⟨hd0, hd1⟩ := i2_deltaTheta
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  set E := Real.exp (-sq2 (xOf f g F G tg zs) / (2 * sigmaSig n ^ 2)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set P := ∏ j ∈ Finset.range (2 * n),
    gaussNorm ((idealCenters f g F G tg (histFn zs)).getD j 0) (1 / stepSigma f g j) with hP
  have hW := sigma_product hK
  have hprod : ∀ r : ℝ, ∏ j ∈ Finset.range (2 * n), (r * (Real.sqrt (2 * Real.pi) * stepSigma f g j)) =
      r ^ (2 * n) * (Real.sqrt (2 * Real.pi) ^ (2 * n) * (sigmaSig n ^ (2 * n) / 12289 ^ n)) := by
    intro r
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_range, hW]
  have hPup : P ≤ (1 + deltaTheta) ^ (2 * n) *
      (Real.sqrt (2 * Real.pi) ^ (2 * n) * (sigmaSig n ^ (2 * n) / 12289 ^ n)) := by
    rw [← hprod]
    refine Finset.prod_le_prod₀ (fun j hj => (gaussNorm_pos (one_div_ne_zero
      (i2_sigma_pos hK j (Finset.mem_range.1 hj)).ne')).le) fun j hj => ?_
    exact (gaussNorm_bounds _ _ (stepSigma_ge hK j (Finset.mem_range.1 hj))).2
  have hPlo : (1 - deltaTheta) ^ (2 * n) *
      (Real.sqrt (2 * Real.pi) ^ (2 * n) * (sigmaSig n ^ (2 * n) / 12289 ^ n)) ≤ P := by
    rw [← hprod]
    refine Finset.prod_le_prod₀ (fun j hj => ?_) fun j hj => ?_
    · have := i2_sigma_pos hK j (Finset.mem_range.1 hj)
      have : 0 < 1 - deltaTheta := by linarith
      positivity
    · exact (gaussNorm_bounds _ _ (stepSigma_ge hK j (Finset.mem_range.1 hj))).1
  have hPpos : 0 < P := Finset.prod_pos fun j hj =>
    gaussNorm_pos (one_div_ne_zero (i2_sigma_pos hK j (Finset.mem_range.1 hj)).ne')
  have hform : ∀ r : ℝ, r ≠ 0 → refDens n (xOf f g F G tg zs) / r ^ (2 * n) =
      E / (r ^ (2 * n) * (Real.sqrt (2 * Real.pi) ^ (2 * n) * (sigmaSig n ^ (2 * n) / 12289 ^ n))) := by
    intro r hr
    unfold refDens
    rw [← hE, mul_pow]
    have : (0 : ℝ) < 12289 ^ n := by positivity
    have : 0 < Real.sqrt (2 * Real.pi) ^ (2 * n) := by positivity
    have : 0 < sigmaSig n ^ (2 * n) := by positivity
    have : r ^ (2 * n) ≠ 0 := pow_ne_zero _ hr
    field_simp
  constructor
  · rw [hform _ (by linarith)]
    exact div_le_div_of_nonneg_left hE0 hPpos hPup
  · rw [hform _ (by linarith)]
    have : 0 < (1 - deltaTheta) ^ (2 * n) *
        (Real.sqrt (2 * Real.pi) ^ (2 * n) * (sigmaSig n ^ (2 * n) / 12289 ^ n)) := by
      have : 0 < 1 - deltaTheta := by linarith
      positivity
    exact div_le_div_of_nonneg_left hE0 this hPlo

end FalconQ64.Math.IdealDensity
