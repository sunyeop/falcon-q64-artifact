/-
Full paper, sections `sec:reconstruction-main` and `sec:output-map-coupling`.
The paper uses X = (b - z) B = (s₁, s₂). The modular implementation tests
(-s₁, s₂) and encodes s₂. Relate these signs to the earlier Lean definitions
without changing any gate or the transmitted bytes.
-/
import FalconQ64.Math.Output

set_option autoImplicit false

namespace FalconQ64.Math.FullReconstruction

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Spec.KeyDomain (Poly negMul qConst Matching)

variable {n : ℕ}

/-- Integer candidate (s₁,s₂). The two divisions are exact for the target
and key satisfying the hypotheses of `point_scaled`. -/
def point (f g F G a0 a1 z0 z1 : Poly n) : Poly n × Poly n :=
  (fun k => (negMul a0 g + negMul a1 G) k / 12289 - (negMul z0 g + negMul z1 G) k,
   fun k => (negMul z0 f + negMul z1 F) k - (negMul a0 f + negMul a1 F) k / 12289)

/-- Clear the denominator in the full paper's expression (b - z) B, where
b = (a₀,a₁)/q and the basis rows are (g,-f) and (G,-F). -/
theorem point_scaled (f g F G c a0 a1 z0 z1 : Poly n)
    (hntru : negMul f G - negMul g F = qConst n)
    (ha0 : ∀ k, a0 k = cent 12289 (-negMul c F k))
    (ha1 : ∀ k, a1 k = cent 12289 (negMul c f k)) (k : Fin n) :
    12289 * (point f g F G a0 a1 z0 z1).1 k =
      (negMul a0 g + negMul a1 G) k - 12289 * (negMul z0 g + negMul z1 G) k ∧
    12289 * (point f g F G a0 a1 z0 z1).2 k =
      12289 * (negMul z0 f + negMul z1 F) k - (negMul a0 f + negMul a1 F) k := by
  obtain ⟨hg, hf⟩ := Output.Aux.exact_div_core n f g F G hntru c a0 a1
    (fun i => by
      rw [ha0 i]
      exact (ZMod.intCast_eq_intCast_iff' _ _ _).1 (Output.Aux.cent_cast 12289 _))
    (fun i => by
      rw [ha1 i]
      exact (ZMod.intCast_eq_intCast_iff' _ _ _).1 (Output.Aux.cent_cast 12289 _))
  constructor
  · simp only [point, mul_sub, Int.mul_ediv_cancel' (hg k)]
  · simp only [point, mul_sub, Int.mul_ediv_cancel' (hf k)]

private theorem lift_center (a b : Poly n) (ha : ∀ k, a k = cent 12289 (b k)) :
    ∃ u : Poly n, ∀ k, a k = b k + 12289 * u k := by
  have he : ∀ k, ∃ y : ℤ, a k - b k = 12289 * y := by
    intro k
    have h : a k ≡ b k [ZMOD 12289] := by
      rw [ha k]
      exact (ZMod.intCast_eq_intCast_iff' _ _ _).1 (Output.Aux.cent_cast 12289 _)
    exact Int.modEq_iff_dvd.mp h.symm
  choose u hu using he
  exact ⟨u, fun k => by have := hu k; omega⟩

open Output.Aux (NR negMul_qConst) in
/-- Every integer candidate is in (c,0) + Λ. The two witnesses are the
integer coefficients of the two basis rows, without any size restriction. -/
theorem point_in_coset (f g F G c a0 a1 z0 z1 : Poly n)
    (hntru : negMul f G - negMul g F = qConst n)
    (ha0 : ∀ k, a0 k = cent 12289 (-negMul c F k))
    (ha1 : ∀ k, a1 k = cent 12289 (negMul c f k)) :
    ∃ x y : Poly n, point f g F G a0 a1 z0 z1 =
      (c + (negMul x g + negMul y G), -(negMul x f + negMul y F)) := by
  obtain ⟨u, hu⟩ := lift_center a0 (-negMul c F) ha0
  obtain ⟨v, hv⟩ := lift_center a1 (negMul c f) ha1
  refine ⟨u - z0, v - z1, ?_⟩
  let qN : NR ℤ n := qConst n
  let fN : NR ℤ n := f
  let gN : NR ℤ n := g
  let FN : NR ℤ n := F
  let GN : NR ℤ n := G
  let cN : NR ℤ n := c
  let aN : NR ℤ n := a0
  let bN : NR ℤ n := a1
  let zN : NR ℤ n := z0
  let wN : NR ℤ n := z1
  let uN : NR ℤ n := u
  let vN : NR ℤ n := v
  have hq (p : NR ℤ n) : p * qN = (12289 : ℤ) • p := by
    funext k
    exact congrFun (negMul_qConst p) k
  have hN : fN * GN - gN * FN = qN := hntru
  have h0 : aN = -(cN * FN) + uN * qN := by
    rw [hq]
    funext k
    exact hu k
  have h1 : bN = cN * fN + vN * qN := by
    rw [hq]
    funext k
    exact hv k
  have hx : aN * gN + bN * GN - (zN * gN + wN * GN) * qN =
      (cN + ((uN - zN) * gN + (vN - wN) * GN)) * qN := by
    rw [h0, h1, ← hN]
    ring
  have hy : (zN * fN + wN * FN) * qN - (aN * fN + bN * FN) =
      (-((uN - zN) * fN + (vN - wN) * FN)) * qN := by
    rw [h0, h1]
    ring
  rw [hq, hq] at hx hy
  apply Prod.ext <;> funext k <;> apply Int.eq_of_mul_eq_mul_left (show (12289 : ℤ) ≠ 0 by norm_num)
  · rw [(point_scaled f g F G c a0 a1 z0 z1 hntru ha0 ha1 k).1]
    exact congrArg (fun p : NR ℤ n => p k) hx
  · rw [(point_scaled f g F G c a0 a1 z0 z1 hntru ha0 ha1 k).2]
    exact congrArg (fun p : NR ℤ n => p k) hy

open Output.Aux in
/-- The public key is stored by slots. The coefficient polynomial used in
the verifier formula exists for every such slot vector. -/
theorem public_polynomial (hn : n = 512 ∨ n = 1024) (hpub : Fin n → ℕ) :
    ∃ h : Fin n → ZMod 12289, ∀ i, (hpub i : ZMod 12289) = KeyDomain.nttSlot n h i := by
  obtain ⟨d, rfl, _, hd⟩ := Output.pow_of_hn n hn
  obtain ⟨h, hh⟩ := evS_surj modQ (.inl rfl) d hd (fun i => (hpub i : ZMod 12289))
  refine ⟨h, fun i => ?_⟩
  rw [nttSlot_eq_evS d hd, hh]

open Output.Aux in
private theorem matching_products (hn : n = 512 ∨ n = 1024)
    (f g F G : Poly n) (hpub : Fin n → ℕ)
    (hntru : negMul f G - negMul g F = qConst n) (hmatch : Matching n f g hpub)
    (h : Fin n → ZMod 12289) (hh : ∀ i, (hpub i : ZMod 12289) = KeyDomain.nttSlot n h i) :
    negMul (castMod 12289 f) h = castMod 12289 g ∧
      negMul (castMod 12289 F) h = castMod 12289 G := by
  obtain ⟨d, rfl, _, hd⟩ := Output.pow_of_hn n hn
  have hQ : modQ = modQ ∨ modQ = modP := .inl rfl
  let H : NR (ZMod 12289) (2 ^ d) := h
  have hf : negMul (castMod 12289 f) h = castMod 12289 g := by
    apply evS_inj modQ hQ d hd
    intro p hp
    rw [evS_negMul _ _ (root_pow modQ hQ) d hd]
    have hm := hmatch.binds ⟨p, hp⟩
    rw [hh, nttSlot_eq_evS d hd, nttSlot_eq_evS d hd, nttSlot_eq_evS d hd] at hm
    exact hm
  refine ⟨hf, ?_⟩
  have hf' : cM 12289 f * H = cM 12289 g := hf
  have hN : cM 12289 f * cM 12289 G = cM 12289 g * cM 12289 F := by
    apply sub_eq_zero.mp
    rw [← cM_mul, ← cM_mul, ← cM_sub, hntru, cM_qConst]
  have hG : cM 12289 f * (cM 12289 F * H) = cM 12289 f * cM 12289 G := by
    rw [mul_left_comm, hf', hN, mul_comm]
  have hG' : negMul (castMod 12289 f) (negMul (castMod 12289 F) h) =
      negMul (castMod 12289 f) (castMod 12289 G) := hG
  apply evS_inj modQ hQ d hd
  intro p hp
  have := prime_fact modQ hQ
  have hnz := hmatch.f_unit ⟨p, hp⟩
  rw [nttSlot_eq_evS d hd] at hnz
  have he := congrArg (fun a => evS (modQ.root : ZMod modQ.Q) d a p) hG'
  simp only [] at he
  rw [evS_negMul _ _ (root_pow modQ hQ) d hd (castMod 12289 f) _,
    evS_negMul _ _ (root_pow modQ hQ) d hd (castMod 12289 f) _] at he
  exact mul_left_cancel₀ hnz he

open Output.Aux in
/-- On all paths the integer candidate satisfies the public equation.
The statement uses the paper's signs, so the first component is s₁. -/
theorem verifier_congruence (hn : n = 512 ∨ n = 1024)
    (f g F G : Poly n) (hpub : Fin n → ℕ)
    (hntru : negMul f G - negMul g F = qConst n) (hmatch : Matching n f g hpub)
    (h : Fin n → ZMod 12289) (hh : ∀ i, (hpub i : ZMod 12289) = KeyDomain.nttSlot n h i)
    (c a0 a1 z0 z1 : Poly n)
    (ha0 : ∀ k, a0 k = cent 12289 (-negMul c F k))
    (ha1 : ∀ k, a1 k = cent 12289 (negMul c f k)) :
    castMod 12289 (point f g F G a0 a1 z0 z1).1 +
      negMul (castMod 12289 (point f g F G a0 a1 z0 z1).2) h = castMod 12289 c := by
  obtain ⟨x, y, he⟩ := point_in_coset f g F G c a0 a1 z0 z1 hntru ha0 ha1
  obtain ⟨hf, hF⟩ := matching_products hn f g F G hpub hntru hmatch h hh
  let H : NR (ZMod 12289) n := h
  have hf' : cM 12289 f * H = cM 12289 g := hf
  have hF' : cM 12289 F * H = cM 12289 G := hF
  rw [he]
  change cM 12289 (c + (negMul x g + negMul y G)) +
    cM 12289 (-(negMul x f + negMul y F)) * H = cM 12289 c
  simp only [cM_add, cM_neg, cM_mul, neg_mul, add_mul, mul_assoc, hf', hF']
  ring

/-- The centered public reconstruction returns s₁ whenever s₁ itself is
in range. No bound on s₂ or on the two sample vectors is required. -/
theorem verifier_centered (hn : n = 512 ∨ n = 1024)
    (f g F G : Poly n) (hpub : Fin n → ℕ)
    (hntru : negMul f G - negMul g F = qConst n) (hmatch : Matching n f g hpub)
    (h : Fin n → ZMod 12289) (hh : ∀ i, (hpub i : ZMod 12289) = KeyDomain.nttSlot n h i)
    (c a0 a1 z0 z1 : Poly n)
    (ha0 : ∀ k, a0 k = cent 12289 (-negMul c F k))
    (ha1 : ∀ k, a1 k = cent 12289 (negMul c f k))
    (hX : ∀ k, |(point f g F G a0 a1 z0 z1).1 k| < 6145) (k : Fin n) :
    cent 12289 ((castMod 12289 c - negMul (castMod 12289 (point f g F G a0 a1 z0 z1).2) h) k).val =
      (point f g F G a0 a1 z0 z1).1 k := by
  have he := eq_sub_of_add_eq (verifier_congruence hn f g F G hpub hntru hmatch h hh
    c a0 a1 z0 z1 ha0 ha1)
  rw [← he, Output.Aux.cent_congr 12289 _ ((point f g F G a0 a1 z0 z1).1 k)
    (by rw [← ZMod.intCast_eq_intCast_iff']; simp [castMod])]
  apply Output.Aux.cent_small 12289 (by norm_num)
  have := hX k
  norm_num
  omega

theorem signaturePoint_eq (f g F G a0 a1 z0 z1 : Poly n) :
    signaturePoint f g F G a0 a1 z0 z1 =
      (-(point f g F G a0 a1 z0 z1).1, -(point f g F G a0 a1 z0 z1).2) := by
  apply Prod.ext <;> funext k <;> simp [signaturePoint, point, KeyDomain.q]
  ring

theorem reconstruction_eq (f g F G a0 a1 z0 z1 : Poly n) :
    reconstructInteger f g F G a0 a1 z0 z1 =
      (-(point f g F G a0 a1 z0 z1).1, (point f g F G a0 a1 z0 z1).2) := by
  simp [reconstructInteger, signaturePoint_eq]

/-- The predicate on the left is the complement of `GateEvents.bad`
after substituting its two target and two history polynomials. -/
theorem regular_iff (f g F G a0 a1 z0 z1 : Poly n) :
    (¬ ((∃ k, 18433 ≤ |z0 k| ∨ 18433 ≤ |z1 k|) ∨
      ∃ y ∈ List.ofFn (signaturePoint f g F G a0 a1 z0 z1).1 ++
        List.ofFn (signaturePoint f g F G a0 a1 z0 z1).2, 6145 ≤ |y|)) ↔
    (∀ k, |z0 k| < 18433 ∧ |z1 k| < 18433) ∧
      (∀ k, |(point f g F G a0 a1 z0 z1).1 k| < 6145 ∧
        |(point f g F G a0 a1 z0 z1).2 k| < 6145) := by
  rw [signaturePoint_eq]
  set X := point f g F G a0 a1 z0 z1
  constructor
  · intro h
    refine ⟨fun k => ⟨lt_of_not_ge fun hz => h (.inl ⟨k, .inl hz⟩),
      lt_of_not_ge fun hz => h (.inl ⟨k, .inr hz⟩)⟩, fun k => ?_⟩
    have small : ∀ y ∈ List.ofFn (-X.1) ++ List.ofFn (-X.2), |y| < 6145 :=
      fun y hy => lt_of_not_ge fun hlarge => h (.inr ⟨y, hy, hlarge⟩)
    constructor
    · simpa using small ((-X.1) k)
        (List.mem_append.2 (.inl ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)))
    · simpa using small ((-X.2) k)
        (List.mem_append.2 (.inr ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)))
  · rintro ⟨hz, hX⟩ (⟨k, hk⟩ | ⟨y, hy, hlarge⟩)
    · exact hk.elim (not_le_of_gt (hz k).1) (not_le_of_gt (hz k).2)
    · rcases List.mem_append.1 hy with h | h
      · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 h
        exact (not_le_of_gt (hX k).1) (by simpa using hlarge)
      · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 h
        exact (not_le_of_gt (hX k).2) (by simpa using hlarge)

theorem gates_neg_first (deg : Degree) (a b : List ℤ) :
    paperGates deg (a.map (fun x => -x)) b = paperGates deg a b := by
  simp [paperGates, List.all_append, List.all_map, List.map_map, Function.comp_def]

/-- The full paper's integer output uses the tests on (s₁,s₂) and encodes s₂. -/
def outcome (deg : Degree) (logn : ℕ) (salt : List ℕ)
    (f g F G a0 a1 z0 z1 : Poly n) : CandidateOutcome :=
  let X := point f g F G a0 a1 z0 z1
  if paperGates deg (List.ofFn X.1) (List.ofFn X.2) then
    .accept (sigHeader logn :: salt ++ encodePaper (List.ofFn X.2) (encCapacity deg))
  else .retry

/-- Equality on every integer path, including paths outside the machine range. -/
theorem integerOutcome_eq (deg : Degree) (logn : ℕ) (salt : List ℕ)
    (f g F G a0 a1 z0 z1 : Poly n) :
    integerOutcome deg logn salt f g F G a0 a1 z0 z1 =
      outcome deg logn salt f g F G a0 a1 z0 z1 := by
  have hneg (u : Poly n) : List.ofFn (-u) = (List.ofFn u).map (fun x => -x) := by
    rw [List.map_ofFn]
    rfl
  simp only [integerOutcome, outcome, reconstruction_eq, hneg, gates_neg_first]

theorem outcome_ne_failure (deg : Degree) (logn : ℕ) (salt : List ℕ)
    (f g F G a0 a1 z0 z1 : Poly n) :
    outcome deg logn salt f g F G a0 a1 z0 z1 ≠ .arithmeticFailure := by
  dsimp only [outcome]
  split_ifs <;> simp

/-- The transformed target is a vector of n canonical words modulo q. -/
theorem targetWords_spec (hn : n = 512 ∨ n = 1024) (c : Poly n)
    (hc : ∀ k, 0 ≤ c k ∧ c k < 12289) :
    (targetWords (List.ofFn c)).length = n ∧
    Output.Aux.Canon 12289 (targetWords (List.ofFn c)) := by
  obtain ⟨d, rfl, _, _⟩ := Output.pow_of_hn n hn
  have hex : Output.Aux.Canon modQ.Q (extToInt modQ (List.ofFn c)) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    rw [Output.Aux.extWord_eq modQ (by norm_num) (by norm_num) _ (hc k).1 (hc k).2]
    have := hc k
    simp only [Nat.cast_ofNat]
    split <;> omega
  obtain ⟨hl, hr, _⟩ := Output.Aux.intToNtt_spec modQ (.inl rfl) d _ (by simp [extToInt]) hex
  exact ⟨hl, hr⟩

theorem targetWords_canonical (hn : n = 512 ∨ n = 1024) (c : Poly n)
    (hc : ∀ k, 0 ≤ c k ∧ c k < 12289) :
    Output.Aux.Canon 12289 (targetWords (List.ofFn c)) :=
  (targetWords_spec hn c hc).2

private theorem half_bound (f g F G a0 a1 z0 z1 : Poly n)
    (hX : ∀ k, |(point f g F G a0 a1 z0 z1).1 k| < 6145 ∧
      |(point f g F G a0 a1 z0 z1).2 k| < 6145) (k : Fin n) :
    2 * |(signaturePoint f g F G a0 a1 z0 z1).1 k| < 12289 ∧
    2 * |(signaturePoint f g F G a0 a1 z0 z1).2 k| < 12289 := by
  simp only [signaturePoint_eq, Pi.neg_apply, abs_neg]
  have := hX k
  omega

/-- Full paper, modular formulas for (s₁,s₂), with h in coefficient form. -/
def modular (f F : Poly n) (h : Fin n → ZMod 12289) (c a0 a1 z0 z1 : Poly n) :
    Poly n × Poly n :=
  let u0 := castMod 18433 (fun k => z0 k - 3 * a0 k)
  let u1 := castMod 18433 (fun k => z1 k - 3 * a1 k)
  let v := negMul u0 (castMod 18433 f) + negMul u1 (castMod 18433 F)
  let s2 := fun k => cent 18433 (v k).val
  let w := castMod 12289 c - negMul (castMod 12289 s2) h
  (fun k => cent 12289 (w k).val, s2)

private theorem cent_neg_q (x y : ZMod 12289) :
    cent 12289 (x - y).val = -cent 12289 (y - x).val := by
  rw [Output.Aux.cent_congr 12289 _ (-cent 12289 (y - x).val)
    (by rw [← ZMod.intCast_eq_intCast_iff']; simp [Output.Aux.cent_cast, neg_sub])]
  apply Output.Aux.cent_small 12289 (by norm_num)
  have h := Int.emod_lt_of_pos ((y - x).val : ℤ) (show (0 : ℤ) < 12289 by norm_num)
  have h' := Int.emod_nonneg ((y - x).val : ℤ) (show (12289 : ℤ) ≠ 0 by norm_num)
  simp only [abs_neg, cent, Nat.cast_ofNat]
  split <;> rw [abs_eq_max_neg] <;> omega

theorem reconstructPaper_eq (f F : Poly n) (h : Fin n → ZMod 12289) (c a0 a1 z0 z1 : Poly n) :
    reconstructPaper f F h c a0 a1 z0 z1 =
      (-(modular f F h c a0 a1 z0 z1).1, (modular f F h c a0 a1 z0 z1).2) := by
  refine Prod.ext ?_ rfl
  funext k
  exact cent_neg_q (negMul (castMod 12289 (modular f F h c a0 a1 z0 z1).2) h k)
    (castMod 12289 c k)

/-- This identity compares two mathematical maps. The sampler coordinates
are unrestricted because the reductions in `modular` use exact integers. -/
theorem modular_eq (hn : n = 512 ∨ n = 1024)
    (f g F G : Poly n) (hpub : Fin n → ℕ)
    (hntru : negMul f G - negMul g F = qConst n) (hmatch : Matching n f g hpub)
    (h : Fin n → ZMod 12289) (hh : ∀ i, (hpub i : ZMod 12289) = KeyDomain.nttSlot n h i)
    (c a0 a1 z0 z1 : Poly n)
    (ha0 : ∀ k, a0 k = cent 12289 (-negMul c F k))
    (ha1 : ∀ k, a1 k = cent 12289 (negMul c f k))
    (hX : ∀ k, |(point f g F G a0 a1 z0 z1).1 k| < 6145 ∧
      |(point f g F G a0 a1 z0 z1).2 k| < 6145) :
    modular f F h c a0 a1 z0 z1 = point f g F G a0 a1 z0 z1 := by
  obtain ⟨d, rfl, _, hd⟩ := Output.pow_of_hn n hn
  have he := Output.Aux.recon_match d hd f g F G hpub hntru hmatch c a0 a1 z0 z1
    ha0 ha1 (half_bound _ _ _ _ _ _ _ _ hX) h hh
  rw [reconstructPaper_eq, reconstruction_eq] at he
  simp only [Prod.mk.injEq, neg_inj] at he
  exact Prod.ext he.1 he.2

/-- Exact word correspondence, with no smallness condition on the
integer candidate and no determinant or matching assumption on the key. -/
theorem words_modular (hn : n = 512 ∨ n = 1024)
    (f F : Poly n) (hpub : Fin n → ℕ) (hcan : ∀ i, hpub i < 12289)
    (h : Fin n → ZMod 12289) (hh : ∀ i, (hpub i : ZMod 12289) = KeyDomain.nttSlot n h i)
    (hf : ∀ k, -128 ≤ f k ∧ f k < 128) (hF : ∀ k, -128 ≤ F k ∧ F k < 128)
    (c : Poly n) (hc : ∀ k, 0 ≤ c k ∧ c k < 12289)
    (a0 a1 z0 z1 : Poly n) (ha : ∀ k, |a0 k| < 18433 ∧ |a1 k| < 18433)
    (hz : ∀ k, |z0 k| < 18433 ∧ |z1 k| < 18433) :
    reconstructWords ((List.ofFn hpub).map Storage.hStored) (keyWordsP (List.ofFn f))
        (keyWordsP (List.ofFn F)) (targetWords (List.ofFn c)) (List.ofFn a1) (List.ofFn a0)
        (List.ofFn z0) (List.ofFn z1) =
      (List.ofFn (-(modular f F h c a0 a1 z0 z1).1),
       List.ofFn (modular f F h c a0 a1 z0 z1).2) := by
  obtain ⟨d, rfl, hd1, hd⟩ := Output.pow_of_hn n hn
  rw [Output.Aux.recon_words_paper d hd1 hd f F
    (fun k => abs_lt.mpr (by have := hf k; omega))
    (fun k => abs_lt.mpr (by have := hF k; omega))
    h hpub hcan (fun i => by rw [hh i, Output.Aux.nttSlot_eq_evS d hd]) c hc a0 a1 z0 z1
    (fun k => (ha k).1) (fun k => (ha k).2) (fun k => (hz k).1) (fun k => (hz k).2),
    reconstructPaper_eq]

/-- Coefficients of the two Rust buffers before the gates, including rejections. -/
theorem words_eq (hn : n = 512 ∨ n = 1024)
    (f g F G : Poly n) (hpub : Fin n → ℕ)
    (hntru : negMul f G - negMul g F = qConst n) (hmatch : Matching n f g hpub)
    (hf : ∀ k, -128 ≤ f k ∧ f k < 128) (hF : ∀ k, -128 ≤ F k ∧ F k < 128)
    (c : Poly n) (hc : ∀ k, 0 ≤ c k ∧ c k < 12289)
    (a0 a1 : Poly n) (ha0 : ∀ k, a0 k = cent 12289 (-negMul c F k))
    (ha1 : ∀ k, a1 k = cent 12289 (negMul c f k))
    (z0 z1 : Poly n) (hz : ∀ k, |z0 k| < 18433 ∧ |z1 k| < 18433)
    (hX : ∀ k, |(point f g F G a0 a1 z0 z1).1 k| < 6145 ∧
      |(point f g F G a0 a1 z0 z1).2 k| < 6145) :
    reconstructWords ((List.ofFn hpub).map Storage.hStored) (keyWordsP (List.ofFn f))
        (keyWordsP (List.ofFn F)) (targetWords (List.ofFn c)) (List.ofFn a1) (List.ofFn a0)
        (List.ofFn z0) (List.ofFn z1) =
      (List.ofFn (-(point f g F G a0 a1 z0 z1).1),
       List.ofFn (point f g F G a0 a1 z0 z1).2) := by
  rw [Output.reconstruction_matches_integer_on_good_event n hn f g F G hpub hntru hmatch hf hF c hc
    a0 a1 ha0 ha1 z0 z1 hz (half_bound _ _ _ _ _ _ _ _ hX), reconstruction_eq]

/-- Integer and modular output maps, with the full paper's thresholds. -/
theorem candidate_eq (logn : ℕ) (hdeg : (logn = 9 ∧ n = 512) ∨ (logn = 10 ∧ n = 1024))
    (f g F G : Poly n) (hpub : Fin n → ℕ)
    (hntru : negMul f G - negMul g F = qConst n) (hmatch : Matching n f g hpub)
    (hf : ∀ k, -128 ≤ f k ∧ f k < 128) (hF : ∀ k, -128 ≤ F k ∧ F k < 128)
    (t : Storage.ExpandedKey) (htl : t.logn = logn) (hth : t.h = (List.ofFn hpub).map Storage.hStored)
    (htf : t.f = List.ofFn f) (htF : t.bigF = List.ofFn F)
    (c : Poly n) (hc : ∀ k, 0 ≤ c k ∧ c k < 12289)
    (a0 a1 : Poly n) (ha0 : ∀ k, a0 k = cent 12289 (-negMul c F k))
    (ha1 : ∀ k, a1 k = cent 12289 (negMul c f k))
    (z0 z1 : Poly n) (hz : ∀ k, |z0 k| < 18433 ∧ |z1 k| < 18433)
    (hX : ∀ k, |(point f g F G a0 a1 z0 z1).1 k| < 6145 ∧
      |(point f g F G a0 a1 z0 z1).2 k| < 6145)
    (salt : List ℕ) :
    candidateOutcome t salt (targetWords (List.ofFn c)) (List.ofFn a1) (List.ofFn a0)
        (some (List.ofFn z0, List.ofFn z1)) =
      outcome (Storage.degreeOf logn) logn salt f g F G a0 a1 z0 z1 := by
  rw [← integerOutcome_eq]
  exact Output.output_map_agree_on_good_event n logn hdeg f g F G hpub hntru hmatch hf hF
    t htl hth htf htF c hc a0 a1 ha0 ha1 z0 z1 hz (half_bound _ _ _ _ _ _ _ _ hX) salt

end FalconQ64.Math.FullReconstruction
