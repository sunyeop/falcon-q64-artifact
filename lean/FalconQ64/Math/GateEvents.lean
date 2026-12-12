/-
Shared definitions of the integer-reference results: the hashed target, the Math-level signing
target, the signature point `X` as a list, the bad event of the integer-reconstruction exception
and the printed table `epsTable` of its probability `ε_n`.

Paper:
* `gates.tex` §`sec:output-map-coupling` (`X = (z − b)𝓑`, `b = (a0, a1)/q`, `s0 = X0`,
  `s1 = −X1`, the good event `|z_i| < 18433`, `|X_j| < q/2`; paragraph "Exceptional paths" with
  `ε_512 = 2^-871`, `ε_1024 = 2^-870`), §`sec:ideal-integer`;
* `signing.tex` §`sec:reconstruction-main` (tests `‖(s0, s1)‖² ≤ L_n`, `‖(s0, s1)‖_∞ ≤ 840`,
  `Σ_j ⌊|s1_j|/128⌋ < K_n`).
Rust: `signing/mod.rs` `sign_in_domain` (`hash_to_point`, `signing_centers`),
`gates::candidate_accepted`; the Math level never mentions SHAKE.
Python: exact integer checks of `signTargetOf`/`targetOf` on real keys, `xList` and the events.

Conventions.
* A hashed target is `c : Fin n → Fin 12289` (q^n targets); `coeffList c` is the hash output
  list of `Spec.SignLoop.hashToPoint`, so `signTargetOf t salt c` is DEFINITIONALLY
  `Spec.DirectSigner.signTargetAt t salt (coeffList c)`, the target of an attempt with salt `salt`.
* `targetOf f F c` is the paper's residue pair `a0 = cent_q(−cF)`, `a1 = cent_q(cf)` in the
  `Spec.Walk.Target` layout of `SignTarget.tg` (`getD` of the coefficient lists).
* `xList f g F G c zs` is `X = (X0 | X1)` (`Spec.Output.signaturePoint` on `histVec`),
  a list of length `2n`; the events are sets of such lists. `s0 = X0 = x.take n`,
  `s1 = −X1 = (x.drop n).map (−·)`.
-/
import FalconQ64.Math.Theorem5
import FalconQ64.Spec.SignLoop
import FalconQ64.Math.Output

set_option autoImplicit false

namespace FalconQ64.Math.GateEvents

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.PathDist
open FalconQ64.Spec.KeyDomain (Poly negMul)
open FalconQ64.Spec.Output (CandidateOutcome cent signaturePoint reconstructInteger paperGates
  normLimit Kn targetWords)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Math.CandidateDist (gaussPMF)

/-! ### The hashed target -/

/-- The hash output of a target as the list `hash_to_point` returns (coefficients in `[0, q)`). -/
def coeffList {n : ℕ} (c : Fin n → Fin 12289) : List ℕ := List.ofFn fun k => (c k : ℕ)

/-- The target as an integer polynomial. -/
def cPoly {n : ℕ} (c : Fin n → Fin 12289) : Poly n := fun k => ((c k : ℕ) : ℤ)

/-- `a0 = cent_q(−cF)` (coefficient form). -/
def a0Of {n : ℕ} (F : Poly n) (c : Fin n → Fin 12289) : Poly n :=
  fun k => cent 12289 (-negMul (cPoly c) F k)

/-- `a1 = cent_q(cf)` (coefficient form). -/
def a1Of {n : ℕ} (f : Poly n) (c : Fin n → Fin 12289) : Poly n :=
  fun k => cent 12289 (negMul (cPoly c) f k)

/-- The traversal residues of target `c` (paper `(a0, a1)`) in the layout of `SignTarget.tg`. -/
def targetOf {n : ℕ} (f F : Poly n) (c : Fin n → Fin 12289) : Target :=
  ⟨fun j => (List.ofFn (a0Of F c)).getD j 0, fun j => (List.ofFn (a1Of f c)).getD j 0⟩

/-- The Math-level signing target of salt `salt` and target `c` (Algorithm `alg:sign`), as the
code computes it from the expanded key `t` (`Spec.SignLoop.signCenters`). Same term as
`Spec.DirectSigner.signTargetAt t salt (coeffList c)`. -/
def signTargetOf (t : Storage.ExpandedKey) (salt : List ℕ) {n : ℕ} (c : Fin n → Fin 12289) :
    SignTarget :=
  ⟨salt, targetWords ((coeffList c).map fun x : ℕ => (x : ℤ)),
    (SignLoop.signCenters t (coeffList c)).1, (SignLoop.signCenters t (coeffList c)).2⟩

/-! ### The signature point and the integer events -/

/-- `X = (z − b)𝓑` of history `zs` at target `c`, as the list `X0 ++ X1` (length `2n`). -/
def xList {n : ℕ} (f g F G : Poly n) (c : Fin n → Fin 12289) (zs : List ℤ) : List ℤ :=
  let X := signaturePoint f g F G (a0Of F c) (a1Of f c) (histVec n zs).1 (histVec n zs).2
  List.ofFn X.1 ++ List.ofFn X.2

/-- The bad event of the integer-reconstruction exception (`gates.tex` §`sec:output-map-coupling`,
paragraph "Exceptional paths"): some sampled
`|z_i| ≥ 18433` or some `|X_j| ≥ 6145` (= `|X_j| ≥ q/2`); a set of histories. -/
def bad {n : ℕ} (f g F G : Poly n) (c : Fin n → Fin 12289) : Set (List ℤ) :=
  {zs | (∃ k, 18433 ≤ |(histVec n zs).1 k| ∨ 18433 ≤ |(histVec n zs).2 k|) ∨
    ∃ y ∈ xList f g F G c zs, 6145 ≤ |y|}

/-! ### Printed tables -/

/-- The probability bound of the integer-reconstruction exception (`gates.tex`, paragraph
"Exceptional paths"): `ε_512 = 2^-871`, `ε_1024 = 2^-870`. -/
noncomputable def epsTable (n : ℕ) : ℝ :=
  if n = 512 then (2 : ℝ) ^ (-(871 : ℝ)) else (2 : ℝ) ^ (-(870 : ℝ))

/-! ### Bridge lemmas (statements; small) -/

variable {xof : Expand.Xof} {tabs : Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- Coefficient bound from `‖f‖² + ‖g‖² ≤ 16822`. -/
theorem a6_coeff_f {n : ℕ} {f g F G : Poly n} (hK : KeyDomain.KeyCond n f g F G) (k : Fin n) :
    |f k| < 12289 := by
  have h1 : f k ^ 2 ≤ KeyDomain.sqNorm f :=
    Finset.single_le_sum (f := fun i => f i ^ 2) (fun i _ => sq_nonneg (f i)) (Finset.mem_univ k)
  have h2 : 0 ≤ KeyDomain.sqNorm g := Finset.sum_nonneg fun i _ => sq_nonneg (g i)
  have h3 := hK.norm_le
  have h4 : f k ^ 2 ≤ 16822 := by simp only [KeyDomain.Sstar] at h3; push_cast at h3; linarith
  rw [abs_lt]; constructor <;> nlinarith

/-- The code's signing target is the paper's: target transform of `c`, `cf = cent_q(cf)`,
`ncf = cent_q(−cF)` (`Math.Output.signing_centers_spec`, `Theorem1.Guarantee`'s
`f_eq`/`bigF_eq`). -/
theorem signTargetOf_spec (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    (signTargetOf t salt c).target = targetWords (List.ofFn (cPoly c)) ∧
      (signTargetOf t salt c).cf = List.ofFn (a1Of f c) ∧
      (signTargetOf t salt c).ncf = List.ofFn (a0Of F c) := by
  have hn : n = 512 ∨ n = 1024 := hS.key.deg
  have hG := hS.guarantee
  have hc : ∀ k, 0 ≤ cPoly c k ∧ cPoly c k < 12289 := fun k => by
    simp only [cPoly]; exact ⟨by positivity, by exact_mod_cast (c k).isLt⟩
  have hf : ∀ k, |f k| < 12289 := fun k => a6_coeff_f hS.key k
  have hF : ∀ k, |F k| < 12289 := fun k => by
    have := hS.key.F_small k; linarith
  have hlist : (coeffList c).map (fun x : ℕ => (x : ℤ)) = List.ofFn (cPoly c) := by
    simp [coeffList, List.map_ofFn, Function.comp_def]; rfl
  obtain ⟨h1, h2⟩ := Math.Output.signing_centers_spec n hn (cPoly c) f F hc hf hF
  refine ⟨?_, ?_, ?_⟩
  · show targetWords ((coeffList c).map fun x : ℕ => (x : ℤ)) = _
    rw [hlist]
  · show (SignLoop.signCenters t (coeffList c)).1 = _
    simp only [SignLoop.signCenters]
    rw [hlist, hG.f_eq, h1]; rfl
  · show (SignLoop.signCenters t (coeffList c)).2 = _
    simp only [SignLoop.signCenters]
    rw [hlist, hG.bigF_eq, h2]; rfl

/-- The traversal residues of the code's target are `targetOf f F c`. -/
theorem signTargetOf_tg (hS : SignerSetup xof tabs Pw S compact raw f g F G h t)
    (salt : List ℕ) (c : Fin n → Fin 12289) :
    (signTargetOf t salt c).tg = targetOf f F c := by
  obtain ⟨-, h1, h2⟩ := signTargetOf_spec hS salt c
  unfold SignTarget.tg targetOf
  rw [h1, h2]

end FalconQ64.Math.GateEvents
