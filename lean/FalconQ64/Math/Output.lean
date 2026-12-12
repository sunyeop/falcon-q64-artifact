/-
The candidate output map. The proofs use the helpers in `FalconQ64.Math.Output.Aux` below.

Paper: `signing.tex` §`sec:reconstruction-main` and Algorithm `alg:sign`; `gates.tex`
§`sec:signing-encodings` (byte format) and §`sec:output-map-coupling`, paragraph "Paths on which
reconstruction agrees" (`X = (z − b)𝓑` is integral; "Since |z_i| < 18433, conversion to a residue
modulo 18433 gives its canonical representative"; "Since ‖X‖_∞ < q/2, the centered reductions
modulo 18433 and q recover s_1 = −X^(1) and s_0 = X^(0)"; "the implemented and integer output
maps differ only on exceptional paths").
Rust: see `Spec/Output.lean` (`reconstruct_candidate`, the gates, the encoder, `mq`/`mq2`).

The conversion `mq2::signed_to_int` (the vendor formula): `sigWord_toRes_modP` and `toRes_modP_store` identify
the stored word with `Spec.Output.signedToMod`; `signedToMod_canonical` gives the canonical residue
in `[1, 18433]` for `|z| < 18433`, `signedToMod_modEq` the congruence for `z ≥ −18433`, and
`signedToMod_not_modEq` its failure below `−18433`. `mSub_operand_le` states when the checked
`Q - y` at the end of `sub` stays in range. The reconstruction lemmas (`signedToIntP_spec`,
`recon_words_paper`) therefore take `|z_i| < 18433`; the larger coordinates are part of the
exceptional event `Math.GateEvents.bad`.

Scope of the output-map discrepancy `ε_512 = 2^-871`, `ε_1024 = 2^-870` (`gates.tex`, paragraph
"Exceptional paths", and §`sec:ideal-integer`): it is a statement about this map. Its
deterministic part is `output_map_agree_on_good_event` below (on histories with every
`|z_i| < 18433` and every `|X_j| < q/2` the implemented and the integer output maps agree). The
probabilistic part (the union bound over the `4n` tails, `≤ ε_n`) is proved in
`Math/IntegerReference.lean`.

Reuse: the ZMod-level NTT algebra of `Math/Gram.lean` (`fwdZ`, `invZ`,
`stage_fwd`, `stage_inv`, `fwdIter_rep`, `fwdIter_invIter`, `eval_negaMul`, `negacyclic_kernel`,
`bitRev_*`, `slotEval_eq_sum`) is generic in the modulus and the 2048th root; only the word-level
butterflies differ (Montgomery `mmul` here, Shoup `product` there).
Nothing here imports Generated.
-/
import FalconQ64.Spec.Output
import FalconQ64.Math.Gram
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ## Proof helpers. Namespace `FalconQ64.Math.Output.Aux`. -/

namespace FalconQ64.Math.Output.Aux

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output

theorem land_Q (Q x : ℕ) (hQ : Q < 2 ^ 16) (hx : x = 0 ∨ x = 65535) :
    Q &&& x = if x = 0 then 0 else Q := by
  rcases hx with rfl | rfl
  · simp
  · rw [if_neg (by norm_num), show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hQ]

theorem mAdd_eq (M : Modulus) (hQ : M.Q < 2 ^ 15) (x y : ℕ) (hxy : x + y ≤ 2 * M.Q) :
    mAdd M x y = if x + y ≤ M.Q then x + y else x + y - M.Q := by
  unfold mAdd wrapSub wrapAdd
  simp only [show (2 : ℕ) ^ 32 = 4294967296 from rfl, show (2 : ℕ) ^ 16 = 65536 from rfl]
  by_cases h : x + y ≤ M.Q
  · have e1 : (M.Q + (4294967296 - (x + y) % 4294967296)) % 4294967296 = M.Q - (x + y) := by omega
    have e2 : (M.Q - (x + y)) / 65536 = 0 := by omega
    rw [e1, e2, land_Q _ _ (by omega) (Or.inl rfl), if_pos rfl, if_pos h]; omega
  · have e1 : (M.Q + (4294967296 - (x + y) % 4294967296)) % 4294967296 = 4294967296 + M.Q - (x + y) := by omega
    have e2 : (4294967296 + M.Q - (x + y)) / 65536 = 65535 := by omega
    rw [e1, e2, land_Q _ _ (by omega) (Or.inr rfl), if_neg (by norm_num), if_neg h]; omega

theorem mSub_eq (M : Modulus) (hQ : M.Q < 2 ^ 15) (x y : ℕ) (hx : x ≤ M.Q) (hy : y ≤ M.Q) :
    mSub M x y = if x ≤ y then M.Q + x - y else x - y := by
  unfold mSub wrapSub wrapAdd
  simp only [show (2 : ℕ) ^ 32 = 4294967296 from rfl, show (2 : ℕ) ^ 16 = 65536 from rfl]
  by_cases h : x ≤ y
  · have e1 : (y + (4294967296 - x % 4294967296)) % 4294967296 = y - x := by omega
    have e2 : (y - x) / 65536 = 0 := by omega
    rw [e1, e2, land_Q _ _ (by omega) (Or.inl rfl), if_pos rfl, if_pos h]; omega
  · have e1 : (y + (4294967296 - x % 4294967296)) % 4294967296 = 4294967296 + y - x := by omega
    have e2 : (4294967296 + y - x) / 65536 = 65535 := by omega
    rw [e1, e2, land_Q _ _ (by omega) (Or.inr rfl), if_neg (by norm_num), if_neg h]; omega

theorem mHalf_eq (M : Modulus) (hQ : M.Q < 2 ^ 15) (x : ℕ) (hx : x < 2 ^ 31) :
    mHalf M x = if x % 2 = 0 then x / 2 else (x + M.Q) / 2 := by
  unfold mHalf wrapSub
  have e : x &&& 1 = x % 2 := by
    rw [show (1 : ℕ) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [e]
  by_cases h : x % 2 = 0
  · rw [h, if_pos rfl]; norm_num
  · have h1 : x % 2 = 1 := by omega
    rw [h1, if_neg (by omega)]
    have : (0 + (2 ^ 32 - 1 % 2 ^ 32)) % 2 ^ 32 = 2 ^ 32 - 1 := by norm_num
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem mred_core (Q QI c x : ℕ) (hQI : Q * QI + 1 = 4294967296 * c)
    (hQ : Q * Q + Q * 65535 < 4294967296) (h1 : 1 ≤ x) (h2 : x ≤ Q * Q) :
    1 ≤ x * QI % 4294967296 / 65536 * Q / 65536 + 1 ∧
    x * QI % 4294967296 / 65536 * Q / 65536 + 1 ≤ Q ∧
    (x * QI % 4294967296 / 65536 * Q / 65536 + 1) * 4294967296 = x + Q * (x * QI % 4294967296) := by
  have hm' : x * QI = 4294967296 * (x * QI / 4294967296) + x * QI % 4294967296 :=
    (Nat.div_add_mod _ _).symm
  have hmlt : x * QI % 4294967296 < 4294967296 := Nat.mod_lt _ (by norm_num)
  have hab : x * QI % 4294967296 = 65536 * (x * QI % 4294967296 / 65536) + x * QI % 4294967296 % 65536 :=
    (Nat.div_add_mod _ _).symm
  have hb : x * QI % 4294967296 % 65536 < 65536 := Nat.mod_lt _ (by norm_num)
  have hZ : ((x : ℤ) + Q * (x * QI % 4294967296 : ℕ)) =
      4294967296 * ((x : ℤ) * c - Q * (x * QI / 4294967296 : ℕ)) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) hm'
    have h2' := congrArg (fun t : ℕ => (t : ℤ)) hQI
    push_cast at this h2' ⊢
    linear_combination (-(Q : ℤ)) * this + (x : ℤ) * h2'
  have hQb : Q * (x * QI % 4294967296 % 65536) ≤ Q * 65535 := Nat.mul_le_mul_left _ (by omega)
  have hQm : Q * (x * QI % 4294967296) =
      65536 * (x * QI % 4294967296 / 65536 * Q) + Q * (x * QI % 4294967296 % 65536) := by
    conv_lhs => rw [hab]
    ring
  have hQm2 : Q * (x * QI % 4294967296) ≤ Q * 4294967295 := Nat.mul_le_mul_left _ (by omega)
  have hd : ((4294967296 : ℕ) : ℤ) ∣ ((x + Q * (x * QI % 4294967296) : ℕ) : ℤ) :=
    ⟨_, by push_cast; exact hZ⟩
  obtain ⟨K, hK⟩ := Int.natCast_dvd_natCast.mp hd
  clear hZ hm' hQI hd
  generalize x * QI % 4294967296 = m at *
  generalize m / 65536 * Q = P at *
  generalize Q * (m % 65536) = B at *
  generalize Q * m = QM at *
  generalize x * QI / 4294967296 = f at *
  generalize Q * Q = QQ at *
  omega

theorem xor_ones (w : ℕ) (hw : w < 65536) : w ^^^ 65535 = 65535 - w := by
  have h := BitVec.toNat_xor (BitVec.ofNat 16 w) (BitVec.allOnes 16)
  rw [BitVec.xor_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_allOnes,
    Nat.mod_eq_of_lt hw] at h
  norm_num at h
  exact h.symm

theorem asUnsigned32 (d : ℤ) (h1 : -2 ^ 31 ≤ d) (h2 : d < 2 ^ 31) :
    (asUnsigned 32 d : ℤ) = if d < 0 then 2 ^ 32 + d else d := by
  unfold asUnsigned
  split_ifs <;> omega

theorem asUnsigned16 (d : ℤ) (h1 : -2 ^ 15 ≤ d) (h2 : d < 2 ^ 15) :
    (asUnsigned 16 d : ℤ) = if d < 0 then 2 ^ 16 + d else d := by
  unfold asUnsigned
  split_ifs <;> omega

theorem asSigned16 (w : ℕ) : asSigned 16 w =
    if w % 65536 < 32768 then ((w % 65536 : ℕ) : ℤ) else ((w % 65536 : ℕ) : ℤ) - 65536 := by
  unfold asSigned; norm_num

theorem store_of (r : ℕ) (h : r < 2 ^ 15) : store r = r := by
  unfold store; rw [asSigned16]; rw [if_pos (by omega)]; congr 1; omega

theorem sigWord_of (x : ℤ) (h0 : 0 ≤ x) (h : x < 2 ^ 16) : (sigWord x : ℤ) = x := by
  unfold sigWord asUnsigned; omega

theorem toRes_eq (M : Modulus) (hQ1 : 1 ≤ M.Q) (hQ : M.Q < 2 ^ 15) (d : ℤ) (h1 : -2 ^ 15 ≤ d)
    (h2 : d < 2 ^ 15) : toRes M d = if d ≤ 0 then M.Q + d else d := by
  have hu := asUnsigned32 d (by omega) (by omega)
  unfold toRes
  generalize asUnsigned 32 d = u at hu
  unfold wrapSub wrapAdd store
  dsimp only
  rw [asSigned16]
  simp only [show (2 : ℕ) ^ 32 = 4294967296 from rfl, show (2 : ℕ) ^ 16 = 65536 from rfl]
  by_cases hd : 0 < d
  · rw [if_neg (show ¬ d ≤ 0 by omega)]
    have e1 : (0 + (4294967296 - u % 4294967296)) % 4294967296 = 4294967296 - u := by
      rw [if_neg (show ¬ d < 0 by omega)] at hu; omega
    rw [e1, show (4294967296 - u) / 65536 = 65535 by rw [if_neg (show ¬ d < 0 by omega)] at hu; omega,
      land_Q _ _ (by omega) (Or.inr rfl), if_neg (show ¬ (65535 : ℕ) = 0 by norm_num)]
    rw [if_neg (show ¬ d < 0 by omega)] at hu
    have e2 : (M.Q + (4294967296 - ((4294967296 - u + M.Q) % 4294967296) % 4294967296)) % 4294967296 = u := by
      omega
    rw [e2, if_pos (show u % 65536 < 32768 by omega)]; omega
  · rw [if_pos (show d ≤ 0 by omega)]
    have e1 : (0 + (4294967296 - u % 4294967296)) % 4294967296 = (-d).toNat := by
      split_ifs at hu <;> omega
    rw [e1, show (-d).toNat / 65536 = 0 by omega, land_Q _ _ (by omega) (Or.inl rfl), if_pos (rfl : (0 : ℕ) = 0)]
    by_cases hq : 0 ≤ M.Q + d
    · have e2 : (M.Q + (4294967296 - ((-d).toNat + 0) % 4294967296 % 4294967296)) % 4294967296 % 65536
          = (M.Q + d).toNat := by omega
      rw [e2, if_pos (show (M.Q + d).toNat < 32768 by omega)]; omega
    · have e2 : (M.Q + (4294967296 - ((-d).toNat + 0) % 4294967296 % 4294967296)) % 4294967296 % 65536
          = (65536 + M.Q + d).toNat := by omega
      rw [e2, if_neg (show ¬ (65536 + M.Q + d).toNat < 32768 by omega)]; omega

theorem mred_spec' (M : Modulus) (hM : M = modQ ∨ M = modP) (x : ℕ) (h1 : 1 ≤ x)
    (h2 : x ≤ M.Q ^ 2) :
    1 ≤ mred M x ∧ mred M x ≤ M.Q ∧ ((mred M x * 2 ^ 32 : ℕ) : ℤ) ≡ x [ZMOD M.Q] := by
  have key : ∀ c, M.Q * M.Q1I + 1 = 4294967296 * c → M.Q * M.Q + M.Q * 65535 < 4294967296 →
      1 ≤ mred M x ∧ mred M x ≤ M.Q ∧ ((mred M x * 2 ^ 32 : ℕ) : ℤ) ≡ x [ZMOD M.Q] := by
    intro c hc hq
    obtain ⟨r1, r2, r3⟩ := mred_core M.Q M.Q1I c x hc hq h1 (by rw [← pow_two]; exact h2)
    have e : mred M x = x * M.Q1I % 4294967296 / 65536 * M.Q / 65536 + 1 := by
      unfold mred wrapMul; norm_num
    rw [e]
    refine ⟨r1, r2, ?_⟩
    rw [show (2 : ℕ) ^ 32 = 4294967296 from rfl, r3]
    rw [Int.ModEq]; push_cast; rw [Int.add_mul_emod_self_left]
  rcases hM with rfl | rfl
  · exact key 11857 (by norm_num [modQ]) (by norm_num [modQ])
  · exact key 16975 (by norm_num [modP]) (by norm_num [modP])

theorem toSignedWord_eq (M : Modulus) (hQ1 : 1 ≤ M.Q) (hQ : M.Q < 2 ^ 15) (x : ℤ) (h1 : 1 ≤ x)
    (h2 : x ≤ M.Q) : toSignedWord M x = if x ≤ ((M.Q : ℤ) - 1) / 2 then x else x - M.Q := by
  have hw := sigWord_of x (by omega) (by omega)
  unfold toSignedWord
  generalize sigWord x = w at hw
  unfold wrapSub store
  dsimp only
  rw [asSigned16]
  simp only [show (2 : ℕ) ^ 32 = 4294967296 from rfl, show (2 : ℕ) ^ 16 = 65536 from rfl]
  by_cases hx : x ≤ ((M.Q : ℤ) - 1) / 2
  · rw [if_pos hx]
    have e1 : ((M.Q - 1) / 2 + (4294967296 - w % 4294967296)) % 4294967296 / 65536 = 0 := by omega
    rw [e1, land_Q _ _ (by omega) (Or.inl rfl), if_pos (rfl : (0 : ℕ) = 0)]
    have e2 : (w + (4294967296 - 0 % 4294967296)) % 4294967296 % 65536 = w := by omega
    rw [e2, if_pos (show w < 32768 by omega)]; omega
  · rw [if_neg hx]
    have e1 : ((M.Q - 1) / 2 + (4294967296 - w % 4294967296)) % 4294967296 / 65536 = 65535 := by omega
    rw [e1, land_Q _ _ (by omega) (Or.inr rfl), if_neg (show ¬ (65535 : ℕ) = 0 by norm_num)]
    by_cases hxq : x = M.Q
    · have e2 : (w + (4294967296 - M.Q % 4294967296)) % 4294967296 % 65536 = 0 := by omega
      rw [e2, if_pos (show (0 : ℕ) < 32768 by norm_num)]; omega
    · have e2 : (w + (4294967296 - M.Q % 4294967296)) % 4294967296 % 65536 = 65536 + w - M.Q := by omega
      rw [e2, if_neg (show ¬ 65536 + w - M.Q < 32768 by omega)]; omega

theorem cent_eq (Q : ℕ) (hQ : 1 ≤ Q) (x : ℤ) (h1 : 1 ≤ x) (h2 : x ≤ Q) :
    cent Q x = if x ≤ ((Q : ℤ) - 1) / 2 then x else x - Q := by
  unfold cent
  by_cases hxq : x = Q
  · subst hxq; simp
    omega
  · have : x % (Q : ℤ) = x := Int.emod_eq_of_lt (by omega) (by omega)
    rw [this]

theorem extWord_eq (M : Modulus) (hQ1 : 1 ≤ M.Q) (hQ : M.Q < 2 ^ 15) (x : ℤ) (h0 : 0 ≤ x)
    (h1 : x < M.Q) : extWord M x = if x = 0 then (M.Q : ℤ) else x := by
  have hw := sigWord_of x (by omega) (by omega)
  unfold extWord
  generalize sigWord x = w at hw
  unfold wrapSub store
  dsimp only
  rw [asSigned16]
  simp only [show (2 : ℕ) ^ 32 = 4294967296 from rfl, show (2 : ℕ) ^ 16 = 65536 from rfl]
  by_cases hx : x = 0
  · rw [if_pos hx]
    have e1 : (w + (4294967296 - 1 % 4294967296)) % 4294967296 / 65536 = 65535 := by omega
    rw [e1, land_Q _ _ (by omega) (Or.inr rfl), if_neg (show ¬ (65535 : ℕ) = 0 by norm_num)]
    rw [if_pos (show (w + M.Q) % 65536 < 32768 by omega)]; omega
  · rw [if_neg hx]
    have e1 : (w + (4294967296 - 1 % 4294967296)) % 4294967296 / 65536 = 0 := by omega
    rw [e1, land_Q _ _ (by omega) (Or.inl rfl), if_pos (rfl : (0 : ℕ) = 0)]
    rw [if_pos (show (w + 0) % 65536 < 32768 by omega)]; omega

theorem magnitude_eq' (x : ℤ) (h1 : -2 ^ 15 ≤ x) (h2 : x < 2 ^ 15) : magnitude x = x.natAbs := by
  have hw := asUnsigned16 x h1 h2
  unfold magnitude
  generalize asUnsigned 16 x = w at hw
  unfold wrapSub
  dsimp only
  simp only [show (2 : ℕ) ^ 16 = 65536 from rfl, show (2 : ℕ) ^ 15 = 32768 from rfl]
  by_cases hx : x < 0
  · rw [if_pos hx] at hw
    have e1 : (0 + (65536 - w / 32768 % 65536)) % 65536 = 65535 := by omega
    rw [e1, xor_ones w (by omega)]; omega
  · rw [if_neg hx] at hw
    have e1 : (0 + (65536 - w / 32768 % 65536)) % 65536 = 0 := by omega
    rw [e1, Nat.xor_zero]; omega

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output

theorem toRes_canonical_aux (M : Modulus) (hM : M = modQ ∨ M = modP) (d : ℤ) (hd : |d| < M.Q) :
    1 ≤ toRes M d ∧ toRes M d ≤ M.Q ∧ toRes M d ≡ d [ZMOD M.Q] := by
  have hq : 3 ≤ M.Q ∧ M.Q < 2 ^ 15 := by rcases hM with rfl | rfl <;> norm_num [modQ, modP]
  have hd' := abs_lt.mp hd
  rw [toRes_eq M (by omega) hq.2 d (by omega) (by omega)]
  split_ifs
  · exact ⟨by omega, by omega, by rw [Int.ModEq, Int.add_emod_left]⟩
  · exact ⟨by omega, by omega, rfl⟩

/-! ### The conversion of `mq2::signed_to_int` -/

theorem toRes_modP_eq (z : ℤ) (h1 : -2 ^ 15 ≤ z) (h2 : z < 2 ^ 15) :
    toRes modP z = if z ≤ 0 then 18433 + z else z := by
  rw [toRes_eq modP (by norm_num [modP]) (by norm_num [modP]) z h1 h2]
  rfl

/-- On an `i16` input the 16-bit word that `mq2::signed_to_int` stores is `signedToMod z`. -/
theorem sigWord_toRes_modP (z : ℤ) (h1 : -2 ^ 15 ≤ z) (h2 : z < 2 ^ 15) :
    sigWord (toRes modP z) = signedToMod z := by
  rw [toRes_modP_eq z h1 h2]
  unfold sigWord asUnsigned signedToMod
  split_ifs with ha hb hc hb hc <;> omega

/-- The stored `i16` value is `store (signedToMod z)`. -/
theorem toRes_modP_store (z : ℤ) (h1 : -2 ^ 15 ≤ z) (h2 : z < 2 ^ 15) :
    toRes modP z = store (signedToMod z) := by
  rw [toRes_modP_eq z h1 h2]
  unfold store signedToMod
  rw [asSigned16]
  split_ifs <;> omega

/-- For `|z| < q'` the word `signedToMod z` is the canonical residue of `z` in `[1, q']`. -/
theorem signedToMod_canonical (z : ℤ) (hz : |z| < 18433) :
    1 ≤ signedToMod z ∧ signedToMod z ≤ 18433 ∧ (signedToMod z : ℤ) ≡ z [ZMOD 18433] ∧
      (signedToMod z : ℤ) = (z - 1) % 18433 + 1 := by
  have hz' := abs_lt.mp hz
  unfold signedToMod
  split_ifs with ha hb
  · refine ⟨by omega, by omega, by rw [Int.toNat_of_nonneg (by omega)], ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]; omega
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg (by omega), Int.ModEq]; omega
    · rw [Int.toNat_of_nonneg (by omega)]; omega
  · omega

/-- `signedToMod z ≡ z (mod q')` for every `z ≥ −q'` (and `z < 2^15`). -/
theorem signedToMod_modEq (z : ℤ) (h1 : -18433 ≤ z) (h2 : z < 2 ^ 15) :
    (signedToMod z : ℤ) ≡ z [ZMOD 18433] := by
  unfold signedToMod
  split_ifs with ha hb
  · rw [Int.toNat_of_nonneg (by omega)]
  · rw [Int.toNat_of_nonneg (by omega), Int.ModEq]; omega
  · have : z = -18433 := by omega
    subst this; decide

/-- Below `−q'` the congruence fails (`2^16 + q' ≢ 0 (mod q')`). -/
theorem signedToMod_not_modEq (z : ℤ) (h1 : -2 ^ 15 ≤ z) (h2 : z < -18433) :
    ¬ (signedToMod z : ℤ) ≡ z [ZMOD 18433] := by
  unfold signedToMod
  rw [if_neg (by omega), if_neg (by omega), Int.toNat_of_nonneg (by omega), Int.ModEq]
  omega

/-- The checked subtraction `Q - y` at the end of `sub(x, y)` (both moduli): for `y ≤ Q` and a
16-bit `x` its operand is at most `Q` if and only if `x ≤ y + Q`. On a larger `x` the extracted
code fails (Rust's checked `-`), which `Spec.Output.mSub` models by truncation. -/
theorem mSub_operand_le (M : Modulus) (hQ : M.Q < 2 ^ 15) (x y : ℕ) (hx : x < 2 ^ 16)
    (hy : y ≤ M.Q) :
    wrapAdd 32 (wrapSub 32 y x) (M.Q &&& (wrapSub 32 y x / 2 ^ 16)) ≤ M.Q ↔ x ≤ y + M.Q := by
  unfold wrapAdd wrapSub
  simp only [show (2 : ℕ) ^ 32 = 4294967296 from rfl, show (2 : ℕ) ^ 16 = 65536 from rfl]
  by_cases hxy : x ≤ y
  · rw [show (y + (4294967296 - x % 4294967296)) % 4294967296 = y - x by omega,
      show (y - x) / 65536 = 0 by omega, land_Q _ _ (by omega) (Or.inl rfl), if_pos rfl]
    omega
  · rw [show (y + (4294967296 - x % 4294967296)) % 4294967296 / 65536 = 65535 by omega,
      land_Q _ _ (by omega) (Or.inr rfl), if_neg (by norm_num)]
    omega

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Math.Gram (fwdZ invZ rep fwdIter invIter twExp fwdIter_rep fwdIter_invIter
  rep_top psi_2048 fwdZ_smul invZ_of_ge slot_root_neg)
open FalconQ64.Spec.KeyDomain (bitRev)

/-! ### Lists -/

section Lists
variable {α β γ : Type*}

theorem getD_app_l (l l' : List α) (n : ℕ) (d : α) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_r (l l' : List α) (n : ℕ) (d : α) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_take' (l : List α) (k n : ℕ) (d : α) (h : n < k) :
    (l.take k).getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

theorem getD_drop' (l : List α) (k n : ℕ) (d : α) : (l.drop k).getD n d = l.getD (k + n) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_zipWith' (f : α → β → γ) (l1 : List α) (l2 : List β) (j : ℕ) (d : γ) (a : α) (b : β)
    (h1 : j < l1.length) (h2 : j < l2.length) :
    (List.zipWith f l1 l2).getD j d = f (l1.getD j a) (l2.getD j b) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2]

theorem getD_map' (f : α → β) (l : List α) (j : ℕ) (d : β) (a : α) (h : j < l.length) :
    (l.map f).getD j d = f (l.getD j a) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem getD_of_ge'' (l : List α) (j : ℕ) (d : α) (h : l.length ≤ j) : l.getD j d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem mem_iff_getD (l : List ℤ) (P : ℤ → Prop) :
    (∀ x ∈ l, P x) ↔ ∀ k < l.length, P (l.getD k 0) := by
  constructor
  · intro h k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact h _ (List.getElem_mem hk)
  · intro h x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := h k hk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at this

theorem getD_flatMap_range (t : ℕ) (B : ℕ → List α) (dflt : α) :
    ∀ m, (∀ i < m, (B i).length = t) →
      ((List.range m).flatMap B).length = m * t ∧
      ∀ p < m * t, ((List.range m).flatMap B).getD p dflt = (B (p / t)).getD (p % t) dflt := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hB
    obtain ⟨l1, g1⟩ := ih (fun i hi => hB i (by omega))
    have hm := hB m (by omega)
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨by rw [List.length_append, l1, hm]; ring, fun p hp => ?_⟩
    by_cases hpm : p < m * t
    · rw [getD_app_l _ _ _ _ (by rw [l1]; exact hpm), g1 p hpm]
    · rw [getD_app_r _ _ _ _ (by rw [l1]; omega), l1]
      have ht : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h; simp at hp
        · exact h
      have e1 : p / t = m := Nat.div_eq_of_lt_le (Nat.le_of_not_lt hpm) hp
      have e2 : p % t = p - m * t := by
        rw [Nat.mod_eq_sub_mul_div, e1, Nat.mul_comm]
      rw [e1, e2]

end Lists

/-! ### Residues -/

def Canon (Q : ℕ) (a : List ℤ) : Prop := ∀ x ∈ a, 1 ≤ x ∧ x ≤ Q

def rz (Q : ℕ) (a : List ℤ) (p : ℕ) : ZMod Q := ((a.getD p 0 : ℤ) : ZMod Q)

theorem rz_of_ge (Q : ℕ) (a : List ℤ) (p : ℕ) (h : a.length ≤ p) : rz Q a p = 0 := by
  unfold rz; rw [getD_of_ge'' _ _ _ h]; simp

theorem canon_getD (Q : ℕ) (a : List ℤ) (h : Canon Q a) (k : ℕ) (hk : k < a.length) :
    1 ≤ a.getD k 0 ∧ a.getD k 0 ≤ Q := (mem_iff_getD a _).1 h k hk

theorem modQ_or (M : Modulus) (hM : M = modQ ∨ M = modP) :
    3 ≤ M.Q ∧ M.Q < 2 ^ 15 ∧ Nat.Prime M.Q := by
  rcases hM with rfl | rfl
  · exact ⟨by norm_num [modQ], by norm_num [modQ], by norm_num [modQ]⟩
  · exact ⟨by norm_num [modP], by norm_num [modP], by norm_num [modP]⟩

theorem root_pow (M : Modulus) (hM : M = modQ ∨ M = modP) :
    (M.root : ZMod M.Q) ^ 1024 = -1 := by
  rcases hM with rfl | rfl
  · show (7 : ZMod 12289) ^ 1024 = -1
    decide +kernel
  · show (19 : ZMod 18433) ^ 1024 = -1
    decide +kernel

theorem r2_eq (M : Modulus) (hM : M = modQ ∨ M = modP) :
    (M.R2 : ZMod M.Q) = 2 ^ 64 := by
  rcases hM with rfl | rfl
  · show ((5664 : ℕ) : ZMod 12289) = 2 ^ 64
    decide +kernel
  · show ((806 : ℕ) : ZMod 18433) = 2 ^ 64
    decide +kernel

/-! ### Canonical scalar operations in `ZMod` -/

section Ops
variable (M : Modulus) (hM : M = modQ ∨ M = modP)
include hM

theorem prime_fact : Fact (Nat.Prime M.Q) := ⟨(modQ_or M hM).2.2⟩

theorem two_ne : (2 : ZMod M.Q) ≠ 0 := by
  rcases hM with rfl | rfl
  · show (2 : ZMod 12289) ≠ 0; decide
  · show (2 : ZMod 18433) ≠ 0; decide

theorem u_ne : (2 : ZMod M.Q) ^ 32 ≠ 0 := by
  have := prime_fact M hM
  exact pow_ne_zero _ (two_ne M hM)

theorem root_ne : (M.root : ZMod M.Q) ≠ 0 := by
  intro h
  have hz := root_pow M hM
  rw [h, zero_pow (by norm_num)] at hz
  have := prime_fact M hM
  exact one_ne_zero (neg_eq_zero.mp hz.symm)

theorem mmul_canon (x y : ℕ) (hx : 1 ≤ x ∧ x ≤ M.Q) (hy : 1 ≤ y ∧ y ≤ M.Q) :
    1 ≤ mmul M x y ∧ mmul M x y ≤ M.Q ∧
      ((mmul M x y : ℕ) : ZMod M.Q) = (x : ZMod M.Q) * y * ((2 : ZMod M.Q) ^ 32)⁻¹ := by
  have := prime_fact M hM
  obtain ⟨r1, r2, r3⟩ := mred_spec' M hM (x * y) (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))) (by rw [pow_two]; exact Nat.mul_le_mul hx.2 hy.2)
  refine ⟨r1, r2, ?_⟩
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (Int.ModEq.dvd r3.symm)
  have h' : ((mred M (x * y) * 2 ^ 32 : ℕ) : ZMod M.Q) = ((x * y : ℕ) : ZMod M.Q) := by
    exact_mod_cast h.symm
  unfold mmul
  push_cast at h'
  rw [eq_mul_inv_iff_mul_eq₀ (u_ne M hM), show (2 : ZMod M.Q) ^ 32 = 4294967296 by norm_num]
  exact h'

theorem gm_cast (i : ℕ) : ((gm M i : ℕ) : ZMod M.Q) = 2 ^ 32 * (M.root : ZMod M.Q) ^ bitRev 10 i := by
  unfold gm; push_cast [ZMod.natCast_mod]; norm_num

theorem gm_canon (i : ℕ) : 1 ≤ gm M i ∧ gm M i ≤ M.Q := by
  have := prime_fact M hM
  have hlt : gm M i < M.Q := Nat.mod_lt _ (by have := (modQ_or M hM).1; omega)
  refine ⟨?_, hlt.le⟩
  by_contra h0
  have : gm M i = 0 := by omega
  have hc := gm_cast M hM i
  rw [this, Nat.cast_zero] at hc
  exact mul_ne_zero (u_ne M hM) (pow_ne_zero _ (root_ne M hM)) hc.symm

theorem igm_cast (i : ℕ) (hi : i < 1024) :
    ((igm M i : ℕ) : ZMod M.Q) = 2 ^ 32 * (2 : ZMod M.Q)⁻¹ *
      (M.root : ZMod M.Q) ^ ((2048 - bitRev 10 i) % 2048) := by
  have := prime_fact M hM
  have hb : bitRev 10 i < 1024 := FalconQ64.Math.Gram.bitRev_lt 10 i
  have hodd : ((((M.Q + 1) / 2 : ℕ)) : ZMod M.Q) = (2 : ZMod M.Q)⁻¹ := by
    have hq : (M.Q + 1) / 2 * 2 = M.Q + 1 := by
      rcases hM with rfl | rfl <;> norm_num [modQ, modP]
    apply eq_inv_of_mul_eq_one_left
    have := congrArg (fun t : ℕ => (t : ZMod M.Q)) hq
    push_cast at this
    rw [this]; simp
  have h2048 := psi_2048 _ (root_pow M hM)
  have hpow : (M.root : ZMod M.Q) ^ (2048 - bitRev 10 i) =
      (M.root : ZMod M.Q) ^ ((2048 - bitRev 10 i) % 2048) := by
    rcases Nat.eq_zero_or_pos (bitRev 10 i) with h0 | h0
    · rw [h0]; simp [h2048]
    · rw [Nat.mod_eq_of_lt (by omega)]
  unfold igm
  rw [ZMod.natCast_mod]
  push_cast
  rw [hodd, hpow]
  norm_num

theorem igm_canon (i : ℕ) (hi : i < 1024) : 1 ≤ igm M i ∧ igm M i ≤ M.Q := by
  have := prime_fact M hM
  have hlt : igm M i < M.Q := Nat.mod_lt _ (by have := (modQ_or M hM).1; omega)
  refine ⟨?_, hlt.le⟩
  by_contra h0
  have : igm M i = 0 := by omega
  have hc := igm_cast M hM i hi
  rw [this, Nat.cast_zero] at hc
  exact mul_ne_zero (mul_ne_zero (u_ne M hM) (inv_ne_zero (two_ne M hM)))
    (pow_ne_zero _ (root_ne M hM)) hc.symm

/-- `sigWord`, `store` on canonical words. -/
theorem sw_canon (x : ℤ) (hx : 1 ≤ x ∧ x ≤ M.Q) : (sigWord x : ℤ) = x :=
  sigWord_of x (by omega) (by have := (modQ_or M hM).2.1; omega)

theorem store_canon (r : ℕ) (hr : r ≤ M.Q) : store r = r :=
  store_of r (by have := (modQ_or M hM).2.1; omega)

theorem add_canon (x y : ℕ) (hx : 1 ≤ x ∧ x ≤ M.Q) (hy : 1 ≤ y ∧ y ≤ M.Q) :
    1 ≤ mAdd M x y ∧ mAdd M x y ≤ M.Q ∧ ((mAdd M x y : ℕ) : ZMod M.Q) = x + y := by
  have hq := (modQ_or M hM)
  rw [mAdd_eq M hq.2.1 x y (by omega)]
  split_ifs with h
  · exact ⟨by omega, h, by push_cast; ring⟩
  · refine ⟨by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]; push_cast; simp

theorem sub_canon (x y : ℕ) (hx : 1 ≤ x ∧ x ≤ M.Q) (hy : 1 ≤ y ∧ y ≤ M.Q) :
    1 ≤ mSub M x y ∧ mSub M x y ≤ M.Q ∧ ((mSub M x y : ℕ) : ZMod M.Q) = x - y := by
  have hq := (modQ_or M hM)
  rw [mSub_eq M hq.2.1 x y hx.2 hy.2]
  split_ifs with h
  · refine ⟨by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]; push_cast; simp
  · refine ⟨by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]

theorem half_canon (x : ℕ) (hx : 1 ≤ x ∧ x ≤ M.Q) :
    1 ≤ mHalf M x ∧ mHalf M x ≤ M.Q ∧ ((mHalf M x : ℕ) : ZMod M.Q) = x * (2 : ZMod M.Q)⁻¹ := by
  have hq := (modQ_or M hM)
  have := prime_fact M hM
  rw [mHalf_eq M hq.2.1 x (by omega)]
  have hodd : M.Q % 2 = 1 := by
    rcases hM with rfl | rfl <;> norm_num [modQ, modP]
  split_ifs with h
  · refine ⟨by omega, by omega, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (two_ne M hM)]
    have : x / 2 * 2 = x := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
    exact_mod_cast congrArg (fun t : ℕ => (t : ZMod M.Q)) this
  · refine ⟨by omega, by omega, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (two_ne M hM)]
    have : (x + M.Q) / 2 * 2 = x + M.Q := Nat.div_mul_cancel (by omega)
    have h2 := congrArg (fun t : ℕ => (t : ZMod M.Q)) this
    push_cast at h2
    rw [h2]; simp

end Ops

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Math.Gram (fwdZ invZ rep fwdIter invIter twExp fwdIter_rep fwdIter_invIter
  rep_top psi_2048 fwdZ_smul invZ_of_ge slot_root_neg)
open FalconQ64.Spec.KeyDomain (bitRev)

/-! ### Butterflies on canonical words -/

section Bfly
variable (M : Modulus) (hM : M = modQ ∨ M = modP)
include hM

theorem nat_of_canon (x : ℤ) (hx : 1 ≤ x ∧ x ≤ M.Q) :
    1 ≤ sigWord x ∧ sigWord x ≤ M.Q ∧ ((sigWord x : ℕ) : ZMod M.Q) = (x : ZMod M.Q) := by
  have h := sw_canon M hM x hx
  refine ⟨by omega, by omega, ?_⟩
  have := congrArg (fun t : ℤ => (t : ZMod M.Q)) h
  simpa using this

theorem bfly_fwd_lo (x y : ℤ) (hx : 1 ≤ x ∧ x ≤ M.Q) (hy : 1 ≤ y ∧ y ≤ M.Q) (e : ℕ) :
    1 ≤ store (mAdd M (sigWord x) (mmul M (sigWord y) (gm M e))) ∧
    store (mAdd M (sigWord x) (mmul M (sigWord y) (gm M e))) ≤ M.Q ∧
    ((store (mAdd M (sigWord x) (mmul M (sigWord y) (gm M e))) : ℤ) : ZMod M.Q) =
      x + (M.root : ZMod M.Q) ^ bitRev 10 e * y := by
  have := prime_fact M hM
  obtain ⟨x1, x2, x3⟩ := nat_of_canon M hM x hx
  obtain ⟨y1, y2, y3⟩ := nat_of_canon M hM y hy
  obtain ⟨m1, m2, m3⟩ := mmul_canon M hM _ _ ⟨y1, y2⟩ (gm_canon M hM e)
  obtain ⟨a1, a2, a3⟩ := add_canon M hM _ _ ⟨x1, x2⟩ ⟨m1, m2⟩
  rw [store_canon M hM _ a2]
  refine ⟨by omega, by omega, ?_⟩
  rw [Int.cast_natCast, a3, m3, gm_cast M hM, x3, y3]
  field_simp [u_ne M hM, two_ne M hM]

theorem bfly_fwd_hi (x y : ℤ) (hx : 1 ≤ x ∧ x ≤ M.Q) (hy : 1 ≤ y ∧ y ≤ M.Q) (e : ℕ) :
    1 ≤ store (mSub M (sigWord x) (mmul M (sigWord y) (gm M e))) ∧
    store (mSub M (sigWord x) (mmul M (sigWord y) (gm M e))) ≤ M.Q ∧
    ((store (mSub M (sigWord x) (mmul M (sigWord y) (gm M e))) : ℤ) : ZMod M.Q) =
      x - (M.root : ZMod M.Q) ^ bitRev 10 e * y := by
  have := prime_fact M hM
  obtain ⟨x1, x2, x3⟩ := nat_of_canon M hM x hx
  obtain ⟨y1, y2, y3⟩ := nat_of_canon M hM y hy
  obtain ⟨m1, m2, m3⟩ := mmul_canon M hM _ _ ⟨y1, y2⟩ (gm_canon M hM e)
  obtain ⟨a1, a2, a3⟩ := sub_canon M hM _ _ ⟨x1, x2⟩ ⟨m1, m2⟩
  rw [store_canon M hM _ a2]
  refine ⟨by omega, by omega, ?_⟩
  rw [Int.cast_natCast, a3, m3, gm_cast M hM, x3, y3]
  field_simp [u_ne M hM, two_ne M hM]

theorem bfly_inv_lo (x y : ℤ) (hx : 1 ≤ x ∧ x ≤ M.Q) (hy : 1 ≤ y ∧ y ≤ M.Q) :
    1 ≤ store (mHalf M (mAdd M (sigWord x) (sigWord y))) ∧
    store (mHalf M (mAdd M (sigWord x) (sigWord y))) ≤ M.Q ∧
    ((store (mHalf M (mAdd M (sigWord x) (sigWord y))) : ℤ) : ZMod M.Q) =
      (2 : ZMod M.Q)⁻¹ * (x + y) := by
  obtain ⟨x1, x2, x3⟩ := nat_of_canon M hM x hx
  obtain ⟨y1, y2, y3⟩ := nat_of_canon M hM y hy
  obtain ⟨a1, a2, a3⟩ := add_canon M hM _ _ ⟨x1, x2⟩ ⟨y1, y2⟩
  obtain ⟨h1, h2, h3⟩ := half_canon M hM _ ⟨a1, a2⟩
  rw [store_canon M hM _ h2]
  refine ⟨by omega, by omega, ?_⟩
  rw [Int.cast_natCast, h3, a3, x3, y3]; ring

theorem bfly_inv_hi (x y : ℤ) (hx : 1 ≤ x ∧ x ≤ M.Q) (hy : 1 ≤ y ∧ y ≤ M.Q) (e : ℕ) (he : e < 1024) :
    1 ≤ store (mmul M (mSub M (sigWord x) (sigWord y)) (igm M e)) ∧
    store (mmul M (mSub M (sigWord x) (sigWord y)) (igm M e)) ≤ M.Q ∧
    ((store (mmul M (mSub M (sigWord x) (sigWord y)) (igm M e)) : ℤ) : ZMod M.Q) =
      (2 : ZMod M.Q)⁻¹ * ((x - y) * (M.root : ZMod M.Q) ^ ((2048 - bitRev 10 e) % 2048)) := by
  have := prime_fact M hM
  obtain ⟨x1, x2, x3⟩ := nat_of_canon M hM x hx
  obtain ⟨y1, y2, y3⟩ := nat_of_canon M hM y hy
  obtain ⟨a1, a2, a3⟩ := sub_canon M hM _ _ ⟨x1, x2⟩ ⟨y1, y2⟩
  obtain ⟨m1, m2, m3⟩ := mmul_canon M hM _ _ ⟨a1, a2⟩ (igm_canon M hM e he)
  rw [store_canon M hM _ m2]
  refine ⟨by omega, by omega, ?_⟩
  rw [Int.cast_natCast, m3, a3, igm_cast M hM e he, x3, y3]
  field_simp [u_ne M hM, two_ne M hM]

end Bfly

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Math.Gram (fwdZ invZ rep fwdIter invIter twExp fwdIter_rep fwdIter_invIter
  rep_top psi_2048 fwdZ_smul invZ_of_ge slot_root_neg)
open FalconQ64.Spec.KeyDomain (bitRev)

theorem pow_geom (d s : ℕ) (hsd : s < d) :
    2 ^ (d - s) = 2 * 2 ^ (d - s - 1) ∧ 2 ^ s * 2 ^ (d - s) = 2 ^ d ∧ 2 ^ d / 2 ^ s = 2 ^ (d - s) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_succ']; congr 1; omega
  · rw [← pow_add]; congr 1; omega
  · rw [Nat.pow_div hsd.le (by norm_num)]

/-- Block geometry shared by the two stage lemmas: blocks of length `t = 2h` at `i·t`. -/
theorem block_geom (a : List ℤ) (t h nb : ℕ) (hth : t = 2 * h) (hlen : a.length = nb * t)
    (i : ℕ) (hi : i < nb) :
    (((a.drop (i * t)).take t).take h).length = h ∧
    (((a.drop (i * t)).take t).drop h).length = h ∧
    (∀ r < h, (((a.drop (i * t)).take t).take h).getD r 0 = a.getD (i * t + r) 0) ∧
    (∀ r < h, (((a.drop (i * t)).take t).drop h).getD r 0 = a.getD (i * t + h + r) 0) := by
  have hit : i * t + t ≤ a.length := by
    rw [hlen]; have : (i + 1) * t ≤ nb * t := Nat.mul_le_mul_right _ hi
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.length_drop, List.length_take]; omega
  · intro r hr
    rw [getD_take' _ _ _ _ hr, getD_take' _ _ _ _ (by omega), getD_drop']
  · intro r hr
    rw [getD_drop', getD_take' _ _ _ _ (by omega), getD_drop']; ring_nf

section Stage
variable (M : Modulus) (hM : M = modQ ∨ M = modP)
include hM

theorem fwdStage_spec (d s : ℕ) (hsd : s < d) (a : List ℤ) (ha : a.length = 2 ^ d)
    (hc : Canon M.Q a) :
    (fwdStage M (2 ^ s) (2 ^ (d - s)) a).length = 2 ^ d ∧
    Canon M.Q (fwdStage M (2 ^ s) (2 ^ (d - s)) a) ∧
    ∀ p, rz M.Q (fwdStage M (2 ^ s) (2 ^ (d - s)) a) p =
      fwdZ M.Q (M.root : ZMod M.Q) (2 ^ d) s (rz M.Q a) p := by
  obtain ⟨g1, g2, g3⟩ := pow_geom d s hsd
  generalize ht : 2 ^ (d - s) = t at g1 g2 g3
  generalize hh : 2 ^ (d - s - 1) = h at g1
  have hh0 : 0 < h := by rw [← hh]; positivity
  have ht2 : t / 2 = h := by omega
  have hlen : a.length = 2 ^ s * t := by rw [ha, g2]
  let B : ℕ → List ℤ := fun i =>
    fwdBlock M (gm M (i + 2 ^ s)) (((a.drop (i * t)).take t).take (t / 2))
      (((a.drop (i * t)).take t).drop (t / 2))
  have hB : ∀ i < 2 ^ s, (B i).length = t := by
    intro i hi
    obtain ⟨l1, l2, -, -⟩ := block_geom a t h (2 ^ s) (by omega) hlen i hi
    simp only [B, fwdBlock, List.length_append, List.length_zipWith, ht2, l1, l2, min_self]
    omega
  obtain ⟨L, G⟩ := getD_flatMap_range t B 0 (2 ^ s) hB
  have hstage : fwdStage M (2 ^ s) t a = (List.range (2 ^ s)).flatMap B := rfl
  rw [hstage]
  rw [g2] at L G
  have hcan : ∀ k < 2 ^ d, 1 ≤ a.getD k 0 ∧ a.getD k 0 ≤ M.Q := fun k hk =>
    canon_getD M.Q a hc k (by rw [ha]; exact hk)
  have hval : ∀ p < 2 ^ d,
      1 ≤ ((List.range (2 ^ s)).flatMap B).getD p 0 ∧ ((List.range (2 ^ s)).flatMap B).getD p 0 ≤ M.Q ∧
      rz M.Q ((List.range (2 ^ s)).flatMap B) p = fwdZ M.Q (M.root : ZMod M.Q) (2 ^ d) s (rz M.Q a) p := by
    intro p hp
    have hpi : p = t * (p / t) + p % t := (Nat.div_add_mod p t).symm
    have hj : p % t < t := Nat.mod_lt _ (by omega)
    have hi : p / t < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [← g2] at hp; linarith [Nat.mul_comm t (2 ^ s)]
    obtain ⟨l1, l2, elo, ehi⟩ := block_geom a t h (2 ^ s) (by omega) hlen (p / t) hi
    generalize p / t = i at hpi hi l1 l2 elo ehi
    generalize p % t = j at hpi hj
    have hit : i * t + t ≤ 2 ^ d := by
      have : (i + 1) * t ≤ 2 ^ s * t := Nat.mul_le_mul_right _ hi
      rw [g2] at this; nlinarith
    have hpi' : p = i * t + j := by rw [hpi]; ring
    unfold rz
    rw [G p hp]
    unfold fwdZ
    rw [if_pos hp, g3, ht2]
    have hdm : p / t = i ∧ p % t = j := by
      constructor
      · rw [hpi, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
      · rw [hpi, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [hdm.1, hdm.2]
    simp only [B, fwdBlock, ht2]
    by_cases hjh : j < h
    · rw [if_pos hjh, getD_app_l _ _ _ _ (by rw [List.length_zipWith, l1, l2, min_self]; exact hjh),
        getD_zipWith' _ _ _ _ _ 0 0 (by rw [l1]; exact hjh) (by rw [l2]; exact hjh),
        elo j hjh, ehi j hjh]
      have e1 : i * t + j = p := by rw [hpi]; ring
      have e2 : i * t + h + j = p + h := by rw [hpi]; ring
      rw [e1, e2]
      obtain ⟨b1, b2, b3⟩ := bfly_fwd_lo M hM _ _ (hcan p hp) (hcan (p + h) (by omega)) (i + 2 ^ s)
      refine ⟨b1, b2, ?_⟩
      rw [b3]; unfold twExp; rw [Nat.add_comm (2 ^ s) i]
    · rw [if_neg hjh, getD_app_r _ _ _ _ (by rw [List.length_zipWith, l1, l2, min_self]; omega),
        List.length_zipWith, l1, l2, min_self,
        getD_zipWith' _ _ _ _ _ 0 0 (by rw [l1]; omega) (by rw [l2]; omega),
        elo (j - h) (by omega), ehi (j - h) (by omega)]
      have e1 : i * t + (j - h) = p - h := by rw [hpi]; omega
      have e2 : i * t + h + (j - h) = p := by rw [hpi]; omega
      rw [e1, e2]
      obtain ⟨b1, b2, b3⟩ := bfly_fwd_hi M hM _ _ (hcan (p - h) (by omega)) (hcan p hp) (i + 2 ^ s)
      refine ⟨b1, b2, ?_⟩
      rw [b3]; unfold twExp; rw [Nat.add_comm (2 ^ s) i]
  refine ⟨L, (mem_iff_getD _ _).2 (fun k hk => ⟨(hval k (by omega)).1, (hval k (by omega)).2.1⟩),
    fun p => ?_⟩
  by_cases hp : p < 2 ^ d
  · exact (hval p hp).2.2
  · rw [rz_of_ge _ _ _ (by omega)]; unfold fwdZ; rw [if_neg hp]

theorem invStage_spec (d s : ℕ) (hsd : s < d) (hd : d ≤ 10) (a : List ℤ) (ha : a.length = 2 ^ d)
    (hc : Canon M.Q a) :
    (invStage M (2 ^ s) (2 ^ (d - s - 1)) a).length = 2 ^ d ∧
    Canon M.Q (invStage M (2 ^ s) (2 ^ (d - s - 1)) a) ∧
    ∀ p, rz M.Q (invStage M (2 ^ s) (2 ^ (d - s - 1)) a) p =
      (2 : ZMod M.Q)⁻¹ * invZ M.Q (M.root : ZMod M.Q) (2 ^ d) s (rz M.Q a) p := by
  obtain ⟨g1, g2, g3⟩ := pow_geom d s hsd
  generalize ht : 2 ^ (d - s) = t at g1 g2 g3
  generalize hh : 2 ^ (d - s - 1) = h at g1
  have hh0 : 0 < h := by rw [← hh]; positivity
  have hlen : a.length = 2 ^ s * t := by rw [ha, g2]
  have h2t : 2 * h = t := g1.symm
  let B : ℕ → List ℤ := fun i =>
    invBlock M (igm M (i + 2 ^ s)) (((a.drop (i * (2 * h))).take (2 * h)).take h)
      (((a.drop (i * (2 * h))).take (2 * h)).drop h)
  have hB : ∀ i < 2 ^ s, (B i).length = t := by
    intro i hi
    obtain ⟨l1, l2, -, -⟩ := block_geom a t h (2 ^ s) (by omega) hlen i hi
    simp only [B, invBlock, List.length_append, List.length_zipWith, h2t, l1, l2, min_self]
    omega
  obtain ⟨L, G⟩ := getD_flatMap_range t B 0 (2 ^ s) hB
  have hstage : invStage M (2 ^ s) h a = (List.range (2 ^ s)).flatMap B := rfl
  rw [hstage]
  rw [g2] at L G
  have hcan : ∀ k < 2 ^ d, 1 ≤ a.getD k 0 ∧ a.getD k 0 ≤ M.Q := fun k hk =>
    canon_getD M.Q a hc k (by rw [ha]; exact hk)
  have hval : ∀ p < 2 ^ d,
      1 ≤ ((List.range (2 ^ s)).flatMap B).getD p 0 ∧ ((List.range (2 ^ s)).flatMap B).getD p 0 ≤ M.Q ∧
      rz M.Q ((List.range (2 ^ s)).flatMap B) p =
        (2 : ZMod M.Q)⁻¹ * invZ M.Q (M.root : ZMod M.Q) (2 ^ d) s (rz M.Q a) p := by
    intro p hp
    have hpi : p = t * (p / t) + p % t := (Nat.div_add_mod p t).symm
    have hj : p % t < t := Nat.mod_lt _ (by omega)
    have hi : p / t < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [← g2] at hp; linarith [Nat.mul_comm t (2 ^ s)]
    obtain ⟨l1, l2, elo, ehi⟩ := block_geom a t h (2 ^ s) (by omega) hlen (p / t) hi
    have hie : p / t + 2 ^ s < 1024 := by
      have : 2 ^ s ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    generalize p / t = i at hpi hi l1 l2 elo ehi hie
    generalize p % t = j at hpi hj
    have hit : i * t + t ≤ 2 ^ d := by
      have : (i + 1) * t ≤ 2 ^ s * t := Nat.mul_le_mul_right _ hi
      rw [g2] at this; nlinarith
    have hpi' : p = i * t + j := by rw [hpi]; ring
    unfold rz
    rw [G p hp]
    unfold invZ
    rw [if_pos hp, g3, show t / 2 = h by omega]
    have hdm : p / t = i ∧ p % t = j := by
      constructor
      · rw [hpi, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
      · rw [hpi, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [hdm.1, hdm.2]
    simp only [B, invBlock, h2t]
    by_cases hjh : j < h
    · rw [if_pos hjh, getD_app_l _ _ _ _ (by rw [List.length_zipWith, l1, l2, min_self]; exact hjh),
        getD_zipWith' _ _ _ _ _ 0 0 (by rw [l1]; exact hjh) (by rw [l2]; exact hjh),
        elo j hjh, ehi j hjh]
      have e1 : i * t + j = p := by rw [hpi]; ring
      have e2 : i * t + h + j = p + h := by rw [hpi]; ring
      rw [e1, e2]
      obtain ⟨b1, b2, b3⟩ := bfly_inv_lo M hM _ _ (hcan p hp) (hcan (p + h) (by omega))
      refine ⟨b1, b2, ?_⟩
      rw [b3]
    · rw [if_neg hjh, getD_app_r _ _ _ _ (by rw [List.length_zipWith, l1, l2, min_self]; omega),
        List.length_zipWith, l1, l2, min_self,
        getD_zipWith' _ _ _ _ _ 0 0 (by rw [l1]; omega) (by rw [l2]; omega),
        elo (j - h) (by omega), ehi (j - h) (by omega)]
      have e1 : i * t + (j - h) = p - h := by rw [hpi]; omega
      have e2 : i * t + h + (j - h) = p := by rw [hpi]; omega
      rw [e1, e2]
      obtain ⟨b1, b2, b3⟩ := bfly_inv_hi M hM _ _ (hcan (p - h) (by omega)) (hcan p hp) (i + 2 ^ s) hie
      refine ⟨b1, b2, ?_⟩
      rw [b3]; unfold twExp; rw [Nat.add_comm (2 ^ s) i]
  refine ⟨L, (mem_iff_getD _ _).2 (fun k hk => ⟨(hval k (by omega)).1, (hval k (by omega)).2.1⟩),
    fun p => ?_⟩
  by_cases hp : p < 2 ^ d
  · exact (hval p hp).2.2
  · rw [rz_of_ge _ _ _ (by omega)]; unfold invZ; rw [if_neg hp]; ring

end Stage

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Math.Gram (fwdZ invZ rep fwdIter invIter twExp fwdIter_rep fwdIter_invIter
  rep_top psi_2048 fwdZ_smul invZ_of_ge slot_root_neg)
open FalconQ64.Spec.KeyDomain (bitRev)

/-! ### ZMod-level stage algebra (complements of `Math/Gram.lean`) -/

theorem invZ_smul (P : ℕ) (ψ : ZMod P) (n s : ℕ) (c : ZMod P) (v : ℕ → ZMod P) (p : ℕ) :
    invZ P ψ n s (fun q => c * v q) p = c * invZ P ψ n s v p := by
  unfold invZ; split_ifs <;> ring

theorem invIter_smul (P : ℕ) (ψ : ZMod P) (n : ℕ) (c : ZMod P) :
    ∀ k (v : ℕ → ZMod P), invIter P ψ n k (fun q => c * v q) = fun q => c * invIter P ψ n k v q := by
  intro k
  induction k with
  | zero => intro v; rfl
  | succ k ih =>
    intro v
    simp only [invIter]
    rw [show invZ P ψ n k (fun q => c * v q) = fun q => c * invZ P ψ n k v q from
      funext (invZ_smul P ψ n k c v)]
    exact ih _

-- the private lemmas `divmod_of`, `geom` of `Math/Gram.lean`, restated here.
theorem divmod_of' (p D q r : ℕ) (hD : 0 < D) (hp : p = D * q + r) (hr : r < D) :
    p / D = q ∧ p % D = r := by
  subst hp
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem geom' (d s : ℕ) (hsd : s < d) :
    2 ^ d / 2 ^ s = 2 * 2 ^ (d - s - 1) ∧ 2 ^ d = 2 ^ s * (2 * 2 ^ (d - s - 1)) := by
  have e1 : 2 * 2 ^ (d - s - 1) = 2 ^ (d - s) := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨?_, ?_⟩
  · rw [e1, Nat.pow_div hsd.le (by norm_num)]
  · rw [e1, ← pow_add]; congr 1; omega

theorem inv_fwd (P : ℕ) (ψ : ZMod P) (hψ : ψ ^ 1024 = -1) (d s : ℕ) (hsd : s < d) (hd : d ≤ 10)
    (v : ℕ → ZMod P) (p : ℕ) :
    invZ P ψ (2 ^ d) s (fwdZ P ψ (2 ^ d) s v) p = if p < 2 ^ d then 2 * v p else 0 := by
  obtain ⟨g1, g3⟩ := geom' d s hsd
  set h := 2 ^ (d - s - 1) with hh
  have hh0 : 0 < h := by positivity
  unfold invZ fwdZ
  rw [g1, show 2 * h / 2 = h by omega]
  by_cases hp : p < 2 ^ d
  swap
  · simp only [if_neg hp]
  simp only [if_pos hp]
  set i := p / (2 * h) with hi_def
  set j := p % (2 * h) with hj_def
  have hpij : p = 2 * h * i + j := (Nat.div_add_mod p (2 * h)).symm
  have hj2 : j < 2 * h := Nat.mod_lt _ (by omega)
  have hi : i < 2 ^ s := by
    rw [hi_def, Nat.div_lt_iff_lt_mul (by omega)]; rw [g3] at hp; linarith
  have hww : ψ ^ twExp s i * ψ ^ ((2048 - twExp s i) % 2048) = 1 := by
    have := FalconQ64.Math.Gram.twExp_lt s i
    rcases Nat.eq_zero_or_pos (twExp s i) with h0 | h0
    · rw [h0]; simp
    · rw [Nat.mod_eq_of_lt (by omega), ← pow_add,
        show twExp s i + (2048 - twExp s i) = 2048 by omega, psi_2048 ψ hψ]
  by_cases hjh : j < h
  · have hph : p + h < 2 ^ d := by
      rw [g3]; have : i + 1 ≤ 2 ^ s := hi
      nlinarith
    obtain ⟨d1, d2⟩ := divmod_of' (p + h) (2 * h) i (j + h) (by omega) (by rw [hpij]; ring) (by omega)
    simp only [if_pos hjh, if_pos hph, d1, d2, if_neg (show ¬ (j + h < h) by omega),
      Nat.add_sub_cancel]
    ring
  · have hhj : h ≤ j := by omega
    have hp_h : p - h < 2 ^ d := by omega
    obtain ⟨d1, d2⟩ := divmod_of' (p - h) (2 * h) i (j - h) (by omega)
      (by rw [hpij]; zify [hhj, show h ≤ 2 * h * i + j by nlinarith]; ring) (by omega)
    simp only [if_neg hjh, if_pos hp_h, d1, d2, if_pos (show j - h < h by omega),
      show p - h + h = p by omega]
    linear_combination (2 * v p) * hww

theorem fwdIter_supp (P : ℕ) (ψ : ZMod P) (n : ℕ) :
    ∀ k (v : ℕ → ZMod P), (∀ p, n ≤ p → v p = 0) → ∀ p, n ≤ p → fwdIter P ψ n k v p = 0 := by
  intro k
  induction k with
  | zero => intro v hv p hp; exact hv p hp
  | succ k ih =>
    intro v hv p hp
    simp only [fwdIter]; unfold fwdZ; rw [if_neg (by omega)]

theorem invIter_fwdIter (P : ℕ) (ψ : ZMod P) (hψ : ψ ^ 1024 = -1) (d : ℕ) (hd : d ≤ 10) :
    ∀ k, k ≤ d → ∀ (v : ℕ → ZMod P), (∀ p, 2 ^ d ≤ p → v p = 0) →
      invIter P ψ (2 ^ d) k (fwdIter P ψ (2 ^ d) k v) = fun p => 2 ^ k * v p := by
  intro k
  induction k with
  | zero => intro _ v _; funext p; simp [fwdIter, invIter]
  | succ k ih =>
    intro hk v hv
    simp only [fwdIter, invIter]
    have e : invZ P ψ (2 ^ d) k (fwdZ P ψ (2 ^ d) k (fwdIter P ψ (2 ^ d) k v)) =
        fun p => 2 * fwdIter P ψ (2 ^ d) k v p := by
      funext p
      rw [inv_fwd P ψ hψ d k (by omega) hd]
      split_ifs with hp
      · rfl
      · rw [fwdIter_supp P ψ _ k v hv p (by omega)]; ring
    rw [e, invIter_smul, ih (by omega) v hv]
    funext p; ring

/-! ### Loops on words -/

section Loops
variable (M : Modulus) (hM : M = modQ ∨ M = modP)
include hM

theorem fwdLoop_spec (d : ℕ) (v0 : ℕ → ZMod M.Q) :
    ∀ k s fuel (a : List ℤ), d - s = k → s ≤ d → k ≤ fuel → a.length = 2 ^ d → Canon M.Q a →
      (∀ p, rz M.Q a p = fwdIter M.Q (M.root : ZMod M.Q) (2 ^ d) s v0 p) →
      (fwdLoop M fuel (2 ^ s) (2 ^ (d - s)) a).length = 2 ^ d ∧
      Canon M.Q (fwdLoop M fuel (2 ^ s) (2 ^ (d - s)) a) ∧
      ∀ p, rz M.Q (fwdLoop M fuel (2 ^ s) (2 ^ (d - s)) a) p =
        fwdIter M.Q (M.root : ZMod M.Q) (2 ^ d) d v0 p := by
  intro k
  induction k with
  | zero =>
    intro s fuel a hk hs hf ha hc hres
    have hsd : s = d := by omega
    subst hsd
    have hstop : fwdLoop M fuel (2 ^ s) (2 ^ (s - s)) a = a := by
      cases fuel with
      | zero => rfl
      | succ f => simp only [fwdLoop]; rw [if_neg (by omega)]
    rw [hstop]; exact ⟨ha, hc, hres⟩
  | succ k ih =>
    intro s fuel a hk hs hf ha hc hres
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hsd : s < d := by omega
    have hlt : 2 ^ s < a.length := by rw [ha]; exact Nat.pow_lt_pow_right (by norm_num) hsd
    simp only [fwdLoop]
    rw [if_pos hlt, show 2 * 2 ^ s = 2 ^ (s + 1) by ring,
      show 2 ^ (d - s) / 2 = 2 ^ (d - (s + 1)) by
        rw [show d - s = (d - (s + 1)) + 1 by omega, pow_succ]; simp]
    obtain ⟨t1, t2, t3⟩ := fwdStage_spec M hM d s hsd a ha hc
    refine ih (s + 1) f _ (by omega) (by omega) (by omega) t1 t2 (fun p => ?_)
    rw [t3 p]; simp only [fwdIter]
    congr 1; funext q; exact hres q

theorem intToNtt_spec (d : ℕ) (a : List ℤ) (ha : a.length = 2 ^ d) (hc : Canon M.Q a) :
    (intToNtt M a).length = 2 ^ d ∧ Canon M.Q (intToNtt M a) ∧
      ∀ p, rz M.Q (intToNtt M a) p = fwdIter M.Q (M.root : ZMod M.Q) (2 ^ d) d (rz M.Q a) p := by
  have e : intToNtt M a = fwdLoop M (2 ^ d) (2 ^ 0) (2 ^ (d - 0)) a := by
    unfold intToNtt; rw [ha]; simp
  rw [e]
  exact fwdLoop_spec M hM d (rz M.Q a) d 0 (2 ^ d) a (by omega) (by omega)
    (Nat.lt_two_pow_self).le ha hc (fun p => rfl)

theorem invLoop_spec (d : ℕ) (hd : d ≤ 10) :
    ∀ s fuel (a : List ℤ), s < d → s + 1 ≤ fuel → a.length = 2 ^ d → Canon M.Q a →
      (invLoop M fuel (2 ^ s) (2 ^ (d - s - 1)) a).length = 2 ^ d ∧
      Canon M.Q (invLoop M fuel (2 ^ s) (2 ^ (d - s - 1)) a) ∧
      ∀ p, rz M.Q (invLoop M fuel (2 ^ s) (2 ^ (d - s - 1)) a) p =
        (2 : ZMod M.Q)⁻¹ ^ (s + 1) * invIter M.Q (M.root : ZMod M.Q) (2 ^ d) (s + 1) (rz M.Q a) p := by
  intro s
  induction s with
  | zero =>
    intro fuel a hsd hf ha hc
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨t1, t2, t3⟩ := invStage_spec M hM d 0 hsd hd a ha hc
    have hstop : ∀ b t, invLoop M f 0 t b = b := by
      intro b t; cases f with
      | zero => rfl
      | succ g => simp [invLoop]
    simp only [invLoop]
    rw [if_pos (by norm_num), show 2 ^ 0 / 2 = 0 by norm_num, hstop]
    refine ⟨t1, t2, fun p => ?_⟩
    rw [t3 p]; simp [invIter]
  | succ s ih =>
    intro fuel a hsd hf ha hc
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨t1, t2, t3⟩ := invStage_spec M hM d (s + 1) hsd hd a ha hc
    simp only [invLoop]
    rw [if_pos (by positivity), show 2 ^ (s + 1) / 2 = 2 ^ s by rw [pow_succ]; simp,
      show 2 * 2 ^ (d - (s + 1) - 1) = 2 ^ (d - s - 1) by
        rw [← pow_succ']; congr 1; omega]
    obtain ⟨r1, r2, r3⟩ := ih f _ (by omega) (by omega) t1 t2
    refine ⟨r1, r2, fun p => ?_⟩
    rw [r3 p]
    have : rz M.Q (invStage M (2 ^ (s + 1)) (2 ^ (d - (s + 1) - 1)) a) =
        fun q => (2 : ZMod M.Q)⁻¹ * invZ M.Q (M.root : ZMod M.Q) (2 ^ d) (s + 1) (rz M.Q a) q :=
      funext t3
    rw [this, invIter_smul]
    simp only [invIter]
    ring

theorem nttToInt_spec (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 10) (a : List ℤ) (ha : a.length = 2 ^ d)
    (hc : Canon M.Q a) :
    (nttToInt M a).length = 2 ^ d ∧ Canon M.Q (nttToInt M a) ∧
      ∀ p, rz M.Q (nttToInt M a) p =
        (2 : ZMod M.Q)⁻¹ ^ d * invIter M.Q (M.root : ZMod M.Q) (2 ^ d) d (rz M.Q a) p := by
  have e : nttToInt M a = invLoop M (2 ^ d) (2 ^ (d - 1)) (2 ^ (d - (d - 1) - 1)) a := by
    unfold nttToInt; rw [ha, show d - (d - 1) - 1 = 0 by omega, pow_zero]
    congr 1
    rw [show d = (d - 1) + 1 by omega, pow_succ]; simp
  rw [e]
  have := invLoop_spec M hM d hd (d - 1) (2 ^ d) a (by omega)
    (by have := @Nat.lt_two_pow_self d; omega) ha hc
  rw [show d - 1 + 1 = d by omega] at this
  exact this

end Loops

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Math.Gram (fwdZ invZ rep fwdIter invIter twExp fwdIter_rep fwdIter_invIter
  rep_top psi_2048 fwdZ_smul invZ_of_ge slot_root_neg slotExp)
open FalconQ64.Spec.KeyDomain (bitRev negMul)

/-! ### Negacyclic evaluation over any commutative ring -/

-- `pow_of_le`, `negMul_sum_k`, `eval_negMul` of `Math/KeyCondition.lean`, generalised from `ℂ`
-- to any commutative ring (coefficients in the ring).
theorem pow_of_le' {R : Type*} [CommRing R] {n : ℕ} (z : R) (hz : z ^ n = -1) (m : ℕ) (hm : n ≤ m) :
    z ^ m = -z ^ (m - n) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, hz, Nat.add_sub_cancel_left]; ring

theorem negMul_sum_k' {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) (c z : R) (hz : z ^ n = -1) :
    ∑ k : Fin n, (if i.val + j.val = k.val then c * z ^ (k : ℕ)
      else if i.val + j.val = k.val + n then -(c * z ^ (k : ℕ)) else 0)
      = c * z ^ (i.val + j.val) := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val + j.val < n
  · rw [Finset.sum_eq_single ⟨i.val + j.val, h⟩]
    · simp
    · intro b _ hb
      have hb' : b.val ≠ i.val + j.val := fun e => hb (Fin.ext e)
      have := b.isLt
      rw [if_neg (by omega), if_neg (by omega)]
    · simp
  · rw [Finset.sum_eq_single ⟨i.val + j.val - n, by omega⟩]
    · dsimp only
      rw [if_neg (by omega), if_pos (by omega), pow_of_le' z hz (i.val + j.val) (by omega)]
      ring
    · intro b _ hb
      have hb' : b.val ≠ i.val + j.val - n := fun e => hb (Fin.ext e)
      have := b.isLt
      rw [if_neg (by omega), if_neg (by omega)]
    · simp

theorem eval_negMul' {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) (z : R) (hz : z ^ n = -1) :
    ∑ k : Fin n, negMul a b k * z ^ (k : ℕ) =
      (∑ k : Fin n, a k * z ^ (k : ℕ)) * (∑ k : Fin n, b k * z ^ (k : ℕ)) := by
  unfold negMul
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul, ite_mul, neg_mul, zero_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [negMul_sum_k' i j _ z hz, pow_add]
  ring

/-! ### Extension by zero and the transform of a polynomial -/

def ext {R : Type*} [Zero R] {n : ℕ} (a : Fin n → R) (t : ℕ) : R :=
  if h : t < n then a ⟨t, h⟩ else 0

/-- The value of slot `p` of a polynomial: evaluation at `ψ^(slotExp d p)`. -/
def evS {P : ℕ} (ψ : ZMod P) (d : ℕ) (a : Fin (2 ^ d) → ZMod P) (p : ℕ) : ZMod P :=
  ∑ k : Fin (2 ^ d), a k * (ψ ^ slotExp d p) ^ (k : ℕ)

theorem fwdIter_ext (P : ℕ) (ψ : ZMod P) (hψ : ψ ^ 1024 = -1) (d : ℕ) (hd : d ≤ 10)
    (a : Fin (2 ^ d) → ZMod P) (p : ℕ) :
    fwdIter P ψ (2 ^ d) d (ext a) p = if p < 2 ^ d then evS ψ d a p else 0 := by
  rw [fwdIter_rep P ψ hψ d hd (ext a) (fun q hq => by unfold ext; rw [dif_neg (by omega)]) d le_rfl,
    rep_top]
  split_ifs with hp
  · unfold evS
    rw [← Fin.sum_univ_eq_sum_range (fun t => ext a t * ψ ^ (slotExp d p * t))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold ext; rw [dif_pos k.isLt, pow_mul]
  · rfl

theorem evS_negMul (P : ℕ) (ψ : ZMod P) (hψ : ψ ^ 1024 = -1) (d : ℕ) (hd : d ≤ 10)
    (a b : Fin (2 ^ d) → ZMod P) (p : ℕ) :
    evS ψ d (negMul a b) p = evS ψ d a p * evS ψ d b p := by
  unfold evS
  exact eval_negMul' a b _ (slot_root_neg P ψ d hd hψ p)

theorem evS_add (P : ℕ) (ψ : ZMod P) (d : ℕ) (a b : Fin (2 ^ d) → ZMod P) (p : ℕ) :
    evS ψ d (a + b) p = evS ψ d a p + evS ψ d b p := by
  unfold evS; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_); simp only [Pi.add_apply]; ring

theorem evS_sub (P : ℕ) (ψ : ZMod P) (d : ℕ) (a b : Fin (2 ^ d) → ZMod P) (p : ℕ) :
    evS ψ d (a - b) p = evS ψ d a p - evS ψ d b p := by
  unfold evS; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_); simp only [Pi.sub_apply]; ring

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Math.Gram (fwdZ invZ rep fwdIter invIter twExp fwdIter_rep fwdIter_invIter
  rep_top psi_2048 fwdZ_smul invZ_of_ge slot_root_neg slotExp)
open FalconQ64.Spec.KeyDomain (bitRev negMul)

/-! ### Vector operations on canonical words -/

section Vec
variable (M : Modulus) (hM : M = modQ ∨ M = modP)
include hM

theorem r2_canon : 1 ≤ M.R2 ∧ M.R2 ≤ M.Q := by
  rcases hM with rfl | rfl <;> norm_num [modQ, modP]

theorem zip_canon (f : ℤ → ℤ → ℤ) (a b : List ℤ) (n : ℕ) (ha : a.length = n) (hb : b.length = n)
    (hca : Canon M.Q a) (hcb : Canon M.Q b) (g : ZMod M.Q → ZMod M.Q → ZMod M.Q)
    (hf : ∀ x y : ℤ, 1 ≤ x ∧ x ≤ (M.Q : ℤ) → 1 ≤ y ∧ y ≤ (M.Q : ℤ) →
      1 ≤ f x y ∧ f x y ≤ M.Q ∧ ((f x y : ℤ) : ZMod M.Q) = g x y) :
    (List.zipWith f a b).length = n ∧ Canon M.Q (List.zipWith f a b) ∧
      ∀ p, p < n → rz M.Q (List.zipWith f a b) p = g (rz M.Q a p) (rz M.Q b p) := by
  have hl : (List.zipWith f a b).length = n := by rw [List.length_zipWith, ha, hb, min_self]
  have hv : ∀ p < n, (List.zipWith f a b).getD p 0 = f (a.getD p 0) (b.getD p 0) := fun p hp =>
    getD_zipWith' _ _ _ _ _ 0 0 (by omega) (by omega)
  refine ⟨hl, (mem_iff_getD _ _).2 (fun k hk => ?_), fun p hp => ?_⟩
  · rw [hl] at hk; rw [hv k hk]
    have := hf _ _ (canon_getD _ _ hca k (by omega)) (canon_getD _ _ hcb k (by omega))
    exact ⟨this.1, this.2.1⟩
  · unfold rz; rw [hv p hp]
    exact (hf _ _ (canon_getD _ _ hca p (by omega)) (canon_getD _ _ hcb p (by omega))).2.2

theorem mulNtt_spec (a b : List ℤ) (n : ℕ) (ha : a.length = n) (hb : b.length = n)
    (hca : Canon M.Q a) (hcb : Canon M.Q b) :
    (mulNtt M a b).length = n ∧ Canon M.Q (mulNtt M a b) ∧
      ∀ p, rz M.Q (mulNtt M a b) p = rz M.Q a p * rz M.Q b p := by
  have := prime_fact M hM
  obtain ⟨l, c, v⟩ := zip_canon M hM (fun x y => store (mmul M (mmul M (sigWord x) (sigWord y)) M.R2))
    a b n ha hb hca hcb (fun x y => x * y) (fun (x y : ℤ) hx hy => by
    obtain ⟨x1, x2, x3⟩ := nat_of_canon M hM x hx
    obtain ⟨y1, y2, y3⟩ := nat_of_canon M hM y hy
    obtain ⟨m1, m2, m3⟩ := mmul_canon M hM _ _ ⟨x1, x2⟩ ⟨y1, y2⟩
    obtain ⟨k1, k2, k3⟩ := mmul_canon M hM _ _ ⟨m1, m2⟩ (r2_canon M hM)
    rw [store_canon M hM _ k2]
    refine ⟨by omega, by omega, ?_⟩
    rw [Int.cast_natCast, k3, m3, x3, y3, r2_eq M hM]
    field_simp [u_ne M hM, two_ne M hM])
  change (mulNtt M a b).length = n at l
  refine ⟨l, c, fun p => ?_⟩
  by_cases hp : p < n
  · exact v p hp
  · rw [rz_of_ge _ _ _ (by omega), rz_of_ge _ _ _ (by omega)]; ring

theorem subPoly_spec (a b : List ℤ) (n : ℕ) (ha : a.length = n) (hb : b.length = n)
    (hca : Canon M.Q a) (hcb : Canon M.Q b) :
    (subPoly M a b).length = n ∧ Canon M.Q (subPoly M a b) ∧
      ∀ p, rz M.Q (subPoly M a b) p = rz M.Q a p - rz M.Q b p := by
  obtain ⟨l, c, v⟩ := zip_canon M hM (fun x y => store (mSub M (sigWord x) (sigWord y)))
    a b n ha hb hca hcb (fun x y => x - y) (fun (x y : ℤ) hx hy => by
    obtain ⟨x1, x2, x3⟩ := nat_of_canon M hM x hx
    obtain ⟨y1, y2, y3⟩ := nat_of_canon M hM y hy
    obtain ⟨m1, m2, m3⟩ := sub_canon M hM _ _ ⟨x1, x2⟩ ⟨y1, y2⟩
    rw [store_canon M hM _ m2]
    refine ⟨by omega, by omega, ?_⟩
    rw [Int.cast_natCast, m3, x3, y3])
  change (subPoly M a b).length = n at l
  refine ⟨l, c, fun p => ?_⟩
  by_cases hp : p < n
  · exact v p hp
  · rw [rz_of_ge _ _ _ (by omega), rz_of_ge _ _ _ (by omega), rz_of_ge _ _ _ (by omega)]; ring

theorem addPoly_spec (a b : List ℤ) (n : ℕ) (ha : a.length = n) (hb : b.length = n)
    (hca : Canon M.Q a) (hcb : Canon M.Q b) :
    (addPoly M a b).length = n ∧ Canon M.Q (addPoly M a b) ∧
      ∀ p, rz M.Q (addPoly M a b) p = rz M.Q a p + rz M.Q b p := by
  obtain ⟨l, c, v⟩ := zip_canon M hM (fun x y => store (mAdd M (sigWord x) (sigWord y)))
    a b n ha hb hca hcb (fun x y => x + y) (fun (x y : ℤ) hx hy => by
    obtain ⟨x1, x2, x3⟩ := nat_of_canon M hM x hx
    obtain ⟨y1, y2, y3⟩ := nat_of_canon M hM y hy
    obtain ⟨m1, m2, m3⟩ := add_canon M hM _ _ ⟨x1, x2⟩ ⟨y1, y2⟩
    rw [store_canon M hM _ m2]
    refine ⟨by omega, by omega, ?_⟩
    rw [Int.cast_natCast, m3, x3, y3])
  change (addPoly M a b).length = n at l
  refine ⟨l, c, fun p => ?_⟩
  by_cases hp : p < n
  · exact v p hp
  · rw [rz_of_ge _ _ _ (by omega), rz_of_ge _ _ _ (by omega), rz_of_ge _ _ _ (by omega)]; ring

theorem map_canon (f : ℤ → ℤ) (a : List ℤ) (P : ℤ → Prop) (hP : ∀ x ∈ a, P x)
    (g : ℤ → ZMod M.Q) (hf : ∀ x, P x → 1 ≤ f x ∧ f x ≤ M.Q ∧ ((f x : ℤ) : ZMod M.Q) = g x) :
    (a.map f).length = a.length ∧ Canon M.Q (a.map f) ∧
      ∀ p, p < a.length → rz M.Q (a.map f) p = g (a.getD p 0) := by
  have hv : ∀ p < a.length, (a.map f).getD p 0 = f (a.getD p 0) := fun p hp =>
    getD_map' _ _ _ _ 0 hp
  have hPg : ∀ k < a.length, P (a.getD k 0) := (mem_iff_getD a P).1 hP
  refine ⟨List.length_map _, (mem_iff_getD _ _).2 (fun k hk => ?_), fun p hp => ?_⟩
  · rw [List.length_map] at hk; rw [hv k hk]
    exact ⟨(hf _ (hPg k hk)).1, (hf _ (hPg k hk)).2.1⟩
  · unfold rz; rw [hv p hp]; exact (hf _ (hPg p hp)).2.2

theorem mulconst3_spec (a : List ℤ) (hca : Canon M.Q a) :
    (mulconst M a 3).length = a.length ∧ Canon M.Q (mulconst M a 3) ∧
      ∀ p, rz M.Q (mulconst M a 3) p = 3 * rz M.Q a p := by
  have := prime_fact M hM
  have hq := modQ_or M hM
  obtain ⟨c1, c2, c3⟩ := mmul_canon M hM 3 M.R2 ⟨by norm_num, by omega⟩ (r2_canon M hM)
  obtain ⟨l, c, v⟩ := map_canon M hM (fun x => store (mmul M (sigWord x) (mmul M 3 M.R2))) a
    (fun x => 1 ≤ x ∧ x ≤ M.Q) hca (fun x => 3 * (x : ZMod M.Q)) (fun (x : ℤ) hx => by
      obtain ⟨x1, x2, x3⟩ := nat_of_canon M hM x hx
      obtain ⟨m1, m2, m3⟩ := mmul_canon M hM _ _ ⟨x1, x2⟩ ⟨c1, c2⟩
      rw [store_canon M hM _ m2]
      refine ⟨by omega, by omega, ?_⟩
      rw [Int.cast_natCast, m3, c3, x3, r2_eq M hM]
      field_simp [u_ne M hM, two_ne M hM]; push_cast; ring)
  refine ⟨l, c, fun p => ?_⟩
  by_cases hp : p < a.length
  · exact v p hp
  · rw [rz_of_ge _ _ _ (by unfold mulconst; rw [List.length_map]; omega),
      rz_of_ge _ _ _ (by omega)]; ring

theorem intToSigned_spec (a : List ℤ) (hca : Canon M.Q a) :
    intToSigned M a = a.map (cent M.Q) := by
  have hq := modQ_or M hM
  unfold intToSigned
  refine List.map_congr_left (fun x hx => ?_)
  rw [toSignedWord_eq M (by omega) hq.2.1 x (hca x hx).1 (hca x hx).2,
    cent_eq M.Q (by omega) x (hca x hx).1 (hca x hx).2]

end Vec

theorem signedToInt_spec (M : Modulus) (hM : M = modQ ∨ M = modP) (a : List ℤ)
    (ha : ∀ x ∈ a, |x| < M.Q) :
    (signedToInt M a).length = a.length ∧ Canon M.Q (signedToInt M a) ∧
      ∀ p, rz M.Q (signedToInt M a) p = ((a.getD p 0 : ℤ) : ZMod M.Q) := by
  have hq := modQ_or M hM
  obtain ⟨l, c, v⟩ := map_canon M hM (toRes M) a _ ha (fun x => (x : ZMod M.Q))
    (fun x hx => by
      obtain ⟨r1, r2, r3⟩ := toRes_canonical_aux M hM x hx
      exact ⟨r1, r2, (ZMod.intCast_eq_intCast_iff' _ _ _).2 r3⟩)
  refine ⟨l, c, fun p => ?_⟩
  by_cases hp : p < a.length
  · exact v p hp
  · rw [rz_of_ge _ _ _ (by unfold signedToInt; rw [List.length_map]; omega),
      getD_of_ge'' _ _ _ (by omega)]; simp

/-- `mq2::signed_to_int` on entries with `|x| < q'` (the canonical residues). -/
theorem signedToIntP_spec (a : List ℤ) (ha : ∀ x ∈ a, |x| < 18433) :
    (signedToIntP a).length = a.length ∧ Canon modP.Q (signedToIntP a) ∧
      ∀ p, rz modP.Q (signedToIntP a) p = ((a.getD p 0 : ℤ) : ZMod modP.Q) :=
  signedToInt_spec modP (Or.inr rfl) a ha

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Math.Gram (fwdZ invZ rep fwdIter invIter twExp fwdIter_rep fwdIter_invIter
  rep_top psi_2048 fwdZ_smul invZ_of_ge slot_root_neg slotExp)
open FalconQ64.Spec.KeyDomain (bitRev negMul)

theorem getD_ofFn' {n : ℕ} (f : Fin n → ℤ) (p : ℕ) (hp : p < n) :
    (List.ofFn f).getD p 0 = f ⟨p, hp⟩ := by
  simp [List.getD_eq_getElem?_getD, hp]

theorem rz_ofFn (Q : ℕ) {n : ℕ} (f : Fin n → ℤ) :
    rz Q (List.ofFn f) = ext (fun k => ((f k : ℤ) : ZMod Q)) := by
  funext p
  unfold rz ext
  by_cases hp : p < n
  · rw [dif_pos hp, getD_ofFn' f p hp]
  · rw [dif_neg hp, getD_of_ge'' _ _ _ (by simp; omega)]; simp

theorem cent_congr (p : ℕ) (x y : ℤ) (h : x % p = y % p) : cent p x = cent p y := by
  unfold cent; rw [h]

section Pipe
variable (M : Modulus) (hM : M = modQ ∨ M = modP)
include hM

/-- Forward transform of canonical words with residues `ext y`. -/
theorem fwd_of (d : ℕ) (hd : d ≤ 10) (X : List ℤ) (hl : X.length = 2 ^ d) (hc : Canon M.Q X)
    (y : Fin (2 ^ d) → ZMod M.Q) (hX : rz M.Q X = ext y) :
    (intToNtt M X).length = 2 ^ d ∧ Canon M.Q (intToNtt M X) ∧
      ∀ p, rz M.Q (intToNtt M X) p = if p < 2 ^ d then evS (M.root : ZMod M.Q) d y p else 0 := by
  obtain ⟨l, c, r⟩ := intToNtt_spec M hM d X hl hc
  refine ⟨l, c, fun p => ?_⟩
  rw [r p, hX, fwdIter_ext _ _ (root_pow M hM) d hd]

/-- Inverse transform of canonical words holding the slots of `y`. -/
theorem inv_of (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 10) (S : List ℤ) (hl : S.length = 2 ^ d)
    (hc : Canon M.Q S) (y : Fin (2 ^ d) → ZMod M.Q)
    (hS : ∀ p, rz M.Q S p = if p < 2 ^ d then evS (M.root : ZMod M.Q) d y p else 0) :
    (nttToInt M S).length = 2 ^ d ∧ Canon M.Q (nttToInt M S) ∧ rz M.Q (nttToInt M S) = ext y := by
  have := prime_fact M hM
  obtain ⟨l, c, r⟩ := nttToInt_spec M hM d hd1 hd S hl hc
  refine ⟨l, c, funext fun p => ?_⟩
  have hS' : rz M.Q S = fwdIter M.Q (M.root : ZMod M.Q) (2 ^ d) d (ext y) := by
    funext q; rw [hS q, fwdIter_ext _ _ (root_pow M hM) d hd]
  rw [r p, hS', invIter_fwdIter _ _ (root_pow M hM) d hd d le_rfl (ext y)
    (fun q hq => by unfold ext; rw [dif_neg (by omega)])]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (two_ne M hM), one_pow, one_mul]

/-- Centered output of canonical words with residues `ext y`. -/
theorem signed_of (n : ℕ) (I : List ℤ) (hl : I.length = n) (hc : Canon M.Q I)
    (y : Fin n → ZMod M.Q) (hI : rz M.Q I = ext y) :
    intToSigned M I = List.ofFn (fun k => cent M.Q (y k).val) := by
  rw [intToSigned_spec M hM I hc]
  apply List.ext_getElem (by simp [hl])
  intro k h1 h2
  have hk : k < n := by simpa [hl] using h1
  have hkI : k < I.length := by omega
  simp only [List.getElem_map, List.getElem_ofFn]
  apply cent_congr
  have := congrFun hI k
  unfold rz ext at this
  rw [dif_pos hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkI, Option.getD_some] at this
  have h' : ((I[k] : ℤ) : ZMod M.Q) = (((y ⟨k, hk⟩).val : ℤ) : ZMod M.Q) := by
    have hnz : NeZero M.Q := ⟨by have := (modQ_or M hM).1; omega⟩
    rw [this]; simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact (ZMod.intCast_eq_intCast_iff' _ _ _).1 h'

end Pipe

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Math.Gram (fwdZ invZ rep fwdIter invIter twExp fwdIter_rep fwdIter_invIter
  rep_top psi_2048 fwdZ_smul invZ_of_ge slot_root_neg slotExp)
open FalconQ64.Spec.KeyDomain (bitRev negMul)

/-- `reconstructWords` (the word-level modular reconstruction) is the paper's reconstruction,
for `n = 2^d`. -/
theorem recon_words_paper (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 10)
    (f F : Fin (2 ^ d) → ℤ) (hf : ∀ k, |f k| < 18433) (hF : ∀ k, |F k| < 18433)
    (h : Fin (2 ^ d) → ZMod 12289) (hpub : Fin (2 ^ d) → ℕ) (hcan : ∀ i, hpub i < 12289)
    (hh : ∀ i, (hpub i : ZMod 12289) = evS (modQ.root : ZMod modQ.Q) d h i)
    (c : Fin (2 ^ d) → ℤ) (hc : ∀ k, 0 ≤ c k ∧ c k < 12289)
    (a0 a1 z0 z1 : Fin (2 ^ d) → ℤ)
    (ha0 : ∀ k, |a0 k| < 18433) (ha1 : ∀ k, |a1 k| < 18433)
    (hz0 : ∀ k, |z0 k| < 18433) (hz1 : ∀ k, |z1 k| < 18433) :
    reconstructWords ((List.ofFn hpub).map Storage.hStored) (keyWordsP (List.ofFn f))
        (keyWordsP (List.ofFn F)) (targetWords (List.ofFn c)) (List.ofFn a1) (List.ofFn a0)
        (List.ofFn z0) (List.ofFn z1) =
      (List.ofFn (reconstructPaper f F h c a0 a1 z0 z1).1,
        List.ofFn (reconstructPaper f F h c a0 a1 z0 z1).2) := by
  have hP : modP = modQ ∨ modP = modP := Or.inr rfl
  have hQ : modQ = modQ ∨ modQ = modP := Or.inl rfl
  have i16 : ∀ (g : Fin (2 ^ d) → ℤ), (∀ k, |g k| < 18433) →
      ∀ x ∈ List.ofFn g, |x| < 18433 := by
    intro g hg x hx
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact hg k
  have lof : ∀ (g : Fin (2 ^ d) → ℤ), (List.ofFn g).length = 2 ^ d := fun g => List.length_ofFn
  -- the reduced difference of a block
  have rd : ∀ (z a key : Fin (2 ^ d) → ℤ), (∀ k, |z k| < 18433) →
      (∀ k, |a k| < 18433) → (∀ k, |key k| < 18433) →
      (reducedDifference (List.ofFn z) (List.ofFn a) (keyWordsP (List.ofFn key))).length = 2 ^ d ∧
      Canon modP.Q (reducedDifference (List.ofFn z) (List.ofFn a) (keyWordsP (List.ofFn key))) ∧
      ∀ p, rz modP.Q (reducedDifference (List.ofFn z) (List.ofFn a) (keyWordsP (List.ofFn key))) p =
        if p < 2 ^ d then evS (modP.root : ZMod modP.Q) d
          (negMul (fun k => ((z k - 3 * a k : ℤ) : ZMod 18433)) (castMod 18433 key)) p else 0 := by
    intro z a key hz ha hkey
    obtain ⟨lz, cz, rz'⟩ := signedToIntP_spec (List.ofFn z) (i16 z hz)
    obtain ⟨la, ca, ra⟩ := signedToIntP_spec (List.ofFn a) (i16 a ha)
    obtain ⟨lc, cc, rc⟩ := mulconst3_spec modP hP _ ca
    obtain ⟨ld, cd, rd'⟩ := subPoly_spec modP hP _ _ (2 ^ d) (by rw [lz, lof]) (by rw [lc, la, lof]) cz cc
    have hD : rz modP.Q (subPoly modP (signedToIntP (List.ofFn z))
        (mulconst modP (signedToIntP (List.ofFn a)) 3)) =
          ext (fun k => ((z k - 3 * a k : ℤ) : ZMod 18433)) := by
      funext p
      rw [rd', rz', rc, ra]
      unfold ext
      by_cases hp : p < 2 ^ d
      · rw [dif_pos hp, getD_ofFn' _ _ hp, getD_ofFn' _ _ hp]; push_cast; ring
      · rw [dif_neg hp, getD_of_ge'' _ _ _ (by rw [lof]; omega),
          getD_of_ge'' _ _ _ (by rw [lof]; omega)]; simp
    obtain ⟨ln, cn, rn⟩ := fwd_of modP hP d hd _ ld cd _ hD
    obtain ⟨lk0, ck0, rk0⟩ := signedToInt_spec modP hP (List.ofFn key) (by
      intro x hx; obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact hkey k)
    obtain ⟨lk, ck, rk⟩ := fwd_of modP hP d hd _ (by rw [lk0, lof]) ck0 (castMod 18433 key) (by
      funext p; rw [rk0 p]; exact congrFun (rz_ofFn modP.Q key) p)
    obtain ⟨lm, cm, rm⟩ := mulNtt_spec modP hP _ _ (2 ^ d) ln lk cn ck
    refine ⟨lm, cm, fun p => ?_⟩
    unfold reducedDifference keyWordsP
    rw [rm, rn, rk]
    split_ifs with hp
    · exact (evS_negMul _ _ (root_pow modP hP) d hd _ _ p).symm
    · ring
  obtain ⟨l0, c0, r0⟩ := rd z0 a0 f hz0 ha0 hf
  obtain ⟨l1, c1, r1⟩ := rd z1 a1 F hz1 ha1 hF
  set u0 : Fin (2 ^ d) → ZMod 18433 := fun k => ((z0 k - 3 * a0 k : ℤ) : ZMod 18433) with hu0
  set u1 : Fin (2 ^ d) → ZMod 18433 := fun k => ((z1 k - 3 * a1 k : ℤ) : ZMod 18433) with hu1
  set v := negMul u0 (castMod 18433 f) + negMul u1 (castMod 18433 F) with hv
  obtain ⟨lS, cS, rS⟩ := addPoly_spec modP hP _ _ (2 ^ d) l1 l0 c1 c0
  have hSv : ∀ p, rz modP.Q (addPoly modP
      (reducedDifference (List.ofFn z1) (List.ofFn a1) (keyWordsP (List.ofFn F)))
      (reducedDifference (List.ofFn z0) (List.ofFn a0) (keyWordsP (List.ofFn f)))) p =
        if p < 2 ^ d then evS (modP.root : ZMod modP.Q) d v p else 0 := by
    intro p
    rw [rS, r0, r1]
    split_ifs with hp
    · rw [hv, evS_add]; ring
    · ring
  obtain ⟨lI, cI, rI⟩ := inv_of modP hP d hd1 hd _ lS cS v hSv
  have hs1 := signed_of modP hP (2 ^ d) _ lI cI v rI
  set s1 : Fin (2 ^ d) → ℤ := fun k => cent 18433 (v k).val with hs1def
  -- mod q
  have hs1b : ∀ k, |s1 k| < 12289 := by
    intro k
    have h1 : (v k).val < 18433 := ZMod.val_lt _
    simp only [hs1def, cent]
    split_ifs <;> rw [abs_lt] <;> constructor <;> omega
  obtain ⟨lW, cW, rW⟩ := signedToInt_spec modQ hQ (List.ofFn s1) (by
    intro x hx; obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact hs1b k)
  obtain ⟨lN, cN, rN⟩ := fwd_of modQ hQ d hd _ (by rw [lW, lof]) cW (castMod 12289 s1) (by
    funext p; rw [rW p]; exact congrFun (rz_ofFn modQ.Q s1) p)
  -- the public words
  set H := ((List.ofFn hpub).map Storage.hStored).map store with hH
  have lH : H.length = 2 ^ d := by simp [hH]
  have gH : ∀ k (hk : k < 2 ^ d), H.getD k 0 = (Storage.hStored (hpub ⟨k, hk⟩) : ℤ) := by
    intro k hk
    rw [hH, getD_map' _ _ _ _ 0 (by simpa using hk), getD_map' _ _ _ _ 0 (by simpa using hk)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk, Option.getD_some]
    · have : Storage.hStored (hpub ⟨k, hk⟩) ≤ 12289 := by
        unfold Storage.hStored Storage.keyQ; split_ifs <;> have := hcan ⟨k, hk⟩ <;> omega
      exact store_canon modQ hQ _ this
  have cH : Canon modQ.Q H := (mem_iff_getD _ _).2 (fun k hk => by
    rw [lH] at hk; rw [gH k hk]
    unfold Storage.hStored Storage.keyQ; split_ifs <;> have := hcan ⟨k, hk⟩ <;> constructor <;> push_cast <;> omega)
  have rH : ∀ p, rz modQ.Q H p = if p < 2 ^ d then evS (modQ.root : ZMod modQ.Q) d h p else 0 := by
    intro p
    split_ifs with hp
    · unfold rz; rw [gH p hp, ← hh ⟨p, hp⟩]
      unfold Storage.hStored Storage.keyQ; split_ifs with h0
      · rw [h0]; simp only [Nat.cast_ofNat, Nat.cast_zero]; decide
      · simp
    · exact rz_of_ge _ _ _ (by omega)
  obtain ⟨lM, cM, rM⟩ := mulNtt_spec modQ hQ _ _ (2 ^ d) lN lH cN cH
  -- the target
  have hcE : ∀ x ∈ List.ofFn c, 0 ≤ x ∧ x < 12289 := by
    intro x hx; obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact hc k
  obtain ⟨lE, cE, rE⟩ := map_canon modQ hQ (extWord modQ) (List.ofFn c) _ hcE (fun x => (x : ZMod modQ.Q))
    (fun x hx => by
      rw [extWord_eq modQ (by norm_num) (by norm_num) x hx.1 hx.2]
      split_ifs with h0
      · subst h0; refine ⟨by norm_num, le_rfl, ?_⟩; simp only [Int.cast_ofNat, Int.cast_zero]; decide
      · exact ⟨by omega, by show x ≤ 12289; omega, rfl⟩)
  change (extToInt modQ (List.ofFn c)).length = (List.ofFn c).length at lE
  change Canon modQ.Q (extToInt modQ (List.ofFn c)) at cE
  change ∀ p, p < (List.ofFn c).length → rz modQ.Q (extToInt modQ (List.ofFn c)) p = _ at rE
  obtain ⟨lT, cT, rT⟩ := fwd_of modQ hQ d hd (extToInt modQ (List.ofFn c)) (by rw [lE, lof]) cE
    (castMod 12289 c) (by
      funext p
      by_cases hp : p < 2 ^ d
      · rw [rE p (by rw [lof]; exact hp)]; exact congrFun (rz_ofFn modQ.Q c) p
      · rw [rz_of_ge _ _ _ (by rw [lE, lof]; omega)]; unfold ext; rw [dif_neg hp])
  obtain ⟨lD, cD, rD⟩ := subPoly_spec modQ hQ _ _ (2 ^ d) lM lT cM cT
  set w := negMul (castMod 12289 s1) h - castMod 12289 c with hw
  have hDw : ∀ p, rz modQ.Q (subPoly modQ (mulNtt modQ (intToNtt modQ (signedToInt modQ (List.ofFn s1))) H)
      (intToNtt modQ (extToInt modQ (List.ofFn c)))) p =
        if p < 2 ^ d then evS (modQ.root : ZMod modQ.Q) d w p else 0 := by
    intro p
    rw [rD, rM, rN, rH, rT]
    split_ifs with hp
    · rw [hw, evS_sub, evS_negMul _ _ (root_pow modQ hQ) d hd]
    · ring
  obtain ⟨lJ, cJ, rJ⟩ := inv_of modQ hQ d hd1 hd _ lD cD w hDw
  have hs0 := signed_of modQ hQ (2 ^ d) _ lJ cJ w rJ
  unfold reconstructWords
  simp only []
  rw [hs1]
  unfold reconstructPaper
  simp only []
  rw [← hs0]
  rfl

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Spec.KeyDomain (negMul qConst)

/-! ### `ℤ[X]/(X^n+1)` over any commutative ring: the negacyclic extension -/

section Ring
variable {R : Type*} [CommRing R] {n : ℕ}

/-- `b̂(m) = (−1)^⌊m/n⌋ b_(m mod n)`. -/
def ex (hn : 0 < n) (b : Fin n → R) (m : ℤ) : R :=
  (-1) ^ (m / n).natAbs * b ⟨(m % n).toNat, by
    have h1 := Int.emod_nonneg m (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos m (by exact_mod_cast hn : (0 : ℤ) < n)
    omega⟩

theorem neg_one_pow_natAbs_succ (q : ℤ) : ((-1 : R) ^ (q + 1).natAbs) = -(-1) ^ q.natAbs := by
  rcases le_or_gt 0 q with h | h
  · rw [show (q + 1).natAbs = q.natAbs + 1 by omega, pow_succ]; ring
  · rw [show q.natAbs = (q + 1).natAbs + 1 by omega, pow_succ]; ring

theorem ex_add_n (hn : 0 < n) (b : Fin n → R) (m : ℤ) : ex hn b (m + n) = -ex hn b m := by
  unfold ex
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : (m + n) / n = m / n + 1 := by rw [Int.add_ediv_of_dvd_right ⟨1, by ring⟩, Int.ediv_self hn']
  have e2 : (m + n) % n = m % n := Int.add_emod_right _ _
  simp only [e1, e2, neg_one_pow_natAbs_succ]; ring

theorem ex_sub_n (hn : 0 < n) (b : Fin n → R) (m : ℤ) : ex hn b (m - n) = -ex hn b m := by
  have := ex_add_n hn b (m - n); rw [sub_add_cancel] at this; rw [this]; ring

theorem ex_of_lt (hn : 0 < n) (b : Fin n → R) (m : ℕ) (hm : m < n) : ex hn b m = b ⟨m, hm⟩ := by
  unfold ex
  have e1 : (m : ℤ) / n = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hm)
  have e2 : (m : ℤ) % n = m := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hm)
  simp only [e1, e2, Int.natAbs_zero, pow_zero, one_mul, Int.toNat_natCast]

theorem ex_add_mul (hn : 0 < n) (b : Fin n → R) (m : ℤ) :
    ∀ q : ℕ, ex hn b (m + q * n) = (-1) ^ q * ex hn b m ∧ ex hn b (m - q * n) = (-1) ^ q * ex hn b m := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    push_cast
    constructor
    · rw [show m + (q + 1) * (n : ℤ) = (m + q * n) + n by ring, ex_add_n, ih.1]; ring
    · rw [show m - (q + 1) * (n : ℤ) = (m - q * n) - n by ring, ex_sub_n, ih.2]; ring

/-- Product formula with the extension of the second factor. -/
theorem negMul_eq_ex (hn : 0 < n) (a b : Fin n → R) (k : Fin n) :
    negMul a b k = ∑ i : Fin n, a i * ex hn b ((k : ℤ) - i) := by
  unfold negMul
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hk := k.isLt; have hi := i.isLt
  by_cases hik : i.val ≤ k.val
  · rw [Finset.sum_eq_single ⟨k.val - i.val, by omega⟩]
    · rw [if_pos (by simp; omega), show ((k : ℤ) - i) = ((k.val - i.val : ℕ) : ℤ) by push_cast [hik]; ring,
        ex_of_lt hn b _ (by omega)]
    · intro j _ hj
      have hj' : j.val ≠ k.val - i.val := fun e => hj (Fin.ext e)
      have := j.isLt
      rw [if_neg (by omega), if_neg (by omega)]
    · simp
  · rw [Finset.sum_eq_single ⟨k.val + n - i.val, by omega⟩]
    · rw [if_neg (by simp; omega), if_pos (by simp; omega)]
      have e : ((k : ℤ) - i) = ((k.val + n - i.val : ℕ) : ℤ) - n := by push_cast [show i.val ≤ k.val + n by omega]; ring
      rw [e, ex_sub_n, ex_of_lt hn b _ (by omega)]; ring
    · intro j _ hj
      have hj' : j.val ≠ k.val + n - i.val := fun e => hj (Fin.ext e)
      have := j.isLt
      rw [if_neg (by omega), if_neg (by omega)]
    · simp

theorem ex_negMul (hn : 0 < n) (a b : Fin n → R) (m : ℤ) :
    ex hn (negMul a b) m = ∑ i : Fin n, a i * ex hn b (m - i) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨r, hr0, hrn, q, rfl⟩ : ∃ r : ℕ, 0 ≤ (r : ℤ) ∧ r < n ∧ ∃ q : ℤ, m = r + q * n := by
    refine ⟨(m % n).toNat, by omega, ?_, m / n, ?_⟩
    · have := Int.emod_lt_of_pos m hn'; have := Int.emod_nonneg m hn'.ne'; omega
    · have := Int.emod_add_mul_ediv m n; have := Int.emod_nonneg m hn'.ne'
      rw [Int.toNat_of_nonneg this]; linarith
  have base : ex hn (negMul a b) r = ∑ i : Fin n, a i * ex hn b ((r : ℤ) - i) := by
    rw [ex_of_lt hn _ r hrn, negMul_eq_ex hn a b ⟨r, hrn⟩]
  rcases le_or_gt 0 q with hq | hq
  · obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' := ⟨q.toNat, by omega⟩
    rw [(ex_add_mul hn _ _ q').1, base, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show (r : ℤ) + q' * n - i = (r - i) + q' * n by ring, (ex_add_mul hn _ _ q').1]; ring
  · obtain ⟨q', hq'⟩ : ∃ q' : ℕ, q = -(q' : ℤ) := ⟨(-q).toNat, by omega⟩
    subst hq'
    rw [show (r : ℤ) + -(q' : ℤ) * n = r - q' * n by ring, (ex_add_mul hn _ _ q').2, base, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show (r : ℤ) - q' * n - i = (r - i) - q' * n by ring, (ex_add_mul hn _ _ q').2]; ring

/-- Sums of `n`-periodic functions over any `n` consecutive integers agree. -/
theorem sum_periodic (hn : 0 < n) (h : ℤ → R) (hp : ∀ m, h (m + n) = h m) (s : ℤ) :
    ∑ l : Fin n, h (l + s) = ∑ l : Fin n, h l := by
  have key : ∀ t : ℤ, ∑ l : Fin n, h (l + (t + 1)) = ∑ l : Fin n, h (l + t) := by
    intro t
    rw [Fin.sum_univ_eq_sum_range (fun l => h (l + (t + 1))), Fin.sum_univ_eq_sum_range (fun l => h (l + t))]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have e : h ((n' : ℕ) + (t + 1)) = h ((0 : ℕ) + t) := by
      rw [← hp ((0 : ℕ) + t)]; push_cast; ring_nf
    rw [e]
    congr 1
    refine Finset.sum_congr rfl (fun l _ => ?_); push_cast; ring_nf
  have up : ∀ t : ℕ, ∑ l : Fin n, h (l + (t : ℤ)) = ∑ l : Fin n, h l := by
    intro t; induction t with
    | zero => simp
    | succ t ih => push_cast; rw [key, ih]
  have hp' : ∀ m (k : ℕ), h (m + k * n) = h m := by
    intro m k; induction k with
    | zero => simp
    | succ k ih => push_cast; rw [show m + ((k : ℤ) + 1) * n = (m + k * n) + n by ring, hp, ih]
  have hpz : ∀ m (k : ℤ), h (m + k * n) = h m := by
    intro m k
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' := ⟨k.toNat, by omega⟩
      exact hp' m k'
    · obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = -(k' : ℤ) := ⟨(-k).toNat, by omega⟩
      subst hk'
      rw [← hp' (m + -(k' : ℤ) * n) k']; congr 1; ring
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have e : ∀ l : Fin n, h (l + s) = h (l + ((s % n).toNat : ℤ)) := by
    intro l
    rw [Int.toNat_of_nonneg (Int.emod_nonneg s hn'.ne'), ← hpz (l + s % n) (s / n)]
    congr 1; have := Int.emod_add_mul_ediv s n; linarith
  rw [Finset.sum_congr rfl (fun l _ => e l), up]

end Ring

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Spec.KeyDomain (negMul qConst)

section Laws
variable {R : Type*} [CommRing R] {n : ℕ}

theorem negMul_comm' (a b : Fin n → R) : negMul a b = negMul b a := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; funext k; exact k.elim0
  funext k
  rw [negMul_eq_ex hn, negMul_eq_ex hn]
  set h : ℤ → R := fun m => ex hn a m * ex hn b (k - m) with hh
  have hp : ∀ m, h (m + n) = h m := by
    intro m; simp only [hh]
    rw [ex_add_n, show (k : ℤ) - (m + n) = (k - m) - n by ring, ex_sub_n]; ring
  have e1 : ∑ i : Fin n, a i * ex hn b ((k : ℤ) - i) = ∑ i : Fin n, h i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hh]; rw [ex_of_lt hn a i i.isLt]
  have e2 : ∑ j : Fin n, b j * ex hn a ((k : ℤ) - j) = ∑ j : Fin n, h ((j : ℤ) + ((k : ℤ) - (n - 1))) := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hh, Fin.revPerm_apply]
    have hj := j.isLt
    have e3 : (k : ℤ) - ((j : ℤ) + ((k : ℤ) - (n - 1))) = ((j.rev : ℕ) : ℤ) := by
      rw [Fin.val_rev]; push_cast [show j.val + 1 ≤ n by omega]; ring
    have e4 : (k : ℤ) - ((j.rev : ℕ) : ℤ) = (j : ℤ) + ((k : ℤ) - (n - 1)) := by
      rw [Fin.val_rev]; push_cast [show j.val + 1 ≤ n by omega]; ring
    rw [e3, e4, ex_of_lt hn b _ j.rev.isLt, mul_comm]
  rw [e1, e2, sum_periodic hn h hp]

theorem negMul_assoc' (a b c : Fin n → R) : negMul (negMul a b) c = negMul a (negMul b c) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; funext k; exact k.elim0
  funext k
  rw [negMul_eq_ex hn, negMul_eq_ex hn a]
  have lhs : ∑ l : Fin n, negMul a b l * ex hn c ((k : ℤ) - l) =
      ∑ i : Fin n, a i * ∑ l : Fin n, ex hn b ((l : ℤ) - i) * ex hn c ((k : ℤ) - l) := by
    have : ∀ l : Fin n, negMul a b l = ∑ i : Fin n, a i * ex hn b ((l : ℤ) - i) := fun l => by
      rw [← ex_negMul hn a b l, ex_of_lt hn _ l l.isLt]
    simp only [this, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by ring))
  rw [lhs]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  rw [ex_negMul hn b c]
  set g : ℤ → R := fun l => ex hn b (l - i) * ex hn c (k - l) with hg
  have hp : ∀ m, g (m + n) = g m := by
    intro m; simp only [hg]
    rw [show m + (n : ℤ) - i = (m - i) + n by ring, ex_add_n,
      show (k : ℤ) - (m + n) = (k - m) - n by ring, ex_sub_n]; ring
  have e1 := sum_periodic hn g hp i
  simp only [hg] at e1 ⊢
  rw [← e1]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show (j : ℤ) + i - i = j by ring, ex_of_lt hn b j j.isLt,
    show (k : ℤ) - (j + i) = k - i - j by ring]

theorem negMul_add_left (a b c : Fin n → R) : negMul (a + b) c = negMul a c + negMul b c := by
  funext k; simp only [negMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  split_ifs <;> ring

theorem negMul_add_right (a b c : Fin n → R) : negMul a (b + c) = negMul a b + negMul a c := by
  rw [negMul_comm', negMul_add_left, negMul_comm' b, negMul_comm' c]

theorem negMul_zero_left (c : Fin n → R) : negMul 0 c = 0 := by
  funext k; simp [negMul]

def one' (n : ℕ) : Fin n → R := fun k => if k.val = 0 then 1 else 0

theorem negMul_one' (a : Fin n → R) : negMul a (one' n) = a := by
  funext k
  unfold negMul one'
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single ⟨0, by have := k.isLt; omega⟩]
    · simp
    · intro j _ hj
      have : j.val ≠ 0 := fun e => hj (Fin.ext e)
      simp [this]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hi' : i.val ≠ k.val := fun e => hi (Fin.ext e)
    have := i.isLt; have := j.isLt; have := k.isLt
    split_ifs <;> first | (exfalso; omega) | simp_all
  · simp

theorem negMul_map {S : Type*} [CommRing S] (φ : R →+* S) (a b : Fin n → R) :
    (fun k => φ (negMul a b k)) = negMul (fun k => φ (a k)) (fun k => φ (b k)) := by
  funext k
  simp only [negMul, map_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  split_ifs <;> simp

end Laws

/-! ### `R[X]/(X^n+1)` as a commutative ring -/

/-- Coefficient vectors with the negacyclic product. -/
def NR (R : Type*) (n : ℕ) := Fin n → R

instance (R : Type*) [CommRing R] (n : ℕ) : CommRing (NR R n) :=
  { (inferInstance : AddCommGroup (Fin n → R)) with
    mul := fun a b => negMul a b
    one := one' n
    mul_assoc := negMul_assoc'
    one_mul := fun a => (negMul_comm' (R := R) (one' n) a).trans (negMul_one' a)
    mul_one := negMul_one'
    left_distrib := negMul_add_right
    right_distrib := negMul_add_left
    zero_mul := negMul_zero_left
    mul_zero := fun a => (negMul_comm' (R := R) a 0).trans (negMul_zero_left a)
    mul_comm := negMul_comm' }

theorem NR_mul {R : Type*} [CommRing R] {n : ℕ} (a b : NR R n) : a * b = negMul a b := rfl
theorem NR_add {R : Type*} [CommRing R] {n : ℕ} (a b : NR R n) (k : Fin n) : (a + b) k = a k + b k := rfl
theorem NR_sub {R : Type*} [CommRing R] {n : ℕ} (a b : NR R n) (k : Fin n) : (a - b) k = a k - b k := rfl
theorem NR_neg {R : Type*} [CommRing R] {n : ℕ} (a : NR R n) (k : Fin n) : (-a) k = -a k := rfl

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Math.Gram (fwdZ invZ rep fwdIter invIter twExp fwdIter_rep fwdIter_invIter
  rep_top psi_2048 fwdZ_smul invZ_of_ge slot_root_neg slotExp)
open FalconQ64.Spec.KeyDomain (bitRev negMul qConst nttSlot Matching castQ)

/-! ### Casting integer polynomials into `R[X]/(X^n+1)` -/

def cM (p : ℕ) {n : ℕ} (x : Fin n → ℤ) : NR (ZMod p) n := fun k => (x k : ZMod p)

theorem cM_mul (p : ℕ) {n : ℕ} (x y : Fin n → ℤ) : cM p (negMul x y) = cM p x * cM p y := by
  rw [NR_mul]; unfold cM
  exact negMul_map (Int.castRingHom (ZMod p)) x y

theorem cM_add (p : ℕ) {n : ℕ} (x y : Fin n → ℤ) : cM p (x + y) = cM p x + cM p y := by
  funext k; simp [cM, NR_add]

theorem cM_sub (p : ℕ) {n : ℕ} (x y : Fin n → ℤ) : cM p (x - y) = cM p x - cM p y := by
  funext k; simp [cM, NR_sub]

theorem cM_neg (p : ℕ) {n : ℕ} (x : Fin n → ℤ) : cM p (-x) = -cM p x := by
  funext k; simp [cM, NR_neg]

theorem cM_qConst (n : ℕ) : cM 12289 (qConst n) = 0 := by
  funext k
  show ((qConst n k : ℤ) : ZMod 12289) = 0
  unfold KeyDomain.qConst KeyDomain.q
  split_ifs
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by norm_num)
  · simp

theorem cM_eq_zero_iff (p : ℕ) {n : ℕ} (x : Fin n → ℤ) : cM p x = 0 ↔ ∀ k, (p : ℤ) ∣ x k := by
  constructor
  · intro h k; have := congrFun h k
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  · intro h; funext k; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h k)

/-- `negMul a qConst = q • a`. -/
theorem negMul_qConst {n : ℕ} (a : Fin n → ℤ) : negMul a (qConst n) = fun k => 12289 * a k := by
  have hq : qConst n = fun k : Fin n => (12289 : ℤ) * one' n k := by
    funext k; simp [KeyDomain.qConst, one', KeyDomain.q]
  rw [hq]
  funext k
  have := congrFun (negMul_one' (R := ℤ) a) k
  unfold negMul at this ⊢
  rw [← this, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> ring

/-! ### Exact divisions -/

theorem exact_div_core (n : ℕ) (f g F G : Fin n → ℤ)
    (hntru : negMul f G - negMul g F = qConst n)
    (c a0 a1 : Fin n → ℤ) (ha0 : ∀ k, a0 k ≡ -negMul c F k [ZMOD 12289])
    (ha1 : ∀ k, a1 k ≡ negMul c f k [ZMOD 12289]) :
    (∀ k, (12289 : ℤ) ∣ (negMul a0 g + negMul a1 G) k) ∧
    (∀ k, (12289 : ℤ) ∣ (negMul a0 f + negMul a1 F) k) := by
  have e0 : cM 12289 a0 = -(cM 12289 c * cM 12289 F) := by
    rw [← cM_mul, ← cM_neg]; funext k; exact (ZMod.intCast_eq_intCast_iff' _ _ _).2 (ha0 k)
  have e1 : cM 12289 a1 = cM 12289 c * cM 12289 f := by
    rw [← cM_mul]; funext k; exact (ZMod.intCast_eq_intCast_iff' _ _ _).2 (ha1 k)
  have hN : cM 12289 f * cM 12289 G - cM 12289 g * cM 12289 F = 0 := by
    rw [← cM_mul, ← cM_mul, ← cM_sub, hntru, cM_qConst]
  have hB : cM 12289 (negMul a0 g + negMul a1 G) = 0 := by
    rw [cM_add, cM_mul, cM_mul, e0, e1]
    linear_combination (cM 12289 c) * hN
  have hA : cM 12289 (negMul a0 f + negMul a1 F) = 0 := by
    rw [cM_add, cM_mul, cM_mul, e0, e1]
    ring
  exact ⟨fun k => by simpa using (cM_eq_zero_iff 12289 _).1 hB k,
    fun k => by simpa using (cM_eq_zero_iff 12289 _).1 hA k⟩

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Math.Gram (fwdZ invZ rep fwdIter invIter twExp fwdIter_rep fwdIter_invIter
  rep_top psi_2048 fwdZ_smul invZ_of_ge invIter_of_ge slot_root_neg slotExp)
open FalconQ64.Spec.KeyDomain (bitRev negMul qConst nttSlot Matching castQ)

theorem fwdIter_smul (P : ℕ) (ψ : ZMod P) (n : ℕ) (c : ZMod P) :
    ∀ k (v : ℕ → ZMod P), fwdIter P ψ n k (fun q => c * v q) = fun q => c * fwdIter P ψ n k v q := by
  intro k
  induction k with
  | zero => intro v; rfl
  | succ k ih =>
    intro v; simp only [fwdIter]; rw [ih v]; funext q; exact fwdZ_smul P ψ n k c _ q

section Slots
variable (M : Modulus) (hM : M = modQ ∨ M = modP)
include hM

/-- Slot evaluation is injective. -/
theorem evS_inj (d : ℕ) (hd : d ≤ 10) (a b : Fin (2 ^ d) → ZMod M.Q)
    (h : ∀ p < 2 ^ d, evS (M.root : ZMod M.Q) d a p = evS (M.root : ZMod M.Q) d b p) : a = b := by
  have := prime_fact M hM
  have hF : fwdIter M.Q (M.root : ZMod M.Q) (2 ^ d) d (ext a) =
      fwdIter M.Q (M.root : ZMod M.Q) (2 ^ d) d (ext b) := by
    funext p
    rw [fwdIter_ext _ _ (root_pow M hM) d hd, fwdIter_ext _ _ (root_pow M hM) d hd]
    split_ifs with hp
    · exact h p hp
    · rfl
  have hI := congrArg (invIter M.Q (M.root : ZMod M.Q) (2 ^ d) d) hF
  rw [invIter_fwdIter _ _ (root_pow M hM) d hd d le_rfl _ (fun q hq => by unfold ext; rw [dif_neg (by omega)]),
    invIter_fwdIter _ _ (root_pow M hM) d hd d le_rfl _ (fun q hq => by unfold ext; rw [dif_neg (by omega)])] at hI
  funext k
  have := congrFun hI k
  unfold ext at this
  rw [dif_pos k.isLt, dif_pos k.isLt] at this
  exact mul_left_cancel₀ (pow_ne_zero _ (two_ne M hM)) this

/-- Every slot vector is the transform of a polynomial. -/
theorem evS_surj (d : ℕ) (hd : d ≤ 10) (y : Fin (2 ^ d) → ZMod M.Q) :
    ∃ h : Fin (2 ^ d) → ZMod M.Q, ∀ p : Fin (2 ^ d), evS (M.root : ZMod M.Q) d h p = y p := by
  have := prime_fact M hM
  set v : ℕ → ZMod M.Q := ext y with hv
  have hvs : ∀ q, 2 ^ d ≤ q → v q = 0 := fun q hq => by rw [hv]; unfold ext; rw [dif_neg (by omega)]
  set u : ℕ → ZMod M.Q := fun q => (2 : ZMod M.Q)⁻¹ ^ d * invIter M.Q (M.root : ZMod M.Q) (2 ^ d) d v q
  refine ⟨fun k => u k, fun p => ?_⟩
  have hext : ext (fun k : Fin (2 ^ d) => u k) = u := by
    funext q; unfold ext
    split_ifs with hq
    · rfl
    · simp only [u]; rw [invIter_of_ge _ _ _ d v hvs q (by omega)]; ring
  have := fwdIter_ext _ _ (root_pow M hM) d hd (fun k : Fin (2 ^ d) => u k) p
  rw [if_pos p.isLt, hext] at this
  rw [← this]
  simp only [u]
  rw [fwdIter_smul, fwdIter_invIter _ _ (root_pow M hM) d hd d le_rfl v hvs]
  rw [hv]; unfold ext
  simp only [dif_pos p.isLt, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (two_ne M hM), one_pow, one_mul]

end Slots

theorem nttSlot_eq_evS (d : ℕ) (hd : d ≤ 10) (a : Fin (2 ^ d) → ZMod 12289) (i : Fin (2 ^ d)) :
    nttSlot (2 ^ d) a i = evS (modQ.root : ZMod modQ.Q) d a i := by
  unfold nttSlot evS KeyDomain.psi KeyDomain.logn
  rw [Nat.log2_two_pow]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 1
  rw [← pow_mul, ← pow_mul]
  have h1 : 1024 / 2 ^ d = 2 ^ (10 - d) := by
    rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.pow_div hd (by norm_num)]
  unfold slotExp
  rw [h1]
  push_cast
  congr 1; ring

theorem cent_small (p : ℕ) (hp : p % 2 = 1) (x : ℤ) (hx : 2 * |x| < p) : cent p x = x := by
  obtain ⟨hx1, hx2⟩ := abs_lt.mp (show |x| < p by linarith [abs_nonneg x])
  unfold cent
  rcases le_or_gt 0 x with h0 | h0
  · rw [Int.emod_eq_of_lt h0 (by linarith)]
    rw [if_pos]; rw [abs_of_nonneg h0] at hx; omega
  · have e : x % p = x + p := by
      rw [← Int.add_emod_right x p]
      exact Int.emod_eq_of_lt (by linarith) (by linarith)
    rw [e, if_neg]; · ring
    rw [abs_of_neg h0] at hx; omega

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Math.Gram (fwdZ invZ rep fwdIter invIter twExp slotExp)
open FalconQ64.Spec.KeyDomain (bitRev negMul qConst nttSlot Matching castQ)

theorem cent_cast (p : ℕ) (x : ℤ) : ((cent p x : ℤ) : ZMod p) = (x : ZMod p) := by
  unfold cent
  split_ifs
  · exact (ZMod.intCast_eq_intCast_iff' _ _ _).2 (Int.emod_emod_of_dvd _ (dvd_refl _))
  · rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero]
    exact (ZMod.intCast_eq_intCast_iff' _ _ _).2 (Int.emod_emod_of_dvd _ (dvd_refl _))

theorem negMul_smul_left {n : ℕ} (c : ℤ) (x y : Fin n → ℤ) :
    negMul (fun k => c * x k) y = fun k => c * negMul x y k := by
  funext k; simp only [negMul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  split_ifs <;> ring

/-- `reconstructPaper = reconstructInteger` on the good event, `n = 2^d`. -/
theorem recon_match (d : ℕ) (hd : d ≤ 10) (f g F G : Fin (2 ^ d) → ℤ) (hpub : Fin (2 ^ d) → ℕ)
    (hntru : negMul f G - negMul g F = qConst (2 ^ d)) (hmatch : Matching (2 ^ d) f g hpub)
    (c a0 a1 z0 z1 : Fin (2 ^ d) → ℤ)
    (ha0 : ∀ k, a0 k = cent 12289 (-negMul c F k)) (ha1 : ∀ k, a1 k = cent 12289 (negMul c f k))
    (hX : ∀ k, 2 * |(signaturePoint f g F G a0 a1 z0 z1).1 k| < 12289 ∧
      2 * |(signaturePoint f g F G a0 a1 z0 z1).2 k| < 12289)
    (h : Fin (2 ^ d) → ZMod 12289) (hh : ∀ i, (hpub i : ZMod 12289) = nttSlot (2 ^ d) h i) :
    reconstructPaper f F h c a0 a1 z0 z1 = reconstructInteger f g F G a0 a1 z0 z1 := by
  have hQ : modQ = modQ ∨ modQ = modP := Or.inl rfl
  have hc0 : ∀ k, a0 k ≡ -negMul c F k [ZMOD 12289] := fun k => by
    rw [ha0 k]; exact (ZMod.intCast_eq_intCast_iff' _ _ _).1 (cent_cast 12289 _)
  have hc1 : ∀ k, a1 k ≡ negMul c f k [ZMOD 12289] := fun k => by
    rw [ha1 k]; exact (ZMod.intCast_eq_intCast_iff' _ _ _).1 (cent_cast 12289 _)
  obtain ⟨dB, dA⟩ := exact_div_core _ f g F G hntru c a0 a1 hc0 hc1
  set A := negMul a0 f + negMul a1 F with hA
  set B := negMul a0 g + negMul a1 G with hB
  set K : Fin (2 ^ d) → ℤ := fun k => A k / 12289 with hK
  set K' : Fin (2 ^ d) → ℤ := fun k => B k / 12289 with hK'
  have eK : ∀ k, A k = 12289 * K k := fun k => (Int.mul_ediv_cancel' (dA k)).symm
  have eK' : ∀ k, B k = 12289 * K' k := fun k => (Int.mul_ediv_cancel' (dB k)).symm
  set Z := negMul z0 f + negMul z1 F with hZ
  set Zg := negMul z0 g + negMul z1 G with hZg
  have hX1 : (signaturePoint f g F G a0 a1 z0 z1).1 = fun k => Zg k - K' k := by
    funext k; simp [signaturePoint, hZg, hK', hB, KeyDomain.q]
  have hX2 : (signaturePoint f g F G a0 a1 z0 z1).2 = fun k => -Z k + K k := by
    funext k; simp [signaturePoint, hZ, hK, hA, KeyDomain.q]
  -- the modulo-p' half
  have hv : negMul (fun k => ((z0 k - 3 * a0 k : ℤ) : ZMod 18433)) (castMod 18433 f) +
      negMul (fun k => ((z1 k - 3 * a1 k : ℤ) : ZMod 18433)) (castMod 18433 F) =
        fun k => ((Z k - K k : ℤ) : ZMod 18433) := by
    have e1 := negMul_map (Int.castRingHom (ZMod 18433)) (fun k => z0 k - 3 * a0 k) f
    have e2 := negMul_map (Int.castRingHom (ZMod 18433)) (fun k => z1 k - 3 * a1 k) F
    simp only [eq_intCast] at e1 e2
    unfold castMod
    rw [← e1, ← e2]
    funext k
    simp only [Pi.add_apply]
    have l1 : negMul (fun k => z0 k - 3 * a0 k) f k = negMul z0 f k - 3 * negMul a0 f k := by
      have := congrFun (negMul_add_left (R := ℤ) z0 (fun k => -3 * a0 k) f) k
      rw [show (z0 + fun k => -3 * a0 k) = (fun k => z0 k - 3 * a0 k) by funext j; simp; ring] at this
      rw [this, Pi.add_apply, negMul_smul_left]; ring
    have l2 : negMul (fun k => z1 k - 3 * a1 k) F k = negMul z1 F k - 3 * negMul a1 F k := by
      have := congrFun (negMul_add_left (R := ℤ) z1 (fun k => -3 * a1 k) F) k
      rw [show (z1 + fun k => -3 * a1 k) = (fun k => z1 k - 3 * a1 k) by funext j; simp; ring] at this
      rw [this, Pi.add_apply, negMul_smul_left]; ring
    rw [← Int.cast_add, l1, l2]
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).2
    have : A k = negMul a0 f k + negMul a1 F k := rfl
    have hZk : Z k = negMul z0 f k + negMul z1 F k := rfl
    have e3 := eK k
    push_cast
    omega
  have hs1 : (fun k => cent 18433 ((negMul (fun k => ((z0 k - 3 * a0 k : ℤ) : ZMod 18433)) (castMod 18433 f) +
      negMul (fun k => ((z1 k - 3 * a1 k : ℤ) : ZMod 18433)) (castMod 18433 F)) k).val) =
        fun k => -(signaturePoint f g F G a0 a1 z0 z1).2 k := by
    funext k
    rw [hv, hX2]
    simp only []
    rw [cent_congr 18433 _ (Z k - K k) (by
      rw [← ZMod.intCast_eq_intCast_iff']; simp [ZMod.natCast_zmod_val])]
    rw [cent_small 18433 (by norm_num) _ (by
      have := (hX k).2; rw [hX2] at this; simp only [] at this
      rw [show Z k - K k = -(-Z k + K k) by ring, abs_neg]; omega)]
    ring
  -- the modulo-q half: integer identity `Y1 g − X0 f = a1 − q z1` in `ℤ[X]/(X^n+1)`
  set Y1 : Fin (2 ^ d) → ℤ := fun k => -(signaturePoint f g F G a0 a1 z0 z1).2 k with hY1
  set X0 := (signaturePoint f g F G a0 a1 z0 z1).1 with hX0
  let fN : NR ℤ (2 ^ d) := f
  let gN : NR ℤ (2 ^ d) := g
  let FN : NR ℤ (2 ^ d) := F
  let GN : NR ℤ (2 ^ d) := G
  let z0N : NR ℤ (2 ^ d) := z0
  let z1N : NR ℤ (2 ^ d) := z1
  let a0N : NR ℤ (2 ^ d) := a0
  let a1N : NR ℤ (2 ^ d) := a1
  let KN : NR ℤ (2 ^ d) := K
  let K'N : NR ℤ (2 ^ d) := K'
  let qN : NR ℤ (2 ^ d) := qConst (2 ^ d)
  let Y1N : NR ℤ (2 ^ d) := Y1
  let X0N : NR ℤ (2 ^ d) := X0
  have eY1 : Y1N = z0N * fN + z1N * FN - KN := by
    funext k
    show -(signaturePoint f g F G a0 a1 z0 z1).2 k = negMul z0 f k + negMul z1 F k - K k
    rw [hX2]; simp only [hZ, Pi.add_apply]; ring
  have eX0 : X0N = z0N * gN + z1N * GN - K'N := by
    funext k
    show X0 k = negMul z0 g k + negMul z1 G k - K' k
    rw [hX1]; simp only [hZg, Pi.add_apply]
  have hN : fN * GN - gN * FN = qN := by funext k; exact congrFun hntru k
  have hqC : ∀ x : NR ℤ (2 ^ d), x * qN = (12289 : ℤ) • x := by
    intro x; funext k
    exact congrFun (negMul_qConst (x : Fin (2 ^ d) → ℤ)) k
  have hAK : a0N * fN + a1N * FN = (12289 : ℤ) • KN := by funext k; exact eK k
  have hBK : a0N * gN + a1N * GN = (12289 : ℤ) • K'N := by funext k; exact eK' k
  have hKK : K'N * fN - KN * gN = a1N := by
    have h12 : (12289 : ℤ) • (K'N * fN - KN * gN) = (12289 : ℤ) • a1N := by
      rw [smul_sub, ← smul_mul_assoc, ← smul_mul_assoc, ← hAK, ← hBK, ← hqC, ← hN]
      ring
    funext k
    have := congrArg (fun x : NR ℤ (2 ^ d) => (x : Fin (2 ^ d) → ℤ) k) h12
    change (12289 : ℤ) * ((K'N * fN - KN * gN : NR ℤ (2 ^ d)) : Fin (2 ^ d) → ℤ) k =
      12289 * (a1N : Fin (2 ^ d) → ℤ) k at this
    exact Int.eq_of_mul_eq_mul_left (by norm_num) this
  have hint : Y1N * gN - X0N * fN = a1N - (12289 : ℤ) • z1N := by
    rw [eY1, eX0, ← hKK, ← hqC, ← hN]; ring
  -- cast to `ZMod q`
  have cMN_mul : ∀ x y : NR ℤ (2 ^ d), cM 12289 (x * y) = cM 12289 x * cM 12289 y :=
    fun x y => cM_mul 12289 x y
  have cMN_sub : ∀ x y : NR ℤ (2 ^ d), cM 12289 (x - y) = cM 12289 x - cM 12289 y :=
    fun x y => cM_sub 12289 x y
  have cMN_q : ∀ x : NR ℤ (2 ^ d), cM 12289 ((12289 : ℤ) • x) = 0 := by
    intro x; funext k; show (((12289 : ℤ) * x k : ℤ) : ZMod 12289) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_mul_right _ _)
  have hcast : cM 12289 Y1 * cM 12289 g - cM 12289 c * cM 12289 f = cM 12289 X0 * cM 12289 f := by
    have h1 := congrArg (cM 12289) hint
    have ha1c : cM 12289 a1 = cM 12289 c * cM 12289 f := by
      rw [← cM_mul]; funext k; exact (ZMod.intCast_eq_intCast_iff' _ _ _).2 (hc1 k)
    rw [cMN_sub, cMN_mul, cMN_mul, cMN_sub, cMN_q, sub_zero] at h1
    have e1 : cM 12289 a1N = cM 12289 c * cM 12289 f := ha1c
    rw [e1] at h1
    have e2 : cM 12289 Y1N * cM 12289 gN - cM 12289 X0N * cM 12289 fN =
      cM 12289 Y1 * cM 12289 g - cM 12289 X0 * cM 12289 f := rfl
    rw [e2] at h1
    rw [← h1]; ring
  -- slots
  set w : Fin (2 ^ d) → ZMod 12289 := negMul (castMod 12289 Y1) h - castMod 12289 c with hw
  have hslot : ∀ p : Fin (2 ^ d), evS (modQ.root : ZMod modQ.Q) d w p = evS (modQ.root : ZMod modQ.Q) d (cM 12289 X0) p := by
    intro p
    have hf0 : evS (modQ.root : ZMod modQ.Q) d (cM 12289 f) p ≠ 0 := by
      have := hmatch.f_unit p; rw [nttSlot_eq_evS d hd] at this; exact this
    have hfg : evS (modQ.root : ZMod modQ.Q) d (cM 12289 f) p * evS (modQ.root : ZMod modQ.Q) d h p =
        evS (modQ.root : ZMod modQ.Q) d (cM 12289 g) p := by
      have := hmatch.binds p; rw [hh p, nttSlot_eq_evS d hd, nttSlot_eq_evS d hd, nttSlot_eq_evS d hd] at this
      exact this
    let Yq : Fin (2 ^ d) → ZMod 12289 := cM 12289 Y1
    let gq : Fin (2 ^ d) → ZMod 12289 := cM 12289 g
    let cq : Fin (2 ^ d) → ZMod 12289 := cM 12289 c
    let fq : Fin (2 ^ d) → ZMod 12289 := cM 12289 f
    let Xq : Fin (2 ^ d) → ZMod 12289 := cM 12289 X0
    have hcastF : negMul Yq gq - negMul cq fq = negMul Xq fq := by
      funext k
      have := congrArg (fun x : NR (ZMod 12289) (2 ^ d) => (x : Fin (2 ^ d) → ZMod 12289) k) hcast
      exact this
    have hc2 := congrArg (fun x => evS (modQ.root : ZMod modQ.Q) d x p) hcastF
    simp only [] at hc2
    rw [evS_sub, evS_negMul _ _ (root_pow modQ hQ) d hd, evS_negMul _ _ (root_pow modQ hQ) d hd,
      evS_negMul _ _ (root_pow modQ hQ) d hd] at hc2
    have := prime_fact modQ hQ
    apply mul_right_cancel₀ hf0
    rw [hw, evS_sub, evS_negMul _ _ (root_pow modQ hQ) d hd]
    show (evS (modQ.root : ZMod modQ.Q) d (cM 12289 Y1) p * evS _ d h p - evS _ d (cM 12289 c) p) *
      evS _ d (cM 12289 f) p = _
    rw [← hc2, ← hfg]; ring
  have hwX : w = cM 12289 X0 := evS_inj modQ hQ d hd _ _ (fun p hp => hslot ⟨p, hp⟩)
  -- assemble
  unfold reconstructPaper reconstructInteger
  simp only []
  rw [hs1]
  refine Prod.ext ?_ rfl
  funext k
  show cent 12289 (w k).val = X0 k
  rw [hwX]
  rw [cent_congr 12289 _ (X0 k) (by rw [← ZMod.intCast_eq_intCast_iff']; simp [cM])]
  exact cent_small 12289 (by norm_num) _ (hX k).1

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output

/-! ### Bit strings -/

/-- Value of a bit string, first bit least significant. -/
def bv : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bv bs

theorem bv_append (B C : List Bool) : bv (B ++ C) = bv B + 2 ^ B.length * bv C := by
  induction B with
  | nil => simp [bv]
  | cons b bs ih => simp only [List.cons_append, bv, ih, List.length_cons, pow_succ]; ring

theorem bv_lt (B : List Bool) : bv B < 2 ^ B.length := by
  induction B with
  | nil => simp [bv]
  | cons b bs ih =>
    simp only [bv, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem bv_div (B : List Bool) : ∀ m, bv B / 2 ^ m = bv (B.drop m) := by
  induction B with
  | nil => intro m; simp [bv]
  | cons b bs ih =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.drop_succ_cons, ← ih m, bv, pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      congr 1
      cases b <;> simp <;> omega

theorem bv_take_sum (B : List Bool) : ∀ m,
    bv (B.take m) = ∑ k ∈ Finset.range m, (B.getD k false).toNat * 2 ^ k := by
  induction B with
  | nil => intro m; simp [bv]
  | cons b bs ih =>
    intro m
    cases m with
    | zero => simp [bv]
    | succ m =>
      simp only [List.take_succ_cons, bv]
      rw [Finset.sum_range_succ', ih m, Finset.mul_sum, add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_); rw [pow_succ]; ring

theorem bv_mod (B : List Bool) : ∀ m, bv B % 2 ^ m = bv (B.take m) := by
  induction B with
  | nil => intro m; simp [bv]
  | cons b bs ih =>
    intro m
    cases m with
    | zero => simp [bv, Nat.mod_one]
    | succ m =>
      simp only [List.take_succ_cons, bv, ← ih m]
      have hM : 0 < 2 ^ m := by positivity
      have hb : b.toNat ≤ 1 := by cases b <;> simp
      have hx := Nat.div_add_mod (bv bs) (2 ^ m)
      have hr := Nat.mod_lt (bv bs) hM
      generalize bv bs / 2 ^ m = q at hx
      generalize bv bs % 2 ^ m = r at hx hr ⊢
      rw [← hx, pow_succ]
      rw [show b.toNat + 2 * (2 ^ m * q + r) = (b.toNat + 2 * r) + (2 ^ m * 2) * q by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]

/-- `packBits` in terms of the value of the bit string. -/
theorem packBits_eq (B : List Bool) (len : ℕ) :
    packBits B len = (List.range len).map fun j => bv B / 2 ^ (8 * j) % 2 ^ 8 := by
  unfold packBits
  refine List.map_congr_left (fun j _ => ?_)
  rw [bv_div, bv_mod, bv_take_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 2
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem bv_range_testBit (a : ℕ) : ∀ m, bv ((List.range m).map a.testBit) = a % 2 ^ m := by
  intro m
  induction m with
  | zero => simp [bv, Nat.mod_one]
  | succ m ih =>
    rw [List.range_succ, List.map_append, bv_append, ih]
    simp only [List.map_cons, List.map_nil, bv, List.length_map, List.length_range]
    rw [Nat.mod_pow_succ]
    have ht : (a.testBit m).toNat = a / 2 ^ m % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ m) with h | h <;> simp [h]
    rw [ht]; ring

/-- Value and length of the bits of a coefficient. -/
theorem coeffBits_bv (x : ℤ) :
    bv (coeffBits x) = (decide (x < 0)).toNat + 2 * (x.natAbs % 128) + 2 ^ (8 + x.natAbs / 128) ∧
    (coeffBits x).length = 9 + x.natAbs / 128 := by
  have h7 : bv ((List.range 7).map (fun k => x.natAbs.testBit k)) = x.natAbs % 128 := by
    have := bv_range_testBit x.natAbs 7; simpa using this
  unfold coeffBits
  constructor
  · have h0 : ∀ r, bv (List.replicate r false) = 0 := by
      intro r; induction r with
      | zero => rfl
      | succ r ih => simp [List.replicate_succ, bv, ih]
    simp only [bv_append, bv, h7, h0, List.length_append, List.length_cons, List.length_map,
      List.length_range, List.length_replicate]
    rw [show 7 + 1 + x.natAbs / 128 = 8 + x.natAbs / 128 by ring]
    simp
  · simp; omega

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output

theorem or_disj (b c i : ℕ) (hb : b < 2 ^ i) : b ||| 2 ^ i * c = 2 ^ i * c + b := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add c hb j, Nat.testBit_two_pow_mul]
  by_cases hj : j < i
  · simp [hj, show ¬ (j ≥ i) by omega]
  · simp only [hj, if_false, show j ≥ i by omega, decide_true, Bool.true_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp

/-- The bytes `0 … m−1` of the value of `B`. -/
def pre (B : List Bool) (m : ℕ) : List ℕ := (List.range m).map fun j => bv B / 2 ^ (8 * j) % 2 ^ 8

theorem pre_length (B : List Bool) (m : ℕ) : (pre B m).length = m := by simp [pre]

theorem pre_succ (B : List Bool) (m : ℕ) : pre B (m + 1) = pre B m ++ [bv B / 2 ^ (8 * m) % 2 ^ 8] := by
  simp [pre, List.range_succ]

theorem set_pre (B : List Bool) (out0 : List ℕ) (pos : ℕ) (hpos : pos < out0.length) :
    (pre B pos ++ out0.drop pos).set pos (bv B / 2 ^ (8 * pos) % 2 ^ 8) =
      pre B (pos + 1) ++ out0.drop (pos + 1) := by
  rw [List.set_append_right _ _ (by rw [pre_length]), pre_length, Nat.sub_self, pre_succ]
  rw [List.drop_eq_getElem_cons hpos, List.set_cons_zero, List.append_assoc]
  rfl

theorem pre_append (B C : List Bool) (m : ℕ) (hm : 8 * m ≤ B.length) : pre (B ++ C) m = pre B m := by
  unfold pre
  refine List.map_congr_left (fun j hj => ?_)
  rw [List.mem_range] at hj
  rw [bv_append]
  have e : 2 ^ B.length = 2 ^ (8 * j) * (2 ^ 8 * 2 ^ (B.length - 8 * j - 8)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity), Nat.mul_assoc,
    Nat.add_mul_mod_self_left]

def EInv (B : List Bool) (out0 : List ℕ) (st : List ℕ × ℕ × ℕ × ℕ) : Prop :=
  st = (pre B (B.length / 8) ++ out0.drop (B.length / 8), bv B / 2 ^ (8 * (B.length / 8)),
    B.length % 8, B.length / 8)

theorem flush_inv (B : List Bool) (out0 : List ℕ) (hfit : (B.length + 7) / 8 ≤ out0.length) :
    ∀ k pos, B.length - 8 * pos = k → 8 * pos ≤ B.length →
      EInv B out0 (flush (pre B pos ++ out0.drop pos) (bv B / 2 ^ (8 * pos)) (B.length - 8 * pos) pos) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro pos hk hpos
    rw [flush]
    by_cases h8 : 8 ≤ B.length - 8 * pos
    · rw [if_pos h8, set_pre B out0 pos (by omega)]
      have e1 : bv B / 2 ^ (8 * pos) / 2 ^ 8 = bv B / 2 ^ (8 * (pos + 1)) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]; ring_nf
      rw [e1, show B.length - 8 * pos - 8 = B.length - 8 * (pos + 1) by omega]
      exact ih (B.length - 8 * (pos + 1)) (by omega) (pos + 1) rfl (by omega)
    · rw [if_neg h8]
      have hp : pos = B.length / 8 := by omega
      unfold EInv
      rw [← hp, show B.length - 8 * pos = B.length % 8 by omega]

theorem encodeStep_inv (B : List Bool) (out0 : List ℕ) (st : List ℕ × ℕ × ℕ × ℕ) (x : ℤ)
    (hst : EInv B out0 st) (hx : x.natAbs ≤ 840)
    (hfit : ((B ++ coeffBits x).length + 7) / 8 ≤ out0.length) :
    EInv (B ++ coeffBits x) out0 (encodeStep st x) := by
  unfold EInv at hst
  subst hst
  obtain ⟨cv, cl⟩ := coeffBits_bv x
  have hm : magnitude x = x.natAbs := magnitude_eq' x (by omega) (by omega)
  set L := B.length
  set pos := L / 8
  set bits := L % 8
  set a := x.natAbs
  have hbits : bits < 8 := Nat.mod_lt _ (by norm_num)
  have hL : L = 8 * pos + bits := (Nat.div_add_mod L 8).symm
  have hacc : bv B / 2 ^ (8 * pos) < 2 ^ bits := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact lt_of_lt_of_le (bv_lt B) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have ha7 : a / 2 ^ 7 = a / 128 := by norm_num
  have hand : a &&& 127 = a % 128 := by
    rw [show (127 : ℕ) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hs : ((decide (x < 0)).toNat ||| ((a &&& 127) <<< 1) % 2 ^ 32) =
      (decide (x < 0)).toNat + 2 * (a % 128) := by
    rw [hand, Nat.shiftLeft_eq, pow_one, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      show (2 : ℕ) = 2 ^ 1 from rfl, or_disj _ _ 1 (by cases decide (x < 0) <;> simp)]
    ring
  have h1 : (((decide (x < 0)).toNat + 2 * (a % 128)) <<< bits) % 2 ^ 32 =
      2 ^ bits * ((decide (x < 0)).toNat + 2 * (a % 128)) := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; · ring
    have : 2 ^ bits ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (decide (x < 0)).toNat ≤ 1 := by cases decide (x < 0) <;> simp
    have : a % 128 < 128 := Nat.mod_lt _ (by norm_num)
    nlinarith
  have h2 : (1 <<< (bits + 8 + a / 128)) % 2 ^ 32 = 2 ^ (bits + 8) * 2 ^ (a / 128) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt, pow_add]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hacc1 : bv B / 2 ^ (8 * pos) + 2 ^ bits * ((decide (x < 0)).toNat + 2 * (a % 128)) <
      2 ^ (bits + 8) := by
    have h1 : (decide (x < 0)).toNat ≤ 1 := by cases decide (x < 0) <;> simp
    have h2 : a % 128 < 128 := Nat.mod_lt _ (by norm_num)
    have hY : 2 ^ bits * ((decide (x < 0)).toNat + 2 * (a % 128)) ≤ 2 ^ bits * 255 :=
      Nat.mul_le_mul_left _ (by omega)
    rw [pow_add]; norm_num; linarith
  unfold encodeStep
  simp only [hm, ha7]
  rw [hs, h1, or_disj _ _ _ hacc, Nat.add_comm (2 ^ bits * _) _, h2]
  rw [or_disj _ _ _ hacc1]
  -- the value before the flush
  have hval : 2 ^ (bits + 8) * 2 ^ (a / 128) + (bv B / 2 ^ (8 * pos) +
      2 ^ bits * ((decide (x < 0)).toNat + 2 * (a % 128))) = bv (B ++ coeffBits x) / 2 ^ (8 * pos) := by
    rw [bv_append, cv, show B.length = 8 * pos + bits from hL]
    rw [show bv B + 2 ^ (8 * pos + bits) * ((decide (x < 0)).toNat + 2 * (a % 128) + 2 ^ (8 + a / 128)) =
        bv B + 2 ^ (8 * pos) * (2 ^ bits * ((decide (x < 0)).toNat + 2 * (a % 128) + 2 ^ (8 + a / 128))) by
          rw [pow_add]; ring]
    rw [Nat.add_mul_div_left _ _ (by positivity), pow_add, pow_add]
    ring
  have hbits2 : bits + 8 + (1 + a / 128) = (B ++ coeffBits x).length - 8 * pos := by
    rw [List.length_append, cl]; omega
  rw [hval, hbits2, ← pre_append B (coeffBits x) pos (by omega)]
  exact flush_inv (B ++ coeffBits x) out0 hfit _ pos rfl (by rw [List.length_append]; omega)

theorem encode_fold (out0 : List ℕ) : ∀ (vals : List ℤ) (B : List Bool) st,
    EInv B out0 st → (∀ x ∈ vals, x.natAbs ≤ 840) →
    ((B ++ vals.flatMap coeffBits).length + 7) / 8 ≤ out0.length →
    EInv (B ++ vals.flatMap coeffBits) out0 (vals.foldl encodeStep st) := by
  intro vals
  induction vals with
  | nil => intro B st h _ _; simpa using h
  | cons x xs ih =>
    intro B st h hc hfit
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [← List.append_assoc]
    refine ih _ _ (encodeStep_inv B out0 st x h (hc x (by simp)) ?_) (fun y hy => hc y (by simp [hy]))
      (by rw [List.append_assoc]; exact hfit)
    simp only [List.flatMap_cons, List.length_append] at hfit ⊢; omega

-- ===== helpers =====

open FalconQ64.Spec FalconQ64.Spec.Output

def encBits' (vals : List ℤ) : ℕ := (vals.map fun x => 9 + x.natAbs / 128).sum

theorem flatMap_len (vals : List ℤ) : (vals.flatMap coeffBits).length = encBits' vals := by
  induction vals with
  | nil => simp [encBits']
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, encBits', List.map_cons, List.sum_cons,
      (coeffBits_bv x).2]

theorem encode_eq_paper' (vals : List ℤ) (out : List ℕ) (hcap : ∀ x ∈ vals, x.natAbs ≤ 840)
    (hfit : (encBits' vals + 7) / 8 ≤ out.length) :
    encode vals out = encodePaper vals ((encBits' vals + 7) / 8) ++
      out.drop ((encBits' vals + 7) / 8) := by
  have h0 : EInv [] out (out, 0, 0, 0) := by unfold EInv; simp [pre, bv]
  have h := encode_fold out vals [] _ h0 hcap (by rw [List.nil_append, flatMap_len]; exact hfit)
  simp only [List.nil_append] at h
  unfold EInv at h
  unfold encode
  rw [h]
  simp only
  rw [flatMap_len] at *
  have hpk : ∀ m, encodePaper vals m = pre (vals.flatMap coeffBits) m := by
    intro m; unfold encodePaper; rw [packBits_eq]; rfl
  rw [hpk]
  split_ifs with hb
  · rw [set_pre _ out _ (by omega)]
    rw [show encBits' vals / 8 + 1 = (encBits' vals + 7) / 8 by omega]
  · rw [show (encBits' vals + 7) / 8 = encBits' vals / 8 by omega]

/-! ### The byte count of `encode` -/

theorem flush_pos (bits : ℕ) : ∀ (o : List ℕ) (acc pos : ℕ),
    (flush o acc bits pos).2.2 = (bits % 8, pos + bits / 8) := by
  induction bits using Nat.strong_induction_on with
  | _ bits ih =>
    intro o acc pos
    rw [flush]
    split_ifs with h
    · rw [ih (bits - 8) (by omega)]
      refine Prod.ext ?_ ?_ <;> simp only <;> omega
    · refine Prod.ext ?_ ?_ <;> simp only <;> omega

theorem encodeStep_pos (st : List ℕ × ℕ × ℕ × ℕ) (x : ℤ) (h1 : -2 ^ 15 ≤ x) (h2 : x < 2 ^ 15) :
    (encodeStep st x).2.2 = ((st.2.2.1 + (9 + x.natAbs / 128)) % 8,
      st.2.2.2 + (st.2.2.1 + (9 + x.natAbs / 128)) / 8) := by
  unfold encodeStep
  simp only [magnitude_eq' x h1 h2]
  rw [flush_pos]
  have e : st.2.2.1 + 8 + (1 + x.natAbs / 2 ^ 7) = st.2.2.1 + (9 + x.natAbs / 128) := by
    norm_num; omega
  rw [e]

theorem encode_fold_pos (vals : List ℤ) (hv : ∀ x ∈ vals, -2 ^ 15 ≤ x ∧ x < 2 ^ 15) :
    ∀ st : List ℕ × ℕ × ℕ × ℕ, st.2.2.1 < 8 → (vals.foldl encodeStep st).2.2 =
      ((st.2.2.1 + encBits' vals) % 8, st.2.2.2 + (st.2.2.1 + encBits' vals) / 8) := by
  induction vals with
  | nil => intro st hst; simp only [List.foldl_nil, encBits', List.map_nil, List.sum_nil]
           refine Prod.ext ?_ ?_ <;> simp only <;> omega
  | cons x xs ih =>
    intro st hst
    have hs := encodeStep_pos st x (hv x (by simp)).1 (hv x (by simp)).2
    rw [List.foldl_cons, ih (fun y hy => hv y (by simp [hy])) _ (by rw [hs]; exact Nat.mod_lt _ (by norm_num))]
    rw [hs]
    simp only [encBits', List.map_cons, List.sum_cons]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega

/-- The byte count of `encode` is `⌈bits / 8⌉` with `bits = Σ (9 + ⌊|x|/128⌋)`, whatever the
length of `out`. -/
theorem encodeLen_eq (vals : List ℤ) (out : List ℕ) (hv : ∀ x ∈ vals, -2 ^ 15 ≤ x ∧ x < 2 ^ 15) :
    encodeLen vals out = (encBits' vals + 7) / 8 := by
  unfold encodeLen
  dsimp only
  rw [encode_fold_pos vals hv _ (by norm_num)]
  simp only [Nat.zero_add]
  split_ifs <;> omega

theorem encodeOpt_eq' (vals : List ℤ) (out : List ℕ) (hv : ∀ x ∈ vals, -2 ^ 15 ≤ x ∧ x < 2 ^ 15) :
    encodeOpt vals out =
      if (∀ x ∈ vals, x.natAbs ≤ 840) ∧ (encBits' vals + 7) / 8 ≤ out.length
      then some (encodePaper vals ((encBits' vals + 7) / 8) ++
        List.replicate (out.length - (encBits' vals + 7) / 8) 0)
      else none := by
  unfold encodeOpt
  rw [encodeLen_eq vals out hv]
  have hall : (vals.all fun v => decide (magnitude v ≤ coefficientCap)) = true ↔
      ∀ x ∈ vals, x.natAbs ≤ 840 := by
    rw [List.all_eq_true]
    refine forall₂_congr (fun x hx => ?_)
    rw [magnitude_eq' x (hv x hx).1 (hv x hx).2]
    simp only [coefficientCap]
    exact decide_eq_true_iff
  by_cases hc : ∀ x ∈ vals, x.natAbs ≤ 840
  · rw [if_pos (hall.2 hc)]
    by_cases hf : (encBits' vals + 7) / 8 ≤ out.length
    · rw [if_neg (by omega), if_pos ⟨hc, hf⟩, encode_eq_paper' vals out hc hf]
      have hl : (encodePaper vals ((encBits' vals + 7) / 8)).length = (encBits' vals + 7) / 8 := by
        simp [encodePaper, packBits]
      have tk : ∀ (A B : List ℕ) (m : ℕ), A.length = m → (A ++ B).take m = A := by
        intro A B m h; subst h; exact List.take_left
      rw [tk _ _ _ hl]
    · rw [if_pos (by omega), if_neg (fun h => hf h.2)]
  · rw [if_neg (fun h => hc (hall.1 h)), if_neg (fun h => hc h.1)]

/-! ### Gates -/

theorem gateState_succ (s1 s2 : List ℤ) (k : ℕ) :
    gateState s1 s2 (k + 1) =
      ((gateState s1 s2 k).1 + (magnitude (s1.getD k 0) * magnitude (s1.getD k 0) +
          magnitude (s2.getD k 0) * magnitude (s2.getD k 0)),
        (gateState s1 s2 k).2.1 && (decide (magnitude (s1.getD k 0) ≤ coefficientCap) &&
          decide (magnitude (s2.getD k 0) ≤ coefficientCap)),
        (gateState s1 s2 k).2.2 + magnitude (s2.getD k 0) / 2 ^ 7) := by
  unfold gateState
  rw [List.range_succ, List.foldl_append]
  rfl

theorem gateState_eq (s1 s2 : List ℤ) (k : ℕ) :
    gateState s1 s2 k =
      (((List.range k).map fun i => magnitude (s1.getD i 0) * magnitude (s1.getD i 0)).sum +
          ((List.range k).map fun i => magnitude (s2.getD i 0) * magnitude (s2.getD i 0)).sum,
        (List.range k).all (fun i => decide (magnitude (s1.getD i 0) ≤ coefficientCap) &&
          decide (magnitude (s2.getD i 0) ≤ coefficientCap)),
        ((List.range k).map fun i => magnitude (s2.getD i 0) / 2 ^ 7).sum) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gateState_succ, ih]
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only <;> ring

theorem getD_lt (l : List ℤ) (i : ℕ) (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem getD_ge (l : List ℤ) (i : ℕ) (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem range_map_getD_sum (l : List ℤ) (g : ℤ → ℕ) :
    ((List.range l.length).map fun i => g (l.getD i 0)).sum = (l.map g).sum := by
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_lt _ _ (by simpa using h1)]

theorem range_all_getD (l1 l2 : List ℤ) (hl : l1.length = l2.length) (p : ℤ → Prop) [DecidablePred p] :
    ((List.range l1.length).all fun i => decide (p (l1.getD i 0)) && decide (p (l2.getD i 0))) = true ↔
      ∀ x ∈ l1 ++ l2, p x := by
  rw [List.all_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.mem_append]
  constructor
  · rintro h x (hx | hx)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := (h i hi).1; rwa [getD_lt _ _ hi] at this
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := (h i (by omega)).2; rwa [getD_lt _ _ hi] at this
  · intro h i hi
    rw [getD_lt _ _ hi, getD_lt l2 i (by omega)]
    exact ⟨h _ (Or.inl (List.getElem_mem _)), h _ (Or.inr (List.getElem_mem _))⟩

theorem sq_sum (l : List ℤ) : (((l.map fun x => x.natAbs * x.natAbs).sum : ℕ) : ℤ) = (l.map (· ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; push_cast [ih]; rw [abs_mul_abs_self, ← sq]

theorem magnitude_map (l : List ℤ) (hl : ∀ x ∈ l, -2 ^ 15 ≤ x ∧ x < 2 ^ 15) (g : ℕ → ℕ) :
    l.map (fun x => g (magnitude x)) = l.map (fun x => g x.natAbs) :=
  List.map_congr_left (fun x hx => by rw [magnitude_eq' x (hl x hx).1 (hl x hx).2])

/-- `candidate_accepted` is the paper's test (`sec:reconstruction-main`) on `i16` entries. -/
theorem gates_spec' (deg : Degree) (s0 s1 : List ℤ) (h0 : ∀ x ∈ s0, -2 ^ 15 ≤ x ∧ x < 2 ^ 15)
    (h1 : ∀ x ∈ s1, -2 ^ 15 ≤ x ∧ x < 2 ^ 15) :
    candidateAccepted deg s0 s1 = paperGates deg s0 s1 := by
  unfold candidateAccepted paperGates
  by_cases l0 : s0.length = degreeN deg
  · by_cases l1 : s1.length = degreeN deg
    · rw [if_neg (by omega)]
      simp only [l0, l1, decide_true, Bool.true_and]
      rw [gateState_eq]
      simp only []
      rw [← l0, range_map_getD_sum s0 (fun x => magnitude x * magnitude x),
        show s0.length = s1.length by omega,
        range_map_getD_sum s1 (fun x => magnitude x * magnitude x),
        range_map_getD_sum s1 (fun x => magnitude x / 2 ^ 7),
        magnitude_map s0 h0 (fun m => m * m), magnitude_map s1 h1 (fun m => m * m),
        magnitude_map s1 h1 (fun m => m / 2 ^ 7)]
      have hall : ((List.range s1.length).all fun i => decide (magnitude (s0.getD i 0) ≤ coefficientCap) &&
          decide (magnitude (s1.getD i 0) ≤ coefficientCap)) =
          ((List.range s0.length).all fun i => decide ((s0.getD i 0).natAbs ≤ 840) &&
            decide ((s1.getD i 0).natAbs ≤ 840)) := by
        rw [show s1.length = s0.length by omega]
        have g0 : ∀ i, magnitude (s0.getD i 0) = (s0.getD i 0).natAbs := by
          intro i
          by_cases hi : i < s0.length
          · rw [getD_lt _ _ hi]
            exact magnitude_eq' _ (h0 _ (List.getElem_mem _)).1 (h0 _ (List.getElem_mem _)).2
          · rw [getD_ge _ _ (by omega)]; rfl
        have g1 : ∀ i, magnitude (s1.getD i 0) = (s1.getD i 0).natAbs := by
          intro i
          by_cases hi : i < s1.length
          · rw [getD_lt _ _ hi]
            exact magnitude_eq' _ (h1 _ (List.getElem_mem _)).1 (h1 _ (List.getElem_mem _)).2
          · rw [getD_ge _ _ (by omega)]; rfl
        simp only [g0, g1, coefficientCap]
      rw [hall]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      rw [show (∀ x ∈ s0 ++ s1, x.natAbs ≤ 840) ↔ _ from
        (range_all_getD s0 s1 (by omega) (fun x => x.natAbs ≤ 840)).symm]
      rw [List.all_eq_true]
      have hn : (s0.map (· ^ 2)).sum + (s1.map (· ^ 2)).sum ≤ (normLimit deg : ℤ) ↔
          (s0.map fun x => x.natAbs * x.natAbs).sum + (s1.map fun x => x.natAbs * x.natAbs).sum ≤
            normLimit deg := by
        rw [← sq_sum, ← sq_sum]; exact_mod_cast Iff.rfl
      have hd : (s1.map fun x => x.natAbs / 2 ^ 7).sum ≤ digitLimit deg ↔
          (s1.map fun x => x.natAbs / 128).sum < Kn deg := by
        norm_num; cases deg <;> simp [digitLimit, Kn] <;> omega
      rw [hd, hn]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      tauto
    · rw [if_pos (Or.inr l1)]; simp [l1]
  · rw [if_pos (Or.inl l0)]; simp [l0]

end FalconQ64.Math.Output.Aux

namespace FalconQ64.Math.Output

open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Spec.KeyDomain (Poly negMul qConst Matching nttSlot)
open FalconQ64.Math.Output.Aux

/-- All entries are `i16` values. -/
def I16 (l : List ℤ) : Prop := ∀ x ∈ l, -2 ^ 15 ≤ x ∧ x < 2 ^ 15

/-- Number of bits `encode` writes: `Σ (9 + ⌊|x|/128⌋)`. -/
def encBits (vals : List ℤ) : ℕ := (vals.map fun x => 9 + x.natAbs / 128).sum

/-! ### Auxiliary wrappers -/

section Wrappers
open Aux

theorem pow_of_hn (n : ℕ) (hn : n = 512 ∨ n = 1024) :
    ∃ d, n = 2 ^ d ∧ 1 ≤ d ∧ d ≤ 10 := by
  rcases hn with rfl | rfl
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩

theorem negMul_neg_right {n : ℕ} (a b : Fin n → ℤ) : negMul a (-b) = -negMul a b := by
  funext k; simp only [negMul, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  split_ifs <;> ring

theorem encBits_eq (vals : List ℤ) : encBits vals = 9 * vals.length + (vals.map fun x => x.natAbs / 128).sum := by
  unfold encBits
  induction vals with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

theorem encodePaper_extend (vals : List ℤ) (m L : ℕ) (hm : (encBits vals + 7) / 8 ≤ m) (hL : m ≤ L) :
    encodePaper vals m ++ List.replicate (L - m) 0 = encodePaper vals L := by
  unfold encodePaper
  rw [packBits_eq, packBits_eq]
  obtain ⟨r, rfl⟩ : ∃ r, L = m + r := ⟨L - m, by omega⟩
  rw [List.range_add, List.map_append, Nat.add_sub_cancel_left]
  congr 1
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_replicate, List.getElem_map, List.getElem_range, Function.comp]
  have hlen : (vals.flatMap coeffBits).length = encBits vals := flatMap_len vals
  have hb := bv_lt (vals.flatMap coeffBits)
  rw [hlen] at hb
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  simp

end Wrappers

/-! ### Transforms (internal; NTT correctness of `mq.rs` / `mq2.rs`) -/

/-- `signing_centers` (`signing/mod.rs`): `cf = cent_q(c f)`, `ncf = cent_q(−c F)`
(Algorithm `alg:sign`, `a1`, `a0`). -/
theorem signing_centers_spec (n : ℕ) (hn : n = 512 ∨ n = 1024) (c f F : Poly n)
    (hc : ∀ k, 0 ≤ c k ∧ c k < 12289) (hf : ∀ k, |f k| < 12289) (hF : ∀ k, |F k| < 12289) :
    signingCenters (targetWords (List.ofFn c)) (keyWordsQ (List.ofFn f)) =
        List.ofFn (fun k => cent 12289 (negMul c f k)) ∧
      signingCenters (targetWords (List.ofFn c)) (negKeyWordsQ (List.ofFn F)) =
        List.ofFn (fun k => cent 12289 (-negMul c F k)) := by
  have hQ : modQ = modQ ∨ modQ = modP := Or.inl rfl
  obtain ⟨d, rfl, hd1, hd⟩ := pow_of_hn n hn
  have lof : ∀ (g : Fin (2 ^ d) → ℤ), (List.ofFn g).length = 2 ^ d := fun g => List.length_ofFn
  -- the target transform
  have hcE : ∀ x ∈ List.ofFn c, 0 ≤ x ∧ x < 12289 := by
    intro x hx; obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact hc k
  obtain ⟨lE, cE, rE⟩ := Aux.map_canon modQ hQ (extWord modQ) (List.ofFn c) _ hcE
    (fun x => (x : ZMod modQ.Q)) (fun x hx => by
      rw [Aux.extWord_eq modQ (by norm_num) (by norm_num) x hx.1 hx.2]
      split_ifs with h0
      · subst h0; refine ⟨by norm_num, le_rfl, ?_⟩; simp only [Int.cast_zero]; decide
      · exact ⟨by omega, by show x ≤ 12289; omega, rfl⟩)
  change (extToInt modQ (List.ofFn c)).length = (List.ofFn c).length at lE
  change Canon modQ.Q (extToInt modQ (List.ofFn c)) at cE
  change ∀ p, p < (List.ofFn c).length → rz modQ.Q (extToInt modQ (List.ofFn c)) p = _ at rE
  obtain ⟨lT, cT, rT⟩ := Aux.fwd_of modQ hQ d hd (extToInt modQ (List.ofFn c)) (by rw [lE, lof]) cE
    (Output.castMod 12289 c) (by
      funext p
      by_cases hp : p < 2 ^ d
      · rw [rE p (by rw [lof]; exact hp)]; exact congrFun (Aux.rz_ofFn modQ.Q c) p
      · rw [Aux.rz_of_ge _ _ _ (by rw [lE, lof]; omega)]; unfold Aux.ext; rw [dif_neg hp])
  have key : ∀ (K : List ℤ) (y : Fin (2 ^ d) → ZMod 12289), K.length = 2 ^ d → Canon modQ.Q K →
      rz modQ.Q K = Aux.ext y →
      signingCenters (targetWords (List.ofFn c)) (intToNtt modQ K) =
        List.ofFn (fun k => cent 12289 (negMul (Output.castMod 12289 c) y k).val) := by
    intro K y hl hc hK
    obtain ⟨lK, cK, rK⟩ := Aux.fwd_of modQ hQ d hd K hl hc y hK
    obtain ⟨lM, cM, rM⟩ := Aux.mulNtt_spec modQ hQ _ _ (2 ^ d) lK lT cK cT
    obtain ⟨lI, cI, rI⟩ := Aux.inv_of modQ hQ d hd1 hd _ lM cM (negMul (Output.castMod 12289 c) y)
      (fun p => by
        rw [rM, rK, rT]
        split_ifs with hp
        · rw [mul_comm]
          exact (Aux.evS_negMul _ _ (Aux.root_pow modQ hQ) d hd _ _ p).symm
        · ring)
    exact Aux.signed_of modQ hQ (2 ^ d) _ lI cI _ rI
  have castNeg : ∀ (x : Fin (2 ^ d) → ℤ) (k : Fin (2 ^ d)),
      negMul (Output.castMod 12289 c) (Output.castMod 12289 x) k = ((negMul c x k : ℤ) : ZMod 12289) := by
    intro x k
    exact (congrFun (Aux.negMul_map (Int.castRingHom (ZMod 12289)) c x) k).symm
  constructor
  · obtain ⟨l1, c1, r1⟩ := Aux.signedToInt_spec modQ hQ (List.ofFn f) (by
      intro x hx; obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact hf k)
    rw [keyWordsQ, key _ (Output.castMod 12289 f) (by rw [l1, lof]) c1 (by
      funext p; rw [r1 p]; exact congrFun (Aux.rz_ofFn modQ.Q f) p)]
    congr 1; funext k
    rw [castNeg]
    apply Aux.cent_congr
    rw [← ZMod.intCast_eq_intCast_iff']
    simp [ZMod.natCast_zmod_val]
  · obtain ⟨l1, c1, r1⟩ := Aux.signedToInt_spec modQ hQ (List.ofFn F) (by
      intro x hx; obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact hF k)
    -- `negPoly` of canonical words
    obtain ⟨l2, c2, r2⟩ := Aux.map_canon modQ hQ (fun x => store (mSub modQ modQ.Q (sigWord x)))
      (signedToInt modQ (List.ofFn F)) (fun x => 1 ≤ x ∧ x ≤ (modQ.Q : ℤ)) c1
      (fun x => -(x : ZMod modQ.Q)) (fun x hx => by
        obtain ⟨x1, x2, x3⟩ := Aux.nat_of_canon modQ hQ x hx
        obtain ⟨m1, m2, m3⟩ := Aux.sub_canon modQ hQ modQ.Q (sigWord x) ⟨by norm_num, le_rfl⟩ ⟨x1, x2⟩
        rw [Aux.store_canon modQ hQ _ m2]
        refine ⟨by omega, by omega, ?_⟩
        rw [Int.cast_natCast, m3, x3, ZMod.natCast_self, zero_sub])
    change (negPoly modQ (signedToInt modQ (List.ofFn F))).length = _ at l2
    change Canon modQ.Q (negPoly modQ (signedToInt modQ (List.ofFn F))) at c2
    change ∀ p, p < _ → rz modQ.Q (negPoly modQ (signedToInt modQ (List.ofFn F))) p = _ at r2
    rw [negKeyWordsQ, key _ (Output.castMod 12289 (-F)) (by rw [l2, l1, lof]) c2 (by
      funext p
      by_cases hp : p < 2 ^ d
      · rw [r2 p (by rw [l1, lof]; exact hp)]
        unfold Aux.rz at r1
        rw [r1 p, Aux.getD_ofFn' _ _ hp]; unfold Aux.ext Output.castMod; rw [dif_pos hp]; simp
      · rw [Aux.rz_of_ge _ _ _ (by rw [l2, l1, lof]; omega)]; unfold Aux.ext; rw [dif_neg hp])]
    congr 1; funext k
    rw [castNeg, negMul_neg_right]
    apply Aux.cent_congr
    rw [← ZMod.intCast_eq_intCast_iff']
    simp [ZMod.natCast_zmod_val]

/-! ### Reconstruction -/

/-- **reconstruction_matches_integer_on_good_event** (`gates.tex`, paragraph "Paths on which
reconstruction agrees"): for a matching key
pair with `fG − gF = q`, the target residues `a0 = cent_q(−cF)`, `a1 = cent_q(cf)` and sampled
integers with every `|z_i| < 18433` and every `|X_j| < q/2`, the implemented (modular)
reconstruction returns `(s0, s1) = (X0, −X1)`, the integer reconstruction. -/
theorem reconstruction_matches_integer_on_good_event (n : ℕ) (hn : n = 512 ∨ n = 1024)
    (f g F G : Poly n) (hpub : Fin n → ℕ)
    (hntru : negMul f G - negMul g F = qConst n) (hmatch : Matching n f g hpub)
    (hf : ∀ k, -128 ≤ f k ∧ f k < 128) (hF : ∀ k, -128 ≤ F k ∧ F k < 128)
    (c : Poly n) (hc : ∀ k, 0 ≤ c k ∧ c k < 12289)
    (a0 a1 : Poly n) (ha0 : ∀ k, a0 k = cent 12289 (-negMul c F k))
    (ha1 : ∀ k, a1 k = cent 12289 (negMul c f k))
    (z0 z1 : Poly n) (hz : ∀ k, |z0 k| < 18433 ∧ |z1 k| < 18433)
    (hX : ∀ k, 2 * |(signaturePoint f g F G a0 a1 z0 z1).1 k| < 12289 ∧
      2 * |(signaturePoint f g F G a0 a1 z0 z1).2 k| < 12289) :
    reconstructWords ((List.ofFn hpub).map Storage.hStored) (keyWordsP (List.ofFn f))
        (keyWordsP (List.ofFn F)) (targetWords (List.ofFn c)) (List.ofFn a1) (List.ofFn a0)
        (List.ofFn z0) (List.ofFn z1) =
      (List.ofFn (reconstructInteger f g F G a0 a1 z0 z1).1,
        List.ofFn (reconstructInteger f g F G a0 a1 z0 z1).2) := by
  have hQ : modQ = modQ ∨ modQ = modP := Or.inl rfl
  obtain ⟨d, rfl, hd1, hd⟩ := pow_of_hn n hn
  obtain ⟨h, hh⟩ := Aux.evS_surj modQ hQ d hd (fun i => ((hpub i : ℕ) : ZMod 12289))
  have hh' : ∀ i, (hpub i : ZMod 12289) = nttSlot (2 ^ d) h i := fun i => by
    rw [Aux.nttSlot_eq_evS d hd, hh i]
  have hcent : ∀ x : ℤ, |cent 12289 x| < 18433 := by
    intro x
    have h1 := Int.emod_nonneg x (by norm_num : (12289 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 12289)
    rw [abs_lt]; unfold cent; push_cast; split_ifs <;> constructor <;> omega
  have hw := Aux.recon_words_paper d hd1 hd f F (fun k => by rw [abs_lt]; constructor <;> linarith [(hf k).1, (hf k).2])
    (fun k => by rw [abs_lt]; constructor <;> linarith [(hF k).1, (hF k).2]) h hpub hmatch.canonical
    (fun i => by rw [hh i]) c hc a0 a1 z0 z1
    (fun k => by rw [ha0 k]; exact hcent _) (fun k => by rw [ha1 k]; exact hcent _)
    (fun k => (hz k).1) (fun k => (hz k).2)
  rw [hw, Aux.recon_match d hd f g F G hpub hntru hmatch c a0 a1 z0 z1 ha0 ha1 hX h hh']

/-! ### Gates -/

/-- `magnitude` is the absolute value on `i16` (including `i16::MIN ↦ 32768`). -/
theorem magnitude_eq (x : ℤ) (h1 : -2 ^ 15 ≤ x) (h2 : x < 2 ^ 15) : magnitude x = x.natAbs := by
  exact Aux.magnitude_eq' x h1 h2

/-! ### Encoding -/

/-- **encoding_length_exact**: for `n` coefficients and the 625 / 1239-byte tail of the
666 / 1280-byte signature, the encoder accepts if and only if every `|x| ≤ 840` and
`Σ ⌊|x|/128⌋ < K_n` (`9n + K_n − 1 = 8 · capacity`), and then fills the whole tail. -/
theorem encoding_length_exact (deg : Degree) (vals : List ℤ) (hv : I16 vals)
    (hn : vals.length = degreeN deg) :
    ((encodeOpt vals (List.replicate (encCapacity deg) 0)).isSome = true ↔
        (∀ x ∈ vals, x.natAbs ≤ 840) ∧ (vals.map fun x => x.natAbs / 128).sum < Kn deg) ∧
      (∀ bytes, encodeOpt vals (List.replicate (encCapacity deg) 0) = some bytes →
        bytes = encodePaper vals (encCapacity deg) ∧ bytes.length = encCapacity deg) ∧
      9 * degreeN deg + (Kn deg - 1) = 8 * encCapacity deg ∧
      1 + 40 + encCapacity deg = sigLength deg := by
  have hcl : (encBits vals + 7) / 8 ≤ encCapacity deg ↔ (vals.map fun x => x.natAbs / 128).sum < Kn deg := by
    rw [encBits_eq, hn]; cases deg <;> simp [degreeN, encCapacity, Kn] <;> omega
  have hE := Aux.encodeOpt_eq' vals (List.replicate (encCapacity deg) 0) hv
  rw [List.length_replicate, show Aux.encBits' vals = encBits vals from rfl] at hE
  refine ⟨?_, ?_, by cases deg <;> rfl, by cases deg <;> rfl⟩
  · rw [hE]
    by_cases h : (∀ x ∈ vals, x.natAbs ≤ 840) ∧ (encBits vals + 7) / 8 ≤ encCapacity deg
    · rw [if_pos h]; simp only [Option.isSome_some, true_iff]
      exact ⟨h.1, hcl.1 h.2⟩
    · rw [if_neg h]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro hc hk; exact h ⟨hc, hcl.2 hk⟩
  · intro bytes hb
    rw [hE] at hb
    split_ifs at hb with h
    · simp only [Option.some.injEq] at hb
      rw [← hb]
      have := encodePaper_extend vals _ (encCapacity deg) le_rfl h.2
      refine ⟨this, ?_⟩
      rw [this]; simp [encodePaper, packBits]

/-- An accepted candidate always encodes: the encoder never turns an accepted candidate into an
arithmetic failure. -/
theorem accepted_encodes (deg : Degree) (s0 s1 : List ℤ) (h0 : I16 s0) (h1 : I16 s1)
    (hacc : candidateAccepted deg s0 s1 = true) :
    encodeOpt s1 (List.replicate (encCapacity deg) 0) =
      some (encodePaper s1 (encCapacity deg)) := by
  have hg := Aux.gates_spec' deg s0 s1 h0 h1
  rw [hacc] at hg
  have hp := hg.symm
  unfold paperGates at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨l0, l1⟩, -⟩, hcap⟩, hd⟩ := hp
  obtain ⟨hiff, hbytes, -, -⟩ := encoding_length_exact deg s1 h1 l1
  have hs : (encodeOpt s1 (List.replicate (encCapacity deg) 0)).isSome = true :=
    hiff.2 ⟨fun x hx => by simpa using hcap x (List.mem_append_right _ hx), hd⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
  rw [hb, (hbytes b hb).1]

/-! ### The output map on the good event -/

/-- **output_map_agree_on_good_event**: for a matching key pair stored in `t`, a target `c`, its
residues `a0 = cent_q(−cF)`, `a1 = cent_q(cf)` and a drawn pair with every `|z_i| < 18433` and
every `|X_j| < q/2`, the implemented candidate outcome equals the integer reference outcome
(same tests, same encoding; no arithmetic failure). -/
theorem output_map_agree_on_good_event (n logn : ℕ)
    (hdeg : (logn = 9 ∧ n = 512) ∨ (logn = 10 ∧ n = 1024))
    (f g F G : Poly n) (hpub : Fin n → ℕ)
    (hntru : negMul f G - negMul g F = qConst n) (hmatch : Matching n f g hpub)
    (hf : ∀ k, -128 ≤ f k ∧ f k < 128) (hF : ∀ k, -128 ≤ F k ∧ F k < 128)
    (t : Storage.ExpandedKey) (htl : t.logn = logn) (hth : t.h = (List.ofFn hpub).map Storage.hStored)
    (htf : t.f = List.ofFn f) (htF : t.bigF = List.ofFn F)
    (c : Poly n) (hc : ∀ k, 0 ≤ c k ∧ c k < 12289)
    (a0 a1 : Poly n) (ha0 : ∀ k, a0 k = cent 12289 (-negMul c F k))
    (ha1 : ∀ k, a1 k = cent 12289 (negMul c f k))
    (z0 z1 : Poly n) (hz : ∀ k, |z0 k| < 18433 ∧ |z1 k| < 18433)
    (hX : ∀ k, 2 * |(signaturePoint f g F G a0 a1 z0 z1).1 k| < 12289 ∧
      2 * |(signaturePoint f g F G a0 a1 z0 z1).2 k| < 12289)
    (salt : List ℕ) :
    candidateOutcome t salt (targetWords (List.ofFn c)) (List.ofFn a1) (List.ofFn a0)
        (some (List.ofFn z0, List.ofFn z1)) =
      integerOutcome (Storage.degreeOf logn) logn salt f g F G a0 a1 z0 z1 := by
  have hn : n = 512 ∨ n = 1024 := by rcases hdeg with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have hw := reconstruction_matches_integer_on_good_event n hn f g F G hpub hntru hmatch hf hF c hc
    a0 a1 ha0 ha1 z0 z1 hz hX
  unfold candidateOutcome integerOutcome
  simp only []
  rw [htl, hth, htf, htF, hw]
  have hdN : degreeN (Storage.degreeOf logn) = n := by
    rcases hdeg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  set X := reconstructInteger f g F G a0 a1 z0 z1 with hXdef
  have hI0 : I16 (List.ofFn X.1) := by
    intro x hx; obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    have h1 := (hX k).1
    have h2 := abs_lt.mp (show |(signaturePoint f g F G a0 a1 z0 z1).1 k| < 6145 by omega)
    simp only [hXdef, reconstructInteger]
    constructor <;> omega
  have hI1 : I16 (List.ofFn X.2) := by
    intro x hx; obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    have := (hX k).2; simp only [hXdef, reconstructInteger]
    have h2 := abs_lt.mp (show |(signaturePoint f g F G a0 a1 z0 z1).2 k| < 6145 by omega)
    constructor <;> omega
  rw [Aux.gates_spec' _ _ _ hI0 hI1]
  split_ifs with hg
  · have hacc : candidateAccepted (Storage.degreeOf logn) (List.ofFn X.1) (List.ofFn X.2) = true := by
      rw [Aux.gates_spec' _ _ _ hI0 hI1]; exact hg
    rw [accepted_encodes _ _ _ hI0 hI1 hacc]
  · rfl

end FalconQ64.Math.Output
