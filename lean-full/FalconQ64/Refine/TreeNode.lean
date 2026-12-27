/-
Refinement of the Rust node step of the expansion tree.
Paper: implementation.tex Algorithm `alg:expand` (`ln:ratio`, the child step after it, `ln:store`) and
Proposition `prop:newton-work`; preparation.tex §"Roundoff in the two child diagonals" and §`sec:expansion-word-ranges`.
Rust: `preparation::arith::rounded_product` (arith.rs),
`preparation::strict_tree::rounded_pair` (strict_tree.rs), which calls
`arith::normalized_quotient` and `arith::round_up`.
Extracted: `preparation.arith.rounded_product`,
`preparation.strict_tree.rounded_pair` (`Generated/Funs`).
Spec: `FalconQ64.Spec.TreeNode.roundedProduct`, `FalconQ64.Spec.TreeNode.roundedPair` with the
format parameter `1` (the code stores the multiplier with 63 fractional bits: shift `64 + 1`).

Pattern of `Refine/Reciprocal.lean`: triples `f args ⦃ r => r.val = Spec.g args.val ⦄` with only the
hypotheses that rule out a panic:
* `rounded_product` cannot panic (`u64 × u64` limb products, `head ≤ 2^128 − 2^64`).
* `rounded_pair` needs `2^64 ≤ x + y` (so the divisor is normalized, the hypothesis of
  `Refine.normalized_quotient_triple`), `x + y < 2^128` (`x + y`, `2 * smaller`) and
  `|phase| < 2^64` (`phase_magnitude * ratio` in `u128`, the comment in `rounded_pair`).
For admitted inputs, `Math.pair_numerator_lt` gives `N < d * 2^64`. This bound
justifies the uncorrected estimate `⌊4zN/2^128⌋ ≤ ⌊N/d⌋` in `Math.pair_ratio_le_floor`.
The proof that the Rust arithmetic returns successfully does not require this bound.
`rounded_pair_refines` composes the Spec theorem with `Math/TreeNode.lean` on the admitted
interval `16·2^64 < x, y < 2^88` (DIAGONAL_MIN < x < DIAGONAL_MAX).
Proof: Hoare triples stepped with Aeneas `step` (`rounded_product_triple`, `rounded_pair_triple`),
reusing `Refine.normalized_quotient_triple` (`Refine/Reciprocal.lean`) and the helper triples of
`Refine/InvSqrt.lean`.
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.TreeNode
import FalconQ64.Math.TreeNode
import FalconQ64.Refine.Reciprocal
import FalconQ64.Refine.InvSqrt

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine
open falcon_scalar FalconQ64.Spec FalconQ64.Spec.TreeNode FalconQ64.Math

set_option maxHeartbeats 4000000

namespace TreeNode

theorem leading_zeros_val (w : Std.U64) :
    (core.num.U64.leading_zeros w).val = leadingZeros64 w.val := by
  have hw := w.hBounds
  simp only [UScalarTy.U64_numBits_eq] at hw
  unfold core.num.U64.leading_zeros BitVec.leadingZeros leadingZeros64
  by_cases h0 : w.val = 0
  · have : w.bv = 0 := by
      apply BitVec.eq_of_toNat_eq; exact h0.trans (by decide)
    simp [this, UScalar.val]
  · have : w.bv ≠ 0 := by
      intro h; apply h0; simp [UScalar.val, h]
    simp only [this, h0, ite_false]
    simp only [UScalar.val]
    apply Nat.mod_eq_of_lt
    simp only [UScalarTy.U32_numBits_eq]
    omega

theorem rounded_product_triple (x : Std.U128) (t : Std.U64) :
    preparation.arith.rounded_product x t ⦃ r =>
      r.val = Spec.TreeNode.roundedProduct x.val t.val ⦄ := by
  unfold preparation.arith.rounded_product
  simp only [lift]
  have hxb := x.hBounds
  have htb := t.hBounds
  simp only [UScalarTy.U128_numBits_eq, UScalarTy.U64_numBits_eq] at hxb htb
  step as ⟨low, hlow⟩
  step as ⟨i3, hi3, _⟩
  have hi3' : i3.val = x.val / 2 ^ 64 := by rw [hi3, Nat.shiftRight_eq_div_pow]
  have hi3b : i3.val < 2 ^ 64 := by
    rw [hi3', Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hlow' : low.val = x.val % 2 ^ 64 * t.val := by
    rw [hlow]; try simp [UScalar.cast_val_eq, core.convert.num.FromU128U64.from_val_eq]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6, _⟩
  have hi6' : i6.val = low.val / 2 ^ 64 := by rw [hi6, Nat.shiftRight_eq_div_pow]
  have hlowb : low.val < 2 ^ 64 * 2 ^ 64 := by
    rw [hlow']; exact Nat.mul_lt_mul'' (Nat.mod_lt _ (by positivity)) htb
  have hi5' : i5.val = x.val / 2 ^ 64 * t.val := by
    rw [hi5, hi3']; simp [core.convert.num.FromU128U64.from_val_eq]
  have hheadb : i5.val + i6.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) := by
    have a : i5.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
      rw [hi5', ← hi3']; exact Nat.mul_le_mul (by omega) (by omega)
    have b : i6.val ≤ 2 ^ 64 - 1 := by
      rw [hi6']; have := (Nat.div_lt_iff_lt_mul (show 0 < 2 ^ 64 by positivity)).2 hlowb; omega
    omega
  step as ⟨head, hhead⟩
  step as ⟨half, hhalf, _⟩
  have hhalf' : half.val = 2 ^ 63 := by rw [hhalf]; simp [U64.size_eq]
  step with InvSqrt.round_up_triple as ⟨b, hb⟩
  step as ⟨r, hr⟩
  · rw [InvSqrt.fromU128Bool_val, U128.max_eq]; split <;> omega
  rw [hr, InvSqrt.fromU128Bool_val, hb, hhead, hi5', hi6', hlow']
  unfold Spec.TreeNode.roundedProduct
  have hrem : (UScalar.cast UScalarTy.U64 low).val = x.val % 2 ^ 64 * t.val % 2 ^ 64 := by
    simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, hlow']
  have e1 : decide (UScalar.cast UScalarTy.U64 low > half) =
      decide (x.val % 2 ^ 64 * t.val % 2 ^ 64 > 2 ^ 63) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv, hrem, hhalf']
  have e2 : decide (UScalar.cast UScalarTy.U64 low = half) =
      decide (x.val % 2 ^ 64 * t.val % 2 ^ 64 = 2 ^ 63) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, UScalar.eq_equiv, hrem, hhalf']
  rw [e1, e2]

end TreeNode

namespace TreeNode

theorem decide_lt_u128 (a b : Std.U128) : decide (a < b) = decide (a.val < b.val) :=
  decide_eq_decide.mpr Iff.rfl

theorem rounded_pair_triple (x y : Std.U128) (phase : Std.I128)
    (hs1 : 2 ^ 64 ≤ x.val + y.val) (hs2 : x.val + y.val < 2 ^ 128)
    (hp1 : -2 ^ 64 < phase.val) (hp2 : phase.val < 2 ^ 64) :
    preparation.strict_tree.rounded_pair x y phase ⦃ r =>
      (r.1.val, r.2.1.val, r.2.2.val) =
        Spec.TreeNode.roundedPair x.val y.val phase.val 1 ⦄ := by
  unfold preparation.strict_tree.rounded_pair
  simp only [lift]
  have hxb := x.hBounds
  have hyb := y.hBounds
  simp only [UScalarTy.U128_numBits_eq] at hxb hyb
  -- swap and smaller
  step with InvSqrt.selection_mask_triple as ⟨swap, hswap⟩
  rw [decide_lt_u128] at hswap
  step with InvSqrt.select_triple as ⟨smaller, hsm⟩
  have hsm' : smaller.val = pairSmaller x.val y.val := by
    rw [hsm, hswap]; rfl
  have hsmin : smaller.val = min x.val y.val := by
    rw [hsm', pairSmaller_eq _ _ hxb hyb]
  -- sum, delta
  step as ⟨sum, hsum⟩
  step as ⟨i, hi⟩
  step as ⟨delta, hdelta⟩
  have hdelta' : delta.val = pairDelta x.val y.val := by
    rw [hdelta, hsum, hi, hsm']; rfl
  -- shift and divisor
  step as ⟨i1, hi1, _⟩
  have htop : (UScalar.cast UScalarTy.U64 i1 ||| 1#u64).val = (x.val + y.val) / 2 ^ 64 % 2 ^ 64 ||| 1 := by
    rw [UScalar.val_or]
    simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, hi1, hsum, Nat.shiftRight_eq_div_pow]
    rfl
  have hshift : (core.num.U64.leading_zeros (UScalar.cast UScalarTy.U64 i1 ||| 1#u64)).val =
      pairShift x.val y.val := by
    rw [leading_zeros_val, htop]; rfl
  have hk := pairShift_eq x.val y.val hs1 hs2
  have hkle : pairShift x.val y.val ≤ 64 := by
    obtain ⟨l1, _, _, _⟩ := Math.tn_log_facts _ hs1 hs2; omega
  step as ⟨i4, hi4, _⟩
  step as ⟨i5, hi5, _⟩
  have hd : (UScalar.cast UScalarTy.U64 i5).val = pairDivisor x.val y.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, hi5, hi4, hshift, hsum,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, U128.size_eq]
    rfl
  step as ⟨numerator, hnum, _⟩
  have hnum' : numerator.val = pairNumerator x.val y.val := by
    rw [hnum, hdelta', hshift, Nat.shiftLeft_eq, U128.size_eq]; rfl
  have hd63 : 2 ^ 63 ≤ (UScalar.cast UScalarTy.U64 i5).val := by
    rw [hd]; exact (pair_divisor_eq x.val y.val hs1 hs2).2.1
  step with normalized_quotient_triple as ⟨ratio, hratio⟩
  have hratio' : ratio.val = pairRatio x.val y.val := by
    rw [hratio, hnum', hd]; rfl
  -- children
  step as ⟨left, hleft, _⟩
  step with rounded_product_triple as ⟨i6, hi6⟩
  have hrb := ratio.hBounds
  simp only [UScalarTy.U64_numBits_eq] at hrb
  have hsm2 : smaller.val < 2 ^ 127 := by
    rw [hsmin]
    rcases le_total x.val y.val with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  have hi6b : i6.val ≤ smaller.val := by
    rw [hi6, Math.roundedProduct_eq]
    apply Nat.lt_succ_iff.1
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : smaller.val * ratio.val ≤ smaller.val * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.succ_mul, Nat.mul_sub, mul_one] at *
    omega
  step as ⟨right, hright⟩
  -- the node word
  step as ⟨i7, hi7, _⟩
  have hsign0 : (IScalar.hcast UScalarTy.U128 i7).val = phaseSign phase.val := by
    rw [IScalar.hcast_val_eq, hi7, Int.shiftRight_eq_div_pow]
    simp only [UScalarTy.U128_numBits_eq]
    rfl
  have hmag0 : (core.num.U128.wrapping_sub (IScalar.hcast UScalarTy.U128 phase ^^^
      IScalar.hcast UScalarTy.U128 i7) (IScalar.hcast UScalarTy.U128 i7)).val =
      phaseMagnitude phase.val := by
    rw [u128_wsub_val, UScalar.val_xor, hsign0, IScalar.hcast_val_eq]
    simp only [UScalarTy.U128_numBits_eq]
    rfl
  have hmagv : phaseMagnitude phase.val = phase.val.natAbs :=
    Math.phaseMagnitude_eq phase.val hp1 hp2
  step as ⟨product, hprod⟩
  · rw [hmag0, hmagv, core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
    have : phase.val.natAbs * ratio.val < 2 ^ 64 * 2 ^ 64 :=
      Nat.mul_lt_mul'' (by omega) hrb
    omega
  step as ⟨magnitude, hmagn, _⟩
  step as ⟨half, hhalf, _⟩
  step as ⟨i11, hi11, _⟩
  have hhalf' : half.val = 2 ^ (63 + 1) % 2 ^ 128 := by
    rw [hhalf]; norm_num [U128.size_eq]
  have hi11' : i11.val = 2 ^ (63 + 1) % 2 ^ 128 * 2 % 2 ^ 128 := by
    rw [hi11, hhalf', Nat.shiftLeft_eq, U128.size_eq]; simp
  step as ⟨i12, hi12⟩
  step with InvSqrt.round_up_triple as ⟨b, hb⟩
  step as ⟨magnitude1, hmagn1⟩
  · rw [InvSqrt.fromU128Bool_val, hmagn, hprod, hmag0, hmagv,
      core.convert.num.FromU128U64.from_val_eq, U128.max_eq, Nat.shiftRight_eq_div_pow]
    have h1 : phase.val.natAbs * ratio.val < 2 ^ 64 * 2 ^ 64 :=
      Nat.mul_lt_mul'' (by omega) hrb
    have h2 : phase.val.natAbs * ratio.val / 2 ^ 65 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc _ < 2 ^ 64 * 2 ^ 64 := h1
        _ ≤ 2 ^ 64 * 2 ^ 65 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    split <;> omega
  -- final comparison
  unfold Spec.TreeNode.roundedPair
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [hleft, hsum, Nat.shiftRight_eq_div_pow]; rfl
  · simp only [hright, hi6, hsm', hratio']; rfl
  · simp only []
    rw [u128_wsub_val, UScalar.val_xor, hmagn1, InvSqrt.fromU128Bool_val, hb, hmagn, hprod,
      hmag0, core.convert.num.FromU128U64.from_val_eq, hratio', UScalar.val_xor, hswap, hsign0,
      Nat.shiftRight_eq_div_pow]
    have hrem : (product &&& i12).val = phaseMagnitude phase.val * pairRatio x.val y.val &&&
        (2 ^ (63 + 1) % 2 ^ 128 * 2 % 2 ^ 128 - 1) := by
      rw [UScalar.val_and, hprod, hmag0, core.convert.num.FromU128U64.from_val_eq, hratio', hi12,
        hi11']
    have e1 : decide (product &&& i12 > half) = decide (phaseMagnitude phase.val *
        pairRatio x.val y.val &&& (2 ^ (63 + 1) % 2 ^ 128 * 2 % 2 ^ 128 - 1) >
          2 ^ (63 + 1) % 2 ^ 128) := by
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv, hrem, hhalf']
    have e2 : decide (product &&& i12 = half) = decide (phaseMagnitude phase.val *
        pairRatio x.val y.val &&& (2 ^ (63 + 1) % 2 ^ 128 * 2 % 2 ^ 128 - 1) =
          2 ^ (63 + 1) % 2 ^ 128) := by
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, UScalar.eq_equiv, hrem, hhalf']
    have e3 : (swap ^^^ IScalar.hcast UScalarTy.U128 i7 != 0#u128) =
        decide (FalconQ64.Spec.InvSqrt.selectionMask (decide (x.val < y.val)) ^^^
          phaseSign phase.val ≠ 0) := by
      rw [Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, UScalar.eq_equiv, UScalar.val_xor, hswap,
        hsign0]
      simp
    rw [e1, e2, e3]
    rfl

end TreeNode

end FalconQ64.Refine
