/-
Refinement of `rounded_leaf_isigmas` and its inverse-square-root loop.
Paper: primitive.tex (inverse square root and the two leaf isigma words).
Rust: `preparation::strict_tree::rounded_leaf_isigmas` (strict_tree.rs),
its loop (`while stage < 4`) extracted as
`preparation.strict_tree.rounded_leaf_isigmas_loop` with body
`rounded_leaf_isigmas_loop.body`, and the function itself, which ends with the two leaf writes
`put_word`; helpers `preparation.arith.round_up`, `rounded_shift`, `strict_tree::selection_mask`,
`select`, `clipped` and `crate::select_mask` (all in `Generated/Funs`).
Spec: `FalconQ64.Spec.InvSqrt.update`, `iter`, and for the arithmetic of the function
`FalconQ64.Spec.InvSqrt.roundedLeafIsigmas` (with `clipped`, `selectionMask`, `mask` for `select_mask`,
`select`, `roundUp`, `roundedShift`). Helper triples live in `FalconQ64.Refine.InvSqrt`.

No operation of the loop can fail (two `u64` products in `u128`, an `i64` by
`u64` product in `i128`, `stage + 1` with `stage < 4`), so there is no hypothesis
on `v` or `t`. The admitted range of `v` matters only for the error bound
(`Math.InvSqrtStep`).
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.InvSqrt
import FalconQ64.Refine.Scalar
import FalconQ64.Math.InvSqrtStep

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine
open falcon_scalar

namespace InvSqrt

theorem bmod_toI64 (w : ℕ) (hw : w < 2 ^ 64) :
    (w : ℤ).bmod (2 ^ 64) = FalconQ64.Spec.InvSqrt.toI64 w := by
  unfold Int.bmod FalconQ64.Spec.InvSqrt.toI64
  simp only []
  split_ifs <;> omega

theorem bmod128 (w : ℕ) (hw : w < 2 ^ 64) : (w : ℤ).bmod (2 ^ 128) = w := by
  unfold Int.bmod
  simp only []
  split_ifs <;> omega

/-- Triple form of a pass of the loop body. -/
theorem loop_body_triple (v t : Std.U64) (stage : Std.I32) (hs0 : 0 ≤ stage.val)
    (hs : stage.val < 4) :
    preparation.strict_tree.rounded_leaf_isigmas_loop.body v t stage ⦃ r =>
      ∃ (t' : Std.U64) (st' : Std.I32), r = ControlFlow.cont (t', st') ∧ st'.val = stage.val + 1 ∧
        t'.val = FalconQ64.Spec.InvSqrt.update v.val t.val ⦄ := by
  unfold preparation.strict_tree.rounded_leaf_isigmas_loop.body
  simp only [lift, I128.Insts.CoreConvertFromU64.from]
  have h : stage < 4#i32 := by scalar_tac
  simp only [h, ite_true]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3, _⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7, _⟩
  step as ⟨i8, hi8, _⟩
  have htb := t.hBounds
  simp only [UScalarTy.U64_numBits_eq] at htb
  generalize hA : UScalar.hcast IScalarTy.I128 t = A
  have hAv : A.val = (t.val : ℤ) := by
    rw [← hA, UScalar.hcast_val_eq]
    exact bmod128 _ htb
  generalize hE : UScalar.hcast IScalarTy.I64
    (core.num.U64.wrapping_sub i8 (UScalar.cast UScalarTy.U64 i7)) = E
  have hEb := E.hBounds
  simp only [IScalarTy.I64_numBits_eq] at hEb
  norm_num at hEb
  have htZ : ((t.val : ℕ) : ℤ) ≤ 2 ^ 64 - 1 := by have := htb; omega
  have ht0 : (0 : ℤ) ≤ ((t.val : ℕ) : ℤ) := by positivity
  have hAE1 : -(2 ^ 127 : ℤ) ≤ A.val * E.val := by
    rw [hAv]; nlinarith [mul_nonneg ht0 (by linarith [hEb.1] : (0 : ℤ) ≤ E.val + 2 ^ 63)]
  have hAE2 : A.val * E.val ≤ 2 ^ 127 - 1 := by
    rw [hAv]; nlinarith [mul_nonneg ht0 (by linarith [hEb.2] : (0 : ℤ) ≤ 2 ^ 63 - 1 - E.val)]
  step as ⟨i12, hi12⟩
  step as ⟨corr, hcorr, _⟩
  step as ⟨st1, hst1⟩
  refine ⟨_, st1, rfl, hst1, ?_⟩
  have hz : (UScalar.cast UScalarTy.U64 i7).val =
      v.val * (t.val * t.val / 2 ^ 64 % 2 ^ 64) / 2 ^ 64 % 2 ^ 64 := by
    simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, hi7, hi6, hi3, hi2,
      core.convert.num.FromU128U64.from_val_eq, Nat.shiftRight_eq_div_pow]
  have hzb := (UScalar.cast UScalarTy.U64 i7).hBounds
  simp only [UScalarTy.U64_numBits_eq] at hzb
  generalize UScalar.cast UScalarTy.U64 i7 = z at hz hzb hE
  have hEv : E.val = FalconQ64.Spec.InvSqrt.toI64 ((2 ^ 61 + 2 ^ 64 - z.val) % 2 ^ 64) := by
    rw [← hE, UScalar.hcast_val_eq, core.num.U64.wrapping_sub_val_eq, hi8]
    simp only [IScalarTy.I64_numBits_eq, UScalar.size_UScalarTyU64, U64.size_eq,
      Nat.shiftLeft_eq]
    rw [show (1 * 2 ^ 61 % 18446744073709551616 + (18446744073709551616 - z.val)) %
        18446744073709551616 = (2 ^ 61 + 2 ^ 64 - z.val) % 2 ^ 64 by omega]
    exact bmod_toI64 _ (Nat.mod_lt _ (by positivity))
  rw [core.num.U64.wrapping_add_val_eq, IScalar.hcast_val_eq, hcorr, hi12,
    core.convert.num.FromI128I64.from_val_eq, hAv, hEv, hz, Int.shiftRight_eq_div_pow]
  simp only [FalconQ64.Spec.InvSqrt.update, UScalar.size_UScalarTyU64, U64.size_eq,
    UScalarTy.U64_numBits_eq]
  norm_num

theorem body_done (v t : Std.U64) (stage : Std.I32) (hs : 4 ≤ stage.val) :
    preparation.strict_tree.rounded_leaf_isigmas_loop.body v t stage = ok (ControlFlow.done t) := by
  unfold preparation.strict_tree.rounded_leaf_isigmas_loop.body
  have h : ¬ (stage < 4#i32) := by scalar_tac
  simp only [h, ite_false]

end InvSqrt

/-- A pass of the loop body with `stage < 4` is `Spec.InvSqrt.update`. -/
theorem rounded_leaf_isigmas_loop_body_refines (v t : Std.U64) (stage : Std.I32)
    (hs0 : 0 ≤ stage.val) (hs : stage.val < 4) :
    ∃ (t' : Std.U64) (stage' : Std.I32),
      preparation.strict_tree.rounded_leaf_isigmas_loop.body v t stage =
        ok (ControlFlow.cont (t', stage')) ∧
      stage'.val = stage.val + 1 ∧
      t'.val = Spec.InvSqrt.update v.val t.val := by
  obtain ⟨r, hr, t', st', hc, hst, hval⟩ := exists_ok_of_spec (InvSqrt.loop_body_triple v t stage hs0 hs)
  exact ⟨t', st', by rw [hr, hc], hst, hval⟩

namespace InvSqrt

theorem loop_triple (v t : Std.U64) :
    preparation.strict_tree.rounded_leaf_isigmas_loop v t 0#i32 ⦃ r =>
      r.val = FalconQ64.Spec.InvSqrt.iter v.val t.val 4 ⦄ := by
  unfold preparation.strict_tree.rounded_leaf_isigmas_loop
  apply loop.spec_decr_nat (fun p : Std.U64 × Std.I32 => (4 - p.2.val).toNat)
    (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ 4 ∧
      p.1.val = FalconQ64.Spec.InvSqrt.iter v.val t.val p.2.val.toNat)
  · rintro ⟨a, b⟩ ⟨h0, h4, ha⟩
    dsimp only at h0 h4 ha ⊢
    by_cases hb : b.val < 4
    · obtain ⟨t', st', heq, hst, hval⟩ := FalconQ64.Refine.rounded_leaf_isigmas_loop_body_refines v a b h0 hb
      simp only [heq, WP.spec_ok]
      have hn : st'.val.toNat = b.val.toNat + 1 := by omega
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rw [hval, ha, hn]
      simp only [FalconQ64.Spec.InvSqrt.iter, Function.iterate_succ_apply']
    · simp only [body_done v a b (by omega), WP.spec_ok]
      have : b.val.toNat = 4 := by omega
      rw [ha, this]
  · refine ⟨by simp, by simp, ?_⟩
    simp [FalconQ64.Spec.InvSqrt.iter]

end InvSqrt

namespace InvSqrt

theorem fromU64Bool_val (b : Bool) :
    (core.convert.num.FromU64Bool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

theorem fromU128Bool_val (b : Bool) :
    (core.convert.num.FromU128Bool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

theorem round_up_triple (a b c : Bool) :
    preparation.arith.round_up a b c ⦃ r => r = FalconQ64.Spec.InvSqrt.roundUp a b c ⦄ := by
  unfold preparation.arith.round_up FalconQ64.Spec.InvSqrt.roundUp
  cases c <;> simp [WP.spec_ok]

/-- `crate::select_mask(bit)` = `select_unpredictable(bit, u64::MAX, 0)`. -/
theorem select_mask_triple (take : Bool) :
    select_mask take ⦃ r => r.val = FalconQ64.Spec.InvSqrt.mask take ⦄ := by
  unfold select_mask
  cases take <;>
    simp [core.hint.select_unpredictable, WP.spec_ok, FalconQ64.Spec.InvSqrt.mask]
  all_goals rfl

theorem selection_mask_triple (take : Bool) :
    preparation.strict_tree.selection_mask take ⦃ r =>
      r.val = FalconQ64.Spec.InvSqrt.selectionMask take ⦄ := by
  unfold preparation.strict_tree.selection_mask
  simp only [lift]
  step with select_mask_triple as ⟨w, hw⟩
  step as ⟨i1, hi1, _⟩
  simp only [UScalar.val_or, hi1, FalconQ64.Spec.InvSqrt.selectionMask,
    core.convert.num.FromU128U64.from_val_eq, hw, U128.size_eq, Nat.shiftLeft_eq]

theorem select_triple (keep take mask : Std.U128) :
    preparation.strict_tree.select keep take mask ⦃ r =>
      r.val = FalconQ64.Spec.InvSqrt.select keep.val take.val mask.val ⦄ := by
  unfold preparation.strict_tree.select
  simp only [lift]
  step*
  simp only [UScalar.val_xor, UScalar.val_and, FalconQ64.Spec.InvSqrt.select]

theorem clipped_triple (x lo hi : Std.U128) :
    preparation.strict_tree.clipped x lo hi ⦃ r =>
      r.val = FalconQ64.Spec.InvSqrt.clipped x.val lo.val hi.val ⦄ := by
  unfold preparation.strict_tree.clipped
  step with selection_mask_triple as ⟨m1, hm1⟩
  step with select_triple as ⟨x1, hx1⟩
  step with selection_mask_triple as ⟨m2, hm2⟩
  step with select_triple as ⟨x2, hx2⟩
  have e1 : decide (x < lo) = decide (x.val < lo.val) := decide_eq_decide.mpr Iff.rfl
  have e2 : decide (x1 > hi) = decide (x1.val > hi.val) := decide_eq_decide.mpr Iff.rfl
  simp only [FalconQ64.Spec.InvSqrt.clipped, hx2, hm2, e2, hx1, hm1, e1]

/-- The word that `clipped` returns (it never fails). -/
noncomputable def clipW (x lo hi : Std.U128) : Std.U128 :=
  Classical.choose (FalconQ64.Refine.exists_ok_of_spec (clipped_triple x lo hi))

theorem clipped_eq (x lo hi : Std.U128) :
    preparation.strict_tree.clipped x lo hi = ok (clipW x lo hi) :=
  (Classical.choose_spec (FalconQ64.Refine.exists_ok_of_spec (clipped_triple x lo hi))).1

theorem clipW_val (x lo hi : Std.U128) :
    (clipW x lo hi).val = FalconQ64.Spec.InvSqrt.clipped x.val lo.val hi.val :=
  (Classical.choose_spec (FalconQ64.Refine.exists_ok_of_spec (clipped_triple x lo hi))).2

/-- `rounded_shift(head, low, shift)` for `0 < shift < 64` (no failure for any `head`, `low`). -/
theorem rounded_shift_triple (head : Std.U128) (low : Std.U64) (shift : Std.U32)
    (h0 : 0 < shift.val) (h1 : shift.val < 64) :
    preparation.arith.rounded_shift head low shift ⦃ r =>
      r.val = FalconQ64.Spec.InvSqrt.roundedShift head.val low.val shift.val ⦄ := by
  unfold preparation.arith.rounded_shift
  simp only [lift]
  have hhb := head.hBounds
  simp only [UScalarTy.U128_numBits_eq] at hhb
  step as ⟨q, hq, _⟩
  step as ⟨i1, hi1, _⟩
  have hpow : 2 ^ shift.val < 18446744073709551616 :=
    lt_of_lt_of_eq (Nat.pow_lt_pow_right (by norm_num) h1) (by norm_num)
  have hi1' : i1.val = 2 ^ shift.val := by
    rw [hi1, Nat.shiftLeft_eq, one_mul, U64.size_eq]
    exact Nat.mod_eq_of_lt hpow
  step as ⟨i2, hi2⟩
  · rw [hi1']; exact Nat.one_le_two_pow
  step as ⟨i3, hi3⟩
  step as ⟨half, hhalf, _⟩
  have hhalf' : half.val = 2 ^ (shift.val - 1) := by
    rw [hhalf, hi3, Nat.shiftLeft_eq, one_mul, U64.size_eq]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_eq
      (Nat.pow_lt_pow_right (by norm_num) (by omega : shift.val - 1 < 64)) (by norm_num))
  have hfrac : (UScalar.cast UScalarTy.U64 head &&& i2).val = head.val % 2 ^ 64 % 2 ^ shift.val := by
    rw [UScalar.val_and, hi2, hi1']
    simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  step with round_up_triple as ⟨b, hb⟩
  have hq' : q.val = head.val / 2 ^ shift.val := by rw [hq, Nat.shiftRight_eq_div_pow]
  step as ⟨r, hr⟩
  · rw [fromU128Bool_val, hq', U128.max_eq]
    have h2 : 2 ≤ 2 ^ shift.val :=
      le_of_eq_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h0)
    have : head.val / 2 ^ shift.val ≤ head.val / 2 := Nat.div_le_div_left h2 (by norm_num)
    split <;> omega
  rw [hr, fromU128Bool_val, hb, hq']
  simp only [FalconQ64.Spec.InvSqrt.roundedShift]
  have hlow0 : (low = 0#u64) ↔ low.val = 0 := by
    rw [UScalar.eq_equiv]; simp
  have hA : (decide (UScalar.cast UScalarTy.U64 head &&& i2 > half) ||
      (decide (UScalar.cast UScalarTy.U64 head &&& i2 = half) && (low != 0#u64))) =
      (decide (head.val % 2 ^ 64 % 2 ^ shift.val > 2 ^ (shift.val - 1)) ||
        (decide (head.val % 2 ^ 64 % 2 ^ shift.val = 2 ^ (shift.val - 1)) &&
          decide (low.val ≠ 0))) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      gt_iff_lt, UScalar.lt_equiv, UScalar.eq_equiv, hfrac, hhalf', hlow0]
  have hT : (decide (UScalar.cast UScalarTy.U64 head &&& i2 = half) && decide (low = 0#u64)) =
      (decide (head.val % 2 ^ 64 % 2 ^ shift.val = 2 ^ (shift.val - 1)) &&
        decide (low.val = 0)) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, hfrac, hhalf', hlow0]
  rw [hA, hT]

theorem ONE_triple : preparation.strict_tree.ONE ⦃ r => r.val = 2 ^ 64 ⦄ := by
  unfold preparation.strict_tree.ONE
  step as ⟨r, hr, _⟩
  rw [hr]; simp [U128.size_eq]

theorem Q_val : Q.val = 12289 := by
  unfold Q; rfl

/-- `rounded_leaf_isigmas(cfg, x, path, leaves)`: the arithmetic computes the two clipped
words `(direct, mirror) = roundedLeafIsigmas x scale lo hi`, then the function writes them
with `put_word` at leaves `path` and `4 quarter − 1 − path`. Stated with a continuation `hk` on
the two writes (the byte writes are proved in `Refine.Tree` with `put_word_spec`). -/
theorem rounded_leaf_isigmas_triple (cfg : preparation.strict_tree.TreeConfig) (x : Std.U128)
    (path : Std.Usize) (leaves : Slice Std.U8) (Q : Slice Std.U8 → Prop)
    (hk : ∀ d m : Std.U128, (d.val, m.val) =
        FalconQ64.Spec.InvSqrt.roundedLeafIsigmas x.val cfg.scale.val cfg.lo.val cfg.hi.val →
      (do
        let leaves1 ← preparation.strict_tree.put_word leaves path d
        let i32 ← 4#usize * cfg.quarter
        let i33 ← i32 - 1#usize
        let i34 ← i33 - path
        preparation.strict_tree.put_word leaves1 i34 m) ⦃ Q ⦄) :
    preparation.strict_tree.rounded_leaf_isigmas cfg x path leaves ⦃ Q ⦄ := by
  rcases cfg with ⟨quarter, scale, lo, hi⟩
  dsimp only at hk
  unfold preparation.strict_tree.rounded_leaf_isigmas
  dsimp only
  simp only [lift]
  have hxb := x.hBounds
  have hsb := scale.hBounds
  simp only [UScalarTy.U128_numBits_eq, UScalarTy.U64_numBits_eq] at hxb hsb
  step with ONE_triple as ⟨one, hone⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with clipped_triple as ⟨x1, hx1⟩
  have hx1' : x1.val = FalconQ64.Spec.InvSqrt.clipped x.val (8192 * 2 ^ 64) (18432 * 2 ^ 64) := by
    rw [hx1, hi1, hi2, hone]
  have hx1b : x1.val ≤ 18432 * 2 ^ 64 := by
    rw [hx1', FalconQ64.Math.clipped_eq hxb (by norm_num) (by norm_num)]
    omega
  step as ⟨i3, hi3, b3⟩
  have hv : (UScalar.cast UScalarTy.U64 i3).val = x1.val / 2 ^ 15 % 2 ^ 64 := by
    simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, hi3, Nat.shiftRight_eq_div_pow]
  have hvb : x1.val / 2 ^ 15 % 2 ^ 64 ≤ 9 * 2 ^ 60 := by omega
  have hrem : (UScalar.cast UScalarTy.U64 x1 &&& 32767#u64).val = x1.val % 2 ^ 64 % 32768 := by
    rw [UScalar.val_and]
    simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.and_two_pow_sub_one_eq_mod _ 15
  step with round_up_triple as ⟨b, hb⟩
  have hb' : b = FalconQ64.Spec.InvSqrt.roundUp (decide (x1.val % 2 ^ 64 % 32768 > 16384))
      (decide (x1.val % 2 ^ 64 % 32768 = 16384)) false := by
    rw [hb]
    have e1 : decide (UScalar.cast UScalarTy.U64 x1 &&& 32767#u64 > 16384#u64) =
        decide (x1.val % 2 ^ 64 % 32768 > 16384) := by
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv, hrem]
      simp
    have e2 : decide (UScalar.cast UScalarTy.U64 x1 &&& 32767#u64 = 16384#u64) =
        decide (x1.val % 2 ^ 64 % 32768 = 16384) := by
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, UScalar.eq_equiv, hrem]
      simp
    rw [e1, e2]
  step as ⟨v1, hv1⟩
  · rw [fromU64Bool_val, hv, U64.max_eq]; split <;> omega
  have hv1' : v1.val = x1.val / 2 ^ 15 % 2 ^ 64 +
      if FalconQ64.Spec.InvSqrt.roundUp (decide (x1.val % 2 ^ 64 % 32768 > 16384))
        (decide (x1.val % 2 ^ 64 % 32768 = 16384)) false then 1 else 0 := by
    rw [hv1, hv, fromU64Bool_val, hb']
  have hv1b : v1.val ≤ 9 * 2 ^ 60 + 1 := by rw [hv1']; split <;> omega
  step as ⟨i7, hi7, b7⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10, b10⟩
  have hi11 : (UScalar.cast UScalarTy.U64 i10).val = 3 * v1.val / 4 % 2 ^ 64 := by
    simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, hi10, hi9,
      core.convert.num.FromU128U64.from_val_eq, Nat.shiftRight_eq_div_pow]
  have hi7' : i7.val = 7 * 2 ^ 61 := by rw [hi7]; simp [U64.size_eq]
  step as ⟨t, ht, bt⟩
  have ht' : t.val = FalconQ64.Spec.InvSqrt.seed v1.val := by
    rw [ht, hi11, hi7']; rfl
  step with loop_triple as ⟨t1, ht1⟩
  have ht1b := t1.hBounds
  simp only [UScalarTy.U64_numBits_eq] at ht1b
  -- the direct word
  step as ⟨ds, hds⟩
  have hds' : ds.val = scale.val * v1.val := by
    rw [hds]; simp only [core.convert.num.FromU128U64.from_val_eq]
  step as ⟨low, hlow⟩
  have hlow' : low.val = scale.val * v1.val % 2 ^ 64 * t1.val := by
    rw [hlow, ← hds']
    simp only [core.convert.num.FromU128U64.from_val_eq, UScalar.cast_val_eq,
      UScalarTy.U64_numBits_eq]
  step as ⟨i16, hi16, b16⟩
  have hi16' : i16.val = scale.val * v1.val / 2 ^ 64 := by
    rw [hi16, hds', Nat.shiftRight_eq_div_pow]
  have h16 : i16.val ≤ 9 * 2 ^ 60 + 1 := by
    rw [hi16']
    have : scale.val * v1.val / 2 ^ 64 ≤ v1.val :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul hsb.le le_rfl)
    omega
  have h18 : i16.val * t1.val ≤ (9 * 2 ^ 60 + 1) * (2 ^ 64 - 1) := Nat.mul_le_mul h16 (by omega)
  step as ⟨i18, hi18⟩
  step as ⟨i19, hi19, b19⟩
  have hlowb : low.val < 2 ^ 64 * 2 ^ 64 := by
    rw [hlow']; exact Nat.mul_lt_mul'' (Nat.mod_lt _ (by positivity)) ht1b
  have h19 : i19.val ≤ 2 ^ 64 - 1 := by
    rw [hi19, Nat.shiftRight_eq_div_pow]
    have : low.val / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hlowb
    omega
  have h18' : i18.val ≤ (9 * 2 ^ 60 + 1) * (2 ^ 64 - 1) := by
    rw [hi18]; simpa only [core.convert.num.FromU128U64.from_val_eq] using h18
  step as ⟨head, hhead⟩
  have hhead' : head.val = scale.val * v1.val / 2 ^ 64 * t1.val +
      scale.val * v1.val % 2 ^ 64 * t1.val / 2 ^ 64 := by
    rw [hhead, hi18, hi19, hi16', ← hlow']
    simp only [core.convert.num.FromU128U64.from_val_eq, Nat.shiftRight_eq_div_pow]
  step with rounded_shift_triple as ⟨direct, hdirect⟩
  have hdir : direct.val = FalconQ64.Spec.InvSqrt.directWord v1.val t1.val scale.val := by
    rw [hdirect]
    simp only [FalconQ64.Spec.InvSqrt.directWord, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    rw [hhead', hlow']
  clear hds hlow hi16 b16 h16 h18 hi18 hi19 b19 hlowb h19 h18' hhead hdirect
  -- the mirror word
  step as ⟨ms, hms⟩
  have hms' : ms.val = 12289 * scale.val := by
    rw [hms]; simp only [core.convert.num.FromU128U64.from_val_eq,
      core.convert.num.FromU128U32.from_val_eq, Q_val]
  step as ⟨low1, hlow1⟩
  have hlow1' : low1.val = 12289 * scale.val % 2 ^ 64 * t1.val := by
    rw [hlow1, ← hms']
    simp only [core.convert.num.FromU128U64.from_val_eq, UScalar.cast_val_eq,
      UScalarTy.U64_numBits_eq]
  step as ⟨i26, hi26, b26⟩
  have hi26' : i26.val = 12289 * scale.val / 2 ^ 64 := by
    rw [hi26, hms', Nat.shiftRight_eq_div_pow]
  have h26 : i26.val ≤ 12288 := by
    rw [hi26']
    have : 12289 * scale.val / 2 ^ 64 < 12289 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have h28 : i26.val * t1.val ≤ 12288 * (2 ^ 64 - 1) := Nat.mul_le_mul h26 (by omega)
  step as ⟨i28, hi28⟩
  step as ⟨i29, hi29, b29⟩
  have hlow1b : low1.val < 2 ^ 64 * 2 ^ 64 := by
    rw [hlow1']; exact Nat.mul_lt_mul'' (Nat.mod_lt _ (by positivity)) ht1b
  have h29 : i29.val ≤ 2 ^ 64 - 1 := by
    rw [hi29, Nat.shiftRight_eq_div_pow]
    have : low1.val / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hlow1b
    omega
  have h28' : i28.val ≤ 12288 * (2 ^ 64 - 1) := by
    rw [hi28]; simpa only [core.convert.num.FromU128U64.from_val_eq] using h28
  step as ⟨head1, hhead1⟩
  have hhead1' : head1.val = 12289 * scale.val / 2 ^ 64 * t1.val +
      12289 * scale.val % 2 ^ 64 * t1.val / 2 ^ 64 := by
    rw [hhead1, hi28, hi29, hi26', ← hlow1']
    simp only [core.convert.num.FromU128U64.from_val_eq, Nat.shiftRight_eq_div_pow]
  step with rounded_shift_triple as ⟨mirror, hmirror⟩
  have hmir : mirror.val = FalconQ64.Spec.InvSqrt.mirrorWord t1.val scale.val := by
    rw [hmirror]
    simp only [FalconQ64.Spec.InvSqrt.mirrorWord, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    rw [hhead1', hlow1']
  simp only [clipped_eq, bind_ok]
  apply hk
  rw [clipW_val, clipW_val]
  simp only [core.convert.num.FromU128U64.from_val_eq]
  rw [hdir, hmir, ht1, ht', hv1', hx1']
  rfl

end InvSqrt

end FalconQ64.Refine
