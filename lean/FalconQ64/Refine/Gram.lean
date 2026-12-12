/-
Refinement of `preparation::gram_ntt`.
Paper: preparation.tex, §`sec:gram-recovery` and its paragraph "Modular transforms for the
determinant and Gram entries"; implementation.tex, Algorithm `alg:expand` up to `ln:gram`.
Rust: preparation/gram_ntt.rs. Extracted (`Generated/Funs`): `shoup_twiddle`, `twiddles_loop0`,
`twiddles`, `IGM`, `reduce`, `product`, `canonical`, butterflies, `inverse_scale`,
`butterfly_block`, `transform_stage_loop.body`, `transform_stage`, `inverse`,
`lift_coefficients`, `dot`, `q_product`, `centered`, `g_word`, `determinant_word`, `Q_SQUARED`,
`LIFTED`, `LIFTED_INV`, `lifted_forward`, `lifted_eval`, `inverse_q`, `strict_cross`.
Spec: `FalconQ64/Spec/Gram.lean`. Math: `FalconQ64/Math/Gram.lean`.

Pattern of `Refine/Scalar.lean`: `∃ r, f args = ok r ∧ <r in terms of Spec>`; returning `ok`
includes the absence of every overflow / underflow / out-of-range panic. Hypotheses are the
input ranges that the callers guarantee:
  * the leaf word operations (`reduce`, `product`, `dot`, ...) need none, or only `P > 0`;
  * the butterflies and stages need `P ≤ 2^30`, Shoup-correct twiddles (value `< P`, quotient
    `⌊value · 2^32 / P⌋`) and inputs below `4P` (the plain `u + v`, `u + 2P - v` of the
    butterflies are exact only then; the ranges come from `Math.Gram.*Butterfly_spec`);
  * the transforms need a power-of-two length `2^d ≤ 1024` (the twiddle index `m + i` stays
    below `1024`, the `split_at_mut` lengths fit);
  * `strict_cross` needs only the three slice lengths equal to `2^d`, `d ≤ 10` (`prepare_key_q64`
    calls it with `n ∈ {512, 1024}` and decoded slices of length `n`).

Tables. `IGM`, `LIFTED`, `LIFTED_INV` are computed by the extracted `twiddles` loops; their
refinement is stated with free `p, root` (`twiddles_spec`), so no proof evaluates the 1024-row
tables in the kernel.
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.Gram
import FalconQ64.Math.Gram
import FalconQ64.Refine.Scalar

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.Gram

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.Gram FalconQ64.Math.Gram

/-- The Spec view of an extracted twiddle. -/
def twiddleVal (t : preparation.gram_ntt.Twiddle) : Spec.Gram.Twiddle :=
  ⟨t.value.val, t.quotient.val⟩

/-- Shoup-correct twiddle for the modulus `P`. -/
def ShoupOK (P : ℕ) (t : preparation.gram_ntt.Twiddle) : Prop :=
  t.value.val < P ∧ twiddleVal t = shoupTwiddle t.value.val P

/-! ### Value lemmas for 32-bit words -/

theorem u32_lt (x : Std.U32) : x.val < 2 ^ 32 := by
  have := x.hBounds; simpa only [UScalarTy.U32_numBits_eq] using this

theorem u32_wsub_val (x y : Std.U32) :
    (core.num.U32.wrapping_sub x y).val = wrapSub 32 x.val y.val := by
  rw [core.num.U32.wrapping_sub_val_eq]
  unfold wrapSub
  rw [Nat.mod_eq_of_lt (u32_lt y)]
  simp [U32.size, U32.numBits]

theorem u32_wadd_val (x y : Std.U32) :
    (core.num.U32.wrapping_add x y).val = wrapAdd 32 x.val y.val := by
  rw [core.num.U32.wrapping_add_val_eq]; unfold wrapAdd; simp [U32.size, U32.numBits]

theorem u32_wmul_val (x y : Std.U32) :
    (core.num.U32.wrapping_mul x y).val = wrapMul 32 x.val y.val := by
  rw [core.num.U32.wrapping_mul_val_eq]; unfold wrapMul; simp [U32.size, U32.numBits]

theorem q32_val : falcon_scalar.Q.val = 12289 := by unfold falcon_scalar.Q; rfl

theorem fromU32Bool_val (b : Bool) : (core.convert.num.FromU32Bool.from b).val = b.toNat := by
  cases b <;> rfl

theorem fromI32Bool_val (b : Bool) :
    (core.convert.num.FromI32Bool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

theorem asSigned32_bmod (w : ℕ) : asSigned 32 w = Int.bmod w (2 ^ 32) := by
  unfold asSigned; rw [Int.bmod_def]; split_ifs <;> push_cast at * <;> omega

theorem hcast32_val (x : Std.U32) : (UScalar.hcast IScalarTy.I32 x).val = asSigned 32 x.val := by
  rw [UScalar.hcast_val_eq, IScalarTy.I32_numBits_eq, asSigned32_bmod]

theorem hcastU32_val (x : Std.I32) : (IScalar.hcast UScalarTy.U32 x).val = asUnsigned 32 x.val := by
  rw [IScalar.hcast_val_eq, UScalarTy.U32_numBits_eq]; rfl

/-! ### List helpers for loops -/

theorem map_set_range {α β : Type*} (v : α → β) (l : List α) (N j : ℕ) (x : α) (f g : ℕ → β)
    (hl : l.map v = (List.range N).map f) (hj : j < N) (hx : v x = g j)
    (hfg : ∀ k < N, k ≠ j → f k = g k) : (l.set j x).map v = (List.range N).map g := by
  rw [List.map_set, hl]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  split_ifs with h
  · subst h; exact hx
  · simp at h2; exact hfg k h2 (Ne.symm h)

theorem map_getElem_of_eq {α β : Type*} (v : α → β) (l : List α) (N : ℕ) (f : ℕ → β)
    (hl : l.map v = (List.range N).map f) (k : ℕ) (hk : k < l.length) : v l[k] = f k := by
  have h := congrArg (fun m => m[k]?) hl
  have hN : k < N := by have := congrArg List.length hl; simp at this; omega
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_range hN,
    Option.map_some, Option.some.injEq] at h
  exact h

theorem length_of_map_eq {α β : Type*} (v : α → β) (l : List α) (N : ℕ) (f : ℕ → β)
    (hl : l.map v = (List.range N).map f) : l.length = N := by
  have := congrArg List.length hl; simpa using this

/-! ### Tables (proofs) -/

theorem powers_lt (p root k : ℕ) : Spec.Gram.powers p root k < 2 ^ 32 := by
  cases k with
  | zero => simp [Spec.Gram.powers]
  | succ k => simp only [Spec.Gram.powers]; exact Nat.mod_lt _ (by norm_num)

@[step]
theorem shoup_twiddle_triple (value p : Std.U32) (hp : 0 < p.val) :
    preparation.gram_ntt.shoup_twiddle value p ⦃ t =>
      twiddleVal t = Spec.Gram.shoupTwiddle value.val p.val ⦄ := by
  unfold preparation.gram_ntt.shoup_twiddle
  simp only [lift]
  have e1 : value.val % 2 ^ 64 = value.val := Nat.mod_eq_of_lt (by have := u32_lt value; omega)
  have e2 : p.val % 2 ^ 64 = p.val := Nat.mod_eq_of_lt (by have := u32_lt p; omega)
  step as ⟨i1, hi1, _⟩
  step as ⟨i3, hi3⟩
  simp only [twiddleVal, Spec.Gram.shoupTwiddle, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq,
    UScalarTy.U64_numBits_eq, hi3, hi1, e1, e2, Nat.shiftLeft_eq]
  simp [U64.size, U64.numBits]

theorem twiddles_loop0_triple (p root : Std.U32) (hp : 0 < p.val) :
    ∀ (powers : Array Std.U32 2048#usize) (i : Std.Usize), 1 ≤ i.val → i.val ≤ 2048 →
      powers.val.map (·.val) = (List.range 2048).map (fun k => if k < i.val then
        Spec.Gram.powers p.val root.val k else 1) →
      preparation.gram_ntt.twiddles_loop0 p root powers i ⦃ pw =>
        pw.val.map (·.val) = (List.range 2048).map (Spec.Gram.powers p.val root.val) ⦄ := by
  intro powers i hi1 hi2 hpw
  unfold preparation.gram_ntt.twiddles_loop0
  apply loop.spec_decr_nat (fun st : Array Std.U32 2048#usize × Std.Usize => 2048 - st.2.val)
    (fun st => 1 ≤ st.2.val ∧ st.2.val ≤ 2048 ∧ st.1.val.map (·.val) =
      (List.range 2048).map (fun k => if k < st.2.val then Spec.Gram.powers p.val root.val k else 1))
  · rintro ⟨pw, j⟩ ⟨hj1, hj2, hpj⟩
    dsimp only at hj1 hj2 hpj ⊢
    have hlen : pw.val.length = 2048 := length_of_map_eq _ _ _ _ hpj
    unfold preparation.gram_ntt.twiddles_loop0.body
    simp only [lift]
    by_cases hj : j.val < 2048
    · have hjs : j < Slice.len (Array.to_slice pw) := by
        rw [UScalar.lt_equiv, Slice.len_val, Slice.length, Array.val_to_slice, hlen]; exact hj
      rw [bind_ok, if_pos hjs]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hv3 : i3.val = Spec.Gram.powers p.val root.val (j.val - 1) := by
        rw [hi3, map_getElem_of_eq (·.val) pw.val 2048 _ hpj _ (by rw [hlen]; omega), hi2]
        rw [if_pos (by omega)]
      have hm : (UScalar.cast UScalarTy.U64 i3).val * (UScalar.cast UScalarTy.U64 root).val < 2 ^ 64 := by
        simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
        have a1 : i3.val % 2 ^ 64 < 2 ^ 32 := by have := u32_lt i3; omega
        have a2 : root.val % 2 ^ 64 < 2 ^ 32 := by have := u32_lt root; omega
        calc _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' a1 a2
          _ = 2 ^ 64 := by norm_num
      step as ⟨i6, hi6⟩
      step as ⟨i8, hi8⟩
      step as ⟨a, ha⟩
      step as ⟨i10, hi10⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [ha, Array.set_val_eq]
      apply map_set_range (·.val) pw.val 2048 j.val _ _ _ hpj hj
      · simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, UScalarTy.U64_numBits_eq, hi8, hi6,
          hv3, hi10]
        rw [if_pos (by omega)]
        have hj0 : j.val = (j.val - 1) + 1 := by omega
        conv_rhs => rw [hj0]
        rw [Spec.Gram.powers]
        have e3 : root.val % 2 ^ 64 = root.val := Nat.mod_eq_of_lt (by have := u32_lt root; omega)
        have e4 : p.val % 2 ^ 64 = p.val := Nat.mod_eq_of_lt (by have := u32_lt p; omega)
        have e5 : Spec.Gram.powers p.val root.val (j.val - 1) % 2 ^ 64 =
            Spec.Gram.powers p.val root.val (j.val - 1) :=
          Nat.mod_eq_of_lt (lt_trans (powers_lt _ _ _) (by norm_num))
        rw [e3, e4, e5]
      · intro k hk hkj
        rw [hi10]
        by_cases hk' : k < j.val
        · rw [if_pos hk', if_pos (by omega)]
        · rw [if_neg hk', if_neg (by omega)]
    · have hjs : ¬ (j < Slice.len (Array.to_slice pw)) := by
        rw [UScalar.lt_equiv, Slice.len_val, Slice.length, Array.val_to_slice, hlen]; omega
      rw [bind_ok, if_neg hjs, WP.spec_ok]
      show List.map (fun x => x.val) pw.val = List.map (Spec.Gram.powers p.val root.val) (List.range 2048)
      rw [hpj]
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rw [if_pos (by omega)]
  · exact ⟨hi1, hi2, hpw⟩

theorem usize_size_ge : 2 ^ 32 ≤ Usize.size := by
  rw [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq]
  exact Nat.pow_le_pow_right (by norm_num) System.Platform.le_numBits

theorem bitrev10_step (i b : ℕ) :
    (List.range (b + 1)).foldl (fun k bit => (k * 2) ||| (i / 2 ^ bit % 2)) 0 =
      ((List.range b).foldl (fun k bit => (k * 2) ||| (i / 2 ^ bit % 2)) 0 * 2) ||| (i / 2 ^ b % 2) := by
  rw [List.range_succ, List.foldl_append]; rfl

theorem bitfold_lt (i b : ℕ) : (List.range b).foldl (fun k bit => (k * 2) ||| (i / 2 ^ bit % 2)) 0 < 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [bitrev10_step]
    apply Nat.or_lt_two_pow
    · rw [pow_succ]; omega
    · have : i / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have : 2 ≤ 2 ^ (b + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

theorem twiddles_bitloop_triple (i : Std.Usize) :
    ∀ (k : Std.Usize) (bit : Std.I32), 0 ≤ bit.val → bit.val ≤ 10 →
      k.val = (List.range bit.val.toNat).foldl (fun k b => (k * 2) ||| (i.val / 2 ^ b % 2)) 0 →
      preparation.gram_ntt.twiddles_loop1_loop0 i k bit ⦃ r => r.val = Spec.Gram.bitrev10 i.val ⦄ := by
  intro k bit hb0 hb1 hk
  unfold preparation.gram_ntt.twiddles_loop1_loop0
  apply loop.spec_decr_nat (fun st : Std.Usize × Std.I32 => (10 - st.2.val).toNat)
    (fun st => 0 ≤ st.2.val ∧ st.2.val ≤ 10 ∧ st.1.val =
      (List.range st.2.val.toNat).foldl (fun k b => (k * 2) ||| (i.val / 2 ^ b % 2)) 0)
  · rintro ⟨k, b⟩ ⟨h0, h1, hk⟩
    dsimp only at h0 h1 hk ⊢
    unfold preparation.gram_ntt.twiddles_loop1_loop0.body
    simp only [lift]
    by_cases hb : b.val < 10
    · have hbs : b < 10#i32 := by rw [IScalar.lt_equiv]; simpa using hb
      rw [if_pos hbs]
      have hklt : k.val < 2 ^ 10 := by
        rw [hk]
        exact lt_of_lt_of_le (bitfold_lt _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hus := usize_size_ge
      have hnb := System.Platform.le_numBits
      step as ⟨i1, hi1, _⟩ <;> try (simp; omega)
      step as ⟨i2, hi2, _⟩ <;> try (simp; omega)
      step as ⟨b1, hb1⟩ <;> try (simp; omega)
      refine ⟨by omega, by omega, ?_, by omega⟩
      simp only [UScalar.val_or, UScalar.val_and, hi1, hi2]
      rw [show b1.val.toNat = b.val.toNat + 1 by omega, bitrev10_step, ← hk,
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      have h1u : (1#usize : Std.Usize).val = 1 := by simp
      rw [h1u, Nat.and_one_is_mod, Nat.mod_eq_of_lt (by omega), pow_one]
    · have hbs : ¬ (b < 10#i32) := by rw [IScalar.lt_equiv]; simpa using hb
      rw [if_neg hbs, WP.spec_ok]
      show k.val = _
      rw [hk, show b.val.toNat = 10 by omega]
      rfl
  · exact ⟨hb0, hb1, hk⟩

/-- One table entry of the Spec. -/
def tableEntry (p root : ℕ) (inv : Bool) (i : ℕ) : Spec.Gram.Twiddle :=
  Spec.Gram.shoupTwiddle (Spec.Gram.powers p root
    (if inv then (2048 - Spec.Gram.bitrev10 i) &&& 2047 else Spec.Gram.bitrev10 i)) p

theorem bitrev10_lt (i : ℕ) (hi : i < 1024) : Spec.Gram.bitrev10 i < 1024 := by
  rw [Math.Gram.bitrev10_eq i hi]; exact Math.Gram.bitRev_lt 10 i

theorem twiddles_loop1_triple (p root : Std.U32) (inverse : Bool) (hp : 0 < p.val)
    (powers : Array Std.U32 2048#usize)
    (hpw : powers.val.map (·.val) = (List.range 2048).map (Spec.Gram.powers p.val root.val)) :
    ∀ (i : Std.Usize) (result : Array preparation.gram_ntt.Twiddle 1024#usize), i.val ≤ 1024 →
      result.val.map twiddleVal = (List.range 1024).map (fun j => if j < i.val then
        tableEntry p.val root.val inverse j else ⟨0, 0⟩) →
      preparation.gram_ntt.twiddles_loop1 p inverse powers i result ⦃ t =>
        t.val.map twiddleVal = (List.range 1024).map (tableEntry p.val root.val inverse) ⦄ := by
  intro i result hi hres
  have hplen : powers.val.length = 2048 := length_of_map_eq _ _ _ _ hpw
  unfold preparation.gram_ntt.twiddles_loop1
  apply loop.spec_decr_nat
    (fun st : Std.Usize × Array preparation.gram_ntt.Twiddle 1024#usize => 1024 - st.1.val)
    (fun st => st.1.val ≤ 1024 ∧ st.2.val.map twiddleVal = (List.range 1024).map (fun j =>
      if j < st.1.val then tableEntry p.val root.val inverse j else ⟨0, 0⟩))
  · rintro ⟨j, res⟩ ⟨hj1, hres⟩
    dsimp only at hj1 hres ⊢
    have hlen : res.val.length = 1024 := length_of_map_eq _ _ _ _ hres
    unfold preparation.gram_ntt.twiddles_loop1.body
    by_cases hj : j.val < 1024
    · have hjs : j < Slice.len (Array.to_slice res) := by
        rw [UScalar.lt_equiv, Slice.len_val, Slice.length, Array.val_to_slice, hlen]; exact hj
      simp only [lift]
      rw [bind_ok, if_pos hjs]
      have hbr := bitrev10_lt j.val hj
      step with twiddles_bitloop_triple j 0#usize 0#i32 (by simp) (by simp) (by simp) as ⟨k, hk⟩
      cases inverse with
      | false =>
        rw [if_neg (by decide), bind_ok]
        generalize hk1 : k = k1
        have hk1v : k1.val = Spec.Gram.bitrev10 j.val := by rw [← hk1, hk]
        have hk1lt : k1.val < 2048 := by omega
        step as ⟨value, hvalue⟩
        have hvv : value.val = Spec.Gram.powers p.val root.val k1.val := by
          rw [hvalue]; exact map_getElem_of_eq (·.val) powers.val 2048 _ hpw _ (by rw [hplen]; exact hk1lt)
        step as ⟨t, ht⟩
        step as ⟨a, ha⟩
        step as ⟨i2, hi2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [ha, Array.set_val_eq]
        apply map_set_range twiddleVal res.val 1024 j.val _ _ _ hres hj
        · rw [ht, hvv, hk1v]; unfold tableEntry; rw [if_pos (by omega)]; rfl
        · intro m hm hmj
          rw [hi2]
          by_cases hm' : m < j.val
          · rw [if_pos hm', if_pos (by omega)]
          · rw [if_neg hm', if_neg (by omega)]
      | true =>
        rw [if_pos rfl]
        step as ⟨i3, hi3⟩
        generalize hk1 : i3 &&& 2047#usize = k1
        have h2047 : (2047#usize : Std.Usize).val = 2047 := by simp
        have hk1v : k1.val = (2048 - Spec.Gram.bitrev10 j.val) &&& 2047 := by
          rw [← hk1, UScalar.val_and, hi3, hk, h2047]
        have hk1lt : k1.val < 2048 := by
          rw [hk1v]; exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
        step as ⟨value, hvalue⟩
        have hvv : value.val = Spec.Gram.powers p.val root.val k1.val := by
          rw [hvalue]; exact map_getElem_of_eq (·.val) powers.val 2048 _ hpw _ (by rw [hplen]; exact hk1lt)
        step as ⟨t, ht⟩
        step as ⟨a, ha⟩
        step as ⟨i2, hi2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [ha, Array.set_val_eq]
        apply map_set_range twiddleVal res.val 1024 j.val _ _ _ hres hj
        · rw [ht, hvv, hk1v]; unfold tableEntry; rw [if_pos (by omega)]; rfl
        · intro m hm hmj
          rw [hi2]
          by_cases hm' : m < j.val
          · rw [if_pos hm', if_pos (by omega)]
          · rw [if_neg hm', if_neg (by omega)]
    · have hjs : ¬ (j < Slice.len (Array.to_slice res)) := by
        rw [UScalar.lt_equiv, Slice.len_val, Slice.length, Array.val_to_slice, hlen]; omega
      simp only [lift]
      rw [bind_ok, if_neg hjs, WP.spec_ok]
      show List.map twiddleVal res.val = _
      rw [hres]
      apply List.map_congr_left
      intro m hm
      rw [List.mem_range] at hm
      rw [if_pos (by omega)]
  · exact ⟨hi, hres⟩

theorem twiddles_triple (p root : Std.U32) (inverse : Bool) (hp : 0 < p.val) :
    preparation.gram_ntt.twiddles p root inverse ⦃ t =>
      t.val.map twiddleVal = Spec.Gram.twiddles p.val root.val inverse ⦄ := by
  unfold preparation.gram_ntt.twiddles
  have h0 : (Array.repeat 2048#usize 1#u32).val.map (·.val) = (List.range 2048).map
      (fun k => if k < (1#usize : Std.Usize).val then Spec.Gram.powers p.val root.val k else 1) := by
    have e2048 : (2048#usize : Std.Usize).val = 2048 := by simp
    have e1 : (1#usize : Std.Usize).val = 1 := by simp
    rw [Array.repeat_val, e2048, List.map_replicate, e1]
    apply List.ext_getElem (by simp only [List.length_replicate, List.length_map, List.length_range])
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_replicate, List.getElem_range]
    split_ifs with hk
    · have : k = 0 := by omega
      subst this; rfl
    · rfl
  step with twiddles_loop0_triple p root hp _ 1#usize (by simp) (by simp) h0 as ⟨pw, hpw⟩
  have h1 : (Array.repeat 1024#usize ({ value := 0#u32, quotient := 0#u32 } : preparation.gram_ntt.Twiddle)).val.map
      twiddleVal = (List.range 1024).map (fun j => if j < (0#usize : Std.Usize).val then
        tableEntry p.val root.val inverse j else ⟨0, 0⟩) := by
    have e1024 : (1024#usize : Std.Usize).val = 1024 := by simp
    have e0 : (0#usize : Std.Usize).val = 0 := by simp
    rw [Array.repeat_val, e1024, List.map_replicate, e0]
    apply List.ext_getElem (by simp only [List.length_replicate, List.length_map, List.length_range])
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_replicate, List.getElem_range]
    rfl
  apply WP.spec_mono (twiddles_loop1_triple p root inverse hp pw hpw 0#usize _ (by simp) h1)
  intro t ht
  rw [ht]
  rfl

/-! ### Residue words -/

@[step]
theorem reduce_triple (x p : Std.U32) :
    preparation.gram_ntt.reduce x p ⦃ r => r.val = Spec.Gram.reduce x.val p.val ⦄ := by
  unfold preparation.gram_ntt.reduce
  simp only [lift]
  step as ⟨i, hi, _⟩
  simp only [WP.spec_ok, u32_wadd_val, u32_wsub_val, UScalar.val_and, hi, Nat.shiftRight_eq_div_pow]
  rfl

@[step]
theorem product_triple (P x : Std.U32) (t : preparation.gram_ntt.Twiddle) :
    preparation.gram_ntt.product P x t ⦃ r => r.val = Spec.Gram.product P.val x.val (twiddleVal t) ⦄ := by
  unfold preparation.gram_ntt.product
  simp only [lift]
  have hx := u32_lt x
  have hq := u32_lt t.quotient
  have hm : x.val * t.quotient.val < 2 ^ 64 := by
    calc x.val * t.quotient.val < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hq
      _ = 2 ^ 64 := by norm_num
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3, _⟩
  simp only [WP.spec_ok, u32_wsub_val, u32_wmul_val, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq,
    UScalarTy.U64_numBits_eq, hi3, hi2, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (lt_trans hx (by norm_num : (2:ℕ) ^ 32 < 2 ^ 64)),
    Nat.mod_eq_of_lt (lt_trans hq (by norm_num : (2:ℕ) ^ 32 < 2 ^ 64))]
  rfl

@[step]
theorem canonical_triple (P x : Std.U32) (hP : 2 * P.val < 2 ^ 32) :
    preparation.gram_ntt.canonical P x ⦃ r => r.val = Spec.Gram.canonical P.val x.val ⦄ := by
  unfold preparation.gram_ntt.canonical
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [hi2, hi1, hi]; rfl

/-- Range facts behind the plain `+ -` of the butterflies. -/
private theorem reduce_lt (x P : ℕ) (hP : P ≤ 2 ^ 30) (hx : x < 4 * P) :
    Spec.Gram.reduce x (2 * P) < 2 * P := by
  have h30 : (2:ℕ) ^ 30 = 1073741824 := by norm_num
  have h31 : (2:ℕ) ^ 31 = 2147483648 := by norm_num
  rw [h30] at hP
  rw [Math.Gram.reduce_eq x (2 * P) (by rw [h31]; omega) (by omega)]
  split_ifs <;> omega

private theorem product_lt (P y : ℕ) (t : preparation.gram_ntt.Twiddle) (hP : P ≤ 2 ^ 30)
    (ht : ShoupOK P t) (hy : y < 2 ^ 32) : Spec.Gram.product P y (twiddleVal t) < 2 * P := by
  have h30 : (2:ℕ) ^ 30 = 1073741824 := by norm_num
  have h32 : (2:ℕ) ^ 32 = 4294967296 := by norm_num
  rw [h30] at hP
  rw [ht.2]
  exact (Math.Gram.product_spec P y t.value.val ht.1 (by rw [h32]; omega) hy).1

@[step]
theorem forward_butterfly_triple (P x y : Std.U32) (t : preparation.gram_ntt.Twiddle)
    (hP : P.val ≤ 2 ^ 30) (ht : ShoupOK P.val t) (hx : x.val < 4 * P.val) :
    preparation.gram_ntt.forward_butterfly P x y t ⦃ r =>
      (r.1.val, r.2.val) = Spec.Gram.forwardButterfly P.val x.val y.val (twiddleVal t) ⦄ := by
  have h30 : (2:ℕ) ^ 30 = 1073741824 := by norm_num
  unfold preparation.gram_ntt.forward_butterfly
  step as ⟨i, hi⟩
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  have hu' := reduce_lt x.val P.val hP hx
  have hv' := product_lt P.val y.val t hP ht (u32_lt y)
  rw [← hi] at hu'
  rw [← hu] at hu'
  rw [← hv] at hv'
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  simp only [WP.spec_ok, hi1, hi2, hi3, hu, hv, hi]
  rfl

@[step]
theorem inverse_butterfly_triple (P x y : Std.U32) (t : preparation.gram_ntt.Twiddle)
    (hP : P.val ≤ 2 ^ 30) (ht : ShoupOK P.val t) (hx : x.val < 4 * P.val) (hy : y.val < 4 * P.val) :
    preparation.gram_ntt.inverse_butterfly P x y t ⦃ r =>
      (r.1.val, r.2.val) = Spec.Gram.inverseButterfly P.val x.val y.val (twiddleVal t) ⦄ := by
  have h30 : (2:ℕ) ^ 30 = 1073741824 := by norm_num
  unfold preparation.gram_ntt.inverse_butterfly
  step as ⟨i, hi⟩
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  have hu' := reduce_lt x.val P.val hP hx
  have hv' := reduce_lt y.val P.val hP hy
  rw [← hi, ← hu] at hu'
  rw [← hi, ← hv] at hv'
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  simp only [WP.spec_ok, hi1, hi4, hi3, hi2, hu, hv, hi]
  rfl

@[step]
theorem dot_triple (M x y u v : Std.U32) (hM : 0 < M.val) (hb : x.val * y.val + u.val * v.val < 2 ^ 64) :
    preparation.gram_ntt.dot M x y u v ⦃ r => r.val = Spec.Gram.dot M.val x.val y.val u.val v.val ⦄ := by
  unfold preparation.gram_ntt.dot
  simp only [lift]
  have e : ∀ z : Std.U32, z.val % 2 ^ 64 = z.val := fun z => Nat.mod_eq_of_lt (by have := u32_lt z; omega)
  step as ⟨i2, hi2⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i8, hi8⟩
  simp only [WP.spec_ok, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, UScalarTy.U64_numBits_eq, hi8, hi6,
    hi5, hi2, e]
  rfl

@[step]
theorem q_product_triple (x h : Std.U32) (hxh : x.val * h.val < 2 ^ 32) :
    preparation.gram_ntt.q_product x h ⦃ r => r.val = Spec.Gram.qProduct x.val h.val ⦄ := by
  unfold preparation.gram_ntt.q_product
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  · rw [q32_val]; norm_num
  rw [hr, hi, q32_val]; rfl

@[step]
theorem centered_triple (P r : Std.U32) (hP : P.val < 2 ^ 31) (hr : r.val < P.val) :
    preparation.gram_ntt.centered P r ⦃ v => v.val = Spec.Gram.centered P.val r.val ⦄ := by
  unfold preparation.gram_ntt.centered
  simp only [lift]
  have hPs : asSigned 32 P.val = P.val := by
    unfold asSigned; rw [Nat.mod_eq_of_lt (by omega), if_pos (by norm_num; omega)]
  have hrs : asSigned 32 r.val = r.val := by
    unfold asSigned; rw [Nat.mod_eq_of_lt (by omega), if_pos (by norm_num; omega)]
  have hmin : (I32.min : ℤ) = -2147483648 := by simp [I32.min, I32.numBits]
  have hmax : (I32.max : ℤ) = 2147483647 := by simp [I32.max, I32.numBits]
  step as ⟨i1, hi1⟩
  have hb : (core.convert.num.FromI32Bool.from (decide (r > i1))).val =
      if r.val > P.val / 2 then 1 else 0 := by
    rw [fromI32Bool_val]; simp [UScalar.lt_equiv, hi1]
  have hPc : (UScalar.hcast IScalarTy.I32 P).val = P.val := by rw [hcast32_val, hPs]
  have hrc : (UScalar.hcast IScalarTy.I32 r).val = r.val := by rw [hcast32_val, hrs]
  step as ⟨i4, hi4⟩ <;> try (simp only [hmin, hmax, hb, hPc]; split_ifs <;> omega)
  step as ⟨v, hv⟩ <;> try (simp only [hmin, hmax, hrc, hi4, hb, hPc]; split_ifs <;> omega)
  rw [hv, hrc, hi4, hb, hPc]
  unfold Spec.Gram.centered
  rw [hPs, hrs]

/-! ### Tables -/

theorem IGM_spec :
    ∃ t, preparation.gram_ntt.IGM = ok t ∧ t.val.map twiddleVal = Spec.Gram.IGM := by
  unfold preparation.gram_ntt.IGM
  obtain ⟨t, ht, hv⟩ := exists_ok_of_spec (twiddles_triple falcon_scalar.Q 7#u32 true (by rw [q32_val]; norm_num))
  refine ⟨t, ht, ?_⟩
  rw [hv, q32_val]
  rfl

theorem Q_SQUARED_spec : preparation.gram_ntt.Q_SQUARED = ok 151019521#u32 := by
  have h : (falcon_scalar.Q * falcon_scalar.Q : Result Std.U32) ⦃ r => r.val = 151019521 ⦄ := by
    step as ⟨r, hr⟩
    · rw [q32_val]; simp [U32.max, U32.numBits]
    rw [hr, q32_val]
  obtain ⟨r, hr, hv⟩ := exists_ok_of_spec h
  unfold preparation.gram_ntt.Q_SQUARED
  rw [hr]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hv]; rfl

theorem LIFTED_spec :
    ∃ t, preparation.gram_ntt.LIFTED = ok t ∧ t.val.map twiddleVal = Spec.Gram.LIFTED := by
  unfold preparation.gram_ntt.LIFTED
  rw [Q_SQUARED_spec, bind_ok]
  obtain ⟨t, ht, hv⟩ := exists_ok_of_spec (twiddles_triple 151019521#u32 40652019#u32 false (by simp))
  exact ⟨t, ht, by rw [hv]; rfl⟩

theorem LIFTED_INV_spec :
    ∃ t, preparation.gram_ntt.LIFTED_INV = ok t ∧
      t.val.map twiddleVal = Spec.Gram.LIFTED_INV := by
  unfold preparation.gram_ntt.LIFTED_INV
  rw [Q_SQUARED_spec, bind_ok]
  obtain ⟨t, ht, hv⟩ := exists_ok_of_spec (twiddles_triple 151019521#u32 40652019#u32 true (by simp))
  exact ⟨t, ht, by rw [hv]; rfl⟩

/-! ### Stages (proofs) -/

@[step]
theorem butterfly_triple (P : Std.U32) (inverse : Bool) (x y : Std.U32) (t : preparation.gram_ntt.Twiddle)
    (hP : P.val ≤ 2 ^ 30) (ht : ShoupOK P.val t) (hx : x.val < 4 * P.val) (hy : y.val < 4 * P.val) :
    preparation.gram_ntt.butterfly P inverse x y t ⦃ r =>
      (r.1.val, r.2.val) = Spec.Gram.butterfly P.val inverse x.val y.val (twiddleVal t) ⦄ := by
  unfold preparation.gram_ntt.butterfly Spec.Gram.butterfly
  cases inverse
  · rw [if_neg (by decide)]
    exact forward_butterfly_triple P x y t hP ht hx
  · rw [if_pos rfl]
    exact inverse_butterfly_triple P x y t hP ht hx hy

theorem blockLoop_unfold (P : ℕ) (inv : Bool) (t : Spec.Gram.Twiddle) (count : ℕ) (lo hi : List ℕ)
    (j : ℕ) (hj : j < count) :
    Spec.Gram.blockLoop P inv t count lo hi j =
      Spec.Gram.blockLoop P inv t count
        (lo.set j (Spec.Gram.butterfly P inv (lo.getD j 0) (hi.getD j 0) t).1)
        (hi.set j (Spec.Gram.butterfly P inv (lo.getD j 0) (hi.getD j 0) t).2) (j + 1) := by
  rw [Spec.Gram.blockLoop, dif_pos hj]

theorem blockLoop_done (P : ℕ) (inv : Bool) (t : Spec.Gram.Twiddle) (count : ℕ) (lo hi : List ℕ)
    (j : ℕ) (hj : ¬ j < count) : Spec.Gram.blockLoop P inv t count lo hi j = (lo, hi) := by
  rw [Spec.Gram.blockLoop, dif_neg hj]

theorem getD_map_val (l : List Std.U32) (j : ℕ) (hj : j < l.length) :
    (l.map (·.val)).getD j 0 = (l[j]).val := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

theorem butterfly_block_loop_triple (P : Std.U32) (inverse : Bool) (t : preparation.gram_ntt.Twiddle)
    (hP : P.val ≤ 2 ^ 30) (ht : ShoupOK P.val t) (count : Std.Usize) (target : List ℕ × List ℕ) :
    ∀ (lo hi : Slice Std.U32) (j : Std.Usize), count.val ≤ lo.length → count.val ≤ hi.length →
      (∀ m, j.val ≤ m → m < count.val → (lo.val.map (·.val)).getD m 0 < 4 * P.val ∧
        (hi.val.map (·.val)).getD m 0 < 4 * P.val) →
      Spec.Gram.blockLoop P.val inverse (twiddleVal t) count.val (lo.val.map (·.val))
        (hi.val.map (·.val)) j.val = target →
      preparation.gram_ntt.butterfly_block_loop P inverse lo hi t count j ⦃ r =>
        (r.1.val.map (·.val), r.2.val.map (·.val)) = target ∧ r.1.length = lo.length ∧
          r.2.length = hi.length ⦄ := by
  intro lo hi j hlo hhi hb htg
  unfold preparation.gram_ntt.butterfly_block_loop
  apply loop.spec_decr_nat (fun st : Slice Std.U32 × Slice Std.U32 × Std.Usize => count.val - st.2.2.val)
    (fun st => count.val ≤ st.1.length ∧ count.val ≤ st.2.1.length ∧ st.1.length = lo.length ∧
      st.2.1.length = hi.length ∧
      (∀ m, st.2.2.val ≤ m → m < count.val → (st.1.val.map (·.val)).getD m 0 < 4 * P.val ∧
        (st.2.1.val.map (·.val)).getD m 0 < 4 * P.val) ∧
      Spec.Gram.blockLoop P.val inverse (twiddleVal t) count.val (st.1.val.map (·.val))
        (st.2.1.val.map (·.val)) st.2.2.val = target)
  · rintro ⟨l, h, k⟩ ⟨hl, hh, hl', hh', hbk, htk⟩
    dsimp only at hl hh hl' hh' hbk htk ⊢
    unfold preparation.gram_ntt.butterfly_block_loop.body
    by_cases hk : k.val < count.val
    · rw [if_pos (by rw [UScalar.lt_equiv]; exact hk)]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have hxv : x.val = (l.val.map (·.val)).getD k.val 0 := by
        rw [hx, getD_map_val _ _ (by unfold Slice.length at hl; omega)]
      have hyv : y.val = (h.val.map (·.val)).getD k.val 0 := by
        rw [hy, getD_map_val _ _ (by unfold Slice.length at hh; omega)]
      obtain ⟨b1, b2⟩ := hbk k.val le_rfl hk
      step with butterfly_triple P inverse x y t hP ht (by rw [hxv]; exact b1) (by rw [hyv]; exact b2)
        as ⟨u, v, huv⟩
      step as ⟨l1, hl1⟩
      step as ⟨h1, hh1⟩
      step as ⟨k1, hk1⟩
      have hset : ∀ (s : Slice Std.U32) (w : Std.U32), (s.set k w).val.map (·.val) =
          (s.val.map (·.val)).set k.val w.val := by
        intro s w; rw [Slice.set_val_eq, List.map_set]
      have hlenset : ∀ (s : Slice Std.U32) (w : Std.U32), (s.set k w).length = s.length := by
        intro s w; exact Slice.set_length s k w
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hl1, hlenset]; exact hl
      · rw [hh1, hlenset]; exact hh
      · rw [hl1, hlenset]; exact hl'
      · rw [hh1, hlenset]; exact hh'
      · intro m hm1 hm2
        rw [hl1, hh1, hset, hset]
        have hm : m ≠ k.val := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hm, if_false]
        have := hbk m (by omega) hm2
        simpa only [List.getD_eq_getElem?_getD] using this
      · rw [hl1, hh1, hset, hset, hk1, ← htk, blockLoop_unfold _ _ _ _ _ _ _ hk]
        rw [← hxv, ← hyv, ← huv]
    · rw [if_neg (by rw [UScalar.lt_equiv]; exact hk), WP.spec_ok]
      refine ⟨?_, hl', hh'⟩
      rw [← htk, blockLoop_done _ _ _ _ _ _ _ hk]
  · exact ⟨hlo, hhi, rfl, rfl, hb, htg⟩

@[step]
theorem butterfly_block_triple (P : Std.U32) (inverse : Bool) (lo hi : Slice Std.U32)
    (t : preparation.gram_ntt.Twiddle) (hP : P.val ≤ 2 ^ 30) (ht : ShoupOK P.val t)
    (hb : ∀ m, (lo.val.map (·.val)).getD m 0 < 4 * P.val)
    (hb' : ∀ m, (hi.val.map (·.val)).getD m 0 < 4 * P.val) :
    preparation.gram_ntt.butterfly_block P inverse lo hi t ⦃ r =>
      (r.1.val.map (·.val), r.2.val.map (·.val)) =
        Spec.Gram.butterflyBlock P.val inverse (lo.val.map (·.val)) (hi.val.map (·.val)) (twiddleVal t) ∧
      r.1.length = lo.length ∧ r.2.length = hi.length ⦄ := by
  unfold preparation.gram_ntt.butterfly_block
  simp only [lift]
  have hc : (core.cmp.impls.OrdUsize.min (Slice.len lo) (Slice.len hi)).val =
      min lo.length hi.length := by
    rw [core.cmp.impls.OrdUsize.min_val, Slice.len_val, Slice.len_val]
  rw [bind_ok]
  apply butterfly_block_loop_triple P inverse t hP ht _
    (Spec.Gram.butterflyBlock P.val inverse (lo.val.map (·.val)) (hi.val.map (·.val)) (twiddleVal t))
    lo hi 0#usize
    (by rw [hc]; exact Nat.min_le_left _ _) (by rw [hc]; exact Nat.min_le_right _ _)
    (fun m _ _ => ⟨hb m, hb' m⟩)
  unfold Spec.Gram.butterflyBlock
  rw [hc]
  have h0 : (0#usize : Std.Usize).val = 0 := by simp
  rw [h0]
  simp only [Slice.length, List.length_map]

theorem stageLoop_unfold (P : ℕ) (inv : Bool) (table : List Spec.Gram.Twiddle) (m len half : ℕ)
    (done rem : List ℕ) (i : ℕ) (hi : i < m) :
    Spec.Gram.stageLoop P inv table m len half done rem i =
      Spec.Gram.stageLoop P inv table m len half
        (done ++ ((Spec.Gram.butterflyBlock P inv ((rem.take len).take half) ((rem.take len).drop half)
          (table.getD (m + i) ⟨0, 0⟩)).1 ++ (Spec.Gram.butterflyBlock P inv ((rem.take len).take half)
          ((rem.take len).drop half) (table.getD (m + i) ⟨0, 0⟩)).2)) (rem.drop len) (i + 1) := by
  rw [Spec.Gram.stageLoop, dif_pos hi]

theorem stageLoop_done (P : ℕ) (inv : Bool) (table : List Spec.Gram.Twiddle) (m len half : ℕ)
    (done rem : List ℕ) (i : ℕ) (hi : ¬ i < m) :
    Spec.Gram.stageLoop P inv table m len half done rem i = done ++ rem := by
  rw [Spec.Gram.stageLoop, dif_neg hi]

theorem getD_take_lt (l : List ℕ) (n k : ℕ) (hk : k < n) : (l.take n).getD k 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hk]

theorem getD_take_ge (l : List ℕ) (n k : ℕ) (hk : n ≤ k) : (l.take n).getD k 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, show ¬ k < n by omega]

theorem getD_drop' (l : List ℕ) (n k : ℕ) : (l.drop n).getD k 0 = l.getD (n + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem transform_stage_loop_triple (P : Std.U32) (inverse : Bool)
    (table : Slice preparation.gram_ntt.Twiddle) (m len half : Std.Usize)
    (hP : P.val ≤ 2 ^ 30) (htw : ∀ t ∈ table.val, ShoupOK P.val t) (htab : 2 * m.val ≤ table.length)
    (hhalf : half.val ≤ len.val) (target : List ℕ) :
    ∀ (back : Slice Std.U32 → Slice Std.U32) (rem : Slice Std.U32) (i : Std.Usize) (done : List ℕ),
      (∀ s : Slice Std.U32, s.length = rem.length → (back s).val.map (·.val) = done ++ s.val.map (·.val)) →
      (m.val - i.val) * len.val ≤ rem.length → i.val ≤ m.val →
      (∀ k, (rem.val.map (·.val)).getD k 0 < 4 * P.val) →
      Spec.Gram.stageLoop P.val inverse (table.val.map twiddleVal) m.val len.val half.val done
        (rem.val.map (·.val)) i.val = target →
      preparation.gram_ntt.transform_stage_loop P inverse back rem table m len half i ⦃ r =>
        r.val.map (·.val) = target ⦄ := by
  intro back rem i done hback hlen hi hb htg
  unfold preparation.gram_ntt.transform_stage_loop
  apply loop.spec_decr_nat
    (fun st : (Slice Std.U32 → Slice Std.U32) × Slice Std.U32 × Std.Usize => m.val - st.2.2.val)
    (fun st => ∃ dn : List ℕ,
      (∀ s : Slice Std.U32, s.length = st.2.1.length → (st.1 s).val.map (·.val) = dn ++ s.val.map (·.val)) ∧
      (m.val - st.2.2.val) * len.val ≤ st.2.1.length ∧ st.2.2.val ≤ m.val ∧
      (∀ k, (st.2.1.val.map (·.val)).getD k 0 < 4 * P.val) ∧
      Spec.Gram.stageLoop P.val inverse (table.val.map twiddleVal) m.val len.val half.val dn
        (st.2.1.val.map (·.val)) st.2.2.val = target)
  · rintro ⟨bk, rm, j⟩ ⟨dn, hbk, hln, hj, hbr, htk⟩
    dsimp only at hbk hln hj hbr htk ⊢
    unfold preparation.gram_ntt.transform_stage_loop.body
    by_cases hjm : j.val < m.val
    · rw [if_pos (by rw [UScalar.lt_equiv]; exact hjm)]
      have hlen1 : len.val ≤ rm.length := by
        have : 1 ≤ m.val - j.val := by omega
        nlinarith
      step as ⟨blk, tl, bk1, hb1, hb2, hb3, hb4, hb5⟩
      step as ⟨lo, hi', bk2, hc1, hc2, hc3, hc4, hc5⟩
      have hmi : m.val + j.val < table.length := by omega
      step as ⟨i1, hi1⟩
      step as ⟨t, ht⟩
      have htok : ShoupOK P.val t := by
        rw [ht]; exact htw _ (List.getElem_mem _)
      have hP0 : 0 < P.val := lt_of_le_of_lt (Nat.zero_le _) htok.1
      have hblo : ∀ k, (lo.val.map (·.val)).getD k 0 < 4 * P.val := by
        intro k
        rw [hc3, hb3, List.map_take, List.map_take]
        by_cases hk : k < half.val
        · rw [getD_take_lt _ _ _ hk, getD_take_lt _ _ _ (by omega)]; exact hbr k
        · rw [getD_take_ge _ _ _ (by omega)]; omega
      have hbhi : ∀ k, (hi'.val.map (·.val)).getD k 0 < 4 * P.val := by
        intro k
        rw [hc4, hb3, List.map_drop, List.map_take, getD_drop']
        by_cases hk : half.val + k < len.val
        · rw [getD_take_lt _ _ _ hk]; exact hbr _
        · rw [getD_take_ge _ _ _ (by omega)]; omega
      step with butterfly_block_triple P inverse lo hi' t hP htok hblo hbhi as ⟨lo1, hi1', hd1, hd2, hd3⟩
      step as ⟨j1, hj1⟩
      refine ⟨⟨dn ++ (lo1.val.map (·.val) ++ hi1'.val.map (·.val)), ?_, ?_, by omega, ?_, ?_⟩, by omega⟩
      · intro s hs
        have hl1 : (bk2 (lo1, hi1')).length = blk.length ∧
            (bk2 (lo1, hi1')).val = lo1.val ++ hi1'.val := by
          obtain ⟨e1, e2⟩ := hc5 lo1 hi1' (by rw [hd2, hc1]) (by rw [hd3, hc2])
          exact ⟨e2, e1⟩
        obtain ⟨e1, e2⟩ := hb5 (bk2 (lo1, hi1')) s (by rw [hl1.1, hb1]) (by rw [hs, hb2])
        rw [hbk _ e2, e1, hl1.2]
        simp only [List.map_append, List.append_assoc]
      · rw [hb2, hj1]
        have : m.val - (j.val + 1) = m.val - j.val - 1 := by omega
        rw [this, Nat.sub_mul, one_mul]
        omega
      · intro k
        rw [hb4, List.map_drop, getD_drop']; exact hbr _
      · rw [← htk, stageLoop_unfold _ _ _ _ _ _ _ _ _ hjm, hj1, hb4, List.map_drop]
        have htv : (table.val.map twiddleVal).getD (m.val + j.val) ⟨0, 0⟩ = twiddleVal t := by
          unfold Slice.length at hmi
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, ← hi1,
            List.getElem?_eq_getElem (by rw [hi1]; exact hmi), Option.map_some, Option.getD_some, ht]
        rw [htv]
        have hlo' : lo.val.map (·.val) = ((rm.val.map (·.val)).take len.val).take half.val := by
          rw [hc3, hb3, List.map_take, List.map_take]
        have hhi' : hi'.val.map (·.val) = ((rm.val.map (·.val)).take len.val).drop half.val := by
          rw [hc4, hb3, List.map_drop, List.map_take]
        rw [← hlo', ← hhi', ← hd1]
    · rw [if_neg (by rw [UScalar.lt_equiv]; exact hjm), WP.spec_ok]
      show (bk rm).val.map (·.val) = target
      rw [hbk rm rfl, ← htk, stageLoop_done _ _ _ _ _ _ _ _ _ hjm]
  · exact ⟨done, hback, hlen, hi, hb, htg⟩

theorem blockLoop_len (P : ℕ) (inv : Bool) (t : Spec.Gram.Twiddle) (count : ℕ) :
    ∀ k j (lo hi : List ℕ), count - j = k →
      (Spec.Gram.blockLoop P inv t count lo hi j).1.length = lo.length ∧
      (Spec.Gram.blockLoop P inv t count lo hi j).2.length = hi.length := by
  intro k
  induction k with
  | zero => intro j lo hi hk; rw [blockLoop_done _ _ _ _ _ _ _ (by omega)]; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro j lo hi hk
    rw [blockLoop_unfold _ _ _ _ _ _ _ (by omega)]
    obtain ⟨h1, h2⟩ := ih (j + 1) _ _ (by omega)
    rw [h1, h2, List.length_set, List.length_set]; exact ⟨rfl, rfl⟩

theorem stageLoop_len (P : ℕ) (inv : Bool) (table : List Spec.Gram.Twiddle) (m len half : ℕ) :
    ∀ k i (done rem : List ℕ), m - i = k →
      (Spec.Gram.stageLoop P inv table m len half done rem i).length = done.length + rem.length := by
  intro k
  induction k with
  | zero => intro i done rem hk; rw [stageLoop_done _ _ _ _ _ _ _ _ _ (by omega), List.length_append]
  | succ k ih =>
    intro i done rem hk
    rw [stageLoop_unfold _ _ _ _ _ _ _ _ _ (by omega), ih (i + 1) _ _ (by omega)]
    unfold Spec.Gram.butterflyBlock
    obtain ⟨h1, h2⟩ := blockLoop_len P inv (table.getD (m + i) ⟨0, 0⟩)
      (min ((rem.take len).take half).length ((rem.take len).drop half).length) _ 0
      ((rem.take len).take half) ((rem.take len).drop half) rfl
    simp only [List.length_append, List.length_take, List.length_drop] at h1 h2 ⊢
    omega

theorem transformStage_length (P : ℕ) (inv : Bool) (a : List ℕ) (table : List Spec.Gram.Twiddle) (m : ℕ) :
    (Spec.Gram.transformStage P inv a table m).length = a.length := by
  unfold Spec.Gram.transformStage
  rw [stageLoop_len _ _ _ _ _ _ _ 0 [] a rfl]; simp

theorem transform_stage_triple (P : Std.U32) (inverse : Bool) (a : Slice Std.U32)
    (table : Slice preparation.gram_ntt.Twiddle) (m : Std.Usize)
    (hP : P.val ≤ 2 ^ 30) (hm : 0 < m.val) (htab : 2 * m.val ≤ table.length)
    (htw : ∀ t ∈ table.val, ShoupOK P.val t) (ha : ∀ k, (a.val.map (·.val)).getD k 0 < 4 * P.val) :
    preparation.gram_ntt.transform_stage P inverse a table m ⦃ r =>
      r.val.map (·.val) = Spec.Gram.transformStage P.val inverse (a.val.map (·.val))
        (table.val.map twiddleVal) m.val ∧ r.length = a.length ⦄ := by
  unfold preparation.gram_ntt.transform_stage
  step as ⟨len, hlen⟩
  step as ⟨half, hhalf⟩
  have hlen' : len.val = a.length / m.val := by rw [hlen, Slice.len_val]
  apply WP.spec_mono (transform_stage_loop_triple P inverse table m len half hP htw htab
    (by rw [hhalf]; omega) _ (fun s => s) a 0#usize [] (fun s _ => by simp) (by
      rw [show (0#usize : Std.Usize).val = 0 by simp, Nat.sub_zero, hlen', mul_comm]
      exact Nat.div_mul_le_self _ _) (by simp) ha rfl)
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [hr]
    unfold Spec.Gram.transformStage
    simp only [List.length_map]
    rw [hlen', hhalf, hlen', show (0#usize : Std.Usize).val = 0 by simp]
  · have := congrArg List.length hr
    simp only [List.length_map] at this
    rw [Slice.length, this, stageLoop_len _ _ _ _ _ _ _ _ _ _ rfl, List.length_nil, Nat.zero_add,
      List.length_map]

/-! ### Transforms (proofs) -/

theorem getD_map_lt (l : List Std.U32) (B : ℕ) (hB : 0 < B) (h : ∀ x ∈ l, x.val < B) (k : ℕ) :
    (l.map (·.val)).getD k 0 < B := by
  by_cases hk : k < l.length
  · rw [getD_map_val l k hk]; exact h _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; simpa using hB

theorem mem_lt_of_getD (l : List Std.U32) (B : ℕ) (h : ∀ k, (l.map (·.val)).getD k 0 < B) :
    ∀ x ∈ l, x.val < B := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have := h k
  rwa [getD_map_val l k hk] at this

theorem list_eq_range_getD_gen {α : Type*} (l : List α) (d : α) :
    l = (List.range l.length).map (fun k => l.getD k d) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem getD_map_val' (l : List Std.I8) (j : ℕ) (hj : j < l.length) :
    (l.map (·.val)).getD j 0 = (l[j]).val := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

theorem list_eq_range_getD (l : List ℕ) : l = (List.range l.length).map (fun k => l.getD k 0) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem tables_shoupOK (p root : ℕ) (inv : Bool) (hp : 1 < p) (hp32 : p ≤ 2 ^ 32)
    (tab : List preparation.gram_ntt.Twiddle)
    (htab : tab.map twiddleVal = Spec.Gram.twiddles p root inv) :
    ∀ t ∈ tab, ShoupOK p t := by
  intro t ht
  have hm : twiddleVal t ∈ Spec.Gram.twiddles p root inv := by
    rw [← htab]; exact List.mem_map_of_mem ht
  unfold Spec.Gram.twiddles at hm
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hm
  dsimp only at hi
  set e := (if inv = true then (2048 - Spec.Gram.bitrev10 i) &&& 2047 else Spec.Gram.bitrev10 i) with he
  have hv : t.value.val = Spec.Gram.powers p root e := by
    have := congrArg Spec.Gram.Twiddle.value hi
    simp only [twiddleVal, Spec.Gram.shoupTwiddle] at this
    exact this.symm
  refine ⟨?_, ?_⟩
  · rw [hv, Math.Gram.powers_eq p root _ hp hp32]; exact Nat.mod_lt _ (by omega)
  · rw [hv]; exact hi.symm

theorem forwardLoop_fuel (P : ℕ) (tab : List Spec.Gram.Twiddle) (d : ℕ) :
    ∀ k s fuel (a : List ℕ), d - s = k → s ≤ d → a.length = 2 ^ d → k ≤ fuel →
      Spec.Gram.forwardLoop P tab fuel a (2 ^ s) = Spec.Gram.forwardLoop P tab k a (2 ^ s) := by
  intro k
  induction k with
  | zero =>
    intro s fuel a hk hs ha hf
    have : s = d := by omega
    subst this
    cases fuel with
    | zero => rfl
    | succ f => simp only [Spec.Gram.forwardLoop]; rw [if_neg (by omega)]
  | succ k ih =>
    intro s fuel a hk hs ha hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlt : 2 ^ s < a.length := by rw [ha]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    simp only [Spec.Gram.forwardLoop]
    rw [if_pos hlt, if_pos hlt, show 2 ^ s * 2 = 2 ^ (s + 1) by ring,
      ih (s + 1) f _ (by omega) (by omega) (by rw [transformStage_length, ha]) (by omega),
      ih (s + 1) k _ (by omega) (by omega) (by rw [transformStage_length, ha]) le_rfl]

theorem twiddleVal_mem_shoupOK_IGM (igm : Array preparation.gram_ntt.Twiddle 1024#usize)
    (higmv : igm.val.map twiddleVal = Spec.Gram.IGM) :
    ∀ t ∈ (Array.to_slice igm).val, ShoupOK (12289#u32 : Std.U32).val t := by
  intro t ht
  rw [Array.val_to_slice] at ht
  have h12 : (12289#u32 : Std.U32).val = 12289 := by simp
  rw [h12]
  exact tables_shoupOK Spec.Gram.Q Spec.Gram.qRoot true (by norm_num [Spec.Gram.Q])
    (by norm_num [Spec.Gram.Q]) igm.val higmv t ht

theorem inverse_loop0_triple (igm : Array preparation.gram_ntt.Twiddle 1024#usize)
    (higm : preparation.gram_ntt.IGM = ok igm) (higmv : igm.val.map twiddleVal = Spec.Gram.IGM)
    (d : ℕ) (hd : d ≤ 10) (target : List ℕ) :
    ∀ (a : Slice Std.U32) (m : Std.Usize), a.length = 2 ^ d →
      (∀ k, (a.val.map (·.val)).getD k 0 < 4 * Spec.Gram.Q) →
      (m.val = 0 ∨ ∃ s, s < d ∧ m.val = 2 ^ s) →
      Spec.Gram.inverseLoop Spec.Gram.Q Spec.Gram.IGM (a.val.map (·.val)) m.val = target →
      preparation.gram_ntt.inverse_loop0 a m ⦃ r => r.val.map (·.val) = target ∧ r.length = 2 ^ d ∧
        ∀ k, (r.val.map (·.val)).getD k 0 < 4 * Spec.Gram.Q ⦄ := by
  intro a m ha hb hm htg
  have htl : (Array.to_slice igm).length = 1024 := by
    rw [Slice.length, Array.val_to_slice]
    have := congrArg List.length higmv
    rw [List.length_map] at this
    rw [this]; exact Math.Gram.twiddles_length _ _ _
  have htw := twiddleVal_mem_shoupOK_IGM igm higmv
  have h12 : (12289#u32 : Std.U32).val = 12289 := by simp
  unfold preparation.gram_ntt.inverse_loop0
  apply loop.spec_decr_nat (fun st : Slice Std.U32 × Std.Usize => st.2.val)
    (fun st => st.1.length = 2 ^ d ∧ (∀ k, (st.1.val.map (·.val)).getD k 0 < 4 * Spec.Gram.Q) ∧
      (st.2.val = 0 ∨ ∃ s, s < d ∧ st.2.val = 2 ^ s) ∧
      Spec.Gram.inverseLoop Spec.Gram.Q Spec.Gram.IGM (st.1.val.map (·.val)) st.2.val = target)
  · rintro ⟨b, mm⟩ ⟨hbl, hbb, hmm, htk⟩
    dsimp only at hbl hbb hmm htk ⊢
    unfold preparation.gram_ntt.inverse_loop0.body
    by_cases h0 : 0 < mm.val
    · rw [if_pos (by rw [gt_iff_lt, UScalar.lt_equiv]; simpa using h0)]
      obtain ⟨s, hs, hms⟩ : ∃ s, s < d ∧ mm.val = 2 ^ s := by
        rcases hmm with h | h
        · omega
        · exact h
      rw [higm, bind_ok]
      simp only [lift]
      rw [bind_ok]
      have h2m : 2 * mm.val ≤ (Array.to_slice igm).length := by
        rw [htl, hms]
        have : 2 ^ s ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      step with transform_stage_triple 12289#u32 true b (Array.to_slice igm) mm (by rw [h12]; norm_num)
        h0 h2m htw (by rw [h12]; exact hbb) as ⟨a2, ha2, ha2l⟩
      step as ⟨m1, hm1⟩
      have hbl' : (b.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hbl
      obtain ⟨t1, t2, -⟩ := Math.Gram.stage_inv Spec.Gram.Q Spec.Gram.qRoot d s (by norm_num [Spec.Gram.Q])
        (by norm_num [Spec.Gram.Q]) hs hd _ hbl' hbb
      have hstage : a2.val.map (·.val) = Spec.Gram.transformStage Spec.Gram.Q true (b.val.map (·.val))
          (Spec.Gram.twiddles Spec.Gram.Q Spec.Gram.qRoot true) (2 ^ s) := by
        rw [ha2, Array.val_to_slice, higmv, hms]; rfl
      refine ⟨by rw [ha2l, hbl], ?_, ?_, ?_, by omega⟩
      · rw [hstage]; exact t2
      · rw [hm1, hms]
        rcases Nat.eq_zero_or_pos s with hs0 | hs0
        · left; rw [hs0]; norm_num
        · right; refine ⟨s - 1, by omega, ?_⟩
          rw [show s = (s - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
          simp
      · rw [← htk]
        conv_rhs => rw [Spec.Gram.inverseLoop, dif_pos h0]
        rw [hm1, hstage, hms]
        rfl
    · rw [if_neg (by rw [gt_iff_lt, UScalar.lt_equiv]; simpa using h0), WP.spec_ok]
      refine ⟨?_, hbl, hbb⟩
      rw [← htk, Spec.Gram.inverseLoop, dif_neg h0]
  · exact ⟨ha, hb, hm, htg⟩

/-! ### Scale tables and `inverse` -/

theorem inverse_scales_triple (p : Std.U32) (hp : 1 ≤ p.val) :
    preparation.gram_ntt.inverse_scales p ⦃ t =>
      t.val.map twiddleVal = Spec.Gram.inverseScales p.val ⦄ := by
  unfold preparation.gram_ntt.inverse_scales
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩ <;> try (simp only [hi1, hi]; omega)
  step with shoup_twiddle_triple i2 p (by omega) as ⟨t, ht⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩ <;> try (simp only [hi3, hi]; omega)
  step with shoup_twiddle_triple i4 p (by omega) as ⟨t1, ht1⟩
  simp only [WP.spec_ok, Array.make_val, List.map_cons, List.map_nil, ht, ht1, hi2, hi4, hi1, hi3, hi,
    Spec.Gram.inverseScales]

theorem Q_SCALE_spec :
    ∃ t, preparation.gram_ntt.Q_SCALE = ok t ∧ t.val.map twiddleVal = Spec.Gram.inverseScales Spec.Gram.Q := by
  unfold preparation.gram_ntt.Q_SCALE
  obtain ⟨t, ht, hv⟩ := exists_ok_of_spec (inverse_scales_triple falcon_scalar.Q (by rw [q32_val]; norm_num))
  exact ⟨t, ht, by rw [hv, q32_val]; rfl⟩

theorem LIFTED_SCALE_spec :
    ∃ t, preparation.gram_ntt.LIFTED_SCALE = ok t ∧
      t.val.map twiddleVal = Spec.Gram.inverseScales Spec.Gram.QQ := by
  unfold preparation.gram_ntt.LIFTED_SCALE
  rw [Q_SQUARED_spec, bind_ok]
  obtain ⟨t, ht, hv⟩ := exists_ok_of_spec (inverse_scales_triple 151019521#u32 (by simp))
  exact ⟨t, ht, by rw [hv]; rfl⟩

/-- The entry `scales[usize::from(len == 1024)]` of a two-entry scale table. -/
theorem scale_index (tab : Array preparation.gram_ntt.Twiddle 2#usize) (p len : ℕ)
    (htab : tab.val.map twiddleVal = Spec.Gram.inverseScales p) (b : Bool) (hb : b = decide (len = 1024)) :
    Array.index_usize tab (core.convert.num.FromUsizeBool.from b) ⦃ t =>
      twiddleVal t = Spec.Gram.scaleFor p len ⦄ := by
  have hlen : tab.val.length = 2 := by
    have := congrArg List.length htab; simpa [Spec.Gram.inverseScales] using this
  have hiv : (core.convert.num.FromUsizeBool.from b).val = b.toNat := by cases b <;> rfl
  have hlt : (core.convert.num.FromUsizeBool.from b).val < tab.val.length := by
    rw [hiv, hlen]; cases b <;> simp
  step as ⟨t, ht⟩
  rw [ht]
  unfold Spec.Gram.scaleFor
  rw [← hb, ← hiv, ← htab, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt]
  rfl

/-- `Shoup`-correctness of the entries of a scale table, `n ∈ {512, 1024}`. -/
theorem scaleFor_shoupOK (P n : ℕ) (hP : P ≤ 2 ^ 30) (hP2 : 1024 < P) (t : preparation.gram_ntt.Twiddle)
    (ht : twiddleVal t = Spec.Gram.scaleFor P n) : ShoupOK P t := by
  have hv : t.value.val = (Spec.Gram.scaleFor P n).value := by rw [← ht]; rfl
  have hval : (Spec.Gram.scaleFor P n).value < P := by
    unfold Spec.Gram.scaleFor Spec.Gram.inverseScales
    by_cases h : n = 1024
    · simp only [h, decide_true, Bool.toNat_true]
      show P - (P - 1) / 1024 < P
      have : 1 ≤ (P - 1) / 1024 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
      omega
    · simp only [h, decide_false, Bool.toNat_false]
      show P - (P - 1) / 512 < P
      have : 1 ≤ (P - 1) / 512 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
      omega
  refine ⟨by rw [hv]; exact hval, ?_⟩
  rw [ht, hv]
  unfold Spec.Gram.scaleFor Spec.Gram.inverseScales
  by_cases h : n = 1024
  · simp only [h, decide_true, Bool.toNat_true]; rfl
  · simp only [h, decide_false, Bool.toNat_false]; rfl

theorem usize_eq_1024 (x : Std.Usize) : decide (x = 1024#usize) = decide (x.val = 1024) := by
  apply decide_eq_decide.mpr
  constructor
  · intro h; rw [h]; simp
  · intro h; apply UScalar.eq_of_val_eq; rw [h]; simp

/-- A finished element-wise loop: every index below `k ≥ n` is updated. Stated for an opaque `F`
so that the kernel does not unfold the word arithmetic of the update. -/
theorem map_range_if_eq (n : ℕ) (a0 : List ℕ) (ha0 : a0.length = n) (F : ℕ → ℕ) (k : ℕ) (hk : n ≤ k) :
    (List.range n).map (fun m => if m < k then F (a0.getD m 0) else a0.getD m 0) = a0.map F := by
  conv_rhs => rw [list_eq_range_getD a0, ha0, List.map_map]
  apply List.map_congr_left
  intro m hm
  rw [List.mem_range] at hm
  rw [if_pos (by omega)]; rfl

theorem inverse_loop1_triple (scale : preparation.gram_ntt.Twiddle) (n : ℕ) (a0 : List ℕ)
    (ha0 : a0.length = n) :
    ∀ (a : Slice Std.U32) (j : Std.Usize), a.length = n → j.val ≤ n →
      a.val.map (·.val) = (List.range n).map (fun k => if k < j.val then
        Spec.Gram.scaled Spec.Gram.Q (a0.getD k 0) (twiddleVal scale) else a0.getD k 0) →
      preparation.gram_ntt.inverse_loop1 a scale j ⦃ r =>
        r.val.map (·.val) = a0.map (fun x => Spec.Gram.scaled Spec.Gram.Q x (twiddleVal scale)) ⦄ := by
  intro a j ha hj hav
  unfold preparation.gram_ntt.inverse_loop1
  apply loop.spec_decr_nat (fun st : Slice Std.U32 × Std.Usize => n - st.2.val)
    (fun st => st.1.length = n ∧ st.2.val ≤ n ∧ st.1.val.map (·.val) = (List.range n).map (fun k =>
      if k < st.2.val then Spec.Gram.scaled Spec.Gram.Q (a0.getD k 0) (twiddleVal scale) else a0.getD k 0))
  · rintro ⟨b, k⟩ ⟨hbl, hk, hbv⟩
    dsimp only at hbl hk hbv ⊢
    unfold preparation.gram_ntt.inverse_loop1.body
    by_cases hkn : k.val < n
    · rw [if_pos (by rw [UScalar.lt_equiv, Slice.len_val]; omega)]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨b1, hb1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by rw [hb1, Slice.set_length]; exact hbl, by omega, ?_, by omega⟩
      rw [hb1, Slice.set_val_eq]
      apply map_set_range (·.val) b.val n k.val z _ _ hbv hkn
      · rw [hz, hy, hk1, if_pos (by omega), q32_val]
        have hxv : x.val = a0.getD k.val 0 := by
          rw [hx, map_getElem_of_eq (·.val) b.val n _ hbv _ (by unfold Slice.length at hbl; omega),
            if_neg (by omega)]
        rw [hxv]; rfl
      · intro m hm hmk
        rw [hk1]
        by_cases hm' : m < k.val
        · rw [if_pos hm', if_pos (by omega)]
        · rw [if_neg hm', if_neg (by omega)]
    · rw [if_neg (by rw [UScalar.lt_equiv, Slice.len_val]; omega), WP.spec_ok]
      show b.val.map (·.val) = _
      rw [hbv]
      exact map_range_if_eq n a0 ha0 (fun x => Spec.Gram.scaled Spec.Gram.Q x (twiddleVal scale)) k.val (by omega)
  · exact ⟨ha, hj, hav⟩

theorem inverse_triple (a : Slice Std.U32) (d : ℕ) (hd : d ≤ 10) (ha : a.length = 2 ^ d)
    (hin : ∀ x ∈ a.val, x.val < 4 * Spec.Gram.Q) :
    preparation.gram_ntt.inverse a ⦃ r => r.val.map (·.val) = Spec.Gram.inverse (a.val.map (·.val)) ∧
      r.length = 2 ^ d ⦄ := by
  obtain ⟨igm, higm, higmv⟩ := IGM_spec
  obtain ⟨qs, hqs, hqsv⟩ := Q_SCALE_spec
  have hb := getD_map_lt a.val _ (by norm_num [Spec.Gram.Q]) hin
  unfold preparation.gram_ntt.inverse
  step as ⟨m, hm⟩
  have hmv : m.val = 2 ^ d / 2 := by rw [hm, Slice.len_val, ha]
  step with inverse_loop0_triple igm higm higmv d hd _ a m ha hb (by
      rw [hmv]
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · left; rw [h0]; norm_num
      · right; refine ⟨d - 1, by omega, ?_⟩
        rw [show d = (d - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
        simp) rfl as ⟨a1, ha1, ha1l, ha1b⟩
  rw [hqs, bind_ok]
  simp only [lift, bind_tc_ok, bind_ok]
  step with scale_index qs Spec.Gram.Q (Slice.len a1).val hqsv _
    (usize_eq_1024 _)
    as ⟨scale, hscale⟩
  have ha1l' : (a1.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact ha1l
  apply WP.spec_mono (inverse_loop1_triple scale (2 ^ d) (a1.val.map (·.val)) ha1l'
    a1 0#usize ha1l (by simp) (by
      rw [show (0#usize : Std.Usize).val = 0 by simp]
      conv_lhs => rw [list_eq_range_getD (a1.val.map (·.val))]
      simp only [List.length_map]
      rw [show a1.val.length = 2 ^ d from ha1l]
      apply List.map_congr_left
      intro k _; simp))
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [hr]
    unfold Spec.Gram.inverse
    have hm' : (a.val.map (·.val)).length / 2 = m.val := by
      rw [List.length_map, hmv, ← ha]
    simp only [hm']
    rw [← ha1, hscale, Slice.len_val, List.length_map]
  · have := congrArg List.length hr
    simp only [List.length_map] at this
    rw [Slice.length, this]; exact ha1l

theorem lifted_forward_loop0_triple (lft : Array preparation.gram_ntt.Twiddle 1024#usize)
    (hl : preparation.gram_ntt.LIFTED = ok lft) (hlv : lft.val.map twiddleVal = Spec.Gram.LIFTED)
    (d : ℕ) (hd : d ≤ 10) (target : List ℕ) :
    ∀ (a : Slice Std.U32) (m : Std.Usize) (s : ℕ), a.length = 2 ^ d →
      (∀ k, (a.val.map (·.val)).getD k 0 < 4 * Spec.Gram.QQ) → s ≤ d → m.val = 2 ^ s →
      Spec.Gram.forwardLoop Spec.Gram.QQ Spec.Gram.LIFTED (d - s) (a.val.map (·.val)) (2 ^ s) = target →
      preparation.gram_ntt.lifted_forward_loop0 a m ⦃ r => r.val.map (·.val) = target ∧ r.length = 2 ^ d ∧
        ∀ k, (r.val.map (·.val)).getD k 0 < 4 * Spec.Gram.QQ ⦄ := by
  intro a m s ha hb hs hm htg
  have htl : (Array.to_slice lft).length = 1024 := by
    rw [Slice.length, Array.val_to_slice]
    have := congrArg List.length hlv
    rw [List.length_map] at this
    rw [this]; exact Math.Gram.twiddles_length _ _ _
  have hQ : (151019521#u32 : Std.U32).val = Spec.Gram.QQ := by simp [Spec.Gram.QQ]
  have htw : ∀ t ∈ (Array.to_slice lft).val, ShoupOK (151019521#u32 : Std.U32).val t := by
    intro t ht
    rw [Array.val_to_slice] at ht
    rw [hQ]
    exact tables_shoupOK Spec.Gram.QQ Spec.Gram.liftedRoot false (by norm_num [Spec.Gram.QQ])
      (by norm_num [Spec.Gram.QQ]) lft.val hlv t ht
  unfold preparation.gram_ntt.lifted_forward_loop0
  apply loop.spec_decr_nat (fun st : Slice Std.U32 × Std.Usize => 2 ^ d - st.2.val)
    (fun st => st.1.length = 2 ^ d ∧ (∀ k, (st.1.val.map (·.val)).getD k 0 < 4 * Spec.Gram.QQ) ∧
      ∃ s, s ≤ d ∧ st.2.val = 2 ^ s ∧
        Spec.Gram.forwardLoop Spec.Gram.QQ Spec.Gram.LIFTED (d - s) (st.1.val.map (·.val)) (2 ^ s) = target)
  · rintro ⟨b, mm⟩ ⟨hbl, hbb, s', hs', hms, htk⟩
    dsimp only at hbl hbb hs' hms htk ⊢
    unfold preparation.gram_ntt.lifted_forward_loop0.body
    by_cases hlt : mm.val < 2 ^ d
    · rw [if_pos (by rw [UScalar.lt_equiv, Slice.len_val, hbl]; exact hlt)]
      have hsd : s' < d := by
        by_contra hc
        have : 2 ^ d ≤ 2 ^ s' := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [hl, bind_ok]
      simp only [lift]
      rw [bind_ok]
      have h2m : 2 * mm.val ≤ (Array.to_slice lft).length := by
        rw [htl, hms]
        have : 2 ^ s' ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      step with transform_stage_triple 151019521#u32 false b (Array.to_slice lft) mm
        (by rw [hQ]; norm_num [Spec.Gram.QQ]) (by rw [hms]; positivity) h2m htw (by rw [hQ]; exact hbb)
        as ⟨a2, ha2, ha2l⟩
      step as ⟨m1, hm1⟩
      have hbl' : (b.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hbl
      obtain ⟨t1, t2, -⟩ := Math.Gram.stage_fwd Spec.Gram.QQ Spec.Gram.liftedRoot d s'
        (by norm_num [Spec.Gram.QQ]) (by norm_num [Spec.Gram.QQ]) hsd hd _ hbl' hbb
      have hstage : a2.val.map (·.val) = Spec.Gram.transformStage Spec.Gram.QQ false (b.val.map (·.val))
          (Spec.Gram.twiddles Spec.Gram.QQ Spec.Gram.liftedRoot false) (2 ^ s') := by
        rw [ha2, Array.val_to_slice, hlv, hms]; rfl
      refine ⟨by rw [ha2l, hbl], ?_, ⟨s' + 1, by omega, ?_, ?_⟩, ?_⟩
      · rw [hstage]; exact t2
      · rw [hm1, hms, pow_succ]
      · rw [← htk, show d - s' = (d - (s' + 1)) + 1 by omega, Spec.Gram.forwardLoop,
          if_pos (by rw [List.length_map]; unfold Slice.length at hbl; rw [hbl]
                     exact Nat.pow_lt_pow_right (by norm_num) hsd),
          hstage, show 2 ^ s' * 2 = 2 ^ (s' + 1) by ring]
        rfl
      · rw [hm1, hms]
        have : 2 ^ s' < 2 ^ s' * 2 := by have := Nat.one_le_two_pow (n := s'); omega
        have : 2 ^ s' * 2 ≤ 2 ^ d := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hsd
        omega
    · rw [if_neg (by rw [UScalar.lt_equiv, Slice.len_val, hbl]; exact hlt), WP.spec_ok]
      have hsd : s' = d := by
        by_contra hc
        have : 2 ^ s' < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      refine ⟨?_, hbl, hbb⟩
      rw [← htk, hsd, Nat.sub_self]; rfl
  · exact ⟨ha, hb, s, hs, hm, htg⟩

theorem map_loop_canonical (n : ℕ) (a0 : List ℕ) (ha0 : a0.length = n) (hb0 : ∀ x ∈ a0, x < 4 * Spec.Gram.QQ) :
    ∀ (a : Slice Std.U32) (j : Std.Usize), a.length = n → j.val ≤ n →
      a.val.map (·.val) = (List.range n).map (fun k => if k < j.val then
        Spec.Gram.canonical Spec.Gram.QQ (a0.getD k 0) else a0.getD k 0) →
      preparation.gram_ntt.lifted_forward_loop1 a j ⦃ r =>
        r.val.map (·.val) = a0.map (Spec.Gram.canonical Spec.Gram.QQ) ⦄ := by
  intro a j ha hj hav
  unfold preparation.gram_ntt.lifted_forward_loop1
  apply loop.spec_decr_nat (fun st : Slice Std.U32 × Std.Usize => n - st.2.val)
    (fun st => st.1.length = n ∧ st.2.val ≤ n ∧ st.1.val.map (·.val) = (List.range n).map (fun k =>
      if k < st.2.val then Spec.Gram.canonical Spec.Gram.QQ (a0.getD k 0) else a0.getD k 0))
  · rintro ⟨b, k⟩ ⟨hbl, hk, hbv⟩
    dsimp only at hbl hk hbv ⊢
    unfold preparation.gram_ntt.lifted_forward_loop1.body
    by_cases hkn : k.val < n
    · rw [if_pos (by rw [UScalar.lt_equiv, Slice.len_val]; omega)]
      step as ⟨x, hx⟩
      have h151 : (151019521#u32 : Std.U32).val = Spec.Gram.QQ := by simp [Spec.Gram.QQ]
      step with canonical_triple 151019521#u32 x (by rw [h151]; norm_num [Spec.Gram.QQ]) as ⟨y, hy⟩
      have hy' : y.val = Spec.Gram.canonical Spec.Gram.QQ x.val := hy
      step as ⟨b1, hb1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by rw [hb1, Slice.set_length]; exact hbl, by omega, ?_, by omega⟩
      rw [hb1, Slice.set_val_eq]
      apply map_set_range (·.val) b.val n k.val y _ _ hbv hkn
      · rw [hy', hk1, if_pos (by omega)]
        have hxv : x.val = a0.getD k.val 0 := by
          rw [hx, map_getElem_of_eq (·.val) b.val n _ hbv _ (by unfold Slice.length at hbl; omega),
            if_neg (by omega)]
        rw [hxv]
      · intro m hm hmk
        rw [hk1]
        by_cases hm' : m < k.val
        · rw [if_pos hm', if_pos (by omega)]
        · rw [if_neg hm', if_neg (by omega)]
    · rw [if_neg (by rw [UScalar.lt_equiv, Slice.len_val]; omega), WP.spec_ok]
      show b.val.map (·.val) = _
      rw [hbv]
      conv_rhs => rw [list_eq_range_getD a0, ha0, List.map_map]
      apply List.map_congr_left
      intro m hm
      rw [List.mem_range] at hm
      rw [if_pos (by omega), Function.comp_apply]
  · exact ⟨ha, hj, hav⟩

theorem lifted_forward_triple (a : Slice Std.U32) (d : ℕ) (hd : d ≤ 10) (ha : a.length = 2 ^ d)
    (hin : ∀ x ∈ a.val, x.val < 4 * Spec.Gram.QQ) :
    preparation.gram_ntt.lifted_forward a ⦃ r =>
      r.val.map (·.val) = Spec.Gram.liftedForward (a.val.map (·.val)) ∧ r.length = 2 ^ d ⦄ := by
  obtain ⟨lft, hl, hlv⟩ := LIFTED_spec
  have hb := getD_map_lt a.val _ (by norm_num [Spec.Gram.QQ]) hin
  unfold preparation.gram_ntt.lifted_forward
  step with lifted_forward_loop0_triple lft hl hlv d hd _ a 1#usize 0 ha hb (Nat.zero_le _) (by simp) rfl
    as ⟨a1, ha1, ha1l, ha1b⟩
  have hb1 := mem_lt_of_getD a1.val _ ha1b
  have hlen1 : (a1.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact ha1l
  apply WP.spec_mono (map_loop_canonical (2 ^ d) (a1.val.map (·.val)) hlen1 (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hb1 y hy) a1 0#usize ha1l (by simp) (by
      rw [show (0#usize : Std.Usize).val = 0 by simp]
      conv_lhs => rw [list_eq_range_getD (a1.val.map (·.val)), hlen1]
      apply List.map_congr_left
      intro k _; simp))
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [hr, ha1]
    unfold Spec.Gram.liftedForward
    have hf := forwardLoop_fuel Spec.Gram.QQ Spec.Gram.LIFTED d d 0 (2 ^ d) (a.val.map (·.val))
      (by omega) (Nat.zero_le _) (by rw [List.length_map]; exact ha)
      (by have := @Nat.lt_two_pow_self d; omega)
    rw [pow_zero] at hf
    rw [List.length_map, show a.val.length = 2 ^ d from ha, Nat.sub_zero, pow_zero, hf]
  · have := congrArg List.length hr
    simp only [List.length_map] at this
    rw [Slice.length, this]; exact ha1l

theorem lift_coefficients_loop_triple (P : Std.U32) (hP : P.val + 128 < 2 ^ 31) (v : Slice Std.I8)
    (a0 : List ℕ) :
    ∀ (a : Slice Std.U32) (i : Std.Usize), a.length = v.length → i.val ≤ v.length →
      a.val.map (·.val) = (List.range v.length).map (fun k => if k < i.val then
        asUnsigned 32 (asSigned 32 P.val + (v.val.map (·.val)).getD k 0) else a0.getD k 0) →
      preparation.gram_ntt.lift_coefficients_loop P v a i ⦃ r =>
        r.val.map (·.val) = Spec.Gram.liftCoefficients P.val (v.val.map (·.val)) ∧ r.length = v.length ⦄ := by
  intro a i ha hi hav
  have hPs : asSigned 32 P.val = P.val := by
    unfold asSigned; rw [Nat.mod_eq_of_lt (by omega), if_pos (by norm_num; omega)]
  unfold preparation.gram_ntt.lift_coefficients_loop
  apply loop.spec_decr_nat (fun st : Slice Std.U32 × Std.Usize => v.length - st.2.val)
    (fun st => st.1.length = v.length ∧ st.2.val ≤ v.length ∧ st.1.val.map (·.val) =
      (List.range v.length).map (fun k => if k < st.2.val then
        asUnsigned 32 (asSigned 32 P.val + (v.val.map (·.val)).getD k 0) else a0.getD k 0))
  · rintro ⟨b, k⟩ ⟨hbl, hk, hbv⟩
    dsimp only at hbl hk hbv ⊢
    unfold preparation.gram_ntt.lift_coefficients_loop.body
    simp only [lift]
    by_cases hkn : k.val < v.length
    · rw [if_pos (by rw [UScalar.lt_equiv, Slice.len_val]; exact hkn)]
      step as ⟨x, hx⟩
      have hPc : (UScalar.hcast IScalarTy.I32 P).val = P.val := by rw [hcast32_val, hPs]
      have hxc : (core.convert.num.FromI32I8.from x).val = x.val :=
        core.convert.num.FromI32I8.from_val_eq x
      have hxb : -128 ≤ x.val ∧ x.val ≤ 127 := by scalar_tac
      have hmin : (I32.min : ℤ) = -2147483648 := by simp [I32.min, I32.numBits]
      have hmax : (I32.max : ℤ) = 2147483647 := by simp [I32.max, I32.numBits]
      step as ⟨i5, hi5⟩ <;> try (rw [hPc, hxc]; omega)
      step as ⟨s, hback⟩
      step as ⟨k1, hk1⟩
      refine ⟨by rw [hback, Slice.set_length]; exact hbl, by omega, ?_, by omega⟩
      rw [hback, Slice.set_val_eq]
      apply map_set_range (·.val) b.val v.length k.val _ _ _ hbv hkn
      · rw [hcastU32_val, hi5, hPc, hxc, hk1, if_pos (by omega), hPs]
        congr 2
        rw [hx, getD_map_val' v.val k.val (by unfold Slice.length at hkn; exact hkn)]
      · intro m hm hmk
        rw [hk1]
        by_cases hm' : m < k.val
        · rw [if_pos hm', if_pos (by omega)]
        · rw [if_neg hm', if_neg (by omega)]
    · rw [if_neg (by rw [UScalar.lt_equiv, Slice.len_val]; omega), WP.spec_ok]
      refine ⟨?_, hbl⟩
      show b.val.map (·.val) = _
      rw [hbv]
      unfold Spec.Gram.liftCoefficients
      conv_rhs => rw [list_eq_range_getD_gen (v.val.map (·.val)) 0, List.map_map]
      rw [List.length_map]
      apply List.map_congr_left
      intro m hm
      rw [List.mem_range] at hm
      have hvl : v.length = v.val.length := rfl
      rw [if_pos (by omega), Function.comp_apply]
  · exact ⟨ha, hi, hav⟩

theorem lift_coefficients_triple (P : Std.U32) (hP : P.val + 128 < 2 ^ 31) (v : Slice Std.I8)
    (a : Slice Std.U32) (ha : a.length = v.length) :
    preparation.gram_ntt.lift_coefficients P v a ⦃ r =>
      r.val.map (·.val) = Spec.Gram.liftCoefficients P.val (v.val.map (·.val)) ∧ r.length = v.length ⦄ := by
  unfold preparation.gram_ntt.lift_coefficients
  apply lift_coefficients_loop_triple P hP v (a.val.map (·.val)) a 0#usize ha (by simp)
  have hl : (a.val.map (·.val)).length = v.length := by rw [List.length_map]; exact ha
  conv_lhs => rw [list_eq_range_getD (a.val.map (·.val)), hl]
  apply List.map_congr_left
  intro k _
  simp

theorem lifted_eval_triple (v : Slice Std.I8) (d : ℕ) (hd : d ≤ 10) (hv : v.length = 2 ^ d)
    (a0 : Slice Std.U32) (ha0 : a0.length = 2 ^ d) :
    preparation.gram_ntt.lifted_eval v a0 ⦃ r =>
      r.val.map (·.val) = Spec.Gram.liftedEval (v.val.map (·.val)) ∧ r.length = 2 ^ d ⦄ := by
  have h151 : (151019521#u32 : Std.U32).val = Spec.Gram.QQ := by simp [Spec.Gram.QQ]
  unfold preparation.gram_ntt.lifted_eval
  step with lift_coefficients_triple 151019521#u32 (by rw [h151]; norm_num [Spec.Gram.QQ]) v a0
    (by rw [ha0, hv]) as ⟨a, ha1, ha2⟩
  have ha1' : a.val.map (·.val) = Spec.Gram.liftCoefficients Spec.Gram.QQ (v.val.map (·.val)) := ha1
  have hsl : a.length = 2 ^ d := by rw [← hv, ← ha2]
  have hin : ∀ x ∈ a.val, x.val < 4 * Spec.Gram.QQ := by
    intro x hx
    have hm : x.val ∈ a.val.map (·.val) := List.mem_map_of_mem hx
    rw [ha1'] at hm
    unfold Spec.Gram.liftCoefficients at hm
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have hzb : -128 ≤ z.val ∧ z.val ≤ 127 := by scalar_tac
    have hs : asSigned 32 Spec.Gram.QQ = Spec.Gram.QQ := by unfold asSigned; norm_num [Spec.Gram.QQ]
    rw [hs] at hyx
    unfold asUnsigned at hyx
    have hQ : ((Spec.Gram.QQ : ℕ) : ℤ) = 151019521 := by norm_num [Spec.Gram.QQ]
    rw [hQ, Int.emod_eq_of_lt (by omega) (by omega)] at hyx
    have hQ4 : 4 * Spec.Gram.QQ = 604078084 := by norm_num [Spec.Gram.QQ]
    rw [hQ4, ← hyx]; omega
  apply WP.spec_mono (lifted_forward_triple a d hd hsl hin)
  intro s1 ⟨hs1, hs1l⟩
  refine ⟨?_, hs1l⟩
  rw [hs1, ha1']
  rfl

/-! ### Loop helpers -/

theorem foldl_range_succ {β : Type*} (g : β → ℕ → β) (b : β) (i : ℕ) :
    (List.range (i + 1)).foldl g b = g ((List.range i).foldl g b) i := by
  rw [List.range_succ, List.foldl_append]; rfl

theorem vec_getD_val (v : Slice Std.U32) (j : ℕ) (hj : j < v.length) :
    (v.val.map (·.val)).getD j 0 = (v.val[j]).val := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

theorem getD_of_map_eq {L : List ℕ} {N : ℕ} {f : ℕ → ℕ} (h : L = (List.range N).map f) (k : ℕ)
    (hk : k < N) : L.getD k 0 = f k := by
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl

theorem u151_val : (151019521#u32 : Std.U32).val = Spec.Gram.QQ := by simp [Spec.Gram.QQ]

theorem u32_eq_zero_iff (a : Std.U32) : a = 0#u32 ↔ a.val = 0 := by
  constructor
  · intro h0; rw [h0]; rfl
  · intro h0; apply UScalar.eq_of_val_eq; rw [h0]; rfl

theorem bind_lifted_loop0_triple (n : Std.Usize) (fe : Slice Std.U32) (hfe : fe.length = n.val)
    (bg0 : List ℕ) :
    ∀ (bg : Slice Std.U32) (bad : Std.U32) (pre : Std.U32) (i : Std.Usize),
      bg.length = n.val → i.val ≤ n.val →
      bg.val.map (·.val) = (List.range n.val).map (fun k => if k < i.val then
        Spec.Gram.prefixAt (fe.val.map (·.val)) k else bg0.getD k 0) →
      bad.val = (List.range i.val).foldl (fun b k => b |||
        (decide ((fe.val.map (·.val)).getD k 0 % Spec.Gram.Q = 0)).toNat) 0 →
      pre.val = Spec.Gram.prefixAt (fe.val.map (·.val)) i.val →
      preparation.gram_ntt.bind_lifted_loop0 n fe bg bad pre i ⦃ r =>
        r.1.val.map (·.val) = (List.range n.val).map (Spec.Gram.prefixAt (fe.val.map (·.val))) ∧
        r.1.length = n.val ∧
        r.2.1.val = Spec.Gram.zeroBad n.val (fe.val.map (·.val)) 0 ∧
        r.2.2.val = Spec.Gram.prefixAt (fe.val.map (·.val)) n.val ⦄ := by
  intro bg bad pre i hbg hi hbgv hbad hpre
  unfold preparation.gram_ntt.bind_lifted_loop0
  apply loop.spec_decr_nat
    (fun st : Slice Std.U32 × Std.U32 × Std.U32 × Std.Usize => n.val - st.2.2.2.val)
    (fun st => st.1.length = n.val ∧ st.2.2.2.val ≤ n.val ∧
      st.1.val.map (·.val) = (List.range n.val).map (fun k => if k < st.2.2.2.val then
        Spec.Gram.prefixAt (fe.val.map (·.val)) k else bg0.getD k 0) ∧
      st.2.1.val = (List.range st.2.2.2.val).foldl (fun b k => b |||
        (decide ((fe.val.map (·.val)).getD k 0 % Spec.Gram.Q = 0)).toNat) 0 ∧
      st.2.2.1.val = Spec.Gram.prefixAt (fe.val.map (·.val)) st.2.2.2.val)
  · rintro ⟨b, bd, pr, k⟩ ⟨hbl, hk, hbv, hbd, hpr⟩
    dsimp only at hbl hk hbv hbd hpr ⊢
    unfold preparation.gram_ntt.bind_lifted_loop0.body
    simp only [lift]
    by_cases hkn : k.val < n.val
    · rw [if_pos (by rw [UScalar.lt_equiv]; exact hkn)]
      have hQv := q32_val
      have hQ : Spec.Gram.Q = 12289 := rfl
      step as ⟨i1, hi1⟩
      step as ⟨a, ha⟩
      have hav : a.val < 12289 := by rw [ha, hQv]; exact Nat.mod_lt _ (by norm_num)
      have hzv : (core.convert.num.FromU32Bool.from (decide (a = 0#u32))).val =
          (decide (a.val = 0)).toNat := by
        rw [fromU32Bool_val]; simp only [u32_eq_zero_iff]
      have hzb : (core.convert.num.FromU32Bool.from (decide (a = 0#u32))).val ≤ 1 := by
        rw [hzv]; cases decide (a.val = 0) <;> simp
      have hfek : (fe.val.map (·.val)).getD k.val 0 = i1.val := by
        rw [hi1, vec_getD_val _ _ (by omega)]
      have hav' : a.val = (fe.val.map (·.val)).getD k.val 0 % Spec.Gram.Q := by
        rw [ha, hQv, hfek, hQ]
      step as ⟨s, hback⟩
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = Spec.Gram.unitSlot ((fe.val.map (·.val)).getD k.val 0) := by
        rw [hi2, hzv, hav']; rfl
      have hprlt : pr.val < 12289 := by rw [hpr]; exact Math.Gram.prefixAt_lt _ _
      have hi2lt : i2.val < 12289 := by rw [hi2v]; exact (Math.Gram.unitSlot_pos_lt _).2
      step with q_product_triple pr i2 (by
        calc pr.val * i2.val < 12289 * 12289 := Nat.mul_lt_mul'' hprlt hi2lt
          _ < 2 ^ 32 := by norm_num) as ⟨pr1, hpr1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by rw [hback, Slice.set_length]; exact hbl, by omega, ?_, ?_, ?_, by omega⟩
      · rw [hback, Slice.set_val_eq]
        apply map_set_range (·.val) b.val n.val k.val _ _ _ hbv hkn
        · rw [hk1, if_pos (by omega), hpr]
        · intro m hm hmk
          rw [hk1]
          by_cases hm' : m < k.val
          · rw [if_pos hm', if_pos (by omega)]
          · rw [if_neg hm', if_neg (by omega)]
      · rw [UScalar.val_or, hk1, foldl_range_succ, ← hbd, hzv, hav']
      · rw [hpr1, hk1, hpr, hi2v]; rfl
    · rw [if_neg (by rw [UScalar.lt_equiv]; exact hkn), WP.spec_ok]
      have hkn' : k.val = n.val := by omega
      refine ⟨?_, hbl, ?_, ?_⟩
      · rw [hbv, hkn']
        apply List.map_congr_left
        intro m hm
        rw [List.mem_range] at hm
        rw [if_pos hm]
      · rw [hbd, hkn']; rfl
      · rw [hpr, hkn']
  · exact ⟨hbg, hi, hbgv, hbad, hpre⟩

theorem inverse_q_triple (x : Std.U32) (hx : x.val < Spec.Gram.Q) :
    preparation.gram_ntt.inverse_q x ⦃ r => r.val = Spec.Gram.inverseQ x.val ∧ r.val < Spec.Gram.Q ⦄ := by
  unfold preparation.gram_ntt.inverse_q preparation.gram_ntt.inverse_q_loop
  have hQ : Spec.Gram.Q = 12289 := rfl
  apply loop.spec_decr_nat (fun st : Std.U32 × Std.U32 => st.2.val)
    (fun st => st.1.val < Spec.Gram.Q ∧ st.2.val ≤ 14 ∧
      Spec.Gram.inverseQLoop x.val st.1.val st.2.val = Spec.Gram.inverseQ x.val)
  · rintro ⟨r, b⟩ ⟨hr, hb14, hinv⟩
    dsimp only at hr hb14 hinv ⊢
    unfold preparation.gram_ntt.inverse_q_loop.body
    simp only [lift]
    by_cases hb : 0 < b.val
    · rw [if_pos (by rw [gt_iff_lt, UScalar.lt_equiv]; simpa using hb)]
      have hQv := q32_val
      have hrq : r.val < 12289 := by rw [← hQ]; exact hr
      have hxq : x.val < 12289 := by rw [← hQ]; exact hx
      step as ⟨b1, hb1⟩
      step with q_product_triple r r (by
        calc r.val * r.val < 12289 * 12289 := Nat.mul_lt_mul'' hrq hrq
          _ < 2 ^ 32 := by norm_num) as ⟨r1, hr1⟩
      have hr1q : r1.val < 12289 := by rw [hr1, ← hQ]; exact Math.Gram.qProduct_lt _ _
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      all_goals try omega
      have hbit : (i1 &&& 1#u32) = 1#u32 ↔ (Spec.Gram.Q - 2) / 2 ^ b1.val % 2 = 1 := by
        have hv : (i1 &&& 1#u32).val = (Spec.Gram.Q - 2) / 2 ^ b1.val % 2 := by
          rw [UScalar.val_and, hi1, hi, hQv, Nat.shiftRight_eq_div_pow, hQ]
          have h1u : (1#u32 : Std.U32).val = 1 := by simp
          rw [h1u, Nat.and_one_is_mod]
        constructor
        · intro h; have := congrArg UScalar.val h; rw [hv] at this; simpa using this
        · intro h; apply UScalar.eq_of_val_eq; rw [hv, h]; simp
      have hbb : b.val = b1.val + 1 := by rw [hb1]; omega
      by_cases hc : (Spec.Gram.Q - 2) / 2 ^ b1.val % 2 = 1
      · rw [if_pos (hbit.2 hc)]
        step with q_product_triple r1 x (by
          calc r1.val * x.val < 12289 * 12289 := Nat.mul_lt_mul'' hr1q hxq
            _ < 2 ^ 32 := by norm_num) as ⟨r2, hr2⟩
        refine ⟨by rw [hr2]; exact Math.Gram.qProduct_lt _ _, by omega, ?_, by omega⟩
        rw [← hinv, hbb]
        simp only [Spec.Gram.inverseQLoop]
        rw [if_pos hc, hr2, hr1]
      · rw [if_neg (fun h => hc (hbit.1 h)), WP.spec_ok]
        refine ⟨by rw [hr1]; exact Math.Gram.qProduct_lt _ _, by dsimp only; omega, ?_, by dsimp only; omega⟩
        rw [← hinv, hbb]
        simp only [Spec.Gram.inverseQLoop]
        rw [if_neg hc, hr1]
    · rw [if_neg (by rw [gt_iff_lt, UScalar.lt_equiv]; simpa using hb), WP.spec_ok]
      refine ⟨?_, hr⟩
      rw [← hinv, show b.val = 0 by omega]
      rfl
  · refine ⟨by simp [Spec.Gram.Q], by simp, ?_⟩
    have h1 : (1#u32 : Std.U32).val = 1 := by simp
    have h14 : (14#u32 : Std.U32).val = 14 := by simp
    rw [h1, h14]; rfl

theorem bind_lifted_loop1_triple (fe ge bigFe : Slice Std.U32) (n : ℕ)
    (hfe : fe.length = n) (hge : ge.length = n) (hbf : bigFe.length = n) (p0 : List ℕ) :
    ∀ (bg : Slice Std.U32) (pub : Slice Std.U16) (i : Std.Usize) (inv : Std.U32),
      bg.length = n → pub.length = n → i.val ≤ n →
      bg.val.map (·.val) = (List.range n).map (fun k => if k < i.val then
          Spec.Gram.prefixAt (fe.val.map (·.val)) k
        else Spec.Gram.qProduct ((bigFe.val.map (·.val)).getD k 0 % Spec.Gram.Q)
          (Spec.Gram.publicAt n (fe.val.map (·.val)) (ge.val.map (·.val)) k)) →
      pub.val.map (·.val) = (List.range n).map (fun k => if k < i.val then p0.getD k 0 else
        Spec.Gram.publicAt n (fe.val.map (·.val)) (ge.val.map (·.val)) k % 2 ^ 16) →
      inv.val = Spec.Gram.invFrom (fe.val.map (·.val)) n i.val →
      preparation.gram_ntt.bind_lifted_loop1 pub fe ge bigFe bg i inv ⦃ r =>
        r.2.val.map (·.val) = Spec.Gram.gProducts n (fe.val.map (·.val)) (ge.val.map (·.val))
          (bigFe.val.map (·.val)) ∧ r.2.length = n ∧
        r.1.val.map (·.val) = Spec.Gram.publicSlots n (fe.val.map (·.val)) (ge.val.map (·.val)) ∧
        r.1.length = n ⦄ := by
  intro bg pub i inv hbg hpb hi hbgv hpbv hinv
  unfold preparation.gram_ntt.bind_lifted_loop1
  have hQ : Spec.Gram.Q = 12289 := rfl
  apply loop.spec_decr_nat
    (fun st : Slice Std.U16 × Slice Std.U32 × Std.Usize × Std.U32 => st.2.2.1.val)
    (fun st => st.2.1.length = n ∧ st.1.length = n ∧ st.2.2.1.val ≤ n ∧
      st.2.1.val.map (·.val) = (List.range n).map (fun k => if k < st.2.2.1.val then
          Spec.Gram.prefixAt (fe.val.map (·.val)) k
        else Spec.Gram.qProduct ((bigFe.val.map (·.val)).getD k 0 % Spec.Gram.Q)
          (Spec.Gram.publicAt n (fe.val.map (·.val)) (ge.val.map (·.val)) k)) ∧
      st.1.val.map (·.val) = (List.range n).map (fun k => if k < st.2.2.1.val then p0.getD k 0 else
        Spec.Gram.publicAt n (fe.val.map (·.val)) (ge.val.map (·.val)) k % 2 ^ 16) ∧
      st.2.2.2.val = Spec.Gram.invFrom (fe.val.map (·.val)) n st.2.2.1.val)
  · rintro ⟨p, b, k, iv⟩ ⟨hbl, hpl, hk, hbv, hpv, hiv⟩
    dsimp only at hbl hpl hk hbv hpv hiv ⊢
    unfold preparation.gram_ntt.bind_lifted_loop1.body
    simp only [lift]
    by_cases hk0 : 0 < k.val
    · rw [if_pos (by rw [gt_iff_lt, UScalar.lt_equiv]; simpa using hk0)]
      have hQv := q32_val
      step as ⟨k1, hk1⟩
      have hk1n : k1.val < n := by omega
      step as ⟨i2, hi2⟩
      step as ⟨a, ha⟩
      have hav : a.val < 12289 := by rw [ha, hQv]; exact Nat.mod_lt _ (by norm_num)
      have hzv : (core.convert.num.FromU32Bool.from (decide (a = 0#u32))).val =
          (decide (a.val = 0)).toNat := by
        rw [fromU32Bool_val]; simp only [u32_eq_zero_iff]
      have hzb : (core.convert.num.FromU32Bool.from (decide (a = 0#u32))).val ≤ 1 := by
        rw [hzv]; cases decide (a.val = 0) <;> simp
      have hav' : a.val = (fe.val.map (·.val)).getD k1.val 0 % Spec.Gram.Q := by
        rw [ha, hQv, hi2, ← vec_getD_val _ _ (by omega), hQ]
      step as ⟨un, hun⟩
      have hunv : un.val = Spec.Gram.unitSlot ((fe.val.map (·.val)).getD k1.val 0) := by
        rw [hun, hzv, hav']; rfl
      have hunq : un.val < 12289 := by rw [hunv]; exact (Math.Gram.unitSlot_pos_lt _).2
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      have hi6v : i6.val = Spec.Gram.prefixAt (fe.val.map (·.val)) k1.val := by
        rw [hi6, ← vec_getD_val _ _ (by omega), getD_of_map_eq hbv _ hk1n, if_pos (by omega)]
      have hivq : iv.val < 12289 := by rw [hiv, ← hQ]; exact Math.Gram.invFrom_lt _ _ _
      have hi6q : i6.val < 12289 := by rw [hi6v, ← hQ]; exact Math.Gram.prefixAt_lt _ _
      step with q_product_triple iv i6 (by
        calc iv.val * i6.val < 12289 * 12289 := Nat.mul_lt_mul'' hivq hi6q
          _ < 2 ^ 32 := by norm_num) as ⟨i7, hi7⟩
      have hi5q : i5.val < 12289 := by rw [hi5, hQv]; exact Nat.mod_lt _ (by norm_num)
      have hi7q : i7.val < 12289 := by rw [hi7, ← hQ]; exact Math.Gram.qProduct_lt _ _
      step with q_product_triple i5 i7 (by
        calc i5.val * i7.val < 12289 * 12289 := Nat.mul_lt_mul'' hi5q hi7q
          _ < 2 ^ 32 := by norm_num) as ⟨h, hh⟩
      have hhv : h.val = Spec.Gram.publicAt n (fe.val.map (·.val)) (ge.val.map (·.val)) k1.val := by
        rw [hh, hi7, hi5, hi6v, hiv, hi4, hQv, ← vec_getD_val _ _ (by omega),
          show k.val = k1.val + 1 by omega]
        rfl
      have hhq : h.val < 12289 := by rw [hhv, ← hQ]; exact Math.Gram.publicAt_lt _ _ _ _
      step with q_product_triple iv un (by
        calc iv.val * un.val < 12289 * 12289 := Nat.mul_lt_mul'' hivq hunq
          _ < 2 ^ 32 := by norm_num) as ⟨iv1, hiv1⟩
      step as ⟨s, hback⟩
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      have hi10q : i10.val < 12289 := by rw [hi10, hQv]; exact Nat.mod_lt _ (by norm_num)
      step with q_product_triple i10 h (by
        calc i10.val * h.val < 12289 * 12289 := Nat.mul_lt_mul'' hi10q hhq
          _ < 2 ^ 32 := by norm_num) as ⟨i11, hi11⟩
      step as ⟨s1, hback1⟩
      refine ⟨by rw [hback1, Slice.set_length]; exact hbl,
        by rw [hback, Slice.set_length]; exact hpl, by omega, ?_, ?_, ?_, by omega⟩
      · rw [hback1, Slice.set_val_eq]
        apply map_set_range (·.val) b.val n k1.val _ _ _ hbv hk1n
        · rw [if_neg (by omega), hi11, hi10, hi9, hQv, hhv, ← vec_getD_val _ _ (by omega), hQ]
        · intro m hm hmk
          by_cases hm' : m < k1.val
          · rw [if_pos hm', if_pos (by omega)]
          · rw [if_neg hm', if_neg (by omega)]
      · rw [hback, Slice.set_val_eq]
        apply map_set_range (·.val) p.val n k1.val _ _ _ hpv hk1n
        · rw [if_neg (by omega), UScalar.cast_val_eq, hhv]; rfl
        · intro m hm hmk
          by_cases hm' : m < k1.val
          · rw [if_pos hm', if_pos (by omega)]
          · rw [if_neg hm', if_neg (by omega)]
      · rw [hiv1, hiv, hunv, Math.Gram.invFrom_of_lt _ _ _ hk1n, show k.val = k1.val + 1 by omega]
    · rw [if_neg (by rw [gt_iff_lt, UScalar.lt_equiv]; simpa using hk0), WP.spec_ok]
      have hk0' : k.val = 0 := by omega
      refine ⟨?_, hbl, ?_, hpl⟩
      · rw [hbv, hk0']
        unfold Spec.Gram.gProducts
        apply List.map_congr_left
        intro m _
        simp
      · rw [hpv, hk0']
        unfold Spec.Gram.publicSlots
        apply List.map_congr_left
        intro m _
        simp
  · exact ⟨hbg, hpb, hi, hbgv, hpbv, hinv⟩

/-- Loop 2 on a slot: the flag of the extracted comparisons is `Spec.Gram.gFlag`. -/
theorem gFlag_eq (v : Std.I32) (r : ℕ) (hv : v.val = Spec.Gram.centered Spec.Gram.Q r) :
    ((core.convert.num.FromU32Bool.from (decide (v < (-127)#i32))) |||
      (core.convert.num.FromU32Bool.from (decide (v > 127#i32)))).val = Spec.Gram.gFlag r := by
  have hlo : (v < (-127)#i32) ↔ Spec.Gram.centered Spec.Gram.Q r < -127 := by
    rw [IScalar.lt_equiv, hv]; simp
  have hhi : (v > 127#i32) ↔ Spec.Gram.centered Spec.Gram.Q r > 127 := by
    rw [gt_iff_lt, IScalar.lt_equiv, hv]; simp
  rw [UScalar.val_or, fromU32Bool_val, fromU32Bool_val]
  unfold Spec.Gram.gFlag
  simp only [hlo, hhi]

theorem bind_lifted_loop2_triple (n : Std.Usize) (r0 : List ℕ) (hr0 : r0.length = n.val)
    (hr0b : ∀ k, r0.getD k 0 < Spec.Gram.Q) (bad0 : ℕ) :
    ∀ (bg : Slice Std.U32) (bad : Std.U32) (i : Std.Usize), bg.length = n.val → i.val ≤ n.val →
      bg.val.map (·.val) = (List.range n.val).map (fun k => if k < i.val then
        Spec.Gram.gLiftWord (r0.getD k 0) else r0.getD k 0) →
      bad.val = (List.range i.val).foldl (fun b k => b ||| Spec.Gram.gFlag (r0.getD k 0)) bad0 →
      preparation.gram_ntt.bind_lifted_loop2 n bg bad i ⦃ r =>
        r.1.val.map (·.val) = Spec.Gram.gLift n.val r0 ∧ r.1.length = n.val ∧
        r.2.val = Spec.Gram.gBad n.val r0 bad0 ⦄ := by
  intro bg bad i hbg hi hbgv hbad
  have h12 : (12289#u32 : Std.U32).val = 12289 := by simp
  unfold preparation.gram_ntt.bind_lifted_loop2
  apply loop.spec_decr_nat (fun st : Slice Std.U32 × Std.U32 × Std.Usize => n.val - st.2.2.val)
    (fun st => st.1.length = n.val ∧ st.2.2.val ≤ n.val ∧
      st.1.val.map (·.val) = (List.range n.val).map (fun k => if k < st.2.2.val then
        Spec.Gram.gLiftWord (r0.getD k 0) else r0.getD k 0) ∧
      st.2.1.val = (List.range st.2.2.val).foldl (fun b k => b ||| Spec.Gram.gFlag (r0.getD k 0)) bad0)
  · rintro ⟨b, bd, k⟩ ⟨hbl, hk, hbv, hbd⟩
    dsimp only at hbl hk hbv hbd ⊢
    unfold preparation.gram_ntt.bind_lifted_loop2.body
    simp only [lift, Q_SQUARED_spec, bind_tc_ok]
    by_cases hkn : k.val < n.val
    · rw [if_pos (by rw [UScalar.lt_equiv]; exact hkn)]
      step as ⟨x, hx⟩
      have hxv : x.val = r0.getD k.val 0 := by
        rw [hx, ← vec_getD_val _ _ (by omega), getD_of_map_eq hbv _ (by omega), if_neg (by omega)]
      step with centered_triple 12289#u32 x (by simp) (by rw [hxv, h12]; exact hr0b _) as ⟨v, hv⟩
      have hv' : v.val = Spec.Gram.centered Spec.Gram.Q (r0.getD k.val 0) := by rw [hv, hxv]; rfl
      have hlow : (IScalar.hcast UScalarTy.U32 v &&& 255#u32).val =
          asUnsigned 32 (Spec.Gram.centered Spec.Gram.Q (r0.getD k.val 0)) &&& 255 := by
        rw [UScalar.val_and, hcastU32_val, hv']; rfl
      have hlowb : (IScalar.hcast UScalarTy.U32 v &&& 255#u32).val < 256 := by
        rw [UScalar.val_and]; exact lt_of_le_of_lt Nat.and_le_right (by simp)
      have hQQ : (151019521#u32 : Std.U32).val = Spec.Gram.QQ := u151_val
      step as ⟨i7, hi7⟩ <;> try (rw [hQQ]; norm_num [Spec.Gram.QQ]; omega)
      have h128 : ((IScalar.hcast UScalarTy.U32 v &&& 255#u32) &&& 128#u32).val ≤ 128 := by
        rw [UScalar.val_and]; exact Nat.and_le_right
      have h128' : ((IScalar.hcast UScalarTy.U32 v &&& 255#u32) &&& 128#u32).val ≤
          (IScalar.hcast UScalarTy.U32 v &&& 255#u32).val := by
        rw [UScalar.val_and]; exact Nat.and_le_left
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩ <;> try (rw [hi9, hi7, hQQ]; norm_num [Spec.Gram.QQ]; omega)
      step as ⟨s, hback⟩
      step as ⟨k1, hk1⟩
      refine ⟨by rw [hback, Slice.set_length]; exact hbl, by omega, ?_, ?_, by omega⟩
      · rw [hback, Slice.set_val_eq]
        apply map_set_range (·.val) b.val n.val k.val _ _ _ hbv hkn
        · rw [hk1, if_pos (by omega), hi10, hi9, hi7,
            UScalar.val_and ((IScalar.hcast UScalarTy.U32 v) &&& 255#u32) 128#u32, hlow]
          unfold Spec.Gram.gLiftWord
          rfl
        · intro m hm hmk
          rw [hk1]
          by_cases hm' : m < k.val
          · rw [if_pos hm', if_pos (by omega)]
          · rw [if_neg hm', if_neg (by omega)]
      · rw [UScalar.val_or, hk1, foldl_range_succ, ← hbd, gFlag_eq v _ hv']
    · rw [if_neg (by rw [UScalar.lt_equiv]; exact hkn), WP.spec_ok]
      have hkn' : k.val = n.val := by omega
      refine ⟨?_, hbl, ?_⟩
      · rw [hbv, hkn']
        unfold Spec.Gram.gLift
        apply List.map_congr_left
        intro m hm
        rw [List.mem_range] at hm
        rw [if_pos hm]
      · rw [hbd, hkn']; rfl
  · exact ⟨hbg, hi, hbgv, hbad⟩

theorem u64_ne_zero_bool (y : Std.U64) : (y != 0#u64) = decide (y.val ≠ 0) := by
  by_cases h : y.val = 0
  · have : y = 0#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst this; simp
  · have : y ≠ 0#u64 := fun h' => h (by rw [h']; rfl)
    simp [bne_iff_ne, this, h]

theorem bind_lifted_loop3_triple (n : Std.Usize) (fe ge bigFe bigGe : Slice Std.U32)
    (hfe : fe.length = n.val) (hge : ge.length = n.val) (hbf : bigFe.length = n.val)
    (hbg : bigGe.length = n.val)
    (hfeb : ∀ k, (fe.val.map (·.val)).getD k 0 < Spec.Gram.QQ)
    (hgeb : ∀ k, (ge.val.map (·.val)).getD k 0 < Spec.Gram.QQ)
    (hbfb : ∀ k, (bigFe.val.map (·.val)).getD k 0 < Spec.Gram.QQ)
    (hbgb : ∀ k, (bigGe.val.map (·.val)).getD k 0 < Spec.Gram.QQ) (bad0 : ℕ) :
    ∀ (bad : Std.U32) (i : Std.Usize), i.val ≤ n.val →
      bad.val = (List.range i.val).foldl (fun b k => b ||| Spec.Gram.determinantFlag
        ((fe.val.map (·.val)).getD k 0) ((ge.val.map (·.val)).getD k 0)
        ((bigFe.val.map (·.val)).getD k 0) ((bigGe.val.map (·.val)).getD k 0)) bad0 →
      preparation.gram_ntt.bind_lifted_loop3 n fe ge bigFe bigGe bad i ⦃ r =>
        r.val = Spec.Gram.determinantBad n.val (fe.val.map (·.val)) (ge.val.map (·.val))
          (bigFe.val.map (·.val)) (bigGe.val.map (·.val)) bad0 ⦄ := by
  intro bad i hi hbad
  have fv := core.convert.num.FromU64U32.from_val_eq
  have cQQ : (core.convert.num.FromU64U32.from 151019521#u32).val = 151019521 := by rw [fv]; rfl
  have cQQ2 : (core.convert.num.FromU64U32.from 151019521#u32).val *
      (core.convert.num.FromU64U32.from 151019521#u32).val = 151019521 * 151019521 := by rw [cQQ]
  have cQ : (core.convert.num.FromU64U32.from falcon_scalar.Q).val = 12289 := by rw [fv, q32_val]
  unfold preparation.gram_ntt.bind_lifted_loop3
  apply loop.spec_decr_nat (fun st : Std.U32 × Std.Usize => n.val - st.2.val)
    (fun st => st.2.val ≤ n.val ∧
      st.1.val = (List.range st.2.val).foldl (fun b k => b ||| Spec.Gram.determinantFlag
        ((fe.val.map (·.val)).getD k 0) ((ge.val.map (·.val)).getD k 0)
        ((bigFe.val.map (·.val)).getD k 0) ((bigGe.val.map (·.val)).getD k 0)) bad0)
  · rintro ⟨bd, k⟩ ⟨hk, hbd⟩
    dsimp only at hk hbd ⊢
    unfold preparation.gram_ntt.bind_lifted_loop3.body
    simp only [lift, Q_SQUARED_spec, bind_tc_ok, bind_ok]
    by_cases hkn : k.val < n.val
    · rw [if_pos (by rw [UScalar.lt_equiv]; exact hkn)]
      have hQQ : Spec.Gram.QQ = 151019521 := rfl
      step as ⟨x1, hx1⟩
      step as ⟨x4, hx4⟩
      have e1 : x1.val = (fe.val.map (·.val)).getD k.val 0 := by rw [hx1, vec_getD_val fe _ (by omega)]
      have e4 : x4.val = (bigGe.val.map (·.val)).getD k.val 0 := by rw [hx4, vec_getD_val bigGe _ (by omega)]
      have b1 := hfeb k.val
      have b4 := hbgb k.val
      rw [← e1, hQQ] at b1
      rw [← e4, hQQ] at b4
      have p14 : (core.convert.num.FromU64U32.from x1).val * (core.convert.num.FromU64U32.from x4).val
          < 151019521 * 151019521 := by rw [fv, fv]; exact Nat.mul_lt_mul'' b1 b4
      step as ⟨i5, hi5⟩
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      step as ⟨i12, hi12⟩
      step as ⟨x2, hx2⟩
      step as ⟨x3, hx3⟩
      have e2 : x2.val = (ge.val.map (·.val)).getD k.val 0 := by rw [hx2, vec_getD_val ge _ (by omega)]
      have e3 : x3.val = (bigFe.val.map (·.val)).getD k.val 0 := by rw [hx3, vec_getD_val bigFe _ (by omega)]
      have b2 := hgeb k.val
      have b3 := hbfb k.val
      rw [← e2, hQQ] at b2
      rw [← e3, hQQ] at b3
      have p23 : (core.convert.num.FromU64U32.from x2).val * (core.convert.num.FromU64U32.from x3).val
          ≤ 151019520 * 151019520 := by rw [fv, fv]; exact Nat.mul_le_mul (by omega) (by omega)
      step as ⟨i17, hi17⟩
      step as ⟨det, hdet⟩
      step as ⟨i19, hi19⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [UScalar.val_or, hk1, foldl_range_succ, ← hbd, fromU32Bool_val, u64_ne_zero_bool]
      congr 1
      unfold Spec.Gram.determinantFlag
      rw [← e1, ← e2, ← e3, ← e4, hi19, hdet, hi17, hi12, hi10, hi5, hi9, cQQ, cQ, fv, fv, fv, fv, hQQ]
      rfl
    · rw [if_neg (by rw [UScalar.lt_equiv]; exact hkn), WP.spec_ok]
      show bd.val = _
      rw [hbd, show k.val = n.val by omega]; rfl
  · exact ⟨hi, hbad⟩

/-! ### `cross_coefficients` loops -/

theorem map_set2_range (l : List Std.U32) (N i j : ℕ) (x y : Std.U32) (f g : ℕ → ℕ)
    (hl : l.map (·.val) = (List.range N).map f) (hx : x.val = g i) (hy : y.val = g j)
    (hfg : ∀ k < N, k ≠ i → k ≠ j → f k = g k) :
    ((l.set i x).set j y).map (·.val) = (List.range N).map g := by
  rw [List.map_set, List.map_set, hl]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  split_ifs with h3 h4
  · subst h3; exact hy
  · subst h4; exact hx
  · simp at h2; exact hfg k h2 (Ne.symm h4) (Ne.symm h3)

theorem cross_coefficients_loop0_triple (n : Std.Usize) (fe ge bigGe : Slice Std.U32) (bf0 : List ℕ)
    (hev : n.val % 2 = 0) (hfe : fe.length = n.val) (hge : ge.length = n.val)
    (hbg : bigGe.length = n.val) (hbf0 : bf0.length = n.val)
    (hfeb : ∀ k, (fe.val.map (·.val)).getD k 0 < Spec.Gram.QQ)
    (hgeb : ∀ k, (ge.val.map (·.val)).getD k 0 < Spec.Gram.QQ)
    (hbgb : ∀ k, (bigGe.val.map (·.val)).getD k 0 < Spec.Gram.QQ)
    (hbfb : ∀ k, bf0.getD k 0 < Spec.Gram.QQ) :
    ∀ (bf : Slice Std.U32) (i : Std.Usize), bf.length = n.val → i.val ≤ n.val / 2 →
      bf.val.map (·.val) = (List.range n.val).map (fun k => if k < i.val ∨ n.val - 1 - i.val < k then
        (Spec.Gram.crossProducts n.val (fe.val.map (·.val)) (ge.val.map (·.val)) bf0
          (bigGe.val.map (·.val))).getD k 0
        else bf0.getD k 0) →
      preparation.gram_ntt.cross_coefficients_loop0 n fe ge bf bigGe i ⦃ r =>
        r.val.map (·.val) = Spec.Gram.crossProducts n.val (fe.val.map (·.val)) (ge.val.map (·.val)) bf0
          (bigGe.val.map (·.val)) ∧ r.length = n.val ⦄ := by
  intro bf i hbf hi hbfv
  have hQ28 : Spec.Gram.QQ < 2 ^ 28 := by norm_num [Spec.Gram.QQ]
  have cpget : ∀ k < n.val, (Spec.Gram.crossProducts n.val (fe.val.map (·.val)) (ge.val.map (·.val)) bf0
      (bigGe.val.map (·.val))).getD k 0 = Spec.Gram.dot Spec.Gram.QQ (bf0.getD k 0)
        ((fe.val.map (·.val)).getD (n.val - 1 - k) 0) ((bigGe.val.map (·.val)).getD k 0)
        ((ge.val.map (·.val)).getD (n.val - 1 - k) 0) :=
    fun k hk => by rw [Spec.Gram.crossProducts, Math.Gram.getD_map_range, if_pos hk]
  unfold preparation.gram_ntt.cross_coefficients_loop0
  apply loop.spec_decr_nat (fun st : Slice Std.U32 × Std.Usize => n.val - st.2.val)
    (fun st => st.1.length = n.val ∧ st.2.val ≤ n.val / 2 ∧
      st.1.val.map (·.val) = (List.range n.val).map (fun k => if k < st.2.val ∨ n.val - 1 - st.2.val < k then
        (Spec.Gram.crossProducts n.val (fe.val.map (·.val)) (ge.val.map (·.val)) bf0
          (bigGe.val.map (·.val))).getD k 0
        else bf0.getD k 0))
  · rintro ⟨b, k⟩ ⟨hbl, hk, hbv⟩
    dsimp only at hbl hk hbv ⊢
    unfold preparation.gram_ntt.cross_coefficients_loop0.body
    try simp only [lift]
    step as ⟨h2, hh2⟩
    by_cases hkn : k.val < n.val / 2
    · rw [if_pos (by rw [UScalar.lt_equiv, hh2]; exact hkn)]
      step as ⟨n1, hn1⟩
      step as ⟨j, hj⟩
      have hjv : j.val = n.val - 1 - k.val := by rw [hj, hn1]
      step as ⟨ci, hci⟩
      step as ⟨cj, hcj⟩
      step as ⟨x3, hx3⟩
      step as ⟨x4, hx4⟩
      step as ⟨x5, hx5⟩
      have eci : ci.val = bf0.getD k.val 0 := by
        rw [hci, ← vec_getD_val _ _ (by omega), getD_of_map_eq hbv _ (by omega), if_neg (by omega)]
      have ecj : cj.val = bf0.getD (n.val - 1 - k.val) 0 := by
        rw [hcj, ← vec_getD_val _ _ (by omega), getD_of_map_eq hbv _ (by omega), hjv, if_neg (by omega)]
      have e3 : x3.val = (fe.val.map (·.val)).getD (n.val - 1 - k.val) 0 := by
        rw [hx3, ← vec_getD_val _ _ (by omega), hjv]
      have e4 : x4.val = (bigGe.val.map (·.val)).getD k.val 0 := by
        rw [hx4, ← vec_getD_val _ _ (by omega)]
      have e5 : x5.val = (ge.val.map (·.val)).getD (n.val - 1 - k.val) 0 := by
        rw [hx5, ← vec_getD_val _ _ (by omega), hjv]
      have p1 : ci.val * x3.val < 2 ^ 28 * 2 ^ 28 := Nat.mul_lt_mul''
        (by rw [eci]; have := hbfb k.val; omega) (by rw [e3]; have := hfeb (n.val - 1 - k.val); omega)
      have p2 : x4.val * x5.val < 2 ^ 28 * 2 ^ 28 := Nat.mul_lt_mul''
        (by rw [e4]; have := hbgb k.val; omega) (by rw [e5]; have := hgeb (n.val - 1 - k.val); omega)
      step with dot_triple 151019521#u32 ci x3 x4 x5 (by rw [u151_val]; norm_num [Spec.Gram.QQ])
        (by have : (2:ℕ) ^ 28 * 2 ^ 28 * 2 ≤ 2 ^ 64 := by norm_num
            omega) as ⟨w1, hw1⟩
      step as ⟨b1, hb1⟩
      step as ⟨x7, hx7⟩
      step as ⟨x8, hx8⟩
      step as ⟨x9, hx9⟩
      have e7 : x7.val = (fe.val.map (·.val)).getD k.val 0 := by rw [hx7, ← vec_getD_val _ _ (by omega)]
      have e8 : x8.val = (bigGe.val.map (·.val)).getD (n.val - 1 - k.val) 0 := by
        rw [hx8, ← vec_getD_val _ _ (by omega), hjv]
      have e9 : x9.val = (ge.val.map (·.val)).getD k.val 0 := by rw [hx9, ← vec_getD_val _ _ (by omega)]
      have q1 : cj.val * x7.val < 2 ^ 28 * 2 ^ 28 := Nat.mul_lt_mul''
        (by rw [ecj]; have := hbfb (n.val - 1 - k.val); omega) (by rw [e7]; have := hfeb k.val; omega)
      have q2 : x8.val * x9.val < 2 ^ 28 * 2 ^ 28 := Nat.mul_lt_mul''
        (by rw [e8]; have := hbgb (n.val - 1 - k.val); omega) (by rw [e9]; have := hgeb k.val; omega)
      step with dot_triple 151019521#u32 cj x7 x8 x9 (by rw [u151_val]; norm_num [Spec.Gram.QQ])
        (by have : (2:ℕ) ^ 28 * 2 ^ 28 * 2 ≤ 2 ^ 64 := by norm_num
            omega) as ⟨w2, hw2⟩
      step as ⟨s, hs⟩
      step as ⟨k1, hk1⟩
      refine ⟨by rw [hs, Slice.set_length, hb1, Slice.set_length]; exact hbl, by omega, ?_, by omega⟩
      rw [hs, hb1, Slice.set_val_eq, Slice.set_val_eq, hjv]
      apply map_set2_range b.val n.val k.val (n.val - 1 - k.val) w1 w2 _ _ hbv
      · rw [hw1, if_pos (by left; omega), cpget _ (by omega), eci, e3, e4, e5]; rfl
      · rw [hw2, if_pos (by right; omega), cpget _ (by omega), ecj, e7, e8, e9,
          show n.val - 1 - (n.val - 1 - k.val) = k.val by omega]; rfl
      · intro m hm hmk hmj
        rw [hk1]
        by_cases hm' : m < k.val ∨ n.val - 1 - k.val < m
        · rw [if_pos hm', if_pos (by omega)]
        · rw [if_neg hm', if_neg (by omega)]
    · rw [if_neg (by rw [UScalar.lt_equiv, hh2]; exact hkn), WP.spec_ok]
      refine ⟨?_, hbl⟩
      show b.val.map (·.val) = _
      rw [hbv]
      conv_rhs => rw [list_eq_range_getD (Spec.Gram.crossProducts n.val (fe.val.map (·.val))
        (ge.val.map (·.val)) bf0 (bigGe.val.map (·.val)))]
      rw [show (Spec.Gram.crossProducts n.val (fe.val.map (·.val)) (ge.val.map (·.val)) bf0
        (bigGe.val.map (·.val))).length = n.val by simp [Spec.Gram.crossProducts]]
      apply List.map_congr_left
      intro m hm
      rw [List.mem_range] at hm
      rw [if_pos (by omega)]
  · exact ⟨hbf, hi, hbfv⟩

theorem cross_coefficients_loop1_triple (linv : Array preparation.gram_ntt.Twiddle 1024#usize)
    (hl : preparation.gram_ntt.LIFTED_INV = ok linv) (hlv : linv.val.map twiddleVal = Spec.Gram.LIFTED_INV)
    (d : ℕ) (hd : d ≤ 10) (target : List ℕ) :
    ∀ (a : Slice Std.U32) (m : Std.Usize), a.length = 2 ^ d →
      (∀ k, (a.val.map (·.val)).getD k 0 < 4 * Spec.Gram.QQ) →
      (m.val = 0 ∨ ∃ s, s < d ∧ m.val = 2 ^ s) →
      Spec.Gram.inverseLoop Spec.Gram.QQ Spec.Gram.LIFTED_INV (a.val.map (·.val)) m.val = target →
      preparation.gram_ntt.cross_coefficients_loop1 a m ⦃ r => r.val.map (·.val) = target ∧
        r.length = 2 ^ d ∧ ∀ k, (r.val.map (·.val)).getD k 0 < 4 * Spec.Gram.QQ ⦄ := by
  intro a m ha hb hm htg
  have htl : (Array.to_slice linv).length = 1024 := by
    rw [Slice.length, Array.val_to_slice]
    have := congrArg List.length hlv
    rw [List.length_map] at this
    rw [this]; exact Math.Gram.twiddles_length _ _ _
  have htw : ∀ t ∈ (Array.to_slice linv).val, ShoupOK (151019521#u32 : Std.U32).val t := by
    intro t ht
    rw [Array.val_to_slice] at ht
    rw [u151_val]
    exact tables_shoupOK Spec.Gram.QQ Spec.Gram.liftedRoot true (by norm_num [Spec.Gram.QQ])
      (by norm_num [Spec.Gram.QQ]) linv.val hlv t ht
  unfold preparation.gram_ntt.cross_coefficients_loop1
  apply loop.spec_decr_nat (fun st : Slice Std.U32 × Std.Usize => st.2.val)
    (fun st => st.1.length = 2 ^ d ∧ (∀ k, (st.1.val.map (·.val)).getD k 0 < 4 * Spec.Gram.QQ) ∧
      (st.2.val = 0 ∨ ∃ s, s < d ∧ st.2.val = 2 ^ s) ∧
      Spec.Gram.inverseLoop Spec.Gram.QQ Spec.Gram.LIFTED_INV (st.1.val.map (·.val)) st.2.val = target)
  · rintro ⟨b, mm⟩ ⟨hbl, hbb, hmm, htk⟩
    dsimp only at hbl hbb hmm htk ⊢
    by_cases h0 : 0 < mm.val
    · have hne : (mm != 0#usize) = true := by
        rw [bne_iff_ne, ne_eq]; intro h; rw [h] at h0; simp at h0
      have hbody : preparation.gram_ntt.cross_coefficients_loop1.body b mm = (do
          let s2 ← preparation.gram_ntt.transform_stage 151019521#u32 true b (Array.to_slice linv) mm
          let m1 ← mm / 2#usize
          ok (ControlFlow.cont (s2, m1))) := by
        unfold preparation.gram_ntt.cross_coefficients_loop1.body
        rw [if_pos hne, hl]
        simp only [lift, bind_tc_ok, bind_ok]
      rw [hbody]
      obtain ⟨s, hs, hms⟩ : ∃ s, s < d ∧ mm.val = 2 ^ s := by
        rcases hmm with h | h
        · omega
        · exact h
      have h2m : 2 * mm.val ≤ (Array.to_slice linv).length := by
        rw [htl, hms]
        have : 2 ^ s ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      step with transform_stage_triple 151019521#u32 true b (Array.to_slice linv) mm
        (by rw [u151_val]; norm_num [Spec.Gram.QQ]) h0 h2m htw (by rw [u151_val]; exact hbb)
        as ⟨a2, ha2, ha2l⟩
      step as ⟨m1, hm1⟩
      have hbl' : (b.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hbl
      obtain ⟨t1, t2, -⟩ := Math.Gram.stage_inv Spec.Gram.QQ Spec.Gram.liftedRoot d s
        (by norm_num [Spec.Gram.QQ]) (by norm_num [Spec.Gram.QQ]) hs hd _ hbl' hbb
      have hstage : a2.val.map (·.val) = Spec.Gram.transformStage Spec.Gram.QQ true (b.val.map (·.val))
          (Spec.Gram.twiddles Spec.Gram.QQ Spec.Gram.liftedRoot true) (2 ^ s) := by
        rw [ha2, Array.val_to_slice, hlv, hms]; rfl
      refine ⟨?_, ?_, ?_, ?_, by omega⟩
      · show a2.length = 2 ^ d
        rw [ha2l]; exact hbl
      · rw [hstage]; exact t2
      · rw [hm1, hms]
        rcases Nat.eq_zero_or_pos s with hs0 | hs0
        · left; rw [hs0]; norm_num
        · right; refine ⟨s - 1, by omega, ?_⟩
          rw [show s = (s - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
          simp
      · rw [← htk]
        conv_rhs => rw [Spec.Gram.inverseLoop, dif_pos h0]
        rw [hm1, hstage, hms]
        rfl
    · have hne : ¬ ((mm != 0#usize) = true) := by
        rw [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; simp; omega
      unfold preparation.gram_ntt.cross_coefficients_loop1.body
      rw [if_neg hne, WP.spec_ok]
      refine ⟨?_, hbl, hbb⟩
      rw [← htk, Spec.Gram.inverseLoop, dif_neg h0]
  · exact ⟨ha, hb, hm, htg⟩

theorem cross_coefficients_loop2_triple (n : Std.Usize) (bf : Slice Std.U32)
    (scale : preparation.gram_ntt.Twiddle) (hsc : ShoupOK Spec.Gram.QQ scale)
    (hbf : bf.length = n.val) (c0 : List ℤ) :
    ∀ (i : Std.Usize) (cross : Slice Std.I32), cross.length = n.val → i.val ≤ n.val →
      cross.val.map (·.val) = (List.range n.val).map (fun k => if k < i.val then
        Spec.Gram.centered Spec.Gram.QQ (Spec.Gram.scaled Spec.Gram.QQ ((bf.val.map (·.val)).getD k 0)
          (twiddleVal scale)) else c0.getD k 0) →
      preparation.gram_ntt.cross_coefficients_loop2 cross n bf i scale ⦃ r =>
        r.val.map (·.val) = (List.range n.val).map (fun k => Spec.Gram.centered Spec.Gram.QQ
          (Spec.Gram.scaled Spec.Gram.QQ ((bf.val.map (·.val)).getD k 0) (twiddleVal scale))) ∧
        r.length = n.val ⦄ := by
  intro i cross hc hi hcv
  unfold preparation.gram_ntt.cross_coefficients_loop2
  apply loop.spec_decr_nat (fun st : Slice Std.I32 × Std.Usize => n.val - st.2.val)
    (fun st => st.1.length = n.val ∧ st.2.val ≤ n.val ∧
      st.1.val.map (·.val) = (List.range n.val).map (fun k => if k < st.2.val then
        Spec.Gram.centered Spec.Gram.QQ (Spec.Gram.scaled Spec.Gram.QQ ((bf.val.map (·.val)).getD k 0)
          (twiddleVal scale)) else c0.getD k 0))
  · rintro ⟨c, k⟩ ⟨hcl, hk, hcv'⟩
    dsimp only at hcl hk hcv' ⊢
    unfold preparation.gram_ntt.cross_coefficients_loop2.body
    simp only [lift, Q_SQUARED_spec, bind_tc_ok]
    by_cases hkn : k.val < n.val
    · rw [if_pos (by rw [UScalar.lt_equiv]; exact hkn)]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      have hz' : z.val = Spec.Gram.scaled Spec.Gram.QQ x.val (twiddleVal scale) := by
        rw [hz, hy]; rfl
      have hzlt : z.val < Spec.Gram.QQ := by
        rw [hz', hsc.2, Math.Gram.scaled_eq _ _ _ (by norm_num [Spec.Gram.QQ]) hsc.1 (u32_lt x)]
        exact Nat.mod_lt _ (by norm_num [Spec.Gram.QQ])
      step with centered_triple 151019521#u32 z (by rw [u151_val]; norm_num [Spec.Gram.QQ])
        (by rw [u151_val]; exact hzlt) as ⟨w, hw⟩
      step as ⟨s, hback⟩
      step as ⟨k1, hk1⟩
      refine ⟨by rw [hback, Slice.set_length]; exact hcl, by omega, ?_, by omega⟩
      rw [hback, Slice.set_val_eq]
      apply map_set_range (·.val) c.val n.val k.val _ _ _ hcv' hkn
      · rw [hw, hz', hx, ← vec_getD_val _ _ (by omega), hk1, if_pos (by omega)]; rfl
      · intro m hm hmk
        rw [hk1]
        by_cases hm' : m < k.val
        · rw [if_pos hm', if_pos (by omega)]
        · rw [if_neg hm', if_neg (by omega)]
    · rw [if_neg (by rw [UScalar.lt_equiv]; exact hkn), WP.spec_ok]
      refine ⟨?_, hcl⟩
      show c.val.map (·.val) = _
      rw [hcv', show k.val = n.val by omega]
      apply List.map_congr_left
      intro m hm
      rw [List.mem_range] at hm
      rw [if_pos hm]
  · exact ⟨hc, hi, hcv⟩

/-! ### `bind_lifted` and `cross_coefficients` -/

theorem i8_mem_bound (l : List Std.I8) : ∀ x ∈ l.map (·.val), -128 ≤ x ∧ x ≤ 127 := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  constructor <;> scalar_tac

theorem gProducts_lt (n : ℕ) (a b c : List ℕ) : ∀ x ∈ Spec.Gram.gProducts n a b c, x < Spec.Gram.Q := by
  intro x hx
  simp only [Spec.Gram.gProducts, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact Math.Gram.qProduct_lt _ _

theorem gLift_lt (n : ℕ) (r : List ℕ) : ∀ x ∈ Spec.Gram.gLift n r, x < 4 * Spec.Gram.QQ := by
  intro x hx
  simp only [Spec.Gram.gLift, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨-, h2, h3, -⟩ := Math.Gram.gWord_spec (r.getD i 0)
  have hQ : ((Spec.Gram.QQ : ℕ) : ℤ) = 151019521 := by norm_num [Spec.Gram.QQ]
  have hQ4 : 4 * Spec.Gram.QQ = 604078084 := by norm_num [Spec.Gram.QQ]
  rw [hQ] at h3
  rw [hQ4]; omega

theorem crossProducts_lt (n : ℕ) (a b c e : List ℕ) : ∀ x ∈ Spec.Gram.crossProducts n a b c e, x < Spec.Gram.QQ := by
  intro x hx
  simp only [Spec.Gram.crossProducts, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  rw [Math.Gram.dot_eq _ _ _ _ _ (by norm_num [Spec.Gram.QQ]) (by norm_num [Spec.Gram.QQ])]
  exact Nat.mod_lt _ (by norm_num [Spec.Gram.QQ])

theorem getD_lt_of_mem (l : List ℕ) (B : ℕ) (hB : 0 < B) (h : ∀ x ∈ l, x < B) (k : ℕ) : l.getD k 0 < B := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact h _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simpa using hB

/-- The four parts of the work buffer of `bind_lifted` and their ranges. -/
theorem bindLifted_parts (d : ℕ) (hd : d ≤ 10) (f g F : List ℤ)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : F.length = 2 ^ d)
    (hf8 : ∀ x ∈ f, -128 ≤ x ∧ x ≤ 127) (hg8 : ∀ x ∈ g, -128 ≤ x ∧ x ≤ 127)
    (hF8 : ∀ x ∈ F, -128 ≤ x ∧ x ≤ 127) :
    let n := 2 ^ d
    let bG := Spec.Gram.liftedForward (Spec.Gram.gLift n (Math.Gram.gResidues n f g F))
    (Spec.Gram.bindLifted f g F).2.1 =
        Spec.Gram.liftedEval f ++ (Spec.Gram.liftedEval g ++ (Spec.Gram.liftedEval F ++ bG)) ∧
      (Spec.Gram.liftedEval f).length = n ∧ (Spec.Gram.liftedEval g).length = n ∧
      (Spec.Gram.liftedEval F).length = n ∧ bG.length = n ∧
      (∀ x ∈ Spec.Gram.liftedEval f, x < Spec.Gram.QQ) ∧ (∀ x ∈ Spec.Gram.liftedEval g, x < Spec.Gram.QQ) ∧
      (∀ x ∈ Spec.Gram.liftedEval F, x < Spec.Gram.QQ) ∧ (∀ x ∈ bG, x < Spec.Gram.QQ) := by
  intro n bG
  obtain ⟨mf1, mf2, -⟩ := Math.Gram.liftedEval_spec d hd f hf hf8
  obtain ⟨mg1, mg2, -⟩ := Math.Gram.liftedEval_spec d hd g hg hg8
  obtain ⟨mF1, mF2, -⟩ := Math.Gram.liftedEval_spec d hd F hF hF8
  have hGL : (Spec.Gram.gLift n (Math.Gram.gResidues n f g F)).length = 2 ^ d := by
    simp [Spec.Gram.gLift, n]
  obtain ⟨ml1, ml2, -⟩ := Math.Gram.liftedForward_spec d hd _ hGL (gLift_lt _ _)
  refine ⟨?_, mf1, mg1, mF1, ml1, mf2, mg2, mF2, ml2⟩
  unfold Spec.Gram.bindLifted
  simp only [hf, n, bG, Math.Gram.gResidues]

set_option maxHeartbeats 2000000 in
theorem bind_lifted_triple (f g big_f : Slice Std.I8) (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : big_f.length = 2 ^ d)
    (work : Slice Std.U32) (pub : Slice Std.U16)
    (hW : work.length = 4 * 2 ^ d) (hP : pub.length = 2 ^ d) :
    preparation.gram_ntt.bind_lifted f g big_f work pub ⦃ r =>
      r.1.val = (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val))
        (big_f.val.map (·.val))).1 ∧
      r.2.1.val.map (·.val) = (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val))
        (big_f.val.map (·.val))).2.1 ∧
      r.2.2.val.map (·.val) = (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val))
        (big_f.val.map (·.val))).2.2 ∧
      r.2.1.length = 4 * 2 ^ d ∧ r.2.2.length = 2 ^ d ⦄ := by
  have hn1024 : 2 ^ d ≤ 1024 := by
    have : 2 ^ d ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hd
    simpa using this
  have hn0 : 0 < 2 ^ d := by positivity
  have hfl : (f.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hf
  have hgl : (g.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hg
  have hFl : (big_f.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hF
  obtain ⟨mf1, mf2, -⟩ := Math.Gram.liftedEval_spec d hd _ hfl (i8_mem_bound f.val)
  obtain ⟨mg1, mg2, -⟩ := Math.Gram.liftedEval_spec d hd _ hgl (i8_mem_bound g.val)
  obtain ⟨mF1, mF2, -⟩ := Math.Gram.liftedEval_spec d hd _ hFl (i8_mem_bound big_f.val)
  have hn : (Slice.len f).val = 2 ^ d := by rw [Slice.len_val]; exact hf
  -- the three `split_at_mut` of the work buffer
  obtain ⟨⟨⟨w0, rest⟩, back⟩, hs0, hw0l, hrestl, -, -, hback0⟩ := exists_ok_of_spec
    (core.slice.Slice.split_at_mut.spec work (Slice.len f) (by
      rw [hn, hW]; exact Nat.le_mul_of_pos_left _ (by norm_num)))
  have hw0l' : w0.length = 2 ^ d := by rw [hw0l, hn]
  have hrestl' : rest.length = 3 * 2 ^ d := by
    rw [hrestl, hW, hn]; exact Nat.sub_eq_of_eq_add (by ring)
  obtain ⟨⟨⟨w1, rest1⟩, back1⟩, hs1, hw1l, hrest1l, -, -, hback1⟩ := exists_ok_of_spec
    (core.slice.Slice.split_at_mut.spec rest (Slice.len f) (by
      rw [hn, hrestl']; exact Nat.le_mul_of_pos_left _ (by norm_num)))
  have hw1l' : w1.length = 2 ^ d := by rw [hw1l, hn]
  have hrest1l' : rest1.length = 2 * 2 ^ d := by
    rw [hrest1l, hrestl', hn]; exact Nat.sub_eq_of_eq_add (by ring)
  obtain ⟨⟨⟨w2, bg⟩, back2⟩, hs2, hw2l, hbgl0, -, -, hback2⟩ := exists_ok_of_spec
    (core.slice.Slice.split_at_mut.spec rest1 (Slice.len f) (by
      rw [hn, hrest1l']; exact Nat.le_mul_of_pos_left _ (by norm_num)))
  have hw2l' : w2.length = 2 ^ d := by rw [hw2l, hn]
  have hbgl : bg.length = (Slice.len f).val := by
    rw [hbgl0, hrest1l', hn]; exact Nat.sub_eq_of_eq_add (by ring)
  unfold preparation.gram_ntt.bind_lifted
  simp only [lift, hs0, bind_ok, bind_tc_ok, uncurry_apply_pair]
  simp only [hs1, bind_ok, uncurry_apply_pair]
  simp only [hs2, bind_ok, uncurry_apply_pair]
  step with lifted_eval_triple f d hd hf w0 hw0l' as ⟨fe, hfe, hfel⟩
  step with lifted_eval_triple g d hd hg w1 hw1l' as ⟨ge, hge, hgel⟩
  step with lifted_eval_triple big_f d hd hF w2 hw2l' as ⟨bF, hbF, hbFl⟩
  step with bind_lifted_loop0_triple (Slice.len f) fe (by rw [hn]; exact hfel) (bg.val.map (·.val))
    bg 0#u32 1#u32 0#usize hbgl (by simp) (by
      have hl : (bg.val.map (·.val)).length = (Slice.len f).val := by
        rw [List.length_map]; exact hbgl
      conv_lhs => rw [list_eq_range_getD (bg.val.map (·.val)), hl]
      apply List.map_congr_left
      intro k _
      simp) (by simp) (by simp [Spec.Gram.prefixAt]) as ⟨bg1, bad, pre, h0a, h0b, h0c, h0e⟩
  rw [hfe, hn] at h0a h0c h0e
  rw [hn] at h0b
  have hpre : pre.val < Spec.Gram.Q := by rw [h0e]; exact Math.Gram.prefixAt_lt _ _
  step with inverse_q_triple pre hpre as ⟨inv, hinv1, hinv2⟩
  step with bind_lifted_loop1_triple fe ge bF (2 ^ d) hfel hgel hbFl (pub.val.map (·.val)) bg1 pub
    (Slice.len f) inv h0b hP (le_of_eq hn) (by
      rw [h0a, hn, hfe]
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rw [if_pos hk]) (by
      have hpl : (pub.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hP
      conv_lhs => rw [list_eq_range_getD (pub.val.map (·.val)), hpl]
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rw [if_pos (by rw [hn]; exact hk)]) (by
      rw [hn, Math.Gram.invFrom_of_ge _ _ _ (lt_irrefl _), hinv1, h0e, hfe]) as ⟨pb1, bg2, h1a, h1b, h1c, h1d⟩
  rw [hfe, hge, hbF] at h1a
  rw [hfe, hge] at h1c
  set GP := Spec.Gram.gProducts (2 ^ d) (Spec.Gram.liftedEval (f.val.map (·.val)))
    (Spec.Gram.liftedEval (g.val.map (·.val))) (Spec.Gram.liftedEval (big_f.val.map (·.val))) with hGP
  have hGPl : GP.length = 2 ^ d := by simp [hGP, Spec.Gram.gProducts]
  have hbpb : ∀ x ∈ bg2.val, x.val < 4 * Spec.Gram.Q := by
    apply mem_lt_of_getD
    rw [h1a]
    intro k
    have := getD_lt_of_mem GP Spec.Gram.Q (by norm_num [Spec.Gram.Q]) (gProducts_lt _ _ _ _) k
    omega
  step with inverse_triple bg2 d hd h1b hbpb as ⟨s1, hs1, hs1l⟩
  rw [h1a] at hs1
  obtain ⟨mi1, mi2, -⟩ := Math.Gram.inverse_spec d hd h9 GP hGPl
    (fun x hx => by have := gProducts_lt _ _ _ _ x hx; omega)
  have hrb : ∀ k, (Spec.Gram.inverse GP).getD k 0 < Spec.Gram.Q :=
    getD_lt_of_mem _ _ (by norm_num [Spec.Gram.Q]) mi2
  step with bind_lifted_loop2_triple (Slice.len f) (Spec.Gram.inverse GP) (by rw [hn]; exact mi1) hrb bad.val
    s1 bad 0#usize (by rw [hn]; exact hs1l) (by simp) (by
      rw [hs1, hn]
      conv_lhs => rw [list_eq_range_getD (Spec.Gram.inverse GP), mi1]
      apply List.map_congr_left
      intro k _; simp) (by simp) as ⟨bg3, bad1, h2a, h2b, h2c⟩
  rw [hn] at h2a h2b h2c
  have hglb : ∀ x ∈ bg3.val, x.val < 4 * Spec.Gram.QQ := by
    apply mem_lt_of_getD
    rw [h2a]
    exact getD_lt_of_mem _ _ (by norm_num [Spec.Gram.QQ]) (gLift_lt _ _)
  step with lifted_forward_triple bg3 d hd h2b hglb as ⟨s3, hs3, hs3l⟩
  rw [h2a] at hs3
  set GL := Spec.Gram.gLift (2 ^ d) (Spec.Gram.inverse GP) with hGL
  have hGLl : GL.length = 2 ^ d := by simp [hGL, Spec.Gram.gLift]
  obtain ⟨ml1, ml2, -⟩ := Math.Gram.liftedForward_spec d hd GL hGLl (gLift_lt _ _)
  have hs3len : s3.length = (Slice.len f).val := by rw [hn]; exact hs3l
  have hfeb : ∀ k, (fe.val.map (·.val)).getD k 0 < Spec.Gram.QQ := by
    rw [hfe]; exact getD_lt_of_mem _ _ (by norm_num [Spec.Gram.QQ]) mf2
  have hgeb : ∀ k, (ge.val.map (·.val)).getD k 0 < Spec.Gram.QQ := by
    rw [hge]; exact getD_lt_of_mem _ _ (by norm_num [Spec.Gram.QQ]) mg2
  have hbFb : ∀ k, (bF.val.map (·.val)).getD k 0 < Spec.Gram.QQ := by
    rw [hbF]; exact getD_lt_of_mem _ _ (by norm_num [Spec.Gram.QQ]) mF2
  have hs3b : ∀ k, (s3.val.map (·.val)).getD k 0 < Spec.Gram.QQ := by
    rw [hs3]; exact getD_lt_of_mem _ _ (by norm_num [Spec.Gram.QQ]) ml2
  step with bind_lifted_loop3_triple (Slice.len f) fe ge bF s3 (by rw [hn]; exact hfel)
    (by rw [hn]; exact hgel) (by rw [hn]; exact hbFl) hs3len hfeb hgeb hbFb hs3b bad1.val bad1 0#usize
    (by simp) (by simp) as ⟨bad2, h3d⟩
  rw [hn, hfe, hge, hbF, hs3] at h3d
  -- the work buffer joined back
  obtain ⟨hr2v, hr2l⟩ := hback2 bF s3 (by rw [hbFl, hn])
    (by rw [hs3l, hrest1l', hn]; exact (Nat.sub_eq_of_eq_add (by ring)).symm)
  obtain ⟨hr3v, hr3l⟩ := hback1 ge (back2 (bF, s3)) (by rw [hgel, hn])
    (by rw [hr2l, hrest1l', hrestl', hn]; exact (Nat.sub_eq_of_eq_add (by ring)).symm)
  obtain ⟨hr4v, hr4l⟩ := hback0 fe (back1 (ge, back2 (bF, s3))) (by rw [hfel, hn])
    (by rw [hr3l, hrestl', hW, hn]; exact (Nat.sub_eq_of_eq_add (by ring)).symm)
  try simp only [WP.spec_ok]
  refine ⟨?_, ?_, ?_, by rw [hr4l, hW], h1d⟩
  · rw [h3d, h2c, h0c]
    unfold Spec.Gram.bindLifted
    simp only [hfl, ← hGP, ← hGL]
  · rw [hr4v, List.map_append, hr3v, List.map_append, hr2v, List.map_append, hfe, hge, hbF, hs3]
    unfold Spec.Gram.bindLifted
    simp only [hfl, ← hGP, ← hGL]
  · rw [h1c]
    unfold Spec.Gram.bindLifted
    simp only [hfl]

set_option maxHeartbeats 2000000 in
theorem cross_coefficients_triple (f g big_f : Slice Std.I8) (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : big_f.length = 2 ^ d)
    (work : Slice Std.U32) (cross : Slice Std.I32)
    (hwv : work.val.map (·.val) = (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val))
      (big_f.val.map (·.val))).2.1)
    (hC : cross.length = 2 ^ d) :
    preparation.gram_ntt.cross_coefficients work cross ⦃ r =>
      r.2.val.map (·.val) = Spec.Gram.crossCoefficients (2 ^ d)
        (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val)) (big_f.val.map (·.val))).2.1 ∧
      r.2.length = 2 ^ d ⦄ := by
  have hd2 : d = 9 ∨ d = 10 := by omega
  have hfl : (f.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hf
  have hgl : (g.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hg
  have hFl : (big_f.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hF
  obtain ⟨hW0, l1, l2, l3, l4, b1, b2, b3, b4⟩ := bindLifted_parts d hd _ _ _ hfl hgl hFl
    (i8_mem_bound f.val) (i8_mem_bound g.val) (i8_mem_bound big_f.val)
  set fe := Spec.Gram.liftedEval (f.val.map (·.val)) with hfe
  set ge := Spec.Gram.liftedEval (g.val.map (·.val)) with hge
  set bF := Spec.Gram.liftedEval (big_f.val.map (·.val)) with hbF
  set bG := Spec.Gram.liftedForward (Spec.Gram.gLift (2 ^ d)
    (Math.Gram.gResidues (2 ^ d) (f.val.map (·.val)) (g.val.map (·.val)) (big_f.val.map (·.val)))) with hbG
  rw [hW0] at hwv ⊢
  have hWl : work.length = 4 * 2 ^ d := by
    have := congrArg List.length hwv
    simp only [List.length_map, List.length_append, l1, l2, l3, l4] at this
    rw [Slice.length, this]; ring
  have hn : (Slice.len cross).val = 2 ^ d := by rw [Slice.len_val]; exact hC
  have hn0 : 0 < 2 ^ d := by positivity
  obtain ⟨⟨⟨w0, rest⟩, back⟩, hs0, hw0l, hrestl, hw0v, hrestv, -⟩ := exists_ok_of_spec
    (core.slice.Slice.split_at_mut.spec work (Slice.len cross) (by
      rw [hn, hWl]; exact Nat.le_mul_of_pos_left _ (by norm_num)))
  have hrestl' : rest.length = 3 * 2 ^ d := by
    rw [hrestl, hWl, hn]; exact Nat.sub_eq_of_eq_add (by ring)
  obtain ⟨⟨⟨w1, rest1⟩, back1⟩, hs1, hw1l, hrest1l, hw1v, hrest1v, -⟩ := exists_ok_of_spec
    (core.slice.Slice.split_at_mut.spec rest (Slice.len cross) (by
      rw [hn, hrestl']; exact Nat.le_mul_of_pos_left _ (by norm_num)))
  have hrest1l' : rest1.length = 2 * 2 ^ d := by
    rw [hrest1l, hrestl', hn]; exact Nat.sub_eq_of_eq_add (by ring)
  obtain ⟨⟨⟨w2, w3⟩, back2⟩, hs2, hw2l, hw3l, hw2v, hw3v, -⟩ := exists_ok_of_spec
    (core.slice.Slice.split_at_mut.spec rest1 (Slice.len cross) (by
      rw [hn, hrest1l']; exact Nat.le_mul_of_pos_left _ (by norm_num)))
  rw [hn] at hw0v hrestv hw1v hrest1v hw2v hw3v hw0l hw1l hw2l
  -- the four parts as Spec lists
  have e0 : w0.val.map (·.val) = fe := by
    rw [hw0v, List.map_take, hwv, List.take_left' l1]
  have erest : rest.val.map (·.val) = ge ++ (bF ++ bG) := by
    rw [hrestv, List.map_drop, hwv, List.drop_left' l1]
  have e1 : w1.val.map (·.val) = ge := by
    rw [hw1v, List.map_take, erest, List.take_left' l2]
  have erest1 : rest1.val.map (·.val) = bF ++ bG := by
    rw [hrest1v, List.map_drop, erest, List.drop_left' l2]
  have e2 : w2.val.map (·.val) = bF := by
    rw [hw2v, List.map_take, erest1, List.take_left' l3]
  have e3 : w3.val.map (·.val) = bG := by
    rw [hw3v, List.map_drop, erest1, List.drop_left' l3]
  have hw3l' : w3.length = 2 ^ d := by
    have := congrArg List.length e3; rw [List.length_map, l4] at this; exact this
  unfold preparation.gram_ntt.cross_coefficients
  simp only [lift, hs0, bind_ok, bind_tc_ok, uncurry_apply_pair]
  simp only [hs1, bind_ok, uncurry_apply_pair]
  simp only [hs2, bind_ok, uncurry_apply_pair]
  have gb : ∀ (s : Slice Std.U32) (L : List ℕ), s.val.map (·.val) = L → (∀ x ∈ L, x < Spec.Gram.QQ) →
      ∀ k, (s.val.map (·.val)).getD k 0 < Spec.Gram.QQ := fun s L h hb k => by
    rw [h]; exact getD_lt_of_mem _ _ (by norm_num [Spec.Gram.QQ]) hb k
  have hev : (Slice.len cross).val % 2 = 0 := by rw [hn]; rcases hd2 with rfl | rfl <;> norm_num
  step with cross_coefficients_loop0_triple (Slice.len cross) w0 w1 w3 (w2.val.map (·.val)) hev
    (by rw [hn]; exact hw0l) (by rw [hn]; exact hw1l) (by rw [hn]; exact hw3l')
    (by rw [List.length_map, hn]; exact hw2l)
    (gb _ _ e0 b1) (gb _ _ e1 b2) (gb _ _ e3 b4) (gb _ _ e2 b3) w2 0#usize (by rw [hn]; exact hw2l)
    (by simp) (by
      have hl : (w2.val.map (·.val)).length = (Slice.len cross).val := by
        rw [List.length_map, hn]; exact hw2l
      conv_lhs => rw [list_eq_range_getD (w2.val.map (·.val)), hl]
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rw [show (0#usize : Std.Usize).val = 0 by simp, if_neg (by omega)]) as ⟨bf1, h3a, h3b⟩
  rw [hn, e0, e1, e2, e3] at h3a
  rw [hn] at h3b
  step as ⟨m, hm⟩
  have hmv : m.val = 2 ^ d / 2 := by rw [hm, hn]
  obtain ⟨linv, hl, hlv⟩ := LIFTED_INV_spec
  set CP := Spec.Gram.crossProducts (2 ^ d) fe ge bF bG with hCP
  step with cross_coefficients_loop1_triple linv hl hlv d hd _ bf1 m h3b (by
      rw [h3a]; intro k
      have := getD_lt_of_mem CP _ (by norm_num [Spec.Gram.QQ]) (crossProducts_lt _ _ _ _ _) k
      omega) (by
      rw [hmv]
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · left; rw [h0]; norm_num
      · right; refine ⟨d - 1, by omega, ?_⟩
        rw [show d = (d - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
        simp) rfl as ⟨bf2, h4a, h4b, _⟩
  rw [h3a, hmv] at h4a
  obtain ⟨ls, hls, hlsv⟩ := LIFTED_SCALE_spec
  rw [hls, bind_ok]
  step with scale_index ls Spec.Gram.QQ (Slice.len cross).val hlsv _ (usize_eq_1024 _) as ⟨scale, hscale⟩
  have hsok : ShoupOK Spec.Gram.QQ scale :=
    scaleFor_shoupOK _ _ (by norm_num [Spec.Gram.QQ]) (by norm_num [Spec.Gram.QQ]) scale hscale
  have hcl : (cross.val.map (·.val)).length = (Slice.len cross).val := by
    rw [List.length_map, hn]; exact hC
  step with cross_coefficients_loop2_triple (Slice.len cross) bf2 scale hsok (by rw [hn]; exact h4b)
    (cross.val.map (·.val)) 0#usize cross (by rw [hn]; exact hC) (by simp) (by
      conv_lhs => rw [list_eq_range_getD_gen (cross.val.map (·.val)) 0, hcl]
      apply List.map_congr_left
      intro k _
      simp) as ⟨cross1, h5, h5l⟩
  try simp only [WP.spec_ok]
  refine ⟨?_, by rw [h5l, hn]⟩
  rw [h5, hn, hscale, hn]
  unfold Spec.Gram.crossCoefficients
  simp only [List.take_left' l1, List.drop_left' l1, List.take_left' l2, List.drop_left' l2,
    List.take_left' l3, List.drop_left' l3, ← hCP, h4a]

/-- `bind_lifted` never panics on slices of length `2^d`, `d ∈ {9, 10}` (work buffer of length
`4·2^d`, public-key buffer of length `2^d`) and computes `Spec.Gram.bindLifted`: the returned
flag, the work buffer `fe ‖ ge ‖ big_fe ‖ big_ge` and the public key. -/
theorem bind_lifted_spec (f g big_f : Slice Std.I8) (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : big_f.length = 2 ^ d)
    (work : Slice Std.U32) (pub : Slice Std.U16)
    (hW : work.length = 4 * 2 ^ d) (hP : pub.length = 2 ^ d) :
    ∃ r, preparation.gram_ntt.bind_lifted f g big_f work pub = ok r ∧
      r.1.val = (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val))
        (big_f.val.map (·.val))).1 ∧
      r.2.1.val.map (·.val) = (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val))
        (big_f.val.map (·.val))).2.1 ∧
      r.2.2.val.map (·.val) = (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val))
        (big_f.val.map (·.val))).2.2 ∧
      r.2.1.length = 4 * 2 ^ d ∧ r.2.2.length = 2 ^ d :=
  exists_ok_of_spec (bind_lifted_triple f g big_f d hd h9 hf hg hF work pub hW hP)

/-- `cross_coefficients` never panics on the work buffer left by `bind_lifted` (same `f, g, F`,
`n = 2^d`, `d ∈ {9, 10}`) and an output buffer of length `2^d`, and computes
`Spec.Gram.crossCoefficients`. -/
theorem cross_coefficients_spec (f g big_f : Slice Std.I8) (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : big_f.length = 2 ^ d)
    (work : Slice Std.U32) (cross : Slice Std.I32)
    (hwv : work.val.map (·.val) = (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val))
      (big_f.val.map (·.val))).2.1)
    (hC : cross.length = 2 ^ d) :
    ∃ r, preparation.gram_ntt.cross_coefficients work cross = ok r ∧
      r.2.val.map (·.val) = Spec.Gram.crossCoefficients (2 ^ d)
        (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val)) (big_f.val.map (·.val))).2.1 ∧
      r.2.length = 2 ^ d :=
  exists_ok_of_spec (cross_coefficients_triple f g big_f d hd h9 hf hg hF work cross hwv hC)

/-! ### `gram_coefficients` -/

theorem dot_comm (M x y u v : ℕ) : Spec.Gram.dot M x y u v = Spec.Gram.dot M y x v u := by
  unfold Spec.Gram.dot; rw [Nat.mul_comm x y, Nat.mul_comm u v]

theorem gram_coefficients_loop0_triple (n : Std.Usize) (fe ge : Slice Std.U32) (s0 : List ℕ)
    (hev : n.val % 2 = 0) (hfe : fe.length = n.val) (hge : ge.length = n.val)
    (hfeb : ∀ k, (fe.val.map (·.val)).getD k 0 < Spec.Gram.QQ)
    (hgeb : ∀ k, (ge.val.map (·.val)).getD k 0 < Spec.Gram.QQ) :
    ∀ (sc : Slice Std.U32) (i : Std.Usize), sc.length = n.val → i.val ≤ n.val / 2 →
      sc.val.map (·.val) = (List.range n.val).map (fun k => if k < i.val ∨ n.val - 1 - i.val < k then
        (Spec.Gram.crossProducts n.val (fe.val.map (·.val)) (ge.val.map (·.val)) (fe.val.map (·.val))
          (ge.val.map (·.val))).getD k 0
        else s0.getD k 0) →
      preparation.gram_ntt.gram_coefficients_loop0 sc n fe ge i ⦃ r =>
        r.val.map (·.val) = Spec.Gram.crossProducts n.val (fe.val.map (·.val)) (ge.val.map (·.val))
          (fe.val.map (·.val)) (ge.val.map (·.val)) ∧ r.length = n.val ⦄ := by
  intro sc i hsc hi hscv
  have hQ28 : Spec.Gram.QQ < 2 ^ 28 := by norm_num [Spec.Gram.QQ]
  set CP := Spec.Gram.crossProducts n.val (fe.val.map (·.val)) (ge.val.map (·.val)) (fe.val.map (·.val))
    (ge.val.map (·.val)) with hCP
  have cpget : ∀ k < n.val, CP.getD k 0 = Spec.Gram.dot Spec.Gram.QQ ((fe.val.map (·.val)).getD k 0)
        ((fe.val.map (·.val)).getD (n.val - 1 - k) 0) ((ge.val.map (·.val)).getD k 0)
        ((ge.val.map (·.val)).getD (n.val - 1 - k) 0) :=
    fun k hk => by rw [hCP, Spec.Gram.crossProducts, Math.Gram.getD_map_range, if_pos hk]
  unfold preparation.gram_ntt.gram_coefficients_loop0
  apply loop.spec_decr_nat (fun st : Slice Std.U32 × Std.Usize => n.val - st.2.val)
    (fun st => st.1.length = n.val ∧ st.2.val ≤ n.val / 2 ∧
      st.1.val.map (·.val) = (List.range n.val).map (fun k => if k < st.2.val ∨ n.val - 1 - st.2.val < k
        then CP.getD k 0 else s0.getD k 0))
  · rintro ⟨b, k⟩ ⟨hbl, hk, hbv⟩
    dsimp only at hbl hk hbv ⊢
    unfold preparation.gram_ntt.gram_coefficients_loop0.body
    try simp only [lift]
    step as ⟨h2, hh2⟩
    by_cases hkn : k.val < n.val / 2
    · rw [if_pos (by rw [UScalar.lt_equiv, hh2]; exact hkn)]
      step as ⟨n1, hn1⟩
      step as ⟨j, hj⟩
      have hjv : j.val = n.val - 1 - k.val := by rw [hj, hn1]
      step as ⟨x3, hx3⟩
      step as ⟨x4, hx4⟩
      step as ⟨x5, hx5⟩
      step as ⟨x6, hx6⟩
      have e3 : x3.val = (fe.val.map (·.val)).getD k.val 0 := by rw [hx3, ← vec_getD_val _ _ (by omega)]
      have e4 : x4.val = (fe.val.map (·.val)).getD (n.val - 1 - k.val) 0 := by
        rw [hx4, ← vec_getD_val _ _ (by omega), hjv]
      have e5 : x5.val = (ge.val.map (·.val)).getD k.val 0 := by rw [hx5, ← vec_getD_val _ _ (by omega)]
      have e6 : x6.val = (ge.val.map (·.val)).getD (n.val - 1 - k.val) 0 := by
        rw [hx6, ← vec_getD_val _ _ (by omega), hjv]
      have p1 : x3.val * x4.val < 2 ^ 28 * 2 ^ 28 := Nat.mul_lt_mul''
        (by rw [e3]; have := hfeb k.val; omega)
        (by rw [e4]; have := hfeb (n.val - 1 - k.val); omega)
      have p2 : x5.val * x6.val < 2 ^ 28 * 2 ^ 28 := Nat.mul_lt_mul''
        (by rw [e5]; have := hgeb k.val; omega)
        (by rw [e6]; have := hgeb (n.val - 1 - k.val); omega)
      step with dot_triple 151019521#u32 x3 x4 x5 x6 (by rw [u151_val]; norm_num [Spec.Gram.QQ])
        (by have : (2:ℕ) ^ 28 * 2 ^ 28 * 2 ≤ 2 ^ 64 := by norm_num
            omega) as ⟨w, hw⟩
      step as ⟨b1, hb1⟩
      step as ⟨s, hs⟩
      step as ⟨k1, hk1⟩
      refine ⟨by rw [hs, Slice.set_length, hb1, Slice.set_length]; exact hbl, by omega, ?_, by omega⟩
      rw [hs, hb1, Slice.set_val_eq, Slice.set_val_eq, hjv]
      apply map_set2_range b.val n.val k.val (n.val - 1 - k.val) w w _ _ hbv
      · rw [hw, if_pos (by left; omega), cpget _ (by omega), e3, e4, e5, e6]; rfl
      · rw [hw, if_pos (by right; omega), cpget _ (by omega), e3, e4, e5, e6,
          show n.val - 1 - (n.val - 1 - k.val) = k.val by omega, dot_comm]; rfl
      · intro m hm hmk hmj
        rw [hk1]
        by_cases hm' : m < k.val ∨ n.val - 1 - k.val < m
        · rw [if_pos hm', if_pos (by omega)]
        · rw [if_neg hm', if_neg (by omega)]
    · rw [if_neg (by rw [UScalar.lt_equiv, hh2]; exact hkn), WP.spec_ok]
      refine ⟨?_, hbl⟩
      show b.val.map (·.val) = _
      rw [hbv]
      conv_rhs => rw [list_eq_range_getD CP]
      rw [show CP.length = n.val by simp [hCP, Spec.Gram.crossProducts]]
      apply List.map_congr_left
      intro m hm
      rw [List.mem_range] at hm
      rw [if_pos (by omega)]
  · exact ⟨hsc, hi, hscv⟩

/-- Loop 1 of `gram_coefficients` is loop 1 of `cross_coefficients` (same inverse stages). -/
theorem gram_loop1_eq :
    preparation.gram_ntt.gram_coefficients_loop1 = preparation.gram_ntt.cross_coefficients_loop1 := by
  funext a m
  rfl

theorem gram_coefficients_loop2_triple (n : Std.Usize) (sc : Slice Std.U32)
    (scale : preparation.gram_ntt.Twiddle) (hsc : ShoupOK Spec.Gram.QQ scale)
    (hscl : sc.length = n.val) (c0 : List ℤ) :
    ∀ (i : Std.Usize) (gram : Slice Std.I32), gram.length = n.val / 2 → i.val ≤ n.val / 2 →
      gram.val.map (·.val) = (List.range (n.val / 2)).map (fun k => if k < i.val then
        Spec.Gram.centered Spec.Gram.QQ (Spec.Gram.scaled Spec.Gram.QQ ((sc.val.map (·.val)).getD k 0)
          (twiddleVal scale)) else c0.getD k 0) →
      preparation.gram_ntt.gram_coefficients_loop2 sc gram n i scale ⦃ r =>
        r.val.map (·.val) = (List.range (n.val / 2)).map (fun k => Spec.Gram.centered Spec.Gram.QQ
          (Spec.Gram.scaled Spec.Gram.QQ ((sc.val.map (·.val)).getD k 0) (twiddleVal scale))) ∧
        r.length = n.val / 2 ⦄ := by
  intro i gram hc hi hcv
  unfold preparation.gram_ntt.gram_coefficients_loop2
  apply loop.spec_decr_nat (fun st : Slice Std.I32 × Std.Usize => n.val / 2 - st.2.val)
    (fun st => st.1.length = n.val / 2 ∧ st.2.val ≤ n.val / 2 ∧
      st.1.val.map (·.val) = (List.range (n.val / 2)).map (fun k => if k < st.2.val then
        Spec.Gram.centered Spec.Gram.QQ (Spec.Gram.scaled Spec.Gram.QQ ((sc.val.map (·.val)).getD k 0)
          (twiddleVal scale)) else c0.getD k 0))
  · rintro ⟨c, k⟩ ⟨hcl, hk, hcv'⟩
    dsimp only at hcl hk hcv' ⊢
    unfold preparation.gram_ntt.gram_coefficients_loop2.body
    simp only [lift, Q_SQUARED_spec, bind_tc_ok]
    step as ⟨h2, hh2⟩
    by_cases hkn : k.val < n.val / 2
    · rw [if_pos (by rw [UScalar.lt_equiv, hh2]; exact hkn)]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      have hz' : z.val = Spec.Gram.scaled Spec.Gram.QQ x.val (twiddleVal scale) := by
        rw [hz, hy]; rfl
      have hzlt : z.val < Spec.Gram.QQ := by
        rw [hz', hsc.2, Math.Gram.scaled_eq _ _ _ (by norm_num [Spec.Gram.QQ]) hsc.1 (u32_lt x)]
        exact Nat.mod_lt _ (by norm_num [Spec.Gram.QQ])
      step with centered_triple 151019521#u32 z (by rw [u151_val]; norm_num [Spec.Gram.QQ])
        (by rw [u151_val]; exact hzlt) as ⟨w, hw⟩
      step as ⟨s, hback⟩
      step as ⟨k1, hk1⟩
      refine ⟨by rw [hback, Slice.set_length]; exact hcl, by omega, ?_, by omega⟩
      rw [hback, Slice.set_val_eq]
      apply map_set_range (·.val) c.val (n.val / 2) k.val _ _ _ hcv' hkn
      · rw [hw, hz', hx, ← vec_getD_val _ _ (by omega), hk1, if_pos (by omega)]; rfl
      · intro m hm hmk
        rw [hk1]
        by_cases hm' : m < k.val
        · rw [if_pos hm', if_pos (by omega)]
        · rw [if_neg hm', if_neg (by omega)]
    · rw [if_neg (by rw [UScalar.lt_equiv, hh2]; exact hkn), WP.spec_ok]
      refine ⟨?_, hcl⟩
      show c.val.map (·.val) = _
      rw [hcv', show k.val = n.val / 2 by omega]
      apply List.map_congr_left
      intro m hm
      rw [List.mem_range] at hm
      rw [if_pos hm]
  · exact ⟨hc, hi, hcv⟩

set_option maxHeartbeats 2000000 in
theorem gram_coefficients_triple (f g big_f : Slice Std.I8) (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : big_f.length = 2 ^ d)
    (work : Slice Std.U32) (scratch : Slice Std.U32) (gram : Slice Std.I32)
    (hwv : work.val.map (·.val) = (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val))
      (big_f.val.map (·.val))).2.1)
    (hS : scratch.length = 2 ^ d) (hG : gram.length = 2 ^ d / 2) :
    preparation.gram_ntt.gram_coefficients work scratch gram ⦃ r =>
      r.2.val.map (·.val) = Spec.Gram.gramA (2 ^ d)
        (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val)) (big_f.val.map (·.val))).2.1 ∧
      r.2.length = 2 ^ d / 2 ⦄ := by
  have hd2 : d = 9 ∨ d = 10 := by omega
  have hfl : (f.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hf
  have hgl : (g.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hg
  have hFl : (big_f.val.map (·.val)).length = 2 ^ d := by rw [List.length_map]; exact hF
  obtain ⟨hW0, l1, l2, l3, l4, b1, b2, b3, b4⟩ := bindLifted_parts d hd _ _ _ hfl hgl hFl
    (i8_mem_bound f.val) (i8_mem_bound g.val) (i8_mem_bound big_f.val)
  set fe := Spec.Gram.liftedEval (f.val.map (·.val)) with hfe
  set ge := Spec.Gram.liftedEval (g.val.map (·.val)) with hge
  set bF := Spec.Gram.liftedEval (big_f.val.map (·.val)) with hbF
  set bG := Spec.Gram.liftedForward (Spec.Gram.gLift (2 ^ d)
    (Math.Gram.gResidues (2 ^ d) (f.val.map (·.val)) (g.val.map (·.val)) (big_f.val.map (·.val)))) with hbG
  rw [hW0] at hwv ⊢
  have hWl : work.length = 4 * 2 ^ d := by
    have := congrArg List.length hwv
    simp only [List.length_map, List.length_append, l1, l2, l3, l4] at this
    rw [Slice.length, this]; ring
  have hn : (Slice.len scratch).val = 2 ^ d := by rw [Slice.len_val]; exact hS
  obtain ⟨⟨w0, rest⟩, hs0, hw0l, hrestl, hw0v, hrestv⟩ := exists_ok_of_spec
    (core.slice.Slice.split_at.spec work (Slice.len scratch) (by
      rw [hn, hWl]; exact Nat.le_mul_of_pos_left _ (by norm_num)))
  have hrestl' : rest.length = 3 * 2 ^ d := by
    rw [hrestl, hWl, hn]; exact Nat.sub_eq_of_eq_add (by ring)
  rw [hn] at hw0v hrestv hw0l
  have e0 : w0.val.map (·.val) = fe := by
    rw [hw0v, List.map_take, hwv, List.take_left' l1]
  have erest : rest.val.map (·.val) = ge ++ (bF ++ bG) := by
    rw [hrestv, List.map_drop, hwv, List.drop_left' l1]
  unfold preparation.gram_ntt.gram_coefficients
  simp only [lift, hs0, bind_ok, bind_tc_ok, uncurry_apply_pair, Slice.index_SliceIndexRangeToUsizeSliceInst]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := Slice.len scratch } rest
    (by show (Slice.len scratch).val ≤ rest.length; rw [hn, hrestl']; omega) as ⟨w1, hw1v, hw1l⟩
  have e1 : w1.val.map (·.val) = ge := by
    rw [hw1v]
    show (rest.val.slice 0 (Slice.len scratch).val).map (·.val) = ge
    rw [List.slice, List.drop_zero, Nat.sub_zero, hn, List.map_take, erest, List.take_left' l2]
  have hw1l' : w1.length = 2 ^ d := by rw [hw1l]; exact hn
  have gb : ∀ (s : Slice Std.U32) (L : List ℕ), s.val.map (·.val) = L → (∀ x ∈ L, x < Spec.Gram.QQ) →
      ∀ k, (s.val.map (·.val)).getD k 0 < Spec.Gram.QQ := fun s L h hb k => by
    rw [h]; exact getD_lt_of_mem _ _ (by norm_num [Spec.Gram.QQ]) hb k
  have hev : (Slice.len scratch).val % 2 = 0 := by rw [hn]; rcases hd2 with rfl | rfl <;> norm_num
  step with gram_coefficients_loop0_triple (Slice.len scratch) w0 w1 (scratch.val.map (·.val)) hev
    (by rw [hn]; exact hw0l) (by rw [hn]; exact hw1l') (gb _ _ e0 b1) (gb _ _ e1 b2) scratch 0#usize
    (by rw [hn]; exact hS) (by simp) (by
      have hl : (scratch.val.map (·.val)).length = (Slice.len scratch).val := by
        rw [List.length_map, hn]; exact hS
      conv_lhs => rw [list_eq_range_getD (scratch.val.map (·.val)), hl]
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      rw [show (0#usize : Std.Usize).val = 0 by simp, if_neg (by omega)]) as ⟨sc1, h3a, h3b⟩
  rw [hn, e0, e1] at h3a
  rw [hn] at h3b
  step as ⟨m, hm⟩
  have hmv : m.val = 2 ^ d / 2 := by rw [hm, hn]
  obtain ⟨linv, hl, hlv⟩ := LIFTED_INV_spec
  set CP := Spec.Gram.crossProducts (2 ^ d) fe ge fe ge with hCP
  rw [gram_loop1_eq]
  step with cross_coefficients_loop1_triple linv hl hlv d hd _ sc1 m h3b (by
      rw [h3a]; intro k
      have := getD_lt_of_mem CP _ (by norm_num [Spec.Gram.QQ]) (crossProducts_lt _ _ _ _ _) k
      omega) (by
      rw [hmv]
      right; refine ⟨d - 1, by omega, ?_⟩
      rw [show d = (d - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      simp) rfl as ⟨sc2, h4a, h4b, _⟩
  rw [h3a, hmv] at h4a
  obtain ⟨ls, hls, hlsv⟩ := LIFTED_SCALE_spec
  rw [hls, bind_ok]
  step with scale_index ls Spec.Gram.QQ (Slice.len scratch).val hlsv _ (usize_eq_1024 _) as ⟨scale, hscale⟩
  have hsok : ShoupOK Spec.Gram.QQ scale :=
    scaleFor_shoupOK _ _ (by norm_num [Spec.Gram.QQ]) (by norm_num [Spec.Gram.QQ]) scale hscale
  have hgl' : (gram.val.map (·.val)).length = (Slice.len scratch).val / 2 := by
    rw [List.length_map, hn]; exact hG
  step with gram_coefficients_loop2_triple (Slice.len scratch) sc2 scale hsok (by rw [hn]; exact h4b)
    (gram.val.map (·.val)) 0#usize gram (by rw [hn]; exact hG) (by simp) (by
      conv_lhs => rw [list_eq_range_getD_gen (gram.val.map (·.val)) 0, hgl']
      apply List.map_congr_left
      intro k _
      simp) as ⟨gram1, h5, h5l⟩
  try simp only [WP.spec_ok]
  refine ⟨?_, by rw [h5l, hn]⟩
  rw [h5, hn, hscale, hn]
  unfold Spec.Gram.gramA
  simp only [List.take_left' l1, List.drop_left' l1, List.take_left' l2, ← hCP, h4a]

/-- `gram_coefficients` never panics on the work buffer left by `bind_lifted` (`n = 2^d`,
`d ∈ {9, 10}`), a scratch buffer of length `2^d` and an output buffer of length `2^(d-1)`, and
computes `Spec.Gram.gramA`, the first `n/2` coefficients of `A = f f* + g g*`
(`Math.Spectrum.gramA_eq_gramInput`). -/
theorem gram_coefficients_spec (f g big_f : Slice Std.I8) (d : ℕ) (hd : d ≤ 10) (h9 : 9 ≤ d)
    (hf : f.length = 2 ^ d) (hg : g.length = 2 ^ d) (hF : big_f.length = 2 ^ d)
    (work : Slice Std.U32) (scratch : Slice Std.U32) (gram : Slice Std.I32)
    (hwv : work.val.map (·.val) = (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val))
      (big_f.val.map (·.val))).2.1)
    (hS : scratch.length = 2 ^ d) (hG : gram.length = 2 ^ d / 2) :
    ∃ r, preparation.gram_ntt.gram_coefficients work scratch gram = ok r ∧
      r.2.val.map (·.val) = Spec.Gram.gramA (2 ^ d)
        (Spec.Gram.bindLifted (f.val.map (·.val)) (g.val.map (·.val)) (big_f.val.map (·.val))).2.1 ∧
      r.2.length = 2 ^ d / 2 :=
  exists_ok_of_spec (gram_coefficients_triple f g big_f d hd h9 hf hg hF work scratch gram hwv hS hG)

/-- `Spec.Gram.strictCross` in terms of the two Rust functions and the norm check of
`prepare_key_q64` (definitional). -/
theorem strictCross_eq (f g F : List ℤ) :
    Spec.Gram.strictCross f g F =
      if (Spec.Gram.bindLifted f g F).1 ≠ 0 ∨ Spec.Gram.normSum f.length f g > 16822 then none
      else some ((Spec.Gram.bindLifted f g F).2.2,
        Spec.Gram.crossCoefficients f.length (Spec.Gram.bindLifted f g F).2.1) := rfl

end FalconQ64.Refine.Gram
