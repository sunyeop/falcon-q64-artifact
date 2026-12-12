/-
Output map of the Rust signer: the candidate output map of `signing/mod.rs` against
`Spec.Output` (`reconstructWords`, `candidateAccepted`, `encodeOpt`, `candidateOutcome`) and
the key transforms computed in every attempt.
* `mq::int_to_ntt` / `ntt_to_int` and the `mq2` versions take the table slice `GM[m..2m]` /
  `IGM[hm..2hm]` and re-slice `hi[..ht]` (loop lemmas `*_fwd_mid_body`, `*_inv_mid_body`,
  `*_mid`, `*_outer`; value statements `mq*_int_to_ntt_spec \, \mq*_ntt_to_int_spec`);
* `mq2::signed_to_int` is the vendor formula (`Spec.Output.signedToMod`); its words lie in
  `[1, 18433]` for inputs with `|z| < 18433` (`Wd_signedToIntP`). The reconstruction statements
  `rd_spec`, `recon_triple`, `sc_triple`, `sample_candidate_refines_output_map` therefore assume
  every sampled coordinate satisfies `|z_i| < 18433` (for the last two: when the traversal
  returned `Some`); on a larger coordinate the checked `Q - y`
  of `mq2::sub` can fail (`Math.Output.Aux.mSub_operand_le`), and these coordinates belong to the
  exceptional event `Math.GateEvents.bad` (`gates.tex`, Section `sec:output-map-coupling`);
* `signing_centers`, `reduced_difference`, `reconstruct_candidate` take the raw key bytes `f`, `F`
  of the expanded key (`small_to_int` + `int_to_ntt` run in every attempt): `centers_triple`,
  `rd_spec`, `recon_triple` are stated with the key polynomial behind the bytes,
  `((bytesOf key.val).take n).map (signExtend 8)`, which is `t.f` / `t.bigF` by `Refine.RawFG`
  (`Refine/Storage.lean`, `Refine.from_prepared_rawFG`);
* `gates::candidate_accepted` (`candidate_accepted_triple`: length check, then a loop over
  `i < n`) and `encode` (`encode_triple`: `magnitude_sign`, the in-range check against
  `B_INF = 840`, the encoding loop with its byte count `j`, the capacity check and the zero
  padding) against `Spec.Output.candidateAccepted` and `Spec.Output.encodeOpt`;
* `sample_candidate` reads the sampler bytes from a `shake.Shake256Reader`.

Rust: `implementation/rust/src/{mq.rs, mq2.rs, gates.rs, signing/mod.rs}` (`signing_centers`,
`magnitude_sign`, `encode`, `reduced_difference`, `reconstruct_candidate`, `sample_candidate`).
Spec: `Spec/Output.lean`.
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.Output
import FalconQ64.Math.Output
import FalconQ64.Refine.Storage
import FalconQ64.Refine.Gram

open Aeneas Aeneas.Std Result

/-! ## Proof helpers -/

open Aeneas Aeneas.Std Result
open falcon_scalar FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Refine (bytesOf KeyView specDegree exists_ok_of_spec)
open FalconQ64.Refine.Gram (u32_lt u32_wsub_val u32_wadd_val u32_wmul_val hcastU32_val)
open FalconQ64.Math.Output.Aux

namespace FalconQ64.Refine.DirectOutput.Aux

/-! ### Closed forms of the inner words (Math side) -/

theorem addInner (Q x y : ℕ) (hQ : Q < 2 ^ 15) (hxy : x + y ≤ 2 * Q) :
    wrapAdd 32 (wrapSub 32 Q (x + y)) (Q &&& (wrapSub 32 Q (x + y) / 2 ^ 16)) ≤ Q := by
  unfold wrapSub wrapAdd
  simp only [show (2 : ℕ) ^ 32 = 4294967296 from rfl, show (2 : ℕ) ^ 16 = 65536 from rfl]
  by_cases h : x + y ≤ Q
  · have e1 : (Q + (4294967296 - (x + y) % 4294967296)) % 4294967296 = Q - (x + y) := by omega
    rw [e1, show (Q - (x + y)) / 65536 = 0 by omega, land_Q _ _ (by omega) (Or.inl rfl),
      if_pos rfl]; omega
  · have e1 : (Q + (4294967296 - (x + y) % 4294967296)) % 4294967296 = 4294967296 + Q - (x + y) := by omega
    rw [e1, show (4294967296 + Q - (x + y)) / 65536 = 65535 by omega, land_Q _ _ (by omega) (Or.inr rfl),
      if_neg (show ¬ (65535 : ℕ) = 0 by norm_num)]; omega

theorem subInner (Q x y : ℕ) (hQ : Q < 2 ^ 15) (hx : x ≤ Q) (hy : y ≤ Q) :
    wrapAdd 32 (wrapSub 32 y x) (Q &&& (wrapSub 32 y x / 2 ^ 16)) ≤ Q := by
  unfold wrapSub wrapAdd
  simp only [show (2 : ℕ) ^ 32 = 4294967296 from rfl, show (2 : ℕ) ^ 16 = 65536 from rfl]
  by_cases h : x ≤ y
  · have e1 : (y + (4294967296 - x % 4294967296)) % 4294967296 = y - x := by omega
    rw [e1, show (y - x) / 65536 = 0 by omega, land_Q _ _ (by omega) (Or.inl rfl), if_pos rfl]; omega
  · have e1 : (y + (4294967296 - x % 4294967296)) % 4294967296 = 4294967296 + y - x := by omega
    rw [e1, show (4294967296 + y - x) / 65536 = 65535 by omega, land_Q _ _ (by omega) (Or.inr rfl),
      if_neg (show ¬ (65535 : ℕ) = 0 by norm_num)]; omega

theorem store_val (w : Std.U32) : (UScalar.hcast .I16 (UScalar.cast .U16 w)).val = store w.val := by
  rw [UScalar.hcast_val_eq, UScalar.cast_val_eq]
  simp only [UScalarTy.U16_numBits_eq, IScalarTy.I16_numBits_eq]
  unfold store asSigned
  rw [Int.bmod_def]
  have h1 : w.val % 2 ^ 16 % 2 ^ 16 = w.val % 2 ^ 16 := Nat.mod_mod _ _
  split_ifs <;> push_cast at * <;> omega

/-! ### `mq2` scalar operations -/

theorem mq2Q : (mq2.Q : Std.U32).val = 18433 := by simp [mq2.Q]

theorem mq2_word_val (x : Std.I16) : mq2.word x ⦃ r => r.val = sigWord x.val ⦄ := by
  unfold mq2.word
  simp only [lift, bind_ok, WP.spec_ok, core.convert.num.FromU32U16.from_val_eq]
  rw [IScalar.hcast_val_eq]; simp only [UScalarTy.U16_numBits_eq]; rfl

theorem mq2_add_val (x y : Std.U32) (hx : x.val ≤ 18433) (hy : y.val ≤ 18433) :
    mq2.add x y ⦃ r => r.val = mAdd modP x.val y.val ⦄ := by
  unfold mq2.add
  simp only [lift]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1, _⟩
  have hin := addInner 18433 x.val y.val (by norm_num) (by omega)
  have hv : (core.num.U32.wrapping_add (core.num.U32.wrapping_sub mq2.Q i) (mq2.Q &&& i1)).val =
      wrapAdd 32 (wrapSub 32 18433 (x.val + y.val)) (18433 &&& (wrapSub 32 18433 (x.val + y.val) / 2 ^ 16)) := by
    rw [u32_wadd_val, u32_wsub_val, UScalar.val_and, hi1, Nat.shiftRight_eq_div_pow, u32_wsub_val, mq2Q, hi]
  step as ⟨r, hr⟩
  · rw [hv, mq2Q]; exact hin
  · rw [hr, hv, mq2Q]; rfl

theorem mq2_sub_val (x y : Std.U32) (hx : x.val ≤ 18433) (hy : y.val ≤ 18433) :
    mq2.sub x y ⦃ r => r.val = mSub modP x.val y.val ⦄ := by
  unfold mq2.sub
  simp only [lift]
  step as ⟨i, hi, _⟩
  have hin := subInner 18433 x.val y.val (by norm_num) hx hy
  have hv : (core.num.U32.wrapping_add (core.num.U32.wrapping_sub y x) (mq2.Q &&& i)).val =
      wrapAdd 32 (wrapSub 32 y.val x.val) (18433 &&& (wrapSub 32 y.val x.val / 2 ^ 16)) := by
    rw [u32_wadd_val, u32_wsub_val, UScalar.val_and, hi, Nat.shiftRight_eq_div_pow, u32_wsub_val, mq2Q]
  step as ⟨r, hr⟩
  · rw [hv, mq2Q]; exact hin
  · rw [hr, hv, mq2Q]; rfl

theorem mq2_mred_val (x : Std.U32) : mq2.mred x ⦃ r => r.val = mred modP x.val ⦄ := by
  unfold mq2.mred
  simp only [lift]
  step as ⟨i, hi, _⟩
  have hi' : i.val < 2 ^ 16 := by
    rw [hi, Nat.shiftRight_eq_div_pow, u32_wmul_val]; unfold wrapMul
    have := Nat.mod_lt (x.val * mq2.Q1I.val) (show 0 < 2 ^ 32 by norm_num); omega
  step as ⟨x2, hx2⟩
  · rw [mq2Q, U32.max_eq]; omega
  step as ⟨i1, hi1, _⟩
  step as ⟨r, hr⟩
  rw [hr, hi1, Nat.shiftRight_eq_div_pow, hx2, mq2Q, hi, Nat.shiftRight_eq_div_pow, u32_wmul_val]
  unfold mred; simp [mq2.Q1I, modP]

theorem mq2_mmul_val (x y : Std.U32) (h : x.val * y.val < 2 ^ 32) :
    mq2.mmul x y ⦃ r => r.val = mmul modP x.val y.val ⦄ := by
  unfold mq2.mmul
  step as ⟨i, hi⟩
  apply WP.spec_mono (mq2_mred_val i)
  intro r hr; rw [hr, hi]; rfl

theorem mq2_half_val (x : Std.U32) (hx : x.val ≤ 18433) :
    mq2.half x ⦃ r => r.val = mHalf modP x.val ⦄ := by
  unfold mq2.half
  simp only [lift]
  have hv : (mq2.Q &&& core.num.U32.wrapping_sub 0#u32 (x &&& 1#u32)).val =
      18433 &&& wrapSub 32 0 (x.val &&& 1) := by
    rw [UScalar.val_and, u32_wsub_val, UScalar.val_and, mq2Q]; rfl
  have hle : 18433 &&& wrapSub 32 0 (x.val &&& 1) ≤ 18433 := Nat.and_le_left
  step as ⟨i3, hi3⟩
  step as ⟨r, hr, _⟩
  rw [hr, Nat.shiftRight_eq_div_pow, hi3, hv]; rfl

def iv (l : List Std.I16) : List ℤ := l.map (·.val)

/-- Generic in-place map loop `for i in start..end { d[i] = G i d[i] }`. -/
theorem map_loop (body : core.ops.range.Range Std.Usize → Slice Std.I16 →
      Result (ControlFlow (core.ops.range.Range Std.Usize × Slice Std.I16) (Slice Std.I16)))
    (G : ℕ → ℤ → ℤ) (P : ℕ → ℤ → Prop)
    (hb : ∀ (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16), it.end.val ≤ d.length →
      (it.start.val < it.end.val → P it.start.val ((iv d.val).getD it.start.val 0)) →
      body it d ⦃ r => match r with
        | .done d' => it.end.val ≤ it.start.val ∧ d' = d
        | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
            it.start.val < it.end.val ∧ d'.length = d.length ∧
            iv d'.val = (iv d.val).set it.start.val (G it.start.val ((iv d.val).getD it.start.val 0)) ⦄)
    (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16) (hend : it.end.val ≤ d.length)
    (hP : ∀ k, it.start.val ≤ k → k < it.end.val → P k ((iv d.val).getD k 0)) :
    loop (fun (p : core.ops.range.Range Std.Usize × Slice Std.I16) => body p.1 p.2) (it, d) ⦃ d' =>
      d'.length = d.length ∧
      iv d'.val = (List.range d.length).map (fun k =>
        if it.start.val ≤ k ∧ k < it.end.val then G k ((iv d.val).getD k 0) else (iv d.val).getD k 0) ⦄ := by
  apply loop.spec_decr_nat (fun p : core.ops.range.Range Std.Usize × Slice Std.I16 => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = it.end ∧ it.start.val ≤ p.1.start.val ∧
      p.1.start.val ≤ max it.start.val it.end.val ∧ p.2.length = d.length ∧
      iv p.2.val = (List.range d.length).map (fun k =>
        if it.start.val ≤ k ∧ k < p.1.start.val then G k ((iv d.val).getD k 0) else (iv d.val).getD k 0))
  · rintro ⟨it1, d1⟩ ⟨he, hs, hmx, hl, hv⟩
    dsimp only at he hs hmx hl hv ⊢
    have hd1 : ∀ k, it1.start.val ≤ k → k < d.length → (iv d1.val).getD k 0 = (iv d.val).getD k 0 := by
      intro k hk1 hk2
      rw [hv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk2]
      simp only [Option.map_some, Option.getD_some]
      rw [if_neg (by omega)]
    apply WP.spec_mono (hb it1 d1 (by rw [he, hl]; exact hend) (fun h => by
      rw [hd1 _ le_rfl (by rw [he] at h; omega)]; exact hP _ hs (by rw [he] at h; exact h)))
    rintro (⟨it', d'⟩ | d') h
    · obtain ⟨he', hs', hlt, hl', hv'⟩ := h
      have hlt' : it1.start.val < it.end.val := by rw [← he]; exact hlt
      refine ⟨⟨he'.trans he, show it.start.val ≤ it'.start.val by omega,
        show it'.start.val ≤ max it.start.val it.end.val by omega, hl'.trans hl, ?_⟩, ?_⟩
      · rw [hv', hd1 _ le_rfl (by rw [he] at hlt; omega), hv, hs']
        apply List.ext_getElem (by simp)
        intro k h1 h2
        simp only [List.getElem_set, List.getElem_map, List.getElem_range, List.length_set,
          List.length_map, List.length_range] at h1 h2 ⊢
        split_ifs with c1 c2 c3 <;> (try subst c1) <;> first | rfl | omega
      · show it'.end.val - it'.start.val < it1.end.val - it1.start.val
        rw [he']; omega
    · obtain ⟨hle, rfl⟩ := h
      refine ⟨hl, ?_⟩
      rw [hv]
      apply List.ext_getElem (by simp)
      intro k h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [he] at hle
      split_ifs <;> first | rfl | omega
  · refine ⟨rfl, le_rfl, le_max_left _ _, rfl, ?_⟩
    apply List.ext_getElem (by simp [iv])
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [iv] using h2)]
    simp [iv]

/-- The whole-slice form: `start = 0`, `end = len`. -/
theorem map_loop_full (body : core.ops.range.Range Std.Usize → Slice Std.I16 →
      Result (ControlFlow (core.ops.range.Range Std.Usize × Slice Std.I16) (Slice Std.I16)))
    (G : ℕ → ℤ → ℤ) (P : ℕ → ℤ → Prop)
    (hb : ∀ (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16), it.end.val ≤ d.length →
      (it.start.val < it.end.val → P it.start.val ((iv d.val).getD it.start.val 0)) →
      body it d ⦃ r => match r with
        | .done d' => it.end.val ≤ it.start.val ∧ d' = d
        | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
            it.start.val < it.end.val ∧ d'.length = d.length ∧
            iv d'.val = (iv d.val).set it.start.val (G it.start.val ((iv d.val).getD it.start.val 0)) ⦄)
    (d : Slice Std.I16) (hP : ∀ k, k < d.length → P k ((iv d.val).getD k 0)) :
    loop (fun (p : core.ops.range.Range Std.Usize × Slice Std.I16) => body p.1 p.2)
      ({ start := 0#usize, «end» := Slice.len d }, d) ⦃ d' =>
      d'.length = d.length ∧ iv d'.val = (List.range d.length).map (fun k => G k ((iv d.val).getD k 0)) ⦄ := by
  apply WP.spec_mono (map_loop body G P hb _ d (by simp [Slice.len_val]) (fun k _ hk => hP k (by
    simpa [Slice.len_val] using hk)))
  rintro d' ⟨hl, hv⟩
  refine ⟨hl, ?_⟩
  rw [hv]
  refine List.map_congr_left (fun k hk => ?_)
  rw [List.mem_range] at hk
  rw [if_pos ⟨by simp, by simpa [Slice.len_val] using hk⟩]

theorem iv_getD (d : Slice Std.I16) (k : ℕ) (hk : k < d.length) :
    (iv d.val).getD k 0 = (d.val[k]'(by simpa using hk)).val := by
  simp [iv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk)]

theorem iv_set (d : Slice Std.I16) (k : ℕ) (x : Std.I16) :
    iv (d.val.set k x) = (iv d.val).set k x.val := by simp [iv, List.map_set]

theorem mq2_sti_body_val (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16)
    (hend : it.end.val ≤ d.length) :
    mq2.signed_to_int_loop.body it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val (toRes modP ((iv d.val).getD it.start.val 0)) ⦄ := by
  unfold mq2.signed_to_int_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    step as ⟨i1, hi1⟩
    step as ⟨i4, hi4, _⟩
    step as ⟨s, hs⟩
    try simp only [WP.spec_ok]
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, iv_getD d _ (by omega), ← hi1, store_val]
    congr 1
    unfold toRes
    simp only [u32_wsub_val, u32_wadd_val, UScalar.val_and, hi4, Nat.shiftRight_eq_div_pow,
      mq2Q, hcastU32_val, core.convert.num.FromI32I16.from_val_eq]
    rfl
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

/-- Generic two-slice loop `for j in 0..h { (lo[j], hi[j]) = (A lo[j] hi[j], B lo[j] hi[j]) }`. -/
theorem pair_loop (body : core.ops.range.Range Std.Usize → Slice Std.I16 → Slice Std.I16 →
      Result (ControlFlow (core.ops.range.Range Std.Usize × Slice Std.I16 × Slice Std.I16)
        (Slice Std.I16 × Slice Std.I16)))
    (A B : ℤ → ℤ → ℤ) (P : ℤ → ℤ → Prop)
    (hb : ∀ (it : core.ops.range.Range Std.Usize) (lo hi : Slice Std.I16),
      it.end.val ≤ lo.length → it.end.val ≤ hi.length →
      (it.start.val < it.end.val →
        P ((iv lo.val).getD it.start.val 0) ((iv hi.val).getD it.start.val 0)) →
      body it lo hi ⦃ r => match r with
        | .done p => it.end.val ≤ it.start.val ∧ p = (lo, hi)
        | .cont (it', lo', hi') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
            it.start.val < it.end.val ∧ lo'.length = lo.length ∧ hi'.length = hi.length ∧
            iv lo'.val = (iv lo.val).set it.start.val
              (A ((iv lo.val).getD it.start.val 0) ((iv hi.val).getD it.start.val 0)) ∧
            iv hi'.val = (iv hi.val).set it.start.val
              (B ((iv lo.val).getD it.start.val 0) ((iv hi.val).getD it.start.val 0)) ⦄)
    (h : Std.Usize) (lo hi : Slice Std.I16) (hl : lo.length = h.val) (hh : hi.length = h.val)
    (hP : ∀ k < h.val, P ((iv lo.val).getD k 0) ((iv hi.val).getD k 0)) :
    loop (fun (p : core.ops.range.Range Std.Usize × Slice Std.I16 × Slice Std.I16) => body p.1 p.2.1 p.2.2)
      ({ start := 0#usize, «end» := h }, lo, hi) ⦃ p =>
      p.1.length = h.val ∧ p.2.length = h.val ∧
      iv p.1.val = List.zipWith A (iv lo.val) (iv hi.val) ∧
      iv p.2.val = List.zipWith B (iv lo.val) (iv hi.val) ⦄ := by
  have hlv : (iv lo.val).length = h.val := by simpa [iv] using hl
  have hhv : (iv hi.val).length = h.val := by simpa [iv] using hh
  apply loop.spec_decr_nat
    (fun p : core.ops.range.Range Std.Usize × Slice Std.I16 × Slice Std.I16 => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = h ∧ p.1.start.val ≤ h.val ∧ p.2.1.length = h.val ∧ p.2.2.length = h.val ∧
      iv p.2.1.val = (List.range h.val).map (fun k => if k < p.1.start.val then
        A ((iv lo.val).getD k 0) ((iv hi.val).getD k 0) else (iv lo.val).getD k 0) ∧
      iv p.2.2.val = (List.range h.val).map (fun k => if k < p.1.start.val then
        B ((iv lo.val).getD k 0) ((iv hi.val).getD k 0) else (iv hi.val).getD k 0))
  · rintro ⟨it1, l1, h1⟩ ⟨he, hs, hl1, hh1, hv1, hw1⟩
    dsimp only at he hs hl1 hh1 hv1 hw1 ⊢
    have gl : ∀ k, it1.start.val ≤ k → k < h.val → (iv l1.val).getD k 0 = (iv lo.val).getD k 0 := by
      intro k hk1 hk2
      rw [hv1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk2]
      simp only [Option.map_some, Option.getD_some]; rw [if_neg (by omega)]
    have gh : ∀ k, it1.start.val ≤ k → k < h.val → (iv h1.val).getD k 0 = (iv hi.val).getD k 0 := by
      intro k hk1 hk2
      rw [hw1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk2]
      simp only [Option.map_some, Option.getD_some]; rw [if_neg (by omega)]
    apply WP.spec_mono (hb it1 l1 h1 (by rw [he, hl1]) (by rw [he, hh1]) (fun hlt => by
      rw [he] at hlt
      rw [gl _ le_rfl hlt, gh _ le_rfl hlt]; exact hP _ hlt))
    rintro (⟨it', l', h'⟩ | ⟨l', h'⟩) hr
    · obtain ⟨he', hs', hlt, hl', hh', hv', hw'⟩ := hr
      have hlt' : it1.start.val < h.val := by rw [← he]; exact hlt
      rw [gl _ le_rfl hlt', gh _ le_rfl hlt'] at hv' hw'
      refine ⟨⟨he'.trans he, show it'.start.val ≤ h.val by omega, hl'.trans hl1, hh'.trans hh1, ?_, ?_⟩, ?_⟩
      · rw [hv', hv1, show it'.start.val = it1.start.val + 1 from hs']
        apply List.ext_getElem (by simp)
        intro k k1 k2
        simp only [List.getElem_set, List.getElem_map, List.getElem_range, List.length_set,
          List.length_map, List.length_range] at k1 k2 ⊢
        split_ifs with c1 c2 c3 <;> (try subst c1) <;> first | rfl | omega
      · rw [hw', hw1, show it'.start.val = it1.start.val + 1 from hs']
        apply List.ext_getElem (by simp)
        intro k k1 k2
        simp only [List.getElem_set, List.getElem_map, List.getElem_range, List.length_set,
          List.length_map, List.length_range] at k1 k2 ⊢
        split_ifs with c1 c2 c3 <;> (try subst c1) <;> first | rfl | omega
      · show it'.end.val - it'.start.val < it1.end.val - it1.start.val
        rw [he']; omega
    · obtain ⟨hle, hp⟩ := hr
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [he] at hle
      have hs' : it1.start.val = h.val := by omega
      refine ⟨hl1, hh1, ?_, ?_⟩
      · rw [hv1, hs']
        apply List.ext_getElem (by simp [hlv, hhv])
        intro k k1 k2
        simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith]
        simp only [List.length_map, List.length_range] at k1
        rw [if_pos k1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      · rw [hw1, hs']
        apply List.ext_getElem (by simp [hlv, hhv])
        intro k k1 k2
        simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith]
        simp only [List.length_map, List.length_range] at k1
        rw [if_pos k1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
  · refine ⟨rfl, by simp, hl, hh, ?_, ?_⟩
    · apply List.ext_getElem (by simp [hlv])
      intro k k1 k2
      simp only [List.getElem_map, List.getElem_range]
      rw [if_neg (by simp), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [hlv] using k2)]
      rfl
    · apply List.ext_getElem (by simp [hhv])
      intro k k1 k2
      simp only [List.getElem_map, List.getElem_range]
      rw [if_neg (by simp), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [hhv] using k2)]
      rfl

theorem mred_le (M : Modulus) (hQ1 : 1 ≤ M.Q) (hQ : M.Q < 2 ^ 16) (x : ℕ) : mred M x ≤ M.Q := by
  unfold mred wrapMul
  dsimp only
  have h1 : x * M.Q1I % 2 ^ 32 / 2 ^ 16 < 2 ^ 16 := by
    have := Nat.mod_lt (x * M.Q1I) (show 0 < 2 ^ 32 by norm_num); omega
  have h2 : x * M.Q1I % 2 ^ 32 / 2 ^ 16 * M.Q / 2 ^ 16 < M.Q := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    calc x * M.Q1I % 2 ^ 32 / 2 ^ 16 * M.Q < 2 ^ 16 * M.Q := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = M.Q * 2 ^ 16 := by ring
  omega

theorem sw_nonneg (x : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ 18433) : sigWord x ≤ 18433 ∧ (sigWord x : ℤ) = x := by
  have := sigWord_of x h0 (by omega); omega

/-! ### `mq2::int_to_ntt` -/

def fA (s : ℕ) (x y : ℤ) : ℤ := store (mAdd modP (sigWord x) (mmul modP (sigWord y) s))
def fB (s : ℕ) (x y : ℤ) : ℤ := store (mSub modP (sigWord x) (mmul modP (sigWord y) s))

theorem mq2_fwd_inner_body (sw : Std.U32) (hs : sw.val ≤ 18433) (it : core.ops.range.Range Std.Usize)
    (lo hi : Slice Std.I16) (hlo : it.end.val ≤ lo.length) (hhi : it.end.val ≤ hi.length)
    (hP : it.start.val < it.end.val →
      (0 ≤ (iv lo.val).getD it.start.val 0 ∧ (iv lo.val).getD it.start.val 0 ≤ 18433) ∧
      (0 ≤ (iv hi.val).getD it.start.val 0 ∧ (iv hi.val).getD it.start.val 0 ≤ 18433)) :
    mq2.int_to_ntt_loop0_loop0_loop0.body sw it lo hi ⦃ r => match r with
      | .done p => it.end.val ≤ it.start.val ∧ p = (lo, hi)
      | .cont (it', lo', hi') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ lo'.length = lo.length ∧ hi'.length = hi.length ∧
          iv lo'.val = (iv lo.val).set it.start.val
            (fA sw.val ((iv lo.val).getD it.start.val 0) ((iv hi.val).getD it.start.val 0)) ∧
          iv hi'.val = (iv hi.val).set it.start.val
            (fB sw.val ((iv lo.val).getD it.start.val 0) ((iv hi.val).getD it.start.val 0)) ⦄ := by
  unfold mq2.int_to_ntt_loop0_loop0_loop0.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hP hlt
    have hil : it.start.val < lo.val.length := by simp only [Slice.length] at hlo; omega
    have hih : it.start.val < hi.val.length := by simp only [Slice.length] at hhi; omega
    rw [iv_getD lo _ (by omega)] at a0 a1
    rw [iv_getD hi _ (by omega)] at b0 b1
    step as ⟨i, hi_⟩
    step with mq2_word_val as ⟨x1, hx1⟩
    step as ⟨i1, hi1⟩
    step with mq2_word_val as ⟨y1, hy1⟩
    have ha := sw_nonneg i.val (by rw [hi_]; exact a0) (by rw [hi_]; exact a1)
    have hb := sw_nonneg i1.val (by rw [hi1]; exact b0) (by rw [hi1]; exact b1)
    step with mq2_mmul_val as ⟨x2, hx2⟩
    have hx2le : x2.val ≤ 18433 := by rw [hx2]; exact mred_le modP (by norm_num) (by norm_num) _
    step with mq2_add_val as ⟨i3, hi3⟩
    step as ⟨s1, hs1'⟩
    step with mq2_sub_val as ⟨i6, hi6⟩
    step as ⟨s2, hs2'⟩
    refine ⟨he1, hs1, hlt, by simp [hs1'], by simp [hs2'], ?_, ?_⟩
    · rw [hs1', Slice.set_val_eq, iv_set, store_val, hi3, hx1, hx2, hy1, iv_getD lo _ (by omega),
        iv_getD hi _ (by omega), ← hi_, ← hi1]; rfl
    · rw [hs2', Slice.set_val_eq, iv_set, store_val, hi6, hx1, hx2, hy1, iv_getD lo _ (by omega),
        iv_getD hi _ (by omega), ← hi_, ← hi1]; rfl
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq2_fwd_inner (sw : Std.U32) (hs : sw.val ≤ 18433) (h : Std.Usize) (lo hi : Slice Std.I16)
    (hl : lo.length = h.val) (hh : hi.length = h.val)
    (hW : ∀ k < h.val, (0 ≤ (iv lo.val).getD k 0 ∧ (iv lo.val).getD k 0 ≤ 18433) ∧
      (0 ≤ (iv hi.val).getD k 0 ∧ (iv hi.val).getD k 0 ≤ 18433)) :
    mq2.int_to_ntt_loop0_loop0_loop0 { start := 0#usize, «end» := h } sw lo hi ⦃ p =>
      p.1.length = h.val ∧ p.2.length = h.val ∧
      iv p.1.val = List.zipWith (fA sw.val) (iv lo.val) (iv hi.val) ∧
      iv p.2.val = List.zipWith (fB sw.val) (iv lo.val) (iv hi.val) ⦄ := by
  unfold mq2.int_to_ntt_loop0_loop0_loop0
  exact pair_loop _ (fA sw.val) (fB sw.val)
    (fun x y => (0 ≤ x ∧ x ≤ 18433) ∧ (0 ≤ y ∧ y ≤ 18433))
    (fun it lo hi h1 h2 h3 => mq2_fwd_inner_body sw hs it lo hi h1 h2 h3) h lo hi hl hh hW

theorem iv_setSlice (l : List Std.I16) (j : ℕ) (X : List Std.I16) :
    iv (l.setSlice! j X) = (iv l).setSlice! j (iv X) := by
  simp [iv, List.setSlice!, List.map_take, List.map_drop]

theorem setSlice_zero_full {α : Type} (l x : List α) (h : x.length = l.length) :
    l.setSlice! 0 x = x := by
  simp [List.setSlice!, h]

theorem setSlice_app (P R X : List ℤ) (hX : X.length ≤ R.length) :
    (P ++ R).setSlice! P.length X = P ++ X ++ R.drop X.length := by
  simp only [List.setSlice!, List.length_append]
  rw [show min X.length (P.length + R.length - P.length) = X.length by omega]
  simp [List.take_append_of_le_length (le_refl _), List.drop_append_of_le_length, List.take_of_length_le hX]

theorem iv_length (l : List Std.I16) : (iv l).length = l.length := by simp [iv]

/-- The block function of a forward stage. -/
def fwdBl (m t : ℕ) (d0 : List ℤ) (i : ℕ) : List ℤ :=
  fwdBlock modP (gm modP (i + m)) (((d0.drop (i * t)).take t).take (t / 2))
    (((d0.drop (i * t)).take t).drop (t / 2))

theorem fwdBl_length (m t : ℕ) (d0 : List ℤ) (i : ℕ) (ht : t % 2 = 0) (hi : i * t + t ≤ d0.length) :
    (fwdBl m t d0 i).length = t := by
  simp only [fwdBl, fwdBlock, List.length_append, List.length_zipWith, List.length_take,
    List.length_drop]
  omega

theorem flatMap_fwdBl_length (m t : ℕ) (d0 : List ℤ) (ht : t % 2 = 0) (hd : m * t ≤ d0.length) (i : ℕ)
    (hi : i ≤ m) : ((List.range i).flatMap (fwdBl m t d0)).length = i * t := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [fwdBl_length m t d0 i ht (by nlinarith)]; ring

theorem zipWith_P (f : ℤ → ℤ → ℤ) (P : ℤ → Prop) (hf : ∀ a b, P (f a b)) :
    ∀ (l l' : List ℤ), ∀ x ∈ List.zipWith f l l', P x := by
  intro l
  induction l with
  | nil => intro l' x hx; simp at hx
  | cons a tl ih =>
    intro l' x hx
    cases l' with
    | nil => simp at hx
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hf a b
      · exact ih bs x hx

theorem store_mQ (M : Modulus) (hQ : M.Q < 2 ^ 15) (r : ℕ) (hr : r ≤ M.Q) : 0 ≤ store r ∧ store r ≤ M.Q := by
  rw [store_of r (by omega)]; omega

theorem fA_range (s : ℕ) (x y : ℤ) : 0 ≤ fA s x y ∧ fA s x y ≤ 18433 := by
  unfold fA; exact store_mQ modP (by norm_num) _ (by unfold mAdd; simp)

theorem fB_range (s : ℕ) (x y : ℤ) : 0 ≤ fB s x y ∧ fB s x y ≤ 18433 := by
  unfold fB; exact store_mQ modP (by norm_num) _ (by unfold mSub; simp)

theorem mq2_GM_get (i : ℕ) (hi : i < 1024) : (mq2.GM.val[i]'(by simpa using hi)).val = gm modP i := by
  have h : mq2.GM.val.map (·.val) = (List.range 1024).map (gm modP) := by decide +kernel
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_range hi] at this
  rw [List.getElem?_eq_getElem (by simpa using hi)] at this
  simpa using this

theorem mq2_fwd_mid_body (t ht : Std.Usize) (gs : Slice Std.U16) (m : ℕ)
    (iter : core.ops.range.Range Std.Usize) (d : Slice Std.I16)
    (j0 : Std.Usize) (d0 : List ℤ) (hd0 : d0.length = m * t.val) (hn : d.length = m * t.val)
    (ht2 : t.val = 2 * ht.val) (hm : 2 * m ≤ 1024)
    (hgl : gs.length = m) (hgv : ∀ i < m, (gs.val.getD i 0#u16).val = gm modP (i + m))
    (hend : iter.end.val = m) (hj0 : j0.val = iter.start.val * t.val) (hsm : iter.start.val ≤ m)
    (hinv : iv d.val = (List.range iter.start.val).flatMap (fwdBl m t.val d0) ++
      d0.drop (iter.start.val * t.val))
    (hW : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 18433) :
    mq2.int_to_ntt_loop0_loop0.body t ht gs iter d j0 ⦃ r => match r with
      | .done d' => iter.end.val ≤ iter.start.val ∧ d' = d
      | .cont (it', d', j0') => it'.end = iter.end ∧ it'.start.val = iter.start.val + 1 ∧
          iter.start.val < iter.end.val ∧ d'.length = d.length ∧
          j0'.val = it'.start.val * t.val ∧
          iv d'.val = (List.range it'.start.val).flatMap (fwdBl m t.val d0) ++
            d0.drop (it'.start.val * t.val) ∧
          (∀ x ∈ iv d'.val, 0 ≤ x ∧ x ≤ 18433) ⦄ := by
  unfold mq2.int_to_ntt_loop0_loop0.body
  by_cases hlt : iter.start.val < iter.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec iter hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    rw [hend] at hlt
    have ht0 : t.val % 2 = 0 := by omega
    have hle : (iter.start.val + 1) * t.val ≤ m * t.val := Nat.mul_le_mul_right _ (by omega)
    have hle' : iter.start.val * t.val + t.val ≤ d.length := by rw [hn]; nlinarith
    have hpre := flatMap_fwdBl_length m t.val d0 ht0 (by omega) iter.start.val hsm
    have hgi : iter.start.val < gs.val.length := by simp only [Slice.length] at hgl; omega
    simp only [lift]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s1, back1, hs1v, hs1l, hback1⟩
    step as ⟨lo, hi, back2, hlo1, hhi1, hlov, hhiv, hback2⟩
    · rw [hs1l, hi3]; omega
    have hs1l' : s1.length = t.val := by rw [hs1l, hi3]; omega
    have hhil : hi.length = ht.val := by rw [hhi1, hs1l']; omega
    have hhil2 : ht.val ≤ hi.length := by omega
    step as ⟨hj, back3, hhjv, hhjl, hback3⟩
    have hhj : hj.val = hi.val := by
      rw [hhjv, List.slice_zero_j]
      exact List.take_of_length_le (by simp only [Slice.length] at hhil; omega)
    have hhjl' : hj.length = ht.val := by
      simp only [Slice.length] at hhil ⊢; rw [hhj]; exact hhil
    have hdrop : (iv d.val).drop (iter.start.val * t.val) = d0.drop (iter.start.val * t.val) := by
      rw [hinv, List.drop_left' hpre]
    have hs1iv : iv s1.val = (d0.drop (iter.start.val * t.val)).take t.val := by
      rw [hs1v, List.slice, hi3, hj0, show iter.start.val * t.val + t.val - iter.start.val * t.val = t.val by omega]
      rw [show iv (List.take t.val (List.drop (iter.start.val * t.val) d.val)) =
        ((iv d.val).drop (iter.start.val * t.val)).take t.val by simp [iv, List.map_take, List.map_drop], hdrop]
    have hlov' : iv lo.val = ((d0.drop (iter.start.val * t.val)).take t.val).take ht.val := by
      rw [hlov, show iv (List.take ht.val s1.val) = (iv s1.val).take ht.val by simp [iv, List.map_take], hs1iv]
    have hhiv' : iv hj.val = ((d0.drop (iter.start.val * t.val)).take t.val).drop ht.val := by
      rw [hhj, hhiv, show iv (List.drop ht.val s1.val) = (iv s1.val).drop ht.val by simp [iv, List.map_drop], hs1iv]
    have hsv : (core.convert.num.FromU32U16.from i2).val = gm modP (iter.start.val + m) := by
      rw [core.convert.num.FromU32U16.from_val_eq]
      have hg := hgv iter.start.val hlt
      rw [List.getD_eq_getElem _ _ hgi] at hg
      rw [hi2]; exact hg
    have hsQ : (core.convert.num.FromU32U16.from i2).val ≤ 18433 := by
      rw [hsv]; exact (Nat.mod_lt _ (by norm_num)).le
    have hsub : ∀ x ∈ (d0.drop (iter.start.val * t.val)), 0 ≤ x ∧ x ≤ 18433 := by
      intro x hx; apply hW; rw [hinv]; exact List.mem_append_right _ hx
    have hWlo : ∀ k < ht.val, (0 ≤ (iv lo.val).getD k 0 ∧ (iv lo.val).getD k 0 ≤ 18433) ∧
        (0 ≤ (iv hj.val).getD k 0 ∧ (iv hj.val).getD k 0 ≤ 18433) := by
      intro k hk
      have hlo' : k < (iv lo.val).length := by
        have : (iv lo.val).length = ht.val := by rw [iv_length]; exact hlo1
        omega
      have hhi' : k < (iv hj.val).length := by
        have : (iv hj.val).length = ht.val := by rw [iv_length]; exact hhjl'
        omega
      constructor
      · apply hsub
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlo', Option.getD_some]
        have hm := List.getElem_mem hlo'
        generalize (iv lo.val)[k] = x at hm ⊢
        rw [hlov'] at hm
        exact List.mem_of_mem_take (List.mem_of_mem_take hm)
      · apply hsub
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhi', Option.getD_some]
        have hm := List.getElem_mem hhi'
        generalize (iv hj.val)[k] = x at hm ⊢
        rw [hhiv'] at hm
        exact List.mem_of_mem_take (List.mem_of_mem_drop hm)
    step with mq2_fwd_inner _ hsQ ht lo hj hlo1 hhjl' hWlo as ⟨lo1, hi1, hl1, hh1, hv1, hw1⟩
    step as ⟨j01, hj01⟩
    have hb3 : (back3 hi1).val = hi1.val := by
      rw [hback3]; apply setSlice_zero_full
      simp only [Slice.length] at hh1 hhil; omega
    have hb3l : (back3 hi1).length = s1.length - ht.val := by
      simp only [Slice.length] at hh1 hs1l' ⊢; rw [hb3]; omega
    have hb2 := (hback2 lo1 (back3 hi1) (by rw [hl1]) hb3l).1
    refine ⟨he1, hs1, by rw [hend]; exact hlt, ?_, ?_, ?_, ?_⟩
    · rw [hback1]; simp
    · rw [hj01, hj0, hs1]; ring
    · rw [hback1, Slice.setSlice!_val, hb2, hb3, iv_setSlice, hj0, hinv]
      have hX : iv (lo1.val ++ hi1.val) = fwdBl m t.val d0 iter.start.val := by
        rw [show iv (lo1.val ++ hi1.val) = iv lo1.val ++ iv hi1.val by simp [iv], hv1, hw1, hlov', hhiv', hsv,
          show ht.val = t.val / 2 by omega]
        rfl
      rw [hX, ← hpre, setSlice_app _ _ _ (by
        rw [fwdBl_length _ _ _ _ ht0 (by omega), List.length_drop]; omega)]
      rw [hs1, List.range_succ, List.flatMap_append, List.drop_drop, fwdBl_length _ _ _ _ ht0 (by omega), hpre]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      congr 2; ring
    · intro x hx
      rw [hback1, Slice.setSlice!_val, hb2, hb3, iv_setSlice] at hx
      simp only [List.setSlice!, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hW x (List.mem_of_mem_take hx)
      · have hx' := List.mem_of_mem_take hx
        rw [show iv (lo1.val ++ hi1.val) = iv lo1.val ++ iv hi1.val by simp [iv], hv1, hw1,
          List.mem_append] at hx'
        rcases hx' with h | h
        · exact zipWith_P _ (fun x => 0 ≤ x ∧ x ≤ 18433) (fA_range _) _ _ x h
        · exact zipWith_P _ (fun x => 0 ≤ x ∧ x ≤ 18433) (fB_range _) _ _ x h
      · exact hW x (List.mem_of_mem_drop hx)
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq2_fwd_mid (d : Slice Std.I16) (t ht : Std.Usize) (gs : Slice Std.U16) (m : Std.Usize)
    (hn : d.length = m.val * t.val) (ht2 : t.val = 2 * ht.val) (hm : 2 * m.val ≤ 1024)
    (hgl : gs.length = m.val) (hgv : ∀ i < m.val, (gs.val.getD i 0#u16).val = gm modP (i + m.val))
    (hW : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 18433) :
    mq2.int_to_ntt_loop0_loop0 { start := 0#usize, «end» := m } d t ht 0#usize gs ⦃ d' =>
      d'.length = d.length ∧ iv d'.val = fwdStage modP m.val t.val (iv d.val) ∧
      (∀ x ∈ iv d'.val, 0 ≤ x ∧ x ≤ 18433) ⦄ := by
  have hd0 : (iv d.val).length = m.val * t.val := by rw [iv_length]; exact hn
  unfold mq2.int_to_ntt_loop0_loop0
  apply loop.spec_decr_nat (fun p : core.ops.range.Range Std.Usize × Slice Std.I16 × Std.Usize =>
      p.1.end.val - p.1.start.val)
    (fun p => p.1.end = m ∧ p.1.start.val ≤ m.val ∧ p.2.1.length = d.length ∧
      p.2.2.val = p.1.start.val * t.val ∧
      iv p.2.1.val = (List.range p.1.start.val).flatMap (fwdBl m.val t.val (iv d.val)) ++
        (iv d.val).drop (p.1.start.val * t.val) ∧
      (∀ x ∈ iv p.2.1.val, 0 ≤ x ∧ x ≤ 18433))
  · rintro ⟨it, dd, jj⟩ ⟨he, hs, hl, hj, hv, hw⟩
    dsimp only at he hs hl hj hv hw ⊢
    apply WP.spec_mono (mq2_fwd_mid_body t ht gs m.val it dd jj (iv d.val) hd0 (by rw [hl]; exact hn) ht2 hm
      hgl hgv (by rw [he]) hj hs hv hw)
    rintro (⟨it', d', j'⟩ | d') h
    · obtain ⟨he', hs', hlt', hl', hj', hv', hw'⟩ := h
      refine ⟨⟨he'.trans he, show it'.start.val ≤ m.val by rw [he] at hlt'; omega, hl'.trans hl, hj', hv', hw'⟩, ?_⟩
      show it'.end.val - it'.start.val < it.end.val - it.start.val
      rw [he']; omega
    · obtain ⟨hle, rfl⟩ := h
      rw [he] at hle
      have hsm : it.start.val = m.val := by omega
      refine ⟨hl, ?_, hw⟩
      rw [hv, hsm, List.drop_of_length_le (by rw [hd0]), List.append_nil]
      rfl
  · refine ⟨rfl, by simp, rfl, by simp, by simp, hW⟩

theorem mq2_fwd_outer (d0 : List ℤ) (D : ℕ) (hD : D ≤ 10) (hd0 : d0.length = 2 ^ D)
    (d : Slice Std.I16) (t m : Std.Usize) (k : ℕ) (hk : k ≤ D) (hm : m.val = 2 ^ k)
    (ht : t.val = 2 ^ (D - k)) (hl : d.length = 2 ^ D) (hW : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 18433)
    (hinv : fwdLoop modP (2 ^ D - k) (2 ^ k) (2 ^ (D - k)) (iv d.val) = intToNtt modP d0) :
    mq2.int_to_ntt_loop0 d t m ⦃ r => r.length = 2 ^ D ∧ iv r.val = intToNtt modP d0 ⦄ := by
  unfold mq2.int_to_ntt_loop0
  apply loop.spec_decr_nat (fun p : Slice Std.I16 × Std.Usize × Std.Usize => D - Nat.log2 p.2.2.val)
    (fun p => ∃ k, k ≤ D ∧ p.2.2.val = 2 ^ k ∧ p.2.1.val = 2 ^ (D - k) ∧ p.1.length = 2 ^ D ∧
      (∀ x ∈ iv p.1.val, 0 ≤ x ∧ x ≤ 18433) ∧
      fwdLoop modP (2 ^ D - k) (2 ^ k) (2 ^ (D - k)) (iv p.1.val) = intToNtt modP d0)
  · rintro ⟨dd, tt, mm⟩ ⟨k, hk, hm, ht, hl, hW, hinv⟩
    dsimp only at hk hm ht hl hW hinv ⊢
    unfold mq2.int_to_ntt_loop0.body
    have hlen : (iv dd.val).length = 2 ^ D := by rw [iv_length]; exact hl
    by_cases hlt : k < D
    · have hlt2 : mm.val < dd.length := by rw [hm, hl]; exact Nat.pow_lt_pow_right (by norm_num) hlt
      rw [if_pos (by scalar_tac)]
      have htp : tt.val = 2 * 2 ^ (D - k - 1) := by rw [ht, ← pow_succ']; congr 1; omega
      have hpk : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      step as ⟨htt, hhtt, _⟩
      · rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have hhtv : htt.val = 2 ^ (D - k - 1) := by rw [hhtt, Nat.shiftRight_eq_div_pow, htp]; omega
      have hm2 : 2 * mm.val ≤ 1024 := by rw [hm]; omega
      step as ⟨i1, hi1⟩
      step as ⟨gs, hgsv, hgsl⟩
      have hi1v : i1.val = 2 * mm.val := by scalar_tac
      have hgl : gs.length = mm.val := by rw [hgsl, hi1v]; omega
      have hgv : ∀ i < mm.val, (gs.val.getD i 0#u16).val = gm modP (i + mm.val) := by
        intro i hi
        have hlt' : mm.val + i < 1024 := by omega
        have hgl' : i < gs.val.length := by simp only [Slice.length] at hgl; omega
        have e1 : gs.val.getD i 0#u16 = mq2.GM.val.getD (mm.val + i) 0#u16 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hgsv, List.slice,
            List.getElem?_take, if_pos (by rw [hi1v]; omega), List.getElem?_drop]
          first | rfl | simp [Array.to_slice]
        rw [e1, List.getD_eq_getElem _ _ (by simpa using hlt'), mq2_GM_get _ hlt', Nat.add_comm]
      step with mq2_fwd_mid dd tt htt gs mm (by rw [hl, hm, htp, ← pow_succ', ← pow_add]; congr 1; omega)
        (by rw [htp, hhtv]) hm2 hgl hgv hW as ⟨d1, hd1l, hd1v, hd1w⟩
      step as ⟨m1, hm1, _⟩
      · rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have hm1v : m1.val = 2 ^ (k + 1) := by
        have hsz : mm.val * 2 < Usize.size := by have := FalconQ64.Refine.StorageAux.usize_size_gt; rw [hm]; omega
        rw [hm1, Nat.shiftLeft_eq, pow_one, Nat.mod_eq_of_lt hsz, hm, pow_succ]
      refine ⟨⟨k + 1, by omega, hm1v, by rw [hhtv]; congr 1, by rw [hd1l, hl], hd1w, ?_⟩, ?_⟩
      · rw [← hinv, hd1v, hm, ht]
        symm
        have hkD : k < 2 ^ D := lt_of_lt_of_le hlt (Nat.lt_two_pow_self).le
        rw [show 2 ^ D - k = (2 ^ D - (k + 1)) + 1 by omega]
        simp only [fwdLoop]
        rw [if_pos (by rw [hlen]; exact Nat.pow_lt_pow_right (by norm_num) hlt), show 2 * 2 ^ k = 2 ^ (k + 1) by ring,
          show 2 ^ (D - k) / 2 = 2 ^ (D - (k + 1)) by
            rw [show D - k = (D - (k + 1)) + 1 by omega, pow_succ]; simp]
      · show D - Nat.log2 m1.val < D - Nat.log2 mm.val
        rw [hm1v, hm, Nat.log2_two_pow, Nat.log2_two_pow]; omega
    · have hkD : k = D := by omega
      subst hkD
      have hmeq : mm.val = dd.length := by rw [hm, hl]
      rw [if_neg (by scalar_tac)]
      simp only [WP.spec_ok]
      refine ⟨hl, ?_⟩
      rw [← hinv]
      cases h : 2 ^ k - k with
      | zero => rfl
      | succ f => simp only [fwdLoop]; rw [if_neg (by rw [hlen]; simp)]
  · exact ⟨k, hk, hm, ht, hl, hW, hinv⟩

theorem mq2_int_to_ntt_spec' (d : Slice Std.I16) (hl : d.length = 512 ∨ d.length = 1024)
    (hd : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 18433) :
    ∃ r, mq2.int_to_ntt d = ok r ∧ iv r.val = intToNtt modP (iv d.val) := by
  obtain ⟨D, hD, hDl⟩ : ∃ D, D ≤ 10 ∧ d.length = 2 ^ D := by
    rcases hl with h | h
    · exact ⟨9, by norm_num, by rw [h]; norm_num⟩
    · exact ⟨10, by norm_num, by rw [h]; norm_num⟩
  have hlen : (iv d.val).length = 2 ^ D := by rw [iv_length]; exact hDl
  have h := mq2_fwd_outer (iv d.val) D hD hlen d (Slice.len d) 1#usize 0 (by omega) (by simp)
    (by simp [hDl]) hDl hd (by simp only [Nat.sub_zero, pow_zero]; unfold intToNtt; rw [hlen])
  unfold mq2.int_to_ntt
  obtain ⟨r, hr, _, hv⟩ := FalconQ64.Refine.exists_ok_of_spec h
  exact ⟨r, hr, hv⟩

def gA (s : ℕ) (x y : ℤ) : ℤ := store (mHalf modP (mAdd modP (sigWord x) (sigWord y)))
def gB (s : ℕ) (x y : ℤ) : ℤ := store (mmul modP (mSub modP (sigWord x) (sigWord y)) s)

theorem mq2_inv_inner_body (sw : Std.U32) (hs : sw.val ≤ 18433) (it : core.ops.range.Range Std.Usize)
    (lo hi : Slice Std.I16) (hlo : it.end.val ≤ lo.length) (hhi : it.end.val ≤ hi.length)
    (hP : it.start.val < it.end.val →
      (0 ≤ (iv lo.val).getD it.start.val 0 ∧ (iv lo.val).getD it.start.val 0 ≤ 18433) ∧
      (0 ≤ (iv hi.val).getD it.start.val 0 ∧ (iv hi.val).getD it.start.val 0 ≤ 18433)) :
    mq2.ntt_to_int_loop0_loop0_loop0.body sw it lo hi ⦃ r => match r with
      | .done p => it.end.val ≤ it.start.val ∧ p = (lo, hi)
      | .cont (it', lo', hi') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ lo'.length = lo.length ∧ hi'.length = hi.length ∧
          iv lo'.val = (iv lo.val).set it.start.val
            (gA sw.val ((iv lo.val).getD it.start.val 0) ((iv hi.val).getD it.start.val 0)) ∧
          iv hi'.val = (iv hi.val).set it.start.val
            (gB sw.val ((iv lo.val).getD it.start.val 0) ((iv hi.val).getD it.start.val 0)) ⦄ := by
  unfold mq2.ntt_to_int_loop0_loop0_loop0.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hP hlt
    have hil : it.start.val < lo.val.length := by simp only [Slice.length] at hlo; omega
    have hih : it.start.val < hi.val.length := by simp only [Slice.length] at hhi; omega
    rw [iv_getD lo _ (by omega)] at a0 a1
    rw [iv_getD hi _ (by omega)] at b0 b1
    step as ⟨i, hi_⟩
    step with mq2_word_val as ⟨x1, hx1⟩
    step as ⟨i1, hi1⟩
    step with mq2_word_val as ⟨y1, hy1⟩
    have ha := sw_nonneg i.val (by rw [hi_]; exact a0) (by rw [hi_]; exact a1)
    have hb := sw_nonneg i1.val (by rw [hi1]; exact b0) (by rw [hi1]; exact b1)
    step with mq2_add_val as ⟨i2, hi2⟩
    have hi2le : i2.val ≤ 18433 := by rw [hi2]; unfold mAdd; simp
    step with mq2_half_val as ⟨i3, hi3⟩
    step as ⟨s1, hs1'⟩
    step with mq2_sub_val as ⟨i6, hi6⟩
    have hi6le : i6.val ≤ 18433 := by rw [hi6]; unfold mSub; simp
    step with mq2_mmul_val as ⟨i7, hi7⟩
    step as ⟨s2, hs2'⟩
    refine ⟨he1, hs1, hlt, by simp [hs1'], by simp [hs2'], ?_, ?_⟩
    · rw [hs1', Slice.set_val_eq, iv_set, store_val, hi3, hi2, hx1, hy1, iv_getD lo _ (by omega),
        iv_getD hi _ (by omega), ← hi_, ← hi1]; rfl
    · rw [hs2', Slice.set_val_eq, iv_set, store_val, hi7, hi6, hx1, hy1, iv_getD lo _ (by omega),
        iv_getD hi _ (by omega), ← hi_, ← hi1]; rfl
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq2_inv_inner (sw : Std.U32) (hs : sw.val ≤ 18433) (h : Std.Usize) (lo hi : Slice Std.I16)
    (hl : lo.length = h.val) (hh : hi.length = h.val)
    (hW : ∀ k < h.val, (0 ≤ (iv lo.val).getD k 0 ∧ (iv lo.val).getD k 0 ≤ 18433) ∧
      (0 ≤ (iv hi.val).getD k 0 ∧ (iv hi.val).getD k 0 ≤ 18433)) :
    mq2.ntt_to_int_loop0_loop0_loop0 { start := 0#usize, «end» := h } sw lo hi ⦃ p =>
      p.1.length = h.val ∧ p.2.length = h.val ∧
      iv p.1.val = List.zipWith (gA sw.val) (iv lo.val) (iv hi.val) ∧
      iv p.2.val = List.zipWith (gB sw.val) (iv lo.val) (iv hi.val) ⦄ := by
  unfold mq2.ntt_to_int_loop0_loop0_loop0
  exact pair_loop _ (gA sw.val) (gB sw.val)
    (fun x y => (0 ≤ x ∧ x ≤ 18433) ∧ (0 ≤ y ∧ y ≤ 18433))
    (fun it lo hi h1 h2 h3 => mq2_inv_inner_body sw hs it lo hi h1 h2 h3) h lo hi hl hh hW

/-- The block function of an inverse stage. -/
def invBl (m t : ℕ) (d0 : List ℤ) (i : ℕ) : List ℤ :=
  invBlock modP (igm modP (i + m)) (((d0.drop (i * t)).take t).take (t / 2))
    (((d0.drop (i * t)).take t).drop (t / 2))

theorem invBl_length (m t : ℕ) (d0 : List ℤ) (i : ℕ) (ht : t % 2 = 0) (hi : i * t + t ≤ d0.length) :
    (invBl m t d0 i).length = t := by
  simp only [invBl, invBlock, List.length_append, List.length_zipWith, List.length_take,
    List.length_drop]
  omega

theorem flatMap_invBl_length (m t : ℕ) (d0 : List ℤ) (ht : t % 2 = 0) (hd : m * t ≤ d0.length) (i : ℕ)
    (hi : i ≤ m) : ((List.range i).flatMap (invBl m t d0)).length = i * t := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [invBl_length m t d0 i ht (by nlinarith)]; ring

theorem gA_range (s : ℕ) (x y : ℤ) : 0 ≤ gA s x y ∧ gA s x y ≤ 18433 := by
  unfold gA; apply store_mQ modP (by norm_num)
  have h1 : mAdd modP (sigWord x) (sigWord y) ≤ 18433 := by unfold mAdd; simp
  have h2 : 18433 &&& wrapSub 32 0 (mAdd modP (sigWord x) (sigWord y) &&& 1) ≤ 18433 := Nat.and_le_left
  unfold mHalf; simp only [modP] at h1 h2 ⊢; omega

theorem gB_range (s : ℕ) (x y : ℤ) : 0 ≤ gB s x y ∧ gB s x y ≤ 18433 := by
  unfold gB mmul; exact store_mQ modP (by norm_num) _ (mred_le modP (by norm_num) (by norm_num) _)

theorem mq2_IGM_get (i : ℕ) (hi : i < 1024) : (mq2.IGM.val[i]'(by simpa using hi)).val = igm modP i := by
  have h : mq2.IGM.val.map (·.val) = (List.range 1024).map (igm modP) := by decide +kernel
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_range hi] at this
  rw [List.getElem?_eq_getElem (by simpa using hi)] at this
  simpa using this

theorem mq2_inv_mid_body (ht t : Std.Usize) (gs : Slice Std.U16) (m : ℕ)
    (iter : core.ops.range.Range Std.Usize) (d : Slice Std.I16)
    (j0 : Std.Usize) (d0 : List ℤ) (hd0 : d0.length = m * t.val) (hn : d.length = m * t.val)
    (ht2 : t.val = 2 * ht.val) (hm : 2 * m ≤ 1024)
    (hgl : gs.length = m) (hgv : ∀ i < m, (gs.val.getD i 0#u16).val = igm modP (i + m))
    (hend : iter.end.val = m) (hj0 : j0.val = iter.start.val * t.val) (hsm : iter.start.val ≤ m)
    (hinv : iv d.val = (List.range iter.start.val).flatMap (invBl m t.val d0) ++
      d0.drop (iter.start.val * t.val))
    (hW : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 18433) :
    mq2.ntt_to_int_loop0_loop0.body ht t gs iter d j0 ⦃ r => match r with
      | .done d' => iter.end.val ≤ iter.start.val ∧ d' = d
      | .cont (it', d', j0') => it'.end = iter.end ∧ it'.start.val = iter.start.val + 1 ∧
          iter.start.val < iter.end.val ∧ d'.length = d.length ∧
          j0'.val = it'.start.val * t.val ∧
          iv d'.val = (List.range it'.start.val).flatMap (invBl m t.val d0) ++
            d0.drop (it'.start.val * t.val) ∧
          (∀ x ∈ iv d'.val, 0 ≤ x ∧ x ≤ 18433) ⦄ := by
  unfold mq2.ntt_to_int_loop0_loop0.body
  by_cases hlt : iter.start.val < iter.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec iter hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    rw [hend] at hlt
    have ht0 : t.val % 2 = 0 := by omega
    have hle : (iter.start.val + 1) * t.val ≤ m * t.val := Nat.mul_le_mul_right _ (by omega)
    have hle' : iter.start.val * t.val + t.val ≤ d.length := by rw [hn]; nlinarith
    have hpre := flatMap_invBl_length m t.val d0 ht0 (by omega) iter.start.val hsm
    have hgi : iter.start.val < gs.val.length := by simp only [Slice.length] at hgl; omega
    simp only [lift]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s1, back1, hs1v, hs1l, hback1⟩
    step as ⟨lo, hi, back2, hlo1, hhi1, hlov, hhiv, hback2⟩
    · rw [hs1l, hi3]; omega
    have hs1l' : s1.length = t.val := by rw [hs1l, hi3]; omega
    have hhil : hi.length = ht.val := by rw [hhi1, hs1l']; omega
    have hhil2 : ht.val ≤ hi.length := by omega
    step as ⟨hj, back3, hhjv, hhjl, hback3⟩
    have hhj : hj.val = hi.val := by
      rw [hhjv, List.slice_zero_j]
      exact List.take_of_length_le (by simp only [Slice.length] at hhil; omega)
    have hhjl' : hj.length = ht.val := by
      simp only [Slice.length] at hhil ⊢; rw [hhj]; exact hhil
    have hdrop : (iv d.val).drop (iter.start.val * t.val) = d0.drop (iter.start.val * t.val) := by
      rw [hinv, List.drop_left' hpre]
    have hs1iv : iv s1.val = (d0.drop (iter.start.val * t.val)).take t.val := by
      rw [hs1v, List.slice, hi3, hj0, show iter.start.val * t.val + t.val - iter.start.val * t.val = t.val by omega]
      rw [show iv (List.take t.val (List.drop (iter.start.val * t.val) d.val)) =
        ((iv d.val).drop (iter.start.val * t.val)).take t.val by simp [iv, List.map_take, List.map_drop], hdrop]
    have hlov' : iv lo.val = ((d0.drop (iter.start.val * t.val)).take t.val).take ht.val := by
      rw [hlov, show iv (List.take ht.val s1.val) = (iv s1.val).take ht.val by simp [iv, List.map_take], hs1iv]
    have hhiv' : iv hj.val = ((d0.drop (iter.start.val * t.val)).take t.val).drop ht.val := by
      rw [hhj, hhiv, show iv (List.drop ht.val s1.val) = (iv s1.val).drop ht.val by simp [iv, List.map_drop], hs1iv]
    have hsv : (core.convert.num.FromU32U16.from i2).val = igm modP (iter.start.val + m) := by
      rw [core.convert.num.FromU32U16.from_val_eq]
      have hg := hgv iter.start.val hlt
      rw [List.getD_eq_getElem _ _ hgi] at hg
      rw [hi2]; exact hg
    have hsQ : (core.convert.num.FromU32U16.from i2).val ≤ 18433 := by
      rw [hsv]; exact (Nat.mod_lt _ (by norm_num)).le
    have hsub : ∀ x ∈ (d0.drop (iter.start.val * t.val)), 0 ≤ x ∧ x ≤ 18433 := by
      intro x hx; apply hW; rw [hinv]; exact List.mem_append_right _ hx
    have hWlo : ∀ k < ht.val, (0 ≤ (iv lo.val).getD k 0 ∧ (iv lo.val).getD k 0 ≤ 18433) ∧
        (0 ≤ (iv hj.val).getD k 0 ∧ (iv hj.val).getD k 0 ≤ 18433) := by
      intro k hk
      have hlo' : k < (iv lo.val).length := by
        have : (iv lo.val).length = ht.val := by rw [iv_length]; exact hlo1
        omega
      have hhi' : k < (iv hj.val).length := by
        have : (iv hj.val).length = ht.val := by rw [iv_length]; exact hhjl'
        omega
      constructor
      · apply hsub
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlo', Option.getD_some]
        have hm := List.getElem_mem hlo'
        generalize (iv lo.val)[k] = x at hm ⊢
        rw [hlov'] at hm
        exact List.mem_of_mem_take (List.mem_of_mem_take hm)
      · apply hsub
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhi', Option.getD_some]
        have hm := List.getElem_mem hhi'
        generalize (iv hj.val)[k] = x at hm ⊢
        rw [hhiv'] at hm
        exact List.mem_of_mem_take (List.mem_of_mem_drop hm)
    step with mq2_inv_inner _ hsQ ht lo hj hlo1 hhjl' hWlo as ⟨lo1, hi1, hl1, hh1, hv1, hw1⟩
    step as ⟨j01, hj01⟩
    have hb3 : (back3 hi1).val = hi1.val := by
      rw [hback3]; apply setSlice_zero_full
      simp only [Slice.length] at hh1 hhil; omega
    have hb3l : (back3 hi1).length = s1.length - ht.val := by
      simp only [Slice.length] at hh1 hs1l' ⊢; rw [hb3]; omega
    have hb2 := (hback2 lo1 (back3 hi1) (by rw [hl1]) hb3l).1
    refine ⟨he1, hs1, by rw [hend]; exact hlt, ?_, ?_, ?_, ?_⟩
    · rw [hback1]; simp
    · rw [hj01, hj0, hs1]; ring
    · rw [hback1, Slice.setSlice!_val, hb2, hb3, iv_setSlice, hj0, hinv]
      have hX : iv (lo1.val ++ hi1.val) = invBl m t.val d0 iter.start.val := by
        rw [show iv (lo1.val ++ hi1.val) = iv lo1.val ++ iv hi1.val by simp [iv], hv1, hw1, hlov', hhiv', hsv,
          show ht.val = t.val / 2 by omega]
        rfl
      rw [hX, ← hpre, setSlice_app _ _ _ (by
        rw [invBl_length _ _ _ _ ht0 (by omega), List.length_drop]; omega)]
      rw [hs1, List.range_succ, List.flatMap_append, List.drop_drop, invBl_length _ _ _ _ ht0 (by omega), hpre]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      congr 2; ring
    · intro x hx
      rw [hback1, Slice.setSlice!_val, hb2, hb3, iv_setSlice] at hx
      simp only [List.setSlice!, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hW x (List.mem_of_mem_take hx)
      · have hx' := List.mem_of_mem_take hx
        rw [show iv (lo1.val ++ hi1.val) = iv lo1.val ++ iv hi1.val by simp [iv], hv1, hw1,
          List.mem_append] at hx'
        rcases hx' with h | h
        · exact zipWith_P _ (fun x => 0 ≤ x ∧ x ≤ 18433) (gA_range _) _ _ x h
        · exact zipWith_P _ (fun x => 0 ≤ x ∧ x ≤ 18433) (gB_range _) _ _ x h
      · exact hW x (List.mem_of_mem_drop hx)
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq2_inv_mid (d : Slice Std.I16) (t ht : Std.Usize) (gs : Slice Std.U16) (m : Std.Usize)
    (hn : d.length = m.val * t.val) (ht2 : t.val = 2 * ht.val) (hm : 2 * m.val ≤ 1024)
    (hgl : gs.length = m.val) (hgv : ∀ i < m.val, (gs.val.getD i 0#u16).val = igm modP (i + m.val))
    (hW : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 18433) :
    mq2.ntt_to_int_loop0_loop0 { start := 0#usize, «end» := m } d ht t 0#usize gs ⦃ d' =>
      d'.length = d.length ∧ iv d'.val = invStage modP m.val ht.val (iv d.val) ∧
      (∀ x ∈ iv d'.val, 0 ≤ x ∧ x ≤ 18433) ⦄ := by
  have hd0 : (iv d.val).length = m.val * t.val := by rw [iv_length]; exact hn
  unfold mq2.ntt_to_int_loop0_loop0
  apply loop.spec_decr_nat (fun p : core.ops.range.Range Std.Usize × Slice Std.I16 × Std.Usize =>
      p.1.end.val - p.1.start.val)
    (fun p => p.1.end = m ∧ p.1.start.val ≤ m.val ∧ p.2.1.length = d.length ∧
      p.2.2.val = p.1.start.val * t.val ∧
      iv p.2.1.val = (List.range p.1.start.val).flatMap (invBl m.val t.val (iv d.val)) ++
        (iv d.val).drop (p.1.start.val * t.val) ∧
      (∀ x ∈ iv p.2.1.val, 0 ≤ x ∧ x ≤ 18433))
  · rintro ⟨it, dd, jj⟩ ⟨he, hs, hl, hj, hv, hw⟩
    dsimp only at he hs hl hj hv hw ⊢
    apply WP.spec_mono (mq2_inv_mid_body ht t gs m.val it dd jj (iv d.val) hd0 (by rw [hl]; exact hn) ht2 hm
      hgl hgv (by rw [he]) hj hs hv hw)
    rintro (⟨it', d', j'⟩ | d') h
    · obtain ⟨he', hs', hlt', hl', hj', hv', hw'⟩ := h
      refine ⟨⟨he'.trans he, show it'.start.val ≤ m.val by rw [he] at hlt'; omega, hl'.trans hl, hj', hv', hw'⟩, ?_⟩
      show it'.end.val - it'.start.val < it.end.val - it.start.val
      rw [he']; omega
    · obtain ⟨hle, rfl⟩ := h
      rw [he] at hle
      have hsm : it.start.val = m.val := by omega
      refine ⟨hl, ?_, hw⟩
      rw [hv, hsm, List.drop_of_length_le (by rw [hd0]), List.append_nil]
      unfold invStage invBl
      rw [ht2, show 2 * ht.val / 2 = ht.val by omega]
  · refine ⟨rfl, by simp, rfl, by simp, by simp, hW⟩

theorem mq2_inv_outer (d0 : List ℤ) (D : ℕ) (hD1 : 1 ≤ D) (hD : D ≤ 10)
    (d : Slice Std.I16) (t hm : Std.Usize) (k : ℕ) (hk : k ≤ D) (hhm : hm.val = 2 ^ D / 2 ^ (k + 1))
    (ht : t.val = 2 ^ k) (hl : d.length = 2 ^ D) (hW : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 18433)
    (hinv : invLoop modP (2 ^ D - k) (2 ^ D / 2 ^ (k + 1)) (2 ^ k) (iv d.val) = nttToInt modP d0) :
    mq2.ntt_to_int_loop0 d t hm ⦃ r => r.length = 2 ^ D ∧ iv r.val = nttToInt modP d0 ∧
      (∀ x ∈ iv r.val, 0 ≤ x ∧ x ≤ 18433) ⦄ := by
  unfold mq2.ntt_to_int_loop0
  apply loop.spec_decr_nat (fun p : Slice Std.I16 × Std.Usize × Std.Usize => p.2.2.val)
    (fun p => ∃ k, k ≤ D ∧ p.2.2.val = 2 ^ D / 2 ^ (k + 1) ∧ p.2.1.val = 2 ^ k ∧ p.1.length = 2 ^ D ∧
      (∀ x ∈ iv p.1.val, 0 ≤ x ∧ x ≤ 18433) ∧
      invLoop modP (2 ^ D - k) (2 ^ D / 2 ^ (k + 1)) (2 ^ k) (iv p.1.val) = nttToInt modP d0)
  · rintro ⟨dd, tt, hh⟩ ⟨k, hk, hhv, htv, hl, hW, hinv⟩
    dsimp only at hk hhv htv hl hW hinv ⊢
    unfold mq2.ntt_to_int_loop0.body
    have hlen : (iv dd.val).length = 2 ^ D := by rw [iv_length]; exact hl
    by_cases hlt : k < D
    · have hhp : 2 ^ D / 2 ^ (k + 1) = 2 ^ (D - 1 - k) := by
        rw [Nat.pow_div (by omega) (by norm_num)]; congr 1; omega
      have hhpos : hh.val ≠ 0 := by rw [hhv, hhp]; positivity
      rw [if_pos (by scalar_tac)]
      have hpk : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      step as ⟨dt, hdt, _⟩
      · rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have hdtv : dt.val = 2 ^ (k + 1) := by
        have hsz : tt.val * 2 < Usize.size := by
          have := FalconQ64.Refine.StorageAux.usize_size_gt; rw [htv]; omega
        rw [hdt, Nat.shiftLeft_eq, pow_one, Nat.mod_eq_of_lt hsz, htv, pow_succ]
      have hpD : 2 ^ (D - 1 - k) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hm2 : 2 * hh.val ≤ 1024 := by rw [hhv, hhp]; omega
      step as ⟨i1, hi1⟩
      step as ⟨gs, hgsv, hgsl⟩
      have hi1v : i1.val = 2 * hh.val := by scalar_tac
      have hgl : gs.length = hh.val := by rw [hgsl, hi1v]; omega
      have hgv : ∀ i < hh.val, (gs.val.getD i 0#u16).val = igm modP (i + hh.val) := by
        intro i hi
        have hlt' : hh.val + i < 1024 := by omega
        have e1 : gs.val.getD i 0#u16 = mq2.IGM.val.getD (hh.val + i) 0#u16 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hgsv, List.slice,
            List.getElem?_take, if_pos (by rw [hi1v]; omega), List.getElem?_drop]
          first | rfl | simp [Array.to_slice]
        rw [e1, List.getD_eq_getElem _ _ (by simpa using hlt'), mq2_IGM_get _ hlt', Nat.add_comm]
      step with mq2_inv_mid dd dt tt gs hh (by rw [hl, hhv, hhp, hdtv, ← pow_add]; congr 1; omega)
        (by rw [hdtv, htv, pow_succ]; ring) hm2 hgl hgv hW as ⟨d1, hd1l, hd1v, hd1w⟩
      step as ⟨hm1, hhm1, _⟩
      · rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have hhm1v : hm1.val = 2 ^ D / 2 ^ (k + 1 + 1) := by
        rw [hhm1, Nat.shiftRight_eq_div_pow, hhv, Nat.div_div_eq_div_mul, ← pow_add]
      refine ⟨⟨k + 1, by omega, hhm1v, hdtv, by rw [hd1l, hl], hd1w, ?_⟩, ?_⟩
      · rw [← hinv, hd1v, hhv, htv]
        symm
        have hkD : k < 2 ^ D := lt_of_lt_of_le hlt (Nat.lt_two_pow_self).le
        rw [show 2 ^ D - k = (2 ^ D - (k + 1)) + 1 by omega]
        simp only [invLoop]
        rw [if_pos (by rw [hhp]; positivity), show 2 * 2 ^ k = 2 ^ (k + 1) by ring,
          show 2 ^ D / 2 ^ (k + 1) / 2 = 2 ^ D / 2 ^ (k + 1 + 1) by
            rw [Nat.div_div_eq_div_mul, ← pow_succ]]
      · show hm1.val < hh.val
        rw [hhm1, Nat.shiftRight_eq_div_pow]; omega
    · have hkD : k = D := by omega
      subst hkD
      have hz : hh.val = 0 := by rw [hhv]; exact Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
      rw [if_neg (by scalar_tac)]
      simp only [WP.spec_ok]
      refine ⟨hl, ?_, hW⟩
      rw [← hinv, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega) : 2 ^ k < 2 ^ (k + 1))]
      cases h : 2 ^ k - k with
      | zero => rfl
      | succ f => simp only [invLoop]; rw [if_neg (by simp)]
  · exact ⟨k, hk, hhm, ht, hl, hW, hinv⟩

/-! ### `mq` scalar operations -/

theorem mqQ : (mq.Q : Std.U32).val = 12289 := by simp [mq.Q]

theorem mq_word_val (x : Std.I16) : mq.word x ⦃ r => r.val = sigWord x.val ⦄ := by
  unfold mq.word
  simp only [lift, bind_ok, WP.spec_ok, core.convert.num.FromU32U16.from_val_eq]
  rw [IScalar.hcast_val_eq]; simp only [UScalarTy.U16_numBits_eq]; rfl

theorem mq_add_val (x y : Std.U32) (hx : x.val ≤ 12289) (hy : y.val ≤ 12289) :
    mq.add x y ⦃ r => r.val = mAdd modQ x.val y.val ⦄ := by
  unfold mq.add
  simp only [lift]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1, _⟩
  have hin := addInner 12289 x.val y.val (by norm_num) (by omega)
  have hv : (core.num.U32.wrapping_add (core.num.U32.wrapping_sub mq.Q i) (mq.Q &&& i1)).val =
      wrapAdd 32 (wrapSub 32 12289 (x.val + y.val)) (12289 &&& (wrapSub 32 12289 (x.val + y.val) / 2 ^ 16)) := by
    rw [u32_wadd_val, u32_wsub_val, UScalar.val_and, hi1, Nat.shiftRight_eq_div_pow, u32_wsub_val, mqQ, hi]
  step as ⟨r, hr⟩
  · rw [hv, mqQ]; exact hin
  · rw [hr, hv, mqQ]; rfl

theorem mq_sub_val (x y : Std.U32) (hx : x.val ≤ 12289) (hy : y.val ≤ 12289) :
    mq.sub x y ⦃ r => r.val = mSub modQ x.val y.val ⦄ := by
  unfold mq.sub
  simp only [lift]
  step as ⟨i, hi, _⟩
  have hin := subInner 12289 x.val y.val (by norm_num) hx hy
  have hv : (core.num.U32.wrapping_add (core.num.U32.wrapping_sub y x) (mq.Q &&& i)).val =
      wrapAdd 32 (wrapSub 32 y.val x.val) (12289 &&& (wrapSub 32 y.val x.val / 2 ^ 16)) := by
    rw [u32_wadd_val, u32_wsub_val, UScalar.val_and, hi, Nat.shiftRight_eq_div_pow, u32_wsub_val, mqQ]
  step as ⟨r, hr⟩
  · rw [hv, mqQ]; exact hin
  · rw [hr, hv, mqQ]; rfl

theorem mq_mred_val (x : Std.U32) : mq.mred x ⦃ r => r.val = mred modQ x.val ⦄ := by
  unfold mq.mred
  simp only [lift]
  step as ⟨i, hi, _⟩
  have hi' : i.val < 2 ^ 16 := by
    rw [hi, Nat.shiftRight_eq_div_pow, u32_wmul_val]; unfold wrapMul
    have := Nat.mod_lt (x.val * mq.Q1I.val) (show 0 < 2 ^ 32 by norm_num); omega
  step as ⟨x2, hx2⟩
  · rw [mqQ, U32.max_eq]; omega
  step as ⟨i1, hi1, _⟩
  step as ⟨r, hr⟩
  rw [hr, hi1, Nat.shiftRight_eq_div_pow, hx2, mqQ, hi, Nat.shiftRight_eq_div_pow, u32_wmul_val]
  unfold mred; simp [mq.Q1I, modQ]

theorem mq_mmul_val (x y : Std.U32) (h : x.val * y.val < 2 ^ 32) :
    mq.mmul x y ⦃ r => r.val = mmul modQ x.val y.val ⦄ := by
  unfold mq.mmul
  step as ⟨i, hi⟩
  apply WP.spec_mono (mq_mred_val i)
  intro r hr; rw [hr, hi]; rfl

theorem mq_half_val (x : Std.U32) (hx : x.val ≤ 12289) :
    mq.half x ⦃ r => r.val = mHalf modQ x.val ⦄ := by
  unfold mq.half
  simp only [lift]
  have hv : (mq.Q &&& core.num.U32.wrapping_sub 0#u32 (x &&& 1#u32)).val =
      12289 &&& wrapSub 32 0 (x.val &&& 1) := by
    rw [UScalar.val_and, u32_wsub_val, UScalar.val_and, mqQ]; rfl
  have hle : 12289 &&& wrapSub 32 0 (x.val &&& 1) ≤ 12289 := Nat.and_le_left
  step as ⟨i3, hi3⟩
  step as ⟨r, hr, _⟩
  rw [hr, Nat.shiftRight_eq_div_pow, hi3, hv]; rfl

theorem sw_nonnegq (x : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ 12289) : sigWord x ≤ 12289 ∧ (sigWord x : ℤ) = x := by
  have := sigWord_of x h0 (by omega); omega

/-! ### `mq::int_to_ntt` -/

def fAq (s : ℕ) (x y : ℤ) : ℤ := store (mAdd modQ (sigWord x) (mmul modQ (sigWord y) s))
def fBq (s : ℕ) (x y : ℤ) : ℤ := store (mSub modQ (sigWord x) (mmul modQ (sigWord y) s))

theorem mq_fwd_inner_body (sw : Std.U32) (hs : sw.val ≤ 12289) (it : core.ops.range.Range Std.Usize)
    (lo hi : Slice Std.I16) (hlo : it.end.val ≤ lo.length) (hhi : it.end.val ≤ hi.length)
    (hP : it.start.val < it.end.val →
      (0 ≤ (iv lo.val).getD it.start.val 0 ∧ (iv lo.val).getD it.start.val 0 ≤ 12289) ∧
      (0 ≤ (iv hi.val).getD it.start.val 0 ∧ (iv hi.val).getD it.start.val 0 ≤ 12289)) :
    mq.int_to_ntt_loop0_loop0_loop0.body sw it lo hi ⦃ r => match r with
      | .done p => it.end.val ≤ it.start.val ∧ p = (lo, hi)
      | .cont (it', lo', hi') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ lo'.length = lo.length ∧ hi'.length = hi.length ∧
          iv lo'.val = (iv lo.val).set it.start.val
            (fAq sw.val ((iv lo.val).getD it.start.val 0) ((iv hi.val).getD it.start.val 0)) ∧
          iv hi'.val = (iv hi.val).set it.start.val
            (fBq sw.val ((iv lo.val).getD it.start.val 0) ((iv hi.val).getD it.start.val 0)) ⦄ := by
  unfold mq.int_to_ntt_loop0_loop0_loop0.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hP hlt
    have hil : it.start.val < lo.val.length := by simp only [Slice.length] at hlo; omega
    have hih : it.start.val < hi.val.length := by simp only [Slice.length] at hhi; omega
    rw [iv_getD lo _ (by omega)] at a0 a1
    rw [iv_getD hi _ (by omega)] at b0 b1
    step as ⟨i, hi_⟩
    step with mq_word_val as ⟨x1, hx1⟩
    step as ⟨i1, hi1⟩
    step with mq_word_val as ⟨y1, hy1⟩
    have ha := sw_nonnegq i.val (by rw [hi_]; exact a0) (by rw [hi_]; exact a1)
    have hb := sw_nonnegq i1.val (by rw [hi1]; exact b0) (by rw [hi1]; exact b1)
    step with mq_mmul_val as ⟨x2, hx2⟩
    have hx2le : x2.val ≤ 12289 := by rw [hx2]; exact mred_le modQ (by norm_num) (by norm_num) _
    step with mq_add_val as ⟨i3, hi3⟩
    step as ⟨s1, hs1'⟩
    step with mq_sub_val as ⟨i6, hi6⟩
    step as ⟨s2, hs2'⟩
    refine ⟨he1, hs1, hlt, by simp [hs1'], by simp [hs2'], ?_, ?_⟩
    · rw [hs1', Slice.set_val_eq, iv_set, store_val, hi3, hx1, hx2, hy1, iv_getD lo _ (by omega),
        iv_getD hi _ (by omega), ← hi_, ← hi1]; rfl
    · rw [hs2', Slice.set_val_eq, iv_set, store_val, hi6, hx1, hx2, hy1, iv_getD lo _ (by omega),
        iv_getD hi _ (by omega), ← hi_, ← hi1]; rfl
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq_fwd_inner (sw : Std.U32) (hs : sw.val ≤ 12289) (h : Std.Usize) (lo hi : Slice Std.I16)
    (hl : lo.length = h.val) (hh : hi.length = h.val)
    (hW : ∀ k < h.val, (0 ≤ (iv lo.val).getD k 0 ∧ (iv lo.val).getD k 0 ≤ 12289) ∧
      (0 ≤ (iv hi.val).getD k 0 ∧ (iv hi.val).getD k 0 ≤ 12289)) :
    mq.int_to_ntt_loop0_loop0_loop0 { start := 0#usize, «end» := h } sw lo hi ⦃ p =>
      p.1.length = h.val ∧ p.2.length = h.val ∧
      iv p.1.val = List.zipWith (fAq sw.val) (iv lo.val) (iv hi.val) ∧
      iv p.2.val = List.zipWith (fBq sw.val) (iv lo.val) (iv hi.val) ⦄ := by
  unfold mq.int_to_ntt_loop0_loop0_loop0
  exact pair_loop _ (fAq sw.val) (fBq sw.val)
    (fun x y => (0 ≤ x ∧ x ≤ 12289) ∧ (0 ≤ y ∧ y ≤ 12289))
    (fun it lo hi h1 h2 h3 => mq_fwd_inner_body sw hs it lo hi h1 h2 h3) h lo hi hl hh hW

/-- The block function of a forward stage. -/
def fwdBlq (m t : ℕ) (d0 : List ℤ) (i : ℕ) : List ℤ :=
  fwdBlock modQ (gm modQ (i + m)) (((d0.drop (i * t)).take t).take (t / 2))
    (((d0.drop (i * t)).take t).drop (t / 2))

theorem fwdBl_lengthq (m t : ℕ) (d0 : List ℤ) (i : ℕ) (ht : t % 2 = 0) (hi : i * t + t ≤ d0.length) :
    (fwdBlq m t d0 i).length = t := by
  simp only [fwdBlq, fwdBlock, List.length_append, List.length_zipWith, List.length_take,
    List.length_drop]
  omega

theorem flatMap_fwdBl_lengthq (m t : ℕ) (d0 : List ℤ) (ht : t % 2 = 0) (hd : m * t ≤ d0.length) (i : ℕ)
    (hi : i ≤ m) : ((List.range i).flatMap (fwdBlq m t d0)).length = i * t := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [fwdBl_lengthq m t d0 i ht (by nlinarith)]; ring

theorem fA_rangeq (s : ℕ) (x y : ℤ) : 0 ≤ fAq s x y ∧ fAq s x y ≤ 12289 := by
  unfold fAq; exact store_mQ modQ (by norm_num) _ (by unfold mAdd; simp)

theorem fB_rangeq (s : ℕ) (x y : ℤ) : 0 ≤ fBq s x y ∧ fBq s x y ≤ 12289 := by
  unfold fBq; exact store_mQ modQ (by norm_num) _ (by unfold mSub; simp)

theorem mq_GM_get (i : ℕ) (hi : i < 1024) : (mq.GM.val[i]'(by simpa using hi)).val = gm modQ i := by
  have h : mq.GM.val.map (·.val) = (List.range 1024).map (gm modQ) := by decide +kernel
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_range hi] at this
  rw [List.getElem?_eq_getElem (by simpa using hi)] at this
  simpa using this

theorem mq_fwd_mid_body (t ht : Std.Usize) (gs : Slice Std.U16) (m : ℕ)
    (iter : core.ops.range.Range Std.Usize) (d : Slice Std.I16)
    (j0 : Std.Usize) (d0 : List ℤ) (hd0 : d0.length = m * t.val) (hn : d.length = m * t.val)
    (ht2 : t.val = 2 * ht.val) (hm : 2 * m ≤ 1024)
    (hgl : gs.length = m) (hgv : ∀ i < m, (gs.val.getD i 0#u16).val = gm modQ (i + m))
    (hend : iter.end.val = m) (hj0 : j0.val = iter.start.val * t.val) (hsm : iter.start.val ≤ m)
    (hinv : iv d.val = (List.range iter.start.val).flatMap (fwdBlq m t.val d0) ++
      d0.drop (iter.start.val * t.val))
    (hW : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 12289) :
    mq.int_to_ntt_loop0_loop0.body t ht gs iter d j0 ⦃ r => match r with
      | .done d' => iter.end.val ≤ iter.start.val ∧ d' = d
      | .cont (it', d', j0') => it'.end = iter.end ∧ it'.start.val = iter.start.val + 1 ∧
          iter.start.val < iter.end.val ∧ d'.length = d.length ∧
          j0'.val = it'.start.val * t.val ∧
          iv d'.val = (List.range it'.start.val).flatMap (fwdBlq m t.val d0) ++
            d0.drop (it'.start.val * t.val) ∧
          (∀ x ∈ iv d'.val, 0 ≤ x ∧ x ≤ 12289) ⦄ := by
  unfold mq.int_to_ntt_loop0_loop0.body
  by_cases hlt : iter.start.val < iter.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec iter hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    rw [hend] at hlt
    have ht0 : t.val % 2 = 0 := by omega
    have hle : (iter.start.val + 1) * t.val ≤ m * t.val := Nat.mul_le_mul_right _ (by omega)
    have hle' : iter.start.val * t.val + t.val ≤ d.length := by rw [hn]; nlinarith
    have hpre := flatMap_fwdBl_lengthq m t.val d0 ht0 (by omega) iter.start.val hsm
    have hgi : iter.start.val < gs.val.length := by simp only [Slice.length] at hgl; omega
    simp only [lift]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s1, back1, hs1v, hs1l, hback1⟩
    step as ⟨lo, hi, back2, hlo1, hhi1, hlov, hhiv, hback2⟩
    · rw [hs1l, hi3]; omega
    have hs1l' : s1.length = t.val := by rw [hs1l, hi3]; omega
    have hhil : hi.length = ht.val := by rw [hhi1, hs1l']; omega
    have hhil2 : ht.val ≤ hi.length := by omega
    step as ⟨hj, back3, hhjv, hhjl, hback3⟩
    have hhj : hj.val = hi.val := by
      rw [hhjv, List.slice_zero_j]
      exact List.take_of_length_le (by simp only [Slice.length] at hhil; omega)
    have hhjl' : hj.length = ht.val := by
      simp only [Slice.length] at hhil ⊢; rw [hhj]; exact hhil
    have hdrop : (iv d.val).drop (iter.start.val * t.val) = d0.drop (iter.start.val * t.val) := by
      rw [hinv, List.drop_left' hpre]
    have hs1iv : iv s1.val = (d0.drop (iter.start.val * t.val)).take t.val := by
      rw [hs1v, List.slice, hi3, hj0, show iter.start.val * t.val + t.val - iter.start.val * t.val = t.val by omega]
      rw [show iv (List.take t.val (List.drop (iter.start.val * t.val) d.val)) =
        ((iv d.val).drop (iter.start.val * t.val)).take t.val by simp [iv, List.map_take, List.map_drop], hdrop]
    have hlov' : iv lo.val = ((d0.drop (iter.start.val * t.val)).take t.val).take ht.val := by
      rw [hlov, show iv (List.take ht.val s1.val) = (iv s1.val).take ht.val by simp [iv, List.map_take], hs1iv]
    have hhiv' : iv hj.val = ((d0.drop (iter.start.val * t.val)).take t.val).drop ht.val := by
      rw [hhj, hhiv, show iv (List.drop ht.val s1.val) = (iv s1.val).drop ht.val by simp [iv, List.map_drop], hs1iv]
    have hsv : (core.convert.num.FromU32U16.from i2).val = gm modQ (iter.start.val + m) := by
      rw [core.convert.num.FromU32U16.from_val_eq]
      have hg := hgv iter.start.val hlt
      rw [List.getD_eq_getElem _ _ hgi] at hg
      rw [hi2]; exact hg
    have hsQ : (core.convert.num.FromU32U16.from i2).val ≤ 12289 := by
      rw [hsv]; exact (Nat.mod_lt _ (by norm_num)).le
    have hsub : ∀ x ∈ (d0.drop (iter.start.val * t.val)), 0 ≤ x ∧ x ≤ 12289 := by
      intro x hx; apply hW; rw [hinv]; exact List.mem_append_right _ hx
    have hWlo : ∀ k < ht.val, (0 ≤ (iv lo.val).getD k 0 ∧ (iv lo.val).getD k 0 ≤ 12289) ∧
        (0 ≤ (iv hj.val).getD k 0 ∧ (iv hj.val).getD k 0 ≤ 12289) := by
      intro k hk
      have hlo' : k < (iv lo.val).length := by
        have : (iv lo.val).length = ht.val := by rw [iv_length]; exact hlo1
        omega
      have hhi' : k < (iv hj.val).length := by
        have : (iv hj.val).length = ht.val := by rw [iv_length]; exact hhjl'
        omega
      constructor
      · apply hsub
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlo', Option.getD_some]
        have hm := List.getElem_mem hlo'
        generalize (iv lo.val)[k] = x at hm ⊢
        rw [hlov'] at hm
        exact List.mem_of_mem_take (List.mem_of_mem_take hm)
      · apply hsub
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhi', Option.getD_some]
        have hm := List.getElem_mem hhi'
        generalize (iv hj.val)[k] = x at hm ⊢
        rw [hhiv'] at hm
        exact List.mem_of_mem_take (List.mem_of_mem_drop hm)
    step with mq_fwd_inner _ hsQ ht lo hj hlo1 hhjl' hWlo as ⟨lo1, hi1, hl1, hh1, hv1, hw1⟩
    step as ⟨j01, hj01⟩
    have hb3 : (back3 hi1).val = hi1.val := by
      rw [hback3]; apply setSlice_zero_full
      simp only [Slice.length] at hh1 hhil; omega
    have hb3l : (back3 hi1).length = s1.length - ht.val := by
      simp only [Slice.length] at hh1 hs1l' ⊢; rw [hb3]; omega
    have hb2 := (hback2 lo1 (back3 hi1) (by rw [hl1]) hb3l).1
    refine ⟨he1, hs1, by rw [hend]; exact hlt, ?_, ?_, ?_, ?_⟩
    · rw [hback1]; simp
    · rw [hj01, hj0, hs1]; ring
    · rw [hback1, Slice.setSlice!_val, hb2, hb3, iv_setSlice, hj0, hinv]
      have hX : iv (lo1.val ++ hi1.val) = fwdBlq m t.val d0 iter.start.val := by
        rw [show iv (lo1.val ++ hi1.val) = iv lo1.val ++ iv hi1.val by simp [iv], hv1, hw1, hlov', hhiv', hsv,
          show ht.val = t.val / 2 by omega]
        rfl
      rw [hX, ← hpre, setSlice_app _ _ _ (by
        rw [fwdBl_lengthq _ _ _ _ ht0 (by omega), List.length_drop]; omega)]
      rw [hs1, List.range_succ, List.flatMap_append, List.drop_drop, fwdBl_lengthq _ _ _ _ ht0 (by omega), hpre]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      congr 2; ring
    · intro x hx
      rw [hback1, Slice.setSlice!_val, hb2, hb3, iv_setSlice] at hx
      simp only [List.setSlice!, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hW x (List.mem_of_mem_take hx)
      · have hx' := List.mem_of_mem_take hx
        rw [show iv (lo1.val ++ hi1.val) = iv lo1.val ++ iv hi1.val by simp [iv], hv1, hw1,
          List.mem_append] at hx'
        rcases hx' with h | h
        · exact zipWith_P _ (fun x => 0 ≤ x ∧ x ≤ 12289) (fA_rangeq _) _ _ x h
        · exact zipWith_P _ (fun x => 0 ≤ x ∧ x ≤ 12289) (fB_rangeq _) _ _ x h
      · exact hW x (List.mem_of_mem_drop hx)
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq_fwd_mid (d : Slice Std.I16) (t ht : Std.Usize) (gs : Slice Std.U16) (m : Std.Usize)
    (hn : d.length = m.val * t.val) (ht2 : t.val = 2 * ht.val) (hm : 2 * m.val ≤ 1024)
    (hgl : gs.length = m.val) (hgv : ∀ i < m.val, (gs.val.getD i 0#u16).val = gm modQ (i + m.val))
    (hW : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 12289) :
    mq.int_to_ntt_loop0_loop0 { start := 0#usize, «end» := m } d t ht 0#usize gs ⦃ d' =>
      d'.length = d.length ∧ iv d'.val = fwdStage modQ m.val t.val (iv d.val) ∧
      (∀ x ∈ iv d'.val, 0 ≤ x ∧ x ≤ 12289) ⦄ := by
  have hd0 : (iv d.val).length = m.val * t.val := by rw [iv_length]; exact hn
  unfold mq.int_to_ntt_loop0_loop0
  apply loop.spec_decr_nat (fun p : core.ops.range.Range Std.Usize × Slice Std.I16 × Std.Usize =>
      p.1.end.val - p.1.start.val)
    (fun p => p.1.end = m ∧ p.1.start.val ≤ m.val ∧ p.2.1.length = d.length ∧
      p.2.2.val = p.1.start.val * t.val ∧
      iv p.2.1.val = (List.range p.1.start.val).flatMap (fwdBlq m.val t.val (iv d.val)) ++
        (iv d.val).drop (p.1.start.val * t.val) ∧
      (∀ x ∈ iv p.2.1.val, 0 ≤ x ∧ x ≤ 12289))
  · rintro ⟨it, dd, jj⟩ ⟨he, hs, hl, hj, hv, hw⟩
    dsimp only at he hs hl hj hv hw ⊢
    apply WP.spec_mono (mq_fwd_mid_body t ht gs m.val it dd jj (iv d.val) hd0 (by rw [hl]; exact hn) ht2 hm
      hgl hgv (by rw [he]) hj hs hv hw)
    rintro (⟨it', d', j'⟩ | d') h
    · obtain ⟨he', hs', hlt', hl', hj', hv', hw'⟩ := h
      refine ⟨⟨he'.trans he, show it'.start.val ≤ m.val by rw [he] at hlt'; omega, hl'.trans hl, hj', hv', hw'⟩, ?_⟩
      show it'.end.val - it'.start.val < it.end.val - it.start.val
      rw [he']; omega
    · obtain ⟨hle, rfl⟩ := h
      rw [he] at hle
      have hsm : it.start.val = m.val := by omega
      refine ⟨hl, ?_, hw⟩
      rw [hv, hsm, List.drop_of_length_le (by rw [hd0]), List.append_nil]
      rfl
  · refine ⟨rfl, by simp, rfl, by simp, by simp, hW⟩

theorem mq_fwd_outer (d0 : List ℤ) (D : ℕ) (hD : D ≤ 10) (hd0 : d0.length = 2 ^ D)
    (d : Slice Std.I16) (t m : Std.Usize) (k : ℕ) (hk : k ≤ D) (hm : m.val = 2 ^ k)
    (ht : t.val = 2 ^ (D - k)) (hl : d.length = 2 ^ D) (hW : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 12289)
    (hinv : fwdLoop modQ (2 ^ D - k) (2 ^ k) (2 ^ (D - k)) (iv d.val) = intToNtt modQ d0) :
    mq.int_to_ntt_loop0 d t m ⦃ r => r.length = 2 ^ D ∧ iv r.val = intToNtt modQ d0 ⦄ := by
  unfold mq.int_to_ntt_loop0
  apply loop.spec_decr_nat (fun p : Slice Std.I16 × Std.Usize × Std.Usize => D - Nat.log2 p.2.2.val)
    (fun p => ∃ k, k ≤ D ∧ p.2.2.val = 2 ^ k ∧ p.2.1.val = 2 ^ (D - k) ∧ p.1.length = 2 ^ D ∧
      (∀ x ∈ iv p.1.val, 0 ≤ x ∧ x ≤ 12289) ∧
      fwdLoop modQ (2 ^ D - k) (2 ^ k) (2 ^ (D - k)) (iv p.1.val) = intToNtt modQ d0)
  · rintro ⟨dd, tt, mm⟩ ⟨k, hk, hm, ht, hl, hW, hinv⟩
    dsimp only at hk hm ht hl hW hinv ⊢
    unfold mq.int_to_ntt_loop0.body
    have hlen : (iv dd.val).length = 2 ^ D := by rw [iv_length]; exact hl
    by_cases hlt : k < D
    · have hlt2 : mm.val < dd.length := by rw [hm, hl]; exact Nat.pow_lt_pow_right (by norm_num) hlt
      rw [if_pos (by scalar_tac)]
      have htp : tt.val = 2 * 2 ^ (D - k - 1) := by rw [ht, ← pow_succ']; congr 1; omega
      have hpk : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      step as ⟨htt, hhtt, _⟩
      · rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have hhtv : htt.val = 2 ^ (D - k - 1) := by rw [hhtt, Nat.shiftRight_eq_div_pow, htp]; omega
      have hm2 : 2 * mm.val ≤ 1024 := by rw [hm]; omega
      step as ⟨i1, hi1⟩
      step as ⟨gs, hgsv, hgsl⟩
      have hi1v : i1.val = 2 * mm.val := by scalar_tac
      have hgl : gs.length = mm.val := by rw [hgsl, hi1v]; omega
      have hgv : ∀ i < mm.val, (gs.val.getD i 0#u16).val = gm modQ (i + mm.val) := by
        intro i hi
        have hlt' : mm.val + i < 1024 := by omega
        have hgl' : i < gs.val.length := by simp only [Slice.length] at hgl; omega
        have e1 : gs.val.getD i 0#u16 = mq.GM.val.getD (mm.val + i) 0#u16 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hgsv, List.slice,
            List.getElem?_take, if_pos (by rw [hi1v]; omega), List.getElem?_drop]
          first | rfl | simp [Array.to_slice]
        rw [e1, List.getD_eq_getElem _ _ (by simpa using hlt'), mq_GM_get _ hlt', Nat.add_comm]
      step with mq_fwd_mid dd tt htt gs mm (by rw [hl, hm, htp, ← pow_succ', ← pow_add]; congr 1; omega)
        (by rw [htp, hhtv]) hm2 hgl hgv hW as ⟨d1, hd1l, hd1v, hd1w⟩
      step as ⟨m1, hm1, _⟩
      · rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have hm1v : m1.val = 2 ^ (k + 1) := by
        have hsz : mm.val * 2 < Usize.size := by have := FalconQ64.Refine.StorageAux.usize_size_gt; rw [hm]; omega
        rw [hm1, Nat.shiftLeft_eq, pow_one, Nat.mod_eq_of_lt hsz, hm, pow_succ]
      refine ⟨⟨k + 1, by omega, hm1v, by rw [hhtv]; congr 1, by rw [hd1l, hl], hd1w, ?_⟩, ?_⟩
      · rw [← hinv, hd1v, hm, ht]
        symm
        have hkD : k < 2 ^ D := lt_of_lt_of_le hlt (Nat.lt_two_pow_self).le
        rw [show 2 ^ D - k = (2 ^ D - (k + 1)) + 1 by omega]
        simp only [fwdLoop]
        rw [if_pos (by rw [hlen]; exact Nat.pow_lt_pow_right (by norm_num) hlt), show 2 * 2 ^ k = 2 ^ (k + 1) by ring,
          show 2 ^ (D - k) / 2 = 2 ^ (D - (k + 1)) by
            rw [show D - k = (D - (k + 1)) + 1 by omega, pow_succ]; simp]
      · show D - Nat.log2 m1.val < D - Nat.log2 mm.val
        rw [hm1v, hm, Nat.log2_two_pow, Nat.log2_two_pow]; omega
    · have hkD : k = D := by omega
      subst hkD
      have hmeq : mm.val = dd.length := by rw [hm, hl]
      rw [if_neg (by scalar_tac)]
      simp only [WP.spec_ok]
      refine ⟨hl, ?_⟩
      rw [← hinv]
      cases h : 2 ^ k - k with
      | zero => rfl
      | succ f => simp only [fwdLoop]; rw [if_neg (by rw [hlen]; simp)]
  · exact ⟨k, hk, hm, ht, hl, hW, hinv⟩

theorem mq_int_to_ntt_spec' (d : Slice Std.I16) (hl : d.length = 512 ∨ d.length = 1024)
    (hd : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 12289) :
    ∃ r, mq.int_to_ntt d = ok r ∧ iv r.val = intToNtt modQ (iv d.val) := by
  obtain ⟨D, hD, hDl⟩ : ∃ D, D ≤ 10 ∧ d.length = 2 ^ D := by
    rcases hl with h | h
    · exact ⟨9, by norm_num, by rw [h]; norm_num⟩
    · exact ⟨10, by norm_num, by rw [h]; norm_num⟩
  have hlen : (iv d.val).length = 2 ^ D := by rw [iv_length]; exact hDl
  have h := mq_fwd_outer (iv d.val) D hD hlen d (Slice.len d) 1#usize 0 (by omega) (by simp)
    (by simp [hDl]) hDl hd (by simp only [Nat.sub_zero, pow_zero]; unfold intToNtt; rw [hlen])
  unfold mq.int_to_ntt
  obtain ⟨r, hr, _, hv⟩ := FalconQ64.Refine.exists_ok_of_spec h
  exact ⟨r, hr, hv⟩

def gAq (s : ℕ) (x y : ℤ) : ℤ := store (mHalf modQ (mAdd modQ (sigWord x) (sigWord y)))
def gBq (s : ℕ) (x y : ℤ) : ℤ := store (mmul modQ (mSub modQ (sigWord x) (sigWord y)) s)

theorem mq_inv_inner_body (sw : Std.U32) (hs : sw.val ≤ 12289) (it : core.ops.range.Range Std.Usize)
    (lo hi : Slice Std.I16) (hlo : it.end.val ≤ lo.length) (hhi : it.end.val ≤ hi.length)
    (hP : it.start.val < it.end.val →
      (0 ≤ (iv lo.val).getD it.start.val 0 ∧ (iv lo.val).getD it.start.val 0 ≤ 12289) ∧
      (0 ≤ (iv hi.val).getD it.start.val 0 ∧ (iv hi.val).getD it.start.val 0 ≤ 12289)) :
    mq.ntt_to_int_loop0_loop0_loop0.body sw it lo hi ⦃ r => match r with
      | .done p => it.end.val ≤ it.start.val ∧ p = (lo, hi)
      | .cont (it', lo', hi') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ lo'.length = lo.length ∧ hi'.length = hi.length ∧
          iv lo'.val = (iv lo.val).set it.start.val
            (gAq sw.val ((iv lo.val).getD it.start.val 0) ((iv hi.val).getD it.start.val 0)) ∧
          iv hi'.val = (iv hi.val).set it.start.val
            (gBq sw.val ((iv lo.val).getD it.start.val 0) ((iv hi.val).getD it.start.val 0)) ⦄ := by
  unfold mq.ntt_to_int_loop0_loop0_loop0.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hP hlt
    have hil : it.start.val < lo.val.length := by simp only [Slice.length] at hlo; omega
    have hih : it.start.val < hi.val.length := by simp only [Slice.length] at hhi; omega
    rw [iv_getD lo _ (by omega)] at a0 a1
    rw [iv_getD hi _ (by omega)] at b0 b1
    step as ⟨i, hi_⟩
    step with mq_word_val as ⟨x1, hx1⟩
    step as ⟨i1, hi1⟩
    step with mq_word_val as ⟨y1, hy1⟩
    have ha := sw_nonnegq i.val (by rw [hi_]; exact a0) (by rw [hi_]; exact a1)
    have hb := sw_nonnegq i1.val (by rw [hi1]; exact b0) (by rw [hi1]; exact b1)
    step with mq_add_val as ⟨i2, hi2⟩
    have hi2le : i2.val ≤ 12289 := by rw [hi2]; unfold mAdd; simp
    step with mq_half_val as ⟨i3, hi3⟩
    step as ⟨s1, hs1'⟩
    step with mq_sub_val as ⟨i6, hi6⟩
    have hi6le : i6.val ≤ 12289 := by rw [hi6]; unfold mSub; simp
    step with mq_mmul_val as ⟨i7, hi7⟩
    step as ⟨s2, hs2'⟩
    refine ⟨he1, hs1, hlt, by simp [hs1'], by simp [hs2'], ?_, ?_⟩
    · rw [hs1', Slice.set_val_eq, iv_set, store_val, hi3, hi2, hx1, hy1, iv_getD lo _ (by omega),
        iv_getD hi _ (by omega), ← hi_, ← hi1]; rfl
    · rw [hs2', Slice.set_val_eq, iv_set, store_val, hi7, hi6, hx1, hy1, iv_getD lo _ (by omega),
        iv_getD hi _ (by omega), ← hi_, ← hi1]; rfl
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq_inv_inner (sw : Std.U32) (hs : sw.val ≤ 12289) (h : Std.Usize) (lo hi : Slice Std.I16)
    (hl : lo.length = h.val) (hh : hi.length = h.val)
    (hW : ∀ k < h.val, (0 ≤ (iv lo.val).getD k 0 ∧ (iv lo.val).getD k 0 ≤ 12289) ∧
      (0 ≤ (iv hi.val).getD k 0 ∧ (iv hi.val).getD k 0 ≤ 12289)) :
    mq.ntt_to_int_loop0_loop0_loop0 { start := 0#usize, «end» := h } sw lo hi ⦃ p =>
      p.1.length = h.val ∧ p.2.length = h.val ∧
      iv p.1.val = List.zipWith (gAq sw.val) (iv lo.val) (iv hi.val) ∧
      iv p.2.val = List.zipWith (gBq sw.val) (iv lo.val) (iv hi.val) ⦄ := by
  unfold mq.ntt_to_int_loop0_loop0_loop0
  exact pair_loop _ (gAq sw.val) (gBq sw.val)
    (fun x y => (0 ≤ x ∧ x ≤ 12289) ∧ (0 ≤ y ∧ y ≤ 12289))
    (fun it lo hi h1 h2 h3 => mq_inv_inner_body sw hs it lo hi h1 h2 h3) h lo hi hl hh hW

/-- The block function of an inverse stage. -/
def invBlq (m t : ℕ) (d0 : List ℤ) (i : ℕ) : List ℤ :=
  invBlock modQ (igm modQ (i + m)) (((d0.drop (i * t)).take t).take (t / 2))
    (((d0.drop (i * t)).take t).drop (t / 2))

theorem invBl_lengthq (m t : ℕ) (d0 : List ℤ) (i : ℕ) (ht : t % 2 = 0) (hi : i * t + t ≤ d0.length) :
    (invBlq m t d0 i).length = t := by
  simp only [invBlq, invBlock, List.length_append, List.length_zipWith, List.length_take,
    List.length_drop]
  omega

theorem flatMap_invBl_lengthq (m t : ℕ) (d0 : List ℤ) (ht : t % 2 = 0) (hd : m * t ≤ d0.length) (i : ℕ)
    (hi : i ≤ m) : ((List.range i).flatMap (invBlq m t d0)).length = i * t := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [invBl_lengthq m t d0 i ht (by nlinarith)]; ring

theorem gA_rangeq (s : ℕ) (x y : ℤ) : 0 ≤ gAq s x y ∧ gAq s x y ≤ 12289 := by
  unfold gAq; apply store_mQ modQ (by norm_num)
  have h1 : mAdd modQ (sigWord x) (sigWord y) ≤ 12289 := by unfold mAdd; simp
  have h2 : 12289 &&& wrapSub 32 0 (mAdd modQ (sigWord x) (sigWord y) &&& 1) ≤ 12289 := Nat.and_le_left
  unfold mHalf; simp only [modQ] at h1 h2 ⊢; omega

theorem gB_rangeq (s : ℕ) (x y : ℤ) : 0 ≤ gBq s x y ∧ gBq s x y ≤ 12289 := by
  unfold gBq mmul; exact store_mQ modQ (by norm_num) _ (mred_le modQ (by norm_num) (by norm_num) _)

theorem mq_IGM_get (i : ℕ) (hi : i < 1024) : (mq.IGM.val[i]'(by simpa using hi)).val = igm modQ i := by
  have h : mq.IGM.val.map (·.val) = (List.range 1024).map (igm modQ) := by decide +kernel
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_range hi] at this
  rw [List.getElem?_eq_getElem (by simpa using hi)] at this
  simpa using this

theorem mq_inv_mid_body (ht t : Std.Usize) (gs : Slice Std.U16) (m : ℕ)
    (iter : core.ops.range.Range Std.Usize) (d : Slice Std.I16)
    (j0 : Std.Usize) (d0 : List ℤ) (hd0 : d0.length = m * t.val) (hn : d.length = m * t.val)
    (ht2 : t.val = 2 * ht.val) (hm : 2 * m ≤ 1024)
    (hgl : gs.length = m) (hgv : ∀ i < m, (gs.val.getD i 0#u16).val = igm modQ (i + m))
    (hend : iter.end.val = m) (hj0 : j0.val = iter.start.val * t.val) (hsm : iter.start.val ≤ m)
    (hinv : iv d.val = (List.range iter.start.val).flatMap (invBlq m t.val d0) ++
      d0.drop (iter.start.val * t.val))
    (hW : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 12289) :
    mq.ntt_to_int_loop0_loop0.body ht t gs iter d j0 ⦃ r => match r with
      | .done d' => iter.end.val ≤ iter.start.val ∧ d' = d
      | .cont (it', d', j0') => it'.end = iter.end ∧ it'.start.val = iter.start.val + 1 ∧
          iter.start.val < iter.end.val ∧ d'.length = d.length ∧
          j0'.val = it'.start.val * t.val ∧
          iv d'.val = (List.range it'.start.val).flatMap (invBlq m t.val d0) ++
            d0.drop (it'.start.val * t.val) ∧
          (∀ x ∈ iv d'.val, 0 ≤ x ∧ x ≤ 12289) ⦄ := by
  unfold mq.ntt_to_int_loop0_loop0.body
  by_cases hlt : iter.start.val < iter.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec iter hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    rw [hend] at hlt
    have ht0 : t.val % 2 = 0 := by omega
    have hle : (iter.start.val + 1) * t.val ≤ m * t.val := Nat.mul_le_mul_right _ (by omega)
    have hle' : iter.start.val * t.val + t.val ≤ d.length := by rw [hn]; nlinarith
    have hpre := flatMap_invBl_lengthq m t.val d0 ht0 (by omega) iter.start.val hsm
    have hgi : iter.start.val < gs.val.length := by simp only [Slice.length] at hgl; omega
    simp only [lift]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s1, back1, hs1v, hs1l, hback1⟩
    step as ⟨lo, hi, back2, hlo1, hhi1, hlov, hhiv, hback2⟩
    · rw [hs1l, hi3]; omega
    have hs1l' : s1.length = t.val := by rw [hs1l, hi3]; omega
    have hhil : hi.length = ht.val := by rw [hhi1, hs1l']; omega
    have hhil2 : ht.val ≤ hi.length := by omega
    step as ⟨hj, back3, hhjv, hhjl, hback3⟩
    have hhj : hj.val = hi.val := by
      rw [hhjv, List.slice_zero_j]
      exact List.take_of_length_le (by simp only [Slice.length] at hhil; omega)
    have hhjl' : hj.length = ht.val := by
      simp only [Slice.length] at hhil ⊢; rw [hhj]; exact hhil
    have hdrop : (iv d.val).drop (iter.start.val * t.val) = d0.drop (iter.start.val * t.val) := by
      rw [hinv, List.drop_left' hpre]
    have hs1iv : iv s1.val = (d0.drop (iter.start.val * t.val)).take t.val := by
      rw [hs1v, List.slice, hi3, hj0, show iter.start.val * t.val + t.val - iter.start.val * t.val = t.val by omega]
      rw [show iv (List.take t.val (List.drop (iter.start.val * t.val) d.val)) =
        ((iv d.val).drop (iter.start.val * t.val)).take t.val by simp [iv, List.map_take, List.map_drop], hdrop]
    have hlov' : iv lo.val = ((d0.drop (iter.start.val * t.val)).take t.val).take ht.val := by
      rw [hlov, show iv (List.take ht.val s1.val) = (iv s1.val).take ht.val by simp [iv, List.map_take], hs1iv]
    have hhiv' : iv hj.val = ((d0.drop (iter.start.val * t.val)).take t.val).drop ht.val := by
      rw [hhj, hhiv, show iv (List.drop ht.val s1.val) = (iv s1.val).drop ht.val by simp [iv, List.map_drop], hs1iv]
    have hsv : (core.convert.num.FromU32U16.from i2).val = igm modQ (iter.start.val + m) := by
      rw [core.convert.num.FromU32U16.from_val_eq]
      have hg := hgv iter.start.val hlt
      rw [List.getD_eq_getElem _ _ hgi] at hg
      rw [hi2]; exact hg
    have hsQ : (core.convert.num.FromU32U16.from i2).val ≤ 12289 := by
      rw [hsv]; exact (Nat.mod_lt _ (by norm_num)).le
    have hsub : ∀ x ∈ (d0.drop (iter.start.val * t.val)), 0 ≤ x ∧ x ≤ 12289 := by
      intro x hx; apply hW; rw [hinv]; exact List.mem_append_right _ hx
    have hWlo : ∀ k < ht.val, (0 ≤ (iv lo.val).getD k 0 ∧ (iv lo.val).getD k 0 ≤ 12289) ∧
        (0 ≤ (iv hj.val).getD k 0 ∧ (iv hj.val).getD k 0 ≤ 12289) := by
      intro k hk
      have hlo' : k < (iv lo.val).length := by
        have : (iv lo.val).length = ht.val := by rw [iv_length]; exact hlo1
        omega
      have hhi' : k < (iv hj.val).length := by
        have : (iv hj.val).length = ht.val := by rw [iv_length]; exact hhjl'
        omega
      constructor
      · apply hsub
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlo', Option.getD_some]
        have hm := List.getElem_mem hlo'
        generalize (iv lo.val)[k] = x at hm ⊢
        rw [hlov'] at hm
        exact List.mem_of_mem_take (List.mem_of_mem_take hm)
      · apply hsub
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhi', Option.getD_some]
        have hm := List.getElem_mem hhi'
        generalize (iv hj.val)[k] = x at hm ⊢
        rw [hhiv'] at hm
        exact List.mem_of_mem_take (List.mem_of_mem_drop hm)
    step with mq_inv_inner _ hsQ ht lo hj hlo1 hhjl' hWlo as ⟨lo1, hi1, hl1, hh1, hv1, hw1⟩
    step as ⟨j01, hj01⟩
    have hb3 : (back3 hi1).val = hi1.val := by
      rw [hback3]; apply setSlice_zero_full
      simp only [Slice.length] at hh1 hhil; omega
    have hb3l : (back3 hi1).length = s1.length - ht.val := by
      simp only [Slice.length] at hh1 hs1l' ⊢; rw [hb3]; omega
    have hb2 := (hback2 lo1 (back3 hi1) (by rw [hl1]) hb3l).1
    refine ⟨he1, hs1, by rw [hend]; exact hlt, ?_, ?_, ?_, ?_⟩
    · rw [hback1]; simp
    · rw [hj01, hj0, hs1]; ring
    · rw [hback1, Slice.setSlice!_val, hb2, hb3, iv_setSlice, hj0, hinv]
      have hX : iv (lo1.val ++ hi1.val) = invBlq m t.val d0 iter.start.val := by
        rw [show iv (lo1.val ++ hi1.val) = iv lo1.val ++ iv hi1.val by simp [iv], hv1, hw1, hlov', hhiv', hsv,
          show ht.val = t.val / 2 by omega]
        rfl
      rw [hX, ← hpre, setSlice_app _ _ _ (by
        rw [invBl_lengthq _ _ _ _ ht0 (by omega), List.length_drop]; omega)]
      rw [hs1, List.range_succ, List.flatMap_append, List.drop_drop, invBl_lengthq _ _ _ _ ht0 (by omega), hpre]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      congr 2; ring
    · intro x hx
      rw [hback1, Slice.setSlice!_val, hb2, hb3, iv_setSlice] at hx
      simp only [List.setSlice!, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hW x (List.mem_of_mem_take hx)
      · have hx' := List.mem_of_mem_take hx
        rw [show iv (lo1.val ++ hi1.val) = iv lo1.val ++ iv hi1.val by simp [iv], hv1, hw1,
          List.mem_append] at hx'
        rcases hx' with h | h
        · exact zipWith_P _ (fun x => 0 ≤ x ∧ x ≤ 12289) (gA_rangeq _) _ _ x h
        · exact zipWith_P _ (fun x => 0 ≤ x ∧ x ≤ 12289) (gB_rangeq _) _ _ x h
      · exact hW x (List.mem_of_mem_drop hx)
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq_inv_mid (d : Slice Std.I16) (t ht : Std.Usize) (gs : Slice Std.U16) (m : Std.Usize)
    (hn : d.length = m.val * t.val) (ht2 : t.val = 2 * ht.val) (hm : 2 * m.val ≤ 1024)
    (hgl : gs.length = m.val) (hgv : ∀ i < m.val, (gs.val.getD i 0#u16).val = igm modQ (i + m.val))
    (hW : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 12289) :
    mq.ntt_to_int_loop0_loop0 { start := 0#usize, «end» := m } d ht t 0#usize gs ⦃ d' =>
      d'.length = d.length ∧ iv d'.val = invStage modQ m.val ht.val (iv d.val) ∧
      (∀ x ∈ iv d'.val, 0 ≤ x ∧ x ≤ 12289) ⦄ := by
  have hd0 : (iv d.val).length = m.val * t.val := by rw [iv_length]; exact hn
  unfold mq.ntt_to_int_loop0_loop0
  apply loop.spec_decr_nat (fun p : core.ops.range.Range Std.Usize × Slice Std.I16 × Std.Usize =>
      p.1.end.val - p.1.start.val)
    (fun p => p.1.end = m ∧ p.1.start.val ≤ m.val ∧ p.2.1.length = d.length ∧
      p.2.2.val = p.1.start.val * t.val ∧
      iv p.2.1.val = (List.range p.1.start.val).flatMap (invBlq m.val t.val (iv d.val)) ++
        (iv d.val).drop (p.1.start.val * t.val) ∧
      (∀ x ∈ iv p.2.1.val, 0 ≤ x ∧ x ≤ 12289))
  · rintro ⟨it, dd, jj⟩ ⟨he, hs, hl, hj, hv, hw⟩
    dsimp only at he hs hl hj hv hw ⊢
    apply WP.spec_mono (mq_inv_mid_body ht t gs m.val it dd jj (iv d.val) hd0 (by rw [hl]; exact hn) ht2 hm
      hgl hgv (by rw [he]) hj hs hv hw)
    rintro (⟨it', d', j'⟩ | d') h
    · obtain ⟨he', hs', hlt', hl', hj', hv', hw'⟩ := h
      refine ⟨⟨he'.trans he, show it'.start.val ≤ m.val by rw [he] at hlt'; omega, hl'.trans hl, hj', hv', hw'⟩, ?_⟩
      show it'.end.val - it'.start.val < it.end.val - it.start.val
      rw [he']; omega
    · obtain ⟨hle, rfl⟩ := h
      rw [he] at hle
      have hsm : it.start.val = m.val := by omega
      refine ⟨hl, ?_, hw⟩
      rw [hv, hsm, List.drop_of_length_le (by rw [hd0]), List.append_nil]
      unfold invStage invBlq
      rw [ht2, show 2 * ht.val / 2 = ht.val by omega]
  · refine ⟨rfl, by simp, rfl, by simp, by simp, hW⟩

theorem mq_inv_outer (d0 : List ℤ) (D : ℕ) (hD1 : 1 ≤ D) (hD : D ≤ 10)
    (d : Slice Std.I16) (t hm : Std.Usize) (k : ℕ) (hk : k ≤ D) (hhm : hm.val = 2 ^ D / 2 ^ (k + 1))
    (ht : t.val = 2 ^ k) (hl : d.length = 2 ^ D) (hW : ∀ x ∈ iv d.val, 0 ≤ x ∧ x ≤ 12289)
    (hinv : invLoop modQ (2 ^ D - k) (2 ^ D / 2 ^ (k + 1)) (2 ^ k) (iv d.val) = nttToInt modQ d0) :
    mq.ntt_to_int_loop0 d t hm ⦃ r => r.length = 2 ^ D ∧ iv r.val = nttToInt modQ d0 ∧
      (∀ x ∈ iv r.val, 0 ≤ x ∧ x ≤ 12289) ⦄ := by
  unfold mq.ntt_to_int_loop0
  apply loop.spec_decr_nat (fun p : Slice Std.I16 × Std.Usize × Std.Usize => p.2.2.val)
    (fun p => ∃ k, k ≤ D ∧ p.2.2.val = 2 ^ D / 2 ^ (k + 1) ∧ p.2.1.val = 2 ^ k ∧ p.1.length = 2 ^ D ∧
      (∀ x ∈ iv p.1.val, 0 ≤ x ∧ x ≤ 12289) ∧
      invLoop modQ (2 ^ D - k) (2 ^ D / 2 ^ (k + 1)) (2 ^ k) (iv p.1.val) = nttToInt modQ d0)
  · rintro ⟨dd, tt, hh⟩ ⟨k, hk, hhv, htv, hl, hW, hinv⟩
    dsimp only at hk hhv htv hl hW hinv ⊢
    unfold mq.ntt_to_int_loop0.body
    have hlen : (iv dd.val).length = 2 ^ D := by rw [iv_length]; exact hl
    by_cases hlt : k < D
    · have hhp : 2 ^ D / 2 ^ (k + 1) = 2 ^ (D - 1 - k) := by
        rw [Nat.pow_div (by omega) (by norm_num)]; congr 1; omega
      have hhpos : hh.val ≠ 0 := by rw [hhv, hhp]; positivity
      rw [if_pos (by scalar_tac)]
      have hpk : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      step as ⟨dt, hdt, _⟩
      · rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have hdtv : dt.val = 2 ^ (k + 1) := by
        have hsz : tt.val * 2 < Usize.size := by
          have := FalconQ64.Refine.StorageAux.usize_size_gt; rw [htv]; omega
        rw [hdt, Nat.shiftLeft_eq, pow_one, Nat.mod_eq_of_lt hsz, htv, pow_succ]
      have hpD : 2 ^ (D - 1 - k) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hm2 : 2 * hh.val ≤ 1024 := by rw [hhv, hhp]; omega
      step as ⟨i1, hi1⟩
      step as ⟨gs, hgsv, hgsl⟩
      have hi1v : i1.val = 2 * hh.val := by scalar_tac
      have hgl : gs.length = hh.val := by rw [hgsl, hi1v]; omega
      have hgv : ∀ i < hh.val, (gs.val.getD i 0#u16).val = igm modQ (i + hh.val) := by
        intro i hi
        have hlt' : hh.val + i < 1024 := by omega
        have e1 : gs.val.getD i 0#u16 = mq.IGM.val.getD (hh.val + i) 0#u16 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hgsv, List.slice,
            List.getElem?_take, if_pos (by rw [hi1v]; omega), List.getElem?_drop]
          first | rfl | simp [Array.to_slice]
        rw [e1, List.getD_eq_getElem _ _ (by simpa using hlt'), mq_IGM_get _ hlt', Nat.add_comm]
      step with mq_inv_mid dd dt tt gs hh (by rw [hl, hhv, hhp, hdtv, ← pow_add]; congr 1; omega)
        (by rw [hdtv, htv, pow_succ]; ring) hm2 hgl hgv hW as ⟨d1, hd1l, hd1v, hd1w⟩
      step as ⟨hm1, hhm1, _⟩
      · rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have hhm1v : hm1.val = 2 ^ D / 2 ^ (k + 1 + 1) := by
        rw [hhm1, Nat.shiftRight_eq_div_pow, hhv, Nat.div_div_eq_div_mul, ← pow_add]
      refine ⟨⟨k + 1, by omega, hhm1v, hdtv, by rw [hd1l, hl], hd1w, ?_⟩, ?_⟩
      · rw [← hinv, hd1v, hhv, htv]
        symm
        have hkD : k < 2 ^ D := lt_of_lt_of_le hlt (Nat.lt_two_pow_self).le
        rw [show 2 ^ D - k = (2 ^ D - (k + 1)) + 1 by omega]
        simp only [invLoop]
        rw [if_pos (by rw [hhp]; positivity), show 2 * 2 ^ k = 2 ^ (k + 1) by ring,
          show 2 ^ D / 2 ^ (k + 1) / 2 = 2 ^ D / 2 ^ (k + 1 + 1) by
            rw [Nat.div_div_eq_div_mul, ← pow_succ]]
      · show hm1.val < hh.val
        rw [hhm1, Nat.shiftRight_eq_div_pow]; omega
    · have hkD : k = D := by omega
      subst hkD
      have hz : hh.val = 0 := by rw [hhv]; exact Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
      rw [if_neg (by scalar_tac)]
      simp only [WP.spec_ok]
      refine ⟨hl, ?_, hW⟩
      rw [← hinv, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega) : 2 ^ k < 2 ^ (k + 1))]
      cases h : 2 ^ k - k with
      | zero => rfl
      | succ f => simp only [invLoop]; rw [if_neg (by simp)]
  · exact ⟨k, hk, hhm, ht, hl, hW, hinv⟩

theorem range_map_getD (l : List ℤ) (g : ℤ → ℤ) :
    (List.range l.length).map (fun k => g (l.getD k 0)) = l.map g := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]; rfl

theorem range_zip_getD (a b : List ℤ) (hl : a.length = b.length) (f : ℤ → ℤ → ℤ) :
    (List.range a.length).map (fun k => f (a.getD k 0) (b.getD k 0)) = List.zipWith f a b := by
  apply List.ext_getElem (by simp [hl])
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith]
  simp only [List.length_map, List.length_range] at h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]; rfl

theorem mq2_its_body (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16)
    (hend : it.end.val ≤ d.length) :
    mq2.int_to_signed_loop.body it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val (toSignedWord modP ((iv d.val).getD it.start.val 0)) ⦄ := by
  unfold mq2.int_to_signed_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    step as ⟨i1, hi1⟩
    step with mq2_word_val as ⟨x, hx⟩
    step as ⟨i2, hi2⟩
    · simp [mq2Q]
    step as ⟨i3, hi3, _⟩
    step as ⟨i5, hi5, _⟩
    step as ⟨s, hs⟩
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, iv_getD d _ (by omega), ← hi1, store_val]
    congr 1
    unfold toSignedWord
    simp only [u32_wsub_val, UScalar.val_and, hi5, hi3, hi2, Nat.shiftRight_eq_div_pow, mq2Q, hx]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq2_sub_body (b : Slice Std.I16) (hb : ∀ k < b.length, 0 ≤ (iv b.val).getD k 0 ∧ (iv b.val).getD k 0 ≤ 18433)
    (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16) (hend : it.end.val ≤ d.length)
    (hbl : it.start.val < it.end.val → it.start.val < b.length)
    (hP : it.start.val < it.end.val → 0 ≤ (iv d.val).getD it.start.val 0 ∧ (iv d.val).getD it.start.val 0 ≤ 18433) :
    mq2.sub_poly_loop.body b it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val
            (store (mSub modP (sigWord ((iv d.val).getD it.start.val 0)) (sigWord ((iv b.val).getD it.start.val 0)))) ⦄ := by
  unfold mq2.sub_poly_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    have hib : it.start.val < b.val.length := by have := hbl hlt; simp only [Slice.length] at this; omega
    obtain ⟨a0, a1⟩ := hP hlt
    obtain ⟨b0, b1⟩ := hb it.start.val (by omega)
    rw [iv_getD d _ (by omega)] at a0 a1
    rw [iv_getD b _ (by omega)] at b0 b1
    step as ⟨i1, hi1⟩
    step with mq2_word_val as ⟨x, hx⟩
    step as ⟨i3, hi3⟩
    step with mq2_word_val as ⟨y, hy⟩
    have ha := sw_nonneg i1.val (by rw [hi1]; exact a0) (by rw [hi1]; exact a1)
    have hb' := sw_nonneg i3.val (by rw [hi3]; exact b0) (by rw [hi3]; exact b1)
    step with mq2_sub_val as ⟨i5, hi5⟩
    step as ⟨s, hs⟩
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, iv_getD d _ (by omega), iv_getD b _ (by omega), ← hi1, ← hi3,
      store_val, hi5, hx, hy]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq2_add_body (b : Slice Std.I16) (hb : ∀ k < b.length, 0 ≤ (iv b.val).getD k 0 ∧ (iv b.val).getD k 0 ≤ 18433)
    (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16) (hend : it.end.val ≤ d.length)
    (hbl : it.start.val < it.end.val → it.start.val < b.length)
    (hP : it.start.val < it.end.val → 0 ≤ (iv d.val).getD it.start.val 0 ∧ (iv d.val).getD it.start.val 0 ≤ 18433) :
    mq2.add_poly_loop.body b it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val
            (store (mAdd modP (sigWord ((iv d.val).getD it.start.val 0)) (sigWord ((iv b.val).getD it.start.val 0)))) ⦄ := by
  unfold mq2.add_poly_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    have hib : it.start.val < b.val.length := by have := hbl hlt; simp only [Slice.length] at this; omega
    obtain ⟨a0, a1⟩ := hP hlt
    obtain ⟨b0, b1⟩ := hb it.start.val (by omega)
    rw [iv_getD d _ (by omega)] at a0 a1
    rw [iv_getD b _ (by omega)] at b0 b1
    step as ⟨i1, hi1⟩
    step with mq2_word_val as ⟨x, hx⟩
    step as ⟨i3, hi3⟩
    step with mq2_word_val as ⟨y, hy⟩
    have ha := sw_nonneg i1.val (by rw [hi1]; exact a0) (by rw [hi1]; exact a1)
    have hb' := sw_nonneg i3.val (by rw [hi3]; exact b0) (by rw [hi3]; exact b1)
    step with mq2_add_val as ⟨i5, hi5⟩
    step as ⟨s, hs⟩
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, iv_getD d _ (by omega), iv_getD b _ (by omega), ← hi1, ← hi3,
      store_val, hi5, hx, hy]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq2_mul_body (b : Slice Std.I16) (hb : ∀ k < b.length, 0 ≤ (iv b.val).getD k 0 ∧ (iv b.val).getD k 0 ≤ 18433)
    (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16) (hend : it.end.val ≤ d.length)
    (hbl : it.start.val < it.end.val → it.start.val < b.length)
    (hP : it.start.val < it.end.val → 0 ≤ (iv d.val).getD it.start.val 0 ∧ (iv d.val).getD it.start.val 0 ≤ 18433) :
    mq2.mul_ntt_loop.body b it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val
            (store (mmul modP (mmul modP (sigWord ((iv d.val).getD it.start.val 0))
              (sigWord ((iv b.val).getD it.start.val 0))) modP.R2)) ⦄ := by
  unfold mq2.mul_ntt_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    have hib : it.start.val < b.val.length := by have := hbl hlt; simp only [Slice.length] at this; omega
    obtain ⟨a0, a1⟩ := hP hlt
    obtain ⟨b0, b1⟩ := hb it.start.val (by omega)
    rw [iv_getD d _ (by omega)] at a0 a1
    rw [iv_getD b _ (by omega)] at b0 b1
    step as ⟨i1, hi1⟩
    step with mq2_word_val as ⟨x, hx⟩
    step as ⟨i3, hi3⟩
    step with mq2_word_val as ⟨y, hy⟩
    have ha := sw_nonneg i1.val (by rw [hi1]; exact a0) (by rw [hi1]; exact a1)
    have hb' := sw_nonneg i3.val (by rw [hi3]; exact b0) (by rw [hi3]; exact b1)
    step with mq2_mmul_val as ⟨i5, hi5⟩
    have hi5le : i5.val ≤ 18433 := by rw [hi5]; exact mred_le modP (by norm_num) (by norm_num) _
    have hR2 : (mq2.R2 : Std.U32).val = 806 := by simp [mq2.R2]
    step with mq2_mmul_val as ⟨i6, hi6⟩
    step as ⟨s, hs⟩
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, iv_getD d _ (by omega), iv_getD b _ (by omega), ← hi1, ← hi3,
      store_val, hi6, hi5, hx, hy, hR2]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq2_mc_body (m : Std.U32) (hm : m.val ≤ 18433)
    (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16) (hend : it.end.val ≤ d.length) :
    mq2.mulconst_loop.body m it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val (store (mmul modP (sigWord ((iv d.val).getD it.start.val 0)) m.val)) ⦄ := by
  unfold mq2.mulconst_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    step as ⟨i1, hi1⟩
    step with mq2_word_val as ⟨x, hx⟩
    have hxle : x.val < 2 ^ 16 := by rw [hx]; unfold sigWord asUnsigned; omega
    step with mq2_mmul_val as ⟨i3, hi3⟩
    step as ⟨s, hs⟩
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, iv_getD d _ (by omega), ← hi1, store_val, hi3, hx]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq2_sti_spec' (d : Slice Std.I16) :
    ∃ r, mq2.signed_to_int d = ok r ∧ iv r.val = signedToIntP (iv d.val) ∧ r.length = d.length := by
  have h := map_loop_full (fun it d => mq2.signed_to_int_loop.body it d) (fun _ x => toRes modP x)
    (fun _ _ => True) (fun it d h _ => mq2_sti_body_val it d h) d (fun _ _ => trivial)
  unfold mq2.signed_to_int mq2.signed_to_int_loop
  obtain ⟨r, hr, hl, hv⟩ := FalconQ64.Refine.exists_ok_of_spec h
  refine ⟨r, hr, ?_, hl⟩
  rw [hv, show d.length = (iv d.val).length by rw [iv_length], range_map_getD]; rfl

theorem mq2_its_spec' (d : Slice Std.I16) :
    ∃ r, mq2.int_to_signed d = ok r ∧ iv r.val = intToSigned modP (iv d.val) := by
  have h := map_loop_full (fun it d => mq2.int_to_signed_loop.body it d) (fun _ x => toSignedWord modP x)
    (fun _ _ => True) (fun it d h _ => mq2_its_body it d h) d (fun _ _ => trivial)
  unfold mq2.int_to_signed mq2.int_to_signed_loop
  obtain ⟨r, hr, hl, hv⟩ := FalconQ64.Refine.exists_ok_of_spec h
  refine ⟨r, hr, ?_⟩
  rw [hv, show d.length = (iv d.val).length by rw [iv_length], range_map_getD]; rfl

theorem mq2_mc_spec' (a : Slice Std.I16) :
    ∃ r, mq2.mulconst a 3#u32 = ok r ∧ iv r.val = mulconst modP (iv a.val) 3 := by
  have hR2 : (mq2.R2 : Std.U32).val = 806 := by simp [mq2.R2]
  have htr : mq2.mulconst a 3#u32 ⦃ r => iv r.val = mulconst modP (iv a.val) 3 ⦄ := by
    unfold mq2.mulconst
    step with mq2_mmul_val as ⟨m1, hm1⟩
    have hm1le : m1.val ≤ 18433 := by rw [hm1]; exact mred_le modP (by norm_num) (by norm_num) _
    apply WP.spec_mono (map_loop_full (fun it d => mq2.mulconst_loop.body m1 it d)
      (fun _ x => store (mmul modP (sigWord x) m1.val)) (fun _ _ => True)
      (fun it d h _ => mq2_mc_body m1 hm1le it d h) a (fun _ _ => trivial))
    intro r ⟨hl, hv⟩
    rw [hv, show a.length = (iv a.val).length by rw [iv_length],
      range_map_getD (iv a.val) (fun x => store (mmul modP (sigWord x) m1.val))]
    unfold mulconst; rw [hm1, hR2]
  obtain ⟨r, hr, hv⟩ := FalconQ64.Refine.exists_ok_of_spec htr
  exact ⟨r, hr, hv⟩

theorem zip_spec_aux (a b : Slice Std.I16) (hl : a.length = b.length) (f : ℤ → ℤ → ℤ) :
    (List.range a.length).map (fun k => f ((iv a.val).getD k 0) ((iv b.val).getD k 0)) =
      List.zipWith f (iv a.val) (iv b.val) := by
  rw [show a.length = (iv a.val).length by rw [iv_length]]
  exact range_zip_getD _ _ (by rw [iv_length, iv_length]; exact hl) f

theorem words_getD (Q : ℕ) (l : List ℤ) (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ (Q : ℤ)) (k : ℕ) (hk : k < l.length) :
    0 ≤ l.getD k 0 ∧ l.getD k 0 ≤ Q := (mem_iff_getD l _).1 h k hk

theorem mq2_sub_spec' (a b : Slice Std.I16) (hl : a.length = b.length)
    (ha : ∀ x ∈ iv a.val, 0 ≤ x ∧ x ≤ 18433) (hb : ∀ x ∈ iv b.val, 0 ≤ x ∧ x ≤ 18433) :
    ∃ r, mq2.sub_poly a b = ok r ∧ iv r.val = subPoly modP (iv a.val) (iv b.val) := by
  have h := map_loop_full (fun it d => mq2.sub_poly_loop.body b it d)
    (fun k x => store (mSub modP (sigWord x) (sigWord ((iv b.val).getD k 0))))
    (fun k x => (0 ≤ x ∧ x ≤ 18433) ∧ k < b.length)
    (fun it d h hP => mq2_sub_body b (fun k hk => words_getD 18433 _ hb k (by rw [iv_length]; exact hk))
      it d h (fun hlt => (hP hlt).2) (fun hlt => (hP hlt).1)) a
    (fun k hk => ⟨words_getD 18433 _ ha k (by rw [iv_length]; exact hk), by omega⟩)
  unfold mq2.sub_poly mq2.sub_poly_loop
  obtain ⟨r, hr, _, hv⟩ := FalconQ64.Refine.exists_ok_of_spec h
  refine ⟨r, hr, ?_⟩
  rw [hv, zip_spec_aux a b hl (fun x y => store (mSub modP (sigWord x) (sigWord y)))]; rfl

theorem mq2_add_spec' (a b : Slice Std.I16) (hl : a.length = b.length)
    (ha : ∀ x ∈ iv a.val, 0 ≤ x ∧ x ≤ 18433) (hb : ∀ x ∈ iv b.val, 0 ≤ x ∧ x ≤ 18433) :
    ∃ r, mq2.add_poly a b = ok r ∧ iv r.val = addPoly modP (iv a.val) (iv b.val) := by
  have h := map_loop_full (fun it d => mq2.add_poly_loop.body b it d)
    (fun k x => store (mAdd modP (sigWord x) (sigWord ((iv b.val).getD k 0))))
    (fun k x => (0 ≤ x ∧ x ≤ 18433) ∧ k < b.length)
    (fun it d h hP => mq2_add_body b (fun k hk => words_getD 18433 _ hb k (by rw [iv_length]; exact hk))
      it d h (fun hlt => (hP hlt).2) (fun hlt => (hP hlt).1)) a
    (fun k hk => ⟨words_getD 18433 _ ha k (by rw [iv_length]; exact hk), by omega⟩)
  unfold mq2.add_poly mq2.add_poly_loop
  obtain ⟨r, hr, _, hv⟩ := FalconQ64.Refine.exists_ok_of_spec h
  refine ⟨r, hr, ?_⟩
  rw [hv, zip_spec_aux a b hl (fun x y => store (mAdd modP (sigWord x) (sigWord y)))]; rfl

theorem mq2_mul_spec' (a b : Slice Std.I16) (hl : a.length = b.length)
    (ha : ∀ x ∈ iv a.val, 0 ≤ x ∧ x ≤ 18433) (hb : ∀ x ∈ iv b.val, 0 ≤ x ∧ x ≤ 18433) :
    ∃ r, mq2.mul_ntt a b = ok r ∧ iv r.val = mulNtt modP (iv a.val) (iv b.val) := by
  have h := map_loop_full (fun it d => mq2.mul_ntt_loop.body b it d)
    (fun k x => store (mmul modP (mmul modP (sigWord x) (sigWord ((iv b.val).getD k 0))) modP.R2))
    (fun k x => (0 ≤ x ∧ x ≤ 18433) ∧ k < b.length)
    (fun it d h hP => mq2_mul_body b (fun k hk => words_getD 18433 _ hb k (by rw [iv_length]; exact hk))
      it d h (fun hlt => (hP hlt).2) (fun hlt => (hP hlt).1)) a
    (fun k hk => ⟨words_getD 18433 _ ha k (by rw [iv_length]; exact hk), by omega⟩)
  unfold mq2.mul_ntt mq2.mul_ntt_loop
  obtain ⟨r, hr, _, hv⟩ := FalconQ64.Refine.exists_ok_of_spec h
  refine ⟨r, hr, ?_⟩
  rw [hv, zip_spec_aux a b hl (fun x y => store (mmul modP (mmul modP (sigWord x) (sigWord y)) modP.R2))]; rfl

/-! ### Gates -/

theorem u16_lt (x : Std.U16) : x.val < 2 ^ 16 := by
  have := x.hBounds; simpa only [UScalarTy.U16_numBits_eq] using this

theorem u16_wsub_val (x y : Std.U16) :
    (core.num.U16.wrapping_sub x y).val = wrapSub 16 x.val y.val := by
  rw [core.num.U16.wrapping_sub_val_eq]
  unfold wrapSub
  rw [Nat.mod_eq_of_lt (u16_lt y)]
  simp [U16.size, U16.numBits]

theorem magnitude_triple (x : Std.I16) : gates.magnitude x ⦃ r => r.val = magnitude x.val ⦄ := by
  unfold gates.magnitude
  simp only [lift]
  step as ⟨i, hi⟩
  rw [u16_wsub_val, UScalar.val_xor, u16_wsub_val, hi, Nat.shiftRight_eq_div_pow, IScalar.hcast_val_eq]
  rfl

theorem i16_bounds (x : Std.I16) : -2 ^ 15 ≤ x.val ∧ x.val < 2 ^ 15 := by
  constructor <;> scalar_tac

theorem mag_le (x : Std.I16) : magnitude x.val ≤ 2 ^ 15 := by
  obtain ⟨h1, h2⟩ := i16_bounds x
  rw [FalconQ64.Math.Output.magnitude_eq x.val h1 h2]; omega

theorem foldl_take_succ {α β : Type} (f : β → α → β) (b : β) (l : List α) (i : ℕ) (h : i < l.length) :
    (l.take (i + 1)).foldl f b = f ((l.take i).foldl f b) (l[i]'h) := by
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem h]; rfl

theorem top_or (a b : ℕ) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (2 ^ 31 ≤ a ||| b) ↔ (2 ^ 31 ≤ a ∨ 2 ^ 31 ≤ b) := by
  have key : ∀ x, x < 2 ^ 32 → (2 ^ 31 ≤ x ↔ x.testBit 31 = true) := by
    intro x hx; rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
  have hab : a ||| b < 2 ^ 32 := Nat.or_lt_two_pow ha hb
  rw [key _ hab, key _ ha, key _ hb, Nat.testBit_or, Bool.or_eq_true]

theorem wsub840 (m : Std.U32) (hm : m.val ≤ 2 ^ 15) :
    (core.num.U32.wrapping_sub 840#u32 m).val < 2 ^ 32 ∧
      (2 ^ 31 ≤ (core.num.U32.wrapping_sub 840#u32 m).val ↔ ¬ m.val ≤ 840) := by
  rw [u32_wsub_val]
  unfold wrapSub
  simp only [show (840#u32 : Std.U32).val = 840 from rfl]
  have hm' : m.val % 2 ^ 32 = m.val := Nat.mod_eq_of_lt (by omega)
  rw [hm']
  simp only [show (2 : ℕ) ^ 32 = 4294967296 by norm_num, show (2 : ℕ) ^ 31 = 2147483648 by norm_num]
  simp only [show (2 : ℕ) ^ 15 = 32768 by norm_num] at hm
  constructor
  · omega
  · omega

/-- The loop of `candidate_accepted` with 32-bit accumulators: the norm is the `gateState` norm
modulo `2^32`, the top bit of `over` is set when some magnitude exceeds 840, the digit count is
exact; while every magnitude is at most 840 the norm stays below `k · 2 · 840²`. -/
theorem ca_loop (s1 s2 : Slice Std.I16) (n : Std.Usize) (h1 : s1.length = n.val)
    (h2 : s2.length = n.val) (hn : n.val ≤ 1024)
    (it : core.ops.range.Range Std.Usize) (norm over digits : Std.U32)
    (he : it.end = n) (hs : it.start.val ≤ n.val)
    (hnv : norm.val = (gateState (iv s1.val) (iv s2.val) it.start.val).1 % 2 ^ 32)
    (hov : 2 ^ 31 ≤ over.val ↔ (gateState (iv s1.val) (iv s2.val) it.start.val).2.1 = false)
    (hdv : digits.val = (gateState (iv s1.val) (iv s2.val) it.start.val).2.2)
    (hcb : (gateState (iv s1.val) (iv s2.val) it.start.val).2.1 = true →
      (gateState (iv s1.val) (iv s2.val) it.start.val).1 ≤ it.start.val * 1411200)
    (hdb : digits.val ≤ it.start.val * 2 ^ 8) :
    gates.candidate_accepted_loop it s1 s2 norm over digits ⦃ r =>
      r.1.val = (gateState (iv s1.val) (iv s2.val) n.val).1 % 2 ^ 32 ∧
      (2 ^ 31 ≤ r.2.1.val ↔ (gateState (iv s1.val) (iv s2.val) n.val).2.1 = false) ∧
      r.2.2.val = (gateState (iv s1.val) (iv s2.val) n.val).2.2 ∧
      ((gateState (iv s1.val) (iv s2.val) n.val).2.1 = true →
        (gateState (iv s1.val) (iv s2.val) n.val).1 ≤ n.val * 1411200) ⦄ := by
  unfold gates.candidate_accepted_loop
  apply loop.spec_decr_nat (fun p => n.val + 1 - p.1.start.val)
    (fun p => p.1.end = n ∧ p.1.start.val ≤ n.val ∧
      p.2.1.val = (gateState (iv s1.val) (iv s2.val) p.1.start.val).1 % 2 ^ 32 ∧
      (2 ^ 31 ≤ p.2.2.1.val ↔ (gateState (iv s1.val) (iv s2.val) p.1.start.val).2.1 = false) ∧
      p.2.2.2.val = (gateState (iv s1.val) (iv s2.val) p.1.start.val).2.2 ∧
      ((gateState (iv s1.val) (iv s2.val) p.1.start.val).2.1 = true →
        (gateState (iv s1.val) (iv s2.val) p.1.start.val).1 ≤ p.1.start.val * 1411200) ∧
      p.2.2.2.val ≤ p.1.start.val * 2 ^ 8) _ _
    (it, norm, over, digits) ?_ ⟨he, hs, hnv, hov, hdv, hcb, hdb⟩
  rintro ⟨it, norm, over, digits⟩ ⟨he, hs, hnv, hov, hdv, hcb, hdb⟩
  dsimp only at he hs hnv hov hdv hcb hdb ⊢
  unfold gates.candidate_accepted_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    rw [he] at hlt
    have hk1 : it.start.val < s1.val.length := by simp only [Slice.length] at h1; omega
    have hk2 : it.start.val < s2.val.length := by simp only [Slice.length] at h2; omega
    step as ⟨x1, hx1⟩
    step with magnitude_triple as ⟨m1, hm1⟩
    step as ⟨x2, hx2⟩
    step with magnitude_triple as ⟨m2, hm2⟩
    have hma : (core.convert.num.FromU32U16.from m1).val = m1.val := core.convert.num.FromU32U16.from_val_eq m1
    have hmb : (core.convert.num.FromU32U16.from m2).val = m2.val := core.convert.num.FromU32U16.from_val_eq m2
    have hm1le : m1.val ≤ 2 ^ 15 := hm1 ▸ mag_le x1
    have hm2le : m2.val ≤ 2 ^ 15 := hm2 ▸ mag_le x2
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨i11, hi11, _⟩
    step as ⟨digits1, hd1⟩
    have hx1v : x1.val = (iv s1.val).getD it.start.val 0 := by
      rw [iv_getD s1 _ (by simpa using hk1), hx1]
    have hx2v : x2.val = (iv s2.val).getD it.start.val 0 := by
      rw [iv_getD s2 _ (by simpa using hk2), hx2]
    have hc11 : i11.val = m2.val / 2 ^ 7 := by
      rw [hi11, hmb]; simp [Nat.shiftRight_eq_div_pow]
    obtain ⟨w1l, w1⟩ := wsub840 (core.convert.num.FromU32U16.from m1) (by rw [hma]; exact hm1le)
    obtain ⟨w2l, w2⟩ := wsub840 (core.convert.num.FromU32U16.from m2) (by rw [hmb]; exact hm2le)
    rw [hma] at w1; rw [hmb] at w2
    have hst := FalconQ64.Math.Output.Aux.gateState_succ (iv s1.val) (iv s2.val) it.start.val
    rw [← hx1v, ← hx2v, ← hm1, ← hm2] at hst
    try simp only [WP.spec_ok]
    refine ⟨by rw [he1, he], by omega, ?_, ?_, ?_, ?_, ?_, by omega⟩
    · rw [hs1, hst, u32_wadd_val, hi7, hi5, hi6, hma, hmb, hnv]
      unfold wrapAdd; simp only []; omega
    · rw [hs1, hst, UScalar.val_or, UScalar.val_or,
        top_or _ _ (u32_lt over) (Nat.or_lt_two_pow w1l w2l), top_or _ _ w1l w2l, hov, w1, w2]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      try simp only [coefficientCap]
      try tauto
    · rw [hs1, hst, hd1, hc11, hdv]
    · rw [hs1, hst]
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_imp]
      intro hc ha hb
      simp only [coefficientCap] at ha hb
      have h0 := hcb hc
      have e1 : m1.val * m1.val ≤ 840 * 840 := Nat.mul_le_mul ha ha
      have e2 : m2.val * m2.val ≤ 840 * 840 := Nat.mul_le_mul hb hb
      generalize m1.val * m1.val = A at *
      generalize m2.val * m2.val = B at *
      omega
    · rw [hs1, hd1, hc11]; omega
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    show WP.spec (ok (ControlFlow.done (norm, over, digits))) _
    rw [WP.spec_ok]
    have : it.start.val = n.val := by rw [he] at hlt; omega
    rw [← this]; exact ⟨hnv, hov, hdv, hcb⟩

theorem ca_core (s1 s2 : Slice Std.I16) (n : Std.Usize) (L : Std.U32) (D : Std.U32) (deg : Degree)
    (hn : n.val = degreeN deg) (hL : L.val = normLimit deg) (hD : D.val = digitLimit deg)
    (hn1 : n.val ≤ 1024) :
    (if (Slice.len s1 != n) = true then ok false
     else if (Slice.len s2 != n) = true then ok false
     else do
       let (norm, over, digits) ← gates.candidate_accepted_loop { start := 0#usize, «end» := n } s1 s2
         0#u32 0#u32 0#u32
       let i2 ← over >>> 31#i32
       ok (((i2 = 0#u32) && (norm <= L)) && (digits <= D))) ⦃ b =>
      b = candidateAccepted deg (iv s1.val) (iv s2.val) ⦄ := by
  have hl : ∀ s : Slice Std.I16, (iv s.val).length = s.length := fun s => by simp [iv, Slice.length]
  unfold candidateAccepted
  rw [hl, hl]
  by_cases h1 : s1.length = degreeN deg
  · by_cases h2 : s2.length = degreeN deg
    · rw [if_neg (show ¬ (s1.length ≠ degreeN deg ∨ s2.length ≠ degreeN deg) by omega)]
      split
      · rename_i hc
        exfalso; rw [bne_iff_ne] at hc; apply hc; apply (UScalar.eq_equiv _ _).2
        rw [Slice.len_val, h1, hn]
      split
      · rename_i hc
        exfalso; rw [bne_iff_ne] at hc; apply hc; apply (UScalar.eq_equiv _ _).2
        rw [Slice.len_val, h2, hn]
      apply WP.spec_bind (ca_loop s1 s2 n (by rw [h1, hn]) (by rw [h2, hn]) hn1 _ 0#u32 0#u32 0#u32
        rfl (by simp) (by rfl) (by simp [FalconQ64.Spec.Output.gateState]) (by rfl)
        (by simp [FalconQ64.Spec.Output.gateState]) (by simp))
      rintro ⟨norm, over, digits⟩ ⟨hnv, hov, hdv, hcb⟩
      simp only [] at hnv hov hdv hcb
      rw [← hn]
      step as ⟨i2, hi2, _⟩
      try simp only [WP.spec_ok]
      have hi2v : i2.val = over.val / 2 ^ 31 := by rw [hi2]; simp [Nat.shiftRight_eq_div_pow]
      have hov' := u32_lt over
      rw [← hL, ← hD]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hz : i2 = 0#u32 ↔ (gateState (iv s1.val) (iv s2.val) n.val).2.1 = true := by
        constructor
        · intro h; have : i2.val = 0 := by rw [h]; rfl
          rw [hi2v] at this
          by_contra hc; rw [Bool.not_eq_true] at hc; have := hov.2 hc; omega
        · intro h; apply UScalar.eq_of_val_eq; rw [hi2v]
          have : ¬ 2 ^ 31 ≤ over.val := fun h' => by rw [hov.1 h'] at h; cases h
          simp; omega
      constructor
      · rintro ⟨⟨hzi, hnl⟩, hdl⟩
        have hc := hz.1 hzi
        have hb := hcb hc
        have hnl' : norm.val ≤ L.val := by scalar_tac
        refine ⟨⟨hc, ?_⟩, ?_⟩
        · rw [hnv, Nat.mod_eq_of_lt (by omega)] at hnl'; exact hnl'
        · rw [← hdv]; scalar_tac
      · rintro ⟨⟨hc, hnl⟩, hdl⟩
        have hb := hcb hc
        refine ⟨⟨hz.2 hc, ?_⟩, ?_⟩
        · have : norm.val ≤ L.val := by rw [hnv, Nat.mod_eq_of_lt (by omega)]; exact hnl
          scalar_tac
        · have : digits.val ≤ D.val := by rw [hdv]; exact hdl
          scalar_tac
    · rw [if_pos (show s1.length ≠ degreeN deg ∨ s2.length ≠ degreeN deg from Or.inr h2)]
      split
      · rename_i hc
        exfalso; rw [bne_iff_ne] at hc; apply hc; apply (UScalar.eq_equiv _ _).2
        rw [Slice.len_val, h1, hn]
      split
      · simp
      · rename_i hc
        exfalso; apply h2; rw [Bool.not_eq_true, bne_eq_false_iff_eq] at hc
        rw [← hn, ← Slice.len_val, hc]
  · rw [if_pos (show s1.length ≠ degreeN deg ∨ s2.length ≠ degreeN deg from Or.inl h1)]
    split
    · simp
    · rename_i hc
      exfalso; apply h1; rw [Bool.not_eq_true, bne_eq_false_iff_eq] at hc
      rw [← hn, ← Slice.len_val, hc]

/-- **`candidate_accepted_triple`**: `gates::candidate_accepted` is `Spec.Output.candidateAccepted`
(lengths checked first, then the loop over `i < n`). -/
theorem candidate_accepted_triple (degree : scalar.Degree) (s1 s2 : Slice Std.I16) :
    gates.candidate_accepted degree s1 s2 ⦃ b =>
      b = candidateAccepted (specDegree degree) (iv s1.val) (iv s2.val) ⦄ := by
  unfold gates.candidate_accepted
  cases degree
  · simp only [bind_ok]
    exact ca_core s1 s2 _ _ _ .n512 rfl rfl rfl (by decide)
  · simp only [bind_ok]
    exact ca_core s1 s2 _ _ _ .n1024 rfl rfl rfl (by decide)

/-! ### Encoding -/

theorem xor_ones32 (w : ℕ) (hw : w < 4294967296) : w ^^^ 4294967295 = 4294967295 - w := by
  have h := BitVec.toNat_xor (BitVec.ofNat 32 w) (BitVec.allOnes 32)
  rw [BitVec.xor_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_allOnes,
    Nat.mod_eq_of_lt hw] at h
  norm_num at h
  exact h.symm

/-! ### `magnitude_sign` -/

/-- `magnitude_sign(value)` returns `(magnitude value, [value < 0])`. -/
theorem magnitude_sign_triple (x : Std.I16) :
    signing.magnitude_sign x ⦃ r => r.1.val = magnitude x.val ∧ r.2.val = (decide (x.val < 0)).toNat ⦄ := by
  unfold signing.magnitude_sign
  simp only [lift]
  obtain ⟨hx1, hx2⟩ := i16_bounds x
  step as ⟨i, hi, _⟩
  have hiv : i.val = if x.val < 0 then -1 else 0 := by
    rw [hi, core.convert.num.FromI32I16.from_val_eq, Int.shiftRight_eq_div_pow]
    split_ifs <;> omega
  try simp only [WP.spec_ok]
  rw [FalconQ64.Math.Output.magnitude_eq x.val hx1 hx2]
  have hsw : (IScalar.hcast UScalarTy.U32 i).val = if x.val < 0 then 4294967295 else 0 := by
    rw [hcastU32_val, hiv]; unfold asUnsigned; split_ifs <;> decide
  have hx32 : (IScalar.hcast UScalarTy.U32 (core.convert.num.FromI32I16.from x)).val =
      if x.val < 0 then (4294967296 + x.val).toNat else x.val.toNat := by
    rw [hcastU32_val, core.convert.num.FromI32I16.from_val_eq]; unfold asUnsigned
    split_ifs <;> omega
  constructor
  · rw [u32_wsub_val, UScalar.val_xor, hsw, hx32]
    unfold wrapSub
    split_ifs with hneg
    · rw [xor_ones32 _ (by omega)]; omega
    · rw [Nat.xor_zero]; omega
  · rw [UScalar.val_and, hsw]
    split_ifs with hneg <;> simp [hneg]

theorem flush_ge (out : List ℕ) (acc bits pos : ℕ) (h : 8 ≤ bits) :
    flush out acc bits pos = flush (out.set pos (acc % 2 ^ 8)) (acc / 2 ^ 8) (bits - 8) (pos + 1) := by
  rw [flush]; rw [if_pos h]

theorem flush_lt (out : List ℕ) (acc bits pos : ℕ) (h : bits < 8) :
    flush out acc bits pos = (out, acc, bits, pos) := by
  rw [flush]; rw [if_neg (by omega)]

/-- The inner loop of `encode`: `while acc_len >= 8 { if j < out.len() { out[j] = acc as u8 } ... }`
is `Spec.Output.flush` (a write past the end of `out` is skipped, as `List.set` does). -/
theorem flush_loop (out : Slice Std.U8) (acc bits : Std.U32) (pos : Std.Usize)
    (T : ℕ) (hT : pos.val * 8 + bits.val ≤ T) (hT2 : T < 2 ^ 20) :
    signing.encode_loop1_loop0 out acc bits pos ⦃ r =>
      (bytesOf r.1.val, r.2.1.val, r.2.2.1.val, r.2.2.2.val) =
        flush (bytesOf out.val) acc.val bits.val pos.val ∧
      r.1.length = out.length ∧ r.2.2.1.val < 8 ∧
      r.2.2.2.val * 8 + r.2.2.1.val = pos.val * 8 + bits.val ⦄ := by
  unfold signing.encode_loop1_loop0
  apply loop.spec_decr_nat (fun p => p.2.2.1.val)
    (fun p => flush (bytesOf p.1.val) p.2.1.val p.2.2.1.val p.2.2.2.val =
        flush (bytesOf out.val) acc.val bits.val pos.val ∧
      p.1.length = out.length ∧ p.2.2.2.val * 8 + p.2.2.1.val = pos.val * 8 + bits.val) _ _
    (out, acc, bits, pos) ?_ ⟨rfl, rfl, rfl⟩
  rintro ⟨o, a, b, p⟩ ⟨hf, hl, hpb⟩
  dsimp only at hf hl hpb ⊢
  unfold signing.encode_loop1_loop0.body
  split
  · rename_i hb8
    have hb8' : 8 ≤ b.val := by scalar_tac
    refine WP.spec_bind (Pₘ := fun o1 : Slice Std.U8 =>
      bytesOf o1.val = (bytesOf o.val).set p.val (a.val % 2 ^ 8) ∧ o1.length = o.length) ?_ ?_
    · split
      · rename_i hpl
        have hpl' : p.val < o.val.length := by
          have : p.val < (Slice.len o).val := hpl
          rwa [Slice.len_val] at this
        simp only [lift]
        step as ⟨s, hs⟩
        refine ⟨?_, ?_⟩
        · rw [hs]
          simp only [bytesOf, Slice.set_val_eq, List.map_set, UScalar.cast_val_eq, UScalarTy.U8_numBits_eq]
        · rw [hs]; simp [Slice.length]
      · rename_i hpl
        have hpl' : o.val.length ≤ p.val := by
          have : ¬ p.val < (Slice.len o).val := hpl
          rw [Slice.len_val] at this; simp only [Slice.length] at this; omega
        try simp only [WP.spec_ok]
        refine ⟨?_, by first | rfl | trivial⟩
        rw [List.set_eq_of_length_le (by simp [bytesOf]; omega)]
    · rintro o1 ⟨ho1, hl1⟩
      step as ⟨p1, hp1⟩
      step as ⟨a1, ha1, _⟩
      step as ⟨b1, hb1⟩
      have ha1' : a1.val = a.val / 2 ^ 8 := by
        rw [ha1]; simp [Nat.shiftRight_eq_div_pow]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hf, flush_ge _ _ _ _ hb8', ← ho1, hp1, ha1', hb1]
      · rw [hl1, hl]
      · rw [hp1, hb1]; omega
      · rw [hb1]; omega
  · rename_i hb8
    have hb8' : b.val < 8 := by scalar_tac
    rw [WP.spec_ok]
    rw [flush_lt _ _ _ _ hb8'] at hf
    exact ⟨hf, hl, hb8', hpb⟩

def sbT (v : ℤ) : ℕ := 9 + magnitude v / 2 ^ 7

def sbL (l : List ℤ) : ℕ := (l.map sbT).sum

theorem sbL_take_succ (l : List ℤ) (i : ℕ) (h : i < l.length) :
    sbL (l.take (i + 1)) = sbL (l.take i) + sbT (l[i]'h) := by
  unfold sbL
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem h]; simp

theorem sbL_take_le (l : List ℤ) (i : ℕ) : sbL (l.take i) ≤ sbL l := by
  unfold sbL
  have := List.sum_take_add_sum_drop (l.map sbT) i
  rw [← List.map_take] at this; omega

theorem sbL_le (l : List ℤ) (h : ∀ v ∈ l, magnitude v ≤ 840) : sbL l ≤ 15 * l.length := by
  induction l with
  | nil => simp [sbL]
  | cons x l ih =>
    have hx : sbT x ≤ 15 := by have := h x (by simp); unfold sbT; omega
    have := ih (fun v hv => h v (by simp [hv]))
    simp only [sbL, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    omega

/-- The in-range check of `encode`: every magnitude is at most `B_INF = 840`. -/
theorem ir_loop (values : Slice Std.I16) (it : core.slice.iter.Iter Std.I16) (cap : Bool)
    (hs : it.slice = values) (hi : it.i ≤ values.length)
    (hv : cap = ((iv values.val).take it.i).all (fun v => decide (magnitude v ≤ coefficientCap))) :
    signing.encode_loop0 it cap ⦃ r =>
      r = (iv values.val).all (fun v => decide (magnitude v ≤ coefficientCap)) ⦄ := by
  unfold signing.encode_loop0
  apply loop.spec_decr_nat (fun p => values.length + 1 - p.1.i)
    (fun p => p.1.slice = values ∧ p.1.i ≤ values.length ∧
      p.2 = ((iv values.val).take p.1.i).all (fun v => decide (magnitude v ≤ coefficientCap))) _ _
    (it, cap) ?_ ⟨hs, hi, hv⟩
  rintro ⟨it, cap⟩ ⟨hs, hi, hv⟩
  dsimp only at hs hi hv ⊢
  have hivl : (iv values.val).length = values.length := by simp [iv, Slice.length]
  unfold signing.encode_loop0.body core.slice.iter.IteratorSliceIter.next
  dsimp only
  by_cases hlt : it.i < values.length
  · have hc : it.i < ↑it.slice.len := by rw [hs, Slice.len_val]; exact hlt
    simp only [hc, _root_.dite_true, bind_ok]
    have hcv : (it.slice[it.i]'hc).val = (iv values.val)[it.i]'(by omega) := by
      have e : (it.slice[it.i]'hc) = it.slice.val[it.i]'(by rw [hs]; simp only [Slice.length] at hlt; omega) := rfl
      rw [e]; simp only [iv, List.getElem_map]; subst hs; rfl
    generalize it.slice[it.i]'hc = x at hcv
    step with magnitude_sign_triple as ⟨w, sg, hw, hsg⟩
    try simp only [WP.spec_ok]
    refine ⟨hs, show it.i + 1 ≤ values.length by omega, ?_,
      show values.length + 1 - (it.i + 1) < values.length + 1 - it.i by omega⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.all_append,
      ← hv, List.all_cons, List.all_nil, Bool.and_true, ← hcv, ← hw]
    congr 1
    simp only [coefficientCap, decide_eq_decide, signing.B_INF]
    constructor <;> intro h <;> scalar_tac
  · have hc : ¬ it.i < ↑it.slice.len := by rw [hs, Slice.len_val]; exact hlt
    simp only [hc, _root_.dite_false, bind_ok]
    change WP.spec (ok (ControlFlow.done cap)) _
    rw [WP.spec_ok]
    have h10 : it.i = values.length := by omega
    rw [h10, ← hivl, List.take_length] at hv
    exact hv

/-- The encoding loop of `encode` (in-range coefficients): `Spec.Output.encodeStep` per
coefficient. -/
theorem enc_loop (values : Slice Std.I16) (out0 : Slice Std.U8) (hlen : values.length ≤ 1024)
    (hcap : ∀ v ∈ iv values.val, magnitude v ≤ 840)
    (it : core.slice.iter.Iter Std.I16) (out : Slice Std.U8) (acc bits : Std.U32) (pos : Std.Usize)
    (hs : it.slice = values) (hi : it.i ≤ values.length)
    (hv : (bytesOf out.val, acc.val, bits.val, pos.val) =
      ((iv values.val).take it.i).foldl encodeStep (bytesOf out0.val, 0, 0, 0))
    (hl : out.length = out0.length) (hb : bits.val < 8)
    (hpb : pos.val * 8 + bits.val = sbL ((iv values.val).take it.i)) :
    signing.encode_loop1 it out acc bits pos ⦃ r =>
      (bytesOf r.1.val, r.2.1.val, r.2.2.1.val, r.2.2.2.val) =
        (iv values.val).foldl encodeStep (bytesOf out0.val, 0, 0, 0) ∧
      r.1.length = out0.length ∧ r.2.2.1.val < 8 ∧
      r.2.2.2.val * 8 + r.2.2.1.val = sbL (iv values.val) ⦄ := by
  have hsbL : sbL (iv values.val) ≤ 15 * 1024 := by
    have := sbL_le _ hcap; have h2 : (iv values.val).length = values.length := by simp [iv, Slice.length]
    omega
  unfold signing.encode_loop1
  apply loop.spec_decr_nat (fun p => values.length + 1 - p.1.i)
    (fun p => p.1.slice = values ∧ p.1.i ≤ values.length ∧
      (bytesOf p.2.1.val, p.2.2.1.val, p.2.2.2.1.val, p.2.2.2.2.val) =
        ((iv values.val).take p.1.i).foldl encodeStep (bytesOf out0.val, 0, 0, 0) ∧
      p.2.1.length = out0.length ∧ p.2.2.2.1.val < 8 ∧
      p.2.2.2.2.val * 8 + p.2.2.2.1.val = sbL ((iv values.val).take p.1.i)) _ _
    (it, out, acc, bits, pos) ?_ ⟨hs, hi, hv, hl, hb, hpb⟩
  rintro ⟨it, out, acc, bits, pos⟩ ⟨hs, hi, hv, hl, hb, hpb⟩
  dsimp only at hs hi hv hl hb hpb ⊢
  have hivl : (iv values.val).length = values.length := by simp [iv, Slice.length]
  unfold signing.encode_loop1.body core.slice.iter.IteratorSliceIter.next
  dsimp only
  by_cases hlt : it.i < values.length
  · have hc : it.i < ↑it.slice.len := by rw [hs, Slice.len_val]; exact hlt
    simp only [hc, _root_.dite_true, bind_ok]
    have hcv : (it.slice[it.i]'hc).val = (iv values.val)[it.i]'(by omega) := by
      have e : (it.slice[it.i]'hc) = it.slice.val[it.i]'(by rw [hs]; simp only [Slice.length] at hlt; omega) := rfl
      rw [e]; simp only [iv, List.getElem_map]; subst hs; rfl
    generalize it.slice[it.i]'hc = x at hcv
    have hxcap : magnitude x.val ≤ 840 := by
      rw [hcv]; exact hcap _ (List.getElem_mem _)
    step with magnitude_sign_triple as ⟨w, sg, hw, hsg⟩
    simp only [lift]
    have hsg1 : sg.val ≤ 1 := by rw [hsg]; cases decide (x.val < 0) <;> simp
    step as ⟨i1, hi1, _⟩
    step as ⟨i3, hi3, _⟩
    step as ⟨bits1, hbits1⟩
    step as ⟨wh, hwh, _⟩
    have hwh' : wh.val = magnitude x.val / 2 ^ 7 := by
      rw [hwh, hw]; simp [Nat.shiftRight_eq_div_pow]
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5, _⟩
    step as ⟨i6, hi6⟩
    step as ⟨bits2, hbits2⟩
    have hsb : pos.val * 8 + bits2.val = sbL ((iv values.val).take (it.i + 1)) := by
      rw [sbL_take_succ _ _ (by omega), ← hpb, hbits2, hi6, hbits1, hwh', ← hcv]
      unfold sbT; omega
    apply WP.spec_bind (flush_loop out _ bits2 pos _ (le_of_eq hsb)
      (by have := sbL_take_le (iv values.val) (it.i + 1); omega))
    rintro ⟨out1, acc3, bits3, pos1⟩ ⟨hF, hFl, hFb, hFpb⟩
    have hF' : (bytesOf out1.val, acc3.val, bits3.val, pos1.val) =
        flush (bytesOf out.val) (acc ||| i3 ||| i5).val bits2.val pos.val := hF
    have hacc : (acc ||| i3 ||| i5).val = acc.val ||| ((((decide (x.val < 0)).toNat |||
        ((magnitude x.val &&& 127) <<< 1) % 2 ^ 32) <<< bits.val) % 2 ^ 32) |||
        ((1 <<< (bits.val + 8 + magnitude x.val / 2 ^ 7)) % 2 ^ 32) := by
      rw [UScalar.val_or, UScalar.val_or, hi3, hi5, hi4, hbits1, hwh', UScalar.val_or, hi1,
        UScalar.val_and, hw, hsg]
      simp [U32.size, U32.numBits]
    have hbv : bits2.val = bits.val + 8 + (1 + magnitude x.val / 2 ^ 7) := by
      rw [hbits2, hi6, hbits1, hwh']; omega
    show WP.spec (ok (ControlFlow.cont ((⟨it.slice, it.i + 1⟩ : core.slice.iter.Iter Std.I16), out1, acc3, bits3, pos1))) _
    rw [WP.spec_ok]
    refine ⟨hs, show it.i + 1 ≤ values.length by omega, ?_, by rw [hFl, hl], hFb, ?_,
      show values.length + 1 - (it.i + 1) < values.length + 1 - it.i by omega⟩
    · show (bytesOf out1.val, acc3.val, bits3.val, pos1.val) = _
      rw [foldl_take_succ _ _ _ _ (by omega), ← hv, hF', ← hcv]
      unfold encodeStep
      rw [hacc, hbv]
    · show pos1.val * 8 + bits3.val = _
      rw [hFpb, hsb]
  · have hc : ¬ it.i < ↑it.slice.len := by rw [hs, Slice.len_val]; exact hlt
    simp only [hc, _root_.dite_false, bind_ok]
    change WP.spec (ok (ControlFlow.done (out, acc, bits, pos))) _
    rw [WP.spec_ok]
    have h10 : it.i = values.length := by omega
    rw [h10, ← hivl, List.take_length] at hv hpb
    exact ⟨hv, hl, hb, hpb⟩

/-- The zero padding of `encode`: `while j < out.len() { out[j] = 0; j += 1 }`. -/
theorem pad_loop (out : Slice Std.U8) (j : Std.Usize) (hj : j.val ≤ out.length) :
    signing.encode_loop2 out j ⦃ r =>
      bytesOf r.val = (bytesOf out.val).take j.val ++ List.replicate (out.length - j.val) 0 ⦄ := by
  unfold signing.encode_loop2
  apply loop.spec_decr_nat (fun p => out.length + 1 - p.2.val)
    (fun p => j.val ≤ p.2.val ∧ p.2.val ≤ out.length ∧ p.1.length = out.length ∧
      bytesOf p.1.val = (bytesOf out.val).take j.val ++ List.replicate (p.2.val - j.val) 0 ++
        (bytesOf out.val).drop p.2.val) _ _ (out, j) ?_ ⟨le_rfl, hj, rfl, by simp⟩
  rintro ⟨o, k⟩ ⟨hjk, hk, hl, hv⟩
  dsimp only at hjk hk hl hv ⊢
  unfold signing.encode_loop2.body
  dsimp only
  split
  · rename_i hlt
    have hlt' : k.val < out.length := by
      have : k.val < (Slice.len o).val := hlt
      rw [Slice.len_val] at this; omega
    step as ⟨s, hs⟩
    step as ⟨k1, hk1⟩
    refine ⟨by omega, by omega, by rw [hs]; simpa [Slice.length] using hl, ?_, by omega⟩
    rw [hs, hk1]
    simp only [bytesOf, Slice.set_val_eq, List.map_set] at hv ⊢
    rw [hv]
    have hk' : k.val < out.val.length := hlt'
    have hA : (List.take j.val (out.val.map (fun x : Std.U8 => x.val)) ++
        List.replicate (k.val - j.val) 0).length =
        k.val := by simp; omega
    rw [List.set_append_right _ _ (by rw [hA]), hA, Nat.sub_self,
      List.drop_eq_getElem_cons (by simp; omega), List.set_cons_zero,
      show k.val + 1 - j.val = (k.val - j.val) + 1 by omega, List.replicate_succ']
    simp only [List.append_assoc, List.singleton_append]
    rfl
  · rename_i hge
    have hge' : out.length ≤ k.val := by
      have : ¬ k.val < (Slice.len o).val := hge
      rw [Slice.len_val] at this; omega
    try simp only [WP.spec_ok]
    have hk' : k.val = out.length := by omega
    rw [hv, hk', List.drop_of_length_le (by simp [bytesOf, Slice.length]), List.append_nil]

/-- **`encode_triple`**: `encode(values, out)` returns `Some(())` with the bytes of
`Spec.Output.encodeOpt` when the latter is `some`, and `None` otherwise. -/
theorem encode_triple (values : Slice Std.I16) (out : Slice Std.U8) (hlen : values.length ≤ 1024) :
    signing.encode values out ⦃ r => r.2.length = out.length ∧
      match encodeOpt (iv values.val) (bytesOf out.val) with
      | none => r.1 = none
      | some bytes => r.1 = some () ∧ bytesOf r.2.val = bytes ⦄ := by
  have hbl : (bytesOf out.val).length = out.length := by simp [bytesOf, Slice.length]
  unfold signing.encode
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  apply WP.spec_bind (ir_loop values _ true rfl (by simp) (by simp))
  intro cap hcapv
  unfold encodeOpt
  rw [← hcapv]
  split
  · rename_i hcap
    have hcapl : ∀ v ∈ iv values.val, magnitude v ≤ 840 := by
      intro v hv; have := List.all_eq_true.1 (hcapv ▸ hcap) v hv
      exact of_decide_eq_true this
    try simp only [bind_ok]
    apply WP.spec_bind (enc_loop values out hlen hcapl _ out 0#u32 0#u32 0#usize rfl (by simp)
      (by simp) rfl (by simp) (by simp [sbL]))
    rintro ⟨out1, acc, bits, pos⟩ ⟨hv, hl, hb, hpb⟩
    have hv' : (bytesOf out1.val, acc.val, bits.val, pos.val) =
        (iv values.val).foldl encodeStep (bytesOf out.val, 0, 0, 0) := hv
    have hl' : out1.length = out.length := hl
    have hpb' : pos.val * 8 + bits.val = sbL (iv values.val) := hpb
    have hsbL : sbL (iv values.val) ≤ 15 * 1024 := by
      have := sbL_le _ hcapl; have h2 : (iv values.val).length = values.length := by simp [iv, Slice.length]
      omega
    -- the final partial byte
    refine WP.spec_bind (Pₘ := fun x : Slice Std.U8 × Std.Usize =>
      bytesOf x.1.val = encode (iv values.val) (bytesOf out.val) ∧ x.1.length = out.length ∧
      x.2.val = encodeLen (iv values.val) (bytesOf out.val)) ?_ ?_
    · unfold encode encodeLen
      dsimp only
      rw [← hv']
      dsimp only
      split
      · rename_i hbz
        have hbz' : bits.val ≠ 0 := by
          have : (0#u32 : Std.U32).val < bits.val := hbz
          simp at this; omega
        simp only [hbz', ne_eq, not_false_eq_true, ite_true]
        refine WP.spec_bind (Pₘ := fun o1 : Slice Std.U8 =>
          bytesOf o1.val = (bytesOf out1.val).set pos.val (acc.val % 2 ^ 8) ∧ o1.length = out1.length) ?_ ?_
        · split
          · rename_i hpl
            have hpl' : pos.val < out1.val.length := by
              have : pos.val < (Slice.len out1).val := hpl
              rwa [Slice.len_val] at this
            simp only [lift]
            step as ⟨s, hs⟩
            refine ⟨?_, ?_⟩
            · rw [hs]
              simp only [bytesOf, Slice.set_val_eq, List.map_set, UScalar.cast_val_eq, UScalarTy.U8_numBits_eq]
            · rw [hs]; simp [Slice.length]
          · rename_i hpl
            have hpl' : out1.val.length ≤ pos.val := by
              have : ¬ pos.val < (Slice.len out1).val := hpl
              rw [Slice.len_val] at this; simp only [Slice.length] at this; omega
            try simp only [WP.spec_ok]
            refine ⟨?_, by first | rfl | trivial⟩
            rw [List.set_eq_of_length_le (by simp [bytesOf]; omega)]
        · rintro o1 ⟨ho1, hlo1⟩
          step as ⟨j2, hj2⟩
          try simp only [WP.spec_ok]
          exact ⟨ho1, by rw [hlo1, hl'], hj2⟩
      · rename_i hbz
        have hbz' : bits.val = 0 := by
          have : ¬ (0#u32 : Std.U32).val < bits.val := hbz
          simp at this; omega
        simp only [hbz', ne_eq, not_true_eq_false, ite_false, WP.spec_ok]
        exact ⟨by first | rfl | trivial, by first | exact hl' | trivial, by first | rfl | trivial⟩
    · rintro ⟨out2, j1⟩ ⟨he, hl2, hj1⟩
      dsimp only at he hl2 hj1 ⊢
      have hlen2 : (Slice.len out2).val = out.length := by rw [Slice.len_val, hl2]
      by_cases hgt' : out.length < encodeLen (iv values.val) (bytesOf out.val)
      · rw [if_pos (show (bytesOf out.val).length < encodeLen (iv values.val) (bytesOf out.val) by
          rw [hbl]; exact hgt')]
        have hc : j1 > Slice.len out2 := by scalar_tac
        show WP.spec (if j1 > Slice.len out2 then ok (none, out2) else _) _
        rw [if_pos hc, WP.spec_ok]
        exact ⟨hl2, rfl⟩
      · rw [if_neg (show ¬ (bytesOf out.val).length < encodeLen (iv values.val) (bytesOf out.val) by
          rw [hbl]; exact hgt')]
        have hc : ¬ j1 > Slice.len out2 := by scalar_tac
        show WP.spec (if j1 > Slice.len out2 then ok (none, out2) else
          (signing.encode_loop2 out2 j1 >>= fun out3 => ok (some (), out3))) _
        rw [if_neg hc]
        apply WP.spec_bind (pad_loop out2 j1 (by rw [hl2, hj1]; omega))
        intro r hr
        simp only [WP.spec_ok]
        refine ⟨?_, by first | rfl | trivial, ?_⟩
        · have hrl := congrArg List.length hr
          have hj1' : j1.val ≤ out2.length := by scalar_tac
          have hl2' : out2.length = out.length := hl2
          simp only [bytesOf, List.length_map, List.length_append, List.length_take,
            List.length_replicate] at hrl
          simp only [Slice.length] at hl2' hj1' hrl ⊢
          omega
        rw [hr, he, hl2, hj1, hbl]
  · rename_i hcap
    have hcf : cap = false := by simpa using hcap
    subst hcf
    simp

theorem mq_its_body (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16)
    (hend : it.end.val ≤ d.length) :
    mq.int_to_signed_loop.body it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val (toSignedWord modQ ((iv d.val).getD it.start.val 0)) ⦄ := by
  unfold mq.int_to_signed_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    step as ⟨i1, hi1⟩
    step with mq_word_val as ⟨x, hx⟩
    step as ⟨i2, hi2⟩
    · simp [mqQ]
    step as ⟨i3, hi3, _⟩
    step as ⟨i5, hi5, _⟩
    step as ⟨s, hs⟩
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, iv_getD d _ (by omega), ← hi1, store_val]
    congr 1
    unfold toSignedWord
    simp only [u32_wsub_val, UScalar.val_and, hi5, hi3, hi2, Nat.shiftRight_eq_div_pow, mqQ, hx]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq_sub_body (b : Slice Std.I16) (hb : ∀ k < b.length, 0 ≤ (iv b.val).getD k 0 ∧ (iv b.val).getD k 0 ≤ 12289)
    (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16) (hend : it.end.val ≤ d.length)
    (hbl : it.start.val < it.end.val → it.start.val < b.length)
    (hP : it.start.val < it.end.val → 0 ≤ (iv d.val).getD it.start.val 0 ∧ (iv d.val).getD it.start.val 0 ≤ 12289) :
    mq.sub_poly_loop.body b it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val
            (store (mSub modQ (sigWord ((iv d.val).getD it.start.val 0)) (sigWord ((iv b.val).getD it.start.val 0)))) ⦄ := by
  unfold mq.sub_poly_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    have hib : it.start.val < b.val.length := by have := hbl hlt; simp only [Slice.length] at this; omega
    obtain ⟨a0, a1⟩ := hP hlt
    obtain ⟨b0, b1⟩ := hb it.start.val (by omega)
    rw [iv_getD d _ (by omega)] at a0 a1
    rw [iv_getD b _ (by omega)] at b0 b1
    step as ⟨i1, hi1⟩
    step with mq_word_val as ⟨x, hx⟩
    step as ⟨i3, hi3⟩
    step with mq_word_val as ⟨y, hy⟩
    have ha := sw_nonnegq i1.val (by rw [hi1]; exact a0) (by rw [hi1]; exact a1)
    have hb' := sw_nonnegq i3.val (by rw [hi3]; exact b0) (by rw [hi3]; exact b1)
    step with mq_sub_val as ⟨i5, hi5⟩
    step as ⟨s, hs⟩
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, iv_getD d _ (by omega), iv_getD b _ (by omega), ← hi1, ← hi3,
      store_val, hi5, hx, hy]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq_mul_body (b : Slice Std.I16) (hb : ∀ k < b.length, 0 ≤ (iv b.val).getD k 0 ∧ (iv b.val).getD k 0 ≤ 12289)
    (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16) (hend : it.end.val ≤ d.length)
    (hbl : it.start.val < it.end.val → it.start.val < b.length)
    (hP : it.start.val < it.end.val → 0 ≤ (iv d.val).getD it.start.val 0 ∧ (iv d.val).getD it.start.val 0 ≤ 12289) :
    mq.mul_ntt_loop.body b it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val
            (store (mmul modQ (mmul modQ (sigWord ((iv d.val).getD it.start.val 0))
              (sigWord ((iv b.val).getD it.start.val 0))) modQ.R2)) ⦄ := by
  unfold mq.mul_ntt_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    have hib : it.start.val < b.val.length := by have := hbl hlt; simp only [Slice.length] at this; omega
    obtain ⟨a0, a1⟩ := hP hlt
    obtain ⟨b0, b1⟩ := hb it.start.val (by omega)
    rw [iv_getD d _ (by omega)] at a0 a1
    rw [iv_getD b _ (by omega)] at b0 b1
    step as ⟨i1, hi1⟩
    step with mq_word_val as ⟨x, hx⟩
    step as ⟨i3, hi3⟩
    step with mq_word_val as ⟨y, hy⟩
    have ha := sw_nonnegq i1.val (by rw [hi1]; exact a0) (by rw [hi1]; exact a1)
    have hb' := sw_nonnegq i3.val (by rw [hi3]; exact b0) (by rw [hi3]; exact b1)
    step with mq_mmul_val as ⟨i5, hi5⟩
    have hi5le : i5.val ≤ 12289 := by rw [hi5]; exact mred_le modQ (by norm_num) (by norm_num) _
    have hR2 : (mq.R2 : Std.U32).val = 5664 := by simp [mq.R2]
    step with mq_mmul_val as ⟨i6, hi6⟩
    step as ⟨s, hs⟩
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, iv_getD d _ (by omega), iv_getD b _ (by omega), ← hi1, ← hi3,
      store_val, hi6, hi5, hx, hy, hR2]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq_its_spec' (d : Slice Std.I16) :
    ∃ r, mq.int_to_signed d = ok r ∧ iv r.val = intToSigned modQ (iv d.val) := by
  have h := map_loop_full (fun it d => mq.int_to_signed_loop.body it d) (fun _ x => toSignedWord modQ x)
    (fun _ _ => True) (fun it d h _ => mq_its_body it d h) d (fun _ _ => trivial)
  unfold mq.int_to_signed mq.int_to_signed_loop
  obtain ⟨r, hr, hl, hv⟩ := FalconQ64.Refine.exists_ok_of_spec h
  refine ⟨r, hr, ?_⟩
  rw [hv, show d.length = (iv d.val).length by rw [iv_length], range_map_getD]; rfl

theorem mq_sub_spec' (a b : Slice Std.I16) (hl : a.length = b.length)
    (ha : ∀ x ∈ iv a.val, 0 ≤ x ∧ x ≤ 12289) (hb : ∀ x ∈ iv b.val, 0 ≤ x ∧ x ≤ 12289) :
    ∃ r, mq.sub_poly a b = ok r ∧ iv r.val = subPoly modQ (iv a.val) (iv b.val) := by
  have h := map_loop_full (fun it d => mq.sub_poly_loop.body b it d)
    (fun k x => store (mSub modQ (sigWord x) (sigWord ((iv b.val).getD k 0))))
    (fun k x => (0 ≤ x ∧ x ≤ 12289) ∧ k < b.length)
    (fun it d h hP => mq_sub_body b (fun k hk => words_getD 12289 _ hb k (by rw [iv_length]; exact hk))
      it d h (fun hlt => (hP hlt).2) (fun hlt => (hP hlt).1)) a
    (fun k hk => ⟨words_getD 12289 _ ha k (by rw [iv_length]; exact hk), by omega⟩)
  unfold mq.sub_poly mq.sub_poly_loop
  obtain ⟨r, hr, _, hv⟩ := FalconQ64.Refine.exists_ok_of_spec h
  refine ⟨r, hr, ?_⟩
  rw [hv, zip_spec_aux a b hl (fun x y => store (mSub modQ (sigWord x) (sigWord y)))]; rfl

theorem mq_mul_spec' (a b : Slice Std.I16) (hl : a.length = b.length)
    (ha : ∀ x ∈ iv a.val, 0 ≤ x ∧ x ≤ 12289) (hb : ∀ x ∈ iv b.val, 0 ≤ x ∧ x ≤ 12289) :
    ∃ r, mq.mul_ntt a b = ok r ∧ iv r.val = mulNtt modQ (iv a.val) (iv b.val) := by
  have h := map_loop_full (fun it d => mq.mul_ntt_loop.body b it d)
    (fun k x => store (mmul modQ (mmul modQ (sigWord x) (sigWord ((iv b.val).getD k 0))) modQ.R2))
    (fun k x => (0 ≤ x ∧ x ≤ 12289) ∧ k < b.length)
    (fun it d h hP => mq_mul_body b (fun k hk => words_getD 12289 _ hb k (by rw [iv_length]; exact hk))
      it d h (fun hlt => (hP hlt).2) (fun hlt => (hP hlt).1)) a
    (fun k hk => ⟨words_getD 12289 _ ha k (by rw [iv_length]; exact hk), by omega⟩)
  unfold mq.mul_ntt mq.mul_ntt_loop
  obtain ⟨r, hr, _, hv⟩ := FalconQ64.Refine.exists_ok_of_spec h
  refine ⟨r, hr, ?_⟩
  rw [hv, zip_spec_aux a b hl (fun x y => store (mmul modQ (mmul modQ (sigWord x) (sigWord y)) modQ.R2))]; rfl

theorem mq_sti_body_val (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16)
    (hend : it.end.val ≤ d.length) :
    mq.signed_to_int_loop.body it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val (toRes modQ ((iv d.val).getD it.start.val 0)) ⦄ := by
  unfold mq.signed_to_int_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    step as ⟨i1, hi1⟩
    step as ⟨i4, hi4, _⟩
    step as ⟨s, hs⟩
    try simp only [WP.spec_ok]
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, iv_getD d _ (by omega), ← hi1, store_val]
    congr 1
    unfold toRes
    simp only [u32_wsub_val, u32_wadd_val, UScalar.val_and, hi4, Nat.shiftRight_eq_div_pow,
      mqQ, hcastU32_val, core.convert.num.FromI32I16.from_val_eq]
    rfl
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq_sti_spec' (d : Slice Std.I16) :
    ∃ r, mq.signed_to_int d = ok r ∧ iv r.val = signedToInt modQ (iv d.val) ∧ r.length = d.length := by
  have h := map_loop_full (fun it d => mq.signed_to_int_loop.body it d) (fun _ x => toRes modQ x)
    (fun _ _ => True) (fun it d h _ => mq_sti_body_val it d h) d (fun _ _ => trivial)
  unfold mq.signed_to_int mq.signed_to_int_loop
  obtain ⟨r, hr, hl, hv⟩ := FalconQ64.Refine.exists_ok_of_spec h
  refine ⟨r, hr, ?_, hl⟩
  rw [hv, show d.length = (iv d.val).length by rw [iv_length], range_map_getD]; rfl

/-! ### Word ranges of the vector operations -/

def Wd (Q : ℕ) (l : List ℤ) : Prop := ∀ x ∈ l, 0 ≤ x ∧ x ≤ (Q : ℤ)

theorem Wd_iff_AllQ (Q : ℕ) (l : List Std.I16) : Wd Q (iv l) ↔ FalconQ64.Refine.StorageAux.AllQ Q l := by
  unfold Wd FalconQ64.Refine.StorageAux.AllQ iv
  simp

theorem post_of_ok {α : Type} {m : Result α} {P : α → Prop} {x : α} (h : m ⦃ r => P r ⦄) (e : m = ok x) :
    P x := by
  rw [e, WP.spec_ok] at h; exact h

theorem zipWith_mem {f : ℤ → ℤ → ℤ} : ∀ {a b : List ℤ} {x : ℤ}, x ∈ List.zipWith f a b → ∃ u v, x = f u v
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | u :: a, v :: b, x, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨u, v, h⟩
    · exact zipWith_mem h

theorem mAdd_le (M : Modulus) (x y : ℕ) : mAdd M x y ≤ M.Q := by unfold mAdd; simp
theorem mSub_le (M : Modulus) (x y : ℕ) : mSub M x y ≤ M.Q := by unfold mSub; simp
theorem mmul_le (M : Modulus) (hQ1 : 1 ≤ M.Q) (hQ : M.Q < 2 ^ 16) (x y : ℕ) : mmul M x y ≤ M.Q := by
  unfold mmul; exact mred_le M hQ1 hQ _
theorem mHalf_le (M : Modulus) (x : ℕ) (hx : x ≤ M.Q) : mHalf M x ≤ M.Q := by
  have h2 : M.Q &&& wrapSub 32 0 (x &&& 1) ≤ M.Q := Nat.and_le_left
  unfold mHalf; omega

section
variable (M : Modulus) (hQ1 : 1 ≤ M.Q) (hQ : M.Q < 2 ^ 15)
include hQ1 hQ

theorem Wd_subPoly (a b : List ℤ) : Wd M.Q (subPoly M a b) := by
  intro x hx; obtain ⟨u, v, rfl⟩ := zipWith_mem hx; exact store_mQ M hQ _ (mSub_le _ _ _)

theorem Wd_addPoly (a b : List ℤ) : Wd M.Q (addPoly M a b) := by
  intro x hx; obtain ⟨u, v, rfl⟩ := zipWith_mem hx; exact store_mQ M hQ _ (mAdd_le _ _ _)

theorem Wd_mulNtt (a b : List ℤ) : Wd M.Q (mulNtt M a b) := by
  intro x hx; obtain ⟨u, v, rfl⟩ := zipWith_mem hx
  exact store_mQ M hQ _ (mmul_le M hQ1 (by omega) _ _)

theorem Wd_mulconst (a : List ℤ) (m : ℕ) : Wd M.Q (mulconst M a m) := by
  intro x hx
  unfold mulconst at hx; simp only [List.mem_map] at hx
  obtain ⟨u, -, rfl⟩ := hx
  exact store_mQ M hQ _ (mmul_le M hQ1 (by omega) _ _)

theorem Wd_fwdStage (m t : ℕ) (d : List ℤ) : Wd M.Q (fwdStage M m t d) := by
  intro x hx
  unfold fwdStage at hx
  simp only [List.mem_flatMap] at hx
  obtain ⟨i, -, hx⟩ := hx
  unfold fwdBlock at hx
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨u, v, rfl⟩ := zipWith_mem h; exact store_mQ M hQ _ (mAdd_le _ _ _)
  · obtain ⟨u, v, rfl⟩ := zipWith_mem h; exact store_mQ M hQ _ (mSub_le _ _ _)

theorem Wd_invStage (m t : ℕ) (d : List ℤ) : Wd M.Q (invStage M m t d) := by
  intro x hx
  unfold invStage at hx
  simp only [List.mem_flatMap] at hx
  obtain ⟨i, -, hx⟩ := hx
  unfold invBlock at hx
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨u, v, rfl⟩ := zipWith_mem h; exact store_mQ M hQ _ (mHalf_le _ _ (mAdd_le _ _ _))
  · obtain ⟨u, v, rfl⟩ := zipWith_mem h; exact store_mQ M hQ _ (mmul_le M hQ1 (by omega) _ _)

theorem Wd_fwdLoop : ∀ (fuel m t : ℕ) (d : List ℤ), Wd M.Q d → Wd M.Q (fwdLoop M fuel m t d)
  | 0, _, _, d, h => by unfold fwdLoop; exact h
  | fuel + 1, m, t, d, h => by
    unfold fwdLoop
    split
    · exact Wd_fwdLoop fuel _ _ _ (Wd_fwdStage M hQ1 hQ _ _ _)
    · exact h

theorem Wd_invLoop : ∀ (fuel m t : ℕ) (d : List ℤ), Wd M.Q d → Wd M.Q (invLoop M fuel m t d)
  | 0, _, _, d, h => by unfold invLoop; exact h
  | fuel + 1, m, t, d, h => by
    unfold invLoop
    split
    · exact Wd_invLoop fuel _ _ _ (Wd_invStage M hQ1 hQ _ _ _)
    · exact h

theorem Wd_intToNtt (d : List ℤ) (h : Wd M.Q d) : Wd M.Q (intToNtt M d) :=
  Wd_fwdLoop M hQ1 hQ _ _ _ _ h

theorem Wd_nttToInt (d : List ℤ) (h : Wd M.Q d) : Wd M.Q (nttToInt M d) :=
  Wd_invLoop M hQ1 hQ _ _ _ _ h

end

/-- On entries with `|x| < 18433` (the non-exceptional sampled coordinates) the words of
`mq2::signed_to_int` lie in `[1, 18433]`, so the following `sub_poly` has no checked-arithmetic
failure. -/
theorem Wd_signedToIntP (l : List ℤ) (h : ∀ x ∈ l, |x| < 18433) : Wd 18433 (signedToIntP l) := by
  intro x hx
  unfold signedToIntP at hx; simp only [List.mem_map] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨h1, h2, -⟩ := toRes_canonical_aux modP (Or.inr rfl) u (h u hu)
  exact ⟨by omega, by simpa [modP] using h2⟩

theorem I16_iv (l : List Std.I16) : FalconQ64.Math.Output.I16 (iv l) := by
  intro x hx
  simp only [iv, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact i16_bounds y

theorem toSignedWord_small (x : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ 18433) :
    -9216 ≤ toSignedWord modP x ∧ toSignedWord modP x ≤ 9216 := by
  rcases (show x = 0 ∨ 1 ≤ x by omega) with rfl | hx
  · have : toSignedWord modP 0 = 0 := by decide
    rw [this]; omega
  · rw [toSignedWord_eq modP (by norm_num [modP]) (by norm_num [modP]) x hx h1]
    simp only [modP]
    split_ifs <;> omega

theorem small_intToSigned (l : List ℤ) (h : Wd 18433 l) :
    ∀ x ∈ intToSigned modP l, -9216 ≤ x ∧ x ≤ 9216 := by
  intro x hx
  unfold intToSigned at hx; simp only [List.mem_map] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  exact toSignedWord_small u (h u hu).1 (h u hu).2

theorem Wd_signedToInt_q (l : List ℤ) (h : ∀ x ∈ l, -9216 ≤ x ∧ x ≤ 9216) : Wd 12289 (signedToInt modQ l) := by
  intro x hx
  unfold signedToInt at hx; simp only [List.mem_map] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  have hq : ((modQ.Q : ℕ) : ℤ) = 12289 := rfl
  have hu' := h u hu
  obtain ⟨h1, h2, -⟩ := toRes_canonical_aux modQ (Or.inl rfl) u
    (by rw [abs_lt, hq]; constructor <;> omega)
  rw [hq] at h2
  exact ⟨by omega, h2⟩

theorem len_iv (s : Slice Std.I16) : s.length = (iv s.val).length := by rw [iv_length]

/-! ### The public-value loop of `reconstruct_candidate` -/

theorem set_prefix (A B : List ℤ) (x : ℤ) (hB : 0 < B.length) :
    (A ++ B).set A.length x = A ++ [x] ++ B.drop 1 := by
  rw [List.set_append_right _ _ (by omega), Nat.sub_self]
  cases B with
  | nil => simp at hB
  | cons b B => simp

theorem hcastI16_val (w : Std.U16) : (UScalar.hcast .I16 w).val = store w.val := by
  rw [UScalar.hcast_val_eq]
  simp only [UScalarTy.U16_numBits_eq, IScalarTy.I16_numBits_eq]
  unfold store asSigned
  rw [Int.bmod_def]
  have := u16_lt w
  split_ifs <;> push_cast at * <;> omega

theorem set_prefix' (A B : List ℤ) (k : ℕ) (x : ℤ) (hA : A.length = k) (hB : 0 < B.length) :
    (A ++ B).set k x = A ++ [x] ++ B.drop 1 := by
  subst hA; exact set_prefix A B x hB

theorem ivL_set (l : List Std.I16) (k : ℕ) (x : Std.I16) : iv (l.set k x) = (iv l).set k x.val := by
  simp [iv, List.map_set]

abbrev RIt := core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact Std.U8)

theorem recon_loop (cs0 : List (Slice Std.U8)) (rem : Slice Std.U8) (ws : List ℕ)
    (hcs : cs0.map (fun c => bytesOf c.val) = ws.map Storage.hCell) (hws : ∀ w ∈ ws, w < 2 ^ 16)
    (t0 : Slice Std.I16) (hn : t0.length = ws.length) :
    signing.reconstruct_candidate_loop ⟨⟨cs0, rem⟩, 0#usize⟩ t0 ⦃ t =>
      iv t.val = ws.map store ∧ t.length = ws.length ⦄ := by
  have hcsl : cs0.length = ws.length := by have := congrArg List.length hcs; simpa using this
  unfold signing.reconstruct_candidate_loop
  apply loop.spec_decr_nat (fun (p : RIt × Slice Std.I16) => ws.length + 1 - p.1.count.val)
    (fun (p : RIt × Slice Std.I16) => p.1.iter.chunks = cs0.drop p.1.count.val ∧ p.1.count.val ≤ ws.length ∧
      p.2.length = ws.length ∧
      iv p.2.val = (ws.take p.1.count.val).map store ++ (iv t0.val).drop p.1.count.val) _ _
    (⟨⟨cs0, rem⟩, 0#usize⟩, t0) ?_ ⟨by simp, by simp, hn, by simp⟩
  rintro ⟨it, t⟩ ⟨hch, hk, htl, htv⟩
  dsimp only at hch hk htl htv ⊢
  unfold signing.reconstruct_candidate_loop.body
  by_cases hlt : it.count.val < ws.length
  · have hc : cs0.drop it.count.val = cs0[it.count.val]'(by omega) :: cs0.drop (it.count.val + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hin := core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec
      (core.iter.traits.iterator.IteratorChunksExact Std.U8) it
      (cs0[it.count.val]'(by omega)) ⟨cs0.drop (it.count.val + 1), it.iter.remainder⟩
      (by
        show core.slice.iter.IteratorChunksExact.next it.iter ⦃ p => _ ⦄
        unfold core.slice.iter.IteratorChunksExact.next
        rw [hch, hc]; simp)
      (by scalar_tac)
    step with hin as ⟨opt, it', hopt, hit', hcnt'⟩
    subst hopt
    generalize hcdef : cs0[it.count.val]'(by omega) = c at *
    have hcb : bytesOf c.val = Storage.hCell (ws[it.count.val]'hlt) := by
      have := congrArg (fun l => l[it.count.val]?) hcs
      simp only [List.getElem?_map] at this
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hlt, hcdef] at this
      simpa using this
    have hcl : c.val.length = 2 := by
      have := congrArg List.length hcb
      simp only [bytesOf, List.length_map, Storage.hCell, FalconQ64.Math.Storage.leBytes_length] at this
      exact this
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    simp only [lift, bind_ok]
    have htk : it.count.val < t.length := by omega
    step with Slice.update_spec as ⟨snew, hback⟩
    have hb2 : bytesOf c.val = [i1.val, i2.val] := by
      rw [hi1, hi2]
      obtain ⟨a, b, hab⟩ : ∃ a b, c.val = [a, b] := by
        match hcv : c.val, hcl with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      simp [hab, bytesOf]
    have hwlt := hws _ (List.getElem_mem hlt)
    have hval : (core.num.U16.from_le_bytes (Array.make 2#usize [i1, i2] (by simp))).val =
        ws[it.count.val] := by
      rw [FalconQ64.Refine.StorageAux.U16_from_le_bytes_val]
      have : bytesOf (Array.make 2#usize [i1, i2] (by simp)).val = [i1.val, i2.val] := rfl
      rw [this, ← hb2, hcb, Storage.hCell, FalconQ64.Math.Storage.leValue_leBytes 2 _ (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hit', hcnt']
    · omega
    · rw [hback, Slice.set_length]; exact htl
    · rw [hback, hcnt']
      have ht0 : (iv t0.val).length = ws.length := by
        rw [iv_length]; have := hn; simp only [Slice.length] at this; omega
      have hA : (List.map store (List.take it.count.val ws)).length = it.count.val := by simp; omega
      have hB : 0 < (List.drop it.count.val (iv t0.val)).length := by simp; omega
      simp only [Slice.set_val_eq]
      rw [ivL_set, htv, hcastI16_val, hval, set_prefix' _ _ _ _ hA hB, List.drop_drop,
        List.take_add_one, List.getElem?_eq_getElem hlt]
      try rw [show 1 + it.count.val = it.count.val + 1 from Nat.add_comm _ _]
      simp
      rw [List.take_add_one]; simp [List.getElem?_eq_getElem hlt]
    · omega
  · have hc : cs0.drop it.count.val = [] := List.drop_eq_nil_of_le (by omega)
    have hin := core.iter.adapters.enumerate.IteratorEnumerate.next_none_spec
      (core.iter.traits.iterator.IteratorChunksExact Std.U8) it it.iter
      (by
        show core.slice.iter.IteratorChunksExact.next it.iter ⦃ p => _ ⦄
        unfold core.slice.iter.IteratorChunksExact.next
        rw [hch, hc]; simp)
    step with hin as ⟨opt, it', hopt, hx1, hx2⟩
    subst hopt
    show WP.spec (ok (ControlFlow.done t)) _
    rw [WP.spec_ok]
    have hk' : it.count.val = ws.length := by omega
    rw [hk', List.take_length, List.drop_eq_nil_of_le (by
        rw [iv_length]; have := hn; simp only [Slice.length] at this; omega),
      List.append_nil] at htv
    exact ⟨htv, htl⟩

/-! ### `reconstruct_candidate` -/

theorem spec_of_ex {α : Type} {m : Result α} {P : α → Prop} (h : ∃ r, m = ok r ∧ P r) : m ⦃ r => P r ⦄ := by
  obtain ⟨r, h1, h2⟩ := h; rw [h1, WP.spec_ok]; exact h2

theorem copy_eq (a b : Slice Std.I16) (h : a.length = b.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyI16 a b = ok b := by
  unfold core.slice.Slice.copy_from_slice
  rw [if_pos]; apply UScalar.eq_of_val_eq; simpa [Slice.len_val] using h

theorem len_of_iv {a : Slice Std.I16} {l : List ℤ} (h : iv a.val = l) : a.length = l.length := by
  rw [len_iv, h]

theorem degN (degree : scalar.Degree) :
    degreeN (FalconQ64.Refine.specDegree degree) = 512 ∨ degreeN (FalconQ64.Refine.specDegree degree) = 1024 := by
  cases degree <;> simp [FalconQ64.Refine.specDegree, degreeN]

theorem pow_of_n (n : ℕ) (hl : n = 512 ∨ n = 1024) : ∃ D, 1 ≤ D ∧ D ≤ 10 ∧ n = 2 ^ D := by
  rcases hl with h | h
  · exact ⟨9, by norm_num, by norm_num, by rw [h]; norm_num⟩
  · exact ⟨10, by norm_num, by norm_num, by rw [h]; norm_num⟩

theorem mq_int_to_ntt_t (d : Slice Std.I16) (hl : d.length = 512 ∨ d.length = 1024)
    (hd : Wd 12289 (iv d.val)) :
    mq.int_to_ntt d ⦃ r => iv r.val = intToNtt modQ (iv d.val) ∧ r.length = d.length ⦄ := by
  obtain ⟨D, -, hD, hDl⟩ := pow_of_n _ hl
  have hlen : (iv d.val).length = 2 ^ D := by rw [iv_length]; exact hDl
  have h := mq_fwd_outer (iv d.val) D hD hlen d (Slice.len d) 1#usize 0 (by omega) (by simp)
    (by simp [hDl]) hDl hd (by simp only [Nat.sub_zero, pow_zero]; unfold intToNtt; rw [hlen])
  unfold mq.int_to_ntt
  apply WP.spec_mono h
  intro r hr; exact ⟨hr.2, by rw [hr.1, hDl]⟩

theorem mq2_ntt_to_int_t (d : Slice Std.I16) (hl : d.length = 512 ∨ d.length = 1024)
    (hd : Wd 18433 (iv d.val)) :
    mq2.ntt_to_int d ⦃ r => iv r.val = nttToInt modP (iv d.val) ∧ r.length = d.length ⦄ := by
  obtain ⟨D, hD1, hD, hDl⟩ := pow_of_n _ hl
  have hlen : (iv d.val).length = 2 ^ D := by rw [iv_length]; exact hDl
  unfold mq2.ntt_to_int
  step as ⟨hm, hhm, _⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  apply WP.spec_mono (mq2_inv_outer (iv d.val) D hD1 hD d 1#usize hm 0 (by omega)
    (by rw [hhm, Nat.shiftRight_eq_div_pow]; simp [hDl]) (by simp) hDl hd
    (by simp only [Nat.sub_zero, pow_zero, zero_add, pow_one]; unfold nttToInt; rw [hlen]))
  intro r h; exact ⟨h.2.1, by rw [h.1, hDl]⟩

theorem mq_ntt_to_int_t (d : Slice Std.I16) (hl : d.length = 512 ∨ d.length = 1024)
    (hd : Wd 12289 (iv d.val)) :
    mq.ntt_to_int d ⦃ r => iv r.val = nttToInt modQ (iv d.val) ∧ r.length = d.length ⦄ := by
  obtain ⟨D, hD1, hD, hDl⟩ := pow_of_n _ hl
  have hlen : (iv d.val).length = 2 ^ D := by rw [iv_length]; exact hDl
  unfold mq.ntt_to_int
  step as ⟨hm, hhm, _⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  apply WP.spec_mono (mq_inv_outer (iv d.val) D hD1 hD d 1#usize hm 0 (by omega)
    (by rw [hhm, Nat.shiftRight_eq_div_pow]; simp [hDl]) (by simp) hDl hd
    (by simp only [Nat.sub_zero, pow_zero, zero_add, pow_one]; unfold nttToInt; rw [hlen]))
  intro r h; exact ⟨h.2.1, by rw [h.1, hDl]⟩

theorem mq2_add_t (a b : Slice Std.I16) (hl : a.length = b.length)
    (ha : Wd 18433 (iv a.val)) (hb : Wd 18433 (iv b.val)) :
    mq2.add_poly a b ⦃ r => iv r.val = addPoly modP (iv a.val) (iv b.val) ⦄ :=
  spec_of_ex (mq2_add_spec' a b hl ha hb)

theorem mq2_its_t (d : Slice Std.I16) :
    mq2.int_to_signed d ⦃ r => iv r.val = intToSigned modP (iv d.val) ⦄ := spec_of_ex (mq2_its_spec' d)

theorem mq_its_t (d : Slice Std.I16) :
    mq.int_to_signed d ⦃ r => iv r.val = intToSigned modQ (iv d.val) ⦄ := spec_of_ex (mq_its_spec' d)

theorem mq_sti_t (d : Slice Std.I16) :
    mq.signed_to_int d ⦃ r => iv r.val = signedToInt modQ (iv d.val) ⦄ := by
  obtain ⟨r, h1, h2, -⟩ := mq_sti_spec' d; rw [h1, WP.spec_ok]; exact h2

theorem mq_mul_t (a b : Slice Std.I16) (hl : a.length = b.length)
    (ha : Wd 12289 (iv a.val)) (hb : Wd 12289 (iv b.val)) :
    mq.mul_ntt a b ⦃ r => iv r.val = mulNtt modQ (iv a.val) (iv b.val) ⦄ :=
  spec_of_ex (mq_mul_spec' a b hl ha hb)

theorem mq_sub_t (a b : Slice Std.I16) (hl : a.length = b.length)
    (ha : Wd 12289 (iv a.val)) (hb : Wd 12289 (iv b.val)) :
    mq.sub_poly a b ⦃ r => iv r.val = subPoly modQ (iv a.val) (iv b.val) ⦄ :=
  spec_of_ex (mq_sub_spec' a b hl ha hb)

theorem len_zip (f : ℤ → ℤ → ℤ) (a b : List ℤ) (h : a.length = b.length) :
    (List.zipWith f a b).length = a.length := by simp [h]

theorem ca_triple (degree : scalar.Degree) (s1 s2 : Slice Std.I16) :
    gates.candidate_accepted degree s1 s2 ⦃ b =>
      b = candidateAccepted (FalconQ64.Refine.specDegree degree) (iv s1.val) (iv s2.val) ⦄ :=
  candidate_accepted_triple degree s1 s2

theorem store_word (w : ℕ) (h1 : 1 ≤ w) (h2 : w ≤ 12289) : store w = w := store_of w (by omega)

/-! ### `sample_candidate` -/

def codeOutcome' (logn : ℕ) (salt : List ℕ) (r : Option Bool) (s1 : List ℤ) : CandidateOutcome :=
  match r with
  | none => .arithmeticFailure
  | some false => .retry
  | some true =>
    match encodeOpt s1 (List.replicate (encCapacity (Storage.degreeOf logn)) 0) with
    | some bytes => .accept (sigHeader logn :: salt ++ bytes)
    | none => .arithmeticFailure

theorem keyWordsP_props (f : List ℤ) (hf : ∀ x ∈ f, -128 ≤ x ∧ x < 128) (hl : f.length = 512 ∨ f.length = 1024) :
    (keyWordsP f).length = f.length ∧ Wd 18433 (keyWordsP f) := by
  obtain ⟨D, -, hD, hDl⟩ := pow_of_n _ hl
  have hc : FalconQ64.Math.Output.Aux.Canon modP.Q (signedToInt modP f) := by
    intro x hx
    unfold signedToInt at hx; simp only [List.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    have hq : ((modP.Q : ℕ) : ℤ) = 18433 := rfl
    have := hf u hu
    obtain ⟨h1, h2, -⟩ := toRes_canonical_aux modP (Or.inr rfl) u (by rw [abs_lt, hq]; constructor <;> omega)
    exact ⟨h1, h2⟩
  have h := FalconQ64.Math.Output.Aux.intToNtt_spec modP (Or.inr rfl) D (signedToInt modP f)
    (by simp [signedToInt, hDl]) hc
  refine ⟨by unfold keyWordsP; rw [h.1, hDl], ?_⟩
  intro x hx
  have := h.2.1 x hx
  exact ⟨by omega, this.2⟩

/-! ### `small_to_int`, `neg` (stored key transforms) -/

theorem hcastI8_val (b : Std.U8) : (UScalar.hcast .I8 b).val = Storage.signExtend 8 b.val := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.I8_numBits_eq]
  unfold Storage.signExtend
  rw [Int.bmod_def]
  have : b.val < 256 := by have := b.hBounds; simpa using this
  split_ifs <;> push_cast at * <;> omega

def smallG (M : Modulus) (f : List ℕ) (k : ℕ) (_ : ℤ) : ℤ := toRes M (Storage.signExtend 8 (f.getD k 0))

theorem bytes_getD (f : Slice Std.U8) (k : ℕ) (hk : k < f.length) :
    (bytesOf f.val).getD k 0 = (f.val[k]'(by simpa using hk)).val := by
  simp [bytesOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk)]

theorem mq_small_body (f : Slice Std.U8) (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16)
    (hf : it.start.val < it.end.val → it.start.val < f.length) (hend : it.end.val ≤ d.length) :
    mq.small_to_int_loop.body f it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val
            (smallG modQ (bytesOf f.val) it.start.val ((iv d.val).getD it.start.val 0)) ⦄ := by
  unfold mq.small_to_int_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    have hfl : it.start.val < f.val.length := by have := hf hlt; simp only [Slice.length] at this; omega
    step as ⟨i1, hi1⟩
    step as ⟨i4, hi4, _⟩
    step as ⟨s, hs⟩
    try simp only [WP.spec_ok]
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, store_val]
    congr 1
    unfold smallG toRes
    rw [bytes_getD f _ (by omega), ← hi1]
    simp only [u32_wsub_val, u32_wadd_val, UScalar.val_and, hi4, Nat.shiftRight_eq_div_pow,
      mqQ, hcastU32_val, core.convert.num.FromI32I8.from_val_eq, hcastI8_val]
    rfl
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq2_small_body (f : Slice Std.U8) (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16)
    (hf : it.start.val < it.end.val → it.start.val < f.length) (hend : it.end.val ≤ d.length) :
    mq2.small_to_int_loop.body f it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val
            (smallG modP (bytesOf f.val) it.start.val ((iv d.val).getD it.start.val 0)) ⦄ := by
  unfold mq2.small_to_int_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    have hfl : it.start.val < f.val.length := by have := hf hlt; simp only [Slice.length] at this; omega
    step as ⟨i1, hi1⟩
    step as ⟨i4, hi4, _⟩
    step as ⟨s, hs⟩
    try simp only [WP.spec_ok]
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, store_val]
    congr 1
    unfold smallG toRes
    rw [bytes_getD f _ (by omega), ← hi1]
    simp only [u32_wsub_val, u32_wadd_val, UScalar.val_and, hi4, Nat.shiftRight_eq_div_pow,
      mq2Q, hcastU32_val, core.convert.num.FromI32I8.from_val_eq, hcastI8_val]
    rfl
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem mq_neg_body (it : core.ops.range.Range Std.Usize) (d : Slice Std.I16)
    (hend : it.end.val ≤ d.length)
    (hP : it.start.val < it.end.val → 0 ≤ (iv d.val).getD it.start.val 0 ∧ (iv d.val).getD it.start.val 0 ≤ 12289) :
    mq.neg_loop.body it d ⦃ r => match r with
      | .done d' => it.end.val ≤ it.start.val ∧ d' = d
      | .cont (it', d') => it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧
          it.start.val < it.end.val ∧ d'.length = d.length ∧
          iv d'.val = (iv d.val).set it.start.val
            (store (mSub modQ modQ.Q (sigWord ((iv d.val).getD it.start.val 0)))) ⦄ := by
  unfold mq.neg_loop.body
  by_cases hlt : it.start.val < it.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    rintro ⟨o, iter1⟩ ⟨ho, hs1, he1⟩
    subst ho
    simp only [lift]
    have hil : it.start.val < d.val.length := by simp only [Slice.length] at hend; omega
    obtain ⟨a0, a1⟩ := hP hlt
    rw [iv_getD d _ (by omega)] at a0 a1
    step as ⟨i1, hi1⟩
    step with mq_word_val as ⟨x, hx⟩
    have ha := sw_nonnegq i1.val (by rw [hi1]; exact a0) (by rw [hi1]; exact a1)
    step with mq_sub_val as ⟨i3, hi3⟩
    · rw [mqQ]
    step as ⟨s, hs⟩
    refine ⟨he1, hs1, hlt, by simp [hs], ?_⟩
    rw [hs, Slice.set_val_eq, iv_set, iv_getD d _ (by omega), ← hi1, store_val, hi3, hx, mqQ]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rintro ⟨o, iter1⟩ ⟨ho, _⟩
    subst ho
    simp
    omega

theorem range_small (M : Modulus) (f : List ℕ) (n : ℕ) (hn : n ≤ f.length) (l : List ℤ) (hl : l.length = n) :
    (List.range n).map (fun k => smallG M f k (l.getD k 0)) =
      (f.take n).map (fun b => toRes M (Storage.signExtend 8 b)) := by
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, smallG]
  simp only [List.length_map, List.length_range] at h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

theorem mq_small_v (f : Slice Std.U8) (d : Slice Std.I16) (hf : d.length ≤ f.length) :
    mq.small_to_int f d ⦃ d' => d'.length = d.length ∧
      iv d'.val = ((bytesOf f.val).take d.length).map (fun b => toRes modQ (Storage.signExtend 8 b)) ⦄ := by
  have h := map_loop_full (fun it dd => mq.small_to_int_loop.body f it dd) (smallG modQ (bytesOf f.val))
    (fun k _ => k < f.length) (fun it dd h hP => mq_small_body f it dd hP h) d (fun k hk => by omega)
  unfold mq.small_to_int mq.small_to_int_loop
  apply WP.spec_mono h
  rintro d' ⟨hl, hv⟩
  refine ⟨hl, ?_⟩
  rw [hv, range_small _ _ _ (by simp [bytesOf]; exact hf) _ (by rw [iv_length])]

theorem mq2_small_v (f : Slice Std.U8) (d : Slice Std.I16) (hf : d.length ≤ f.length) :
    mq2.small_to_int f d ⦃ d' => d'.length = d.length ∧
      iv d'.val = ((bytesOf f.val).take d.length).map (fun b => toRes modP (Storage.signExtend 8 b)) ⦄ := by
  have h := map_loop_full (fun it dd => mq2.small_to_int_loop.body f it dd) (smallG modP (bytesOf f.val))
    (fun k _ => k < f.length) (fun it dd h hP => mq2_small_body f it dd hP h) d (fun k hk => by omega)
  unfold mq2.small_to_int mq2.small_to_int_loop
  apply WP.spec_mono h
  rintro d' ⟨hl, hv⟩
  refine ⟨hl, ?_⟩
  rw [hv, range_small _ _ _ (by simp [bytesOf]; exact hf) _ (by rw [iv_length])]

theorem mq_neg_v (a : Slice Std.I16) (hA : Wd 12289 (iv a.val)) :
    mq.neg a ⦃ a' => a'.length = a.length ∧ iv a'.val = negPoly modQ (iv a.val) ⦄ := by
  have h := map_loop_full (fun it dd => mq.neg_loop.body it dd)
    (fun _ x => store (mSub modQ modQ.Q (sigWord x))) (fun _ x => 0 ≤ x ∧ x ≤ 12289)
    (fun it dd h hP => mq_neg_body it dd h hP) a
    (fun k hk => words_getD 12289 _ hA k (by rw [iv_length]; exact hk))
  unfold mq.neg mq.neg_loop
  apply WP.spec_mono h
  rintro d' ⟨hl, hv⟩
  refine ⟨hl, ?_⟩
  rw [hv, len_iv, range_map_getD (iv a.val) (fun x => store (mSub modQ modQ.Q (sigWord x)))]; rfl

/-! #### Stored key transforms (`from_prepared`, after `Refine/Storage.lean`) -/

section FromPrepared
open FalconQ64.Refine FalconQ64.Refine.StorageAux FalconQ64.Math.Storage
open FalconQ64.Spec.Storage (rootLimit rootOffset leafOffset expandedKeyLen rootCellBytes rootCell readRoot
  leBytes leValue signExtend segment cells hValid leafValid slotBytes nodeOnline readNode tagOf hCell hStored
  twos ExpandedKey InRange leafCell nodeCell degreeOf keyQ readLeaf headerLayout hashOffset nodeOffset numNodes)

theorem toRes_small_words (M : Spec.Output.Modulus) (hM : M = modQ ∨ M = modP) (b : ℕ) (hb : b < 256) :
    1 ≤ toRes M (signExtend 8 b) ∧ toRes M (signExtend 8 b) ≤ M.Q := by
  have hq : 12289 ≤ M.Q := by rcases hM with rfl | rfl <;> norm_num [modQ, modP]
  obtain ⟨h1, h2, -⟩ := toRes_canonical_aux M hM (signExtend 8 b) (by
    rw [abs_lt]; unfold signExtend; split_ifs <;> constructor <;> push_cast <;> omega)
  exact ⟨h1, h2⟩

theorem allQ_of_small (Q : ℕ) (M : Spec.Output.Modulus) (hM : M = modQ ∨ M = modP) (hQ : M.Q = Q)
    (d' : Slice Std.I16) (f : List ℕ) (hf : ∀ b ∈ f, b < 256)
    (h : iv d'.val = f.map (fun b => toRes M (signExtend 8 b))) : AllQ Q d'.val := by
  rw [← Wd_iff_AllQ, h]
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  have := toRes_small_words M hM b (hf b hb)
  rw [← hQ]; omega

/-- `small_to_int(f, d)` overwrites every entry of `d`, so nothing is required of its old
contents. -/
theorem vmq2_small' (f : Slice Std.U8) (d : Slice Std.I16) (hf : d.length ≤ f.length) :
    mq2.small_to_int f d ⦃ d' => d'.length = d.length ∧ AllQ 18433 d'.val ∧
      iv d'.val = ((bytesOf f.val).take d.length).map (fun b => toRes modP (signExtend 8 b)) ⦄ := by
  apply WP.spec_mono (mq2_small_v f d hf)
  rintro d' ⟨hl, hv⟩
  exact ⟨hl, allQ_of_small 18433 modP (Or.inr rfl) rfl d' _
    (fun b hb => bytesOf_lt _ b (List.mem_of_mem_take hb)) hv, hv⟩

/-! ### Key transforms computed in the call (`signing_centers`, `reduced_difference`
take the raw key bytes `f`, `F` of the expanded key and transform them in every call) -/

theorem small_key_range (key : Slice Std.U8) (n : ℕ) (f : List ℤ)
    (hkey : ((bytesOf key.val).take n).map (signExtend 8) = f) : ∀ x ∈ f, -128 ≤ x ∧ x < 128 := by
  intro x hx
  rw [← hkey, List.mem_map] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  have := bytesOf_lt _ b (List.mem_of_mem_take hb)
  unfold signExtend; split_ifs <;> constructor <;> push_cast <;> omega

theorem small_key_sti (M : Spec.Output.Modulus) (key : Slice Std.U8) (n : ℕ) (f : List ℤ)
    (hkey : ((bytesOf key.val).take n).map (signExtend 8) = f) :
    ((bytesOf key.val).take n).map (fun b => toRes M (signExtend 8 b)) = signedToInt M f := by
  rw [← hkey]; unfold signedToInt; rw [List.map_map]; rfl

theorem small_key_length (key : Slice Std.U8) (n : ℕ) (f : List ℤ) (hn : n ≤ key.length)
    (hkey : ((bytesOf key.val).take n).map (signExtend 8) = f) : f.length = n := by
  rw [← hkey]
  simp only [bytesOf, List.length_map, List.length_take]
  simp only [Slice.length] at hn
  omega

/-! #### `reduced_difference`

`reduced_difference(z, c, key, t)`: `c ← 3·c mod 18433` in place, `z ← NTT(z − c)`, the key
transform `NTT(key)` in the scratch `t` (every entry of `t` is overwritten), `z ← z ⊙ t`; it
returns `(z, c, t)`. -/

theorem rd_spec (z c : Slice Std.I16) (key : Slice Std.U8) (t : Slice Std.I16)
    (hn : z.length = 512 ∨ z.length = 1024)
    (hl : c.length = z.length ∧ t.length = z.length ∧ z.length ≤ key.length)
    (hz : ∀ x ∈ iv z.val, |x| < 18433) :
    ∃ z' c' t', signing.reduced_difference z c key t = ok (z', c', t') ∧
      iv z'.val = reducedDifference (iv z.val) (iv c.val)
        (keyWordsP (((bytesOf key.val).take z.length).map (signExtend 8))) ∧
      iv t'.val = keyWordsP (((bytesOf key.val).take z.length).map (signExtend 8)) ∧
      z'.length = z.length ∧ c'.length = z.length ∧ t'.length = z.length := by
  obtain ⟨c1, hc1, hc1v, hc1l⟩ := mq2_sti_spec' c
  obtain ⟨c2, hc2, hc2v⟩ := mq2_mc_spec' c1
  obtain ⟨z1, hz1, hz1v, hz1l⟩ := mq2_sti_spec' z
  have hc2l : c2.length = z.length := by
    rw [len_iv, hc2v]; simp only [mulconst, List.length_map]
    rw [len_iv] at hc1l; rw [hc1l, hl.1]
  have hWz1 : Wd 18433 (iv z1.val) := by rw [hz1v]; exact Wd_signedToIntP _ hz
  have hWc2 : Wd 18433 (iv c2.val) := by
    rw [hc2v]; exact Wd_mulconst modP (by norm_num [modP]) (by norm_num [modP]) _ _
  obtain ⟨z2, hz2, hz2v⟩ := mq2_sub_spec' z1 c2 (by rw [hz1l, hc2l]) hWz1 hWc2
  have hz2l : z2.length = z.length := by
    rw [len_iv, hz2v]; unfold subPoly; rw [List.length_zipWith, ← len_iv, ← len_iv, hz1l, hc2l]; simp
  have hWz2 : Wd 18433 (iv z2.val) := by
    rw [hz2v]; exact Wd_subPoly modP (by norm_num [modP]) (by norm_num [modP]) _ _
  obtain ⟨z3, hz3, hz3v⟩ := mq2_int_to_ntt_spec' z2 (by rw [hz2l]; exact hn) hWz2
  have hz3l : z3.length = z.length := by
    have := post_of_ok (FalconQ64.Refine.StorageAux.mq2_int_to_ntt_triple z2 (by rw [hz2l]; exact hn)
      ((Wd_iff_AllQ _ _).1 hWz2)) hz3
    rw [this.1, hz2l]
  have hWz3 : Wd 18433 (iv z3.val) := by
    rw [hz3v]; exact Wd_intToNtt modP (by norm_num [modP]) (by norm_num [modP]) _ hWz2
  obtain ⟨c3, hc3, hc3l, hA3, hc3v⟩ := exists_ok_of_spec
    (vmq2_small' key t (by rw [hl.2.1]; exact hl.2.2))
  rw [hl.2.1, small_key_sti modP key _ _ rfl] at hc3v
  have hWc3 : Wd 18433 (iv c3.val) := (Wd_iff_AllQ _ _).2 hA3
  obtain ⟨c4, hc4, hc4v⟩ := mq2_int_to_ntt_spec' c3 (by rw [hc3l, hl.2.1]; exact hn) hWc3
  have hc4l : c4.length = z.length := by
    have := post_of_ok (FalconQ64.Refine.StorageAux.mq2_int_to_ntt_triple c3
      (by rw [hc3l, hl.2.1]; exact hn) hA3) hc4
    rw [this.1, hc3l, hl.2.1]
  have hWc4 : Wd 18433 (iv c4.val) := by
    rw [hc4v]; exact Wd_intToNtt modP (by norm_num [modP]) (by norm_num [modP]) _ hWc3
  obtain ⟨z4, hz4, hz4v⟩ := mq2_mul_spec' z3 c4 (by rw [hz3l, hc4l]) hWz3 hWc4
  have hz4l : z4.length = z.length := by
    rw [len_iv, hz4v]; unfold mulNtt; rw [List.length_zipWith, ← len_iv, ← len_iv, hz3l, hc4l]; simp
  refine ⟨z4, c2, c4, ?_, ?_, ?_, hz4l, hc2l, hc4l⟩
  · unfold signing.reduced_difference; simp only [hc1, hc2, hz1, hz2, hz3, hc3, hc4, hz4, bind_ok]
  · rw [hz4v, hz3v, hz2v, hz1v, hc2v, hc1v, hc4v, hc3v]; rfl
  · rw [hc4v, hc3v]; rfl

theorem rd_triple (z c : Slice Std.I16) (key : Slice Std.U8) (t : Slice Std.I16)
    (hn : z.length = 512 ∨ z.length = 1024)
    (hl : c.length = z.length ∧ t.length = z.length ∧ z.length ≤ key.length)
    (hz : ∀ x ∈ iv z.val, |x| < 18433) :
    signing.reduced_difference z c key t ⦃ r =>
      iv r.1.val = reducedDifference (iv z.val) (iv c.val)
        (keyWordsP (((bytesOf key.val).take z.length).map (signExtend 8))) ∧
      iv r.2.2.val = keyWordsP (((bytesOf key.val).take z.length).map (signExtend 8)) ∧
      r.1.length = z.length ∧ r.2.1.length = z.length ∧ r.2.2.length = z.length ⦄ := by
  obtain ⟨z', c', t', h, h1, h2, h3, h4, h5⟩ := rd_spec z c key t hn hl hz
  rw [h, WP.spec_ok]; exact ⟨h1, h2, h3, h4, h5⟩

/-! #### `reconstruct_candidate` -/

set_option maxHeartbeats 10000000 in
/-- `reconstruct_candidate` returns the gate result, the overwritten center buffers `cf`, `ncf`
(only their lengths are used later: every attempt recomputes the centers), the reconstructed pair
and the scratch. -/
theorem recon_triple (degree : scalar.Degree) (pub : Slice Std.U8)
    (fb bFb : Slice Std.U8) (target cf ncf z0 z1 scr : Slice Std.I16) (hW : List ℕ) (n : ℕ)
    (f bigF : List ℤ)
    (hn : n = degreeN (FalconQ64.Refine.specDegree degree))
    (hpub : bytesOf pub.val = hW.flatMap Storage.hCell)
    (hWr : hW.length = n ∧ ∀ w ∈ hW, 1 ≤ w ∧ w ≤ 12289)
    (hlen : n ≤ fb.length ∧ n ≤ bFb.length ∧ target.length = n ∧ cf.length = n ∧
      ncf.length = n ∧ z0.length = n ∧ z1.length = n ∧ scr.length = n)
    (hkey : ((bytesOf fb.val).take n).map (signExtend 8) = f ∧
      ((bytesOf bFb.val).take n).map (signExtend 8) = bigF)
    (htarget : Wd 12289 (iv target.val))
    (hz0 : ∀ x ∈ iv z0.val, |x| < 18433) (hz1 : ∀ x ∈ iv z1.val, |x| < 18433) :
    signing.reconstruct_candidate degree pub fb bFb target cf ncf z0 z1 scr ⦃ r =>
      r.1 = candidateAccepted (FalconQ64.Refine.specDegree degree) (iv r.2.2.2.1.val)
        (iv r.2.2.2.2.1.val) ∧
      (iv r.2.2.2.1.val, iv r.2.2.2.2.1.val) = reconstructWords hW (keyWordsP f) (keyWordsP bigF)
        (iv target.val) (iv cf.val) (iv ncf.val) (iv z0.val) (iv z1.val) ∧
      r.2.1.length = n ∧ r.2.2.1.length = n ∧ r.2.2.2.2.2.length = n ⦄ := by
  obtain ⟨hfl, hbFl, htl, hcfl, hncfl, hz0l, hz1l, hscl⟩ := hlen
  have hn' : n = 512 ∨ n = 1024 := hn ▸ degN degree
  have hk0 : ((bytesOf fb.val).take z0.length).map (signExtend 8) = f := by rw [hz0l]; exact hkey.1
  have hk1 : ((bytesOf bFb.val).take z1.length).map (signExtend 8) = bigF := by rw [hz1l]; exact hkey.2
  unfold signing.reconstruct_candidate
  step with rd_triple z0 ncf fb scr (by rw [hz0l]; exact hn') ⟨by omega, by omega, by omega⟩ hz0 as
    ⟨u0, ncf1, t1, hu0, ht1, hu0l, hncf1l, ht1l⟩
  rw [hk0] at hu0 ht1
  step with rd_triple z1 cf bFb t1 (by rw [hz1l]; exact hn') ⟨by omega, by omega, by omega⟩ hz1 as
    ⟨u1, cf1, c1, hu1, hc1, hu1l, hcf1l, hc1l⟩
  rw [hk1] at hu1 hc1
  have hWu0 : Wd 18433 (iv u0.val) := by
    rw [hu0]; exact Wd_mulNtt modP (by norm_num [modP]) (by norm_num [modP]) _ _
  have hWu1 : Wd 18433 (iv u1.val) := by
    rw [hu1]; exact Wd_mulNtt modP (by norm_num [modP]) (by norm_num [modP]) _ _
  step with mq2_add_t as ⟨z12, hz12⟩
  have hz12l : z12.length = n := by
    rw [len_of_iv hz12]; unfold addPoly
    rw [len_zip _ _ _ (by rw [← len_iv, ← len_iv]; omega), ← len_iv]; omega
  have hWz12 : Wd 18433 (iv z12.val) := by
    rw [hz12]; exact Wd_addPoly modP (by norm_num [modP]) (by norm_num [modP]) _ _
  step with mq2_ntt_to_int_t as ⟨z13, hz13, hz13l⟩
  step with mq2_its_t as ⟨z14, hz14⟩
  have hz14l : z14.length = n := by
    rw [len_of_iv hz14]; simp only [intToSigned, List.length_map]; rw [← len_iv]; omega
  rw [copy_eq _ _ (by omega), bind_ok]
  step with mq_sti_t as ⟨z03, hz03⟩
  have hz03l : z03.length = n := by
    rw [len_of_iv hz03]; simp only [signedToInt, List.length_map]; rw [← len_iv]; omega
  have hWz03 : Wd 12289 (iv z03.val) := by
    rw [hz03, hz14]
    exact Wd_signedToInt_q _ (small_intToSigned _ (by
      rw [hz13]; exact Wd_nttToInt modP (by norm_num [modP]) (by norm_num [modP]) _ hWz12))
  step with mq_int_to_ntt_t as ⟨z04, hz04, hz04l⟩
  obtain ⟨ce, hce, hcev⟩ := FalconQ64.Refine.StorageAux.chunks_exact_spec pub 2#usize (by simp)
  rw [hce, bind_ok]
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  have hcells : ce.chunks.map (fun c => bytesOf c.val) = hW.map Storage.hCell := by
    rw [hcev, hpub]
    exact FalconQ64.Math.Storage.cells_flatMap hW Storage.hCell 2 (by norm_num)
      (fun a => FalconQ64.Math.Storage.leBytes_length 2 a)
  have hws : ∀ w ∈ hW, w < 2 ^ 16 := fun w hw => by have := hWr.2 w hw; omega
  have ht3 : c1.length = hW.length := by rw [hc1l, hz1l, hWr.1]
  rcases ce with ⟨chunks, rem⟩
  step with recon_loop chunks rem hW hcells hws c1 ht3 as ⟨t4, ht4, ht4l⟩
  have hs6v : iv t4.val = hW.map store := ht4
  have hs6l : t4.length = n := by rw [← hWr.1]; exact ht4l
  have hWs6 : Wd 12289 (iv t4.val) := by
    rw [hs6v]; intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    have := hWr.2 w hw
    rw [store_word w this.1 this.2]; omega
  have hWz04 : Wd 12289 (iv z04.val) := by
    rw [hz04]; exact Wd_intToNtt modQ (by norm_num [modQ]) (by norm_num [modQ]) _ hWz03
  have hz04l' : z04.length = n := by rw [hz04l, hz03l]
  step with mq_mul_t z04 t4 (by rw [hz04l', hs6l]) hWz04 hWs6 as ⟨z05, hz05⟩
  have hz05l : z05.length = n := by
    rw [len_of_iv hz05]; unfold mulNtt
    rw [len_zip _ _ _ (by rw [← len_iv, ← len_iv, hz04l', hs6l]), ← len_iv, hz04l']
  have hWz05 : Wd 12289 (iv z05.val) := by
    rw [hz05]; exact Wd_mulNtt modQ (by norm_num [modQ]) (by norm_num [modQ]) _ _
  step with mq_sub_t z05 target (by rw [hz05l, htl]) hWz05 htarget as ⟨z06, hz06⟩
  have hz06l : z06.length = n := by
    rw [len_of_iv hz06]; unfold subPoly
    rw [len_zip _ _ _ (by rw [← len_iv, ← len_iv, hz05l, htl]), ← len_iv, hz05l]
  have hWz06 : Wd 12289 (iv z06.val) := by
    rw [hz06]; exact Wd_subPoly modQ (by norm_num [modQ]) (by norm_num [modQ]) _ _
  step with mq_ntt_to_int_t z06 (by rw [hz06l]; exact hn') hWz06 as ⟨z07, hz07, hz07l⟩
  step with mq_its_t as ⟨z08, hz08⟩
  step with ca_triple as ⟨b, hb⟩
  refine ⟨hb, ?_, by rw [hcf1l]; omega, by rw [hncf1l]; omega, hs6l⟩
  rw [hz08, hz07, hz06, hz05, hz04, hz03, hz14, hz13, hz12, hu1, hu0, hs6v]
  rfl

/-! #### Lengths of the reconstructed pair -/

theorem fwdStage_length (M : Modulus) (m t : ℕ) (d : List ℤ) (ht : t % 2 = 0)
    (hd : m * t = d.length) : (fwdStage M m t d).length = d.length := by
  unfold fwdStage
  have : ∀ i, i ≤ m → ((List.range i).flatMap fun i =>
      let blk := (d.drop (i * t)).take t
      fwdBlock M (gm M (i + m)) (blk.take (t / 2)) (blk.drop (t / 2))).length = i * t := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, fwdBlock, List.length_append,
        List.length_zipWith, List.length_take, List.length_drop]
      have : (i + 1) * t ≤ d.length := by rw [← hd]; exact Nat.mul_le_mul_right _ hi
      have h2 : i * t + t ≤ d.length := by rw [Nat.add_mul, Nat.one_mul] at this; exact this
      rw [Nat.add_mul, Nat.one_mul]
      omega
  rw [this m le_rfl, hd]

theorem fwdLoop_length (M : Modulus) (D : ℕ) : ∀ (fuel a : ℕ) (d : List ℤ), d.length = 2 ^ D →
    a ≤ D → (fwdLoop M fuel (2 ^ a) (2 ^ (D - a)) d).length = 2 ^ D := by
  intro fuel
  induction fuel with
  | zero => intro a d hd _; exact hd
  | succ fuel ih =>
    intro a d hd ha
    unfold fwdLoop
    split_ifs with h
    · have haD : a < D := by
        by_contra hc
        have : 2 ^ D ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hs := fwdStage_length M (2 ^ a) (2 ^ (D - a)) d
        (by rw [show D - a = (D - a - 1) + 1 by omega, pow_succ]; simp)
        (by rw [← pow_add, show a + (D - a) = D by omega, hd])
      rw [show 2 * 2 ^ a = 2 ^ (a + 1) by ring,
        show 2 ^ (D - a) / 2 = 2 ^ (D - (a + 1)) by
          rw [show D - a = (D - (a + 1)) + 1 by omega, pow_succ]; simp]
      exact ih (a + 1) _ (by rw [hs, hd]) (by omega)
    · exact hd

theorem intToNtt_length (M : Modulus) (d : List ℤ) (D : ℕ) (hd : d.length = 2 ^ D) :
    (intToNtt M d).length = d.length := by
  unfold intToNtt
  have := fwdLoop_length M D d.length 0 d hd (Nat.zero_le _)
  rw [pow_zero, Nat.sub_zero, ← hd] at this
  rw [this, hd]

theorem invStage_length (M : Modulus) (hm t : ℕ) (d : List ℤ)
    (hd : hm * (2 * t) = d.length) : (invStage M hm t d).length = d.length := by
  unfold invStage
  have : ∀ i, i ≤ hm → ((List.range i).flatMap fun i =>
      let blk := (d.drop (i * (2 * t))).take (2 * t)
      invBlock M (igm M (i + hm)) (blk.take t) (blk.drop t)).length = i * (2 * t) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, invBlock, List.length_append,
        List.length_zipWith, List.length_take, List.length_drop]
      have : (i + 1) * (2 * t) ≤ d.length := by rw [← hd]; exact Nat.mul_le_mul_right _ hi
      have h2 : i * (2 * t) + 2 * t ≤ d.length := by rw [Nat.add_mul, Nat.one_mul] at this; exact this
      rw [Nat.add_mul, Nat.one_mul]
      omega
  rw [this hm le_rfl, hd]

theorem invLoop_length (M : Modulus) (L : ℕ) : ∀ (fuel hm t : ℕ) (d : List ℤ), d.length = L →
    (hm = 0 ∨ ∃ b, hm = 2 ^ b ∧ 2 ^ b * (2 * t) = L) → (invLoop M fuel hm t d).length = L := by
  intro fuel
  induction fuel with
  | zero => intro hm t d hd _; exact hd
  | succ fuel ih =>
    intro hm t d hd hinv
    unfold invLoop
    split_ifs with h
    · rcases hinv with h0 | ⟨b, rfl, hb⟩
      · exact absurd h0 h
      have hs := invStage_length M (2 ^ b) t d (by rw [hb, hd])
      refine ih _ _ _ (by rw [hs, hd]) ?_
      cases b with
      | zero => left; simp
      | succ b =>
        right
        refine ⟨b, by rw [pow_succ]; simp, ?_⟩
        rw [← hb, pow_succ]; ring
    · exact hd

theorem nttToInt_length (M : Modulus) (d : List ℤ) (D : ℕ) (hD : 1 ≤ D) (hd : d.length = 2 ^ D) :
    (nttToInt M d).length = d.length := by
  unfold nttToInt
  apply invLoop_length M d.length d.length (d.length / 2) 1 d rfl
  right
  have h2 : 2 ^ D = 2 ^ (D - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hD]
  refine ⟨D - 1, ?_, ?_⟩
  · rw [hd, h2]; simp
  · rw [hd, h2]; try ring

theorem reconstructWords_length (hW : List ℕ) (f2 bigF2 target cf ncf z0 z1 : List ℤ) (n : ℕ)
    (hn : n = 512 ∨ n = 1024)
    (hl : hW.length = n ∧ f2.length = n ∧ bigF2.length = n ∧ target.length = n ∧ cf.length = n ∧
      ncf.length = n ∧ z0.length = n ∧ z1.length = n) :
    (reconstructWords hW f2 bigF2 target cf ncf z0 z1).1.length = n ∧
      (reconstructWords hW f2 bigF2 target cf ncf z0 z1).2.length = n := by
  obtain ⟨hWl, hf2, hF2, htl, hcf, hncf, hz0, hz1⟩ := hl
  obtain ⟨D, hD1, -, hDn⟩ := pow_of_n n hn
  have zl : ∀ (f : ℤ → ℤ → ℤ) (a b : List ℤ), a.length = n → b.length = n →
      (List.zipWith f a b).length = n := by
    intro f a b ha hb; simp [ha, hb]
  have hrd : ∀ z c key : List ℤ, z.length = n → c.length = n → key.length = n →
      (reducedDifference z c key).length = n := by
    intro z c key hz hc hk
    unfold reducedDifference mulNtt
    apply zl _ _ _ _ hk
    have hs : (subPoly modP (signedToIntP z) (mulconst modP (signedToIntP c) 3)).length = n := by
      unfold subPoly; apply zl <;> simp [signedToIntP, mulconst, hz, hc]
    rw [intToNtt_length modP _ D (by rw [hs, hDn]), hs]
  have hu0 := hrd z0 ncf f2 hz0 hncf hf2
  have hu1 := hrd z1 cf bigF2 hz1 hcf hF2
  have ha : (addPoly modP (reducedDifference z1 cf bigF2) (reducedDifference z0 ncf f2)).length = n := by
    unfold addPoly; exact zl _ _ _ hu1 hu0
  have hs1 : (intToSigned modP (nttToInt modP (addPoly modP (reducedDifference z1 cf bigF2)
      (reducedDifference z0 ncf f2)))).length = n := by
    unfold intToSigned
    rw [List.length_map, nttToInt_length modP _ D hD1 (by rw [ha, hDn]), ha]
  refine ⟨?_, hs1⟩
  have its : ∀ (M : Modulus) (l : List ℤ), (intToSigned M l).length = l.length := by
    intro M l; simp [intToSigned]
  have hw : (intToNtt modQ (signedToInt modQ (intToSigned modP (nttToInt modP (addPoly modP
      (reducedDifference z1 cf bigF2) (reducedDifference z0 ncf f2)))))).length = n := by
    have e : (signedToInt modQ (intToSigned modP (nttToInt modP (addPoly modP
      (reducedDifference z1 cf bigF2) (reducedDifference z0 ncf f2))))).length = n := by
      unfold signedToInt; rw [List.length_map]; exact hs1
    rw [intToNtt_length modQ _ D (by rw [e, hDn]), e]
  have hm : (mulNtt modQ (intToNtt modQ (signedToInt modQ (intToSigned modP (nttToInt modP (addPoly modP
      (reducedDifference z1 cf bigF2) (reducedDifference z0 ncf f2)))))) (hW.map store)).length = n := by
    unfold mulNtt; exact zl _ _ _ hw (by simp [hWl])
  have hsb : (subPoly modQ (mulNtt modQ (intToNtt modQ (signedToInt modQ (intToSigned modP
      (nttToInt modP (addPoly modP (reducedDifference z1 cf bigF2) (reducedDifference z0 ncf f2))))))
      (hW.map store)) target).length = n := by
    unfold subPoly; exact zl _ _ _ hm htl
  show (intToSigned modQ (nttToInt modQ (subPoly modQ (mulNtt modQ (intToNtt modQ (signedToInt modQ
      (intToSigned modP (nttToInt modP (addPoly modP (reducedDifference z1 cf bigF2)
      (reducedDifference z0 ncf f2)))))) (hW.map store)) target))).length = n
  rw [its]
  rw [nttToInt_length modQ _ D hD1 (by rw [hsb, hDn]), hsb]

/-! #### `sample_candidate` (the traversal result `sample_pair` is a hypothesis) -/

theorem sc_triple (key : signing.SigningKey) (t : Storage.ExpandedKey) (hin : Storage.InRange t)
    (hv : KeyView key t) (hraw : FalconQ64.Refine.RawFG key t)
    (b : signing.AttemptBuffers) (sampler : shake.Shake256Reader)
    (hlen : b.target.length = t.n ∧ b.cf.length = t.n ∧ b.ncf.length = t.n ∧ b.z0.length = t.n ∧
      b.z1.length = t.n ∧ b.scratch.length = t.n)
    (htarget : Wd 12289 (iv b.target.val))
    (o : Option Unit) (w0 w1 : Slice Std.I16) (buffers' : Slice signing.fixed.TreeWord)
    (sampler' : shake.Shake256Reader)
    (hpair : signing.sample_pair key b.ncf b.cf b.words sampler = ok (o, w0, w1, buffers', sampler'))
    (hwlen : w0.length = t.n ∧ w1.length = t.n)
    (hwz : o = some () → (∀ x ∈ iv w0.val, |x| < 18433) ∧ (∀ x ∈ iv w1.val, |x| < 18433))
    (salt : List ℕ) :
    signing.sample_candidate key b sampler ⦃ v =>
      v.2.2.2 = sampler' ∧
      codeOutcome' t.logn salt v.1 (iv v.2.1.z1.val) =
        candidateOutcome t salt (iv b.target.val) (iv b.cf.val) (iv b.ncf.val)
          (o.map fun _ => (iv w0.val, iv w1.val)) ∧
      v.2.1.z0.length = t.n ∧ v.2.1.z1.length = t.n ∧ v.2.1.scratch.length = t.n ∧
      v.2.1.salt = b.salt ∧ v.2.1.target = b.target ∧ v.2.1.cf.length = t.n ∧
      v.2.1.ncf.length = t.n ∧ v.2.1.words = buffers' ∧ (∀ x, v.2.2.1 x = x) ⦄ := by
  obtain ⟨hlogn, hhl, hfl, hFl, -, -, -, -, -, hhr, hfr, hFr, -⟩ := hin
  obtain ⟨hvl, hvc, hvd, hvh, -⟩ := hv
  obtain ⟨hrf, hrF⟩ := hraw
  obtain ⟨htl, hcfl, hncfl, hz0l, hz1l, hscl⟩ := hlen
  have hn : t.n = 512 ∨ t.n = 1024 := by
    unfold Storage.ExpandedKey.n; rcases hlogn with h | h <;> simp [h]
  have hfbl : (bytesOf key.f.val).length = t.n := by rw [← hfl, ← hrf, List.length_map]
  have hFbl : (bytesOf key.big_f.val).length = t.n := by rw [← hFl, ← hrF, List.length_map]
  have hkf : ((bytesOf key.f.val).take t.n).map (signExtend 8) = t.f := by
    rw [List.take_of_length_le (le_of_eq hfbl), hrf]
  have hkF : ((bytesOf key.big_f.val).take t.n).map (signExtend 8) = t.bigF := by
    rw [List.take_of_length_le (le_of_eq hFbl), hrF]
  have hfl' : t.n ≤ key.f.length := by
    simp only [bytesOf, List.length_map] at hfbl; simp only [Slice.length]; omega
  have hFl' : t.n ≤ key.big_f.length := by
    simp only [bytesOf, List.length_map] at hFbl; simp only [Slice.length]; omega
  unfold signing.sample_candidate
  rw [copy_eq b.z0 b.ncf (by omega), bind_ok, copy_eq b.z1 b.cf (by omega), bind_ok]
  rw [hpair, bind_ok]
  try simp only []
  have hdeg : degreeN (specDegree key.degree) = t.n := by
    rw [hvd]; unfold Storage.ExpandedKey.n Storage.degreeOf
    rcases hlogn with h | h <;> simp [h, degreeN]
  cases o with
  | none =>
    show WP.spec (ok _) _
    rw [WP.spec_ok]
    refine ⟨rfl, ?_, hwlen.1, hwlen.2, hscl, rfl, rfl, hcfl, hncfl, rfl, fun _ => rfl⟩
    first | rfl | simp [codeOutcome', candidateOutcome]
  | some u =>
    try dsimp only
    have hhr' : ∀ w ∈ t.h, 1 ≤ w ∧ w ≤ 12289 := hhr
    step with recon_triple key.degree key.h key.f key.big_f b.target b.cf b.ncf w0 w1 b.scratch t.h
      t.n t.f t.bigF hdeg.symm hvh ⟨hhl, hhr'⟩
      ⟨hfl', hFl', htl, hcfl, hncfl, hwlen.1, hwlen.2, hscl⟩ ⟨hkf, hkF⟩
      htarget (hwz (by cases u; rfl)).1 (hwz (by cases u; rfl)).2 as
      ⟨bb, cf5, ncf5, z03, z13, t5, hb, hrec, hcf5, hncf5, ht5⟩
    have kf := keyWordsP_props t.f hfr (by rw [hfl]; exact hn)
    have kF := keyWordsP_props t.bigF hFr (by rw [hFl]; exact hn)
    have hrl := reconstructWords_length t.h (keyWordsP t.f) (keyWordsP t.bigF) (iv b.target.val)
      (iv b.cf.val) (iv b.ncf.val) (iv w0.val) (iv w1.val) t.n hn
      ⟨hhl, by rw [kf.1, hfl], by rw [kF.1, hFl], by rw [← len_iv]; exact htl,
        by rw [← len_iv]; exact hcfl, by rw [← len_iv]; exact hncfl, by rw [← len_iv]; exact hwlen.1,
        by rw [← len_iv]; exact hwlen.2⟩
    rw [← hrec] at hrl
    have hl0 : z03.length = t.n := by rw [len_iv]; exact hrl.1
    have hl1 : z13.length = t.n := by rw [len_iv]; exact hrl.2
    refine ⟨?_, hl0, hl1, ht5, hcf5, hncf5, fun _ => trivial⟩
    unfold candidateOutcome
    simp only [Option.map_some]
    rw [hvd] at hb
    rw [← hrec, ← hb]
    cases bb <;> rfl

/-! #### `signing_centers` (the transforms of `f`, `−F` modulo `q`, computed in the call) -/

theorem centers_triple (target : Slice Std.I16) (key : Slice Std.U8) (negate : Bool)
    (c : Slice Std.I16) (hc : c.length = target.length)
    (hn : target.length = 512 ∨ target.length = 1024) (hl : target.length ≤ key.length)
    (ht : Wd 12289 (iv target.val)) :
    signing.signing_centers target key negate c ⦃ v =>
      iv v.val = signingCenters (iv target.val)
        (if negate then negKeyWordsQ (((bytesOf key.val).take target.length).map (signExtend 8))
         else keyWordsQ (((bytesOf key.val).take target.length).map (signExtend 8))) ∧
      v.length = target.length ⦄ := by
  have hfr := small_key_range key target.length _ rfl
  have hfl := small_key_length key target.length _ hl rfl
  generalize hfdef : ((bytesOf key.val).take target.length).map (signExtend 8) = f at hfr hfl ⊢
  have hcanon : FalconQ64.Math.Output.Aux.Canon modQ.Q (signedToInt modQ f) := by
    intro x hx
    unfold signedToInt at hx; simp only [List.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    have hq : ((modQ.Q : ℕ) : ℤ) = 12289 := rfl
    have := hfr u hu
    obtain ⟨h1, h2, -⟩ := toRes_canonical_aux modQ (Or.inl rfl) u
      (by rw [abs_lt, hq]; constructor <;> omega)
    exact ⟨h1, h2⟩
  unfold signing.signing_centers
  have hcl : c.length = target.length := hc
  step with mq_small_v key c (by rw [hcl]; exact hl) as ⟨s1, hs1l, hs1v⟩
  rw [hcl, small_key_sti modQ key _ _ hfdef] at hs1v
  have hs1l' : s1.length = target.length := by rw [hs1l, hcl]
  have hWs1 : Wd 12289 (iv s1.val) := by
    rw [hs1v]; intro x hx
    have := hcanon x hx
    have hq : ((modQ.Q : ℕ) : ℤ) = 12289 := rfl
    rw [hq] at this; exact ⟨by omega, this.2⟩
  cases negate
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    step with mq_int_to_ntt_t s1 (by rw [hs1l']; exact hn) hWs1 as ⟨s3, hs3v, hs3l⟩
    have hWs3 : Wd 12289 (iv s3.val) := by
      rw [hs3v]; exact Wd_intToNtt modQ (by norm_num [modQ]) (by norm_num [modQ]) _ hWs1
    step with mq_mul_t s3 target (by rw [hs3l, hs1l']) hWs3 ht as ⟨s5, hs5v⟩
    have hs5l : s5.length = target.length := by
      rw [len_of_iv hs5v]; unfold mulNtt
      rw [len_zip _ _ _ (by rw [← len_iv, ← len_iv, hs3l, hs1l']), ← len_iv, hs3l, hs1l']
    have hWs5 : Wd 12289 (iv s5.val) := by
      rw [hs5v]; exact Wd_mulNtt modQ (by norm_num [modQ]) (by norm_num [modQ]) _ _
    step with mq_ntt_to_int_t s5 (by rw [hs5l]; exact hn) hWs5 as ⟨s7, hs7v, hs7l⟩
    step with mq_its_t as ⟨s9, hs9v⟩
    refine ⟨?_, ?_⟩
    · show iv s9.val = _
      rw [hs9v, hs7v, hs5v, hs3v, hs1v]; rfl
    · show s9.val.length = target.length
      rw [← Slice.length, len_of_iv hs9v]; simp only [intToSigned, List.length_map]
      rw [← len_iv, hs7l, hs5l]
  · simp only [↓reduceIte, bind_ok]
    step with mq_neg_v s1 hWs1 as ⟨s2, hs2l, hs2v⟩
    have hs2l' : s2.length = target.length := by rw [hs2l, hs1l']
    have hWs2 : Wd 12289 (iv s2.val) := by
      rw [hs2v]; intro x hx; unfold negPoly at hx; simp only [List.mem_map] at hx
      obtain ⟨u, -, rfl⟩ := hx
      exact store_mQ modQ (by norm_num [modQ]) _ (mSub_le _ _ _)
    step with mq_int_to_ntt_t s2 (by rw [hs2l']; exact hn) hWs2 as ⟨s3, hs3v, hs3l⟩
    have hWs3 : Wd 12289 (iv s3.val) := by
      rw [hs3v]; exact Wd_intToNtt modQ (by norm_num [modQ]) (by norm_num [modQ]) _ hWs2
    step with mq_mul_t s3 target (by rw [hs3l, hs2l']) hWs3 ht as ⟨s5, hs5v⟩
    have hs5l : s5.length = target.length := by
      rw [len_of_iv hs5v]; unfold mulNtt
      rw [len_zip _ _ _ (by rw [← len_iv, ← len_iv, hs3l, hs2l']), ← len_iv, hs3l, hs2l']
    have hWs5 : Wd 12289 (iv s5.val) := by
      rw [hs5v]; exact Wd_mulNtt modQ (by norm_num [modQ]) (by norm_num [modQ]) _ _
    step with mq_ntt_to_int_t s5 (by rw [hs5l]; exact hn) hWs5 as ⟨s7, hs7v, hs7l⟩
    step with mq_its_t as ⟨s9, hs9v⟩
    refine ⟨?_, ?_⟩
    · show iv s9.val = _
      rw [hs9v, hs7v, hs5v, hs3v, hs2v, hs1v]; rfl
    · show s9.val.length = target.length
      rw [← Slice.length, len_of_iv hs9v]; simp only [intToSigned, List.length_map]
      rw [← len_iv, hs7l, hs5l]

end FromPrepared

end FalconQ64.Refine.DirectOutput.Aux

namespace FalconQ64.Refine.DirectOutput

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Refine (bytesOf KeyView specDegree)
open FalconQ64.Refine.DirectOutput.Aux FalconQ64.Math.Output.Aux

/-- The signed values of an `i16` list. -/
def ivalsL (l : List Std.I16) : List ℤ := l.map (·.val)

/-- The signed values of an `i16` slice. -/
def ivals (s : Slice Std.I16) : List ℤ := ivalsL s.val

/-- Residue words in `[0, Q]` (`AllQ`, as values). -/
def Words (Q : ℕ) (l : List ℤ) : Prop := ∀ x ∈ l, 0 ≤ x ∧ x ≤ Q

/-! ### Vector operations modulo `q = 12289` and `p' = 18433` -/

theorem mq_int_to_ntt_spec (d : Slice Std.I16) (hl : d.length = 512 ∨ d.length = 1024)
    (hd : Words 12289 (ivals d)) :
    ∃ r, mq.int_to_ntt d = ok r ∧ ivals r = intToNtt modQ (ivals d) := by
  exact mq_int_to_ntt_spec' d hl hd

/-! ### Key transforms of the raw key bytes -/

/-- `signing_centers(target, key, negate)` (`signing/mod.rs`): `small_to_int` of the raw
key bytes (sign-extended `i8`), `neg` if requested, `int_to_ntt`, `mul_ntt` with the target,
`ntt_to_int`, `int_to_signed`; i.e. `Spec.Output.signingCenters target (keyWordsQ f)` resp.
`(negKeyWordsQ f)` for the key polynomial `f` behind the first `n` bytes. -/
theorem signing_centers_refines (target : Slice Std.I16) (key : Slice Std.U8) (negate : Bool)
    (f : List ℤ) (hn : target.length = 512 ∨ target.length = 1024)
    (hl : target.length ≤ key.length)
    (hkey : ((bytesOf key.val).take target.length).map (Storage.signExtend 8) = f)
    (ht : Words 12289 (ivals target)) (c : Slice Std.I16) (hc : c.length = target.length) :
    ∃ v : Slice Std.I16, signing.signing_centers target key negate c = ok v ∧
      ivalsL v.val = signingCenters (ivals target) (if negate then negKeyWordsQ f else keyWordsQ f) ∧
      v.val.length = target.length := by
  obtain ⟨v, hv, h1, h2⟩ := FalconQ64.Refine.exists_ok_of_spec
    (centers_triple target key negate c hc hn hl ht)
  rw [hkey] at h1
  exact ⟨v, hv, h1, h2⟩

/-! ### Gates and encoding -/

/-- **`encode_refines`**: `encode` returns `Some(())` with the bytes of `Spec.Output.encodeOpt`
when the latter is `some`, and `None` otherwise (`values` of at most 1024 entries). -/
theorem encode_refines (values : Slice Std.I16) (out : Slice Std.U8) (hlen : values.length ≤ 1024) :
    ∃ (r : Option Unit) (out' : Slice Std.U8),
      signing.encode values out = ok (r, out') ∧ out'.length = out.length ∧
      match encodeOpt (ivals values) (bytesOf out.val) with
      | none => r = none
      | some bytes => r = some () ∧ bytesOf out'.val = bytes := by
  obtain ⟨⟨r, out'⟩, hr, hl, h⟩ := FalconQ64.Refine.exists_ok_of_spec (Aux.encode_triple values out hlen)
  exact ⟨r, out', hr, hl, h⟩

/-! ### A candidate -/

/-- What the call makes of a `sample_candidate` result `r` and the returned `z1`: `None` ends the
call (`attempt_loop` returns `false`), `Some(false)` starts the next attempt, `Some(true)` ends the
loop; `sign_buffers` then writes the header `0x30 + logn`, the salt and `encode(z1, body)` into the
signature body. `encodeOpt` depends only on the length of the buffer (`encodeOpt_eq'`), so the
buffer here is a zero buffer of that length. -/
def codeOutcome (logn : ℕ) (salt : List ℕ) (r : Option Bool) (s1 : List ℤ) : CandidateOutcome :=
  match r with
  | none => .arithmeticFailure
  | some false => .retry
  | some true =>
    match encodeOpt s1 (List.replicate (encCapacity (Storage.degreeOf logn)) 0) with
    | some bytes => .accept (sigHeader logn :: salt ++ bytes)
    | none => .arithmeticFailure

/-- **sample_candidate_refines_output_map**: given the result of `sample_pair` on
`(ncf, cf)` of the attempt buffers `b`, `sample_candidate` returns `None` when the traversal failed
and otherwise the gate decision on the reconstructed pair (key transforms of the raw bytes `f`, `F`
computed in the call, `RawFG`); read through `codeOutcome`, this is `Spec.Output.candidateOutcome`.
Every sampled coordinate has `|z_i| < 18433` (`hwz`). The salt, target and center slices
pass through, the tree words are those that `sample_pair` returned, and the backward function is
the identity. -/
theorem sample_candidate_refines_output_map (key : signing.SigningKey) (t : Storage.ExpandedKey)
    (hin : Storage.InRange t) (hv : KeyView key t) (hraw : FalconQ64.Refine.RawFG key t)
    (b : signing.AttemptBuffers) (sampler : shake.Shake256Reader)
    (hlen : b.target.length = t.n ∧ b.cf.length = t.n ∧ b.ncf.length = t.n ∧ b.z0.length = t.n ∧
      b.z1.length = t.n ∧ b.scratch.length = t.n)
    (htarget : Words 12289 (ivals b.target))
    (o : Option Unit) (w0 w1 : Slice Std.I16) (buffers' : Slice signing.fixed.TreeWord)
    (sampler' : shake.Shake256Reader)
    (hpair : signing.sample_pair key b.ncf b.cf b.words sampler = ok (o, w0, w1, buffers', sampler'))
    (hwlen : w0.length = t.n ∧ w1.length = t.n)
    (hwz : o = some () → (∀ x ∈ ivals w0, |x| < 18433) ∧ (∀ x ∈ ivals w1, |x| < 18433))
    (salt : List ℕ) :
    ∃ (r : Option Bool) (b' : signing.AttemptBuffers) (back : signing.AttemptBuffers → signing.AttemptBuffers),
      signing.sample_candidate key b sampler = ok (r, b', back, sampler') ∧
      codeOutcome t.logn salt r (ivals b'.z1) =
        candidateOutcome t salt (ivals b.target) (ivals b.cf) (ivals b.ncf)
          (o.map fun _ => (ivals w0, ivals w1)) ∧
      b'.z0.length = t.n ∧ b'.z1.length = t.n ∧ b'.scratch.length = t.n ∧
      b'.salt = b.salt ∧ b'.target = b.target ∧ b'.cf.length = t.n ∧ b'.ncf.length = t.n ∧
      b'.words = buffers' ∧ (∀ x, back x = x) := by
  obtain ⟨⟨r, b', back, s⟩, hr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    FalconQ64.Refine.exists_ok_of_spec
      (sc_triple key t hin hv hraw b sampler hlen htarget o w0 w1 buffers' sampler' hpair hwlen hwz salt)
  simp only at h1
  subst h1
  exact ⟨r, b', back, hr, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end FalconQ64.Refine.DirectOutput

