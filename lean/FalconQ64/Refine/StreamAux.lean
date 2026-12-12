/-
Small lemmas of the signing-loop refinement (`Refine/DirectOutput.lean`): the unfolding steps of
Aeneas' `loop`, the little-endian value of a byte list (`BitVec.fromLEBytes`), and the refinement
of `hash_to_point` (`signing/mod.rs`) against `Spec.SignLoop.hashToPoint`.

`hash_to_point` reads its SHAKE256 stream in 136-byte blocks into a local buffer and takes
16-bit little-endian words from it at the even offsets `j`; a word below `5q` is reduced by
subtracting `q` while it is at least `q` and appended. Since 136 is even, the words are the
consecutive byte pairs of the stream, which is the word sequence of `Spec.SignLoop.hashCoeffs`.
The invariant `H2PInv` ties the unread part of the buffer and the reader to the stream position
`2 i` after `i` words.
-/
import FalconQ64.Refine.Scalar
import FalconQ64.Spec.DirectCode

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.StreamAux

theorem loop_cont {α β : Type} (body : α → Result (ControlFlow α β)) (x x' : α)
    (h : body x = ok (.cont x')) : loop body x = loop body x' := by
  rw [loop.eq_1, h]; simp

theorem loop_done {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop.eq_1, h]; simp

/-! ### `hash_to_point` -/

section HashToPoint

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.SignLoop
open FalconQ64.Spec.DirectSigner (Streams bytesOf)

theorem Q_val : (Q : Std.U32).val = 12289 := by unfold Q; simp

theorem dropStream_add (f : ℕ → ℕ) (a b : ℕ) :
    dropStream (dropStream f a) b = dropStream f (a + b) := by
  funext i; simp [dropStream, Nat.add_assoc]

/-- A read from a reader that delivers the stream `f`. -/
theorem streams_read' {r : shake.Shake256Reader} {f : ℕ → ℕ} (hr : ∀ k, Streams k r f)
    (buf : Slice Std.U8) :
    ∃ (r' : shake.Shake256Reader) (out : Slice Std.U8),
      shake.Shake256Reader.read r buf = ok (r', out) ∧ out.length = buf.length ∧
      bytesOf out.val = prefixBytes f buf.length ∧ ∀ k, Streams k r' (dropStream f buf.length) := by
  obtain ⟨r', out, hrd, hl, hv, -⟩ := hr 1 buf
  refine ⟨r', out, hrd, hl, hv, fun k => ?_⟩
  obtain ⟨r'', out'', hrd', -, -, hk⟩ := hr (k + 1) buf
  rw [hrd] at hrd'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hrd')
  exact hk

/-- The coefficients accepted among the first `i` words of the stream. -/
def hAcc (f : ℕ → ℕ) (i : ℕ) : List ℕ := hashCoeffs (prefixBytes f (2 * i))

theorem hAcc_succ (f : ℕ → ℕ) (i : ℕ) :
    hAcc f (i + 1) = hAcc f i ++
      (if f (2 * i) + 256 * f (2 * i + 1) < hashBound
       then [(f (2 * i) + 256 * f (2 * i + 1)) % 12289] else []) := by
  unfold hAcc
  rw [show 2 * (i + 1) = 2 * i + 2 by omega, prefixBytes_add,
    hashCoeffs_append _ _ (by rw [prefixBytes_length]; omega)]
  congr 1
  have e : prefixBytes (dropStream f (2 * i)) 2 = [f (2 * i), f (2 * i + 1)] := rfl
  rw [e]
  simp only [hashCoeffs, leWords]
  split_ifs with h <;> simp [h]

theorem hAcc_prefix (f : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : hAcc f i <+: hAcc f j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨e, he⟩ := hashCoeffs_mono f i d
  unfold hAcc
  rw [he]
  exact List.prefix_append _ _

theorem hAcc_length_succ (f : ℕ → ℕ) (i : ℕ) : (hAcc f (i + 1)).length ≤ (hAcc f i).length + 1 := by
  rw [hAcc_succ]; split_ifs <;> simp

/-- `while w >= Q { w -= Q }` returns `w mod q`. -/
theorem h2p_reduce_spec (w : Std.U32) :
    signing.hash_to_point_loop0_loop0 w ⦃ r => r.val = w.val % 12289 ⦄ := by
  unfold signing.hash_to_point_loop0_loop0
  apply loop.spec_decr_nat (fun x : Std.U32 => x.val) (fun x : Std.U32 => x.val % 12289 = w.val % 12289)
  · intro x hx
    unfold signing.hash_to_point_loop0_loop0.body
    have hq := Q_val
    split
    · rename_i hge
      have hge' : 12289 ≤ x.val := by rw [← hq]; exact hge
      step as ⟨x1, hx1⟩
      refine ⟨?_, ?_⟩
      · rw [hx1, hq, ← hx]; omega
      · rw [hx1, hq]; omega
    · rename_i hlt
      have hlt' : x.val < 12289 := by
        have : ¬ (12289 ≤ x.val) := by rw [← hq]; exact hlt
        omega
      try simp only [WP.spec_ok]
      rw [← hx, Nat.mod_eq_of_lt hlt']
  · rfl

/-- The loop state of `hash_to_point` after `i` words: the unread part `block[j..136]` of the
buffer holds the next stream bytes and the reader delivers the stream after them. -/
def H2PInv (f : ℕ → ℕ) (i : ℕ) (r : shake.Shake256Reader) (block : Std.Array Std.U8 136#usize)
    (j : Std.Usize) : Prop :=
  j.val ≤ 136 ∧ j.val % 2 = 0 ∧
    (block.val.drop j.val).map (·.val) = prefixBytes (dropStream f (2 * i)) (136 - j.val) ∧
    ∀ k, Streams k r (dropStream f (2 * i + (136 - j.val)))

theorem prefixBytes_getElem (g : ℕ → ℕ) (L k : ℕ) (hk : k < (prefixBytes g L).length) :
    (prefixBytes g L)[k] = g k := by
  simp [prefixBytes]

theorem h2p_word (b : Std.Array Std.U8 136#usize) (j : ℕ) (g : ℕ → ℕ) (hj : j + 2 ≤ 136)
    (hb : (b.val.drop j).map (·.val) = prefixBytes g (136 - j)) (k : ℕ) (hk : k < 2) :
    ∃ h : j + k < b.val.length, (b.val[j + k]'h).val = g k := by
  have hl : b.val.length = 136 := by simp
  refine ⟨by omega, ?_⟩
  have h1 : ((b.val.drop j).map (·.val))[k]'(by simp; omega) = (prefixBytes g (136 - j))[k]'(by
      rw [prefixBytes_length]; omega) := by
    simp only [hb]
  rw [prefixBytes_getElem] at h1
  simpa using h1

theorem or_shift8 (a b : ℕ) (ha : a < 256) : a ||| (b <<< 8) = a + 256 * b := by
  rw [Nat.lor_comm]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (show a < 2 ^ 8 by omega) b
  rw [← this, Nat.shiftLeft_eq]; ring

theorem take_set_succ' (l : List Std.I16) (k : ℕ) (x : Std.I16) (hk : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_set, List.getElem_append]
    by_cases hi : i < k
    · rw [dif_pos (by simp at h1 ⊢; omega)]
      simp [show k ≠ i by omega]
    · have hik : i = k := by simp at h1; omega
      subst hik
      simp

theorem h2p_body (f : ℕ → ℕ) (w : ℕ) (r : shake.Shake256Reader)
    (T : Slice Std.I16) (block : Std.Array Std.U8 136#usize) (j i : Std.Usize)
    (hinv : H2PInv f w r block j) (hi : i.val = (hAcc f w).length)
    (hle : (hAcc f w).length ≤ T.length)
    (hT : (T.val.take i.val).map (·.val) = (hAcc f w).map fun x : ℕ => (x : ℤ)) :
    signing.hash_to_point_loop0.body r T block j i ⦃ res => match res with
      | .done T' => T.length ≤ (hAcc f w).length ∧ T' = T
      | .cont (r', T', block', j', i') => (hAcc f w).length < T.length ∧
          H2PInv f (w + 1) r' block' j' ∧ i'.val = (hAcc f (w + 1)).length ∧
          T'.length = T.length ∧
          (T'.val.take i'.val).map (·.val) = (hAcc f (w + 1)).map fun x : ℕ => (x : ℤ) ⦄ := by
  obtain ⟨hj, hj2, hblk, hrd⟩ := hinv
  have hq := Q_val
  unfold signing.hash_to_point_loop0.body
  simp only [lift, bind_ok]
  split
  · rename_i hlt
    have hlt' : (hAcc f w).length < T.length := by
      have : i.val < (Slice.len T).val := hlt
      rw [Slice.len_val] at this; omega
    refine WP.spec_bind (Pₘ := fun x : shake.Shake256Reader × Std.Array Std.U8 136#usize × Std.Usize =>
      x.2.2.val + 2 ≤ 136 ∧ H2PInv f w x.1 x.2.1 x.2.2) ?_ ?_
    · split
      · rename_i hj136
        have hj' : j.val = 136 := by
          have := congrArg UScalar.val hj136; simpa [Array.to_slice] using this
        rw [hj', Nat.sub_self, Nat.add_zero] at hrd
        obtain ⟨r2, s2, hread, hl2, hv2, hs2⟩ := streams_read' hrd (Array.to_slice block)
        have hlen : (Array.to_slice block).length = 136 := by simp [Array.to_slice]
        rw [hlen] at hl2 hv2 hs2
        simp only [Array.to_slice_mut, lift, bind_ok]
        have hr : shake.Shake256Reader.read r (Array.to_slice block) ⦃ x => x = (r2, s2) ⦄ := by
          rw [hread]; simp
        step with hr as ⟨x, y⟩
        subst x
        subst y
        try simp only [WP.spec_ok]
        have hav : (Array.from_slice block s2).val = s2.val :=
          Array.from_slice_val _ _ (by rw [← Slice.length, hl2]; rfl)
        refine ⟨by simp, by simp, by simp, ?_, ?_⟩
        · simpa [hav, bytesOf] using hv2
        · intro k; rw [dropStream_add] at hs2; simpa using hs2 k
      · rename_i hjne
        have hj' : j.val ≠ 136 := by
          intro h; apply hjne
          apply UScalar.eq_of_val_eq
          rw [h]; simp [Array.to_slice]
        try simp only [WP.spec_ok]
        exact ⟨by omega, hj, hj2, hblk, hrd⟩
    · rintro ⟨r1, b1, j1⟩ ⟨hj1, hj1', hj12, hb1, hr1⟩
      dsimp only at hj1 hj1' hj12 hb1 hr1
      try simp only [lift, bind_ok]
      obtain ⟨h0, hb0⟩ := h2p_word b1 j1.val _ hj1 hb1 0 (by norm_num)
      obtain ⟨h1, hb1'⟩ := h2p_word b1 j1.val _ hj1 hb1 1 (by norm_num)
      simp only [Nat.add_zero, dropStream] at hb0 hb1'
      step as ⟨i2, hi2⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i7, hi7, _⟩
      step as ⟨j2, hj2'⟩
      step as ⟨i8, hi8⟩
      have hi8' : i8.val = 61445 := by rw [hi8, hq]
      have hw : ((core.convert.num.FromU32U8.from i2) ||| i7).val =
          f (2 * w) + 256 * f (2 * w + 1) := by
        rw [UScalar.val_or, core.convert.num.FromU32U8.from_val_eq, hi7,
          core.convert.num.FromU32U8.from_val_eq]
        have e2 : i2.val = f (2 * w) := by rw [hi2]; simpa using hb0
        have e5 : i5.val = f (2 * w + 1) := by
          have : i4.val = j1.val + 1 := hi4
          rw [hi5]; simp only [this]; simpa using hb1'
        have hlt2 : i2.val < 256 := i2.hBounds
        have hlt5 : i5.val < 256 := i5.hBounds
        have hsz : U32.size = 4294967296 := by simp [U32.size, U32.numBits]
        have h8 : (i5.val <<< 8) % U32.size = i5.val <<< 8 := by
          rw [Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq, hsz]; omega
        rw [h8, or_shift8 _ _ hlt2, e2, e5]
      have hinv' : H2PInv f (w + 1) r1 b1 j2 := by
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [hj2', show j1.val + 2 = j1.val + 2 from rfl, ← List.drop_drop, List.map_drop, hb1,
            FalconQ64.Spec.DirectSigner.prefixBytes_drop, dropStream_add,
            show 2 * w + 2 = 2 * (w + 1) by ring]
          congr 1
          try omega
        · intro k
          rw [hj2', show 2 * (w + 1) + (136 - (j1.val + 2)) = 2 * w + (136 - j1.val) by omega]
          exact hr1 k
      split
      · rename_i hv
        have hv' : f (2 * w) + 256 * f (2 * w + 1) < hashBound := by
          have : ((core.convert.num.FromU32U8.from i2) ||| i7).val < i8.val := hv
          rw [hw, hi8'] at this; unfold hashBound; omega
        step with h2p_reduce_spec as ⟨w1, hw1⟩
        have hiT : i.val < T.length := by omega
        step with Slice.update_spec as ⟨T1, hT1⟩
        step as ⟨i11, hi11⟩
        have hx : (UScalar.hcast .I16 w1).val = (((f (2 * w) + 256 * f (2 * w + 1)) % 12289 : ℕ) : ℤ) := by
          rw [UScalar.hcast_val_eq, IScalarTy.I16_numBits_eq, hw1, hw]
          apply Int.bmod_eq_of_le <;> push_cast <;> omega
        try simp only [WP.spec_ok]
        refine ⟨hlt', hinv', ?_, ?_, ?_⟩
        · rw [hi11, hAcc_succ, if_pos hv', List.length_append, hi]; simp
        · rw [hT1, Slice.set_length]
        · rw [hi11, hT1, Slice.set_val_eq, take_set_succ' _ _ _ (by simpa [Slice.length] using hiT),
            List.map_append, hT, hAcc_succ, if_pos hv', List.map_append]
          simp [hx]
      · rename_i hv
        have hv' : ¬ f (2 * w) + 256 * f (2 * w + 1) < hashBound := by
          have : ¬ ((core.convert.num.FromU32U8.from i2) ||| i7).val < i8.val := hv
          rw [hw, hi8'] at this; unfold hashBound; omega
        try simp only [WP.spec_ok]
        refine ⟨hlt', hinv', ?_, trivial, ?_⟩
        · rw [hAcc_succ, if_neg hv', List.append_nil]; exact hi
        · rw [hAcc_succ, if_neg hv', List.append_nil]; exact hT
  · rename_i hge
    have hge' : T.length ≤ i.val := by
      have : ¬ i.val < (Slice.len T).val := hge
      rw [Slice.len_val] at this; omega
    try simp only [WP.spec_ok]
    exact ⟨by omega, trivial⟩

theorem h2p_loop (f : ℕ → ℕ) (K : ℕ) (n : ℕ) (c : List ℕ)
    (hc : hashToPoint n K f = some c) :
    ∀ (d w : ℕ) (r : shake.Shake256Reader) (T : Slice Std.I16)
      (block : Std.Array Std.U8 136#usize) (j i : Std.Usize), w + d = K → T.length = n →
      H2PInv f w r block j → i.val = (hAcc f w).length → (hAcc f w).length ≤ n →
      (T.val.take i.val).map (·.val) = (hAcc f w).map (fun x : ℕ => (x : ℤ)) →
      ∃ v, signing.hash_to_point_loop0 r T block j i = ok v ∧ v.length = n ∧
        v.val.map (·.val) = c.map fun x : ℕ => (x : ℤ) := by
  have hK : n ≤ (hAcc f K).length ∧ c = (hAcc f K).take n := by
    unfold hashToPoint at hc
    simp only at hc
    split_ifs at hc with hn
    cases hc
    exact ⟨hn, rfl⟩
  have fin : ∀ (w : ℕ) (T : Slice Std.I16) (i : Std.Usize), w ≤ K → T.length = n →
      i.val = (hAcc f w).length → (hAcc f w).length = n →
      (T.val.take i.val).map (·.val) = (hAcc f w).map (fun x : ℕ => (x : ℤ)) →
      T.val.map (·.val) = c.map fun x : ℕ => (x : ℤ) := by
    intro w T i hw hTl hi heq hT
    have hpre := hAcc_prefix f hw
    rw [hi, heq, List.take_of_length_le (by simp [Slice.length] at hTl; omega)] at hT
    rw [hT, hK.2, ← heq, ← List.prefix_iff_eq_take.1 hpre]
  intro d
  induction d with
  | zero =>
    intro w r T block j i hw hTl hinv hi hle hT
    simp only [Nat.add_zero] at hw
    subst hw
    obtain ⟨res, hres, hp⟩ := FalconQ64.Refine.exists_ok_of_spec
      (h2p_body f w r T block j i hinv hi (by omega) hT)
    cases res with
    | done T' =>
      obtain ⟨hn, hTT⟩ := hp
      rw [hTT] at hres
      refine ⟨T, ?_, hTl, fin w T i le_rfl hTl hi (by omega) hT⟩
      unfold signing.hash_to_point_loop0
      exact loop_done _ _ _ hres
    | cont x =>
      obtain ⟨r', T', b', j', i'⟩ := x
      exact absurd hK.1 (by have := hp.1; omega)
  | succ d ih =>
    intro w r T block j i hw hTl hinv hi hle hT
    obtain ⟨res, hres, hp⟩ := FalconQ64.Refine.exists_ok_of_spec
      (h2p_body f w r T block j i hinv hi (by omega) hT)
    cases res with
    | done T' =>
      obtain ⟨hn, hTT⟩ := hp
      rw [hTT] at hres
      refine ⟨T, ?_, hTl, fin w T i (by omega) hTl hi (by omega) hT⟩
      unfold signing.hash_to_point_loop0
      exact loop_done _ _ _ hres
    | cont x =>
      obtain ⟨r', T', b', j', i'⟩ := x
      obtain ⟨hlt, hinv', hi', hTl', hT'⟩ := hp
      obtain ⟨v, hv, hvl, hvv⟩ := ih (w + 1) r' T' b' j' i' (by omega) (by rw [hTl', hTl]) hinv' hi'
        (le_trans (hAcc_length_succ f w) (by omega)) hT'
      refine ⟨v, ?_, hvl, hvv⟩
      unfold signing.hash_to_point_loop0 at hv ⊢
      rw [loop_cont _ _ _ hres]
      exact hv

end HashToPoint

open falcon_scalar FalconQ64.Spec FalconQ64.Spec.SignLoop in
/-- **`hash_to_point_spec`**: on a reader that delivers the stream `f` and a target slice of
length `n`, if the first `K` words of `f` contain `n` accepted words (`< 5q`), `hash_to_point`
writes the first `n` of them reduced modulo `q` (`Spec.SignLoop.hashToPoint`). -/
theorem hash_to_point_spec (r : shake.Shake256Reader) (f : ℕ → ℕ)
    (hr : ∀ k, FalconQ64.Spec.DirectSigner.Streams k r f)
    (target : Slice Std.I16) (K : ℕ) (c : List ℕ) (hc : hashToPoint target.length K f = some c) :
    ∃ v : Slice Std.I16, signing.hash_to_point r target = ok v ∧ v.length = target.length ∧
      v.val.map (·.val) = c.map fun x : ℕ => (x : ℤ) := by
  have hinv : H2PInv f 0 r (Array.repeat 136#usize 0#u8) (Slice.len (Array.to_slice (Array.repeat 136#usize 0#u8))) := by
    have hl : (Slice.len (Array.to_slice (Array.repeat 136#usize 0#u8))).val = 136 := by
      simp [Array.to_slice]
    refine ⟨by rw [hl], by rw [hl], ?_, ?_⟩
    · rw [hl]; simp [prefixBytes]
    · intro k; rw [hl]
      have e : dropStream f (2 * 0 + (136 - 136)) = f := by funext i; simp [dropStream]
      rw [e]; exact hr k
  have h0 : (hAcc f 0).length = 0 := by simp [hAcc, hashCoeffs, prefixBytes, leWords]
  obtain ⟨v, hv, hvl, hvv⟩ := h2p_loop f K target.length c hc K 0 r target _ _ 0#usize (by omega) rfl hinv
    (by rw [h0]; rfl) (by omega) (by simp [hAcc, hashCoeffs, prefixBytes, leWords])
  exact ⟨v, by unfold signing.hash_to_point; simpa [lift] using hv, hvl, hvv⟩

end FalconQ64.Refine.StreamAux
