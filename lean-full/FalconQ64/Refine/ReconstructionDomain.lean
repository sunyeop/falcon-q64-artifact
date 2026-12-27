/-
Rust 359357a, src/mq2.rs and src/signing/mod.rs.

The last subtraction in mq2.sub is checked in the Aeneas model. Classify
the execution domain of the reconstruction separately from agreement with
the integer reference and from the explicit bad-center return.
-/
import FalconQ64.Refine.FullReconstruction

set_option autoImplicit false

namespace FalconQ64.Refine.ReconstructionDomain

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Output
open FalconQ64.Spec.Storage (signExtend)
open FalconQ64.Math.Output.Aux
open FalconQ64.Refine.Gram (u32_wsub_val u32_wadd_val)
open FalconQ64.Refine.DirectOutput.Aux

/-- For a 16-bit input word x and an already reduced word y the last
checked subtraction is defined precisely up to x = 18433 + y. -/
theorem sub_inner_domain (x y : ℕ) (hx : x < 2 ^ 16) (hy : y ≤ 18433) :
    wrapAdd 32 (wrapSub 32 y x) (18433 &&& (wrapSub 32 y x / 2 ^ 16)) ≤ 18433 ↔
      x ≤ 18433 + y := by
  unfold wrapSub wrapAdd
  simp only [show (2 : ℕ) ^ 32 = 4294967296 from rfl, show (2 : ℕ) ^ 16 = 65536 from rfl]
  by_cases h : x ≤ y
  · have he : (y + (4294967296 - x % 4294967296)) % 4294967296 = y - x := by omega
    rw [he, show (y - x) / 65536 = 0 by omega]
    simp only [Nat.and_zero]
    omega
  · have he : (y + (4294967296 - x % 4294967296)) % 4294967296 = 4294967296 + y - x := by omega
    rw [he, show (4294967296 + y - x) / 65536 = 65535 by omega,
      show (18433 &&& 65535 : ℕ) = 18433 by decide]
    omega

/-- Both cases of the extracted operation, including its error value. -/
theorem sub_status (x y : Std.U32) (hx : x.val < 2 ^ 16) (hy : y.val ≤ 18433) :
    (x.val ≤ 18433 + y.val → mq2.sub x y ⦃ r => r.val = mSub modP x.val y.val ⦄) ∧
    (18433 + y.val < x.val → mq2.sub x y = fail .integerOverflow) := by
  let d := core.num.U32.wrapping_sub y x
  have hs : (d >>> 16#i32) ⦃ i => i.val = d.val / 2 ^ 16 ⦄ := by
    step as ⟨i, hi, _⟩
    rw [hi, Nat.shiftRight_eq_div_pow]
  obtain ⟨i, hi, hiv⟩ := exists_ok_of_spec hs
  let u := core.num.U32.wrapping_add d (mq2.Q &&& i)
  have hu : u.val =
      wrapAdd 32 (wrapSub 32 y.val x.val) (18433 &&& (wrapSub 32 y.val x.val / 2 ^ 16)) := by
    unfold u
    rw [u32_wadd_val, UScalar.val_and, hiv, mq2Q]
    unfold d
    rw [u32_wsub_val]
  have hd : u.val ≤ mq2.Q.val ↔ x.val ≤ 18433 + y.val := by
    rw [hu, mq2Q]
    exact sub_inner_domain _ _ hx hy
  have heq : mq2.sub x y = UScalar.sub mq2.Q u := by
    unfold mq2.sub
    simp only [lift, bind_ok]
    rw [show (core.num.U32.wrapping_sub y x >>> 16#i32) = ok i from hi]
    simp only [bind_ok]
    rfl
  rw [heq]
  constructor
  · intro h
    apply WP.spec_mono (U32.sub_spec (hd.2 h))
    intro r hr
    rw [hr.1, hu, mq2Q]
    rfl
  · intro h
    rw [UScalar.sub, ite_eq_left (lt_of_not_ge (mt hd.mp (not_le_of_gt h)))]

private theorem sw_lt (x : ℤ) : sigWord x < 2 ^ 16 := by
  unfold sigWord asUnsigned
  omega

/-- The condition for one position of the two slices passed to sub_poly. -/
def entry (a b : List ℤ) (k : ℕ) : Prop :=
  sigWord (a.getD k 0) ≤ 18433 + sigWord (b.getD k 0)

/-- Word-level condition, after converting z and multiplying the residue of c. -/
def fits (z c : List ℤ) : Prop :=
  ∀ k < z.length, entry (signedToIntP z) (mulconst modP (signedToIntP c) 3) k

private theorem sub_step (a b : Slice Std.I16) (it : core.ops.range.Range Std.Usize)
    (ha : it.start.val < a.length) (hb : it.start.val < b.length) (hW : Wd 18433 (iv b.val))
    (hlt : it.start.val < it.end.val) :
    (entry (iv a.val) (iv b.val) it.start.val →
      ∃ it' a', mq2.sub_poly_loop.body b it a = ok (.cont (it', a')) ∧
        it'.end = it.end ∧ it'.start.val = it.start.val + 1 ∧ a'.length = a.length ∧
        iv a'.val = (iv a.val).set it.start.val (store (mSub modP
          (sigWord ((iv a.val).getD it.start.val 0)) (sigWord ((iv b.val).getD it.start.val 0))))) ∧
    (¬ entry (iv a.val) (iv b.val) it.start.val →
      mq2.sub_poly_loop.body b it a = fail .integerOverflow) := by
  obtain ⟨⟨o, it'⟩, hn, ho, hs, he⟩ :=
    exists_ok_of_spec (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
  change o = some it.start at ho
  subst o
  obtain ⟨u, hu, huv⟩ := exists_ok_of_spec (Slice.index_usize_spec a it.start ha)
  obtain ⟨x, hx, hxv⟩ := exists_ok_of_spec (mq2_word_val u)
  obtain ⟨v, hv, hvv⟩ := exists_ok_of_spec (Slice.index_usize_spec b it.start hb)
  obtain ⟨y, hy, hyv⟩ := exists_ok_of_spec (mq2_word_val v)
  have hbx := words_getD 18433 _ hW it.start.val (by rw [← len_iv]; exact hb)
  have hxe : sigWord ((iv a.val).getD it.start.val 0) = x.val := by
    rw [iv_getD a _ ha, ← huv, hxv]
  have hye : sigWord ((iv b.val).getD it.start.val 0) = y.val := by
    rw [iv_getD b _ hb, ← hvv, hyv]
  have hys : y.val ≤ 18433 := by rw [← hye]; exact (sw_nonneg _ hbx.1 hbx.2).1
  obtain ⟨hok, hfail⟩ := sub_status x y (by rw [hxv]; exact sw_lt _) hys
  have hbody : mq2.sub_poly_loop.body b it a = (do
      let r ← mq2.sub x y
      let s ← a.update it.start (UScalar.hcast .I16 (UScalar.cast .U16 r))
      ok (.cont (it', s))) := by
    unfold mq2.sub_poly_loop.body
    rw [hn, bind_ok]
    change Aeneas.Std.bind (Slice.index_usize a it.start) _ = _
    simp only [hu, hx, hv, hy, bind_ok, lift]
  unfold entry
  rw [hbody, hxe, hye]
  constructor
  · intro h
    obtain ⟨r, hr, hrv⟩ := exists_ok_of_spec (hok h)
    obtain ⟨a', ha', hev⟩ := exists_ok_of_spec
      (Slice.update_spec a it.start (UScalar.hcast .I16 (UScalar.cast .U16 r)) ha)
    refine ⟨it', a', ?_, he, hs, by simp [hev], ?_⟩
    · simp only [hr, ha', bind_ok]
    · rw [hev, Slice.set_val_eq, iv_set, store_val, hrv]
  · intro h
    rw [hfail (lt_of_not_ge h), bind_fail]

/-- Success of sub_poly on the full domain of its checked subtraction.
No pointwise bound on the signed input a is needed beyond its type. -/
theorem sub_poly_ok (a b : Slice Std.I16) (hl : a.length = b.length)
    (hw : Wd 18433 (iv b.val)) (h : ∀ k < a.length, entry (iv a.val) (iv b.val) k) :
    ∃ r, mq2.sub_poly a b = ok r ∧ iv r.val = subPoly modP (iv a.val) (iv b.val) := by
  have hs := map_loop_full (fun it d => mq2.sub_poly_loop.body b it d)
    (fun k x => store (mSub modP (sigWord x) (sigWord ((iv b.val).getD k 0))))
    (fun k x => k < b.length ∧ sigWord x ≤ 18433 + sigWord ((iv b.val).getD k 0))
    (fun it d hend hP => by
      by_cases hlt : it.start.val < it.end.val
      · obtain ⟨it', d', he, hi, hj, hlen, hv⟩ := (sub_step d b it
          (hlt.trans_le hend) (hP hlt).1 hw hlt).1 (hP hlt).2
        rw [he, WP.spec_ok]
        exact ⟨hi, hj, hlt, hlen, hv⟩
      · exact mq2_sub_body b (fun k hk => words_getD 18433 _ hw k (by rw [← len_iv]; exact hk))
          it d hend (fun h' => (hlt h').elim) (fun h' => (hlt h').elim))
    a (fun k hk => ⟨by omega, h k hk⟩)
  unfold mq2.sub_poly mq2.sub_poly_loop
  obtain ⟨r, hr, _, hv⟩ := exists_ok_of_spec hs
  refine ⟨r, hr, ?_⟩
  rw [hv, zip_spec_aux a b hl (fun x y => store (mSub modP (sigWord x) (sigWord y)))]
  rfl

private theorem sub_loop_fail (b : Slice Std.I16) (hw : Wd 18433 (iv b.val))
    (fuel : ℕ) (a : Slice Std.I16) (it : core.ops.range.Range Std.Usize)
    (ha : it.end.val ≤ a.length) (hb : it.end.val ≤ b.length)
    (hrem : it.end.val - it.start.val ≤ fuel)
    (hbad : ∃ k, it.start.val ≤ k ∧ k < it.end.val ∧ ¬ entry (iv a.val) (iv b.val) k) :
    mq2.sub_poly_loop it a b = fail .integerOverflow := by
  induction fuel generalizing a it with
  | zero => obtain ⟨k, hk, hk', _⟩ := hbad; omega
  | succ fuel ih =>
    obtain ⟨k, hk, hk', hn⟩ := hbad
    obtain ⟨hok, hfail⟩ := sub_step a b it (by omega) (by omega) hw (by omega)
    by_cases hs : entry (iv a.val) (iv b.val) it.start.val
    · obtain ⟨it', a', he, hi, hj, hl, hv⟩ := hok hs
      have hne : it.start.val ≠ k := by intro h; exact hn (h ▸ hs)
      have hn' : ¬ entry (iv a'.val) (iv b.val) k := by
        unfold entry at hn ⊢
        rw [hv, List.getD_eq_getElem?_getD, List.getElem?_set]
        rw [List.getD_eq_getElem?_getD] at hn
        split_ifs <;> first | exact hn | omega
      have ht := ih a' it' (by rw [hi, hl]; exact ha) (by rw [hi]; exact hb) (by rw [hi]; omega)
        ⟨k, by omega, by rw [hi]; exact hk', hn'⟩
      unfold mq2.sub_poly_loop at ht ⊢
      rw [loop.eq_1]
      simp only [he, bind_ok]
      exact ht
    · unfold mq2.sub_poly_loop
      rw [loop.eq_1]
      simp only [hfail hs, bind_fail]

/-- A violated condition at any index of otherwise well-sized slices
causes an arithmetic error. The same error occurs if a previous index
already violates its condition. -/
theorem sub_poly_fail (a b : Slice Std.I16) (hl : a.length = b.length)
    (hw : Wd 18433 (iv b.val)) (h : ¬ ∀ k < a.length, entry (iv a.val) (iv b.val) k) :
    mq2.sub_poly a b = fail .integerOverflow := by
  obtain ⟨k, hk⟩ := not_forall.mp h
  obtain ⟨hlt, he⟩ := not_imp.mp hk
  unfold mq2.sub_poly
  exact sub_loop_fail b hw a.length a _ (by simp) (by simp [hl])
    (by simp) ⟨k, by simp, by simpa using hlt, he⟩

/-- The actual second operand of sub_poly, after signed_to_int and mulconst. -/
def scaled (c : List ℤ) (k : ℕ) : ℤ := (mulconst modP (signedToIntP c) 3).getD k 0

theorem scaled_range (c : List ℤ) (k : ℕ) (hk : k < c.length) :
    1 ≤ scaled c k ∧ scaled c k ≤ 18433 := by
  have hc : Canon 18433 (mulconst modP (signedToIntP c) 3) := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
    have h : mmul modP (sigWord u) (mmul modP 3 modP.R2) ≤ 18433 :=
      mmul_le modP (by norm_num) (by norm_num) _ _
    rw [store_of _ (by omega)]
    have h1 : 1 ≤ mmul modP (sigWord u) (mmul modP 3 modP.R2) := Nat.le_add_left _ _
    omega
  exact canon_getD 18433 _ hc k (by simpa [mulconst, signedToIntP] using hk)

/-- For the signer's two centered polynomials, the positive representative
of 3c mod 18433 is given by one adjustment. -/
theorem scaled_center (c : List ℤ) (hc : ∀ x ∈ c, |x| ≤ 6144) (k : ℕ) (hk : k < c.length) :
    scaled c k = if 0 < c.getD k 0 then 3 * c.getD k 0 else 18433 + 3 * c.getD k 0 := by
  obtain ⟨_, hcanon, hres⟩ := signedToIntP_spec c (fun x hx => by have := hc x hx; omega)
  obtain ⟨_, _, hmul⟩ := mulconst3_spec modP (.inr rfl) _ hcanon
  have he : ((scaled c k : ℤ) : ZMod 18433) = ((3 * c.getD k 0 : ℤ) : ZMod 18433) := by
    rw [Int.cast_mul, Int.cast_ofNat]
    exact (hmul k).trans (by rw [hres])
  rw [ZMod.intCast_eq_intCast_iff'] at he
  have hr := scaled_range c k hk
  have h := abs_le.mp ((mem_iff_getD c _).mp hc k hk)
  split <;> omega

/-- The checked domain in original signed coordinates. In particular the
negative endpoint is inclusive and the upper threshold depends on c. -/
theorem fits_iff (z c : List ℤ) (hl : z.length = c.length) (hz : Math.Output.I16 z) :
    fits z c ↔ ∀ k < z.length,
      -18433 ≤ z.getD k 0 ∧ z.getD k 0 ≤ 18433 + scaled c k := by
  unfold fits
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have hzi := (mem_iff_getD z _).mp hz k hk
  have hy := scaled_range c k (by omega)
  have hword := (sw_nonneg (scaled c k) (by omega) hy.2).2
  have hget : (signedToIntP z).getD k 0 = toRes modP (z.getD k 0) := by
    simp [signedToIntP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  change sigWord ((signedToIntP z).getD k 0) ≤ 18433 + sigWord (scaled c k) ↔ _
  rw [hget, sigWord_toRes_modP _ hzi.1 hzi.2]
  unfold signedToMod
  split_ifs <;> omega

/-- An input-independent sufficient condition for the checked code,
slightly wider than the domain used in the integer coupling. -/
theorem fits_of_bounds (z c : List ℤ) (hl : z.length = c.length)
    (hz : ∀ x ∈ z, -18433 ≤ x ∧ x ≤ 18434) : fits z c := by
  apply (fits_iff z c hl (fun x hx => by have := hz x hx; omega)).mpr
  intro k hk
  have hi := (mem_iff_getD z _).mp hz k hk
  have hy := scaled_range c k (by omega)
  omega

theorem not_fits_of_below (z c : List ℤ) (hl : z.length = c.length) (hz : Math.Output.I16 z)
    (h : ∃ x ∈ z, x < -18433) : ¬ fits z c := by
  intro hs
  have hlow : ∀ x ∈ z, -18433 ≤ x := (mem_iff_getD z _).mpr fun k hk =>
    ((fits_iff z c hl hz).mp hs k hk).1
  obtain ⟨x, hx, hlt⟩ := h
  exact (not_le_of_gt hlt) (hlow x hx)

theorem not_fits_exceptional (z c : List ℤ) (hl : z.length = c.length)
    (h : ¬ fits z c) : ∃ x ∈ z, 18433 < |x| := by
  by_contra! hsmall
  exact h (fits_of_bounds z c hl (fun x hx => by have := abs_le.mp (hsmall x hx); omega))

/-- The only extra range condition needed by reduced_difference for
termination with ok is the checked subtraction. The other operations
preserve the slice lengths and produce bounded words. -/
theorem reduced_difference_status (z c : Slice Std.I16) (key : Slice Std.U8) (t : Slice Std.I16)
    (hn : z.length = 512 ∨ z.length = 1024)
    (hl : c.length = z.length ∧ t.length = z.length ∧ z.length ≤ key.length) :
    (fits (iv z.val) (iv c.val) → signing.reduced_difference z c key t ⦃ r =>
      iv r.1.val = reducedDifference (iv z.val) (iv c.val)
        (keyWordsP (((bytesOf key.val).take z.length).map (signExtend 8))) ∧
      r.1.length = z.length ∧
        r.2.1.length = z.length ∧ r.2.2.length = z.length ⦄) ∧
    (¬ fits (iv z.val) (iv c.val) → signing.reduced_difference z c key t = fail .integerOverflow) := by
  obtain ⟨c1, hc1, hc1v, hc1l⟩ := mq2_sti_spec' c
  obtain ⟨c2, hc2, hc2v⟩ := mq2_mc_spec' c1
  obtain ⟨z1, hz1, hz1v, hz1l⟩ := mq2_sti_spec' z
  have hc2l : c2.length = z.length := by
    rw [len_iv, hc2v, hc1v]
    simp only [mulconst, signedToIntP, List.length_map, ← len_iv, hl.1]
  have hWc2 : Wd 18433 (iv c2.val) := by
    rw [hc2v]
    exact Wd_mulconst modP (by norm_num) (by norm_num) _ _
  have he : (∀ k < z1.length, entry (iv z1.val) (iv c2.val) k) ↔ fits (iv z.val) (iv c.val) := by
    rw [hz1l, len_iv z, hz1v, hc2v, hc1v]
    rfl
  unfold signing.reduced_difference
  simp only [hc1, hc2, hz1, bind_ok]
  constructor
  · intro h
    obtain ⟨z2, hz2, hz2v⟩ := sub_poly_ok z1 c2 (hz1l.trans hc2l.symm) hWc2 (he.mpr h)
    have hz2l : z2.length = z.length := by
      rw [len_iv, hz2v]
      simp [subPoly, ← len_iv, hz1l, hc2l]
    have hWz2 : Wd 18433 (iv z2.val) := by
      rw [hz2v]
      exact Wd_subPoly modP (by norm_num) (by norm_num) _ _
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
    simp only [hz2, hz3, hc3, hc4, hz4, bind_ok, WP.spec_ok]
    refine ⟨?_, hz4l, hc2l, hc4l⟩
    rw [hz4v, hz3v, hz2v, hz1v, hc2v, hc1v, hc4v, hc3v]
    rfl
  · intro h
    rw [sub_poly_fail z1 c2 (hz1l.trans hc2l.symm) hWc2 (mt he.mp h), bind_fail]

set_option maxHeartbeats 10000000 in
/-- The exact successful-termination condition for reconstruction. When
it holds we get the complete word-level contract, including the gate.
Agreement with the integer reference is a separate result on regular paths. -/
theorem reconstruct_candidate_status (degree : scalar.Degree) (pub : Slice Std.U8)
    (fb bFb : Slice Std.U8) (target cf ncf z0 z1 scr : Slice Std.I16) (hW : List ℕ) (n : ℕ)
    (f bigF : List ℤ)
    (hn : n = degreeN (FalconQ64.Refine.specDegree degree))
    (hpub : bytesOf pub.val = hW.flatMap Storage.hCell)
    (hWr : hW.length = n ∧ ∀ w ∈ hW, 1 ≤ w ∧ w ≤ 12289)
    (hlen : n ≤ fb.length ∧ n ≤ bFb.length ∧ target.length = n ∧ cf.length = n ∧
      ncf.length = n ∧ z0.length = n ∧ z1.length = n ∧ scr.length = n)
    (hkey : ((bytesOf fb.val).take n).map (signExtend 8) = f ∧
      ((bytesOf bFb.val).take n).map (signExtend 8) = bigF)
    (htarget : Wd 12289 (iv target.val)) :
    let valid := fits (iv z0.val) (iv ncf.val) ∧ fits (iv z1.val) (iv cf.val)
    (valid → signing.reconstruct_candidate degree pub fb bFb target cf ncf z0 z1 scr ⦃ r =>
      r.1 = candidateAccepted (FalconQ64.Refine.specDegree degree) (iv r.2.2.2.1.val)
        (iv r.2.2.2.2.1.val) ∧
      (iv r.2.2.2.1.val, iv r.2.2.2.2.1.val) = reconstructWords hW (keyWordsP f) (keyWordsP bigF)
        (iv target.val) (iv cf.val) (iv ncf.val) (iv z0.val) (iv z1.val) ∧
      r.2.1.length = n ∧ r.2.2.1.length = n ∧ r.2.2.2.2.2.length = n ⦄) ∧
    (¬ valid → signing.reconstruct_candidate degree pub fb bFb target cf ncf z0 z1 scr =
      fail .integerOverflow) := by
  dsimp only
  obtain ⟨hfl, hbFl, htl, hcfl, hncfl, hz0l, hz1l, hscl⟩ := hlen
  have hn' : n = 512 ∨ n = 1024 := hn ▸ degN degree
  have hk0 : ((bytesOf fb.val).take z0.length).map (signExtend 8) = f := by rw [hz0l]; exact hkey.1
  have hk1 : ((bytesOf bFb.val).take z1.length).map (signExtend 8) = bigF := by rw [hz1l]; exact hkey.2
  unfold signing.reconstruct_candidate
  obtain ⟨r0, f0⟩ := reduced_difference_status z0 ncf fb scr (by rw [hz0l]; exact hn')
    ⟨by omega, by omega, by omega⟩
  by_cases h0 : fits (iv z0.val) (iv ncf.val)
  case neg =>
    refine ⟨fun h => (h0 h.1).elim, fun _ => ?_⟩
    rw [f0 h0, bind_fail]
  obtain ⟨⟨u0, ncf1, t1⟩, hr0, hu0, hu0l, hncf1l, ht1l⟩ := exists_ok_of_spec (r0 h0)
  simp only at hu0 hu0l hncf1l ht1l
  simp only [hr0, bind_ok]
  obtain ⟨r1, f1⟩ := reduced_difference_status z1 cf bFb t1 (by rw [hz1l]; exact hn')
    ⟨by omega, by omega, by omega⟩
  by_cases h1 : fits (iv z1.val) (iv cf.val)
  case neg =>
    refine ⟨fun h => (h1 h.2).elim, fun _ => ?_⟩
    change Aeneas.Std.bind (signing.reduced_difference z1 cf bFb t1) _ = _
    rw [f1 h1, bind_fail]
  refine ⟨fun _ => ?_, fun h => (h ⟨h0, h1⟩).elim⟩
  step with r1 h1 as ⟨u1, cf1, c1, hu1, hu1l, hcf1l, hc1l⟩
  rw [hk0] at hu0
  rw [hk1] at hu1
  have hWu0 : Wd 18433 (iv u0.val) := by
    rw [hu0]; exact Wd_mulNtt modP (by norm_num [modP]) (by norm_num [modP]) _ _
  have hWu1 : Wd 18433 (iv u1.val) := by
    rw [hu1]; exact Wd_mulNtt modP (by norm_num [modP]) (by norm_num [modP]) _ _
  step with mq2_add_t u1 u0 (by omega) hWu1 hWu0 as ⟨z12, hz12⟩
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

/-- A bad-center return skips reconstruction. Only an actual candidate
has to satisfy the checked subtraction domain. -/
def pairFits (o : Option Unit) (z0 z1 cf ncf : List ℤ) : Prop :=
  o = some () → fits z0 ncf ∧ fits z1 cf

/-- A total classification conditional on the traversal returning a pair,
including an explicit bad-center return. A valid pair gives precisely the
ordinary word-level outcome, an invalid pair gives a checked Aeneas failure. -/
theorem sample_candidate_status (key : signing.SigningKey) (t : Storage.ExpandedKey) (hin : Storage.InRange t)
    (hv : KeyView key t) (hraw : FalconQ64.Refine.RawFG key t)
    (b : signing.AttemptBuffers) (sampler : shake.Shake256Reader)
    (hlen : b.target.length = t.n ∧ b.cf.length = t.n ∧ b.ncf.length = t.n ∧ b.z0.length = t.n ∧
      b.z1.length = t.n ∧ b.scratch.length = t.n)
    (htarget : Wd 12289 (iv b.target.val))
    (o : Option Unit) (w0 w1 : Slice Std.I16) (buffers' : Slice signing.fixed.TreeWord)
    (sampler' : shake.Shake256Reader)
    (hpair : signing.sample_pair key b.ncf b.cf b.words sampler = ok (o, w0, w1, buffers', sampler'))
    (hwlen : w0.length = t.n ∧ w1.length = t.n)
    (salt : List ℕ) :
    let valid := pairFits o (iv w0.val) (iv w1.val) (iv b.cf.val) (iv b.ncf.val)
    (valid → signing.sample_candidate key b sampler ⦃ v =>
      v.2.2.2 = sampler' ∧
      codeOutcome' t.logn salt v.1 (iv v.2.1.z1.val) =
        candidateOutcome t salt (iv b.target.val) (iv b.cf.val) (iv b.ncf.val)
          (o.map fun _ => (iv w0.val, iv w1.val)) ∧
      v.2.1.z0.length = t.n ∧ v.2.1.z1.length = t.n ∧ v.2.1.scratch.length = t.n ∧
      v.2.1.salt = b.salt ∧ v.2.1.target = b.target ∧ v.2.1.cf.length = t.n ∧
      v.2.1.ncf.length = t.n ∧ v.2.1.words = buffers' ∧ (∀ x, v.2.2.1 x = x) ⦄) ∧
    (¬ valid → signing.sample_candidate key b sampler = fail .integerOverflow) := by
  dsimp only [pairFits]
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
  have hdeg : degreeN (specDegree key.degree) = t.n := by
    rw [hvd]; unfold Storage.ExpandedKey.n Storage.degreeOf
    rcases hlogn with h | h <;> simp [h, degreeN]
  cases o with
  | none =>
    refine ⟨fun _ => ?_, fun h => (h (by simp)).elim⟩
    show WP.spec (ok _) _
    rw [WP.spec_ok]
    refine ⟨rfl, ?_, hwlen.1, hwlen.2, hscl, rfl, rfl, hcfl, hncfl, rfl, fun _ => rfl⟩
    rfl
  | some u =>
    have hhr' : ∀ w ∈ t.h, 1 ≤ w ∧ w ≤ 12289 := hhr
    obtain ⟨rok, rfail⟩ := reconstruct_candidate_status key.degree key.h key.f key.big_f b.target b.cf b.ncf w0 w1 b.scratch t.h
      t.n t.f t.bigF hdeg.symm hvh ⟨hhl, hhr'⟩
      ⟨hfl', hFl', htl, hcfl, hncfl, hwlen.1, hwlen.2, hscl⟩ ⟨hkf, hkF⟩
      htarget
    constructor
    case right =>
      intro h
      change Aeneas.Std.bind (signing.reconstruct_candidate key.degree key.h key.f key.big_f
        b.target b.cf b.ncf w0 w1 b.scratch) _ = _
      rw [rfail (fun hs => h (fun _ => hs)), bind_fail]
    intro h
    step with rok (h (by cases u; rfl)) as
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

/-- A computation returning a value is equivalent to the signed-domain
test. Aeneas integer overflow is exactly the alternative, so no other
failure or divergence remains after the traversal has returned. -/
theorem sample_candidate_execution_iff (key : signing.SigningKey) (t : Storage.ExpandedKey) (hin : Storage.InRange t)
    (hv : KeyView key t) (hraw : FalconQ64.Refine.RawFG key t)
    (b : signing.AttemptBuffers) (sampler : shake.Shake256Reader)
    (hlen : b.target.length = t.n ∧ b.cf.length = t.n ∧ b.ncf.length = t.n ∧ b.z0.length = t.n ∧
      b.z1.length = t.n ∧ b.scratch.length = t.n)
    (htarget : Wd 12289 (iv b.target.val))
    (o : Option Unit) (w0 w1 : Slice Std.I16) (buffers' : Slice signing.fixed.TreeWord)
    (sampler' : shake.Shake256Reader)
    (hpair : signing.sample_pair key b.ncf b.cf b.words sampler = ok (o, w0, w1, buffers', sampler'))
    (hwlen : w0.length = t.n ∧ w1.length = t.n) :
    let valid := pairFits o (iv w0.val) (iv w1.val) (iv b.cf.val) (iv b.ncf.val)
    ((∃ r, signing.sample_candidate key b sampler = ok r) ↔ valid) ∧
    (signing.sample_candidate key b sampler = fail .integerOverflow ↔ ¬ valid) := by
  obtain ⟨hyes, hno⟩ := sample_candidate_status
    key t hin hv hraw b sampler hlen htarget o w0 w1 buffers' sampler' hpair hwlen []
  by_cases h : pairFits o (iv w0.val) (iv w1.val) (iv b.cf.val) (iv b.ncf.val)
  · obtain ⟨r, hr, _⟩ := exists_ok_of_spec (hyes h)
    simp [hr, h]
  · simp [hno h, h]

theorem pairFits_signed (o : Option Unit) (w0 w1 cf ncf : Slice Std.I16)
    (h0 : w0.length = ncf.length) (h1 : w1.length = cf.length) :
    pairFits o (iv w0.val) (iv w1.val) (iv cf.val) (iv ncf.val) ↔
      (o = some () →
        (∀ k < w0.length, -18433 ≤ (iv w0.val).getD k 0 ∧
          (iv w0.val).getD k 0 ≤ 18433 + scaled (iv ncf.val) k) ∧
        (∀ k < w1.length, -18433 ≤ (iv w1.val).getD k 0 ∧
          (iv w1.val).getD k 0 ≤ 18433 + scaled (iv cf.val) k)) := by
  unfold pairFits
  rw [fits_iff _ _ (by rw [← len_iv, ← len_iv, h0]) (I16_iv _),
    fits_iff _ _ (by rw [← len_iv, ← len_iv, h1]) (I16_iv _), ← len_iv, ← len_iv]

/-- The strict subset of large-coordinate histories that cause a checked
failure is empty on the whole input-independent closed interval. -/
theorem pairFits_of_bounds (o : Option Unit) (z0 z1 cf ncf : List ℤ)
    (h0 : z0.length = ncf.length) (h1 : z1.length = cf.length)
    (hb : o = some () → ∀ x ∈ z0 ++ z1, -18433 ≤ x ∧ x ≤ 18434) :
    pairFits o z0 z1 cf ncf := fun ho =>
  ⟨fits_of_bounds _ _ h0 (fun x hx => hb ho x (List.mem_append.mpr (.inl hx))),
    fits_of_bounds _ _ h1 (fun x hx => hb ho x (List.mem_append.mpr (.inr hx)))⟩

theorem not_pairFits_exceptional (o : Option Unit) (z0 z1 cf ncf : List ℤ)
    (h0 : z0.length = ncf.length) (h1 : z1.length = cf.length)
    (h : ¬ pairFits o z0 z1 cf ncf) :
    o = some () ∧ ∃ x ∈ z0 ++ z1, 18433 < |x| := by
  obtain ⟨ho, hf⟩ := not_imp.mp h
  refine ⟨ho, ?_⟩
  by_contra! hsmall
  exact hf (pairFits_of_bounds o z0 z1 cf ncf h0 h1
    (fun _ x hx => by have := abs_le.mp (hsmall x hx); omega) ho)

/-- This implication is deterministic for the supplied buffers. It does
not assert that any such history occurs under a prepared signing key. -/
theorem sample_candidate_of_below (key : signing.SigningKey) (t : Storage.ExpandedKey) (hin : Storage.InRange t)
    (hv : KeyView key t) (hraw : FalconQ64.Refine.RawFG key t)
    (b : signing.AttemptBuffers) (sampler : shake.Shake256Reader)
    (hlen : b.target.length = t.n ∧ b.cf.length = t.n ∧ b.ncf.length = t.n ∧ b.z0.length = t.n ∧
      b.z1.length = t.n ∧ b.scratch.length = t.n)
    (htarget : Wd 12289 (iv b.target.val))
    (o : Option Unit) (w0 w1 : Slice Std.I16) (buffers' : Slice signing.fixed.TreeWord)
    (sampler' : shake.Shake256Reader)
    (hpair : signing.sample_pair key b.ncf b.cf b.words sampler = ok (o, w0, w1, buffers', sampler'))
    (hwlen : w0.length = t.n ∧ w1.length = t.n)
    (ho : o = some ()) (h : ∃ x ∈ iv w0.val ++ iv w1.val, x < -18433) :
    signing.sample_candidate key b sampler = fail .integerOverflow := by
  apply (sample_candidate_execution_iff
    key t hin hv hraw b sampler hlen htarget o w0 w1 buffers' sampler' hpair hwlen).2.mpr
  intro hp
  obtain ⟨x, hx, hlt⟩ := h
  rcases List.mem_append.mp hx with h0 | h1
  · exact not_fits_of_below _ _ (by rw [← len_iv, ← len_iv, hwlen.1, hlen.2.2.1])
      (I16_iv _) ⟨x, h0, hlt⟩ (hp ho).1
  · exact not_fits_of_below _ _ (by rw [← len_iv, ← len_iv, hwlen.2, hlen.2.1])
      (I16_iv _) ⟨x, h1, hlt⟩ (hp ho).2

theorem sample_candidate_nonreturn_exceptional (key : signing.SigningKey) (t : Storage.ExpandedKey) (hin : Storage.InRange t)
    (hv : KeyView key t) (hraw : FalconQ64.Refine.RawFG key t)
    (b : signing.AttemptBuffers) (sampler : shake.Shake256Reader)
    (hlen : b.target.length = t.n ∧ b.cf.length = t.n ∧ b.ncf.length = t.n ∧ b.z0.length = t.n ∧
      b.z1.length = t.n ∧ b.scratch.length = t.n)
    (htarget : Wd 12289 (iv b.target.val))
    (o : Option Unit) (w0 w1 : Slice Std.I16) (buffers' : Slice signing.fixed.TreeWord)
    (sampler' : shake.Shake256Reader)
    (hpair : signing.sample_pair key b.ncf b.cf b.words sampler = ok (o, w0, w1, buffers', sampler'))
    (hwlen : w0.length = t.n ∧ w1.length = t.n)
    (h : ¬ ∃ r, signing.sample_candidate key b sampler = ok r) :
    signing.sample_candidate key b sampler = fail .integerOverflow ∧
      o = some () ∧ ∃ x ∈ iv w0.val ++ iv w1.val, 18433 < |x| := by
  have hs := sample_candidate_execution_iff
    key t hin hv hraw b sampler hlen htarget o w0 w1 buffers' sampler' hpair hwlen
  have hn := mt hs.1.mpr h
  exact ⟨hs.2.mpr hn, not_pairFits_exceptional _ _ _ _ _
    (by rw [← len_iv, ← len_iv, hwlen.1, hlen.2.2.1])
    (by rw [← len_iv, ← len_iv, hwlen.2, hlen.2.1]) hn⟩

end FalconQ64.Refine.ReconstructionDomain
