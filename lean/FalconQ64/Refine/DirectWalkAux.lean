/-
Helpers of `Refine.DirectWalk` that do not depend on the walk itself; the per-word facts come
from `Refine.FixedLimb`.

* bit reversal: the loop of `reverse_low_bits` (the leaf position of `walk_bottom`);
* coordinates of the leaves of a driven subtree (pairwise distinct);
* the zero split (first path of the right tree): the machine split of the zero polynomial is zero;
* congruence of the machine operations of `Spec.Fixed` (they read their inputs only below the
  polynomial size);
* reading the leaf and node cells of the key bytes (`KeyView`): `leaf_inv`, `gamma_cells`,
  `node_multipliers_spec`.
-/
import FalconQ64.Spec.DirectCode
import FalconQ64.Refine.FixedLimb
import FalconQ64.Math.Walk
import FalconQ64.Math.WordRange
import FalconQ64.Math.Gram

open Aeneas Aeneas.Std Result

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace FalconQ64.Refine.DirectWalkAux
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Spec.DirectSigner (KeyView resOf bytesOf)
open FalconQ64.Refine.FixedLimb (twVal twAt)
open FalconQ64.Spec.Storage (ExpandedKey InRange)

/-! ### Bit reversal (`reverse_low_bits`) -/

/-- One more bit: `rev_{b+1}(x) = 2 rev_b(x) + bit_b(x)` (the step of the loop of
`reverse_low_bits`). -/
theorem bitRev_succ (b x : ℕ) : KeyDomain.bitRev (b + 1) x = 2 * KeyDomain.bitRev b x + x / 2 ^ b % 2 := by
  induction b generalizing x with
  | zero => simp [KeyDomain.bitRev]
  | succ b ih =>
    rw [show KeyDomain.bitRev (b + 1 + 1) x = (x % 2) * 2 ^ (b + 1) + KeyDomain.bitRev (b + 1) (x / 2) from rfl,
      ih (x / 2), show KeyDomain.bitRev (b + 1) x = (x % 2) * 2 ^ b + KeyDomain.bitRev b (x / 2) from rfl,
      Nat.div_div_eq_div_mul, ← pow_succ']
    ring

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]

theorem usize_size_ge : 2 ^ 32 ≤ Usize.size := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]

/-- Rust `reverse_low_bits(x, count)`: the low `count` bits of `x` reversed (`KeyDomain.bitRev`). -/
theorem reverse_low_bits_spec (x count : Std.Usize) (hc : count.val ≤ 16) :
    signing.reverse_low_bits x count ⦃ r => r.val = KeyDomain.bitRev count.val x.val ⦄ := by
  have hus := usize_size_ge
  have hnb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  unfold signing.reverse_low_bits signing.reverse_low_bits_loop
  apply loop.spec_decr_nat (fun q => count.val - q.2.val)
    (fun q => q.2.val ≤ count.val ∧ q.1.val = KeyDomain.bitRev q.2.val x.val)
  · rintro ⟨r, b⟩ ⟨hb, hr⟩
    simp only at hb hr ⊢
    unfold signing.reverse_low_bits_loop.body
    by_cases hlt : b.val < count.val
    · have hlt' : b < count := hlt
      simp only [hlt', ↓reduceIte]
      have hrl : r.val < 2 ^ b.val := by rw [hr]; exact FalconQ64.Math.Gram.bitRev_lt _ _
      have hr16 : r.val < 2 ^ 16 := lt_of_lt_of_le hrl (Nat.pow_le_pow_right (by norm_num) (by omega))
      step*
      refine ⟨by omega, ?_, by omega⟩
      rw [r1_post, b1_post, bitRev_succ, ← hr]
      have hi2 : i2.val = x.val / 2 ^ b.val % 2 := by
        rw [i2_post, UScalar.val_and, i1_post, Nat.shiftRight_eq_div_pow,
          show (1#usize : Std.Usize).val = 2 ^ 1 - 1 by simp, Nat.and_two_pow_sub_one_eq_mod]
      have hi : i.val = r.val * 2 ^ 1 := by
        rw [i_post, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      have hor := Nat.shiftLeft_add_eq_or_of_lt (show x.val / 2 ^ b.val % 2 < 2 ^ 1 by omega) r.val
      rw [Nat.shiftLeft_eq] at hor
      rw [UScalar.val_or, hi, hi2, show 2 * r.val = r.val * 2 ^ 1 by ring, ← hor]
    · have hlt' : ¬ b < count := hlt
      simp only [hlt', ↓reduceIte, WP.spec_ok]
      rw [hr, show b.val = count.val by omega]
  · exact ⟨by simp, by simp [KeyDomain.bitRev]⟩

/-- The two children of position `q` one level down: `rev_{L+1}(2q) = rev_L(q)`,
`rev_{L+1}(2q+1) = 2^L + rev_L(q)`. -/
theorem bitRev_children (L q : ℕ) :
    KeyDomain.bitRev (L + 1) (2 * q) = KeyDomain.bitRev L q ∧
      KeyDomain.bitRev (L + 1) (2 * q + 1) = 2 ^ L + KeyDomain.bitRev L q := by
  constructor
  · show (2 * q % 2) * 2 ^ L + KeyDomain.bitRev L (2 * q / 2) = _
    rw [show 2 * q % 2 = 0 by omega, show 2 * q / 2 = q by omega]; simp
  · show ((2 * q + 1) % 2) * 2 ^ L + KeyDomain.bitRev L ((2 * q + 1) / 2) = _
    rw [show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1) / 2 = q by omega]; simp

/-! ### Coordinates of the leaves of a driven subtree -/

theorem driveTree_coords {α σ : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (draw : σ → ℕ → α → Draw σ) (k : ℕ) :
    ∀ (d p : ℕ) (t : WalkPoly α) (s s' : σ) (out : SubOut α) (zs : List ℤ),
      driveTree A n tree res draw k d p t s = .ok out zs s' →
      ∀ v ∈ out.visits, ∃ q, p * 2 ^ k ≤ q ∧ q < (p + 1) * 2 ^ k ∧
        (v.coord = leafCoord n q ∨ v.coord = leafCoord n q + n / 2) := by
  induction k with
  | zero =>
    intro d p t s s' out zs h
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    split at h <;> try (simp at h; done)
    cases h
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨p, by simp, by simp, Or.inl rfl⟩
    · exact ⟨p, by simp, by simp, Or.inr rfl⟩
  | succ k ih =>
    intro d p t s s' out zs h
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    rename_i R zR s1 hR
    split at h <;> try (simp at h; done)
    rename_i L zL s2 hL
    cases h
    intro v hv
    have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    simp only [List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨q, h1, h2, h3⟩ := ih _ _ _ _ _ _ _ hR v hv
      refine ⟨q, ?_, ?_, h3⟩ <;> rw [e2] <;> nlinarith
    · obtain ⟨q, h1, h2, h3⟩ := ih _ _ _ _ _ _ _ hL v hv
      refine ⟨q, ?_, ?_, h3⟩ <;> rw [e2] <;> nlinarith

/-- Leaf coordinates of distinct leaf positions are distinct (`n/2 = 2^L` leaves). -/
theorem coord_ne (n L : ℕ) (hL : leafLevel n = L) (hn2 : n / 2 = 2 ^ L) (q q' : ℕ) (hq : q < 2 ^ L)
    (hq' : q' < 2 ^ L) (hne : q ≠ q') (c c' : ℕ)
    (hc : c = leafCoord n q ∨ c = leafCoord n q + n / 2)
    (hc' : c' = leafCoord n q' ∨ c' = leafCoord n q' + n / 2) :
    c ≠ c' := by
  have b1 : leafCoord n q < 2 ^ L := by unfold leafCoord; rw [hL]; exact FalconQ64.Math.Gram.bitRev_lt _ _
  have b2 : leafCoord n q' < 2 ^ L := by unfold leafCoord; rw [hL]; exact FalconQ64.Math.Gram.bitRev_lt _ _
  have hi : leafCoord n q ≠ leafCoord n q' := by
    intro h; apply hne
    unfold leafCoord at h; rw [hL] at h
    exact FalconQ64.Math.Gram.bitRev_inj L q q' hq hq' h
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> omega

theorem range_split (p k q : ℕ) :
    ((2 * p + 1) * 2 ^ k ≤ q → q < (2 * p + 1 + 1) * 2 ^ k → p * 2 ^ (k + 1) ≤ q ∧ q < (p + 1) * 2 ^ (k + 1)) ∧
    ((2 * p) * 2 ^ k ≤ q → q < (2 * p + 1) * 2 ^ k → p * 2 ^ (k + 1) ≤ q ∧ q < (p + 1) * 2 ^ (k + 1)) := by
  have e1 : p * 2 ^ (k + 1) = 2 * (p * 2 ^ k) := by ring
  have e2 : (2 * p + 1) * 2 ^ k = 2 * (p * 2 ^ k) + 2 ^ k := by ring
  have e3 : (2 * p + 1 + 1) * 2 ^ k = 2 * (p * 2 ^ k) + 2 * 2 ^ k := by ring
  have e4 : (p + 1) * 2 ^ (k + 1) = 2 * (p * 2 ^ k) + 2 * 2 ^ k := by ring
  have e5 : (2 * p) * 2 ^ k = 2 * (p * 2 ^ k) := by ring
  rw [e1, e2, e3, e4, e5]; omega

/-! ### The zero split (first path of the right tree) -/

/-- The machine split of the zero polynomial is zero (every rounding step of `split_into` maps
zero words to zero words), so the code may skip the split on the zero path (`zero` in `walk`). -/
theorem split_zero (S : Tables) (m : ℕ) :
    Spec.Fixed.split S m (fun _ => 0) = (fun _ => 0, fun _ => 0) := by
  have hw : Spec.Fixed.word 0 = 0 := by simp [Spec.Fixed.word]
  have hpk : Spec.Fixed.pk 0 = 0 := by
    simp [Spec.Fixed.pk, Spec.Fixed.pack, Spec.Fixed.unpack]
  have hu : ∀ b : ℕ, Spec.Fixed.mulUfrac 0 b = 0 := by
    intro b; simp [Spec.Fixed.mulUfrac, Spec.Fixed.word]
  have hs : ∀ k, Spec.Fixed.splitSlot S m (fun _ => 0) k = (0, 0, 0, 0) := by
    intro k
    unfold Spec.Fixed.splitSlot
    simp only [Spec.Fixed.add, Spec.Fixed.sub, Spec.Fixed.neg, Spec.Fixed.half, add_zero, sub_self, hw, hu,
      neg_zero, Int.zero_ediv, hpk]
    split_ifs <;> rfl
  unfold Spec.Fixed.split
  simp only [hs]
  ext i <;> simp

/-! ### Congruence of the machine operations -/

theorem fsplit_congr (S : Tables) (m : ℕ) (hm4 : m % 4 = 0) (t t' : WalkPoly ℤ) (h : ∀ i < m, t i = t' i) :
    ∀ i < m / 2, (Spec.Fixed.split S m t).1 i = (Spec.Fixed.split S m t').1 i ∧
      (Spec.Fixed.split S m t).2 i = (Spec.Fixed.split S m t').2 i := by
  have hs : ∀ k < m / 4, Spec.Fixed.splitSlot S m t k = Spec.Fixed.splitSlot S m t' k := by
    intro k hk
    unfold Spec.Fixed.splitSlot
    dsimp only
    rw [h (2 * k) (by omega), h (2 * k + 1) (by omega), h (m / 2 + 2 * k) (by omega),
      h (m / 2 + 2 * k + 1) (by omega)]
  intro i hi
  unfold Spec.Fixed.split
  simp only
  split_ifs with h1
  · rw [hs i h1]; exact ⟨rfl, rfl⟩
  · rw [hs (i - m / 4) (by omega)]; exact ⟨rfl, rfl⟩

theorem fmerge_congr (S : Tables) (m : ℕ) (hm4 : m % 4 = 0) (f0 f1 g0 g1 : WalkPoly ℤ)
    (h : ∀ i < m / 2, f0 i = g0 i ∧ f1 i = g1 i) :
    ∀ i < m, Spec.Fixed.merge S m f0 f1 i = Spec.Fixed.merge S m g0 g1 i := by
  have hs : ∀ k < m / 4, Spec.Fixed.mergeSlot S m f0 f1 k = Spec.Fixed.mergeSlot S m g0 g1 k := by
    intro k hk
    unfold Spec.Fixed.mergeSlot
    dsimp only
    rw [(h k (by omega)).1, (h k (by omega)).2, (h (m / 4 + k) (by omega)).1, (h (m / 4 + k) (by omega)).2]
  intro i hi
  unfold Spec.Fixed.merge
  simp only
  split_ifs with h1 <;> first | rw [hs (i / 2) (by omega)] | rw [hs ((i - m / 2) / 2) (by omega)]

theorem fcorrect_congr (S : Tables) (t : Storage.ExpandedKey) (m d p : ℕ) (hm4 : m % 4 = 0) (r r' : WalkPoly ℤ)
    (h : ∀ i < m / 2, r i = r' i) :
    ∀ i < m / 2, Spec.Fixed.correct S t m d p r i = Spec.Fixed.correct S t m d p r' i := by
  have hs : ∀ k < m / 4, Spec.Fixed.correctSlot S t m d p r k = Spec.Fixed.correctSlot S t m d p r' k := by
    intro k hk
    unfold Spec.Fixed.correctSlot
    dsimp only
    rw [h k (by omega), h (m / 4 + k) (by omega)]
  intro i hi
  unfold Spec.Fixed.correct
  simp only
  split_ifs with h1
  · rw [hs i h1]
  · rw [hs (i - m / 4) (by omega)]

theorem fmulRoot_congr (t : Storage.ExpandedKey) (hn : t.n % 2 = 0) (x x' : WalkPoly ℤ) (h : ∀ i < t.n, x i = x' i) :
    ∀ i < t.n, Spec.Fixed.mulRoot t x i = Spec.Fixed.mulRoot t x' i := by
  have hs : ∀ k < t.n / 2, Spec.Fixed.rootSlot t x k = Spec.Fixed.rootSlot t x' k := by
    intro k hk
    unfold Spec.Fixed.rootSlot
    dsimp only
    rw [h k (by omega), h (t.n / 2 + k) (by omega)]
  intro i hi
  unfold Spec.Fixed.mulRoot
  simp only
  split_ifs with h1
  · rw [hs i h1]
  · rw [hs (i - t.n / 2) (by omega)]

/-! ### Reading the key cells -/

theorem index_ok (s : Slice Std.U8) (st en : Std.Usize) (h0 : st.val ≤ en.val) (h1 : en.val ≤ s.length) :
    ∃ s', core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
        { start := st, «end» := en } = ok s' ∧
      bytesOf s'.val = Spec.Storage.segment (bytesOf s.val) st.val (en.val - st.val) ∧
      s'.length = en.val - st.val := by
  have h := FalconQ64.Refine.exists_ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := st, «end» := en } s
      (by simpa [UScalar.le_equiv] using h0) h1)
  obtain ⟨s', hs, hv, hl⟩ := h
  refine ⟨s', hs, ?_, hl⟩
  rw [hv]
  exact FalconQ64.Refine.FixedLimbAux.StorageAux.bytesOf_slice _ _ _

/-- The reciprocal standard deviation read by `leaf` (`self.leaves[at..at + 8]`, little endian). -/
theorem leaf_inv (key : signing.SigningKey) (et : ExpandedKey) (hkey : KeyView key et) (hin : InRange et)
    (slot : ℕ) (hslot : slot < et.n) (st en : Std.Usize)
    (hst : st.val = Spec.Storage.slotBytes et.compact * slot) (hen : en.val = st.val + 8) :
    ∃ s a, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) key.leaves
        { start := st, «end» := en } = ok s ∧
      core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s = ok (.Ok a) ∧
      (core.num.U64.from_le_bytes a).val = et.leaves.getD slot 0 := by
  obtain ⟨-, -, -, -, -, hleaves, -, -, -⟩ := hkey
  obtain ⟨-, -, -, -, -, hll, -, -, -, -, -, -, -, hlv, -, -, -⟩ := hin
  have hk8 := FalconQ64.Math.Storage.slotBytes_ge8 et.compact
  have hlen : key.leaves.length = Spec.Storage.slotBytes et.compact * et.n := by
    have := congrArg List.length hleaves
    rw [show (bytesOf key.leaves.val).length = key.leaves.length by simp [bytesOf, Slice.length],
      FalconQ64.Math.Storage.length_flatMap_const _ _ _ (FalconQ64.Math.Storage.leafCell_length _), hll] at this
    exact this
  have hsl : en.val ≤ key.leaves.length := by
    rw [hlen, hen, hst]
    have : Spec.Storage.slotBytes et.compact * (slot + 1) ≤ Spec.Storage.slotBytes et.compact * et.n :=
      Nat.mul_le_mul_left _ hslot
    rw [Nat.mul_succ] at this; omega
  obtain ⟨s, hs, hsv, hsl'⟩ := index_ok key.leaves st en (by omega) hsl
  obtain ⟨a, ha, hav⟩ := FalconQ64.Refine.FixedLimbAux.StorageAux.try_from_ok 8#usize core.marker.CopyU8 s
    (by rw [hsl']; simp; omega)
  refine ⟨s, a, hs, ha, ?_⟩
  rw [FalconQ64.Refine.FixedLimbAux.StorageAux.U64_from_le_bytes_val]
  have hav' : FalconQ64.Refine.FixedLimbAux.bytesOf a.val = bytesOf s.val := by
    rw [hav]; rfl
  rw [hav', hsv, show en.val - st.val = 8 by omega]
  have hv := hlv _ (List.getElem_mem (by rw [hll]; exact hslot) : et.leaves[slot] ∈ et.leaves)
  have hv64 : et.leaves[slot]'(by rw [hll]; exact hslot) < 2 ^ 64 :=
    lt_of_le_of_lt hv.2 (FalconQ64.Math.Storage.isigmaBounds_lt _)
  have hseg := FalconQ64.Math.Storage.segment_flatMap et.leaves (Spec.Storage.leafCell et.compact)
    (Spec.Storage.slotBytes et.compact)
    (FalconQ64.Math.Storage.leafCell_length _) slot (by rw [hll]; exact hslot)
  have e : Spec.Storage.segment (bytesOf key.leaves.val) st.val 8 =
      (Spec.Storage.leafCell et.compact (et.leaves[slot]'(by rw [hll]; exact hslot))).take 8 := by
    rw [← hseg, hleaves, hst]
    unfold Spec.Storage.segment
    rw [List.take_take, Nat.min_eq_left hk8]
  rw [e, FalconQ64.Math.Storage.leafCell_take _ _ hv64,
    FalconQ64.Math.Storage.leValue_leBytes 8 _ (lt_of_lt_of_eq hv64 (by norm_num)),
    List.getD_eq_getElem _ _ (by rw [hll]; exact hslot)]

/-- The node cells read by `node_multipliers` (`nodes[B·start .. B·(start + 2^k)]` for the cell
width `B = slotBytes`, `start = depth·(n/4) + pos·2^k`). -/
theorem gamma_cells (key : signing.SigningKey) (et : ExpandedKey) (hkey : KeyView key et) (hin : InRange et)
    (d ps k : ℕ) (hk : d + k + 2 = et.logn) (hps : ps < 2 ^ d) (st en : Std.Usize)
    (hst : st.val = Spec.Storage.slotBytes et.compact * (d * (et.n / 4) + ps * 2 ^ k))
    (hen : en.val = Spec.Storage.slotBytes et.compact * (d * (et.n / 4) + ps * 2 ^ k + 2 ^ k)) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) key.nodes
        { start := st, «end» := en } = ok s ∧ Spec.Storage.slotBytes et.compact * 2 ^ k ≤ s.length ∧
      ∀ i < 2 ^ k, Spec.Storage.nodeOnline et.compact (Spec.Storage.readNode et.compact
        (Spec.Storage.segment (bytesOf s.val) (Spec.Storage.slotBytes et.compact * i)
          (Spec.Storage.slotBytes et.compact))) = nodeWord et d ps i := by
  obtain ⟨-, -, -, -, -, -, hnodes, -, -⟩ := hkey
  obtain ⟨-, -, -, -, -, -, hnl, -, -, -, -, -, -, -, hnv, -, -⟩ := hin
  set B := Spec.Storage.slotBytes et.compact with hB
  have hB0 : 0 < B := FalconQ64.Math.Storage.slotBytes_pos _
  have hN : et.n / 4 = 2 ^ d * 2 ^ k := by
    show 2 ^ et.logn / 4 = _
    rw [← hk, show d + k + 2 = (d + k) + 2 by ring, pow_add, pow_add]; norm_num
  have hN' : 2 ^ et.logn / 2 ^ (d + 2) = 2 ^ k := by
    rw [← hk, show d + k + 2 = (d + 2) + k by ring, pow_add, Nat.mul_div_cancel_left _ (by positivity)]
  set S := d * (et.n / 4) + ps * 2 ^ k with hS
  have hpk : ps * 2 ^ k + 2 ^ k ≤ 2 ^ d * 2 ^ k := by
    have := Nat.mul_le_mul_right (2 ^ k) (show ps + 1 ≤ 2 ^ d by omega)
    rw [Nat.add_mul, one_mul] at this; exact this
  have hnum : S + 2 ^ k ≤ et.nodes.length := by
    rw [hnl]
    show _ ≤ (et.logn - 1) * (2 ^ et.logn / 4)
    have e2 : 2 ^ et.logn / 4 = et.n / 4 := rfl
    rw [e2, hN, hS, hN]
    have : (d + 1) * (2 ^ d * 2 ^ k) ≤ (et.logn - 1) * (2 ^ d * 2 ^ k) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hlen : key.nodes.length = B * et.nodes.length := by
    have := congrArg List.length hnodes
    rw [show (bytesOf key.nodes.val).length = key.nodes.length by simp [bytesOf, Slice.length],
      FalconQ64.Math.Storage.length_flatMap_const _ _ _ (FalconQ64.Math.Storage.nodeCell_length _)] at this
    exact this
  have hle : en.val ≤ key.nodes.length := by
    rw [hlen, hen]; exact Nat.mul_le_mul_left _ hnum
  have hse : st.val ≤ en.val := by rw [hst, hen]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  obtain ⟨s, hs, hsv, hsl⟩ := index_ok key.nodes st en hse hle
  have hdiff : en.val - st.val = B * 2 ^ k := by rw [hen, hst, Nat.mul_add]; omega
  refine ⟨s, hs, by rw [hsl, hdiff], fun i hi => ?_⟩
  have hi' : S + i < et.nodes.length := by omega
  rw [hsv, hdiff, FalconQ64.Math.Storage.segment_segment _ _ _ _ _ (by
      have := Nat.mul_le_mul_left B (show i + 1 ≤ 2 ^ k by omega); rw [Nat.mul_succ] at this; exact this),
    hst, ← Nat.mul_add, hnodes,
    FalconQ64.Math.Storage.segment_flatMap et.nodes (Spec.Storage.nodeCell et.compact) B
      (FalconQ64.Math.Storage.nodeCell_length _) (S + i) hi',
    FalconQ64.Math.Storage.readNode_nodeCell _ _ (hnv _ (List.getElem_mem hi'))]
  unfold nodeWord Spec.Storage.nodeSlot
  rw [hN', List.getD_eq_getElem _ _ (by rw [show d * (2 ^ et.logn / 4) + ps * 2 ^ k + i = S + i from rfl]; exact hi')]
  rfl

set_option maxHeartbeats 4000000 in
/-- Rust `node_multipliers(right_tree, node, level)` for a node of `2^level = 2^(k+2)` words at
depth `d = logn − level`, position `p`: the `2^k` stored 8-byte cells of node
`(d, right_tree ? 2^d − 1 − p : p)`, which decode to `nodeWord`. -/
theorem node_multipliers_spec (key : signing.SigningKey) (et : ExpandedKey) (hkey : KeyView key et)
    (hin : InRange et) (tree : Bool) (node level : Std.Usize) (k d p : ℕ) (hkd : d + k + 2 = et.logn)
    (hp : p < 2 ^ d) (hnode : node.val = p) (hlevel : level.val = k + 2) :
    ∃ s, signing.SigningKey.node_multipliers key tree node level = ok s ∧ 8 * 2 ^ k ≤ s.length ∧
      ∀ i < 2 ^ k, Spec.Storage.nodeOnline true (Spec.Storage.readNode true
        (Spec.Storage.segment (bytesOf s.val) (8 * i) 8)) =
          nodeWord et d (if tree then 2 ^ d - 1 - p else p) i := by
  have hlog : et.logn = 9 ∨ et.logn = 10 := hin.1
  have hn : et.n = 2 ^ et.logn := rfl
  have hkl : key.logn.val = et.logn := hkey.1
  have hc : et.compact = true := hkey.2.1
  have hk8 : k ≤ 8 := by omega
  have hd8 : d ≤ 8 := by omega
  have h2d : 2 ^ d ≤ 256 := le_trans (Nat.pow_le_pow_right (by norm_num) hd8) (by norm_num)
  have hpk : 2 ^ d * 2 ^ k ≤ 256 := by
    rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (show d + k ≤ 8 by omega)) (by norm_num)
  have hnv : et.n = 512 ∨ et.n = 1024 := by rw [hn]; rcases hlog with h | h <;> rw [h] <;> norm_num
  have hus := usize_size_ge
  have hmax := usize_max_ge
  have hW : (WORD_BYTES : Std.Usize).val = 8 := by simp [WORD_BYTES]
  have hsb : Spec.Storage.slotBytes et.compact = 8 := by rw [hc]; rfl
  have hnb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  have key2 : signing.SigningKey.node_multipliers key tree node level ⦃ s =>
      8 * 2 ^ k ≤ s.length ∧
      ∀ i < 2 ^ k, Spec.Storage.nodeOnline true (Spec.Storage.readNode true
        (Spec.Storage.segment (bytesOf s.val) (8 * i) 8)) =
          nodeWord et d (if tree then 2 ^ d - 1 - p else p) i ⦄ := by
    unfold signing.SigningKey.node_multipliers
    step as ⟨n0, hn0⟩
    have hn0v : n0.val = et.n := by
      rw [hn0, Nat.shiftLeft_eq, one_mul, hkl, Nat.mod_eq_of_lt (by rw [← hn]; omega)]; rfl
    step as ⟨i, hi⟩
    step as ⟨half, hhalf⟩
    have hhv : half.val = 2 ^ (k + 1) := by
      rw [hhalf, hi, hlevel, Nat.shiftLeft_eq, one_mul, show k + 2 - 1 = k + 1 by omega]
      apply Nat.mod_eq_of_lt
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (show k + 1 ≤ 9 by omega)) (by omega)
    step as ⟨depth, hdepth⟩
    have hdv : depth.val = d := by rw [hdepth, hkl, hlevel]; omega
    have hfin : ∀ (gam : Slice Std.U8) (ps : ℕ), Spec.Storage.slotBytes et.compact * 2 ^ k ≤ gam.length →
        (∀ i < 2 ^ k, Spec.Storage.nodeOnline et.compact (Spec.Storage.readNode et.compact
          (Spec.Storage.segment (bytesOf gam.val) (Spec.Storage.slotBytes et.compact * i)
            (Spec.Storage.slotBytes et.compact))) = nodeWord et d ps i) →
        8 * 2 ^ k ≤ gam.length ∧ ∀ i < 2 ^ k, Spec.Storage.nodeOnline true (Spec.Storage.readNode true
          (Spec.Storage.segment (bytesOf gam.val) (8 * i) 8)) = nodeWord et d ps i := by
      intro gam ps hgl hgv
      rw [hsb] at hgl hgv
      rw [hc] at hgv
      exact ⟨hgl, hgv⟩
    cases tree
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨i3, hi3⟩
      have hi3v : i3.val = et.n / 4 := by rw [hi3, hn0v]
      have hm8 : depth.val * i3.val ≤ 2048 := by
        rw [hdv, hi3v]; exact le_trans (Nat.mul_le_mul hd8 (by omega : et.n / 4 ≤ 256)) (by norm_num)
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have hi5v : i5.val = 2 ^ k := by rw [hi5, hhv, pow_succ]; omega
      have hm10 : node.val * i5.val ≤ 256 := by
        rw [hnode, hi5v]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hpk
      step as ⟨i6, hi6⟩
      step as ⟨start, hstart⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      have hi8b : i8.val ≤ 4096 := by
        have : 2 ^ k ≤ 256 := le_trans (Nat.pow_le_pow_right (by norm_num) hk8) (by norm_num)
        rw [hi8, hstart, hi4, hi6]; omega
      step as ⟨i9, hi9⟩
      try (case hmax => rw [hW]; omega)
      have hst : i7.val = Spec.Storage.slotBytes et.compact * (d * (et.n / 4) + p * 2 ^ k) := by
        rw [hi7, hstart, hi4, hi6, hdv, hi3v, hnode, hi5v, hW, hsb]
      have hen : i9.val = Spec.Storage.slotBytes et.compact * (d * (et.n / 4) + p * 2 ^ k + 2 ^ k) := by
        rw [hi9, hi8, hstart, hi4, hi6, hdv, hi3v, hnode, hi5v, hW, hsb]
      obtain ⟨gam, hge, hgl, hgv⟩ := gamma_cells key et hkey hin d p k hkd hp i7 i9 hst hen
      first
        | rw [hge]
        | rw [show core.slice.index.SliceIndexRangeUsizeSlice.index { start := i7, «end» := i9 } key.nodes = ok gam
            from hge]
      simp only [WP.spec_ok]
      exact hfin gam p hgl hgv
    · simp only [↓reduceIte]
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = 2 ^ d := by
        rw [hi1, Nat.shiftLeft_eq, one_mul, hdv, Nat.mod_eq_of_lt (by omega)]
      step as ⟨i2, hi2⟩
      have hpd : node.val ≤ i2.val := by rw [hnode, hi2, hi1v]; omega
      step as ⟨pos, hpos⟩
      have hposv : pos.val = 2 ^ d - 1 - p := by rw [hpos, hi2, hi1v, hnode]
      step as ⟨i3, hi3⟩
      have hi3v : i3.val = et.n / 4 := by rw [hi3, hn0v]
      have hm8 : depth.val * i3.val ≤ 2048 := by
        rw [hdv, hi3v]; exact le_trans (Nat.mul_le_mul hd8 (by omega : et.n / 4 ≤ 256)) (by norm_num)
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have hi5v : i5.val = 2 ^ k := by rw [hi5, hhv, pow_succ]; omega
      have hm10 : pos.val * i5.val ≤ 256 := by
        rw [hposv, hi5v]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hpk
      step as ⟨i6, hi6⟩
      step as ⟨start, hstart⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      have hi8b : i8.val ≤ 4096 := by
        have : 2 ^ k ≤ 256 := le_trans (Nat.pow_le_pow_right (by norm_num) hk8) (by norm_num)
        rw [hi8, hstart, hi4, hi6]; omega
      step as ⟨i9, hi9⟩
      try (case hmax => rw [hW]; omega)
      have hst : i7.val = Spec.Storage.slotBytes et.compact * (d * (et.n / 4) + (2 ^ d - 1 - p) * 2 ^ k) := by
        rw [hi7, hstart, hi4, hi6, hdv, hi3v, hposv, hi5v, hW, hsb]
      have hen : i9.val = Spec.Storage.slotBytes et.compact *
          (d * (et.n / 4) + (2 ^ d - 1 - p) * 2 ^ k + 2 ^ k) := by
        rw [hi9, hi8, hstart, hi4, hi6, hdv, hi3v, hposv, hi5v, hW, hsb]
      obtain ⟨gam, hge, hgl, hgv⟩ := gamma_cells key et hkey hin d (2 ^ d - 1 - p) k hkd (by omega) i7 i9 hst hen
      first
        | rw [hge]
        | rw [show core.slice.index.SliceIndexRangeUsizeSlice.index { start := i7, «end» := i9 } key.nodes = ok gam
            from hge]
      simp only [WP.spec_ok]
      exact hfin gam _ hgl hgv
  exact FalconQ64.Refine.exists_ok_of_spec key2

end FalconQ64.Refine.DirectWalkAux
