/-
Facts about the tree model `Spec.Tree.buildLayout` (the words that `build` / `descend` write).
Paper: implementation.tex Algorithm `alg:expand` (`Visit`); preparation.tex §"Roundoff in the two child diagonals" (the root interval holds
throughout the tree), §`sec:expansion-word-ranges` (word ranges), primitive.tex §`app:expanded-key-layout` (node slot of `(d, p, j)`).
Rust: strict_tree.rs `build`, `descend`.

Conventions: the root has `N = 2^L` diagonal words (`L = 8` for n = 512, `L = 9` for n = 1024),
`n = 2N = 2^(L+1)`, `logn = L + 1`; level `d` (`0 ≤ d < L`) has width `w = N / 2^(d+1)` and
`2^d` paths; `nodeSlot logn d p j = d·(n/4) + p·w + j` and `NodeIndex logn d p j`.
Admitted words: `16·2^64 < x < 2^88` (DIAGONAL_MIN < x < DIAGONAL_MAX).
Proofs: list lemmas for `flatMap` over `range` (`tl_getD_flatMap_range'`), the level step
`levelPass_fst_getD`, `levels_workAt`, and `pair_children_admitted` / `pair_node_fits` per node.
-/
import FalconQ64.Spec.Tree
import FalconQ64.Spec.Storage
import FalconQ64.Math.Storage
import FalconQ64.Math.TreeNode
import Mathlib.Data.List.GetD
import FalconQ64.Math.InvSqrtStep

namespace FalconQ64.Math

open FalconQ64.Spec FalconQ64.Spec.Tree FalconQ64.Spec.TreeNode FalconQ64.Spec.Storage

theorem tl_length_flatMap_range {α : Type} (f : ℕ → List α) (m : ℕ) (hf : ∀ k, (f k).length = m)
    (P : ℕ) : ((List.range P).flatMap f).length = P * m := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf]; ring

theorem tl_getD_flatMap_range {α : Type} (f : ℕ → List α) (m : ℕ) (hf : ∀ k, (f k).length = m)
    (d : α) (P i : ℕ) (hi : i < P * m) :
    ((List.range P).flatMap f).getD i d = (f (i / m)).getD (i % m) d := by
  induction P with
  | zero => simp at hi
  | succ P ih =>
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hi
      · exact h
    rw [List.range_succ, List.flatMap_append]
    by_cases h : i < P * m
    · rw [List.getD_append _ _ _ _ (by rw [tl_length_flatMap_range f m hf]; exact h), ih h]
    · have h1 : P * m ≤ i := not_lt.1 h
      have h2 : i < P * m + m := by rw [Nat.succ_mul] at hi; exact hi
      rw [List.getD_append_right _ _ _ _ (by rw [tl_length_flatMap_range f m hf]; exact h1),
        tl_length_flatMap_range f m hf]
      have hq : i / m = P := by
        exact Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)
      have hr : i % m = i - P * m := by
        rw [Nat.mod_def, hq, mul_comm]
      simp [hq, hr]

theorem tl_getD_map_range {α : Type} (f : ℕ → α) (d : α) (n i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The `to` half produced by a level: block `s = i/(2w)`, offset `e = i % (2w)`. -/
theorem levelPass_fst_getD (phase : ℕ → ℤ) (c w P : ℕ) (cur : List ℕ) (i : ℕ) (hi : i < P * (2 * w)) :
    (levelPass phase c w P cur).1.getD i 0 =
      if i % (2 * w) < w then
        (roundedPair (cur.getD (2 * (i / (2 * w)) * w + 2 * (i % (2 * w))) 0)
          (cur.getD (2 * (i / (2 * w)) * w + 2 * (i % (2 * w)) + 1) 0)
          (phase (w + i % (2 * w))) c).1
      else
        (roundedPair (cur.getD (2 * (i / (2 * w)) * w + 2 * (i % (2 * w) - w)) 0)
          (cur.getD (2 * (i / (2 * w)) * w + 2 * (i % (2 * w) - w) + 1) 0)
          (phase (w + (i % (2 * w) - w))) c).2.1 := by
  unfold levelPass
  simp only []
  rw [tl_getD_flatMap_range _ (2 * w) (fun k => by simp; ring) 0 P i hi]
  have hlt : i % (2 * w) < 2 * w := Nat.mod_lt _ (by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hi
    · omega)
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simp; exact h), tl_getD_map_range _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), tl_getD_map_range _ _ _ _ (by simp; omega)]
    simp

theorem levelPass_fst_length (phase : ℕ → ℤ) (c w P : ℕ) (cur : List ℕ) :
    (levelPass phase c w P cur).1.length = P * (2 * w) := by
  unfold levelPass
  exact tl_length_flatMap_range _ (2 * w) (fun k => by simp; ring) P

theorem levelPass_snd_length (phase : ℕ → ℤ) (c w P : ℕ) (cur : List ℕ) :
    (levelPass phase c w P cur).2.length = P * w := by
  unfold levelPass
  exact tl_length_flatMap_range _ w (fun k => by simp) P

theorem levelPass_snd_getD (phase : ℕ → ℤ) (c w P : ℕ) (cur : List ℕ) (p j : ℕ) (hp : p < P)
    (hj : j < w) :
    (levelPass phase c w P cur).2.getD (p * w + j) 0 =
      (roundedPair (cur.getD (2 * p * w + 2 * j) 0) (cur.getD (2 * p * w + 2 * j + 1) 0)
        (phase (w + j)) c).2.2 := by
  unfold levelPass
  simp only []
  have hw : 0 < w := by omega
  have hi : p * w + j < P * w := by nlinarith
  rw [tl_getD_flatMap_range _ w (fun k => by simp) 0 P _ hi]
  have hq : (p * w + j) / w = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hj, zero_add]
  have hr : (p * w + j) % w = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [hq, hr, tl_getD_map_range _ _ _ _ hj]

theorem tl_length_flatMap_range' {α : Type} (f : ℕ → List α) (m P : ℕ)
    (hf : ∀ k < P, (f k).length = m) : ((List.range P).flatMap f).length = P * m := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun k hk => hf k (by omega))]
    simp [hf P (by omega)]; ring

theorem tl_getD_flatMap_range' {α : Type} (f : ℕ → List α) (m : ℕ) (d : α) (P : ℕ)
    (hf : ∀ k < P, (f k).length = m) (i : ℕ) (hi : i < P * m) :
    ((List.range P).flatMap f).getD i d = (f (i / m)).getD (i % m) d := by
  induction P with
  | zero => simp at hi
  | succ P ih =>
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hi
      · exact h
    have hf' : ∀ k < P, (f k).length = m := fun k hk => hf k (by omega)
    rw [List.range_succ, List.flatMap_append]
    by_cases h : i < P * m
    · rw [List.getD_append _ _ _ _ (by rw [tl_length_flatMap_range' f m P hf']; exact h), ih hf' h]
    · have h1 : P * m ≤ i := not_lt.1 h
      have h2 : i < P * m + m := by rw [Nat.succ_mul] at hi; exact hi
      rw [List.getD_append_right _ _ _ _ (by rw [tl_length_flatMap_range' f m P hf']; exact h1),
        tl_length_flatMap_range' f m P hf']
      have hq : i / m = P := Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)
      have hr : i % m = i - P * m := by rw [Nat.mod_def, hq, mul_comm]
      simp [hq, hr]

/-! ### Powers of two -/

theorem tl_pow_div (L d : ℕ) (hd : d ≤ L) : 2 ^ L / 2 ^ d = 2 ^ (L - d) :=
  Nat.pow_div hd (by norm_num)

theorem tl_level_size (L d : ℕ) (hd : d < L) : 2 ^ d * (2 * (2 ^ L / 2 ^ (d + 1))) = 2 ^ L := by
  rw [tl_pow_div L (d + 1) (by omega), ← pow_succ', ← pow_add]; congr 1; omega

theorem tl_level_nodes (L d : ℕ) (hd : d < L) : 2 ^ d * (2 ^ L / 2 ^ (d + 1)) = 2 ^ L / 2 := by
  rw [tl_pow_div L (d + 1) (by omega), ← pow_add, show 2 ^ L / 2 = 2 ^ L / 2 ^ 1 by rfl,
    tl_pow_div L 1 (by omega)]; congr 1; omega

/-! ### The work array -/

theorem workAt_length (phase : ℕ → ℤ) (c L : ℕ) (cur : List ℕ) (hlen : cur.length = 2 ^ L)
    (d : ℕ) (hd : d ≤ L) : (workAt phase c (2 ^ L) cur d).length = 2 ^ L := by
  induction d with
  | zero => exact hlen
  | succ d _ =>
    show (levelPass phase c (2 ^ L / 2 ^ (d + 1)) (2 ^ d) (workAt phase c (2 ^ L) cur d)).1.length = _
    rw [levelPass_fst_length, tl_level_size L d (by omega)]

theorem workAt_succ_getD (phase : ℕ → ℤ) (c L d : ℕ) (cur : List ℕ) (hd : d < L) (i : ℕ)
    (hi : i < 2 ^ L) :
    let W := workAt phase c (2 ^ L) cur d
    let w := 2 ^ L / 2 ^ (d + 1)
    (workAt phase c (2 ^ L) cur (d + 1)).getD i 0 =
      if i % (2 * w) < w then
        (roundedPair (W.getD (i / (2 * w) * (2 * w) + 2 * (i % (2 * w))) 0)
          (W.getD (i / (2 * w) * (2 * w) + 2 * (i % (2 * w)) + 1) 0) (phase (w + i % (2 * w))) c).1
      else
        (roundedPair (W.getD (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w)) 0)
          (W.getD (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w) + 1) 0)
          (phase (w + (i % (2 * w) - w))) c).2.1 := by
  intro W w
  show (levelPass phase c w (2 ^ d) W).1.getD i 0 = _
  rw [levelPass_fst_getD phase c w (2 ^ d) W i (by rw [tl_level_size L d hd]; exact hi)]
  have e : 2 * (i / (2 * w)) * w = i / (2 * w) * (2 * w) := by ring
  rw [e]

/-- Indices read at level `d` from block `s = i/(2w)`, offset `e < w`, stay below `2^L`. -/
theorem tl_index_lt (L d i : ℕ) (hd : d < L) (hi : i < 2 ^ L) (e : ℕ) (he : e < 2 ^ L / 2 ^ (d + 1)) :
    i / (2 * (2 ^ L / 2 ^ (d + 1))) * (2 * (2 ^ L / 2 ^ (d + 1))) + 2 * e + 1 < 2 ^ L := by
  set w := 2 ^ L / 2 ^ (d + 1)
  have hw : 0 < w := by show 0 < 2 ^ L / 2 ^ (d + 1); rw [tl_pow_div L (d + 1) (by omega)]; positivity
  have hsz : 2 ^ d * (2 * w) = 2 ^ L := tl_level_size L d hd
  have hs : i / (2 * w) < 2 ^ d := by
    rw [Nat.div_lt_iff_lt_mul (by omega), hsz]; exact hi
  have : (i / (2 * w) + 1) * (2 * w) ≤ 2 ^ L := by
    rw [← hsz]; exact Nat.mul_le_mul_right _ hs
  nlinarith

/-- The admission of a diagonal word: an admitted `i128` word is kept with the flag down;
otherwise the flag is raised (negative words wrap above `DIAGONAL_MAX`) and the model puts the
placeholder `q·2^64`. -/
theorem checkDiagonal_eq (d : ℤ) (h1 : -2 ^ 127 ≤ d) (h2 : d < 2 ^ 127) :
    checkDiagonal d = if 16 * 2 ^ 64 < d ∧ d < 2 ^ 88 then (d.toNat, false) else (12289 * 2 ^ 64, true) := by
  unfold checkDiagonal
  simp only []
  have hx : asUnsigned 128 d < 2 ^ 128 := by
    unfold asUnsigned; have := Int.emod_lt_of_pos d (show (0 : ℤ) < 2 ^ 128 by positivity)
    have := Int.emod_nonneg d (show (2 : ℤ) ^ 128 ≠ 0 by positivity); omega
  rw [tn_select_mask _ _ _ hx (by unfold Spectrum.safeDiagonal; norm_num)]
  have hval : (asUnsigned 128 d : ℤ) = if 0 ≤ d then d else d + 2 ^ 128 := by
    unfold asUnsigned
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    split_ifs with h
    · exact Int.emod_eq_of_lt h (by omega)
    · rw [show d % 2 ^ 128 = d + 2 ^ 128 by
        rw [show (2 : ℤ) ^ 128 = 340282366920938463463374607431768211456 by norm_num] at *; omega]
  unfold Spectrum.diagonalMin Spectrum.diagonalMax Spectrum.safeDiagonal
  by_cases hA : 16 * 2 ^ 64 < d ∧ d < 2 ^ 88
  · rw [ite_eq_left hA]
    have hd0 : 0 ≤ d := by omega
    rw [ite_eq_left hd0] at hval
    have hn : asUnsigned 128 d = d.toNat := by omega
    have hdec : (decide (asUnsigned 128 d ≤ 16 * 2 ^ 64) || decide (asUnsigned 128 d ≥ 2 ^ 88)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; omega
    rw [hdec]; simp [hn]
  · rw [ite_eq_right hA]
    have hdec : (decide (asUnsigned 128 d ≤ 16 * 2 ^ 64) || decide (asUnsigned 128 d ≥ 2 ^ 88)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      split_ifs at hval with h0 <;> omega
    rw [hdec]; simp

/-- The returned flag is raised exactly when some root word is not admitted. -/
theorem buildLayout_bad_iff (phase : ℕ → ℤ) (compact : Bool) (diag : List ℤ)
    (hr : ∀ d ∈ diag, -2 ^ 127 ≤ d ∧ d < 2 ^ 127) :
    (buildLayout phase compact diag).bad = true ↔ ∃ d ∈ diag, ¬ (16 * 2 ^ 64 < d ∧ d < 2 ^ 88) := by
  unfold buildLayout
  simp only [List.any_map, List.any_eq_true, Function.comp]
  constructor
  · rintro ⟨d, hd, h⟩
    refine ⟨d, hd, fun hA => ?_⟩
    rw [checkDiagonal_eq d (hr d hd).1 (hr d hd).2, ite_eq_left hA] at h
    simp at h
  · rintro ⟨d, hd, hA⟩
    refine ⟨d, hd, ?_⟩
    rw [checkDiagonal_eq d (hr d hd).1 (hr d hd).2, ite_eq_right hA]

/-- Induction over the levels (`pair_children_admitted`): every work word stays admitted and
the work array keeps its `2^L` words. -/
theorem workAt_admitted (phase : ℕ → ℤ) (c L : ℕ) (cur : List ℕ) (hlen : cur.length = 2 ^ L)
    (hadm : ∀ x ∈ cur, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88) (d : ℕ) (hd : d ≤ L) :
    (workAt phase c (2 ^ L) cur d).length = 2 ^ L ∧
      ∀ x ∈ workAt phase c (2 ^ L) cur d, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88 := by
  refine ⟨workAt_length phase c L cur hlen d hd, ?_⟩
  induction d with
  | zero => exact hadm
  | succ d ih =>
    have ih := ih (by omega)
    have hlenW := workAt_length phase c L cur hlen d (by omega)
    have hget : ∀ k < 2 ^ L, 16 * 2 ^ 64 < (workAt phase c (2 ^ L) cur d).getD k 0 ∧
        (workAt phase c (2 ^ L) cur d).getD k 0 < 2 ^ 88 := fun k hk => by
      apply ih
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < 2 ^ L := by rw [workAt_length phase c L cur hlen (d + 1) hd] at hi; exact hi
    rw [← List.getD_eq_getElem _ 0 hi, workAt_succ_getD phase c L d cur (by omega) i hi']
    set w := 2 ^ L / 2 ^ (d + 1)
    have hw : 0 < w := by show 0 < 2 ^ L / 2 ^ (d + 1); rw [tl_pow_div L (d + 1) (by omega)]; positivity
    have hlt : i % (2 * w) < 2 * w := Nat.mod_lt _ (by omega)
    split_ifs with h
    · have h1 : i / (2 * w) * (2 * w) + 2 * (i % (2 * w)) + 1 < 2 ^ L :=
        tl_index_lt L d i (by omega) hi' _ h
      obtain ⟨a1, a2⟩ := hget (i / (2 * w) * (2 * w) + 2 * (i % (2 * w))) (by omega)
      obtain ⟨b1, b2⟩ := hget _ h1
      exact ⟨(pair_children_admitted _ _ a1 a2 b1 b2).1, (pair_children_admitted _ _ a1 a2 b1 b2).2.1⟩
    · have h1 : i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w) + 1 < 2 ^ L :=
        tl_index_lt L d i (by omega) hi' (i % (2 * w) - w) (by omega)
      obtain ⟨a1, a2⟩ := hget (i / (2 * w) * (2 * w) + 2 * (i % (2 * w) - w)) (by omega)
      obtain ⟨b1, b2⟩ := hget _ h1
      exact ⟨(pair_children_admitted _ _ a1 a2 b1 b2).2.2.1,
        (pair_children_admitted _ _ a1 a2 b1 b2).2.2.2⟩

/-- The level loop in terms of `workAt`. -/
theorem levels_workAt (phase : ℕ → ℤ) (c L : ℕ) (cur : List ℕ) (k d : ℕ) (hk : d + k = L) :
    levels phase c (2 ^ L / 2 ^ (d + 1)) (2 ^ d) (workAt phase c (2 ^ L) cur d) =
      (workAt phase c (2 ^ L) cur L,
        (List.range k).flatMap fun e =>
          (levelPass phase c (2 ^ L / 2 ^ (d + e + 1)) (2 ^ (d + e))
            (workAt phase c (2 ^ L) cur (d + e))).2) := by
  induction k generalizing d with
  | zero =>
    obtain rfl : L = d := by omega
    rw [levels, dite_eq_left (Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))]
    simp
  | succ k ih =>
    rw [levels]
    have hw : 2 ^ L / 2 ^ (d + 1) ≠ 0 := by
      rw [tl_pow_div L (d + 1) (by omega)]; positivity
    rw [dite_eq_right hw]
    simp only []
    have h2 : 2 ^ L / 2 ^ (d + 1) / 2 = 2 ^ L / 2 ^ (d + 1 + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [h2, show 2 * 2 ^ d = 2 ^ (d + 1) by ring]
    have hs : (levelPass phase c (2 ^ L / 2 ^ (d + 1)) (2 ^ d) (workAt phase c (2 ^ L) cur d)).1 =
        workAt phase c (2 ^ L) cur (d + 1) := rfl
    rw [hs, ih (d + 1) (by omega), List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.add_zero, add_assoc, Nat.add_comm 1]

/-- Shape: `n` leaf words and `numNodes logn = (logn − 1) n/4` node words. -/
theorem buildLayout_shape (phase : ℕ → ℤ) (compact : Bool) (diag : List ℤ) (L : ℕ)
    (hL : diag.length = 2 ^ L) (hL1 : 1 ≤ L) :
    (buildLayout phase compact diag).leaves.length = 2 ^ (L + 1) ∧
      (buildLayout phase compact diag).nodes.length = numNodes (L + 1) := by
  unfold buildLayout
  simp only [hL]
  have hlv := levels_workAt phase (if compact then 1 else 0) L
    (List.map (fun x => x.1) (List.map checkDiagonal diag)) L 0 (by omega)
  rw [show 2 ^ L / 2 ^ (0 + 1) = 2 ^ L / 2 by norm_num, pow_zero] at hlv
  change levels phase _ (2 ^ L / 2) 1 (List.map (fun x => x.1) (List.map checkDiagonal diag)) = _ at hlv
  rw [hlv]
  constructor
  · simp [leafWords, pow_succ]; ring
  · simp only []
    rw [tl_length_flatMap_range' _ (2 ^ L / 2) _ (fun e he => by
      rw [levelPass_snd_length]; simpa using tl_level_nodes L e he)]
    unfold numNodes
    rw [show L + 1 - 1 = L by omega, pow_succ, show 2 ^ L * 2 / 4 = 2 ^ L / 2 by omega]

/-- `buildLayout` through `workAt` (the `levels` unfolding at level 0). -/
theorem buildLayout_eq (phase : ℕ → ℤ) (compact : Bool) (diag : List ℤ) (L : ℕ)
    (hL : diag.length = 2 ^ L) :
    let c := if compact then 1 else 0
    let cur := diag.map (fun x => (checkDiagonal x).1)
    buildLayout phase compact diag =
      { bad := (diag.map checkDiagonal).any (·.2),
        leaves := leafWords (treeDegree (2 ^ (L + 1))) (2 ^ (L + 1)) (workAt phase c (2 ^ L) cur L),
        nodes := (List.range L).flatMap fun e =>
          (levelPass phase c (2 ^ L / 2 ^ (e + 1)) (2 ^ e) (workAt phase c (2 ^ L) cur e)).2 } := by
  intro c cur
  unfold buildLayout
  simp only [hL]
  have hlv := levels_workAt phase c L cur L 0 (by omega)
  rw [show 2 ^ L / 2 ^ (0 + 1) = 2 ^ L / 2 by norm_num, pow_zero] at hlv
  have hcur : List.map (fun x => x.1) (List.map checkDiagonal diag) = cur := by
    simp [cur, List.map_map, Function.comp]
  rw [hcur]
  change levels phase c (2 ^ L / 2) 1 cur = _ at hlv
  rw [hlv]
  simp only [Nat.zero_add]
  rw [show 2 * 2 ^ L = 2 ^ (L + 1) by ring]

/-- Node slot: the word at `nodeSlot (L+1) d p j` is the node word of the pair
`(2pw + 2j, 2pw + 2j + 1)` of the level-`d` work array, with phase `PHASE[w + j]`
(Rust: `put_word(nodes, level_offset + path * width + j, node)`). -/
theorem buildLayout_node (phase : ℕ → ℤ) (compact : Bool) (diag : List ℤ) (L : ℕ)
    (hL : diag.length = 2 ^ L) (hL1 : 1 ≤ L) (d p j : ℕ) (hidx : Math.Storage.NodeIndex (L + 1) d p j) :
    (buildLayout phase compact diag).nodes.getD (nodeSlot (L + 1) d p j) 0 =
      (roundedPair
        ((workAt phase (if compact then 1 else 0) (2 ^ L) (diag.map (fun x => (checkDiagonal x).1)) d).getD
          (2 * p * (2 ^ L / 2 ^ (d + 1)) + 2 * j) 0)
        ((workAt phase (if compact then 1 else 0) (2 ^ L) (diag.map (fun x => (checkDiagonal x).1)) d).getD
          (2 * p * (2 ^ L / 2 ^ (d + 1)) + 2 * j + 1) 0)
        (phase (2 ^ L / 2 ^ (d + 1) + j)) (if compact then 1 else 0)).2.2 := by
  obtain ⟨hd, hp, hj⟩ := hidx
  rw [buildLayout_eq phase compact diag L hL]
  simp only []
  have hw : 2 ^ (L + 1) / 2 ^ (d + 2) = 2 ^ L / 2 ^ (d + 1) := by
    rw [tl_pow_div _ _ (by omega), tl_pow_div _ _ (by omega)]; congr 1; omega
  rw [hw] at hj
  have hq : 2 ^ (L + 1) / 4 = 2 ^ L / 2 := by rw [pow_succ]; omega
  unfold nodeSlot
  rw [hq, hw]
  set w := 2 ^ L / 2 ^ (d + 1)
  have hpw : p * w + j < 2 ^ L / 2 := by
    have hl : 2 ^ d * w = 2 ^ L / 2 := tl_level_nodes L d (by omega)
    rw [← hl]
    have : (p + 1) * w ≤ 2 ^ d * w := Nat.mul_le_mul_right _ hp
    nlinarith
  rw [tl_getD_flatMap_range' _ (2 ^ L / 2) 0 L (fun e he => by
      rw [levelPass_snd_length]; exact tl_level_nodes L e he) _ (by
      have : (d + 1) * (2 ^ L / 2) ≤ L * (2 ^ L / 2) := Nat.mul_le_mul_right _ (by omega)
      nlinarith)]
  have h2 : 0 < 2 ^ L / 2 := by
    have h1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
    have h3 : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hdiv : (d * (2 ^ L / 2) + (p * w + j)) / (2 ^ L / 2) = d := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2, Nat.div_eq_of_lt hpw, zero_add]
  have hmod : (d * (2 ^ L / 2) + (p * w + j)) % (2 ^ L / 2) = p * w + j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpw]
  rw [add_assoc, hdiv, hmod, levelPass_snd_getD _ _ _ _ _ p j hp hj]

/-- Leaf slots: leaf `p < N` holds the direct word and leaf `n − 1 − p` the mirror word of the
same final work word (Rust: `put_word(leaves, path, direct)`, `put_word(leaves, n-1-path, mirror)`). -/
theorem buildLayout_leaf (phase : ℕ → ℤ) (compact : Bool) (diag : List ℤ) (L : ℕ)
    (hL : diag.length = 2 ^ L) (p : ℕ) (hp : p < 2 ^ L) :
    let X := (workAt phase (if compact then 1 else 0) (2 ^ L) (diag.map (fun x => (checkDiagonal x).1)) L).getD p 0
    let r := InvSqrt.roundedLeafIsigmas X (isigmaScale (treeDegree (2 ^ (L + 1))))
      (isigmaBounds (treeDegree (2 ^ (L + 1)))).1 (isigmaBounds (treeDegree (2 ^ (L + 1)))).2
    (buildLayout phase compact diag).leaves.getD p 0 = r.1 ∧
      (buildLayout phase compact diag).leaves.getD (2 ^ (L + 1) - 1 - p) 0 = r.2 := by
  intro X r
  rw [buildLayout_eq phase compact diag L hL]
  simp only []
  have hn : 2 ^ (L + 1) / 2 = 2 ^ L := by rw [pow_succ]; omega
  have hn2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  unfold leafWords
  constructor
  · rw [tl_getD_map_range _ _ _ _ (by omega), ite_eq_left (by omega)]
  · rw [tl_getD_map_range _ _ _ _ (by omega), ite_eq_right (by omega),
      show 2 ^ (L + 1) - 1 - (2 ^ (L + 1) - 1 - p) = p by omega]

/-- Every leaf word lies in the decoder interval `[V₋, V₊]` (the final clamp; no hypothesis). -/
theorem buildLayout_leaves_mem (phase : ℕ → ℤ) (compact : Bool) (diag : List ℤ) (v : ℕ)
    (hv : v ∈ (buildLayout phase compact diag).leaves) :
    (isigmaBounds (treeDegree (2 * diag.length))).1 ≤ v ∧
      v ≤ (isigmaBounds (treeDegree (2 * diag.length))).2 := by
  unfold buildLayout leafWords at hv
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨i, _, rfl⟩ := hv
  have hb : ∀ D : Degree, (isigmaBounds D).1 ≤ (isigmaBounds D).2 ∧
      (isigmaBounds D).2 < 2 ^ 64 := by
    intro D; cases D <;> simp [isigmaBounds]
  have hs : ∀ D : Degree, isigmaScale D < 2 ^ 64 := by intro D; cases D <;> simp [isigmaScale]
  -- the final clamp of each word is applied to a value below 2^128
  have key : ∀ (x : ℕ) (D : Degree),
      (isigmaBounds D).1 ≤ (InvSqrt.roundedLeafIsigmas x (isigmaScale D)
          (isigmaBounds D).1 (isigmaBounds D).2).1 ∧
        (InvSqrt.roundedLeafIsigmas x (isigmaScale D) (isigmaBounds D).1
          (isigmaBounds D).2).1 ≤ (isigmaBounds D).2 ∧
      (isigmaBounds D).1 ≤ (InvSqrt.roundedLeafIsigmas x (isigmaScale D)
          (isigmaBounds D).1 (isigmaBounds D).2).2 ∧
        (InvSqrt.roundedLeafIsigmas x (isigmaScale D) (isigmaBounds D).1
          (isigmaBounds D).2).2 ≤ (isigmaBounds D).2 := by
    intro x D
    obtain ⟨h1, h2⟩ := hb D
    have hsD := hs D
    unfold InvSqrt.roundedLeafIsigmas
    simp only []
    generalize hc : InvSqrt.clipped x (8192 * 2 ^ 64) (18432 * 2 ^ 64) = cx
    generalize hvv : cx / 2 ^ 15 % 2 ^ 64 + (if InvSqrt.roundUp (decide (cx % 2 ^ 64 % 32768 > 16384))
      (decide (cx % 2 ^ 64 % 32768 = 16384)) false then 1 else 0) = vv
    have hvle : vv ≤ 2 ^ 64 := by
      rw [← hvv]; have := Nat.mod_lt (cx / 2 ^ 15) (show 0 < 2 ^ 64 by positivity); split_ifs <;> omega
    have htt : InvSqrt.iter vv (InvSqrt.seed vv) 4 < 2 ^ 64 := by
      unfold InvSqrt.iter; rw [Function.iterate_succ_apply']; exact update_lt _ _
    generalize InvSqrt.iter vv (InvSqrt.seed vv) 4 = t at htt
    have hd : InvSqrt.directWord vv t (isigmaScale D) < 2 ^ 128 := by
      rw [directWord_eq]
      have : isigmaScale D * vv * t ≤ 2 ^ 64 * 2 ^ 64 * 2 ^ 64 :=
        Nat.mul_le_mul (Nat.mul_le_mul hsD.le hvle) htt.le
      omega
    have hm : InvSqrt.mirrorWord t (isigmaScale D) < 2 ^ 128 := mirrorWord_lt htt hsD
    rw [clipped_eq hd (by omega) (by omega), clipped_eq hm (by omega) (by omega)]
    omega
  by_cases h : i < 2 * diag.length / 2
  · rw [ite_eq_left h]; exact ⟨(key _ _).1, (key _ _).2.1⟩
  · rw [ite_eq_right h]; exact ⟨(key _ _).2.2.1, (key _ _).2.2.2⟩

/-- On admitted root words, with phase words below `2^64` in magnitude: no failure, and every
node word reads back from its cell (8 bytes compact; 12 bytes for `compact = false`) as a signed integer of
magnitude below `2^(64−c)` (`pair_node_fits` at every node). -/
theorem buildLayout_admitted (phase : ℕ → ℤ)
    (hP : ∀ i < 512, -(2 : ℤ) ^ 64 < phase i ∧ phase i < 2 ^ 64) (compact : Bool)
    (diag : List ℤ) (L : ℕ) (hL : diag.length = 2 ^ L) (_hL1 : 1 ≤ L) (hL9 : L ≤ 9)
    (hadm : ∀ x ∈ diag, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88) :
    (buildLayout phase compact diag).bad = false ∧
      ∀ w ∈ (buildLayout phase compact diag).nodes,
        w < 2 ^ 128 ∧ |asSigned 128 w| < 2 ^ (64 - (if compact then 1 else 0)) ∧
          asSigned (96 - 32 * (if compact then 1 else 0)) w = asSigned 128 w := by
  have hr : ∀ d ∈ diag, -2 ^ 127 ≤ d ∧ d < 2 ^ 127 := fun d hd => by
    have := hadm d hd; constructor <;> omega
  constructor
  · cases h : (buildLayout phase compact diag).bad
    · rfl
    · obtain ⟨d, hd, hn⟩ := (buildLayout_bad_iff phase compact diag hr).1 h
      exact absurd (hadm d hd) hn
  · set c := if compact then 1 else 0 with hcdef
    have hc : c ≤ 1 := by rw [hcdef]; split_ifs <;> omega
    set cur := diag.map (fun x => (checkDiagonal x).1)
    have hcur : cur.length = 2 ^ L := by simp [cur, hL]
    have hcadm : ∀ x ∈ cur, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88 := by
      intro x hx
      simp only [cur, List.mem_map] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      rw [checkDiagonal_eq d (hr d hd).1 (hr d hd).2, ite_eq_left (hadm d hd)]
      have := hadm d hd
      simp only []
      omega
    rw [buildLayout_eq phase compact diag L hL]
    simp only []
    intro w hw
    simp only [List.mem_flatMap, List.mem_range] at hw
    obtain ⟨e, he, hw⟩ := hw
    unfold levelPass at hw
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hw
    obtain ⟨p, hp, j, hj, rfl⟩ := hw
    obtain ⟨hlen, hadmW⟩ := workAt_admitted phase c L cur hcur hcadm e (by omega)
    set W := workAt phase c (2 ^ L) cur e
    set ww := 2 ^ L / 2 ^ (e + 1)
    have hww : 0 < ww := by show 0 < 2 ^ L / 2 ^ (e + 1); rw [tl_pow_div L (e + 1) (by omega)]; positivity
    have hsz : 2 ^ e * (2 * ww) = 2 ^ L := tl_level_size L e he
    have hidx : 2 * p * ww + 2 * j + 1 < 2 ^ L := by
      have : (p + 1) * (2 * ww) ≤ 2 ^ e * (2 * ww) := Nat.mul_le_mul_right _ hp
      nlinarith
    have hgetW : ∀ k < 2 ^ L, 16 * 2 ^ 64 < W.getD k 0 ∧ W.getD k 0 < 2 ^ 88 := fun k hk => by
      apply hadmW; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    obtain ⟨a1, a2⟩ := hgetW (2 * p * ww + 2 * j) (by omega)
    obtain ⟨b1, b2⟩ := hgetW (2 * p * ww + 2 * j + 1) hidx
    have hph : ww + j < 512 := by
      have : ww * 2 ^ (e + 1) = 2 ^ L := by
        show 2 ^ L / 2 ^ (e + 1) * 2 ^ (e + 1) = 2 ^ L
        rw [tl_pow_div L (e + 1) (by omega), ← pow_add]; congr 1; omega
      have h512 : 2 ^ L ≤ 512 := by
        calc 2 ^ L ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hL9
          _ = 512 := by norm_num
      have : ww * 2 ≤ 2 ^ L := by
        rw [← this]; exact Nat.mul_le_mul_left _ (by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    obtain ⟨f1, f2⟩ := pair_node_fits _ _ (phase (ww + j)) c a1 a2 b1 b2 (hP _ hph).1 (hP _ hph).2 hc
    refine ⟨?_, f1, f2⟩
    unfold roundedPair nodeWord wrapSub
    simp only []
    exact Nat.mod_lt _ (by positivity)

end FalconQ64.Math
