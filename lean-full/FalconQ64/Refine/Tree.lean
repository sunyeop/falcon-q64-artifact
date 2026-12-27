/-
The PHASE table and the refinement of `build` and its depth-first tree `descend`.

Rust: `preparation/strict_tree.rs`: `PHASE` / `q64_projections`, `put_word`,
  `TreeConfig`, `rounded_leaf_isigmas`, `descend` with its frequency
  loop, `build` with the admission loop;
  `point_table.rs::PROJECTION` (the certified Q96 projection words).
Extracted (`Generated/Funs`): `put_word`, `PROJECTION`, `q64_projections`, `PHASE`,
  `descend_loop`, `descend` (a `partial_fixpoint`), `build_loop`, `build`.
Paper: Algorithm `alg:expand` `Visit`, Appendix A.5 (stored word ranges)
  and Appendix B.3 (projection words and strict projection bound).
Spec target: `Spec.Tree.buildLayout` (`Spec/Tree.lean`), a breadth-first model of the same words.

PHASE table: `PHASE_spec` (the extracted table is `phaseOf PROJECTION`) and the bound
`|PHASE[i]| < 2^64` for all `i < 512`, by the projection and cosine bounds in Appendix B.3
for all angle slots and a separate check of the unused index zero. The eight kernel checks
of 64 rows each remain available as a cross-check. The theorem `phaseTable_close` bounds
the difference between PHASE and the true projection factors `kappaTrue` of the extracted
slope table by `3u/4`, using the projection certificate and exact rounding.

Tree: `build` checks every diagonal word against the admission interval first and returns 1
without writing the tree if one fails (`build_loop_triple`). Otherwise `descend` visits the tree
depth first, as the C `q64_descend`: the node `(d, p)` computes its node words and the two child
blocks, then calls itself on the left and on the right child. `descend_spec` proves, by
induction on `L − d`, that the call writes the words of the breadth-first model at every slot of
its subtree (`NodeIn`, `LeafIn`: per depth a block of `N / 2^(d+1)` node slots, and the leaf slots
`[p sz, p sz + sz)` with their mirrors) and no other slot; the child blocks are the depth-`(d+1)`
work words of the model (`Math.workAt_succ_getD`), the node words are `Math.buildLayout_node`, the
leaf words `Math.buildLayout_leaf`. `build_spec` takes the root call and compares the buffers slot
by slot (`bytes_ext8`). The diagonal and child words are `i128` slices in the code (the child
blocks live in the caller's `work`), read `as u128` (`uv`, `uv_hcast`).
-/
import FalconQ64.Generated.Funs
import FalconQ64.Spec.Expand
import FalconQ64.Spec.Tree
import FalconQ64.Refine.Storage
import FalconQ64.Math.Theorem1
import FalconQ64.Cert.Projection
import FalconQ64.Refine.InvSqrt
import FalconQ64.Refine.TreeNode
import FalconQ64.Refine.FullProjectionRows

open Aeneas Aeneas.Std Result

namespace FalconQ64.Refine.Tree
open falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.Expand
open FalconQ64.Spec.Tree
open FalconQ64.Spec.Storage (leBytes segment numNodes slotBytes)
open FalconQ64.Refine (bytesOf)

/-! ### The PHASE table -/

/-- The Q64 phase words, `(PROJECTION[i] + 2^31) >> 32` (`q64_projections`). -/
def phaseTable : ℕ → ℤ := phaseOf projectionTable

/-- The projection certificate on the extracted tables: `projRowsOk` evaluated by the kernel on
`PROJECTION` and `SLOPE` (chunked `decide +kernel`, walking the lists once), then
`Cert.Projection.projCheck_sound` and `projection_close`. -/
theorem proj_chunk0 : Cert.Projection.projRowsOk projectionTable slopeTable 1 64 = true := by
  decide +kernel

theorem proj_chunk1 : Cert.Projection.projRowsOk projectionTable slopeTable 65 64 = true := by
  decide +kernel

theorem proj_chunk2 : Cert.Projection.projRowsOk projectionTable slopeTable 129 64 = true := by
  decide +kernel

theorem proj_chunk3 : Cert.Projection.projRowsOk projectionTable slopeTable 193 64 = true := by
  decide +kernel

theorem proj_chunk4 : Cert.Projection.projRowsOk projectionTable slopeTable 257 64 = true := by
  decide +kernel

theorem proj_chunk5 : Cert.Projection.projRowsOk projectionTable slopeTable 321 64 = true := by
  decide +kernel

theorem proj_chunk6 : Cert.Projection.projRowsOk projectionTable slopeTable 385 64 = true := by
  decide +kernel

theorem proj_chunk7 : Cert.Projection.projRowsOk projectionTable slopeTable 449 63 = true := by
  decide +kernel

theorem projection_witness : Cert.Projection.ProjectionWitness projectionTable slopeTable :=
  Cert.Projection.projCheck_sound _ _
    (Cert.Projection.projRowsOk_of_chunks _ _ proj_chunk0 proj_chunk1 proj_chunk2 proj_chunk3
      proj_chunk4 proj_chunk5 proj_chunk6 proj_chunk7)

theorem projection_close_code : Cert.Projection.ProjectionClose projectionTable slopeTable :=
  Cert.Projection.projection_close _ _ projection_witness

/-- Appendix B.3 for the actual preparation and signing constants. This certificate
precedes construction of the tree, so its strict bound is available inside `descend`. -/
theorem phase_projection : Math.FullProjection.Certificate
    Refine.Spectrum.twiddleTable projectionTable phaseTable Refine.FixedLimb.codeTables :=
  Math.FullProjection.certify Refine.Spectrum.twiddleTable_close projection_witness
    (fun _ => rfl) Refine.FixedLimb.codeTables_slope_one
    Refine.FullProjection.code_row Refine.FullProjection.code_rotation

/-- Undo the Q64 scaling of the B.3 bound on the rounded projection coefficient. -/
theorem phase_slot_bounded (a j : ℕ) (ha : a ≤ 8) (hj : j < 2^a) :
    -(2 : ℤ)^64 < phaseTable (2^a+j) ∧ phaseTable (2^a+j) < 2^64 := by
  have h := phase_projection.all_angles a ha j hj
  have hm := h.magnitude
  rw [Math.FullProjection.round64, ← h.coefficient, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2^64), div_lt_iff₀ (by positivity), one_mul] at hm
  apply abs_lt.mp
  exact_mod_cast hm

/-- Row check: `-2^64 < phaseTable i < 2^64`. -/
def phaseOk (i : ℕ) : Bool :=
  decide (-(2 : ℤ) ^ 64 < phaseTable i) && decide (phaseTable i < 2 ^ 64)

/-- Rows `start, …, start + len − 1`. -/
def phaseRowsOk (start len : ℕ) : Bool := (List.range len).all fun k => phaseOk (start + k)

theorem phase_rows_ok_0 : phaseRowsOk 0 64 = true := by decide +kernel
theorem phase_rows_ok_1 : phaseRowsOk 64 64 = true := by decide +kernel
theorem phase_rows_ok_2 : phaseRowsOk 128 64 = true := by decide +kernel
theorem phase_rows_ok_3 : phaseRowsOk 192 64 = true := by decide +kernel
theorem phase_rows_ok_4 : phaseRowsOk 256 64 = true := by decide +kernel
theorem phase_rows_ok_5 : phaseRowsOk 320 64 = true := by decide +kernel
theorem phase_rows_ok_6 : phaseRowsOk 384 64 = true := by decide +kernel
theorem phase_rows_ok_7 : phaseRowsOk 448 64 = true := by decide +kernel

/-! Independent integer cross-check of the PHASE bound. -/

theorem phaseRowsOk_get (start len : ℕ) (h : phaseRowsOk start len = true) (k : ℕ) (hk : k < len) :
    phaseOk (start + k) = true := by
  unfold phaseRowsOk at h
  exact List.all_eq_true.mp h k (List.mem_range.mpr hk)

theorem phaseOk_all (i : ℕ) (hi : i < 512) : phaseOk i = true := by
  obtain ⟨c, hc, k, hk, rfl⟩ : ∃ c < 8, ∃ k < 64, i = 64 * c + k :=
    ⟨i / 64, by omega, i % 64, by omega, by omega⟩
  interval_cases c
  · exact phaseRowsOk_get 0 64 phase_rows_ok_0 k hk
  · exact phaseRowsOk_get 64 64 phase_rows_ok_1 k hk
  · exact phaseRowsOk_get 128 64 phase_rows_ok_2 k hk
  · exact phaseRowsOk_get 192 64 phase_rows_ok_3 k hk
  · exact phaseRowsOk_get 256 64 phase_rows_ok_4 k hk
  · exact phaseRowsOk_get 320 64 phase_rows_ok_5 k hk
  · exact phaseRowsOk_get 384 64 phase_rows_ok_6 k hk
  · exact phaseRowsOk_get 448 64 phase_rows_ok_7 k hk

/-- Every positive index below 512 has the form `2^a+j` of Appendix B.3.
The unused zeroth entry is checked directly. This supplies the phase hypothesis
of `Refine.TreeNode.rounded_pair_triple` and `Math.Theorem1.PhaseBounded`. -/
theorem phaseTable_bounded : ∀ i < 512, -(2 : ℤ) ^ 64 < phaseTable i ∧ phaseTable i < 2 ^ 64 := by
  intro i hi
  by_cases h0 : i = 0
  · subst i
    decide +kernel
  have ha : Nat.log2 i ≤ 8 := Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr hi)
  have hlo := Nat.log2_self_le h0
  have hhi := Nat.lt_log2_self (n := i)
  rw [pow_succ] at hhi
  have hs := phase_slot_bounded (Nat.log2 i) (i - 2^Nat.log2 i) ha (by omega)
  rwa [Nat.add_sub_of_le hlo] at hs

/-- The projection words are far inside the `i128` range (from `|PHASE| < 2^64`). -/
theorem projection_bound (j : ℕ) (hj : j < 512) :
    -(2 : ℤ) ^ 97 < projectionTable j ∧ projectionTable j < 2 ^ 97 := by
  obtain ⟨h1, h2⟩ := phaseTable_bounded j hj
  unfold phaseTable phaseOf at h1 h2
  have e1 : (2 : ℤ) ^ 31 = 2147483648 := by norm_num
  have e2 : (2 : ℤ) ^ 32 = 4294967296 := by norm_num
  have e3 : (2 : ℤ) ^ 64 = 18446744073709551616 := by norm_num
  have e4 : (2 : ℤ) ^ 97 = 158456325028528675187087900672 := by norm_num
  simp only [e1, e2, e3, e4] at h1 h2 ⊢
  constructor <;> omega

/-- Values of a 512-word `i128` table. -/
def PV (source : Std.Array Std.I128 512#usize) : ℕ → ℤ := fun i => (source.val.getD i 0#i128).val

theorem q64p_body_triple (source words : Std.Array Std.I128 512#usize) (j : Std.Usize) (hj : j.val ≤ 512)
    (hb : ∀ k < 512, -(2:ℤ)^97 < PV source k ∧ PV source k < 2^97)
    (hinv : ∀ k < j.val, (words.val.getD k 0#i128).val = FalconQ64.Spec.Expand.phaseOf (PV source) k) :
    preparation.strict_tree.q64_projections_loop.body source words j ⦃ r =>
      match r with
      | .done y => ∀ k < 512, (y.val.getD k 0#i128).val = FalconQ64.Spec.Expand.phaseOf (PV source) k
      | .cont x' => (x'.2.val ≤ 512 ∧ ∀ k < x'.2.val,
          (x'.1.val.getD k 0#i128).val = FalconQ64.Spec.Expand.phaseOf (PV source) k) ∧
          512 - x'.2.val < 512 - j.val ⦄ := by
  unfold preparation.strict_tree.q64_projections_loop.body
  simp only [lift, bind_ok]
  split
  · rename_i h
    have hj5 : j.val < 512 := by scalar_tac
    have hb' := hb j.val hj5
    step as ⟨i1, hi1⟩
    have hv : i1.val = PV source j.val := by
      rw [hi1]; unfold PV; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; rfl
    step as ⟨i2, hi2, hi2'⟩
    have hs : (1 : ℤ) <<< 31 = 2 ^ 31 := by decide
    have hi2v : i2.val = 2 ^ 31 := by
      rw [hi2, hs]; norm_num [Int.bmod_def, I128.size, I128.numBits]
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4, hi4'⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    intro k hk
    have h4 : i4.val = FalconQ64.Spec.Expand.phaseOf (PV source) j.val := by
      rw [hi4, hi3, hv, hi2v, Int.shiftRight_eq_div_pow]
      unfold FalconQ64.Spec.Expand.phaseOf
      norm_num
    rw [ha]
    simp only [Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hjk : j.val = k
    · subst hjk
      have hl : j.val < (words.val).length := by simp; omega
      simp [h4, hj5]
    · simp only [hjk, ite_false]
      have := hinv k (by omega)
      simpa [List.getD_eq_getElem?_getD] using this
  · rename_i h
    simp only [WP.spec_ok]
    have : j.val = 512 := by scalar_tac
    rw [this] at hinv
    exact hinv

theorem q64p_triple (source : Std.Array Std.I128 512#usize)
    (hb : ∀ k < 512, -(2:ℤ)^97 < PV source k ∧ PV source k < 2^97) :
    preparation.strict_tree.q64_projections_loop source (Std.Array.repeat 512#usize 0#i128) 0#usize ⦃ y =>
      ∀ k < 512, (y.val.getD k 0#i128).val = FalconQ64.Spec.Expand.phaseOf (PV source) k ⦄ := by
  unfold preparation.strict_tree.q64_projections_loop
  apply loop.spec_decr_nat (fun x => 512 - x.2.val)
    (fun x => x.2.val ≤ 512 ∧ ∀ k < x.2.val, (x.1.val.getD k 0#i128).val = FalconQ64.Spec.Expand.phaseOf (PV source) k)
  · rintro ⟨w, j⟩ ⟨h1, h2⟩
    dsimp only
    refine WP.spec_mono (q64p_body_triple source w j h1 hb h2) ?_
    intro r hr; cases r <;> exact hr
  · refine ⟨by simp, ?_⟩
    intro k hk; simp at hk

/-- `PHASE` evaluates to the table `phaseOf PROJECTION` (no overflow in `source[j] + (1 << 31)`). -/
theorem PHASE_spec :
    ∃ tbl, preparation.strict_tree.PHASE = ok tbl ∧
      ∀ i < 512, (tbl.val.getD i 0#i128).val = phaseTable i := by
  unfold preparation.strict_tree.PHASE preparation.strict_tree.q64_projections
  exact FalconQ64.Refine.exists_ok_of_spec
    (q64p_triple preparation.point_table.PROJECTION (fun k hk => projection_bound k hk))

/-- The true projection factors of the code's tables (`Cert.Projection.kappaTrue`):
the selected coordinate of the unit phase of slot `i`. -/
noncomputable def kappaCode : ℕ → ℝ := Cert.Projection.kappaTrue slopeTable

/-- `PhaseClose` for the extracted tables: the projection certificate run on `PROJECTION` and `SLOPE`
(`Cert.Projection.ProjectionClose projectionTable slopeTable`: `|PROJECTION[i]/2^96 − κ_i| ≤ u/4`,
`|κ_i| ≤ 1`) plus the exact rounding `Math.Theorem1.phaseOf_round`
(`|PHASE[i]·2^32 − PROJECTION[i]| ≤ 2^31`, i.e. `u/2`): `|PHASE[i]/2^64 − κ_i| ≤ 3u/4`. -/
theorem phaseTable_close : Math.Theorem1.PhaseClose phaseTable kappaCode := by
  intro i h1 h2
  obtain ⟨c1, c2⟩ := projection_close_code i h1 h2
  refine ⟨?_, c2⟩
  have hr := Math.Theorem1.phaseOf_round projectionTable i
  have hr' : |((phaseOf projectionTable i * 2 ^ 32 - projectionTable i : ℤ) : ℝ)| ≤ 2 ^ 31 := by
    exact_mod_cast hr
  have e : (phaseTable i : ℝ) / 2 ^ 64 - (projectionTable i : ℝ) / 2 ^ 96 =
      ((phaseOf projectionTable i * 2 ^ 32 - projectionTable i : ℤ) : ℝ) / 2 ^ 96 := by
    unfold phaseTable; push_cast; ring
  have h3 : |(phaseTable i : ℝ) / 2 ^ 64 - (projectionTable i : ℝ) / 2 ^ 96| ≤ 2 ^ 31 / 2 ^ 96 := by
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 96)]
    exact div_le_div_of_nonneg_right hr' (by positivity)
  have h4 := abs_sub_le ((phaseTable i : ℝ) / 2 ^ 64) ((projectionTable i : ℝ) / 2 ^ 96) (kappaCode i)
  unfold kappaCode at h4 ⊢
  unfold Math.Spectrum.u
  have e2 : (2 : ℝ) ^ 31 / 2 ^ 96 = 1 / 2 * (1 / 2 ^ 64) := by norm_num
  rw [e2] at h3
  linarith

/-! ### List helpers -/

/-- `l` with the entries `[o, o + vals.length)` replaced by `vals`. -/
def setRange {α : Type} (l : List α) (o : ℕ) (vals : List α) : List α :=
  l.take o ++ vals ++ l.drop (o + vals.length)

/-- A root-interval word: `DIAGONAL_MIN < x < DIAGONAL_MAX`. After the admission check of `build`
every diagonal word is one, and so is every child word (`pair_children_admitted`). -/
def Admitted (x : ℕ) : Prop := 16 * 2 ^ 64 < x ∧ x < 2 ^ 88

theorem getElem?_setRange {α : Type} (B L : List α) (o i : ℕ) (ho : o ≤ B.length) :
    (setRange B o L)[i]? = if i < o then B[i]? else if i < o + L.length then L[i - o]? else B[i]? := by
  unfold setRange
  have htl : (B.take o).length = o := by simp; omega
  split_ifs with h1 h2
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
  · rw [List.append_assoc, List.getElem?_append_right (by omega), htl,
      List.getElem?_append_left (by omega)]
  · rw [List.append_assoc, List.getElem?_append_right (by omega), htl,
      List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1; omega

theorem segment_setRange_out (B L : List ℕ) (o a len : ℕ) (ho : o ≤ B.length)
    (h : a + len ≤ o ∨ o + L.length ≤ a) :
    FalconQ64.Spec.Storage.segment (setRange B o L) a len = FalconQ64.Spec.Storage.segment B a len := by
  unfold FalconQ64.Spec.Storage.segment
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop,
    getElem?_setRange _ _ _ _ ho]
  split_ifs <;> first | rfl | omega

theorem segment_setRange_self (B L : List ℕ) (o : ℕ) (h : o + L.length ≤ B.length) :
    FalconQ64.Spec.Storage.segment (setRange B o L) o L.length = L := by
  unfold FalconQ64.Spec.Storage.segment
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_drop, getElem?_setRange _ _ _ _ (by omega)]
  split_ifs <;> first | omega | (congr 1; omega) | (rw [List.getElem?_eq_none (by omega)])

theorem setRange_put (B X : List ℕ) (k W : ℕ) (h : X.length = W) :
    B.take k ++ X ++ B.drop (k + W) = setRange B k X := by subst h; rfl

theorem length_leBytes (W x : ℕ) : (FalconQ64.Spec.Storage.leBytes W x).length = W := by
  simp [FalconQ64.Spec.Storage.leBytes]

theorem length_flatMap_leBytes (W : ℕ) (l : List ℕ) :
    (l.flatMap (FalconQ64.Spec.Storage.leBytes W)).length = W * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, FalconQ64.Spec.Storage.leBytes, ih]; ring

theorem spec_of_eq {α : Type} {m : Result α} {v : α} (h : m = ok v) : m ⦃ r => r = v ⦄ := by
  rw [h]; simp [WP.spec_ok]

theorem fromU32Bool_val' (b : Bool) : (core.convert.num.FromU32Bool.from b).val = b.toNat := by
  cases b <;> rfl

theorem admitted_add (x y : ℕ) (hx : Admitted x) (hy : Admitted y) :
    2 ^ 64 ≤ x + y ∧ x + y < 2 ^ 128 := by
  unfold Admitted at hx hy; constructor <;> omega

theorem getD_set' {α : Type} (l : List α) (j k : ℕ) (v d : α) (hj : j < l.length) :
    (l.set j v).getD k d = if k = j then v else l.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : k = j
  · subst h; simp [hj]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- The phase words as an array (`PHASE = ok phaseArr`). -/
noncomputable def phaseArr : Std.Array Std.I128 512#usize := Classical.choose PHASE_spec

theorem PHASE_eq : preparation.strict_tree.PHASE = ok phaseArr := (Classical.choose_spec PHASE_spec).1

theorem phaseArr_get (i : ℕ) (hi : i < 512) : (phaseArr.val.getD i 0#i128).val = phaseTable i :=
  (Classical.choose_spec PHASE_spec).2 i hi

/-! ### Slots of eight bytes -/

/-- The eight bytes of slot `s` of a byte string (`put_word` writes slot `j` at bytes
`[8 j, 8 j + 8)`, `WORD_BYTES = 8`). -/
def seg8 (b : List ℕ) (s : ℕ) : List ℕ := FalconQ64.Spec.Storage.segment b (8 * s) 8

theorem seg8_put (b : List ℕ) (j s x : ℕ) (hj : 8 * j + 8 ≤ b.length) :
    seg8 (b.take (8 * j) ++ leBytes 8 x ++ b.drop (8 * j + 8)) s =
      if s = j then leBytes 8 x else seg8 b s := by
  rw [setRange_put _ _ _ _ (length_leBytes 8 x)]
  unfold seg8
  split_ifs with h
  · subst h
    have := segment_setRange_self b (leBytes 8 x) (8 * s) (by rw [length_leBytes]; exact hj)
    rw [length_leBytes] at this
    exact this
  · apply segment_setRange_out _ _ _ _ _ (by omega)
    rw [length_leBytes]
    by_cases h' : s < j
    · left; omega
    · right; omega

theorem length_put (b : List ℕ) (j x : ℕ) (hj : 8 * j + 8 ≤ b.length) :
    (b.take (8 * j) ++ leBytes 8 x ++ b.drop (8 * j + 8)).length = b.length := by
  simp only [List.length_append, List.length_take, List.length_drop, length_leBytes]; omega

/-- Two byte strings of `8 K` bytes are equal when all their `K` slots are. -/
theorem bytes_ext8 (l1 l2 : List ℕ) (K : ℕ) (h1 : l1.length = 8 * K) (h2 : l2.length = 8 * K)
    (h : ∀ s < K, seg8 l1 s = seg8 l2 s) : l1 = l2 := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 8 * K
  · have hs := h (i / 8) (by omega)
    have e : ∀ l : List ℕ, l[i]? = (seg8 l (i / 8))[i % 8]? := by
      intro l
      unfold seg8 FalconQ64.Spec.Storage.segment
      rw [List.getElem?_take_of_lt (Nat.mod_lt _ (by norm_num)), List.getElem?_drop]
      congr 1; omega
    rw [e l1, e l2, hs]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem seg8_flatMap (ws : List ℕ) (s : ℕ) (hs : s < ws.length) :
    seg8 (ws.flatMap (leBytes 8)) s = leBytes 8 (ws.getD s 0) := by
  unfold seg8
  rw [FalconQ64.Math.Storage.segment_flatMap ws (leBytes 8) 8 (fun a => length_leBytes 8 a) s hs,
    List.getD_eq_getElem _ _ hs]

/-! ### The subtree of a node of `descend`

At depth `d` (`0 ≤ d ≤ L`, `N = 2^L` root words, `n = 2 N`) a node has `sz L d = N / 2^d`
diagonal words and writes `hw L d = N / 2^(d+1)` node words at each depth `e` with `d ≤ e < L`:
the node of path `p` covers slots `[e Q + p hw, e Q + p hw + hw)` (`Q = N / 2 = quarter`) and
the leaf slots `[p sz, p sz + sz)` and their mirror images `n − 1 − ·`. -/

/-- Words per depth of the subtree of a node of depth `d`: `N / 2^(d+1)` (Rust `half`). -/
def hw (L d : ℕ) : ℕ := 2 ^ L / 2 ^ (d + 1)

/-- Diagonal words of a node of depth `d`: `N / 2^d` (Rust `vals.len()`). -/
def sz (L d : ℕ) : ℕ := 2 ^ L / 2 ^ d

/-- Node slot `s` lies in the subtree of node `(d, p)`. -/
def NodeIn (L d p s : ℕ) : Prop :=
  ∃ e, d ≤ e ∧ e < L ∧ e * (2 ^ L / 2) + p * hw L d ≤ s ∧ s < e * (2 ^ L / 2) + p * hw L d + hw L d

/-- Leaf slot `s` lies in the subtree of node `(d, p)` (direct or mirror slot). -/
def LeafIn (L d p s : ℕ) : Prop :=
  (p * sz L d ≤ s ∧ s < p * sz L d + sz L d) ∨
    (2 * 2 ^ L - p * sz L d - sz L d ≤ s ∧ s < 2 * 2 ^ L - p * sz L d)

theorem sz_eq (L d : ℕ) (hd : d ≤ L) : sz L d = 2 ^ (L - d) := FalconQ64.Math.tl_pow_div L d hd

theorem hw_eq_sz (L d : ℕ) : hw L d = sz L (d + 1) := rfl

theorem sz_succ (L d : ℕ) (hd : d < L) : sz L d = 2 * sz L (d + 1) := by
  rw [sz_eq L d hd.le, sz_eq L (d + 1) hd, ← pow_succ']; congr 1; omega

theorem sz_pos (L d : ℕ) (hd : d ≤ L) : 0 < sz L d := by rw [sz_eq L d hd]; positivity

theorem nodeIn_split (L d p s : ℕ) (hd : d < L) :
    NodeIn L d p s ↔ (d * (2 ^ L / 2) + p * hw L d ≤ s ∧ s < d * (2 ^ L / 2) + p * hw L d + hw L d) ∨
      NodeIn L (d + 1) (2 * p) s ∨ NodeIn L (d + 1) (2 * p + 1) s := by
  by_cases hL : d + 1 < L
  · have h2 : hw L d = 2 * hw L (d + 1) := by
      rw [hw_eq_sz, hw_eq_sz, sz_succ L (d + 1) hL]
    have e1 : p * hw L d = 2 * (p * hw L (d + 1)) := by rw [h2]; ring
    have e2 : 2 * p * hw L (d + 1) = 2 * (p * hw L (d + 1)) := by ring
    have e3 : (2 * p + 1) * hw L (d + 1) = 2 * (p * hw L (d + 1)) + hw L (d + 1) := by ring
    unfold NodeIn
    constructor
    · rintro ⟨e, he1, he2, he3, he4⟩
      by_cases hed : e = d
      · subst hed; left; exact ⟨he3, he4⟩
      · right
        by_cases hs : s < e * (2 ^ L / 2) + 2 * (p * hw L (d + 1)) + hw L (d + 1)
        · left; exact ⟨e, by omega, he2, by omega, by omega⟩
        · right; exact ⟨e, by omega, he2, by omega, by omega⟩
    · rintro (⟨h1, h2'⟩ | ⟨e, he1, he2, he3, he4⟩ | ⟨e, he1, he2, he3, he4⟩)
      · exact ⟨d, le_rfl, hd, h1, h2'⟩
      · exact ⟨e, by omega, he2, by omega, by omega⟩
      · exact ⟨e, by omega, he2, by omega, by omega⟩
  · have hL' : d + 1 = L := by omega
    unfold NodeIn
    constructor
    · rintro ⟨e, he1, he2, he3, he4⟩
      have : e = d := by omega
      subst this; left; exact ⟨he3, he4⟩
    · rintro (⟨h1, h2'⟩ | ⟨e, he1, he2, -, -⟩ | ⟨e, he1, he2, -, -⟩)
      · exact ⟨d, le_rfl, hd, h1, h2'⟩
      · omega
      · omega

theorem leafIn_split (L d p s : ℕ) (hd : d < L) (hp : p < 2 ^ d) :
    LeafIn L d p s ↔ LeafIn L (d + 1) (2 * p) s ∨ LeafIn L (d + 1) (2 * p + 1) s := by
  have h2 := sz_succ L d hd
  have e1 : p * sz L d = 2 * (p * sz L (d + 1)) := by rw [h2]; ring
  have e2 : 2 * p * sz L (d + 1) = 2 * (p * sz L (d + 1)) := by ring
  have e3 : (2 * p + 1) * sz L (d + 1) = 2 * (p * sz L (d + 1)) + sz L (d + 1) := by ring
  -- the subtree lies inside the first half of the leaves
  have hb : p * sz L d + sz L d ≤ 2 ^ L := by
    have : (p + 1) * sz L d ≤ 2 ^ d * sz L d := Nat.mul_le_mul_right _ hp
    rw [sz_eq L d hd.le, ← pow_add, show d + (L - d) = L by omega] at this
    rw [sz_eq L d hd.le] at *; nlinarith
  unfold LeafIn
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · by_cases hs : s < 2 * (p * sz L (d + 1)) + sz L (d + 1)
      · left; left; omega
      · right; left; omega
    · by_cases hs : 2 * 2 ^ L - 2 * (p * sz L (d + 1)) - sz L (d + 1) ≤ s
      · left; right; omega
      · right; right; omega
  · rintro ((⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩))
    · left; omega
    · right; omega
    · left; omega
    · right; omega

/-! ### The frequency loop of `descend` -/

/-- A word of `vals`/`work` (`i128` in the code) read as `u128`, as `descend` does (`as u128`). -/
def uv (x : Std.I128) : ℕ := (IScalar.hcast UScalarTy.U128 x).val

/-- Writing `l as i128` and reading it back `as u128` gives `l`. -/
theorem uv_hcast (l : Std.U128) : uv (UScalar.hcast IScalarTy.I128 l) = l.val := by
  unfold uv
  have h : l.val < 2 ^ 128 := by have := l.hBounds; simpa using this
  rw [IScalar.hcast_val_eq, UScalar.hcast_val_eq]
  simp only [UScalarTy.U128_numBits_eq, IScalarTy.I128_numBits_eq]
  have e : (l.val : ℤ).bmod (2 ^ 128) % 2 ^ 128 = (l.val : ℤ) := by
    have h1 : (l.val : ℤ).bmod (2 ^ 128) % ((2 ^ 128 : ℕ) : ℤ) = (l.val : ℤ) % ((2 ^ 128 : ℕ) : ℤ) :=
      Int.bmod_emod
    rw [Nat.cast_pow, Nat.cast_ofNat] at h1
    rw [h1, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h)]
  rw [e]
  simp

/-- The pair `j` of a node with diagonal words `vals` and `half` words per child. -/
def rp (vals : Slice Std.I128) (half j : ℕ) : ℕ × ℕ × ℕ :=
  TreeNode.roundedPair (uv (vals.val.getD (2 * j) 0#i128)) (uv (vals.val.getD (2 * j + 1) 0#i128))
    (phaseTable (half + j)) 1

theorem descend_loop_body (vals : Slice Std.I128) (half offset : Std.Usize) (nodes0 : List ℕ)
    (nodes : Slice Std.U8) (left right : Slice Std.I128) (j : Std.Usize)
    (hv : vals.length = 2 * half.val) (hph : 2 * half.val ≤ 512)
    (hn : 8 * (offset.val + half.val) ≤ nodes0.length)
    (hadm : ∀ i < 2 * half.val, Admitted (uv (vals.val.getD i 0#i128)))
    (hj : j.val ≤ half.val) (hl : left.length = half.val) (hr : right.length = half.val)
    (hnl : nodes.length = nodes0.length)
    (hL : ∀ k < j.val, (uv (left.val.getD k 0#i128)) = (rp vals half.val k).1)
    (hR : ∀ k < j.val, (uv (right.val.getD k 0#i128)) = (rp vals half.val k).2.1)
    (hN1 : ∀ s, offset.val ≤ s → s < offset.val + j.val →
      seg8 (bytesOf nodes.val) s = leBytes 8 (rp vals half.val (s - offset.val)).2.2)
    (hN2 : ∀ s, (s < offset.val ∨ offset.val + j.val ≤ s) → seg8 (bytesOf nodes.val) s = seg8 nodes0 s) :
    preparation.strict_tree.descend_loop.body vals half offset nodes left right j ⦃ r =>
      match r with
      | .done y => y.1.length = nodes0.length ∧ y.2.1.length = half.val ∧ y.2.2.length = half.val ∧
          (∀ k < half.val, (uv (y.2.1.val.getD k 0#i128)) = (rp vals half.val k).1) ∧
          (∀ k < half.val, (uv (y.2.2.val.getD k 0#i128)) = (rp vals half.val k).2.1) ∧
          (∀ s, offset.val ≤ s → s < offset.val + half.val →
            seg8 (bytesOf y.1.val) s = leBytes 8 (rp vals half.val (s - offset.val)).2.2) ∧
          (∀ s, (s < offset.val ∨ offset.val + half.val ≤ s) → seg8 (bytesOf y.1.val) s = seg8 nodes0 s)
      | .cont x => (x.2.2.2.val ≤ half.val ∧ x.2.1.length = half.val ∧ x.2.2.1.length = half.val ∧
          x.1.length = nodes0.length ∧
          (∀ k < x.2.2.2.val, (uv (x.2.1.val.getD k 0#i128)) = (rp vals half.val k).1) ∧
          (∀ k < x.2.2.2.val, (uv (x.2.2.1.val.getD k 0#i128)) = (rp vals half.val k).2.1) ∧
          (∀ s, offset.val ≤ s → s < offset.val + x.2.2.2.val →
            seg8 (bytesOf x.1.val) s = leBytes 8 (rp vals half.val (s - offset.val)).2.2) ∧
          (∀ s, (s < offset.val ∨ offset.val + x.2.2.2.val ≤ s) →
            seg8 (bytesOf x.1.val) s = seg8 nodes0 s)) ∧
          half.val - x.2.2.2.val < half.val - j.val ⦄ := by
  unfold preparation.strict_tree.descend_loop.body
  simp only [lift, bind_ok, PHASE_eq]
  split
  · rename_i h
    have hjh : j.val < half.val := by scalar_tac
    step as ⟨i0, hi0⟩
    step as ⟨x, hx⟩
    step as ⟨i2, hi2⟩
    step as ⟨y, hy⟩
    step as ⟨i4, hi4⟩
    step as ⟨ph, hph'⟩
    have hxv : (IScalar.hcast UScalarTy.U128 x).val = (uv (vals.val.getD (2 * j.val) 0#i128)) := by
      unfold uv
      rw [hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac)]; simp [hi0]
    have hyv : (IScalar.hcast UScalarTy.U128 y).val = (uv (vals.val.getD (2 * j.val + 1) 0#i128)) := by
      unfold uv
      rw [hy, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac)]; simp [hi2, hi0]
    have hpv : ph.val = phaseTable (half.val + j.val) := by
      rw [hph', ← FalconQ64.Math.Theorem1.t1_getD_lt _ 0#i128 _ (by simp; omega), hi4,
        phaseArr_get _ (by omega)]
    have hax := hadm (2 * j.val) (by omega)
    have hay := hadm (2 * j.val + 1) (by omega)
    rw [← hxv] at hax
    rw [← hyv] at hay
    obtain ⟨s1, s2⟩ := admitted_add _ _ hax hay
    obtain ⟨p1, p2⟩ := phaseTable_bounded (half.val + j.val) (by omega)
    step with FalconQ64.Refine.TreeNode.rounded_pair_triple as ⟨lw, rw', node, hpost⟩
    have hpr : rp vals half.val j.val = (lw.val, rw'.val, node.val) := by
      rw [hpost, hxv, hyv, hpv]; rfl
    step as ⟨left1, hleft1⟩
    step as ⟨right1, hright1⟩
    step as ⟨i6, hi6⟩
    have h8 : 8 * i6.val + 8 ≤ nodes.length := by rw [hi6, hnl]; omega
    obtain ⟨nodes1, hn1, hn1v⟩ := FalconQ64.Refine.put_word_spec nodes i6 node h8
    rw [hn1]
    simp only [bind_ok]
    step as ⟨j1, hj1⟩
    have hBl : (bytesOf nodes.val).length = nodes.length := by simp [bytesOf]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
    · rw [hleft1, Slice.set_length]; exact hl
    · rw [hright1, Slice.set_length]; exact hr
    · have := congrArg List.length hn1v
      rw [length_put _ _ _ (by rw [hBl]; exact h8)] at this
      simp only [bytesOf, List.length_map] at this
      simp only [Slice.length] at hnl ⊢; omega
    · intro k hk
      rw [hleft1, Slice.set_val_eq, getD_set' _ _ _ _ _ (by simp only [Slice.length] at hl; omega)]
      split_ifs with hkj
      · rw [uv_hcast, hkj, hpr]
      · exact hL k (by omega)
    · intro k hk
      rw [hright1, Slice.set_val_eq, getD_set' _ _ _ _ _ (by simp only [Slice.length] at hr; omega)]
      split_ifs with hkj
      · rw [uv_hcast, hkj, hpr]
      · exact hR k (by omega)
    · intro s hs1 hs2
      rw [hn1v, seg8_put _ _ _ _ (by rw [hBl]; exact h8)]
      split_ifs with hsj
      · rw [hsj, hi6, show offset.val + j.val - offset.val = j.val by omega, hpr]
      · exact hN1 s hs1 (by rw [hi6] at hsj; omega)
    · intro s hs
      rw [hn1v, seg8_put _ _ _ _ (by rw [hBl]; exact h8)]
      rw [ite_eq_right (by rw [hi6]; omega)]
      exact hN2 s (by omega)
  · rename_i h
    have hjh : j.val = half.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [hjh] at hL hR hN1 hN2
    exact ⟨hnl, hl, hr, hL, hR, hN1, hN2⟩

theorem descend_loop_spec (vals : Slice Std.I128) (half offset : Std.Usize) (left right : Slice Std.I128)
    (nodes : Slice Std.U8) (hv : vals.length = 2 * half.val) (hl : left.length = half.val)
    (hr : right.length = half.val) (hph : 2 * half.val ≤ 512)
    (hn : 8 * (offset.val + half.val) ≤ nodes.length)
    (hadm : ∀ i < 2 * half.val, Admitted (uv (vals.val.getD i 0#i128))) :
    preparation.strict_tree.descend_loop vals nodes half left right offset 0#usize ⦃ r =>
      r.1.length = nodes.length ∧ r.2.1.length = half.val ∧ r.2.2.length = half.val ∧
      (∀ k < half.val, (uv (r.2.1.val.getD k 0#i128)) = (rp vals half.val k).1) ∧
      (∀ k < half.val, (uv (r.2.2.val.getD k 0#i128)) = (rp vals half.val k).2.1) ∧
      (∀ s, offset.val ≤ s → s < offset.val + half.val →
        seg8 (bytesOf r.1.val) s = leBytes 8 (rp vals half.val (s - offset.val)).2.2) ∧
      (∀ s, (s < offset.val ∨ offset.val + half.val ≤ s) →
        seg8 (bytesOf r.1.val) s = seg8 (bytesOf nodes.val) s) ⦄ := by
  have hBl : (bytesOf nodes.val).length = nodes.length := by simp [bytesOf]
  have htr : preparation.strict_tree.descend_loop vals nodes half left right offset 0#usize ⦃ y =>
      y.1.length = (bytesOf nodes.val).length ∧ y.2.1.length = half.val ∧ y.2.2.length = half.val ∧
      (∀ k < half.val, (uv (y.2.1.val.getD k 0#i128)) = (rp vals half.val k).1) ∧
      (∀ k < half.val, (uv (y.2.2.val.getD k 0#i128)) = (rp vals half.val k).2.1) ∧
      (∀ s, offset.val ≤ s → s < offset.val + half.val →
        seg8 (bytesOf y.1.val) s = leBytes 8 (rp vals half.val (s - offset.val)).2.2) ∧
      (∀ s, (s < offset.val ∨ offset.val + half.val ≤ s) →
        seg8 (bytesOf y.1.val) s = seg8 (bytesOf nodes.val) s) ⦄ := by
    unfold preparation.strict_tree.descend_loop
    apply loop.spec_decr_nat (fun x => half.val - x.2.2.2.val)
      (fun x => x.2.2.2.val ≤ half.val ∧ x.2.1.length = half.val ∧ x.2.2.1.length = half.val ∧
          x.1.length = (bytesOf nodes.val).length ∧
          (∀ k < x.2.2.2.val, (uv (x.2.1.val.getD k 0#i128)) = (rp vals half.val k).1) ∧
          (∀ k < x.2.2.2.val, (uv (x.2.2.1.val.getD k 0#i128)) = (rp vals half.val k).2.1) ∧
          (∀ s, offset.val ≤ s → s < offset.val + x.2.2.2.val →
            seg8 (bytesOf x.1.val) s = leBytes 8 (rp vals half.val (s - offset.val)).2.2) ∧
          (∀ s, (s < offset.val ∨ offset.val + x.2.2.2.val ≤ s) →
            seg8 (bytesOf x.1.val) s = seg8 (bytesOf nodes.val) s))
    · rintro ⟨nd, lf, rt, j⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
      refine WP.spec_mono (descend_loop_body vals half offset (bytesOf nodes.val) nd lf rt j hv hph
        (by rw [hBl]; exact hn) hadm h1 h2 h3 h4 h5 h6 h7 h8) ?_
      intro r hr; cases r <;> exact hr
    · refine ⟨by simp, hl, hr, hBl.symm, by simp, by simp, ?_, ?_⟩
      · intro s h1 h2; simp at h2; omega
      · intro s _; rfl
  refine WP.spec_mono htr ?_
  intro y hy
  obtain ⟨a, b, c, d, e, f, g⟩ := hy
  exact ⟨by rw [a, hBl], b, c, d, e, f, g⟩
/-! ### `descend` -/

/-- The work array of the BFS model `Spec.Tree.buildLayout` at depth `d` (compact format). -/
def Wk (dv : List ℤ) (L d : ℕ) : List ℕ :=
  workAt phaseTable 1 (2 ^ L) (dv.map (fun x => (checkDiagonal x).1)) d

/-- Node word of slot `s` of the BFS model. -/
def NW (dv : List ℤ) (s : ℕ) : ℕ := (buildLayout phaseTable true dv).nodes.getD s 0

/-- Leaf word of slot `s` of the BFS model. -/
def LW (dv : List ℤ) (s : ℕ) : ℕ := (buildLayout phaseTable true dv).leaves.getD s 0

theorem Wk_admitted (dv : List ℤ) (L d : ℕ) (hdl : dv.length = 2 ^ L)
    (hadm : ∀ x ∈ dv, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88) (hd : d ≤ L) (i : ℕ) (hi : i < 2 ^ L) :
    Admitted ((Wk dv L d).getD i 0) := by
  have hcur : (dv.map (fun x => (checkDiagonal x).1)).length = 2 ^ L := by simp [hdl]
  have hcadm : ∀ x ∈ dv.map (fun x => (checkDiagonal x).1), 16 * 2 ^ 64 < x ∧ x < 2 ^ 88 := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨d', hd', rfl⟩ := hx
    have h := hadm d' hd'
    rw [FalconQ64.Math.checkDiagonal_eq d' (by omega) (by omega), ite_eq_left h]
    simp only []
    omega
  obtain ⟨hlen, hW⟩ := FalconQ64.Math.workAt_admitted phaseTable 1 L _ hcur hcadm d hd
  apply hW
  unfold Wk
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi)]
  exact List.getElem_mem _

set_option maxHeartbeats 4000000 in
/-- **`descend`** refines the BFS model: the call for node `(d, p)` on the depth-`d` work words
of path `p` writes, in the node and leaf buffers, the words of `Spec.Tree.buildLayout` at every
slot of its subtree (`NodeIn`, `LeafIn`) and leaves every other slot as it was. -/
theorem descend_spec (dv : List ℤ) (L : ℕ) (hL1 : 1 ≤ L) (hL9 : L ≤ 9) (hdl : dv.length = 2 ^ L)
    (hadm : ∀ x ∈ dv, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88)
    (cfg : preparation.strict_tree.TreeConfig) (hq : cfg.quarter.val = 2 ^ L / 2)
    (hsc : cfg.scale.val = isigmaScale (treeDegree (2 ^ (L + 1))))
    (hlo : cfg.lo.val = (isigmaBounds (treeDegree (2 ^ (L + 1)))).1)
    (hhi : cfg.hi.val = (isigmaBounds (treeDegree (2 ^ (L + 1)))).2) :
    ∀ (k d p : ℕ) (vals : Slice Std.I128) (path depth : Std.Usize) (work : Slice Std.I128)
      (leaves nodes : Slice Std.U8),
      L - d = k → d ≤ L → p < 2 ^ d → path.val = p → depth.val = d → vals.length = sz L d →
      (∀ i < sz L d, (uv (vals.val.getD i 0#i128)) = (Wk dv L d).getD (p * sz L d + i) 0) →
      2 * sz L d ≤ work.length → leaves.length = 8 * (2 * 2 ^ L) →
      nodes.length = 8 * (L * (2 ^ L / 2)) →
      preparation.strict_tree.descend cfg vals path depth work leaves nodes ⦃ r =>
        r.1.length = work.length ∧ r.2.1.length = leaves.length ∧ r.2.2.length = nodes.length ∧
        (∀ s, LeafIn L d p s → seg8 (bytesOf r.2.1.val) s = leBytes 8 (LW dv s)) ∧
        (∀ s, ¬ LeafIn L d p s → seg8 (bytesOf r.2.1.val) s = seg8 (bytesOf leaves.val) s) ∧
        (∀ s, NodeIn L d p s → seg8 (bytesOf r.2.2.val) s = leBytes 8 (NW dv s)) ∧
        (∀ s, ¬ NodeIn L d p s → seg8 (bytesOf r.2.2.val) s = seg8 (bytesOf nodes.val) s) ⦄ := by
  have hN : 2 ^ L ≤ 512 := by
    calc 2 ^ L ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hL9
      _ = 512 := by norm_num
  have hN2 : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL1
  intro k
  induction k with
  | zero =>
    intro d p vals path depth work leaves nodes hk hd hp hpa hde hvl hvv hwl hll hnl
    have hdL : d = L := by omega
    subst hdL
    have hsz1 : sz d d = 1 := by rw [sz_eq d d le_rfl]; simp
    have hpN : p < 2 ^ d := hp
    unfold preparation.strict_tree.descend
    have hlen1 : Slice.len vals = 1#usize := by
      apply UScalar.eq_of_val_eq; rw [Slice.len_val, hvl, hsz1]; rfl
    simp only [hlen1, ↓reduceIte]
    step as ⟨x0, hx⟩
    try simp only [lift, bind_ok]
    set x := IScalar.hcast UScalarTy.U128 x0 with hxd
    have hxv : x.val = (Wk dv d d).getD p 0 := by
      have := hvv 0 (by rw [hsz1]; omega)
      rw [hsz1, Nat.mul_one, Nat.add_zero] at this
      rw [← this, hxd]
      unfold uv
      rw [hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        simp only [Slice.length] at hvl; rw [hvl, hsz1]; omega)]
      rfl
    have hBl : (bytesOf leaves.val).length = leaves.length := by simp [bytesOf]
    refine WP.spec_bind (FalconQ64.Refine.InvSqrt.rounded_leaf_isigmas_triple cfg x path leaves
      (fun l => l.length = leaves.length ∧
        (∀ s, LeafIn d d p s → seg8 (bytesOf l.val) s = leBytes 8 (LW dv s)) ∧
        (∀ s, ¬ LeafIn d d p s → seg8 (bytesOf l.val) s = seg8 (bytesOf leaves.val) s)) ?_) ?_
    · intro dw mw hdm
      have h8a : 8 * path.val + 8 ≤ leaves.length := by rw [hpa, hll]; omega
      obtain ⟨l1, hl1, hl1v⟩ := FalconQ64.Refine.put_word_spec leaves path dw h8a
      rw [hl1]
      simp only [bind_ok]
      step as ⟨i32, hi32⟩
      step as ⟨i33, hi33⟩
      step as ⟨i34, hi34⟩
      have hl1l : l1.length = leaves.length := by
        have := congrArg List.length hl1v
        rw [length_put _ _ _ (by rw [hBl]; exact h8a)] at this
        simp only [bytesOf, List.length_map] at this
        simp only [Slice.length]; exact this
      have hQ0 : 2 * (2 ^ d / 2) = 2 ^ d := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
      have hi34v : i34.val = 2 * 2 ^ d - 1 - p := by
        rw [hi34, hi33, hi32, hq, hpa]; omega
      have h8b : 8 * i34.val + 8 ≤ l1.length := by rw [hl1l, hll, hi34v]; omega
      obtain ⟨l2, hl2, hl2v⟩ := FalconQ64.Refine.put_word_spec l1 i34 mw h8b
      rw [hl2, WP.spec_ok]
      have hB1 : (bytesOf l1.val).length = l1.length := by simp [bytesOf]
      -- the two leaf words of the model
      obtain ⟨hL1', hL2'⟩ := FalconQ64.Math.buildLayout_leaf phaseTable true dv d hdl p hpN
      have hX : (workAt phaseTable (if true = true then 1 else 0) (2 ^ d)
          (dv.map (fun x => (checkDiagonal x).1)) d).getD p 0 = x.val := by rw [hxv]; rfl
      have hrw : (FalconQ64.Spec.InvSqrt.roundedLeafIsigmas x.val cfg.scale.val cfg.lo.val cfg.hi.val) =
          (dw.val, mw.val) := hdm.symm
      rw [hX, ← hsc, ← hlo, ← hhi, hrw] at hL1' hL2'
      have hLp : LW dv p = dw.val := hL1'
      have hLm : LW dv (2 * 2 ^ d - 1 - p) = mw.val := by
        unfold LW
        have e : 2 ^ (d + 1) - 1 - p = 2 * 2 ^ d - 1 - p := by rw [pow_succ, Nat.mul_comm (2 ^ d) 2]
        rw [← e]; exact hL2'
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg List.length hl2v
        rw [length_put _ _ _ (by rw [hB1]; exact h8b)] at this
        simp only [bytesOf, List.length_map] at this
        simp only [Slice.length] at hl1l ⊢; omega
      · intro s hs
        unfold LeafIn at hs
        rw [hsz1] at hs
        rw [hl2v, seg8_put _ _ _ _ (by rw [hB1]; exact h8b)]
        split_ifs with hsm
        · rw [hsm, hi34v, hLm]
        · have hsp : s = p := by rw [hi34v] at hsm; omega
          rw [hl1v, seg8_put _ _ _ _ (by rw [hBl]; exact h8a), ite_eq_left (by rw [hpa]; exact hsp), hsp, hLp]
      · intro s hs
        unfold LeafIn at hs
        rw [hsz1] at hs
        rw [hl2v, seg8_put _ _ _ _ (by rw [hB1]; exact h8b), ite_eq_right (by rw [hi34v]; omega),
          hl1v, seg8_put _ _ _ _ (by rw [hBl]; exact h8a), ite_eq_right (by rw [hpa]; omega)]
    · rintro l ⟨h1, h2, h3⟩
      rw [WP.spec_ok]
      refine ⟨rfl, h1, rfl, h2, h3, ?_, fun s _ => rfl⟩
      intro s hs
      obtain ⟨e, he1, he2, -⟩ := hs
      omega
  | succ k ih =>
    intro d p vals path depth work leaves nodes hk hd hp hpa hde hvl hvv hwl hll hnl
    have hdL : d < L := by omega
    have hsz := sz_succ L d hdL
    have hszp := sz_pos L (d + 1) hdL
    have hhw : hw L d = sz L (d + 1) := hw_eq_sz L d
    have hszN : sz L d ≤ 2 ^ L := by
      rw [sz_eq L d hd]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    -- the subtree fits in the arrays
    have hpsz : p * sz L d + sz L d ≤ 2 ^ L := by
      have : (p + 1) * sz L d ≤ 2 ^ d * sz L d := Nat.mul_le_mul_right _ hp
      rw [sz_eq L d hd, ← pow_add, show d + (L - d) = L by omega] at this
      rw [sz_eq L d hd]; nlinarith
    have hQ : 2 * (2 ^ L / 2) = 2 ^ L := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
    have hpsz2 : p * sz L d = 2 * (p * sz L (d + 1)) := by rw [hsz]; ring
    have hphw : p * hw L d + hw L d ≤ 2 ^ L / 2 := by rw [hhw]; omega
    unfold preparation.strict_tree.descend
    have hlen : (Slice.len vals).val = sz L d := by rw [Slice.len_val]; exact hvl
    have hne : ¬ (Slice.len vals = 1#usize) := by
      intro h; have := congrArg UScalar.val h; rw [hlen] at this; simp at this; omega
    simp only [hne, ↓reduceIte]
    step as ⟨half, hhalf⟩
    have hhv : half.val = sz L (d + 1) := by rw [hhalf, hlen, hsz]; omega
    step with core.slice.Slice.split_at_mut.spec work (Slice.len vals) (by rw [hlen]; omega)
      as ⟨children, rest, back, hcl, hrl, hcv, hrv, hback⟩
    step with core.slice.Slice.split_at_mut.spec children half (by rw [hcl, hlen, hhv]; omega)
      as ⟨left, right, back1, hll', hrl', hlv', hrv', hback1⟩
    rw [hlen] at hcl hrl
    have hleft : left.length = sz L (d + 1) := by rw [hll', hhv]
    have hright : right.length = sz L (d + 1) := by rw [hrl', hcl, hhv]; omega
    have hdQ : d * (2 ^ L / 2) ≤ 9 * 256 := Nat.mul_le_mul (by omega) (by omega)
    have hpw : p * hw L d ≤ 256 := by omega
    step as ⟨i, hi⟩
    all_goals try (rw [hde, hq]; scalar_tac)
    step as ⟨i1, hi1⟩
    step as ⟨offset, hoff⟩
    all_goals try (rw [hi, hi1, hde, hq, hpa, hhv, ← hhw]; scalar_tac)
    have hoffv : offset.val = d * (2 ^ L / 2) + p * hw L d := by
      rw [hoff, hi, hi1, hde, hq, hpa, hhv, ← hhw]
    have hvadm : ∀ i' < 2 * half.val, Admitted (uv (vals.val.getD i' 0#i128)) := by
      intro i' hi'
      rw [hvv i' (by rw [hsz]; omega)]
      exact Wk_admitted dv L d hdl hadm hd _ (by rw [hhv] at hi'; omega)
    have hnodes8 : 8 * (offset.val + half.val) ≤ nodes.length := by
      rw [hoffv, hnl, hhv, ← hhw]
      have : (d + 1) * (2 ^ L / 2) ≤ L * (2 ^ L / 2) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    step with descend_loop_spec vals half offset left right nodes (by rw [hvl, hsz, hhv])
      (by rw [hleft, hhv]) (by rw [hright, hhv]) (by rw [hhv]; omega) hnodes8 hvadm
      as ⟨nodes1, left1, right1, hn1l, hl1l, hr1l, hl1v, hr1v, hn1a, hn1b⟩
    have hp512 : p < 512 := by
      have : 2 ^ d ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hd
      omega
    step as ⟨i2, hi2⟩
    all_goals try (rw [hpa]; scalar_tac)
    step as ⟨i3, hi3⟩
    -- the children are the depth-(d+1) work words of paths 2p and 2p+1
    have hW := fun (i' : ℕ) (hi' : i' < 2 ^ L) =>
      FalconQ64.Math.workAt_succ_getD phaseTable 1 L d (dv.map (fun x => (checkDiagonal x).1)) hdL i' hi'
    have hw2 : 2 * (2 ^ L / 2 ^ (d + 1)) = sz L d := by
      rw [show 2 ^ L / 2 ^ (d + 1) = hw L d from rfl, hhw, hsz]
    have hleftv : ∀ i' < sz L (d + 1), (uv (left1.val.getD i' 0#i128)) =
        (Wk dv L (d + 1)).getD (2 * p * sz L (d + 1) + i') 0 := by
      intro i' hi'
      rw [hl1v i' (by rw [hhv]; exact hi')]
      have e := hW (p * sz L d + i') (by omega)
      simp only [] at e
      rw [hw2] at e
      have hdiv : (p * sz L d + i') / sz L d = p := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
      have hmod : (p * sz L d + i') % sz L d = i' := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod, ite_eq_left (by rw [show 2 ^ L / 2 ^ (d + 1) = sz L (d + 1) from hhw]; exact hi')] at e
      unfold Wk
      rw [show 2 * p * sz L (d + 1) + i' = p * sz L d + i' by rw [hsz]; ring, e]
      unfold rp
      rw [hvv (2 * i') (by omega), hvv (2 * i' + 1) (by omega), hhv]
      unfold Wk
      rw [show 2 ^ L / 2 ^ (d + 1) = sz L (d + 1) from hhw]
      congr 2
    have hrightv : ∀ i' < sz L (d + 1), (uv (right1.val.getD i' 0#i128)) =
        (Wk dv L (d + 1)).getD ((2 * p + 1) * sz L (d + 1) + i') 0 := by
      intro i' hi'
      rw [hr1v i' (by rw [hhv]; exact hi')]
      have e := hW (p * sz L d + sz L (d + 1) + i') (by omega)
      simp only [] at e
      rw [hw2] at e
      have hdiv : (p * sz L d + sz L (d + 1) + i') / sz L d = p := by
        rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
        simp
      have hmod : (p * sz L d + sz L (d + 1) + i') % sz L d = sz L (d + 1) + i' := by
        rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod, ite_eq_right (by rw [show 2 ^ L / 2 ^ (d + 1) = sz L (d + 1) from hhw]; omega),
        show 2 ^ L / 2 ^ (d + 1) = sz L (d + 1) from hhw, show sz L (d + 1) + i' - sz L (d + 1) = i' by omega] at e
      unfold Wk
      rw [show (2 * p + 1) * sz L (d + 1) + i' = p * sz L d + sz L (d + 1) + i' by rw [hsz]; ring, e]
      unfold rp
      rw [hvv (2 * i') (by omega), hvv (2 * i' + 1) (by omega), hhv]
      unfold Wk
      congr 2
    have hrestl : 2 * sz L (d + 1) ≤ rest.length := by rw [hrl]; omega
    have hn1l' : nodes1.length = 8 * (L * (2 ^ L / 2)) := by rw [hn1l, hnl]
    step with ih (d + 1) (2 * p) left1 i2 i3 rest leaves nodes1 (by omega) (by omega)
      (by rw [pow_succ]; omega) (by rw [hi2, hpa]) (by rw [hi3, hde]) (by rw [hl1l, hhv])
      hleftv hrestl hll hn1l'
      as ⟨rest1, leaves1, nodes2, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
    step as ⟨i4, hi4⟩
    all_goals try (rw [hi2, hpa]; scalar_tac)
    step with ih (d + 1) (2 * p + 1) right1 i4 i3 rest1 leaves1 nodes2 (by omega) (by omega)
      (by rw [pow_succ]; omega) (by rw [hi4, hi2, hpa]) (by rw [hi3, hde]) (by rw [hr1l, hhv])
      hrightv (by rw [hA1]; exact hrestl) (by rw [hA2, hll]) (by rw [hA3, hn1l'])
      as ⟨rest2, leaves2, nodes3, hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩
    obtain ⟨-, hc1l⟩ := hback1 left1 right1 (by rw [hl1l, hhv]) (by rw [hr1l, hcl, hhv]; omega)
    obtain ⟨-, hw1l⟩ := hback (back1 (left1, right1)) rest2 (by rw [hc1l, hcl, hlen])
      (by rw [hB1, hA1, hrl]; omega)
    refine ⟨hw1l, by rw [hB2, hA2], by rw [hB3, hA3, hn1l], ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases (leafIn_split L d p s hdL hp).1 hs with h | h
      · by_cases h' : LeafIn L (d + 1) (2 * p + 1) s
        · exact hB4 s h'
        · rw [hB5 s h']; exact hA4 s h
      · exact hB4 s h
    · intro s hs
      have h1 : ¬ LeafIn L (d + 1) (2 * p) s := fun h => hs ((leafIn_split L d p s hdL hp).2 (Or.inl h))
      have h2 : ¬ LeafIn L (d + 1) (2 * p + 1) s := fun h => hs ((leafIn_split L d p s hdL hp).2 (Or.inr h))
      rw [hB5 s h2, hA5 s h1]
    · intro s hs
      rcases (nodeIn_split L d p s hdL).1 hs with h | h | h
      · -- a node word of this level
        by_cases h1 : NodeIn L (d + 1) (2 * p + 1) s
        · exact hB6 s h1
        rw [hB7 s h1]
        by_cases h2 : NodeIn L (d + 1) (2 * p) s
        · exact hA6 s h2
        rw [hA7 s h2, hn1a s (by rw [hoffv]; omega) (by rw [hoffv, hhv, ← hhw]; omega)]
        congr 1
        -- the BFS node word of `(d, p, j)`
        have hidx : FalconQ64.Math.Storage.NodeIndex (L + 1) d p (s - offset.val) := by
          refine ⟨by omega, hp, ?_⟩
          rw [FalconQ64.Math.tl_pow_div _ _ (by omega)]
          have : 2 ^ (L + 1 - (d + 2)) = hw L d := by
            rw [hhw, sz_eq L (d + 1) hdL]; congr 1; omega
          rw [hoffv]; omega
        have hb := FalconQ64.Math.buildLayout_node phaseTable true dv L hdl hL1 d p (s - offset.val) hidx
        have hslot : FalconQ64.Spec.Storage.nodeSlot (L + 1) d p (s - offset.val) = s := by
          unfold FalconQ64.Spec.Storage.nodeSlot
          have e1 : 2 ^ (L + 1) / 4 = 2 ^ L / 2 := by rw [pow_succ]; omega
          have e2 : 2 ^ (L + 1) / 2 ^ (d + 2) = hw L d := by
            unfold hw
            rw [FalconQ64.Math.tl_pow_div _ _ (by omega), FalconQ64.Math.tl_pow_div _ _ (by omega)]
            congr 1; omega
          rw [e1, e2, hoffv]; omega
        rw [hslot] at hb
        unfold NW
        rw [hb]
        unfold rp
        have hj : s - offset.val < hw L d := by rw [hoffv]; omega
        rw [hvv (2 * (s - offset.val)) (by omega), hvv (2 * (s - offset.val) + 1) (by omega), hhv, ← hhw]
        unfold Wk
        have e1 : 2 * p * (2 ^ L / 2 ^ (d + 1)) = p * sz L d := by
          rw [show 2 ^ L / 2 ^ (d + 1) = hw L d from rfl, hhw, hsz]; ring
        simp only [↓reduceIte, e1, Nat.add_assoc]
        rfl
      · by_cases h1 : NodeIn L (d + 1) (2 * p + 1) s
        · exact hB6 s h1
        · rw [hB7 s h1]; exact hA6 s h
      · exact hB6 s h
    · intro s hs
      have h0 : ¬ (d * (2 ^ L / 2) + p * hw L d ≤ s ∧ s < d * (2 ^ L / 2) + p * hw L d + hw L d) :=
        fun h => hs ((nodeIn_split L d p s hdL).2 (Or.inl h))
      have h1 : ¬ NodeIn L (d + 1) (2 * p) s :=
        fun h => hs ((nodeIn_split L d p s hdL).2 (Or.inr (Or.inl h)))
      have h2 : ¬ NodeIn L (d + 1) (2 * p + 1) s :=
        fun h => hs ((nodeIn_split L d p s hdL).2 (Or.inr (Or.inr h)))
      rw [hB7 s h2, hA7 s h1, hn1b s (by rw [hoffv, hhv, ← hhw]; omega)]

/-! ### `build` -/

theorem i128_hcast128_val (x : Std.I128) : (IScalar.hcast UScalarTy.U128 x).val = asUnsigned 128 x.val := by
  rw [IScalar.hcast_val_eq]; unfold asUnsigned; simp [UScalarTy.U128_numBits_eq]

theorem DIAGONAL_MIN_triple : preparation.DIAGONAL_MIN ⦃ r => r.val = Spectrum.diagonalMin ⦄ := by
  unfold preparation.DIAGONAL_MIN
  step*
  simp only [r_post, Spectrum.diagonalMin, U128.size, U128.numBits]
  norm_num [Nat.shiftLeft_eq]

theorem DIAGONAL_MAX_triple : preparation.DIAGONAL_MAX ⦃ r => r.val = Spectrum.diagonalMax ⦄ := by
  unfold preparation.DIAGONAL_MAX
  step*
  simp only [r_post, Spectrum.diagonalMax, U128.size, U128.numBits]
  norm_num [Nat.shiftLeft_eq]

theorem or_toNat (a b : Bool) : (a.toNat ||| b.toNat) = (a || b).toNat := by
  cases a <;> cases b <;> rfl

/-- The admission loop of `build`: `bad |= invalid(diag[j] as u128)`. -/
theorem build_loop_body (diag : Slice Std.I128) (half_degree : Std.Usize) (bad : Std.U32) (j : Std.Usize)
    (hh : half_degree.val = diag.length) (hj : j.val ≤ diag.length)
    (hb : bad.val = ((diag.val.take j.val).any fun x => (checkDiagonal x.val).2).toNat) :
    preparation.strict_tree.build_loop.body diag half_degree bad j ⦃ r =>
      match r with
      | .done y => y.val = (diag.val.any fun x => (checkDiagonal x.val).2).toNat
      | .cont x' => (x'.2.val ≤ diag.length ∧
          x'.1.val = ((diag.val.take x'.2.val).any fun x => (checkDiagonal x.val).2).toNat) ∧
          diag.length - x'.2.val < diag.length - j.val ⦄ := by
  unfold preparation.strict_tree.build_loop.body
  simp only [lift, bind_ok]
  split
  · rename_i h
    have hjd : j.val < diag.length := by scalar_tac
    step as ⟨i, hi⟩
    step with DIAGONAL_MIN_triple as ⟨i1, hi1⟩
    step with DIAGONAL_MAX_triple as ⟨i2, hi2⟩
    step as ⟨j1, hj1⟩
    have hx : (IScalar.hcast UScalarTy.U128 i).val = asUnsigned 128 (diag.val[j.val]).val := by
      rw [i128_hcast128_val, hi]
    have e1 : decide (IScalar.hcast UScalarTy.U128 i ≤ i1) =
        decide (asUnsigned 128 (diag.val[j.val]).val ≤ Spectrum.diagonalMin) := by
      rw [← hx, ← hi1]; exact decide_eq_decide.mpr Iff.rfl
    have e2 : decide (IScalar.hcast UScalarTy.U128 i ≥ i2) =
        decide (asUnsigned 128 (diag.val[j.val]).val ≥ Spectrum.diagonalMax) := by
      rw [← hx, ← hi2]; exact decide_eq_decide.mpr Iff.rfl
    have hinv : (checkDiagonal (diag.val[j.val]).val).2 =
        (decide (IScalar.hcast UScalarTy.U128 i ≤ i1) || decide (IScalar.hcast UScalarTy.U128 i ≥ i2)) := by
      rw [e1, e2]; rfl
    have htk : List.take (j.val + 1) diag.val = List.take j.val diag.val ++ [diag.val[j.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hjd]; rfl
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [hj1, htk, UScalar.val_or, fromU32Bool_val', hb, List.any_append, or_toNat, List.any_cons,
      List.any_nil, Bool.or_false, hinv]
  · rename_i h
    have : j.val = diag.length := by scalar_tac
    simp only [WP.spec_ok]
    rw [this, List.take_of_length_le (by simp)] at hb
    exact hb

theorem build_loop_triple (diag : Slice Std.I128) :
    preparation.strict_tree.build_loop diag diag.len 0#u32 0#usize ⦃ y =>
      y.val = (diag.val.any fun x => (checkDiagonal x.val).2).toNat ⦄ := by
  have hlen : diag.len.val = diag.length := Slice.len_val diag
  unfold preparation.strict_tree.build_loop
  apply loop.spec_decr_nat (fun x => diag.length - x.2.val)
    (fun x => x.2.val ≤ diag.length ∧
      x.1.val = ((diag.val.take x.2.val).any fun x => (checkDiagonal x.val).2).toNat)
  · rintro ⟨bd, j⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    refine WP.spec_mono (build_loop_body diag diag.len bd j hlen h1 h2) ?_
    intro r hr; cases r <;> exact hr
  · refine ⟨by simp, by simp⟩
theorem inRange_of_checkDiagonal (d : ℤ) (h1 : -2 ^ 127 ≤ d) (h2 : d < 2 ^ 127) (h : (checkDiagonal d).2 = false) :
    16 * 2 ^ 64 < d ∧ d < 2 ^ 88 := by
  rw [FalconQ64.Math.checkDiagonal_eq d h1 h2] at h
  split_ifs at h with hA
  exact hA

theorem checkDiagonal_fst_of_inRange (d : ℤ) (h : 16 * 2 ^ 64 < d ∧ d < 2 ^ 88) :
    (checkDiagonal d).1 = asUnsigned 128 d := by
  rw [FalconQ64.Math.checkDiagonal_eq d (by omega) (by omega), ite_eq_left h]
  simp only []
  unfold asUnsigned
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

set_option maxHeartbeats 4000000 in
/-- **`build(diag, leaves, nodes, work)`**: the returned flag is the model's `bad` (some diagonal
word outside the admission interval); when it is zero, the two buffers hold the leaf and node words
of the model `Spec.Tree.buildLayout` (compact format, eight bytes per word), although `descend`
computes them depth first in the caller's scratch `work` (`n` words, contents not read). -/
theorem build_spec (diag : Slice Std.I128) (leaves nodes : Slice Std.U8) (work : Slice Std.I128)
    (hd : diag.length = 256 ∨ diag.length = 512)
    (hl : leaves.length = 8 * (2 * diag.length))
    (hn : nodes.length = 8 * numNodes (Nat.log2 (2 * diag.length)))
    (hwk : work.length = 2 * diag.length) :
    ∃ bad l nd w, preparation.strict_tree.build diag leaves nodes work = ok (bad, l, nd, w) ∧
      l.length = leaves.length ∧ nd.length = nodes.length ∧ w.length = work.length ∧
      bad.val = (buildLayout phaseTable true (diag.val.map (·.val))).bad.toNat ∧
      (bad.val = 0 →
        bytesOf l.val = (buildLayout phaseTable true (diag.val.map (·.val))).leaves.flatMap (leBytes 8) ∧
        bytesOf nd.val = (buildLayout phaseTable true (diag.val.map (·.val))).nodes.flatMap (leBytes 8)) := by
  suffices htr : preparation.strict_tree.build diag leaves nodes work ⦃ r =>
      r.2.1.length = leaves.length ∧ r.2.2.1.length = nodes.length ∧ r.2.2.2.length = work.length ∧
      r.1.val = (buildLayout phaseTable true (diag.val.map (·.val))).bad.toNat ∧
      (r.1.val = 0 →
        bytesOf r.2.1.val = (buildLayout phaseTable true (diag.val.map (·.val))).leaves.flatMap (leBytes 8) ∧
        bytesOf r.2.2.1.val = (buildLayout phaseTable true (diag.val.map (·.val))).nodes.flatMap (leBytes 8)) ⦄ by
    obtain ⟨⟨b, l, nd, w⟩, hok, h1, h2, h3, h4, h5⟩ := FalconQ64.Refine.exists_ok_of_spec htr
    exact ⟨b, l, nd, w, hok, h1, h2, h3, h4, h5⟩
  set dv := diag.val.map (·.val) with hdv
  obtain ⟨L, hL, hL1, hL9, hLn⟩ : ∃ L, diag.length = 2 ^ L ∧ 1 ≤ L ∧ L ≤ 9 ∧
      (2 * diag.length = 512 ∧ L = 8 ∨ 2 * diag.length = 1024 ∧ L = 9) := by
    rcases hd with h | h
    · exact ⟨8, by rw [h]; norm_num, by norm_num, by norm_num, Or.inl ⟨by omega, rfl⟩⟩
    · exact ⟨9, by rw [h]; norm_num, by norm_num, by norm_num, Or.inr ⟨by omega, rfl⟩⟩
  have hdl : dv.length = 2 ^ L := by simp [dv, hL]
  have hbadM : (buildLayout phaseTable true dv).bad = diag.val.any fun x => (checkDiagonal x.val).2 := by
    unfold buildLayout; simp [dv, List.any_map, Function.comp_def]
  have hlen : diag.len.val = diag.length := Slice.len_val diag
  have hlog : Nat.log2 (2 * diag.length) = L + 1 := by
    rw [hL, ← pow_succ', Nat.log2_two_pow]
  have hnn : nodes.length = 8 * (L * (2 ^ L / 2)) := by
    rw [hn, hlog]; unfold numNodes; rw [show L + 1 - 1 = L by omega, pow_succ]; congr 2; omega
  obtain ⟨hTL, hTN⟩ := FalconQ64.Math.Theorem1.tree_shape phaseTable true dv (by rw [hdl, ← hL]; exact hd)
  rw [hdl, ← hL] at hTL hTN
  rw [hlog] at hTN
  unfold preparation.strict_tree.build
  dsimp only
  step as ⟨n, hnv⟩
  step with build_loop_triple diag as ⟨bad, hbv⟩
  rw [hlen] at hnv
  by_cases hb0 : bad.val = 0
  · have hne : ¬ ((bad != 0#u32) = true) := by
      simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; rw [hb0]; rfl
    rw [ite_eq_right hne]
    have hany : (diag.val.any fun x => (checkDiagonal x.val).2) = false := by
      cases h : diag.val.any fun x => (checkDiagonal x.val).2
      · rfl
      · rw [h] at hbv; simp at hbv; omega
    have hadm : ∀ x ∈ dv, 16 * 2 ^ 64 < x ∧ x < 2 ^ 88 := by
      intro x hx
      simp only [dv, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := List.any_eq_false.mp hany y hy
      have hy1 := y.hBounds
      simp only [IScalarTy.I128_numBits_eq] at hy1
      exact inRange_of_checkDiagonal y.val (by omega) (by omega) (by simpa using this)
    -- the parameters of the degree
    obtain ⟨degree, hdeg, hsc, hlh, hdT⟩ : ∃ degree,
        (if n = 512#usize then ok scalar.Degree.N512 else ok scalar.Degree.N1024 : Result scalar.Degree) =
          ok degree ∧
        scalar.Degree.isigma_scale degree = ok ⟨BitVec.ofNat 64 (isigmaScale (treeDegree (2 ^ (L + 1))))⟩ ∧
        scalar.Degree.isigma_bounds degree =
          ok (⟨BitVec.ofNat 64 (isigmaBounds (treeDegree (2 ^ (L + 1)))).1⟩,
              ⟨BitVec.ofNat 64 (isigmaBounds (treeDegree (2 ^ (L + 1)))).2⟩) ∧ True := by
      rcases hLn with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · have : n = 512#usize := by apply UScalar.eq_of_val_eq; rw [hnv]; simpa using h1
        exact ⟨.N512, by rw [ite_eq_left this], rfl, rfl, trivial⟩
      · have : ¬ n = 512#usize := by
          intro h
          have h2 : n.val = 512 := by rw [h]; rfl
          omega
        exact ⟨.N1024, by rw [ite_eq_right this], rfl, rfl, trivial⟩
    rw [hdeg]
    simp only [bind_ok]
    rw [hlh]
    simp only [bind_ok]
    step as ⟨i, hi⟩
    rw [hsc]
    simp only [bind_ok]
    have hsl : diag.length = sz L 0 := by rw [sz_eq L 0 (by omega), Nat.sub_zero, ← hL]
    have hwork : 2 * sz L 0 ≤ work.length := by rw [hwk, ← hsl]
    have hcfg_lo : (⟨BitVec.ofNat 64 (isigmaBounds (treeDegree (2 ^ (L + 1)))).1⟩ : Std.U64).val =
        (isigmaBounds (treeDegree (2 ^ (L + 1)))).1 := by
      rcases hLn with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    have hcfg_hi : (⟨BitVec.ofNat 64 (isigmaBounds (treeDegree (2 ^ (L + 1)))).2⟩ : Std.U64).val =
        (isigmaBounds (treeDegree (2 ^ (L + 1)))).2 := by
      rcases hLn with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    have hcfg_sc : (⟨BitVec.ofNat 64 (isigmaScale (treeDegree (2 ^ (L + 1))))⟩ : Std.U64).val =
        isigmaScale (treeDegree (2 ^ (L + 1))) := by
      rcases hLn with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    have hqv : i.val = 2 ^ L / 2 := by rw [hi, hnv, hL]; omega
    have hdesc := descend_spec dv L hL1 hL9 hdl hadm
      { quarter := i, scale := ⟨BitVec.ofNat 64 (isigmaScale (treeDegree (2 ^ (L + 1))))⟩,
        lo := ⟨BitVec.ofNat 64 (isigmaBounds (treeDegree (2 ^ (L + 1)))).1⟩,
        hi := ⟨BitVec.ofNat 64 (isigmaBounds (treeDegree (2 ^ (L + 1)))).2⟩ }
      hqv hcfg_sc hcfg_lo hcfg_hi L 0 0 diag 0#usize 0#usize work leaves nodes
      (by omega) (by omega) (by simp) (by simp) (by simp) hsl
      (by intro k hk
          rw [← hsl] at hk
          rw [Nat.zero_mul, Nat.zero_add]
          show uv (diag.val.getD k 0#i128) = (dv.map (fun x => (checkDiagonal x).1)).getD k 0
          unfold uv
          rw [i128_hcast128_val]
          have hkd : k < dv.length := by rw [hdv, List.length_map]; exact hk
          rw [List.getD_eq_getElem _ _
              (show k < (dv.map (fun x => (checkDiagonal x).1)).length by rw [List.length_map]; exact hkd),
            List.getElem_map,
            List.getD_eq_getElem _ _ hk]
          have hm : dv[k]'hkd = (diag.val[k]'hk).val := by simp only [hdv, List.getElem_map]
          rw [hm, checkDiagonal_fst_of_inRange _ (hadm _ (by rw [← hm]; exact List.getElem_mem _))])
      hwork (by rw [hl, hL]) hnn
    obtain ⟨⟨w', l', nd'⟩, hok, hw', hl', hnd', hL4, -, hN6, -⟩ := FalconQ64.Refine.exists_ok_of_spec hdesc
    refine WP.spec_bind (spec_of_eq hok) ?_
    rintro x rfl
    refine (WP.spec_ok (0#u32, l', nd', w')).mpr ?_
    refine ⟨hl', hnd', hw', ?_, ?_⟩
    · rw [hbadM, hany]; rfl
    · intro _
      have hBl : (bytesOf l'.val).length = 8 * (2 * 2 ^ L) := by
        rw [StorageAux.bytesOf_length]; show l'.length = _; rw [hl', hl, hL]
      have hBn : (bytesOf nd'.val).length = 8 * (L * (2 ^ L / 2)) := by
        rw [StorageAux.bytesOf_length]; show nd'.length = _; rw [hnd', hnn]
      constructor
      · apply bytes_ext8 _ _ (2 * 2 ^ L) hBl (by rw [length_flatMap_leBytes, hTL, hL])
        intro s hs
        rw [hL4 s (by
          unfold LeafIn
          rw [sz_eq L 0 (by omega), Nat.sub_zero, Nat.zero_mul]
          by_cases h : s < 2 ^ L
          · left; omega
          · right; omega)]
        rw [seg8_flatMap _ _ (by rw [hTL, hL]; exact hs)]
        rfl
      · apply bytes_ext8 _ _ (L * (2 ^ L / 2)) hBn
          (by rw [length_flatMap_leBytes, hTN]; unfold numNodes
              rw [show L + 1 - 1 = L by omega, pow_succ]; congr 2; omega)
        intro s hs
        have hQ : 0 < 2 ^ L / 2 := by
          have : 2 ≤ 2 ^ L := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL1
          omega
        rw [hN6 s (by
          refine ⟨s / (2 ^ L / 2), Nat.zero_le _, ?_, ?_, ?_⟩
          · rw [Nat.div_lt_iff_lt_mul hQ]; exact hs
          · have := Nat.div_mul_le_self s (2 ^ L / 2); simp only [Nat.zero_mul]; linarith
          · have hw0 : hw L 0 = 2 ^ L / 2 := by unfold hw; simp
            rw [hw0, Nat.zero_mul, Nat.add_zero]
            have := Nat.lt_div_mul_add (a := s) hQ
            linarith)]
        rw [seg8_flatMap _ _ (by rw [hTN]; unfold numNodes
                                 rw [show L + 1 - 1 = L by omega, pow_succ]
                                 have : 2 ^ L * 2 / 4 = 2 ^ L / 2 := by omega
                                 rw [this]; exact hs)]
        rfl
  · have hne : (bad != 0#u32) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hb0; rw [h]; rfl
    rw [ite_eq_left hne]
    simp only [WP.spec_ok, true_and]
    constructor
    · rw [hbadM]
      cases h : diag.val.any fun x => (checkDiagonal x.val).2
      · rw [h] at hbv; simp at hbv; exact absurd hbv hb0
      · rfl
    · intro h; simp at h
end FalconQ64.Refine.Tree
