/-
The shared sampler's per-coordinate input law. Observe the actual
LeafGroup.draw that returns this pair. Its array is unchanged during
draw_pair. The pair starts with the preceding used count, reset at a
refill. At the second position, replay the extracted first draw to recover
its intermediate counter. The resulting reserve call sees exactly the
same bytes and counter as the selected draw.
-/
import FalconQ64.Refine.CandidateReader
import FalconQ64.Math.SharedTape

set_option autoImplicit false

namespace FalconQ64.Refine.CandidateInputs

open Aeneas Aeneas.Std Result
open falcon_scalar FalconQ64.Spec FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.Walk (Tables Target)
open FalconQ64.Spec.DirectSigner (streamDelivers directStreamLen CellsDecoded descriptorWord)
open FalconQ64.Spec.Storage (degreeOf)
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Math.CandidateDist (fxCenter)
open FalconQ64.Math.DirectTransfer (polOf polOf_admitted)
open FalconQ64.Math.FullLeafHistory (before firstDraw)
open FalconQ64.Math.FullLeafRequests (Prefix)
open FalconQ64.Math.SharedHistory (Word selected selected_val)
open FalconQ64.Math.SharedCandidateHistory (History Fields pos pairAt second state earlier current
  fields prior priorCount priorPrefixCount priorPrefix lowLaw)
open FalconQ64.Refine.CandidateReader
open FalconQ64.Refine.DirectGroupBlock (word word_val wordInputs_of_admitted WordInputs)
open FalconQ64.Refine.DirectGroupReader (readerSteps counter_bound)
open scoped ENNReal

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey} {Ω : Type}

theorem index_slot (i : ℕ) : (pos i).val = 2 * slot i + i % 2 := by
  have h := (coordinate i).1
  have d := Nat.div_add_mod i positions
  unfold block at h
  change i % positions = _
  omega

/-- Obtain the inputs of the next pair. A refill discards the count of
the preceding array, even if that count was greater than seven. -/
noncomputable def start (π : Policy) (g : signing.LeafGroup) (r : shake.Shake256Reader)
    (m : ℕ) : Result (PairInput × Std.U32) := do
  let prev ← readerSteps π g r m
  ok (π prev.1, if m = 0 then 0#u32 else prev.2.1.used)

theorem start_eq {d : Degree} (π : Policy) (hπ : DirectSigner.PolicyAdmitted d π)
    (g : signing.LeafGroup) (r : shake.Shake256Reader) (u tail : List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10) (hu : blockBytes ≤ u.length)
    (hr : streamDelivers r (u ++ tail)) (m : ℕ) (hm : m < 64) :
    let st := runSteps (degreeOf g.logn.val) π (Block376.ofList u) m
    ∃ a : Std.U32, start π g r m = ok (π st.1, a) ∧ a.val = st.2 := by
  by_cases hz : m = 0
  · subst m
    refine ⟨0#u32, ?_, rfl⟩
    rw [start, readerSteps, bind_ok]
    rfl
  obtain ⟨g', r', he, _, _, _, _, hc⟩ := CandidateBlock.drawSteps_eq π hπ g r u tail
    hg hu hr m (Nat.pos_of_ne_zero hz) hm.le
  unfold CandidateBlock.drawSteps at he
  refine ⟨g'.used, ?_, hc⟩
  rw [start, he, bind_ok, ite_eq_right hz]
  rfl

/-- The first call of draw_pair supplies the counter for its second
draw. Compute the same two scale words by the extracted high_product. -/
noncomputable def advance (p : PairInput) (a : Std.U32) (gr : signing.LeafGroup)
    (m : ℕ) (snd : Bool) : Result Std.U32 :=
  if snd then do
    let w := word p.isigma
    let ww ← direct_group.high_product w w
    let ss ← direct_group.high_product ww 13306513097844322492#u64
    let sc ← direct_group.high_product w 7359186146747302452#u64
    let first ← direct_group.draw_one (word p.c0) (gr.cells.val.getD (2*m) 0#u32)
      ss sc gr.bytes a
    ok first.2
  else ok a

theorem advance_eq (d : Degree) (π : Policy) (hπ : WordInputs π) (b : Block376)
    (m : ℕ) (hm : m < 64) (snd : Bool) (a : Std.U32)
    (ha : a.val = (runSteps d π b m).2) (gr : signing.LeafGroup)
    (hb : Block376.ofArray gr.bytes = b) (hd : CellsDecoded d gr.bytes gr.cells) :
    ∃ used : Std.U32, advance (π (runSteps d π b m).1) a gr m snd = ok used ∧
      used.val = (before d π m snd b).2 := by
  cases snd with
  | false => exact ⟨a, rfl, ha⟩
  | true =>
    let p := π (runSteps d π b m).1
    have hp := hπ (runSteps d π b m).1
    have hw : (word p.isigma).val = p.isigma := word_val _ hp.1
    have hc : (word p.c0).val = p.c0 := word_val _ hp.2.1
    obtain ⟨ww, hww, hv⟩ := exists_ok_of_spec
      (DirectGroup.high_product_spec (word p.isigma) (word p.isigma))
    obtain ⟨ss, hss, hsv⟩ := exists_ok_of_spec
      (DirectGroup.high_product_spec ww 13306513097844322492#u64)
    obtain ⟨sc, hsc, hcv⟩ := exists_ok_of_spec
      (DirectGroup.high_product_spec (word p.isigma) 7359186146747302452#u64)
    rw [hv, hw] at hsv
    rw [hw] at hcv
    change ss.val = scaledSquareOf p.isigma at hsv
    change sc.val = scaleOf p.isigma at hcv
    have hcell := hd (2*m) (by unfold positions; omega)
    rw [hb] at hcell
    have hu : a.val + 1 < 2^32 := by
      rw [ha]; have := counter_bound d π b m; omega
    obtain ⟨z, used, he, _, hu'⟩ := DirectGroup.draw_one_spec_holds d (word p.c0)
      (gr.cells.val.getD (2*m) 0#u32) ss sc gr.bytes a (prefixOf b (2*m)) (prefixOf_lt _ _) hcell hu
    refine ⟨used, ?_, ?_⟩
    · rw [advance, ite_eq_left (by rfl)]
      dsimp only
      rw [hww, bind_ok, hss, bind_ok, hsc, bind_ok, he, bind_ok]
    · rw [hb, ha, hc, hsv, hcv] at hu'
      exact hu'

/-- Array used for draw i, with its counter immediately before the draw.
Both observations use the same initial reader. -/
noncomputable def snapshot (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (i : ℕ) (group : signing.LeafGroup) (r : shake.Shake256Reader) :
    Result (signing.LeafGroup × Std.U32 × shake.Shake256Reader) := do
  let prev ← blocks hs tg group r (block i)
  let entry ← start (polOf S t tg prev.1) prev.2.1 prev.2.2 (slot i)
  let pairOut ← inspect hs tg i group r
  let used ← advance entry.1 entry.2 pairOut.2.1 (slot i) (second i)
  ok (pairOut.2.1, used, pairOut.2.2)

theorem snapshot_eq (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (i : Fin (2 * t.n)) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (u tail : List ℕ) (hg : group.logn.val = t.logn) (hr : streamDelivers r (u ++ tail))
    (hu : u.length = directStreamLen t.n) :
    ∃ gr used rr, snapshot hs tg i group r = ok (gr, used, rr) ∧
      streamDelivers rr (u.drop (blockBytes * (block i + 1)) ++ tail) ∧
      Block376.ofArray gr.bytes = current i u ∧ CellsDecoded (degreeOf t.logn) gr.bytes gr.cells ∧
      used.val = (state S t tg i (earlier S t tg i u) (current i u)).2 := by
  have hf := fits (degree hs) i hu
  rw [Nat.mul_succ] at hf
  obtain ⟨g0, r0, he, hl, hr0⟩ := blocks_eq hs tg group r u tail hg hr (block i) (by omega)
  let H := earlier S t tg i u
  let π := polOf S t tg H
  have hπ := polOf_admitted hs tg H
  obtain ⟨a, hstart, ha⟩ := start_eq π hπ g0 r0 _ tail
    (by rw [hl]; exact logn hs) (by rw [List.length_drop]; omega) hr0 (slot i) (coordinate i).2
  rw [hl] at hstart ha
  obtain ⟨gr, rr, hpair, _, hsuf, hb, hd, _⟩ := inspect_eq hs tg i group r u tail hg hr hu
  obtain ⟨used, hadv, hused⟩ := advance_eq (degreeOf t.logn) π (wordInputs_of_admitted hπ)
    (current i u) (slot i) (coordinate i).2 (second i) a ha gr hb hd
  refine ⟨gr, used, rr, ?_, hsuf, hb, hd, hused⟩
  rw [snapshot, he, bind_ok]
  dsimp only
  erw [hstart, bind_ok, hpair, bind_ok]
  dsimp only
  erw [hadv, bind_ok]

/-- The concrete descriptor is at the current position. The reserve
value comes from one of seven addresses of this block, or from the
sentinel once that count is exhausted. -/
theorem reads_at (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (i : Fin (2 * t.n)) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (u tail : List ℕ) (hg : group.logn.val = t.logn) (hr : streamDelivers r (u ++ tail))
    (hu : u.length = directStreamLen t.n) :
    ∃ gr used rr lo, snapshot hs tg i group r = ok (gr, used, rr) ∧
      streamDelivers rr (u.drop (blockBytes * (block i + 1)) ++ tail) ∧
      used.val = (state S t tg i (earlier S t tg i u) (current i u)).2 ∧
      (gr.cells.val.getD (2 * slot i + i.val % 2) 0#u32).val =
        descriptorWord (degreeOf t.logn) (Math.SharedTape.high u i) ∧
      direct_group.reserve gr.bytes used = ok lo ∧
      lo.val = Math.SharedTape.low u i used.val := by
  obtain ⟨gr, used, rr, he, hsuf, hb, hd, hu'⟩ := snapshot_eq hs tg i group r u tail hg hr hu
  obtain ⟨lo, hread, hv⟩ := exists_ok_of_spec (DirectGroup.reserve_spec gr.bytes used)
  refine ⟨gr, used, rr, lo, he, hsuf, hu', ?_, hread, ?_⟩
  · rw [← index_slot, hd _ (pos i).isLt, hb, Math.SharedTape.prefix_on_tape]
  · rw [hv, hb, Math.SharedTape.low_on_tape]

/-- Prefix decoded from the returned array and actual reserve read. -/
noncomputable def wordAt (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (i : Fin (2 * t.n)) (group : signing.LeafGroup) (r : shake.Shake256Reader) :
    Result Fields := do
  let s ← snapshot hs tg i group r
  let lo ← direct_group.reserve s.1.bytes s.2.1
  ok ((decodeBlock (Block376.ofArray s.1.bytes)).1 (pos i),
    remaining s.2.1.val, ⟨lo.val, by scalar_tac⟩)

theorem wordAt_eq (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (i : Fin (2 * t.n)) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (u tail : List ℕ) (hg : group.logn.val = t.logn) (hr : streamDelivers r (u ++ tail))
    (hu : u.length = directStreamLen t.n) :
    wordAt hs tg i group r = ok (fields S t tg i u) := by
  obtain ⟨gr, used, rr, he, _, hb, _, hu'⟩ := snapshot_eq hs tg i group r u tail hg hr hu
  obtain ⟨lo, hread, hv⟩ := exists_ok_of_spec (DirectGroup.reserve_spec gr.bytes used)
  rw [wordAt, he, bind_ok]
  dsimp only
  rw [hread, bind_ok, hb, hu']
  rw [hb, hu', ← selected_val] at hv
  exact congrArg Result.ok (Prod.ext rfl (Prod.ext rfl (Fin.ext hv)))

/-- Representative call at the first pair of each block. This observer
returns every physical prefix and reserve word, including unused words. -/
noncomputable def arrayAt (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (b : Fin (Math.DirectCandidate.candBlocks t.n)) : Result (Prefixes128 × Suffixes7) := do
  let s ← inspect hs tg (positions * b.val) group r
  ok (decodeBlock (Block376.ofArray s.2.1.bytes))

theorem arrayAt_eq (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (u tail : List ℕ) (hg : group.logn.val = t.logn) (hr : streamDelivers r (u ++ tail))
    (hu : u.length = directStreamLen t.n) (b : Fin (Math.DirectCandidate.candBlocks t.n)) :
    arrayAt hs tg group r b = ok (Math.SharedTape.tape _ u b) := by
  have hi : positions * b.val < 2 * t.n := by
    have hb := b.isLt
    unfold Math.DirectCandidate.candBlocks positions at hb
    unfold positions; omega
  let i : Fin (2 * t.n) := ⟨positions * b.val, hi⟩
  obtain ⟨gr, rr, he, _, _, hb, _⟩ := inspect_eq hs tg i group r u tail hg hr hu
  have heq : block i = b.val := Nat.mul_div_cancel_left _ (by decide : 0 < positions)
  change Block376.ofArray gr.bytes = _ at hb
  rw [heq] at hb
  unfold arrayAt
  erw [he, bind_ok]
  dsimp only
  rw [hb]
  rfl

/-- Product mass of all stored words, as opposed to a product of the
per-draw reserve values. The latter can repeat before a boundary. -/
theorem arrayAt_product (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t)
    (x : Fin (Math.DirectCandidate.candBlocks t.n) → Prefixes128 × Suffixes7) :
    src.law.map (fun ω => arrayAt hs tg (src.group ω) (src.reader ω)) (fun i => ok (x i)) =
      ∏ b : Fin (Math.DirectCandidate.candBlocks t.n),
        (∏ j : Fin 128, uniformPMF (Fin (2^20)) ((x b).1 j)) *
        (∏ k : Fin 7, uniformPMF (Fin (2^64)) ((x b).2 k)) := by
  let B := Math.DirectCandidate.candBlocks t.n
  let tag := fun (d : Fin B → Prefixes128 × Suffixes7) (i : Fin B) => ok (d i)
  have he := src.transfer (fun ω => arrayAt hs tg (src.group ω) (src.reader ω))
    (tag ∘ Math.SharedTape.tape B) (fun ω hω => funext fun i =>
      arrayAt_eq hs tg _ _ _ _ (src.logn ω hω) (src.delivers ω hω) (src.length ω hω) i)
  rw [he, ← PMF.map_comp, PMF.map_apply, tsum_eq_single x]
  · rw [ite_eq_left rfl]
    exact Math.SharedTape.tape_product B x
  · intro y hy
    refine ite_eq_right (fun hxy => hy ?_)
    exact funext fun i => Result.ok_injective (congrFun hxy i).symm

/-- The observed prefix of virtual outputs and its center, paired with
the selected input. All evaluations retain the Result tag. -/
noncomputable def joint {α : Type} (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) (i : Fin (2 * t.n)) (obs : History → Fields → α) :
    PMF (Result α) :=
  src.law.map fun ω => do
    let zs ← path hs tg (src.group ω) (src.reader ω)
    let w ← wordAt hs tg i (src.group ω) (src.reader ω)
    let pre := zs.take i
    ok (obs (pre, fxCenter S t tg pre) w)

theorem joint_apply {α : Type} (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) (i : Fin (2 * t.n)) (obs : History → Fields → α) (a : α) :
    joint hs tg src i obs (ok a) =
      (streamDist (directStreamLen t.n)).map (fun u => obs (prior S t tg i u) (fields S t tg i u)) a := by
  unfold joint
  rw [← mass_ok _ a]
  refine congrArg (fun p : PMF (Result α) => p (ok a)) (src.transfer_ok _ _ ?_)
  intro ω hω
  rw [path_eq hs tg _ _ _ _ (src.logn ω hω) (src.delivers ω hω) (src.length ω hω), bind_ok,
    wordAt_eq hs tg i _ _ _ _ (src.logn ω hω) (src.delivers ω hω) (src.length ω hω), bind_ok]
  rfl

theorem prefix_given_history (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) (i : Fin (2 * t.n)) (y : History)
    (hy : joint hs tg src i (fun z _ => z) (ok y) ≠ 0) (p : Prefix) :
    joint hs tg src i (fun z w => (z, w.1)) (ok (y, p)) /
      joint hs tg src i (fun z _ => z) (ok y) = ((2 : ℝ≥0∞) ^ 20)⁻¹ := by
  rw [joint_apply] at hy
  rw [joint_apply, joint_apply, Math.SharedCandidateHistory.prefix_visible_mass S t tg (degree hs) i y p,
    mul_comm, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hy (PMF.apply_ne_top _ _), mul_one]

/-- The low input is exactly uniform conditional on a positive remaining
count, even with the earlier outputs, current center and prefix revealed. -/
theorem low_given_prefix (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) (i : Fin (2 * t.n))
    (y : History × Prefix) (k : ℕ) (hk : 0 < k)
    (hy : joint hs tg src i (fun z w => ((z, w.1), w.2.1)) (ok (y, k)) ≠ 0) (a : Word) :
    joint hs tg src i (fun z w => (((z, w.1), w.2.1), w.2.2)) (ok ((y, k), a)) /
      joint hs tg src i (fun z w => ((z, w.1), w.2.1)) (ok (y, k)) =
        ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
  rw [joint_apply] at hy
  rw [joint_apply, joint_apply]
  erw [Math.SharedCandidateHistory.low_with_prefix_mass S t tg (degree hs) i y k hk a]
  rw [mul_comm, div_eq_mul_inv, mul_assoc]
  erw [ENNReal.mul_inv_cancel hy (PMF.apply_ne_top _ _), mul_one]

/-- With no remaining word the extracted reserve is always all ones. -/
theorem exhausted (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (i : Fin (2 * t.n)) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (u tail : List ℕ) (hg : group.logn.val = t.logn) (hr : streamDelivers r (u ++ tail))
    (hu : u.length = directStreamLen t.n) (w : Fields) (he : wordAt hs tg i group r = ok w)
    (hk : w.2.1 = 0) : w.2.2.val = reserveSentinel := by
  rw [wordAt_eq hs tg i group r u tail hg hr hu] at he
  rw [← Result.ok_injective he] at hk ⊢
  exact Math.SharedCandidateHistory.exhausted S t tg i u hk

/-- If the count is not revealed, use its conditional mixture. This
identity is division free and therefore also holds for null histories. -/
theorem low_hidden_count (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) (i : Fin (2 * t.n)) (y : History × Prefix) (a : Word) :
    joint hs tg src i (fun z w => ((z, w.1), w.2.2)) (ok (y, a)) =
      ∑' k : ℕ, joint hs tg src i (fun z w => ((z, w.1), w.2.1)) (ok (y, k)) * lowLaw k a := by
  simp only [joint_apply]
  exact Math.SharedCandidateHistory.low_visible_mass S t tg (degree hs) i y a

end FalconQ64.Refine.CandidateInputs
