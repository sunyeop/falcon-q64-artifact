/-
Per-position inspection of calls to the extracted LeafGroup.draw. The two
profiles supply the block dimensions and the one-block theorem. A candidate
is run with the fixed-point policy on the integers already returned. Partial
runs keep the byte array and the external reader, including at a refill.
-/
import FalconQ64.Refine.CandidateBlock

set_option autoImplicit false

namespace FalconQ64.Refine.CandidateReader

open Aeneas Aeneas.Std Result
open falcon_scalar FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Spec.DirectSigner (streamDelivers)
open FalconQ64.Spec.Storage (degreeOf)
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Math.DirectTransfer (polOf polOf_admitted liftZ bind_congr_support)
open FalconQ64.Refine.CandidateBlock

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

theorem degree (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t) :
    t.n = 512 ∨ t.n = 1024 := by
  rw [Math.CandidateDist.tn_eq hs]
  exact hs.key.deg

theorem logn (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t) :
    t.logn = 9 ∨ t.logn = 10 := by
  rw [hs.logn_eq]
  rcases hs.key.deg with rfl | rfl <;> decide

/-- Physical block and pair positions. The two members of a pair share
the refill, including the very first and very last pair of a tree. -/
def block (i : ℕ) : ℕ := i / positions
def slot (i : ℕ) : ℕ := i % positions / 2

theorem coordinate (i : ℕ) :
    i = positions * block i + (2 * slot i + i % 2) ∧ slot i < pairs := by
  have h := Nat.mod_lt i (by decide : 0 < positions)
  have hp : positions = 2 * pairs := rfl
  have hd := Nat.div_add_mod i positions
  have hm : i % 2 = i % positions % 2 := by
    rw [Nat.mod_mod_of_dvd i (show 2 ∣ positions from ⟨pairs, hp⟩)]
  unfold slot block
  omega

theorem fits (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n)) {u : List ℕ}
    (hu : u.length = directStreamLen t.n) : blockBytes * (block i + 1) ≤ u.length := by
  rw [hu]
  change blockBytes * (block i + 1) ≤ blockBytes * candBlocks t.n
  refine Nat.mul_le_mul_left _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < positions)).2 ?_)
  have hB : 2 * t.n = positions * candBlocks t.n := by
    rcases hn with h | h <;> rw [h] <;> rfl
  rw [Nat.mul_comm (candBlocks t.n) positions, ← hB]
  exact i.isLt

/-- In each block, the actual policy receives all earlier integer outputs.
The next block starts with the group and reader returned by the last pair. -/
noncomputable def blocks (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (group : signing.LeafGroup) (r : shake.Shake256Reader) :
    ℕ → Result (List ℤ × signing.LeafGroup × shake.Shake256Reader)
  | 0 => ok ([], group, r)
  | b+1 => do
    let prev ← blocks hs tg group r b
    let out ← drawSteps (polOf S t tg prev.1) (polOf_admitted hs tg prev.1)
      prev.2.1 prev.2.2 pairs
    ok (prev.1 ++ liftZ S t tg prev.1 out.1, out.2.1, out.2.2)

theorem blocks_eq (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (u tail : List ℕ) (hg : group.logn.val = t.logn) (hr : streamDelivers r (u ++ tail))
    (b : ℕ) (hu : blockBytes * b ≤ u.length) :
    ∃ gr rr, blocks hs tg group r b = ok (candFrom S t tg b [] u, gr, rr) ∧
      gr.logn.val = t.logn ∧ streamDelivers rr (u.drop (blockBytes * b) ++ tail) := by
  induction b with
  | zero =>
    refine ⟨group, r, rfl, hg, ?_⟩
    simpa using hr
  | succ b ih =>
    rw [Nat.mul_succ] at hu
    obtain ⟨gr, rr, he, hl, hsuf⟩ := ih (by omega)
    let H := candFrom S t tg b [] u
    obtain ⟨gr', rr', hdraw, hl', hsuf', _⟩ := drawSteps_eq
      (polOf S t tg H) (polOf_admitted hs tg H) gr rr _ tail
      (by rw [hl]; exact logn hs) (by rw [List.length_drop]; omega) hsuf pairs
      (by decide) le_rfl
    refine ⟨gr', rr', ?_, by rw [hl', hl], ?_⟩
    · rw [blocks, he, bind_ok]
      dsimp only
      rw [hdraw, bind_ok]
      dsimp only
      rw [hl, steps_full, candFrom_snoc]
      rfl
    · rwa [List.drop_drop, ← Nat.mul_succ] at hsuf'

/-- Stop the run at the pair containing position i. This observes the
actual bytes left in the group by that call to LeafGroup.draw. -/
noncomputable def inspect (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (i : ℕ) (group : signing.LeafGroup) (r : shake.Shake256Reader) :
    Result (List ℤ × signing.LeafGroup × shake.Shake256Reader) := do
  let prev ← blocks hs tg group r (block i)
  drawSteps (polOf S t tg prev.1) (polOf_admitted hs tg prev.1)
    prev.2.1 prev.2.2 (slot i + 1)

/-- All positions of the current block use the same concrete array.
The suffix starts exactly at the following block, even for slot zero. -/
theorem inspect_eq (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (i : Fin (2 * t.n)) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (u tail : List ℕ) (hg : group.logn.val = t.logn) (hr : streamDelivers r (u ++ tail))
    (hu : u.length = directStreamLen t.n) :
    let H := candFrom S t tg (block i) [] u
    let expected := steps (degreeOf t.logn) (polOf S t tg H) (blockAt u (block i)) (slot i + 1)
    ∃ gr rr, inspect hs tg i group r = ok (expected.1, gr, rr) ∧
      gr.logn.val = t.logn ∧ streamDelivers rr (u.drop (blockBytes * (block i + 1)) ++ tail) ∧
      ofArray gr.bytes = blockAt u (block i) ∧ decoded (degreeOf t.logn) gr.bytes gr.cells ∧
      counter gr = expected.2 := by
  have hf := fits (degree hs) i hu
  rw [Nat.mul_succ] at hf
  obtain ⟨gr, rr, he, hl, hsuf⟩ := blocks_eq hs tg group r u tail hg hr (block i) (by omega)
  let H := candFrom S t tg (block i) [] u
  obtain ⟨gr', rr', hdraw, hl', hsuf', hb, hd, hc⟩ := drawSteps_eq
    (polOf S t tg H) (polOf_admitted hs tg H) gr rr _ tail
    (by rw [hl]; exact logn hs) (by rw [List.length_drop]; omega) hsuf (slot i + 1)
    (by omega) (coordinate i).2
  rw [hl] at hdraw hd hc
  rw [List.drop_drop, ← Nat.mul_succ] at hsuf'
  refine ⟨gr', rr', ?_, by rw [hl', hl], hsuf', hb, hd, hc⟩
  rw [inspect, he, bind_ok]
  exact hdraw

/-- The full integer path of the calls, before the range flag is applied. -/
noncomputable def path (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (group : signing.LeafGroup) (r : shake.Shake256Reader) :
    Result (List ℤ) := do
  let out ← blocks hs tg group r (candBlocks t.n)
  ok out.1

theorem path_eq (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (group : signing.LeafGroup) (r : shake.Shake256Reader)
    (u tail : List ℕ) (hg : group.logn.val = t.logn) (hr : streamDelivers r (u ++ tail))
    (hu : u.length = directStreamLen t.n) :
    path hs tg group r = ok (candPath S t tg u) := by
  obtain ⟨_, _, he, _⟩ := blocks_eq hs tg group r u tail hg hr (candBlocks t.n) hu.ge
  rw [path, he, bind_ok]
  rfl

/-- The only stochastic premise is the law of the consumed sampler bytes.
The unread suffix and the initial group may depend on those bytes. -/
structure Source (Ω : Type) (t : Storage.ExpandedKey) where
  law : PMF Ω
  group : Ω → signing.LeafGroup
  reader : Ω → shake.Shake256Reader
  tape : Ω → List ℕ
  tail : Ω → List ℕ
  logn : ∀ ω ∈ law.support, (group ω).logn.val = t.logn
  delivers : ∀ ω ∈ law.support, streamDelivers (reader ω) (tape ω ++ tail ω)
  uniform : law.map tape = streamDist (directStreamLen t.n)

variable {Ω : Type}

theorem Source.length (src : Source Ω t) (ω : Ω) (hω : ω ∈ src.law.support) :
    (src.tape ω).length = directStreamLen t.n := by
  refine (Math.StreamWalk.streamDist_support_length _ _ ?_).1
  rw [← src.uniform, PMF.support_map]
  exact ⟨ω, hω, rfl⟩

theorem Source.transfer (src : Source Ω t) {α : Type} (actual : Ω → α) (model : List ℕ → α)
    (he : ∀ ω ∈ src.law.support, actual ω = model (src.tape ω)) :
    src.law.map actual = (streamDist (directStreamLen t.n)).map model := by
  rw [← src.uniform, PMF.map_comp]
  unfold PMF.map
  exact bind_congr_support _ _ _ fun ω hω => congrArg PMF.pure (he ω hω)

theorem Source.transfer_ok (src : Source Ω t) {α : Type} (actual : Ω → Result α)
    (model : List ℕ → α) (he : ∀ ω ∈ src.law.support, actual ω = ok (model (src.tape ω))) :
    src.law.map actual = ((streamDist (directStreamLen t.n)).map model).map Result.ok := by
  rw [PMF.map_comp]
  exact src.transfer _ _ he

theorem mass_ok {α : Type} (μ : PMF α) (a : α) :
    μ.map Result.ok (ok a) = μ a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · rw [ite_eq_left rfl]
  · intro b hb
    exact ite_eq_right (fun he => hb (Result.ok_injective he).symm)

theorem path_dist (hs : Math.SignerSetup xof tabs P S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) :
    src.law.map (fun ω => path hs tg (src.group ω) (src.reader ω)) =
      (distQd S t tg).map Result.ok := by
  rw [← candPath_dist hs tg]
  exact src.transfer_ok _ _ fun ω hω =>
    path_eq hs tg _ _ _ _ (src.logn ω hω) (src.delivers ω hω) (src.length ω hω)

end FalconQ64.Refine.CandidateReader
