/-
The reader-facing block experiment of independent80. Each call below is the
extracted LeafGroup.draw. A successful sequence reads exactly one block, for
any tail and any starting contents of the byte and descriptor arrays.
-/
import FalconQ64.Refine.IndependentLaw

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentReader

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec.Storage (degreeOf)
open FalconQ64.Spec.DirectSigner (streamDelivers)
open FalconQ64.Spec.IndependentSigner (CellsDecoded)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Refine.IndependentGroup
open FalconQ64.Refine.IndependentLaw

/-- Order of the bytes supplied by the explicit reader model. -/
def tapeOf (b : Block640) : List ℕ := List.ofFn fun i : Fin 640 => (b i).val

theorem tapeOf_length (b : Block640) : (tapeOf b).length = blockBytes :=
  List.length_ofFn

theorem ofList_tapeOf (b : Block640) : Block640.ofList (tapeOf b) = b := by
  funext i
  apply Fin.ext
  change (tapeOf b).getD i.val 0 % 256 = (b i).val
  rw [List.getD_eq_getElem _ _ (by rw [tapeOf_length]; exact i.isLt)]
  simp only [tapeOf, List.getElem_ofFn, Nat.mod_eq_of_lt (b i).isLt]

/-- A policy is invoked on the earlier returned values. The state and reader
for the next extracted call are precisely those returned by the previous call. -/
noncomputable def readerSteps (π : WordPolicy) (g : signing.LeafGroup) (r : shake.Shake256Reader) :
    ℕ → Result (List ℤ × signing.LeafGroup × shake.Shake256Reader)
  | 0 => ok ([], g, r)
  | t + 1 => do
    let prev ← readerSteps π g r t
    let words := π prev.1
    let next ← signing.LeafGroup.draw prev.2.1 words.1 words.2 (slotWord t) prev.2.2
    ok (prev.1 ++ [(signedPair next.1).1, (signedPair next.1).2], next.2.1, next.2.2)

/-- The suffix is untouched. Before the first pair the block is unread,
afterwards the group's bytes and cells agree with that same input. -/
def Inv (g : signing.LeafGroup) (b : Block640) (tail : List ℕ) (t : ℕ)
    (g' : signing.LeafGroup) (r' : shake.Shake256Reader) : Prop :=
  g'.logn = g.logn ∧
    streamDelivers r' (if t = 0 then tapeOf b ++ tail else tail) ∧
    (t ≠ 0 → Block640.ofArray g'.bytes = b ∧ CellsDecoded (degreeOf g.logn.val) g'.bytes g'.cells)

theorem readerSteps_eq (π : WordPolicy) (g : signing.LeafGroup) (r : shake.Shake256Reader)
    (b : Block640) (tail : List ℕ) (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hr : streamDelivers r (tapeOf b ++ tail)) :
    ∀ t, t ≤ 32 → ∃ g' r',
      readerSteps π g r t =
        ok (runSteps (degreeOf g.logn.val) (policy π) b t, g', r') ∧
      Inv g b tail t g' r'
  | 0, _ => ⟨g, r, rfl, rfl, hr, fun h => (h rfl).elim⟩
  | t+1, ht => by
    obtain ⟨g₀, r₀, he, hlog, hread, hprev⟩ :=
      readerSteps_eq π g r b tail hg hr t (by omega)
    let tape := if t = 0 then tapeOf b ++ tail else tail
    let words := π (runSteps (degreeOf g.logn.val) (policy π) b t)
    have hslot := slotWord_val t (by omega)
    have hlen : (slotWord t).val = 0 → blockBytes ≤ tape.length := by
      intro hz
      rw [hslot] at hz
      simp [tape, hz, tapeOf_length]
    have hcells : (slotWord t).val ≠ 0 → CellsDecoded (degreeOf g₀.logn.val) g₀.bytes g₀.cells := by
      rw [hslot, hlog]
      exact fun h => (hprev h).2
    obtain ⟨out, g₁, r₁, hd, h0, h1, hb, hl, hc, hs⟩ :=
      leafgroup_draw_spec_holds g₀ words.1 words.2 (slotWord t) r₀ tape
        (by rw [hlog]; exact hg) hread hlen hcells
    have hblock :
        (if t = 0 then Block640.ofList (tape.take blockBytes) else Block640.ofArray g₀.bytes) = b := by
      by_cases hz : t = 0
      · rw [ite_eq_left hz]
        have htake : tape.take blockBytes = tapeOf b := by
          rw [show tape = tapeOf b ++ tail from ite_eq_left hz, ← tapeOf_length b,
            List.take_left]
        rw [htake, ofList_tapeOf]
      · rw [ite_eq_right hz]
        exact (hprev hz).1
    have htail : (if (slotWord t).val = 0 then tape.drop blockBytes else tape) = tail := by
      rw [hslot]
      by_cases hz : t = 0
      · rw [ite_eq_left hz, show tape = tapeOf b ++ tail from ite_eq_left hz,
          ← tapeOf_length b, List.drop_left]
      · simp [tape, hz]
    rw [htail] at hs
    rw [hlog] at hc
    simp only [groupDraw, hlog, hslot, hblock] at h0 h1 hb
    refine ⟨g₁, r₁, ?_, hl.trans hlog, by simpa using hs, fun _ => ⟨hb, hc⟩⟩
    rw [readerSteps, he, bind_ok]
    dsimp only
    rw [hd, bind_ok, runSteps]
    dsimp only [policy, center, signedPair]
    rw [h0, h1]

/-- The full 640-byte block via 32 calls to LeafGroup.draw. -/
theorem readerBlock_eq (π : WordPolicy) (g : signing.LeafGroup) (r : shake.Shake256Reader)
    (b : Block640) (tail : List ℕ) (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hr : streamDelivers r (tapeOf b ++ tail)) :
    ∃ g' r', readerSteps π g r 32 = ok (runBlock (degreeOf g.logn.val) (policy π) b, g', r') ∧
      g'.logn = g.logn ∧ streamDelivers r' tail ∧ Block640.ofArray g'.bytes = b ∧
      CellsDecoded (degreeOf g.logn.val) g'.bytes g'.cells := by
  obtain ⟨g', r', he, hl, hs, hb⟩ := readerSteps_eq π g r b tail hg hr 32 (by norm_num)
  exact ⟨g', r', he, hl, hs, hb (by norm_num)⟩

noncomputable def observe (π : WordPolicy) (g : signing.LeafGroup) (r : shake.Shake256Reader) :
    Result (List ℤ) := do
  let (zs, _, _) ← readerSteps π g r 32
  ok zs

/-- This distribution is conditional only on the observable reader behavior.
The actual stream may have any unread suffix depending on the block. -/
theorem readerBlock_dist (π : WordPolicy) (g : signing.LeafGroup)
    (reader : Block640 → shake.Shake256Reader) (tail : Block640 → List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hr : ∀ b, streamDelivers (reader b) (tapeOf b ++ tail b)) :
    uniformBlock.map (fun b => observe π g (reader b)) =
      (blockDist (degreeOf g.logn.val) (policy π)).map Result.ok := by
  rw [← FalconQ64.Math.IndependentBlockDist.uniform_block_dist_holds _ _, PMF.map_comp]
  apply congrArg (fun f => uniformBlock.map f)
  funext b
  obtain ⟨g', r', he, _⟩ := readerBlock_eq π g (reader b) b (tail b) hg (hr b)
  rw [observe, he, bind_ok]
  rfl

end FalconQ64.Refine.IndependentReader
