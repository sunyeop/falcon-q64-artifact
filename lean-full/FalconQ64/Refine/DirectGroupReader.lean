/-
Shared block at the Rust reader interface. An arbitrary initial LeafGroup is
reset on slot zero. Each subsequent call uses the previous Rust state, including
its counter after the last available reserve word has been consumed.
-/
import FalconQ64.Refine.DirectGroupBlock

set_option autoImplicit false

namespace FalconQ64.Refine.DirectGroupReader

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec.Storage (degreeOf)
open FalconQ64.Spec.DirectSigner (streamDelivers CellsDecoded)
open FalconQ64.Spec.DirectGroup
open FalconQ64.Refine.DirectGroupBlock

/-- Bytes in the order delivered by the reader. -/
def tapeOf (b : Block376) : List ℕ := List.ofFn fun i : Fin 376 => (b i).val

theorem tapeOf_length (b : Block376) : (tapeOf b).length = blockBytes := List.length_ofFn

theorem ofList_tapeOf (b : Block376) : Block376.ofList (tapeOf b) = b := by
  funext i
  apply Fin.ext
  change (tapeOf b).getD i.val 0 % 256 = (b i).val
  rw [List.getD_eq_getElem _ _ (by rw [tapeOf_length]; exact i.isLt)]
  simp only [tapeOf, List.getElem_ofFn, Nat.mod_eq_of_lt (b i).isLt]

/-- The actual sequence of Rust calls with pair inputs selected adaptively. -/
noncomputable def readerSteps (π : Policy) (g : signing.LeafGroup) (r : shake.Shake256Reader) :
    ℕ → Result (List ℤ × signing.LeafGroup × shake.Shake256Reader)
  | 0 => ok ([], g, r)
  | t + 1 => do
    let prev ← readerSteps π g r t
    let p := π prev.1
    let next ← signing.LeafGroup.draw prev.2.1 (word p.isigma) (params p) (slotIndex t) prev.2.2
    ok (prev.1 ++ [(next.1.val.getD 0 0#i32).val, (next.1.val.getD 1 0#i32).val],
      next.2.1, next.2.2)

/-- At slot zero the old cells, bytes and counter can have arbitrary values. -/
def StateOK (π : Policy) (g : signing.LeafGroup) (b : Block376) (tail : List ℕ) (t : ℕ)
    (g' : signing.LeafGroup) (r' : shake.Shake256Reader) : Prop :=
  g'.logn = g.logn ∧
    streamDelivers r' (if t = 0 then tapeOf b ++ tail else tail) ∧
    (t ≠ 0 → Block376.ofArray g'.bytes = b ∧ CellsDecoded (degreeOf g.logn.val) g'.bytes g'.cells ∧
      g'.used.val = (runSteps (degreeOf g.logn.val) π b t).2)

theorem counter_bound (deg : FalconQ64.Spec.Degree) (π : Policy) (b : Block376) :
    ∀ t, (runSteps deg π b t).2 ≤ 2 * t
  | 0 => by simp [runSteps]
  | t + 1 => by
    rw [runSteps]
    exact (pair_used deg (π (runSteps deg π b t).1) t b (runSteps deg π b t).2).trans
      (by have := counter_bound deg π b t; omega)

theorem readerSteps_eq (π : Policy) (hπ : WordInputs π) (g : signing.LeafGroup)
    (r : shake.Shake256Reader) (b : Block376) (tail : List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10) (hr : streamDelivers r (tapeOf b ++ tail)) :
    ∀ t, t ≤ 64 → ∃ g' r',
      readerSteps π g r t = ok ((runSteps (degreeOf g.logn.val) π b t).1, g', r') ∧
      StateOK π g b tail t g' r'
  | 0, _ => ⟨g, r, rfl, rfl, hr, fun h => (h rfl).elim⟩
  | t+1, ht => by
    obtain ⟨g₀, r₀, he, hlog, hread, hprev⟩ :=
      readerSteps_eq π hπ g r b tail hg hr t (by omega)
    let tape := if t = 0 then tapeOf b ++ tail else tail
    let s := runSteps (degreeOf g.logn.val) π b t
    let p := π s.1
    have hslot := slotIndex_val t (by omega)
    have hlen : (slotIndex t).val = 0 → blockBytes ≤ tape.length := by
      intro hz
      rw [hslot] at hz
      simp [tape, hz, tapeOf_length]
    have hcount : (if t = 0 then 0 else g₀.used.val) = s.2 := by
      by_cases hz : t = 0
      · simp [s, hz, runSteps]
      · rw [ite_eq_right hz]
        exact (hprev hz).2.2
    have hcells : (slotIndex t).val ≠ 0 → g₀.used.val + 2 < 2 ^ 32 ∧
        CellsDecoded (degreeOf g₀.logn.val) g₀.bytes g₀.cells := by
      rw [hslot, hlog]
      intro hz
      refine ⟨?_, (hprev hz).2.1⟩
      rw [(hprev hz).2.2]
      have := counter_bound (degreeOf g.logn.val) π b t
      omega
    obtain ⟨out, g₁, r₁, hd, h0, h1, hb, hu, hl, hc, hs⟩ :=
      DirectGroup.leafgroup_draw_spec_holds g₀ (word p.isigma) (params p) (slotIndex t) r₀ tape
        (by rw [hlog]; exact hg) hread hlen hcells
    have hblock :
        (if t = 0 then Block376.ofList (tape.take blockBytes) else Block376.ofArray g₀.bytes) = b := by
      by_cases hz : t = 0
      · rw [ite_eq_left hz]
        have htake : tape.take blockBytes = tapeOf b := by
          rw [show tape = tapeOf b ++ tail from ite_eq_left hz, ← tapeOf_length b,
            List.take_left]
        rw [htake, ofList_tapeOf]
      · rw [ite_eq_right hz]
        exact (hprev hz).1
    have htail : (if (slotIndex t).val = 0 then tape.drop blockBytes else tape) = tail := by
      rw [hslot]
      by_cases hz : t = 0
      · rw [ite_eq_left hz, show tape = tapeOf b ++ tail from ite_eq_left hz,
          ← tapeOf_length b, List.drop_left]
      · simp [tape, hz]
    rw [htail] at hs
    rw [hlog] at hc
    obtain ⟨hw, hc0, hc1⟩ := hπ s.1
    have ec0 : ((params p).val.getD 0 0#u64).val = p.c0 := word_val p.c0 hc0
    have ec1 : ((params p).val.getD 1 0#u64).val = p.c1 := word_val p.c1 hc1
    simp only [groupDraw, hlog, hslot, hblock, hcount, word_val p.isigma hw, ec0, ec1] at h0 h1 hb hu
    refine ⟨g₁, r₁, ?_, hl.trans hlog, by simpa using hs, fun _ => ⟨hb, hc, hu⟩⟩
    rw [readerSteps, he, bind_ok]
    dsimp only
    rw [hd, bind_ok, runSteps]
    dsimp only
    rw [h0, h1]

/-- All 64 calls succeed. Exactly 376 bytes are consumed, and the final
counter and decoded group are those of the concrete input block. -/
theorem readerBlock_eq (π : Policy) (hπ : WordInputs π) (g : signing.LeafGroup)
    (r : shake.Shake256Reader) (b : Block376) (tail : List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10) (hr : streamDelivers r (tapeOf b ++ tail)) :
    ∃ g' r', readerSteps π g r 64 = ok (runBlock (degreeOf g.logn.val) π b, g', r') ∧
      g'.logn = g.logn ∧ streamDelivers r' tail ∧ Block376.ofArray g'.bytes = b ∧
      CellsDecoded (degreeOf g.logn.val) g'.bytes g'.cells ∧
      g'.used.val = (runSteps (degreeOf g.logn.val) π b 64).2 := by
  obtain ⟨g', r', he, hl, hs, hb⟩ := readerSteps_eq π hπ g r b tail hg hr 64 le_rfl
  exact ⟨g', r', he, hl, hs, hb (by norm_num)⟩

noncomputable def observe (π : Policy) (g : signing.LeafGroup) (r : shake.Shake256Reader) :
    Result (List ℤ) := do
  let next ← readerSteps π g r 64
  ok next.1

theorem observe_eq_execute (π : Policy) (hπ : WordInputs π) (g : signing.LeafGroup)
    (r : shake.Shake256Reader) (b : Block376) (tail : List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10) (hr : streamDelivers r (tapeOf b ++ tail)) :
    observe π g r = execute (degreeOf g.logn.val) π b := by
  obtain ⟨g', r', he, _⟩ := readerBlock_eq π hπ g r b tail hg hr
  rw [observe, he, bind_ok, execute_ok _ π hπ]

/-- Conditional on reader behavior only, equality holds for any law on
the initial block and arbitrary unread tails depending on that block. -/
theorem observe_law (π : Policy) (hπ : WordInputs π) (g : signing.LeafGroup)
    (reader : Block376 → shake.Shake256Reader) (tail : Block376 → List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hr : ∀ b, streamDelivers (reader b) (tapeOf b ++ tail b)) (μ : PMF Block376) :
    μ.map (fun b => observe π g (reader b)) = μ.map (execute (degreeOf g.logn.val) π) := by
  apply congrArg (fun f => μ.map f)
  exact funext fun b => observe_eq_execute π hπ g _ _ _ hg (hr b)

/-- The modeled reader cannot produce a malformed block or failed execution. -/
theorem observe_failure_zero (π : Policy) (hπ : WordInputs π) (g : signing.LeafGroup)
    (reader : Block376 → shake.Shake256Reader) (tail : Block376 → List ℕ)
    (hg : g.logn.val = 9 ∨ g.logn.val = 10)
    (hr : ∀ b, streamDelivers (reader b) (tapeOf b ++ tail b)) (μ : PMF Block376) :
    FalconQ64.Spec.PathDist.prob (μ.map (fun b => observe π g (reader b)))
      {r | ¬ ∃ xs, r = ok xs ∧ xs.length = 128} = 0 := by
  rw [observe_law π hπ g reader tail hg hr μ]
  exact execute_failure_zero _ _ hπ _

end FalconQ64.Refine.DirectGroupReader
