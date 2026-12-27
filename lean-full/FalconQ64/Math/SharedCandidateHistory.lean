/-
Shared sampler inputs at every draw of a candidate. The observation includes
all earlier virtual outputs and the resulting center. The unsaturated count
is derived from the local run, never inferred from the outputs.
-/
import FalconQ64.Math.SharedHistory
import FalconQ64.Math.CandidateWindow
import FalconQ64.Math.DirectCandidate

set_option autoImplicit false

namespace FalconQ64.Math.SharedCandidateHistory

open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.DirectGroup
open FalconQ64.Spec.DirectSigner (directStreamLen)
open FalconQ64.Math.DirectCandidate (candBlocks candFrom candPath blockAt blockOut blockOut_length)
open FalconQ64.Math.DirectTransfer (liftL_take liftZ polOf)
open FalconQ64.Math.CandidateDist (fxCenter)
open FalconQ64.Math.FullLeafHistory (before firstDraw index)
open FalconQ64.Math.FullLeafRequests (Prefix)
open FalconQ64.Math.SharedHistory (Word selected)
open scoped ENNReal

theorem take_pairs (d : Degree) (π : Policy) (b : Block376) (m N : ℕ) (h : m ≤ N) :
    (runSteps d π b N).1.take (2*m) = (runSteps d π b m).1 := by
  induction N with
  | zero => have := Nat.eq_zero_of_le_zero h; subst m; rfl
  | succ N ih =>
    by_cases he : m = N+1
    · subst m
      exact List.take_of_length_le (runSteps_length d π b (N+1)).le
    · rw [runSteps]
      dsimp only
      rw [List.take_append_of_le_length]
      · exact ih (by omega)
      · rw [runSteps_length]; omega

theorem take_before (d : Degree) (π : Policy) (b : Block376) (m : ℕ)
    (hm : m < 64) (second : Bool) :
    (runBlock d π b).take (index m second) = (before d π m second b).1 := by
  cases second with
  | false => exact take_pairs d π b m 64 hm.le
  | true =>
    change (runSteps d π b 64).1.take (2*m+1) = _
    have e (l : List ℤ) : (l.take (2*(m+1))).take (2*m+1) = l.take (2*m+1) := by
      rw [List.take_take]; congr 1; omega
    rw [← e, take_pairs d π b (m+1) 64 hm, runSteps]
    dsimp only
    rw [← runSteps_length d π b m, List.take_length_add_append]
    simp only [List.take_succ_cons, List.take_zero, before, firstDraw, ite_true, pair,
      Nat.mod_eq_of_lt hm]

def pos (i : ℕ) : Fin 128 := ⟨i % 128, Nat.mod_lt _ (by decide)⟩
def pairAt (i : ℕ) : ℕ := i % positions / 2
def second (i : ℕ) : Bool := decide (i % 2 = 1)

theorem pos_eq (i : ℕ) : (pos i).val = index (pairAt i) (second i) := by
  simp only [pos, index, pairAt, second, positions, decide_eq_true_eq]
  split <;> omega

theorem pairAt_lt (i : ℕ) : pairAt i < 64 := by
  unfold pairAt positions; omega

variable (S : Tables) (t : Storage.ExpandedKey) (tg : Target)

/-- The state just before draw i inside its block. The policy is
initialized with the complete preceding path H. -/
noncomputable def state (i : ℕ) (H : List ℤ) (b : Block376) : List ℤ × ℕ :=
  before (Storage.degreeOf t.logn) (polOf S t tg H) (pairAt i) (second i) b

noncomputable def earlier (i : ℕ) (u : List ℕ) : List ℤ :=
  candFrom S t tg (i / positions) [] u

def current (i : ℕ) (u : List ℕ) : Block376 := blockAt u (i / positions)

theorem block_lt (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n)) :
    i.val / positions + 1 ≤ candBlocks t.n := by
  have he : 2 * t.n = positions * candBlocks t.n := by
    rcases hn with h | h <;> rw [h] <;> rfl
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < positions)).2
  rw [Nat.mul_comm (candBlocks t.n) positions, ← he]
  exact i.isLt

theorem fits (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n)) :
    blockBytes * (i.val / positions + 1) ≤ directStreamLen t.n :=
  Nat.mul_le_mul_left _ (block_lt t hn i)

/-- Coordinates before i consist exactly of the preceding complete
blocks and the lifted local offsets, including a possible first draw. -/
theorem prior_path (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n)) (u : List ℕ) :
    (candPath S t tg u).take i = earlier S t tg i u ++
      liftZ S t tg (earlier S t tg i u)
        (state S t tg i (earlier S t tg i u) (current i u)).1 := by
  have ht := CandidateWindow.run_take (bytes := blockBytes) (blockOut S t tg) positions
    (blockOut_length S t tg) (i.val / positions) (candBlocks t.n) (i.val % positions)
    (block_lt t hn i) (Nat.mod_lt i.val (by decide : 0 < positions)).le u
  rw [Nat.div_add_mod] at ht
  change (candPath S t tg u).take i = earlier S t tg i u ++
      (blockOut S t tg (earlier S t tg i u) (current i u)).take (pos i).val at ht
  rw [ht, pos_eq]
  unfold blockOut liftZ
  rw [← liftL_take, take_before _ _ _ _ (pairAt_lt _) _]
  rfl

abbrev History := List ℤ × ℤ
abbrev Fields := Prefix × ℕ × Word

noncomputable def history (zs : List ℤ) : History := (zs, fxCenter S t tg zs)

noncomputable def prior (i : ℕ) (u : List ℕ) : History :=
  history S t tg ((candPath S t tg u).take i)

noncomputable def localPrior (H : List ℤ) (st : List ℤ × ℕ) : History :=
  history S t tg (H ++ liftZ S t tg H st.1)

/-- The current prefix, saturated number remaining before the draw, and
low input. No replacement by a fresh word is made after exhaustion. -/
noncomputable def fields (i : ℕ) (u : List ℕ) : Fields :=
  let b := current i u
  let used := (state S t tg i (earlier S t tg i u) b).2
  ((decodeBlock b).1 (pos i), remaining used, selected b used)

theorem prior_eq (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n)) (u : List ℕ) :
    prior S t tg i u = localPrior S t tg (earlier S t tg i u)
      (state S t tg i (earlier S t tg i u) (current i u)) := by
  rw [prior, prior_path S t tg hn i u]
  rfl

noncomputable def priorCount (i : ℕ) (u : List ℕ) : History × ℕ :=
  (prior S t tg i u, (fields S t tg i u).2.1)

noncomputable def priorPrefixCount (i : ℕ) (u : List ℕ) : (History × Prefix) × ℕ :=
  ((prior S t tg i u, (fields S t tg i u).1), (fields S t tg i u).2.1)

theorem prefix_with_prior_mass (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n))
    (y : History × ℕ) (z : Prefix) :
    (streamDist (directStreamLen t.n)).map
        (fun u => (priorCount S t tg i u, (fields S t tg i u).1)) (y, z) =
      (streamDist (directStreamLen t.n)).map (priorCount S t tg i) y * ((2 : ℝ≥0∞) ^ 20)⁻¹ := by
  let q := fun (H : List ℤ) (b : Block376) =>
    let st := state S t tg i H b
    (localPrior S t tg H st, remaining st.2)
  have he : priorCount S t tg i = fun u => q (earlier S t tg i u) (current i u) := by
    funext u
    rw [priorCount, prior_eq S t tg hn i u]
    rfl
  rw [he]
  exact CandidateWindow.window_factor (bytes := blockBytes) (blockOut S t tg)
    _ _ (fits t hn i) (fun H b => (q H b, (decodeBlock b).1 (pos i))) q (y, z) y _
    (fun H => SharedHistory.prefix_mass (Storage.degreeOf t.logn) (polOf S t tg H)
      _ _ (pos i) (pos_eq i) (fun st => (localPrior S t tg H st, remaining st.2)) y z)

theorem low_with_prefix_mass (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n))
    (y : History × Prefix) (k : ℕ) (hk : 0 < k) (z : Word) :
    (streamDist (directStreamLen t.n)).map
        (fun u => (priorPrefixCount S t tg i u, (fields S t tg i u).2.2)) ((y, k), z) =
      (streamDist (directStreamLen t.n)).map (priorPrefixCount S t tg i) (y, k) *
        ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
  let q := fun (H : List ℤ) (b : Block376) =>
    let st := state S t tg i H b
    ((localPrior S t tg H st, (decodeBlock b).1 (pos i)), remaining st.2)
  have he : priorPrefixCount S t tg i = fun u => q (earlier S t tg i u) (current i u) := by
    funext u
    rw [priorPrefixCount, prior_eq S t tg hn i u]
    rfl
  rw [he]
  exact CandidateWindow.window_factor (bytes := blockBytes) (blockOut S t tg)
    _ _ (fits t hn i) (fun H b => (q H b, selected b (state S t tg i H b).2)) q ((y, k), z) (y, k) _
    (fun H => SharedHistory.reserve_mass (Storage.degreeOf t.logn) (polOf S t tg H)
      _ (pairAt_lt i) (second i) (fun st ps => (localPrior S t tg H st, ps (pos i))) y k hk z)

theorem exhausted (i : ℕ) (u : List ℕ) (h : (fields S t tg i u).2.1 = 0) :
    (fields S t tg i u).2.2.val = reserveSentinel :=
  SharedHistory.exhausted _ _ h

/-- Exhaustion puts mass one on all ones. With a positive count there
is no atom other than the ones belonging to the uniform 64-bit law. -/
def sentinel : Word := ⟨reserveSentinel, by unfold reserveSentinel; omega⟩

noncomputable def lowLaw (k : ℕ) : PMF Word :=
  if k = 0 then PMF.pure sentinel else uniformPMF Word

theorem fixed_on {α β γ : Type} (μ : PMF γ) (obs : γ → α) (v : γ → β) (a : α) (b e : β)
    (he : ∀ x, obs x = a → v x = e) :
    μ.map (fun x => (obs x, v x)) (a, b) = μ.map obs a * PMF.pure e b := by
  classical
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  by_cases h : a = obs x
  · simp only [h, he x h.symm, Prod.mk.injEq, true_and, ite_true, PMF.pure_apply]
    split <;> simp
  · simp [h]

theorem low_mass (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n))
    (y : History × Prefix) (k : ℕ) (z : Word) :
    (streamDist (directStreamLen t.n)).map
        (fun u => (priorPrefixCount S t tg i u, (fields S t tg i u).2.2)) ((y, k), z) =
      (streamDist (directStreamLen t.n)).map (priorPrefixCount S t tg i) (y, k) * lowLaw k z := by
  unfold lowLaw
  split
  · subst k
    exact fixed_on _ _ _ _ _ _ (fun u hu =>
      Fin.ext (exhausted S t tg i u (Prod.mk.inj hu).2))
  · rename_i hk
    rw [low_with_prefix_mass S t tg hn i y k (Nat.pos_of_ne_zero hk) z,
      DirectBlockDist.uniformPMF_apply]
    simp only [Word, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

theorem sum_hidden {α β γ : Type} (μ : PMF γ) (obs : γ → α) (cnt : γ → ℕ) (v : γ → β)
    (a : α) (b : β) :
    μ.map (fun x => (obs x, v x)) (a, b) =
      ∑' k : ℕ, μ.map (fun x => ((obs x, cnt x), v x)) ((a, k), b) := by
  classical
  simp only [PMF.map_apply]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (cnt x)]
  · simp
  · intro k hk; simp [hk]

theorem sum_hidden_left {α γ : Type} (μ : PMF γ) (obs : γ → α) (cnt : γ → ℕ) (a : α) :
    μ.map obs a = ∑' k : ℕ, μ.map (fun x => (obs x, cnt x)) (a, k) := by
  classical
  simp only [PMF.map_apply]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (cnt x)]
  · simp
  · intro k hk; simp [hk]

/-- The prefix remains uniform when the remaining count is hidden. -/
theorem prefix_visible_mass (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n))
    (y : History) (z : Prefix) :
    (streamDist (directStreamLen t.n)).map
        (fun u => (prior S t tg i u, (fields S t tg i u).1)) (y, z) =
      (streamDist (directStreamLen t.n)).map (prior S t tg i) y * ((2 : ℝ≥0∞) ^ 20)⁻¹ := by
  let cnt := fun u => (fields S t tg i u).2.1
  rw [sum_hidden _ (prior S t tg i) cnt (fun u => (fields S t tg i u).1),
    sum_hidden_left _ (prior S t tg i) cnt, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun k => prefix_with_prior_mass S t tg hn i (y, k) z

noncomputable def priorPrefix (i : ℕ) (u : List ℕ) : History × Prefix :=
  (prior S t tg i u, (fields S t tg i u).1)

/-- With the remaining count hidden, the conditional law is a mixture
over that count. Its weight at zero multiplies the all-ones point mass. -/
theorem low_visible_mass (hn : t.n = 512 ∨ t.n = 1024) (i : Fin (2 * t.n))
    (y : History × Prefix) (z : Word) :
    (streamDist (directStreamLen t.n)).map
        (fun u => (priorPrefix S t tg i u, (fields S t tg i u).2.2)) (y, z) =
      ∑' k : ℕ, (streamDist (directStreamLen t.n)).map (priorPrefixCount S t tg i) (y, k) *
        lowLaw k z := by
  rw [sum_hidden _ (priorPrefix S t tg i) (fun u => (fields S t tg i u).2.1)
    (fun u => (fields S t tg i u).2.2)]
  exact tsum_congr fun k => low_mass S t tg hn i y k z

end FalconQ64.Math.SharedCandidateHistory
