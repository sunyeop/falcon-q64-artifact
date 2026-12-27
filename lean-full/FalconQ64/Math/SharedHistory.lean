/-
Shared input history at a single draw, including the second member of a
pair. The earlier outputs need not determine the counter. When a reserve
word is still available, replacing the selected word cannot change that
history or counter. Once the count is exhausted the selected value is
the deterministic all-ones sentinel.
-/
import FalconQ64.Math.FullLeafHistory

set_option autoImplicit false

namespace FalconQ64.Math.SharedHistory

open FalconQ64.Spec FalconQ64.Spec.DirectGroup
open FalconQ64.Math.DirectBlockDist (uniformPMF_apply uniformPMF_resample
  decode_bijective decode_injective oneCore_out oneCore_boundary sAt_decode sAt)
open FalconQ64.Math.FullLeafHistory (before before_unchanged firstDraw index)
open FalconQ64.Math.FullLeafRequests (Prefix replace decode_replace)
open scoped ENNReal

abbrev Word := Fin (2 ^ 64)

/-- Replace just one of the seven physical words, keeping every prefix. -/
noncomputable def refresh (j : Fin 7) (b : Block376) (x : Word) : Block376 :=
  (Equiv.ofBijective decodeBlock decode_bijective).symm
    ((decodeBlock b).1, Function.update (decodeBlock b).2 j x)

theorem decode_refresh (j : Fin 7) (b : Block376) (x : Word) :
    decodeBlock (refresh j b x) =
      ((decodeBlock b).1, Function.update (decodeBlock b).2 j x) :=
  (Equiv.ofBijective decodeBlock decode_bijective).apply_symm_apply _

theorem prefix_refresh (j : Fin 7) (b : Block376) (x : Word) (i : ℕ) (hi : i < 128) :
    prefixOf (refresh j b x) i = prefixOf b i := by
  have h := congrArg (fun d : Prefixes128 × Suffixes7 => (d.1 ⟨i, hi⟩).val)
    (decode_refresh j b x)
  exact h

theorem reserve_earlier (j : Fin 7) (b : Block376) (x : Word) (u : ℕ) (hu : u < j.val) :
    reserve (refresh j b x) u = reserve b u := by
  rw [← sAt_decode, ← sAt_decode, decode_refresh]
  unfold sAt remaining suffixCount
  split
  · dsimp only
    rw [Function.update_of_ne]
    intro e
    have := congrArg Fin.val e
    simp only at this
    omega
  · rfl

/-- A nonboundary draw can read the current low word without using it.
Consequently a low word can be replaced until the first boundary that
actually consumes that word. -/
theorem one_refresh (d : Degree) (c p ss sc : ℕ) (j : Fin 7) (b : Block376) (x : Word)
    (u : ℕ) (hu : (one d c p ss sc b u).2 ≤ j.val) :
    one d c p ss sc (refresh j b x) u = one d c p ss sc b u := by
  rcases ((one_used d c p ss sc b u).1.trans hu).lt_or_eq with h | h
  · unfold one
    rw [reserve_earlier j b x u h]
  · have hz : (oneCore d c p ss sc (reserve b u)).2 = false := by
      by_contra hn
      have ht : (oneCore d c p ss sc (reserve b u)).2 = true := by
        cases e : (oneCore d c p ss sc (reserve b u)).2
        · exact False.elim (hn e)
        · rfl
      simp only [one, ht, ite_true] at hu
      omega
    simp only [one]
    rw [← oneCore_out d c p ss sc (reserve b u) (reserve (refresh j b x) u) hz,
      ← oneCore_boundary d c p ss sc (reserve b u) (reserve (refresh j b x) u)]

theorem pair_mono (d : Degree) (w c₀ c₁ s : ℕ) (b : Block376) (u : ℕ) :
    u ≤ (pair d w c₀ c₁ s b u).2 := by
  let i := 2 * (s % 64)
  exact (one_used d c₀ (prefixOf b i) (scaledSquareOf w) (scaleOf w) b u).1.trans
    (one_used d c₁ (prefixOf b (i + 1)) (scaledSquareOf w) (scaleOf w) b _).1

theorem pair_refresh (d : Degree) (w c₀ c₁ s : ℕ) (j : Fin 7) (b : Block376) (x : Word)
    (u : ℕ) (hu : (pair d w c₀ c₁ s b u).2 ≤ j.val) :
    pair d w c₀ c₁ s (refresh j b x) u = pair d w c₀ c₁ s b u := by
  let i := 2 * (s % 64)
  have h₀ : (one d c₀ (prefixOf b i) (scaledSquareOf w) (scaleOf w) b u).2 ≤ j.val :=
    (one_used d c₁ (prefixOf b (i + 1)) (scaledSquareOf w) (scaleOf w) b _).1.trans hu
  simp only [pair] at hu ⊢
  rw [prefix_refresh j b x _ (by omega), prefix_refresh j b x _ (by omega),
    one_refresh d _ _ _ _ j b x u h₀, one_refresh d _ _ _ _ j b x _ hu]

theorem steps_refresh (d : Degree) (π : Policy) (j : Fin 7) (b : Block376) (x : Word)
    (m : ℕ) (hu : (runSteps d π b m).2 ≤ j.val) :
    runSteps d π (refresh j b x) m = runSteps d π b m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [runSteps] at hu ⊢
    rw [ih ((pair_mono _ _ _ _ _ _ _).trans hu), pair_refresh d _ _ _ _ j b x _ hu]

theorem before_refresh (d : Degree) (π : Policy) (m : ℕ) (hm : m < 64) (second : Bool)
    (j : Fin 7) (b : Block376) (x : Word) (hu : (before d π m second b).2 ≤ j.val) :
    before d π m second (refresh j b x) = before d π m second b := by
  cases second with
  | false => exact steps_refresh d π j b x m hu
  | true =>
    simp only [before, firstDraw, ite_true] at hu ⊢
    rw [steps_refresh d π j b x m ((one_used _ _ _ _ _ _ _).1.trans hu),
      prefix_refresh j b x (2 * m) (by omega), one_refresh d _ _ _ _ j b x _ hu]

/-- Resampling with a guard on the observation. It suffices that an
observation equal to the specified value survives the update. Applying
the restore law gives the converse. -/
theorem fresh_on {α β γ : Type} [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]
    (put : α → γ → α) (read : α → γ)
    (restore : ∀ d x, put (put d x) (read d) = d) (read_back : ∀ d x, read (put d x) = x)
    (obs : α → β) (actual : α → γ) (y : β)
    (stable : ∀ d x, obs d = y → obs (put d x) = y)
    (correct : ∀ d, obs d = y → actual d = read d) (z : γ) :
    (uniformPMF α).map (fun d => (obs d, actual d)) (y, z) =
      (uniformPMF α).map obs y * uniformPMF γ z := by
  classical
  conv_lhs => rw [← uniformPMF_resample put read restore read_back, PMF.map_bind, PMF.bind_apply]
  conv_rhs => rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun d => ?_
  rw [PMF.map_comp, PMF.map_apply]
  by_cases hd : y = obs d
  · have ho (x : γ) : obs (put d x) = y := stable d x hd.symm
    have hv (x : γ) : actual (put d x) = x := (correct _ (ho x)).trans (read_back d x)
    rw [ite_eq_left hd, tsum_eq_single z]
    · simp only [Function.comp_apply, ho, hv, ite_true]
    · intro x hx
      simp [ho, hv, Ne.symm hx]
  · have ho (x : γ) : y ≠ obs (put d x) := by
      intro he
      have h := stable _ (read d) he.symm
      rw [restore] at h
      exact hd h.symm
    rw [ite_eq_right hd]
    simp [ho]

/-- Extracted reserve values fit the 64-bit type, including at exhaustion. -/
def selected (b : Block376) (u : ℕ) : Word :=
  if h : u < 7 then (decodeBlock b).2 ⟨u, h⟩ else ⟨reserveSentinel, by unfold reserveSentinel; omega⟩

theorem selected_val (b : Block376) (u : ℕ) : (selected b u).val = reserve b u := by
  rw [← sAt_decode]
  unfold selected sAt remaining suffixCount
  by_cases h : u < 7
  · rw [dite_eq_left h, dite_eq_left (by omega)]
    have e : 7 - (7 - min u 7) = u := by omega
    simp only [e]
  · rw [dite_eq_right h, dite_eq_right (by omega)]

/-- A current 20-bit prefix remains uniform even given the earlier
outputs and the exact (unsaturated) request count. -/
theorem prefix_mass {β : Type} (d : Degree) (π : Policy) (m : ℕ) (second : Bool)
    (i : Fin 128) (hi : i.val = index m second) (f : List ℤ × ℕ → β)
    (y : β) (z : Prefix) :
    uniformBlock.map (fun b => (f (before d π m second b), (decodeBlock b).1 i)) (y, z) =
      uniformBlock.map (fun b => f (before d π m second b)) y * ((2 : ℝ≥0∞) ^ 20)⁻¹ := by
  have h := fresh_on (replace i) (fun b => (decodeBlock b).1 i)
    (by intro b x; apply decode_injective; simp [decode_replace])
    (by intro b x; simp [decode_replace])
    (fun b => f (before d π m second b)) (fun b => (decodeBlock b).1 i) y
    (fun b x h => by rw [before_unchanged d π m second i hi]; exact h) (fun _ _ => rfl) z
  simpa only [uniformBlock, uniformPMF_apply, Prefix, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

/-- The low word at the next unspent index is uniform conditional on
the observed history, the current prefix, and the remaining count.
At zero remaining words the premise is intentionally false. -/
theorem reserve_mass {β : Type} (d : Degree) (π : Policy) (m : ℕ) (hm : m < 64)
    (second : Bool) (f : (List ℤ × ℕ) → Prefixes128 → β) (y : β)
    (k : ℕ) (hk : 0 < k) (z : Word) :
    let obs := fun b => (f (before d π m second b) (decodeBlock b).1,
      remaining (before d π m second b).2)
    uniformBlock.map (fun b => (obs b, selected b (before d π m second b).2)) ((y, k), z) =
      uniformBlock.map obs (y, k) * ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
  let obs := fun b => (f (before d π m second b) (decodeBlock b).1,
    remaining (before d π m second b).2)
  let j : Fin 7 := ⟨7 - k, by omega⟩
  have count (b : Block376) (h : obs b = (y, k)) : (before d π m second b).2 = j.val := by
    have he := (Prod.mk.inj h).2
    simp only [remaining, suffixCount] at he
    dsimp only [j]
    omega
  have ha := fresh_on (refresh j) (fun b => (decodeBlock b).2 j)
    (by intro b x; apply decode_injective; simp [decode_refresh])
    (by intro b x; simp [decode_refresh]) obs
    (fun b => selected b (before d π m second b).2) (y, k)
    (fun b x h => by
      unfold obs
      rw [before_refresh d π m hm second j b x (count b h).le, decode_refresh]
      exact h)
    (fun b h => by rw [count b h, selected, dite_eq_left j.isLt]) z
  simpa only [uniformBlock, uniformPMF_apply, Word, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using ha

theorem exhausted (b : Block376) (u : ℕ) (h : remaining u = 0) :
    (selected b u).val = reserveSentinel := by
  unfold remaining suffixCount at h
  rw [selected_val, reserve, ite_eq_right (by unfold suffixCount; omega)]

end FalconQ64.Math.SharedHistory
