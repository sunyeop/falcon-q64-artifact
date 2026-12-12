/-
The exact distribution of a SamplerZAC block (Algorithm `alg:group`; `distribution.tex`, paragraph "Distribution of a
block" of §`sec:direct-transfer`).

* (a) `decode_uniform`: `DirectGroup.decodeBlock` is a bijection from 376-byte blocks to 128
  prefixes of 20 bits and seven 64-bit reserve words, so a uniform block gives independent uniform
  prefixes and reserve words.
* (b) `uniform_block_dist_holds : DirectSigner.uniform_block_dist`: for both degrees and every
  in-block policy `π`
  (the inputs of a pair depend only on the outputs before it), the 128 outputs of `runBlock deg π` under
  a uniform block have the distribution `blockDist π`: the 128-step sequential composition of the kernel
  `K (h, k)`, starting at `k = 7`, hidden `k` forgotten.

Proof method: reveal the randomness in the order of use. The Rust code (`direct_group.rs`,
`reserve`) reads the seven reserve words at fixed addresses, but the decision of a draw depends on
the selected word only on a boundary prefix `row = hi` (`oneCore_out`), and then the counter moves on.
`run` is the block on decoded randomness, written backwards (recursion on the number of remaining
draws) with the state `(j, k)` = (next prefix index, remaining suffixes); it reads the prefix `j`
and the suffix word `7 - k` (`pAt`, `sAt`). `run_dist` is proved by induction: the prefix `j` is
resampled (`uniformPMF_resample`) and revealed; the selected suffix word is resampled and revealed
only when the prefix gives a boundary prefix; otherwise it stays unrevealed (`run` never conditions on the whole
read buffer). `runSteps_eq` identifies `run` with `DirectGroup.runSteps` (the forward pair loop of
`LeafGroup::draw` / `draw_pair` / `draw_one`).

No Rust function is redefined here: everything is about `DirectGroup.{decodeBlock, oneCore, one,
pair, runSteps, runBlock, K, blockKernel, blockDist}` (`Spec/DirectGroup.lean`).
-/
import FalconQ64.Spec.DirectModel

set_option autoImplicit false

namespace FalconQ64.Math.DirectBlockDist

open FalconQ64.Spec FalconQ64.Spec.DirectGroup FalconQ64.Spec.PathDist
open scoped ENNReal

/-! ### Uniform distributions on finite types -/

section Uniform

variable {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ]
  [Nonempty γ]

theorem uniformPMF_apply (a : α) : uniformPMF α a = ((Fintype.card α : ℝ≥0∞))⁻¹ := by
  simp only [uniformPMF, PMF.ofFintype_apply]

/-- An equivalence maps the uniform distribution to the uniform distribution. -/
theorem uniformPMF_map_equiv (e : α ≃ β) : (uniformPMF α).map e = uniformPMF β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [uniformPMF_apply, Fintype.card_congr e]
  · intro a ha
    have hb : b ≠ e a := fun h => ha (by rw [h, Equiv.symm_apply_apply])
    simp [hb]

/-- The uniform distribution on a product is the product of the uniform distributions. -/
theorem uniformPMF_prod :
    uniformPMF (α × β) = (uniformPMF α).bind fun a => (uniformPMF β).map (Prod.mk a) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a, PMF.map_apply, tsum_eq_single b]
  · simp only [if_true, uniformPMF_apply, Fintype.card_prod, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  · intro b' hb'
    have : (a, b) ≠ (a, b') := fun h => hb' (Prod.mk.inj h).2.symm
    simp [this]
  · intro a' ha'
    rw [PMF.map_apply]
    have : ∀ b', (a, b) ≠ (a', b') := fun b' h => ha' (Prod.mk.inj h).1.symm
    simp [this]

theorem uniformPMF_map_fst : (uniformPMF (α × β)).map Prod.fst = uniformPMF α := by
  rw [uniformPMF_prod, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (uniformPMF α)]
  congr 1
  funext a
  rw [PMF.map_comp]
  exact PMF.map_const (uniformPMF β) a

/-- Resampling one component: if `(a, c) ↦ (g a c, r a)` is an involution, drawing `a`
uniformly and then replacing its component by a fresh uniform `c` gives the uniform distribution. -/
theorem uniformPMF_resample (g : α → γ → α) (r : α → γ) (h1 : ∀ a c, g (g a c) (r a) = a)
    (h2 : ∀ a c, r (g a c) = c) :
    ((uniformPMF α).bind fun a => (uniformPMF γ).map (g a)) = uniformPMF α := by
  let e : α × γ ≃ α × γ :=
    { toFun := fun p => (g p.1 p.2, r p.1)
      invFun := fun p => (g p.1 p.2, r p.1)
      left_inv := fun p => by simp [h1, h2]
      right_inv := fun p => by simp [h1, h2] }
  have key : ((uniformPMF α).bind fun a => (uniformPMF γ).map (g a)) =
      ((uniformPMF (α × γ)).map e).map Prod.fst := by
    rw [PMF.map_comp, uniformPMF_prod, PMF.map_bind]
    congr 1
    funext a
    rw [PMF.map_comp]
    rfl
  rw [key, uniformPMF_map_equiv, uniformPMF_map_fst]

end Uniform

theorem bind_map_comm {α β γ : Type} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a => q.map (f a)) = q.bind fun b => p.map fun a => f a b := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm _ _ _

/-! ### (a) The decoder -/

theorem leValue_inj : ∀ l l' : List ℕ, l.length = l'.length → (∀ x ∈ l, x < 256) →
    (∀ x ∈ l', x < 256) → Storage.leValue l = Storage.leValue l' → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: xs, y :: ys, hl, hx, hy, he => by
    simp only [Storage.leValue] at he
    have h1 := hx x (by simp)
    have h2 := hy y (by simp)
    have hxy : x = y := by omega
    have hv : Storage.leValue xs = Storage.leValue ys := by omega
    rw [hxy, leValue_inj xs ys (by simpa using hl) (fun z hz => hx z (by simp [hz]))
      (fun z hz => hy z (by simp [hz])) hv]

theorem le_inj (b b' : Block376) (s n : ℕ) (h : b.le s n = b'.le s n) :
    ∀ j < n, b.byte (s + j) = b'.byte (s + j) := by
  have hl := leValue_inj _ _ (by simp)
    (by intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact byte_lt b _)
    (by intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact byte_lt b' _) h
  intro j hj
  have := congrArg (fun l : List ℕ => l[j]?) hl
  simpa [hj] using this

theorem decode_injective : Function.Injective decodeBlock := by
  intro b b' hd
  have hpre : ∀ j (hj : j < 128), prefixOf b j = prefixOf b' j := fun j hj => by
    have := congrArg (fun d : Prefixes128 × Suffixes7 => ((d.1 ⟨j, hj⟩ : Fin _) : ℕ)) hd
    simpa [decodeBlock] using this
  have hsuf : ∀ i : Fin 7, b.suffixWord i = b'.suffixWord i := fun i => by
    have h1 := congrArg (fun d : Prefixes128 × Suffixes7 => ((d.2 i : Fin _) : ℕ)) hd
    simpa [decodeBlock] using h1
  have hgrp : ∀ g < 64, b.prefixGroup g = b'.prefixGroup g := fun g hg => by
    have e0 := hpre (2 * g) (by omega)
    have e1 := hpre (2 * g + 1) (by omega)
    simp only [prefixOf, show 2 * g % 2 = 0 by omega, show (2 * g + 1) % 2 = 1 by omega,
      show 2 * g / 2 = g by omega, show (2 * g + 1) / 2 = g by omega, if_true,
      show ¬ (1 = 0) by omega, if_false] at e0 e1
    rw [← Nat.div_add_mod (b.prefixGroup g) (2 ^ 20), ← Nat.div_add_mod (b'.prefixGroup g) (2 ^ 20),
      e0, e1]
  funext i
  apply Fin.ext
  have hb : ∀ c : Block376, (c i : ℕ) = c.byte i := fun c => by simp [Block376.byte, i.isLt]
  rw [hb b, hb b']
  by_cases hi : (i : ℕ) < 320
  · have hg := hgrp ((i : ℕ) / 5) (by omega)
    unfold Block376.prefixGroup at hg
    rw [show (i : ℕ) / 5 % 64 * 5 = (i : ℕ) / 5 * 5 by omega] at hg
    have := le_inj b b' _ 5 hg ((i : ℕ) % 5) (by omega)
    rwa [show (i : ℕ) / 5 * 5 + (i : ℕ) % 5 = (i : ℕ) by omega] at this
  · have hw := hsuf ⟨((i : ℕ) - 320) / 8, by omega⟩
    unfold Block376.suffixWord at hw
    have := le_inj b b' _ 8 hw (((i : ℕ) - 320) % 8) (by omega)
    rwa [show prefixBytes + 8 * (((i : ℕ) - 320) / 8) + ((i : ℕ) - 320) % 8 = (i : ℕ) by
      unfold prefixBytes; omega] at this

set_option exponentiation.threshold 4096 in
theorem card_block_eq : Fintype.card Block376 = Fintype.card (Prefixes128 × Suffixes7) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  norm_num

theorem decode_bijective : Function.Bijective decodeBlock :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨decode_injective, card_block_eq⟩

/-- **(a)** Uniform bytes give independent uniform prefixes and reserve words. -/
theorem decode_uniform : uniformBlock.map decodeBlock = uniformPMF (Prefixes128 × Suffixes7) := by
  have h : decodeBlock = Equiv.ofBijective _ decode_bijective := rfl
  rw [uniformBlock, h, uniformPMF_map_equiv]

/-! ### The block on decoded randomness -/

/-- Prefix number `j` (`0` past the end). -/
def pAt (P : Prefixes128) (j : ℕ) : ℕ := if h : j < 128 then (P ⟨j, h⟩ : ℕ) else 0

/-- The reserve word read when `k` words remain: word `7 - k` (`reserve` with `used = 7 - k`),
the all-ones word when none remains. -/
def sAt (S : Suffixes7) (k : ℕ) : ℕ := if h : k ≠ 0 then (S ⟨7 - k, by omega⟩ : ℕ) else reserveSentinel

/-- The hidden state at the end of a prefix (`blockKernel`): `7` on the empty prefix. -/
def lastK (pre : List (ℤ × ℕ)) : ℕ := (pre.getLast?.map Prod.snd).getD suffixCount

/-- The state after a run segment `r` started in state `k`. -/
def kAfter (r : List (ℤ × ℕ)) (k : ℕ) : ℕ := (r.getLast?.map Prod.snd).getD k

/-- One draw after the hidden-state prefix `pre`, with prefix value `x`, suffix value `s` and `k`
remaining suffixes: (output, remaining suffixes afterwards). -/
def stepD (deg : Degree) (π : Policy) (pre : List (ℤ × ℕ)) (x s k : ℕ) : ℤ × ℕ :=
  let h := drawParams π (pre.map Prod.fst)
  let r := oneCore deg h.2 x (scaledSquareOf h.1) (scaleOf h.1) s
  (r.1, if r.2 then k - 1 else k)

/-- `m` draws on decoded randomness `d`, starting at prefix index `j` with `k` remaining suffixes,
after the hidden-state prefix `pre`; the path of (output, remaining suffixes). -/
def run (deg : Degree) (π : Policy) : ℕ → List (ℤ × ℕ) → ℕ → ℕ → Prefixes128 × Suffixes7 →
    List (ℤ × ℕ)
  | 0, _, _, _, _ => []
  | m + 1, pre, j, k, d =>
    let e := stepD deg π pre (pAt d.1 j) (sAt d.2 k) k
    e :: run deg π m (pre ++ [e]) (j + 1) e.2 d

theorem stepD_snd_le (deg : Degree) (π : Policy) (pre : List (ℤ × ℕ)) (x s k : ℕ) :
    (stepD deg π pre x s k).2 ≤ k := by
  unfold stepD
  dsimp only
  split <;> omega

theorem lastK_append (pre : List (ℤ × ℕ)) (e : ℤ × ℕ) : lastK (pre ++ [e]) = e.2 := by
  simp [lastK]

/-- The boundary prefix does not depend on the suffix. -/
theorem oneCore_boundary (deg : Degree) (c p ss sc s s' : ℕ) :
    (oneCore deg c p ss sc s).2 = (oneCore deg c p ss sc s').2 :=
  rfl

/-- Without a boundary prefix the output does not depend on the suffix. -/
theorem oneCore_out (deg : Degree) (c p ss sc s s' : ℕ) (h : (oneCore deg c p ss sc s).2 = false) :
    (oneCore deg c p ss sc s).1 = (oneCore deg c p ss sc s').1 := by
  simp only [oneCore] at h ⊢
  simp only [h, Bool.false_and, Bool.or_false]

theorem stepD_nonboundary (deg : Degree) (π : Policy) (pre : List (ℤ × ℕ)) (x s s' k : ℕ)
    (h : (oneCore deg (drawParams π (pre.map Prod.fst)).2 x
      (scaledSquareOf (drawParams π (pre.map Prod.fst)).1)
      (scaleOf (drawParams π (pre.map Prod.fst)).1) 0).2 = false) :
    stepD deg π pre x s k = stepD deg π pre x s' k := by
  have h1 := h
  rw [oneCore_boundary _ _ _ _ _ 0 s] at h1
  have h2 := h
  rw [oneCore_boundary _ _ _ _ _ 0 s'] at h2
  unfold stepD
  dsimp only
  rw [oneCore_out _ _ _ _ _ s s' h1, h1, h2]

theorem stepD_boundary (deg : Degree) (π : Policy) (pre : List (ℤ × ℕ)) (x s k : ℕ)
    (h : (oneCore deg (drawParams π (pre.map Prod.fst)).2 x
      (scaledSquareOf (drawParams π (pre.map Prod.fst)).1)
      (scaleOf (drawParams π (pre.map Prod.fst)).1) 0).2 = true) :
    (stepD deg π pre x s k).2 = k - 1 := by
  rw [oneCore_boundary _ _ _ _ _ 0 s] at h
  unfold stepD
  dsimp only
  rw [h, if_pos rfl]

/-- `run` from `(j, k)` reads only prefixes `≥ j` and suffix words `7 - k'` with `k' ≤ k`. -/
theorem run_congr (deg : Degree) (π : Policy) : ∀ (m : ℕ) (pre : List (ℤ × ℕ)) (j k : ℕ)
    (d d' : Prefixes128 × Suffixes7),
    (∀ j', j ≤ j' → pAt d.1 j' = pAt d'.1 j') → (∀ k', k' ≤ k → sAt d.2 k' = sAt d'.2 k') →
    run deg π m pre j k d = run deg π m pre j k d'
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, pre, j, k, d, d', hp, hs => by
    simp only [run]
    rw [hp j le_rfl, hs k le_rfl]
    congr 1
    apply run_congr deg π m
    · intro j' hj'
      exact hp j' (by omega)
    · intro k' hk'
      exact hs k' (hk'.trans (stepD_snd_le _ _ _ _ _ _))

theorem pAt_update_self (P : Prefixes128) (j : ℕ) (hj : j < 128) (x : Fin (2 ^ 20)) :
    pAt (Function.update P ⟨j, hj⟩ x) j = x := by
  simp [pAt, hj]

theorem pAt_update_ne (P : Prefixes128) (j : ℕ) (hj : j < 128) (x : Fin (2 ^ 20)) (j' : ℕ)
    (hne : j' ≠ j) : pAt (Function.update P ⟨j, hj⟩ x) j' = pAt P j' := by
  unfold pAt
  split
  · rw [Function.update_of_ne]
    intro h
    exact hne (congrArg Fin.val h)
  · rfl

theorem sAt_update_self (S : Suffixes7) (k : ℕ) (hk : k ≠ 0) (y : Fin (2 ^ 64)) :
    sAt (Function.update S ⟨7 - k, by omega⟩ y) k = y := by
  simp [sAt, hk]

theorem sAt_update_lt (S : Suffixes7) (k : ℕ) (hk : k ≠ 0) (hk7 : k ≤ 7) (y : Fin (2 ^ 64))
    (k' : ℕ) (hk' : k' < k) : sAt (Function.update S ⟨7 - k, by omega⟩ y) k' = sAt S k' := by
  unfold sAt
  split
  · rw [Function.update_of_ne]
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  · rfl

theorem K_zero_eq (deg : Degree) (π : Policy) (pre : List (ℤ × ℕ)) :
    K deg (drawParams π (pre.map Prod.fst)) 0 =
      (uniformPMF (Fin (2 ^ 20))).map fun x : Fin (2 ^ 20) => stepD deg π pre x reserveSentinel 0 := by
  rw [K, if_pos rfl]
  -- `K`'s `k = 0` branch maps the uniform prefix coerced to `PMF ℕ` (monad coercion)
  change PMF.map _ ((uniformPMF (Fin (2 ^ 20))).bind fun a => PMF.pure (a : ℕ)) = _
  rw [PMF.map_bind, ← PMF.bind_pure_comp]
  congr 1
  funext x
  simp [stepD, PMF.pure_map]

theorem K_pos_eq (deg : Degree) (π : Policy) (pre : List (ℤ × ℕ)) (k : ℕ) (hk : k ≠ 0) :
    K deg (drawParams π (pre.map Prod.fst)) k =
      (uniformPMF (Fin (2 ^ 20) × Fin (2 ^ 64))).map
        fun ps : Fin (2 ^ 20) × Fin (2 ^ 64) => stepD deg π pre ps.1 ps.2 k := by
  rw [K, if_neg hk]
  rfl

theorem run_zero_dist (deg : Degree) (π : Policy) (pre : List (ℤ × ℕ)) (j k : ℕ) :
    (uniformPMF (Prefixes128 × Suffixes7)).map (run deg π 0 pre j k) = seqDist (blockKernel deg π) 0 pre := by
  simp only [run, seqDist]
  exact PMF.map_const _ []

/-- **The block distribution on decoded randomness** (reveal in order of use). -/
theorem run_dist (deg : Degree) (π : Policy) : ∀ (m : ℕ) (pre : List (ℤ × ℕ)) (j k : ℕ), j + m ≤ 128 → k ≤ 7 →
    lastK pre = k →
    (uniformPMF (Prefixes128 × Suffixes7)).map (run deg π m pre j k) = seqDist (blockKernel deg π) m pre
  | 0, pre, j, k, _, _, _ => run_zero_dist deg π pre j k
  | m + 1, pre, j, k, hj, hk, hpre => by
    have hj' : j < 128 := by omega
    have IH : ∀ e : ℤ × ℕ, e.2 ≤ k →
        (uniformPMF (Prefixes128 × Suffixes7)).map (run deg π m (pre ++ [e]) (j + 1) e.2) =
          seqDist (blockKernel deg π) m (pre ++ [e]) :=
      fun e he => run_dist deg π m (pre ++ [e]) (j + 1) e.2 (by omega) (by omega) (lastK_append pre e)
    -- resample and reveal the prefix `j`
    have hres := uniformPMF_resample (α := Prefixes128 × Suffixes7) (γ := Fin (2 ^ 20))
      (fun d x => (Function.update d.1 ⟨j, hj'⟩ x, d.2)) (fun d => d.1 ⟨j, hj'⟩)
      (by intro a c; simp) (by intro a c; simp)
    have hL : (uniformPMF (Prefixes128 × Suffixes7)).map (run deg π (m + 1) pre j k) =
        (uniformPMF (Fin (2 ^ 20))).bind fun x =>
          (uniformPMF (Prefixes128 × Suffixes7)).map fun d =>
            stepD deg π pre x (sAt d.2 k) k ::
              run deg π m (pre ++ [stepD deg π pre x (sAt d.2 k) k]) (j + 1)
                (stepD deg π pre x (sAt d.2 k) k).2 d := by
      conv_lhs => rw [← hres]
      rw [PMF.map_bind]
      simp only [PMF.map_comp]
      rw [bind_map_comm]
      congr 1
      funext x
      congr 1
      funext d
      simp only [Function.comp_def, run]
      rw [pAt_update_self]
      congr 1
      apply run_congr
      · intro j' hj''
        exact pAt_update_ne _ _ _ _ _ (by omega)
      · intro k' _
        rfl
    rw [hL]
    show _ = (blockKernel deg π pre).bind fun e => (seqDist (blockKernel deg π) m (pre ++ [e])).map (List.cons e)
    have hbk : blockKernel deg π pre = K deg (drawParams π (pre.map Prod.fst)) k := by
      rw [← hpre]; rfl
    rw [hbk]
    by_cases hk0 : k = 0
    · subst hk0
      rw [K_zero_eq, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      simp only [Function.comp_def]
      rw [← IH _ (stepD_snd_le _ _ _ _ _ _), PMF.map_comp]
      rfl
    · rw [K_pos_eq deg π pre k hk0, PMF.bind_map,
        uniformPMF_prod (α := Fin (2 ^ 20)) (β := Fin (2 ^ 64)), PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      rw [PMF.bind_map]
      simp only [Function.comp_def]
      have hIH : ∀ y : Fin (2 ^ 64),
          (seqDist (blockKernel deg π) m (pre ++ [stepD deg π pre x y k])).map
              (List.cons (stepD deg π pre x y k)) =
            (uniformPMF (Prefixes128 × Suffixes7)).map fun d =>
              stepD deg π pre x y k :: run deg π m (pre ++ [stepD deg π pre x y k]) (j + 1)
                (stepD deg π pre x y k).2 d := by
        intro y
        rw [← IH _ (stepD_snd_le _ _ _ _ _ _), PMF.map_comp]
        rfl
      simp only [hIH]
      cases hboundary : (oneCore deg (drawParams π (pre.map Prod.fst)).2 x
          (scaledSquareOf (drawParams π (pre.map Prod.fst)).1)
          (scaleOf (drawParams π (pre.map Prod.fst)).1) 0).2 with
      | false =>
        -- no tie: the suffix stays unrevealed
        have hs : ∀ s, stepD deg π pre x s k = stepD deg π pre x 0 k :=
          fun s => stepD_nonboundary deg π pre x s 0 k hboundary
        simp only [hs]
        rw [PMF.bind_const]
      | true =>
        -- boundary prefix: resample and reveal the suffix word `7 - k`
        have hk7 : 7 - k < 7 := by omega
        have hres2 := uniformPMF_resample (α := Prefixes128 × Suffixes7) (γ := Fin (2 ^ 64))
          (fun d y => (d.1, Function.update d.2 ⟨7 - k, hk7⟩ y)) (fun d => d.2 ⟨7 - k, hk7⟩)
          (by intro a c; simp) (by intro a c; simp)
        have hs2 : ∀ s, (stepD deg π pre x s k).2 = k - 1 := fun s => stepD_boundary deg π pre x s k hboundary
        conv_lhs => rw [← hres2]
        rw [PMF.map_bind]
        simp only [PMF.map_comp]
        rw [bind_map_comm]
        congr 1
        funext y
        congr 1
        funext d
        simp only [Function.comp_def]
        rw [sAt_update_self _ _ hk0]
        congr 1
        rw [hs2]
        apply run_congr
        · intro j' _
          rfl
        · intro k' hk'
          exact sAt_update_lt _ _ hk0 hk _ _ (by omega)

/-! ### `run` is the forward pair loop `runSteps` -/

theorem kAfter_cons (e : ℤ × ℕ) (r : List (ℤ × ℕ)) (k : ℕ) : kAfter (e :: r) k = kAfter r e.2 := by
  cases r with
  | nil => simp [kAfter]
  | cons a r =>
    unfold kAfter
    rw [List.getLast?_eq_getLast (List.cons_ne_nil e (a :: r)),
      List.getLast?_eq_getLast (List.cons_ne_nil a r), List.getLast_cons (List.cons_ne_nil a r)]
    rfl

theorem run_add (deg : Degree) (π : Policy) : ∀ (a b : ℕ) (pre : List (ℤ × ℕ)) (j k : ℕ)
    (d : Prefixes128 × Suffixes7),
    run deg π (a + b) pre j k d = run deg π a pre j k d ++
      run deg π b (pre ++ run deg π a pre j k d) (j + a) (kAfter (run deg π a pre j k d) k) d
  | 0, b, pre, j, k, d => by simp [run, kAfter]
  | a + 1, b, pre, j, k, d => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [run]
    rw [run_add deg π a b, kAfter_cons]
    simp only [List.cons_append, List.append_assoc, List.singleton_append]
    congr 3
    omega

theorem pAt_decode (b : Block376) (j : ℕ) (hj : j < 128) : pAt (decodeBlock b).1 j = prefixOf b j := by
  simp [pAt, hj, decodeBlock]

theorem sAt_decode (b : Block376) (u : ℕ) : sAt (decodeBlock b).2 (remaining u) = reserve b u := by
  unfold sAt remaining reserve suffixCount
  by_cases hu : u < 7
  · rw [dif_pos (by omega), if_pos hu]
    have : 7 - (7 - min u 7) = u := by omega
    simp only [decodeBlock, this]
  · rw [dif_neg (by omega), if_neg hu]

theorem remaining_step (u : ℕ) (t : Bool) :
    remaining (u + if t then 1 else 0) = if t then remaining u - 1 else remaining u := by
  unfold remaining suffixCount
  cases t <;> simp <;> omega

/-- One draw of `run` on decoded randomness is `DirectGroup.one` on the block. -/
theorem stepD_one (deg : Degree) (π : Policy) (pre : List (ℤ × ℕ)) (b : Block376) (w c x used : ℕ)
    (hp : drawParams π (pre.map Prod.fst) = (w, c)) :
    stepD deg π pre x (sAt (decodeBlock b).2 (remaining used)) (remaining used) =
      ((one deg c x (scaledSquareOf w) (scaleOf w) b used).1,
        remaining (one deg c x (scaledSquareOf w) (scaleOf w) b used).2) := by
  unfold stepD one
  rw [hp, sAt_decode, remaining_step]

theorem drawParams_even (π : Policy) (prev : List ℤ) (t : ℕ) (hl : prev.length = 2 * t) :
    drawParams π prev = ((π prev).isigma, (π prev).c0) := by
  unfold drawParams
  rw [hl, show 2 * t % 2 = 0 by omega, Nat.sub_zero, ← hl, List.take_length]
  simp

theorem drawParams_odd (π : Policy) (prev : List ℤ) (z : ℤ) (t : ℕ) (hl : prev.length = 2 * t) :
    drawParams π (prev ++ [z]) = ((π prev).isigma, (π prev).c1) := by
  unfold drawParams
  have hl' : (prev ++ [z]).length = 2 * t + 1 := by simp [hl]
  rw [hl', show (2 * t + 1) % 2 = 1 by omega, show 2 * t + 1 - 1 = prev.length by omega,
    List.take_left]
  simp

theorem runSteps_eq (deg : Degree) (π : Policy) (b : Block376) : ∀ t, t ≤ 64 →
    (runSteps deg π b t).1 = (run deg π (2 * t) [] 0 7 (decodeBlock b)).map Prod.fst ∧
      remaining (runSteps deg π b t).2 = kAfter (run deg π (2 * t) [] 0 7 (decodeBlock b)) 7
  | 0, _ => by simp [runSteps, run, kAfter, remaining, suffixCount]
  | t + 1, ht => by
    obtain ⟨h1, h2⟩ := runSteps_eq deg π b t (by omega)
    have hlen : (runSteps deg π b t).1.length = 2 * t := runSteps_length deg π b t
    rw [show 2 * (t + 1) = 2 * t + 2 by ring, run_add]
    generalize hr : run deg π (2 * t) [] 0 7 (decodeBlock b) = r at h1 h2
    generalize hs : runSteps deg π b t = s at h1 h2 hlen
    have hrs : runSteps deg π b (t + 1) =
        (s.1 ++ [(pair deg (π s.1).isigma (π s.1).c0 (π s.1).c1 t b s.2).1.1,
          (pair deg (π s.1).isigma (π s.1).c0 (π s.1).c1 t b s.2).1.2],
          (pair deg (π s.1).isigma (π s.1).c0 (π s.1).c1 t b s.2).2) := by
      rw [runSteps, hs]
    rw [hrs]
    simp only [run, List.nil_append, zero_add]
    rw [← h2]
    have hp0 : drawParams π (r.map Prod.fst) = ((π s.1).isigma, (π s.1).c0) := by
      rw [← h1]; exact drawParams_even π s.1 t hlen
    have hx0 : pAt (decodeBlock b).1 (2 * t) = prefixOf b (2 * (t % 64)) := by
      rw [pAt_decode _ _ (by omega), Nat.mod_eq_of_lt (show t < 64 by omega)]
    rw [hx0, stepD_one deg π r b _ _ _ _ hp0]
    have hp1 : drawParams π ((r ++ [((one deg (π s.1).c0 (prefixOf b (2 * (t % 64)))
        (scaledSquareOf (π s.1).isigma) (scaleOf (π s.1).isigma) b s.2).1,
        remaining (one deg (π s.1).c0 (prefixOf b (2 * (t % 64)))
        (scaledSquareOf (π s.1).isigma) (scaleOf (π s.1).isigma) b s.2).2)]).map Prod.fst) =
        ((π s.1).isigma, (π s.1).c1) := by
      rw [List.map_append, ← h1]; exact drawParams_odd π s.1 _ t hlen
    have hx1 : pAt (decodeBlock b).1 (2 * t + 1) = prefixOf b (2 * (t % 64) + 1) := by
      rw [pAt_decode _ _ (by omega), Nat.mod_eq_of_lt (show t < 64 by omega)]
    rw [hx1, stepD_one deg π _ b _ _ _ _ hp1]
    refine ⟨?_, ?_⟩
    · simp [pair, h1]
    · simp [kAfter, pair]

theorem runBlock_eq (deg : Degree) (π : Policy) (b : Block376) :
    runBlock deg π b = (run deg π 128 [] 0 7 (decodeBlock b)).map Prod.fst :=
  (runSteps_eq deg π b 64 le_rfl).1

/-- **(b) `uniform_block_dist`** (statement of `Spec/DirectModel.lean`): for every in-block
policy, a uniform 376-byte block pushed through `runBlock deg π` has the distribution `blockDist π`. -/
theorem uniform_block_dist_holds : DirectSigner.uniform_block_dist := by
  intro deg π
  have hf : runBlock deg π = List.map Prod.fst ∘ run deg π 128 [] 0 7 ∘ decodeBlock :=
    funext fun b => runBlock_eq deg π b
  rw [hf, ← PMF.map_comp, ← PMF.map_comp, decode_uniform,
    run_dist deg π 128 [] 0 7 (by norm_num) (by norm_num) rfl]
  rfl

end FalconQ64.Math.DirectBlockDist
