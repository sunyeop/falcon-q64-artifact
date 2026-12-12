/-
Facts about the traversal Spec (`Spec/Walk.lean`) and the
machine words (`Spec/Fixed.lean`).

Paper:
* signing.tex §"Computing the Gaussian centers from earlier samples": leaf return `I + x`, residual `C/H − x`
  (`leaf_integer_residual_identity`, `leaf_return_shift_fx`, `leaf_return_shift_exact`); "Because
  the traversal subtracts on leaving a child the same rounded correction that it added on entry,
  the direct contribution of that correction to the error returned to the parent cancels"
  (`walk_return_cancellation`).
* online.tex eq. `eq:on-return` (a subtree in exact arithmetic with stored multipliers returns
  `t + F_v(b_v − z_v)`, `F_v` the merge tree; holds for any multipliers): `walk_return_cancellation`
  with `fourierReturn`, using `exMerge_exSplit` (merging inverts splitting).
* center_error.tex §"Ideal and fixed-point centers for the same history": the centers on a fixed prefix (`walk_center_prefix`:
  `c_i` depends on `z_{<i}` only), the sampled traversal equals the fixed-history traversal on its
  own output (`virtual_walk_recurrence`); online.tex "Coordinates": leaf coordinates and slots
  (`walk_visit_coords`, `stepCoord_perm`); "conversion cannot produce a tie" (`qGrid_close`).
* online.tex §"Word ranges along the signing traversal": "Up to a first overflow the machine and virtual arithmetic agree"
  (`fixed_walk_eq_virtual`, `fixed_drive_eq_virtual`, word lemmas `unpack_pack`, `word_of_inWord`,
  `fixed_mul_eq`, `fixed_mulUfrac_eq`, `residueQ64_eq_qGrid`, `leaf_machine_output`).
* the key instance of the ideal tree: `idealTreeOf` (`idealLevel` of `slotDiag`,
  `slotMult` of the cross polynomial), `theta_eq` (Spec.Walk.theta = `Math.Spectrum.theta`).
Rust: signing/mod.rs (`walk`, `leaf_value`, `adjust_branch`, `sample_pair`), signing/fixed.rs,
signing/center.rs.
-/
import FalconQ64.Spec.Walk
import FalconQ64.Spec.Fixed
import FalconQ64.Math.Spectrum
import FalconQ64.Math.StreamDist
import FalconQ64.Math.DiscreteGaussian

namespace FalconQ64.Math.Walk

open FalconQ64.Spec FalconQ64.Spec.Walk

/-! ### The ideal tree of a key -/

/-- The ideal tree of the key `(f, g, F, G)`: `level = idealLevel (slotDiag f g) (n/2)`,
`root = slotMult f g (crossPoly f g F G)` (`b_j/a_j`). Its walk gives `c⁰`. -/
noncomputable def idealTreeOf {n : ℕ} (f g F G : KeyDomain.Poly n) : IdealTree where
  level := FalconQ64.Math.idealLevel (Math.Spectrum.slotDiag f g) (n / 2)
  root := Math.Spectrum.slotMult f g (KeyDomain.crossPoly f g F G)

/-- The angle of `Spec.Walk` is that of `Math.Spectrum`. -/
theorem theta_eq (i : ℕ) : Walk.theta i = Math.Spectrum.theta i := by
  rfl

/-! ### Leaf identities -/

/-- online.tex: the conversion of `d/q` to the grid is the nearest grid point, at distance at most
`6144/12289 < 1/2` grid units (no tie, `q` odd). -/
theorem qGrid_close (d : ℤ) : |(qGrid d : ℝ) - (d : ℝ) * 2 ^ 64 / 12289| ≤ 6144 / 12289 := by
  unfold qGrid
  have h := Int.ediv_mul_add_emod (d * 2 ^ 64 + 6144) 12289
  have h0 := Int.emod_nonneg (d * 2 ^ 64 + 6144) (by norm_num : (12289 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos (d * 2 ^ 64 + 6144) (by norm_num : (0 : ℤ) < 12289)
  set q := (d * 2 ^ 64 + 6144) / 12289
  set r := (d * 2 ^ 64 + 6144) % 12289
  have hr : (d : ℝ) * 2 ^ 64 = 12289 * (q : ℝ) + (r : ℝ) - 6144 := by
    have := congrArg (fun v : ℤ => (v : ℝ)) h; push_cast at this; linarith
  have h0' : (0 : ℝ) ≤ r := by exact_mod_cast h0
  have h1' : (r : ℝ) ≤ 12288 := by exact_mod_cast (by omega : r ≤ 12288)
  rw [hr, abs_le]; constructor <;> [skip; skip] <;> (field_simp; linarith)

/-! ### Return cancellation (eq. `eq:on-return`) -/

/-- Exact merging inverts exact splitting (`|ζ| = 1`). -/
theorem exMerge_exSplit (m : ℕ) (hm : 4 ≤ m) (hm4 : m % 4 = 0) (t : WalkPoly ℝ) :
    ∀ i < m, exMerge m (exSplit m t).1 (exSplit m t).2 i = t i := by
  intro i hi
  unfold exMerge exSplit exMergeSlot exSplitSlot
  simp only
  by_cases h1 : i < m / 2
  · set k := i / 2 with hk
    have hk1 : k < m / 4 := by omega
    have hk2 : ¬ (m / 4 + k < m / 4) := by omega
    have hk3 : m / 4 + k - m / 4 = k := by omega
    simp only [h1, hk1, hk2, hk3, if_true, if_false, ← hk]
    have hcs := Real.sin_sq_add_cos_sq (theta (m / 4 + k))
    by_cases h2 : i % 2 = 0
    · simp only [h2, if_true]
      have e : 2 * k = i := by omega
      rw [e]
      linear_combination ((t i - t (i + 1)) / 2) * hcs
    · simp only [h2, if_false]
      have e : 2 * k + 1 = i := by omega
      rw [e]
      have e2 : 2 * k = i - 1 := by omega
      rw [e2]
      linear_combination (-(t (i - 1) - t i) / 2) * hcs
  · set k := (i - m / 2) / 2 with hk
    have hk1 : k < m / 4 := by omega
    have hk2 : ¬ (m / 4 + k < m / 4) := by omega
    have hk3 : m / 4 + k - m / 4 = k := by omega
    simp only [h1, hk1, hk2, hk3, if_true, if_false, ← hk]
    have hcs := Real.sin_sq_add_cos_sq (theta (m / 4 + k))
    by_cases h2 : (i - m / 2) % 2 = 0
    · simp only [h2, if_true]
      have e : m / 2 + 2 * k = i := by omega
      rw [e]
      linear_combination ((t i - t (i + 1)) / 2) * hcs
    · simp only [h2, if_false]
      have e : m / 2 + 2 * k + 1 = i := by omega
      rw [e]
      have e2 : m / 2 + 2 * k = i - 1 := by omega
      rw [e2]
      linear_combination (-(t (i - 1) - t i) / 2) * hcs

theorem exMerge_add (m : ℕ) (f0 f1 g0 g1 : WalkPoly ℝ) (i : ℕ) :
    exMerge m (fun j => f0 j + g0 j) (fun j => f1 j + g1 j) i = exMerge m f0 f1 i + exMerge m g0 g1 i := by
  unfold exMerge exMergeSlot
  simp only
  split_ifs <;> ring

theorem exMerge_congr (m : ℕ) (hm4 : m % 4 = 0) (f0 f1 g0 g1 : WalkPoly ℝ)
    (h : ∀ j < m / 2, f0 j = g0 j ∧ f1 j = g1 j) : ∀ i < m, exMerge m f0 f1 i = exMerge m g0 g1 i := by
  intro i hi
  unfold exMerge exMergeSlot
  simp only
  split_ifs with h1 h2 h3
  all_goals first
    | (have a := h (i / 2) (by omega); have b := h (m / 4 + i / 2) (by omega)
       simp only [a.1, a.2, b.1, b.2])
    | (have a := h ((i - m / 2) / 2) (by omega); have b := h (m / 4 + (i - m / 2) / 2) (by omega)
       simp only [a.1, a.2, b.1, b.2])

/-- The Fourier isometry `F_v(b_v − z_v)` of a subtree: the exact merge tree of the leaf values
`d/q − z` (leaf at position `p`: coordinates `leafCoord n p`, `+ n/2`, local steps
`2(n/2 − 1 − p)`, `+1`). -/
noncomputable def fourierReturn (n : ℕ) (res : ℕ → ℤ) (z : History) : ℕ → ℕ → WalkPoly ℝ
  | 0, p => fun i =>
    let j := leafCoord n p
    let s := 2 * (n / 2 - 1 - p)
    if i = 0 then (res j : ℝ) / 12289 - (z s : ℝ) else (res (j + n / 2) : ℝ) / 12289 - (z (s + 1) : ℝ)
  | k + 1, p => exMerge (2 ^ (k + 2)) (fourierReturn n res z k (2 * p)) (fourierReturn n res z k (2 * p + 1))

/-- online.tex eq. `eq:on-return`: in exact arithmetic, for ANY node and root multipliers, a subtree
with input `t` returns `t + F_v(b_v − z_v)`. The correction added to the even child's input is
removed from its return, so the multipliers do not enter the return. -/
theorem walk_return_cancellation (cor : ℕ → ℕ → ℕ → WalkPoly ℝ → WalkPoly ℝ) (rm : WalkPoly ℝ → WalkPoly ℝ)
    (n : ℕ) (tree : Bool) (res : ℕ → ℤ) (z : History) (k d p : ℕ) (t : WalkPoly ℝ) :
    ∀ i < 2 ^ (k + 1),
      (walkTree (exactArith cor rm) n tree res z k d p t).ret i = t i + fourierReturn n res z k p i := by
  induction k generalizing d p t with
  | zero =>
    intro i hi
    norm_num at hi
    interval_cases i <;> simp [walkTree, exactArith, fourierReturn] <;> ring
  | succ k ih =>
    intro i hi
    have hm : 2 ^ (k + 1 + 1) / 2 = 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hm4 : 2 ^ (k + 1 + 1) % 4 = 0 := by
      rw [show 2 ^ (k + 1 + 1) = 4 * 2 ^ k by ring]; simp
    have hm4' : 4 ≤ 2 ^ (k + 1 + 1) := by
      rw [show 2 ^ (k + 1 + 1) = 4 * 2 ^ k by ring]; have := Nat.one_le_two_pow (n := k); omega
    simp only [walkTree]
    show exMerge _ _ _ i = _
    rw [exMerge_congr _ hm4 _ _ (fun j => (exSplit (2 ^ (k + 1 + 1)) t).1 j + fourierReturn n res z k (2 * p) j)
      (fun j => (exSplit (2 ^ (k + 1 + 1)) t).2 j + fourierReturn n res z k (2 * p + 1) j) ?_ i hi]
    · rw [exMerge_add, exMerge_exSplit _ hm4' hm4 t i hi]
      rfl
    · intro j hj
      rw [hm] at hj
      constructor
      · rw [ih (d + 1) (2 * p) _ j hj]
        simp only [exactArith]
        cases tree <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ring
      · exact ih (d + 1) (2 * p + 1) _ j hj

/-! ### Common histories: structure of the traversal -/

theorem mw_pow_half (k : ℕ) : 2 ^ (k + 2) / 2 = 2 ^ (k + 1) := by
  rw [pow_succ]; omega

/-- Visits and history of a successful driven subtree. -/
theorem driveTree_len {α σ : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (draw : σ → ℕ → α → Draw σ) (k d p : ℕ) (t : WalkPoly α) (s s' : σ) (out : SubOut α)
    (zs : List ℤ) (h : driveTree A n tree res draw k d p t s = .ok out zs s') :
    zs.length = 2 ^ (k + 1) ∧ out.visits.length = 2 ^ (k + 1) := by
  induction k generalizing d p t s s' out zs with
  | zero =>
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    split at h <;> try (simp at h; done)
    cases h
    simp
  | succ k ih =>
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    rename_i R zR s1 hR
    split at h <;> try (simp at h; done)
    rename_i L zL s2 hL
    cases h
    obtain ⟨a1, a2⟩ := ih _ _ _ _ _ _ _ hR
    obtain ⟨b1, b2⟩ := ih _ _ _ _ _ _ _ hL
    have e : 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 1 + 1) := by rw [pow_succ 2 (k + 1)]; ring
    simp only [List.length_append, a1, a2, b1, b2, e, and_self]

/-- The subtree recurrence: the driven subtree equals the fixed-history subtree on any history that
holds its drawn integers at the subtree's steps. -/
theorem driveTree_eq_walkTree {α σ : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (draw : σ → ℕ → α → Draw σ) (k d p : ℕ) (t : WalkPoly α) (s s' : σ) (out : SubOut α)
    (zs : List ℤ) (h : driveTree A n tree res draw k d p t s = .ok out zs s')
    (z : History) (hp : (p + 1) * 2 ^ k ≤ n / 2)
    (hz : ∀ j < 2 ^ (k + 1), z (2 * (n / 2 - (p + 1) * 2 ^ k) + j) = zs.getD j 0) :
    walkTree A n tree res z k d p t = out := by
  induction k generalizing d p t s s' out zs with
  | zero =>
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    rename_i z0 s1 h0
    split at h <;> try (simp at h; done)
    rename_i z1 s2 h1
    cases h
    have e0 := hz 0 (by norm_num)
    have e1 := hz 1 (by norm_num)
    simp only [pow_zero, mul_one, add_zero, List.getD_cons_zero] at e0
    simp only [pow_zero, mul_one, List.getD_cons_succ, List.getD_cons_zero] at e1
    simp only [walkTree]
    have es : 2 * (n / 2 - 1 - p) = 2 * (n / 2 - (p + 1)) := by omega
    rw [es, e0, e1]
  | succ k ih =>
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    rename_i R zR s1 hR
    split at h <;> try (simp at h; done)
    rename_i L zL s2 hL
    cases h
    obtain ⟨hzR, -⟩ := driveTree_len A n tree res draw _ _ _ _ _ _ _ _ hR
    have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have hpk : (2 * p + 1 + 1) * 2 ^ k ≤ n / 2 := by
      have : (2 * p + 1 + 1) * 2 ^ k = (p + 1) * 2 ^ (k + 1) := by ring
      omega
    have hpk' : (2 * p + 1) * 2 ^ k ≤ n / 2 := le_trans (Nat.mul_le_mul_right _ (by omega)) hpk
    have eR := ih _ _ _ _ _ _ _ hR hpk (fun j hj => by
      have := hz j (by omega)
      rw [List.getD_append _ _ _ _ (by omega)] at this
      have e : 2 * (n / 2 - (2 * p + 1 + 1) * 2 ^ k) = 2 * (n / 2 - (p + 1) * 2 ^ (k + 1)) := by
        congr 1; congr 1; ring
      rw [e]; exact this)
    have eL := ih _ _ _ _ _ _ _ hL hpk' (fun j hj => by
      have := hz (2 ^ (k + 1) + j) (by omega)
      rw [List.getD_append_right _ _ _ _ (by omega)] at this
      rw [show 2 ^ (k + 1) + j - zR.length = j by omega] at this
      have e : 2 * (n / 2 - (2 * p + 1) * 2 ^ k) + j =
          2 * (n / 2 - (p + 1) * 2 ^ (k + 1)) + (2 ^ (k + 1) + j) := by
        have : (p + 1) * 2 ^ (k + 1) = (2 * p + 1) * 2 ^ k + 2 ^ k := by ring
        rw [this, pow_succ]; omega
      rw [e]; exact this)
    simp only [walkTree, eR, eL]

/-- The sampled traversal is the fixed-history traversal on its own output: if the oracle-driven
traversal succeeds with the integers `zs` (traversal order), then `zs` has `2n` entries and
`walk` on the history `zs` produces the same visits, centers, returns and range values.
Hence `c_i` is the recurrence of the tree applied to `z_{<i}` (center_error.tex: both samplers are
compared on the same integer prefix). -/
theorem virtual_walk_recurrence {α σ : Type} (A : Arith α) (L n : ℕ) (hn : n = 2 ^ (L + 1))
    (tg : Target) (draw : σ → ℕ → α → Draw σ) (s s' : σ) (out : WalkOut α) (zs : List ℤ)
    (h : drive A n tg draw s = .ok out zs s') :
    zs.length = 2 * n ∧ walk A n tg (fun i => zs.getD i 0) = out := by
  have hL : leafLevel n = L := by
    unfold leafLevel; rw [hn, Nat.log2_two_pow]; omega
  have hN : n / 2 = 2 ^ L := by rw [hn, pow_succ]; omega
  unfold drive at h
  split at h <;> try (simp at h; done)
  rename_i R zR s1 hR
  dsimp only at h
  split at h <;> try (simp at h; done)
  rename_i Lt zL s2 hLt
  cases h
  rw [hL] at hR hLt
  obtain ⟨a1, -⟩ := driveTree_len A n true tg.a1 draw _ _ _ _ _ _ _ _ hR
  obtain ⟨b1, -⟩ := driveTree_len A n false tg.a0 draw _ _ _ _ _ _ _ _ hLt
  have hzn : zR.length = n := by rw [a1, hn]
  refine ⟨by rw [List.length_append, hzn, b1, ← hn]; ring, ?_⟩
  unfold walk
  rw [hL]
  have eR := driveTree_eq_walkTree A n true tg.a1 draw L 0 0 _ _ _ _ _ hR (fun i => (zR ++ zL).getD i 0)
    (by rw [hN]; simp) (fun j hj => by
      simp only [hN, zero_add, one_mul, Nat.sub_self, mul_zero, zero_add]
      exact List.getD_append _ _ _ _ (by omega))
  have eL := driveTree_eq_walkTree A n false tg.a0 draw L 0 0 _ _ _ _ _ hLt
    (fun s => (zR ++ zL).getD (n + s) 0)
    (by rw [hN]; simp) (fun j hj => by
      simp only [hN, zero_add, one_mul, Nat.sub_self, mul_zero, zero_add]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      congr 1; omega)
  simp only [eR, eL]

theorem walkTree_len {α : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ) (z : History)
    (k d p : ℕ) (t : WalkPoly α) : (walkTree A n tree res z k d p t).visits.length = 2 ^ (k + 1) := by
  induction k generalizing d p t with
  | zero => simp [walkTree]
  | succ k ih =>
    simp only [walkTree, List.length_append, ih]
    rw [pow_succ 2 (k + 1)]; ring

/-- A subtree depends on the history only at its own steps. -/
theorem walkTree_congr_z {α : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (z z' : History) (k d p : ℕ) (t : WalkPoly α) (hp : (p + 1) * 2 ^ k ≤ n / 2)
    (hz : ∀ j < 2 ^ (k + 1), z (2 * (n / 2 - (p + 1) * 2 ^ k) + j) = z' (2 * (n / 2 - (p + 1) * 2 ^ k) + j)) :
    walkTree A n tree res z k d p t = walkTree A n tree res z' k d p t := by
  induction k generalizing d p t with
  | zero =>
    have e0 := hz 0 (by norm_num)
    have e1 := hz 1 (by norm_num)
    simp only [pow_zero, mul_one, add_zero] at e0 e1
    have es : 2 * (n / 2 - 1 - p) = 2 * (n / 2 - (p + 1)) := by omega
    simp only [walkTree, es, e0, e1]
  | succ k ih =>
    have hpk : (2 * p + 1 + 1) * 2 ^ k ≤ n / 2 := by
      have : (2 * p + 1 + 1) * 2 ^ k = (p + 1) * 2 ^ (k + 1) := by ring
      omega
    have hpk' : (2 * p + 1) * 2 ^ k ≤ n / 2 := le_trans (Nat.mul_le_mul_right _ (by omega)) hpk
    have eb : 2 * (n / 2 - (2 * p + 1 + 1) * 2 ^ k) = 2 * (n / 2 - (p + 1) * 2 ^ (k + 1)) := by
      congr 2; ring
    have eb' : ∀ j, 2 * (n / 2 - (2 * p + 1) * 2 ^ k) + j =
        2 * (n / 2 - (p + 1) * 2 ^ (k + 1)) + (2 ^ (k + 1) + j) := by
      intro j
      have : (p + 1) * 2 ^ (k + 1) = (2 * p + 1) * 2 ^ k + 2 ^ k := by ring
      rw [this, pow_succ]; omega
    have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have eR : ∀ t', walkTree A n tree res z k (d + 1) (2 * p + 1) t' =
        walkTree A n tree res z' k (d + 1) (2 * p + 1) t' := fun t' =>
      ih _ _ _ hpk (fun j hj => by rw [eb]; exact hz j (by omega))
    have eL : ∀ t', walkTree A n tree res z k (d + 1) (2 * p) t' =
        walkTree A n tree res z' k (d + 1) (2 * p) t' := fun t' =>
      ih _ _ _ hpk' (fun j hj => by rw [eb' j]; exact hz _ (by omega))
    simp only [walkTree, eR, eL]

/-- Visit `j` of a subtree depends on the history only before it. -/
theorem walkTree_visit_prefix {α : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (z z' : History) (k d p : ℕ) (t : WalkPoly α) (hp : (p + 1) * 2 ^ k ≤ n / 2) (dv : Visit α)
    (j : ℕ) (hj : j < 2 ^ (k + 1))
    (hz : ∀ j' < j, z (2 * (n / 2 - (p + 1) * 2 ^ k) + j') = z' (2 * (n / 2 - (p + 1) * 2 ^ k) + j')) :
    (walkTree A n tree res z k d p t).visits.getD j dv = (walkTree A n tree res z' k d p t).visits.getD j dv := by
  induction k generalizing d p t j with
  | zero => simp [walkTree]
  | succ k ih =>
    have hpk : (2 * p + 1 + 1) * 2 ^ k ≤ n / 2 := by
      have : (2 * p + 1 + 1) * 2 ^ k = (p + 1) * 2 ^ (k + 1) := by ring
      omega
    have hpk' : (2 * p + 1) * 2 ^ k ≤ n / 2 := le_trans (Nat.mul_le_mul_right _ (by omega)) hpk
    have eb : 2 * (n / 2 - (2 * p + 1 + 1) * 2 ^ k) = 2 * (n / 2 - (p + 1) * 2 ^ (k + 1)) := by
      congr 2; ring
    have eb' : ∀ j, 2 * (n / 2 - (2 * p + 1) * 2 ^ k) + j =
        2 * (n / 2 - (p + 1) * 2 ^ (k + 1)) + (2 ^ (k + 1) + j) := by
      intro j
      have : (p + 1) * 2 ^ (k + 1) = (2 * p + 1) * 2 ^ k + 2 ^ k := by ring
      rw [this, pow_succ]; omega
    have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    simp only [walkTree]
    by_cases hjk : j < 2 ^ (k + 1)
    · rw [List.getD_append _ _ _ _ (by rw [walkTree_len]; exact hjk),
        List.getD_append _ _ _ _ (by rw [walkTree_len]; exact hjk)]
      exact ih _ _ _ hpk j hjk (fun j' hj' => by rw [eb]; exact hz j' hj')
    · have eR : walkTree A n tree res z k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2 =
          walkTree A n tree res z' k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2 :=
        walkTree_congr_z A n tree res z z' k _ _ _ hpk (fun j' hj' => by rw [eb]; exact hz j' (by omega))
      rw [List.getD_append_right _ _ _ _ (by rw [walkTree_len]; omega),
        List.getD_append_right _ _ _ _ (by rw [walkTree_len]; omega)]
      rw [eR, walkTree_len]
      exact ih _ _ _ hpk' _ (by omega) (fun j' hj' => by rw [eb' j']; exact hz _ (by omega))

/-- Coordinates and slots of the visits of a subtree. -/
theorem walkTree_visit_coord {α : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (z : History) (k d p : ℕ) (t : WalkPoly α) (dv : Visit α) (j : ℕ) (hj : j < 2 ^ (k + 1)) :
    ((walkTree A n tree res z k d p t).visits.getD j dv).coord =
        leafCoord n ((p + 1) * 2 ^ k - 1 - j / 2) + (j % 2) * (n / 2) ∧
      ((walkTree A n tree res z k d p t).visits.getD j dv).slot =
        (if tree then n / 2 + ((p + 1) * 2 ^ k - 1 - j / 2) else (p + 1) * 2 ^ k - 1 - j / 2) := by
  induction k generalizing d p t j with
  | zero =>
    simp only [walkTree, pow_zero, mul_one, add_tsub_cancel_right]
    interval_cases j <;> simp
  | succ k ih =>
    have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    simp only [walkTree]
    by_cases hjk : j < 2 ^ (k + 1)
    · rw [List.getD_append _ _ _ _ (by rw [walkTree_len]; exact hjk)]
      have e : (2 * p + 1 + 1) * 2 ^ k - 1 - j / 2 = (p + 1) * 2 ^ (k + 1) - 1 - j / 2 := by
        congr 2; ring
      rw [← e]; exact ih _ _ _ j hjk
    · rw [List.getD_append_right _ _ _ _ (by rw [walkTree_len]; omega), walkTree_len]
      have e : (2 * p + 1) * 2 ^ k - 1 - (j - 2 ^ (k + 1)) / 2 = (p + 1) * 2 ^ (k + 1) - 1 - j / 2 := by
        have : (p + 1) * 2 ^ (k + 1) = (2 * p + 1) * 2 ^ k + 2 ^ k := by ring
        rw [this, pow_succ] at *; omega
      have e2 : (j - 2 ^ (k + 1)) % 2 = j % 2 := by
        rw [pow_succ] at *; omega
      rw [← e, ← e2]; exact ih _ _ _ _ (by omega)

theorem mw_leafLevel (L n : ℕ) (hn : n = 2 ^ (L + 1)) : leafLevel n = L ∧ n / 2 = 2 ^ L := by
  constructor
  · unfold leafLevel; rw [hn, Nat.log2_two_pow]; omega
  · rw [hn, pow_succ]; omega

/-- The visit at step `i` (in particular its center) depends only on `z_{<i}`. -/
theorem walk_center_prefix {α : Type} (A : Arith α) (L n : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target)
    (z z' : History) (i : ℕ) (hi : i < 2 * n) (hz : ∀ j < i, z j = z' j) :
    ((walk A n tg z).visits n).getD i ⟨0, 0, A.zero⟩ = ((walk A n tg z').visits n).getD i ⟨0, 0, A.zero⟩ := by
  obtain ⟨hL, hN⟩ := mw_leafLevel L n hn
  unfold walk WalkOut.visits
  simp only [hL]
  have hlen : ∀ (tree : Bool) res z' t, (walkTree A n tree res z' L 0 0 t).visits.length = n := by
    intros; rw [walkTree_len, hn]
  have hb : (0 + 1) * 2 ^ L ≤ n / 2 := by rw [hN]; simp
  have hbase : 2 * (n / 2 - (0 + 1) * 2 ^ L) = 0 := by rw [hN]; simp
  by_cases hin : i < n
  · rw [List.getD_append _ _ _ _ (by simp only [List.length_map, hlen]; exact hin),
      List.getD_append _ _ _ _ (by simp only [List.length_map, hlen]; exact hin)]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, hlen]; exact hin), List.getElem_map,
      List.getD_eq_getElem _ _ (by simp only [List.length_map, hlen]; exact hin), List.getElem_map]
    have := walkTree_visit_prefix A n true tg.a1 z z' L 0 0 (fun _ => A.zero) hb ⟨0, 0, A.zero⟩ i
      (by rw [← hn]; exact hin) (fun j hj => by rw [hbase, zero_add]; exact hz j hj)
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hin),
      List.getD_eq_getElem _ _ (by rw [hlen]; exact hin)] at this
    rw [this]
  · have eR : walkTree A n true tg.a1 z L 0 0 (fun _ => A.zero) =
        walkTree A n true tg.a1 z' L 0 0 (fun _ => A.zero) :=
      walkTree_congr_z A n true tg.a1 z z' L 0 0 _ hb (fun j hj => by
        rw [hbase, zero_add]; exact hz j (by rw [← hn] at hj; omega))
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_map, hlen]; omega),
      List.getD_append_right _ _ _ _ (by simp only [List.length_map, hlen]; omega)]
    simp only [List.length_map, hlen, eR]
    exact walkTree_visit_prefix A n false tg.a0 _ _ L 0 0 _ hb _ (i - n) (by rw [← hn]; omega)
      (fun j hj => by rw [hbase, zero_add]; exact hz _ (by omega))

/-- There are `2n` visits; visit `i` has coordinate `stepCoord n i` and slot `stepSlot n i`. -/
theorem walk_visit_coords {α : Type} (A : Arith α) (L n : ℕ) (hn : n = 2 ^ (L + 1)) (tg : Target)
    (z : History) :
    ((walk A n tg z).visits n).length = 2 * n ∧
    ∀ i < 2 * n, (((walk A n tg z).visits n).getD i ⟨0, 0, A.zero⟩).coord = stepCoord n i ∧
      (((walk A n tg z).visits n).getD i ⟨0, 0, A.zero⟩).slot = stepSlot n i := by
  obtain ⟨hL, hN⟩ := mw_leafLevel L n hn
  unfold walk WalkOut.visits
  simp only [hL]
  have hlen : ∀ (tree : Bool) res z' t, (walkTree A n tree res z' L 0 0 t).visits.length = n := by
    intros; rw [walkTree_len, hn]
  refine ⟨by simp only [List.length_append, List.length_map, hlen]; ring, ?_⟩
  intro i hi
  by_cases hin : i < n
  · rw [List.getD_append _ _ _ _ (by simp only [List.length_map, hlen]; exact hin)]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, hlen]; exact hin), List.getElem_map]
    have hc := walkTree_visit_coord A n true tg.a1 z L 0 0 (fun _ => A.zero) ⟨0, 0, A.zero⟩ i
      (by rw [← hn]; exact hin)
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hin)] at hc
    simp only [zero_add, one_mul, ← hN, if_true] at hc
    unfold stepCoord stepSlot stepPos
    simp only [hin, if_true, hc.1, hc.2, and_self]
  · rw [List.getD_append_right _ _ _ _ (by simp only [List.length_map, hlen]; omega)]
    simp only [List.length_map, hlen]
    have hc := walkTree_visit_coord A n false tg.a0 (fun s => z (n + s)) L 0 0
      (A.rootMul (walkTree A n true tg.a1 z L 0 0 fun _ => A.zero).ret) ⟨0, 0, A.zero⟩ (i - n)
      (by rw [← hn]; omega)
    simp only [zero_add, one_mul, ← hN, Bool.false_eq_true, if_false] at hc
    unfold stepCoord stepSlot stepPos
    simp only [hin, if_false, hc.1, hc.2, and_self]

theorem mw_bitRev_lt (b j : ℕ) : KeyDomain.bitRev b j < 2 ^ b := by
  induction b generalizing j with
  | zero => simp [KeyDomain.bitRev]
  | succ b ih =>
    simp only [KeyDomain.bitRev]
    have := ih (j / 2)
    have h2 : j % 2 ≤ 1 := by omega
    rw [pow_succ]
    nlinarith

theorem mw_bitRev_dual (b j : ℕ) :
    KeyDomain.bitRev (b + 1) j = 2 * KeyDomain.bitRev b (j % 2 ^ b) + j / 2 ^ b % 2 := by
  induction b generalizing j with
  | zero => simp [KeyDomain.bitRev]
  | succ b ih =>
    rw [show KeyDomain.bitRev (b + 1 + 1) j = (j % 2) * 2 ^ (b + 1) + KeyDomain.bitRev (b + 1) (j / 2) from rfl,
      ih (j / 2)]
    rw [show KeyDomain.bitRev (b + 1) (j % 2 ^ (b + 1)) =
      (j % 2 ^ (b + 1) % 2) * 2 ^ b + KeyDomain.bitRev b (j % 2 ^ (b + 1) / 2) from rfl]
    have e1 : j % 2 ^ (b + 1) % 2 = j % 2 :=
      Nat.mod_mod_of_dvd j (dvd_pow_self 2 (by omega))
    have e2 : j % 2 ^ (b + 1) / 2 = j / 2 % 2 ^ b := by
      rw [pow_succ, mul_comm, Nat.mod_mul_right_div_self]
    have e3 : j / 2 / 2 ^ b = j / 2 ^ (b + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    rw [e1, e2, e3, pow_succ]; ring

theorem mw_bitRev_invol (b j : ℕ) (hj : j < 2 ^ b) :
    KeyDomain.bitRev b (KeyDomain.bitRev b j) = j := by
  induction b generalizing j with
  | zero => simp at hj; subst hj; simp [KeyDomain.bitRev]
  | succ b ih =>
    rw [mw_bitRev_dual]
    rw [show KeyDomain.bitRev (b + 1) j = (j % 2) * 2 ^ b + KeyDomain.bitRev b (j / 2) from rfl]
    have hr := mw_bitRev_lt b (j / 2)
    have hpos : 0 < 2 ^ b := by positivity
    have e1 : ((j % 2) * 2 ^ b + KeyDomain.bitRev b (j / 2)) % 2 ^ b = KeyDomain.bitRev b (j / 2) := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have e2 : ((j % 2) * 2 ^ b + KeyDomain.bitRev b (j / 2)) / 2 ^ b = j % 2 := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr]; simp
    rw [e1, e2, ih (j / 2) (by rw [pow_succ] at hj; omega)]
    omega

theorem mw_leafLevel' (L n : ℕ) (hn : n = 2 ^ (L + 1)) : leafLevel n = L ∧ n / 2 = 2 ^ L := by
  constructor
  · unfold leafLevel; rw [hn, Nat.log2_two_pow]; omega
  · rw [hn, pow_succ]; omega

theorem mw_aux_A (N : ℕ) (hN : 0 < N) (br : ℕ → ℕ) (hbr : ∀ x, br x < N)
    (hinv : ∀ x < N, br (br x) = x) (s : ℕ) (hs : s < 2 * N) :
    br (N - 1 - s / 2) + s % 2 * N < 2 * N ∧
    2 * (N - 1 - br ((br (N - 1 - s / 2) + s % 2 * N) % N)) + (br (N - 1 - s / 2) + s % 2 * N) / N = s := by
  have h1 := hbr (N - 1 - s / 2)
  rcases Nat.mod_two_eq_zero_or_one s with he | he <;> rw [he] <;>
    simp only [zero_mul, one_mul, add_zero]
  · rw [Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h1, hinv _ (by omega)]; omega
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1, Nat.add_div_right _ hN, Nat.div_eq_of_lt h1,
      hinv _ (by omega)]; omega

theorem mw_aux_B (N : ℕ) (hN : 0 < N) (br : ℕ → ℕ) (hbr : ∀ x, br x < N)
    (hinv : ∀ x < N, br (br x) = x) (j : ℕ) (hj : j < 2 * N) :
    2 * (N - 1 - br (j % N)) + j / N < 2 * N ∧
    br (N - 1 - (2 * (N - 1 - br (j % N)) + j / N) / 2) + (2 * (N - 1 - br (j % N)) + j / N) % 2 * N = j := by
  have h1 := hbr (j % N)
  have hq : j / N < 2 := Nat.div_lt_of_lt_mul (by linarith)
  have hm := Nat.mod_add_div j N
  have hinv' := hinv (j % N) (Nat.mod_lt _ hN)
  generalize br (j % N) = R at *
  generalize j / N = Q at *
  generalize j % N = M at *
  have e1 : (2 * (N - 1 - R) + Q) / 2 = N - 1 - R := by omega
  have e2 : (2 * (N - 1 - R) + Q) % 2 = Q := by omega
  refine ⟨by omega, ?_⟩
  rw [e1, e2, show N - 1 - (N - 1 - R) = R by omega, hinv']
  linarith

theorem mw_leafCoord_facts (L n : ℕ) (hn : n = 2 ^ (L + 1)) :
    0 < n / 2 ∧ n = 2 * (n / 2) ∧ (∀ x, leafCoord n x < n / 2) ∧
      ∀ x < n / 2, leafCoord n (leafCoord n x) = x := by
  obtain ⟨hL, hN⟩ := mw_leafLevel' L n hn
  refine ⟨by rw [hN]; positivity, by rw [hN, hn, pow_succ]; ring, fun x => ?_, fun x hx => ?_⟩
  · unfold leafCoord; rw [hL, hN]; exact mw_bitRev_lt L x
  · unfold leafCoord; rw [hL]; rw [hN] at hx; exact mw_bitRev_invol L x hx

/-- `coordStep` inverts `stepCoord`. -/
theorem coordStep_stepCoord (L n : ℕ) (hn : n = 2 ^ (L + 1)) (i : ℕ) (hi : i < 2 * n) :
    coordStep n (stepCoord n i) = i := by
  obtain ⟨h0, h2, hb, hv⟩ := mw_leafCoord_facts L n hn
  have A := mw_aux_A (n / 2) h0 (leafCoord n) hb hv
  by_cases hin : i < n
  · obtain ⟨a1, a2⟩ := A i (by omega)
    have e : stepCoord n i = n + (leafCoord n (n / 2 - 1 - i / 2) + i % 2 * (n / 2)) := by
      simp [stepCoord, stepPos, hin]
    rw [e]
    have e2 : ∀ J, coordStep n (n + J) = 2 * (n / 2 - 1 - leafCoord n (J % (n / 2))) + J / (n / 2) := by
      intro J; simp [coordStep]
    rw [e2]; exact a2
  · obtain ⟨a1, a2⟩ := A (i - n) (by omega)
    have e : stepCoord n i = leafCoord n (n / 2 - 1 - (i - n) / 2) + (i - n) % 2 * (n / 2) := by
      simp [stepCoord, stepPos, hin]
    rw [e]
    have e2 : ∀ J, J < n → coordStep n J = n + (2 * (n / 2 - 1 - leafCoord n (J % (n / 2))) + J / (n / 2)) := by
      intro J hJ; simp [coordStep, hJ]
    rw [e2 _ (by omega), a2]; omega

/-- `stepCoord` inverts `coordStep`. -/
theorem stepCoord_coordStep (L n : ℕ) (hn : n = 2 ^ (L + 1)) (k : ℕ) (hk : k < 2 * n) :
    stepCoord n (coordStep n k) = k ∧ coordStep n k < 2 * n := by
  obtain ⟨h0, h2, hb, hv⟩ := mw_leafCoord_facts L n hn
  have B := mw_aux_B (n / 2) h0 (leafCoord n) hb hv
  by_cases hkn : k < n
  · obtain ⟨b1, b2⟩ := B k (by omega)
    have e : coordStep n k = n + (2 * (n / 2 - 1 - leafCoord n (k % (n / 2))) + k / (n / 2)) := by
      simp [coordStep, hkn]
    rw [e]
    generalize 2 * (n / 2 - 1 - leafCoord n (k % (n / 2))) + k / (n / 2) = s at *
    have e2 : stepCoord n (n + s) = leafCoord n (n / 2 - 1 - s / 2) + s % 2 * (n / 2) := by
      simp [stepCoord, stepPos]
    rw [e2, b2]; omega
  · obtain ⟨b1, b2⟩ := B (k - n) (by omega)
    have e : coordStep n k = 2 * (n / 2 - 1 - leafCoord n ((k - n) % (n / 2))) + (k - n) / (n / 2) := by
      simp [coordStep, hkn]
    rw [e]
    generalize 2 * (n / 2 - 1 - leafCoord n ((k - n) % (n / 2))) + (k - n) / (n / 2) = s at *
    have e2 : stepCoord n s = n + (leafCoord n (n / 2 - 1 - s / 2) + s % 2 * (n / 2)) := by
      simp [stepCoord, stepPos, show s < n by omega]
    rw [e2, b2]; omega

/-- The steps visit every coordinate of `(z₀ | z₁)` exactly once. -/
theorem stepCoord_perm (L n : ℕ) (hn : n = 2 ^ (L + 1)) :
    ((List.range (2 * n)).map (stepCoord n)).Perm (List.range (2 * n)) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro a
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h0, h2, hb, hv⟩ := mw_leafCoord_facts L n hn
      have A := mw_aux_A (n / 2) h0 (leafCoord n) hb hv
      by_cases hin : i < n
      · have e : stepCoord n i = n + (leafCoord n (n / 2 - 1 - i / 2) + i % 2 * (n / 2)) := by
          simp [stepCoord, stepPos, hin]
        have := (A i (by omega)).1; omega
      · have e : stepCoord n i = leafCoord n (n / 2 - 1 - (i - n) / 2) + (i - n) % 2 * (n / 2) := by
          simp [stepCoord, stepPos, hin]
        have := (A (i - n) (by omega)).1; omega
    · intro ha
      obtain ⟨h1, h2⟩ := stepCoord_coordStep L n hn a ha
      exact ⟨_, h2, h1⟩
  · apply List.Nodup.map_on _ (List.nodup_range)
    intro x hx y hy hxy
    simp only [List.mem_range] at hx hy
    rw [← coordStep_stepCoord L n hn x hx, ← coordStep_stepCoord L n hn y hy, hxy]
  · exact List.nodup_range

/-! ### Machine words versus the virtual traversal -/

theorem mw_getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rcases Nat.lt_or_ge i l.length with h | h
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · right; exact List.getD_eq_default _ _ h

/-- `unpack(pack x) = word x` for every integer. -/
theorem unpack_pack (x : ℤ) : Fixed.unpack (Fixed.pack x) = Fixed.word x := by
  unfold Fixed.unpack Fixed.pack Fixed.word
  simp only
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  simp only [Int.bmod_def]
  push_cast
  have h := Int.ediv_mul_add_emod x (2 ^ 64)
  have e1 : x % 2 ^ 96 = (x / 2 ^ 64) % 2 ^ 32 * 2 ^ 64 + x % 2 ^ 64 := by
    have := Int.emod_emod_of_dvd x (by norm_num : (2 : ℤ) ^ 64 ∣ 2 ^ 96)
    omega
  norm_num at e1 ⊢
  rw [e1]
  have a0 := Int.emod_nonneg (x / 2 ^ 64) (by norm_num : (2 : ℤ) ^ 32 ≠ 0)
  have a1 := Int.emod_lt_of_pos (x / 2 ^ 64) (by norm_num : (0 : ℤ) < 2 ^ 32)
  have b0 := Int.emod_nonneg x (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
  have b1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2 ^ 64)
  split_ifs <;> omega

/-- `word` is the identity on the 96-bit range. -/
theorem word_of_inWord (x : ℤ) (h : Fixed.InWord x) : Fixed.word x = x := by
  unfold Fixed.word; obtain ⟨h1, h2⟩ := h
  apply Int.bmod_eq_of_le <;> push_cast <;> omega

/-- The code's `mul` on two words is the rounded product, wrapped once. -/
theorem fixed_mul_eq (a b : ℤ) (ha : Fixed.InWord a) (hb : Fixed.InWord b) :
    Fixed.mul a b = Fixed.word (rmul a b) := by
  unfold Fixed.mul rmul
  dsimp only
  obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
  have hi1 : -2 ^ 31 ≤ a / 2 ^ 64 := by omega
  have hi2 : a / 2 ^ 64 < 2 ^ 31 := by omega
  have hj1 : -2 ^ 31 ≤ b / 2 ^ 64 := by omega
  have hj2 : b / 2 ^ 64 < 2 ^ 31 := by omega
  have hb : Int.bmod (a / 2 ^ 64 * (b / 2 ^ 64) * 2 ^ 64) (2 ^ 128) = a / 2 ^ 64 * (b / 2 ^ 64) * 2 ^ 64 := by
    have p1 := mul_nonneg (sub_nonneg.2 hi1) (sub_nonneg.2 hj1)
    have p2 := mul_nonneg (sub_nonneg.2 hi2.le) (sub_nonneg.2 hj2.le)
    have p3 := mul_nonneg (sub_nonneg.2 hi1) (sub_nonneg.2 hj2.le)
    have p4 := mul_nonneg (sub_nonneg.2 hi2.le) (sub_nonneg.2 hj1)
    generalize a / 2 ^ 64 = A at *
    generalize b / 2 ^ 64 = B at *
    apply Int.bmod_eq_of_le <;> push_cast <;> nlinarith
  rw [hb]
  congr 1
  have h1 := Int.ediv_mul_add_emod a (2 ^ 64)
  have h2 := Int.ediv_mul_add_emod b (2 ^ 64)
  set A := a / 2 ^ 64; set B := b / 2 ^ 64; set x := a % 2 ^ 64; set y := b % 2 ^ 64
  rw [← h1, ← h2]
  rw [show (A * 2 ^ 64 + x) * (B * 2 ^ 64 + y) + 2 ^ 63 =
      (x * y + 2 ^ 63) + (A * B * 2 ^ 64 + A * y + B * x) * 2 ^ 64 by ring]
  rw [Int.add_mul_ediv_right _ _ (by norm_num)]; ring

/-- The code's `mul_ufrac` is the rounded product, wrapped once (for every `a`). -/
theorem fixed_mulUfrac_eq (a : ℤ) (b : ℕ) : Fixed.mulUfrac a b = Fixed.word (rmul a b) := by
  unfold Fixed.mulUfrac rmul
  dsimp only
  congr 1
  have h := Int.ediv_mul_add_emod a (2 ^ 64)
  conv_rhs => rw [← h]
  rw [show (a / 2 ^ 64 * 2 ^ 64 + a % 2 ^ 64) * (b : ℤ) + 2 ^ 63 =
      (a % 2 ^ 64 * b + 2 ^ 63) + (a / 2 ^ 64 * b) * 2 ^ 64 by ring]
  rw [Int.add_mul_ediv_right _ _ (by norm_num)]

/-- `residueQ64` (Rust `residue_word`) is the nearest grid point to `d/q` on the `i16` range. -/
theorem residueQ64_eq_qGrid (d : ℤ) (h1 : -2 ^ 15 ≤ d) (h2 : d < 2 ^ 15) :
    Fixed.residueQ64 d = qGrid d := by
  unfold Fixed.residueQ64 qGrid
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega

/-- The leaf outputs of the code for a word center `c` and a sampler offset `|x| ≤ 20`: the
written integer is `machineZ c (⌊c/2^64⌋ + x)` and the returned value is `c − (⌊c/2^64⌋ + x)·2^64`
(the virtual return, also after a failed range check). -/
theorem leaf_machine_output (c x : ℤ) (hc : Fixed.InWord c) (hx1 : -20 ≤ x) (hx2 : x ≤ 20) :
    Fixed.leafZ c x = machineZ c (c / 2 ^ 64 + x) ∧
      Fixed.leafValue c x = c - (c / 2 ^ 64 + x) * 2 ^ 64 ∧
      (Fixed.leafInteger c).2 = !decide (intRangeOk (c / 2 ^ 64)) := by
  obtain ⟨hc1, hc2⟩ := hc
  have hI : Int.bmod (c / 2 ^ 64) (2 ^ 32) = c / 2 ^ 64 := by
    apply Int.bmod_eq_of_le <;> push_cast <;> omega
  have hv : Fixed.leafValue c x = c - (c / 2 ^ 64 + x) * 2 ^ 64 := by
    unfold Fixed.leafValue Fixed.pk
    rw [unpack_pack]
    have h := Int.ediv_mul_add_emod c (2 ^ 64)
    have h0 := Int.emod_nonneg c (by norm_num : (2 : ℤ) ^ 64 ≠ 0)
    have h1 := Int.emod_lt_of_pos c (by norm_num : (0 : ℤ) < 2 ^ 64)
    unfold Fixed.word
    rw [Int.bmod_eq_of_le] <;> push_cast <;> omega
  refine ⟨?_, hv, ?_⟩
  · unfold Fixed.leafZ Fixed.leafInteger Fixed.checkedInteger machineZ intRangeOk
    rw [hI]
    by_cases hr : -32748 ≤ c / 2 ^ 64 ∧ c / 2 ^ 64 ≤ 32746
    · rw [if_pos hr, if_pos hr]
      apply Int.bmod_eq_of_le <;> push_cast <;> omega
    · rw [if_neg hr, if_neg hr]
      simp only [zero_add]
      rw [Int.bmod_eq_of_le] <;> push_cast <;> omega
  · unfold Fixed.leafInteger Fixed.checkedInteger intRangeOk
    rw [hI]
    generalize c / 2 ^ 64 = I
    by_cases h1 : -32748 ≤ I <;> by_cases h2 : I ≤ 32746 <;> simp [h1, h2]

/-- The stored node words of an in-range key are 96-bit words. -/
theorem nodeWord_inWord (t : Storage.ExpandedKey) (hin : Storage.InRange t) (d p j : ℕ) :
    Fixed.InWord (nodeWord t d p j) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hnodes, -, -⟩ := hin
  unfold nodeWord Storage.nodeOnline
  rcases mw_getD_mem_or t.nodes (Storage.nodeSlot t.logn d p j) 0 with h | h
  · have := hnodes _ h
    unfold Storage.nodeBits Storage.slotBytes at this
    unfold Fixed.InWord
    cases hc : t.compact <;> simp only [hc, if_true, if_false, Bool.false_eq_true] at this ⊢ <;>
      norm_num at this ⊢ <;> omega
  · rw [h]; unfold Fixed.InWord; split_ifs <;> norm_num

/-- The root words of an in-range key are words (`|x| < 2^79`). -/
theorem rootWord_inWord (t : Storage.ExpandedKey) (hin : Storage.InRange t) (i : ℕ) :
    Fixed.InWord (rootWord t i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hroots, -, -, -, -⟩ := hin
  unfold rootWord Fixed.InWord
  rcases mw_getD_mem_or t.roots i 0 with h | h
  · have := hroots _ h
    unfold Storage.rootLimit Storage.rootCellBytes at this
    norm_num at this ⊢; omega
  · rw [h]; norm_num

/-- `nodeWord` in real units is the stored integer over `nodeScale` (the quantity of
`Theorem1.Guarantee.node_error`). -/
theorem nodeWord_scale (t : Storage.ExpandedKey) (d p j : ℕ) :
    (nodeWord t d p j : ℝ) / 2 ^ 64 =
      (t.nodes.getD (Storage.nodeSlot t.logn d p j) 0 : ℝ) / FalconQ64.Math.nodeScale t.compact := by
  unfold nodeWord Storage.nodeOnline FalconQ64.Math.nodeScale
  cases t.compact <;> simp <;> ring

theorem inWord_half (x : ℤ) (h : Fixed.InWord x) : Fixed.InWord (x / 2) := by
  unfold Fixed.InWord at *; omega

theorem pk_eq (x : ℤ) (h : Fixed.InWord x) : Fixed.pk x = x := by
  unfold Fixed.pk; rw [unpack_pack, word_of_inWord _ h]

/-- Split, one slot: machine = virtual on range. -/
theorem split_slot_eq (S : Tables) (m : ℕ) (t t' : WalkPoly ℤ) (k : ℕ) (hk : k < m / 4)
    (hag : ∀ i < m, t i = t' i)
    (hT : ∀ x ∈ (fxSplitSlot S m t' k).2, Fixed.InWord x) :
    Fixed.splitSlot S m t k = (fxSplitSlot S m t' k).1 := by
  have e1 := hag (2 * k) (by omega)
  have e2 := hag (2 * k + 1) (by omega)
  have e3 := hag (m / 2 + 2 * k) (by omega)
  have e4 := hag (m / 2 + 2 * k + 1) (by omega)
  unfold Fixed.splitSlot fxSplitSlot at *
  simp only [e1, e2, e3, e4] at *
  split_ifs at hT ⊢ <;>
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hT
    simp only [Fixed.add, Fixed.sub, Fixed.neg, Fixed.half, fixed_mulUfrac_eq, word_of_inWord, pk_eq,
      inWord_half, hT]

theorem merge_slot_eq (S : Tables) (m : ℕ) (f0 f1 g0 g1 : WalkPoly ℤ) (k : ℕ) (hk : k < m / 4)
    (hag : ∀ i < m / 2, f0 i = g0 i ∧ f1 i = g1 i)
    (hT : ∀ x ∈ (fxMergeSlot S m g0 g1 k).2, Fixed.InWord x) :
    Fixed.mergeSlot S m f0 f1 k = (fxMergeSlot S m g0 g1 k).1 := by
  have e1 := hag k (by omega)
  have e2 := hag (m / 4 + k) (by omega)
  unfold Fixed.mergeSlot fxMergeSlot at *
  simp only [e1.1, e1.2, e2.1, e2.2] at *
  split_ifs at hT ⊢ <;>
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hT
    simp only [Fixed.add, Fixed.sub, Fixed.neg, Fixed.half, fixed_mulUfrac_eq, word_of_inWord, pk_eq,
      inWord_half, hT]

theorem correct_slot_eq (S : Tables) (t : Storage.ExpandedKey) (m d p : ℕ) (r r' : WalkPoly ℤ) (i : ℕ)
    (hi : i < m / 4) (hag : ∀ j < m / 2, r j = r' j ∧ Fixed.InWord (r' j))
    (hslope : ∀ j, Fixed.InWord (S.slope j)) (hnode : ∀ d p j, Fixed.InWord (nodeWord t d p j))
    (hT : ∀ x ∈ (fxCorrectSlot S t m d p r' i).2, Fixed.InWord x) :
    Fixed.correctSlot S t m d p r i = (fxCorrectSlot S t m d p r' i).1 := by
  obtain ⟨e1, w1⟩ := hag i (by omega)
  obtain ⟨e2, w2⟩ := hag (m / 4 + i) (by omega)
  have hv := hnode d p i
  unfold Fixed.correctSlot fxCorrectSlot at *
  simp only [e1, e2] at *
  split_ifs at hT ⊢ with hsw
  · have ha := hslope ((m / 4 + i) ^^^ 1)
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hT
    simp only [fixed_mul_eq, word_of_inWord, pk_eq, hT, w1, w2, ha, hv]
  · have ha := hslope (m / 4 + i)
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hT
    simp only [fixed_mul_eq, word_of_inWord, pk_eq, hT, w1, w2, ha, hv]

theorem root_slot_eq (t : Storage.ExpandedKey) (x x' : WalkPoly ℤ) (i : ℕ) (hi : i < t.n / 2)
    (hag : ∀ j < t.n, x j = x' j ∧ Fixed.InWord (x' j)) (hroot : ∀ i, Fixed.InWord (rootWord t i))
    (hT : ∀ v ∈ (fxRootSlot t x' i).2, Fixed.InWord v) :
    Fixed.rootSlot t x i = (fxRootSlot t x' i).1 := by
  obtain ⟨e1, w1⟩ := hag i (by omega)
  obtain ⟨e2, w2⟩ := hag (t.n / 2 + i) (by omega)
  have r1 := hroot i
  have r2 := hroot (t.n / 2 + i)
  unfold Fixed.rootSlot fxRootSlot at *
  simp only [e1, e2] at *
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hT
  simp only [fixed_mul_eq, word_of_inWord, pk_eq, hT, w1, w2, r1, r2]

theorem mw_memT {β : Type} (f : ℕ → β × List ℤ) (N k : ℕ) (hk : k < N) (x : ℤ) (hx : x ∈ (f k).2) :
    x ∈ (List.range N).flatMap fun k => (f k).2 := by
  simp only [List.mem_flatMap, List.mem_range]; exact ⟨k, hk, hx⟩

theorem split_eq (S : Tables) (m : ℕ) (hm4 : m % 4 = 0) (t t' : WalkPoly ℤ) (hag : ∀ i < m, t i = t' i)
    (hT : ∀ x ∈ fxSplitT S m t', Fixed.InWord x) :
    ∀ i < m / 2, (Fixed.split S m t).1 i = (fxSplit S m t').1 i ∧ (Fixed.split S m t).2 i = (fxSplit S m t').2 i ∧
      Fixed.InWord ((fxSplit S m t').1 i) ∧ Fixed.InWord ((fxSplit S m t').2 i) := by
  intro i hi
  have hs : ∀ k < m / 4, Fixed.splitSlot S m t k = (fxSplitSlot S m t' k).1 := fun k hk =>
    split_slot_eq S m t t' k hk hag (fun x hx => hT x (mw_memT _ _ k hk x hx))
  have hw : ∀ k < m / 4, ∀ x ∈ (fxSplitSlot S m t' k).2, Fixed.InWord x := fun k hk x hx =>
    hT x (mw_memT _ _ k hk x hx)
  have hout : ∀ k < m / 4, Fixed.InWord (fxSplitSlot S m t' k).1.1 ∧ Fixed.InWord (fxSplitSlot S m t' k).1.2.1 ∧
      Fixed.InWord (fxSplitSlot S m t' k).1.2.2.1 ∧ Fixed.InWord (fxSplitSlot S m t' k).1.2.2.2 := by
    intro k hk
    have h := hw k hk
    unfold fxSplitSlot at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ <;>
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
      simp only [inWord_half, h, and_self]
  unfold Fixed.split fxSplit
  simp only
  split_ifs with h1
  · rw [hs i h1]; exact ⟨rfl, rfl, (hout i h1).1, (hout i h1).2.2.1⟩
  · rw [hs (i - m / 4) (by omega)]
    exact ⟨rfl, rfl, (hout _ (by omega)).2.1, (hout _ (by omega)).2.2.2⟩

theorem merge_eq (S : Tables) (m : ℕ) (hm4 : m % 4 = 0) (f0 f1 g0 g1 : WalkPoly ℤ)
    (hag : ∀ i < m / 2, f0 i = g0 i ∧ f1 i = g1 i) (hT : ∀ x ∈ fxMergeT S m g0 g1, Fixed.InWord x) :
    ∀ i < m, Fixed.merge S m f0 f1 i = fxMerge S m g0 g1 i := by
  intro i hi
  have hs : ∀ k < m / 4, Fixed.mergeSlot S m f0 f1 k = (fxMergeSlot S m g0 g1 k).1 := fun k hk =>
    merge_slot_eq S m f0 f1 g0 g1 k hk hag (fun x hx => hT x (mw_memT _ _ k hk x hx))
  unfold Fixed.merge fxMerge
  simp only
  split_ifs with h1 <;> first | rw [hs (i / 2) (by omega)] | rw [hs ((i - m / 2) / 2) (by omega)]

theorem mergeSlot_out_mem (S : Tables) (m : ℕ) (g0 g1 : WalkPoly ℤ) (k : ℕ) :
    (fxMergeSlot S m g0 g1 k).1.1 ∈ (fxMergeSlot S m g0 g1 k).2 ∧
    (fxMergeSlot S m g0 g1 k).1.2.1 ∈ (fxMergeSlot S m g0 g1 k).2 ∧
    (fxMergeSlot S m g0 g1 k).1.2.2.1 ∈ (fxMergeSlot S m g0 g1 k).2 ∧
    (fxMergeSlot S m g0 g1 k).1.2.2.2 ∈ (fxMergeSlot S m g0 g1 k).2 := by
  unfold fxMergeSlot
  dsimp only
  split_ifs <;> simp

theorem merge_mem (S : Tables) (m : ℕ) (hm4 : m % 4 = 0) (g0 g1 : WalkPoly ℤ) (i : ℕ) (hi : i < m) :
    fxMerge S m g0 g1 i ∈ fxMergeT S m g0 g1 := by
  unfold fxMerge fxMergeT
  simp only
  split_ifs with h1 h2 h3
  · exact mw_memT _ _ (i / 2) (by omega) _ (mergeSlot_out_mem S m g0 g1 _).1
  · exact mw_memT _ _ (i / 2) (by omega) _ (mergeSlot_out_mem S m g0 g1 _).2.1
  · exact mw_memT _ _ ((i - m / 2) / 2) (by omega) _ (mergeSlot_out_mem S m g0 g1 _).2.2.1
  · exact mw_memT _ _ ((i - m / 2) / 2) (by omega) _ (mergeSlot_out_mem S m g0 g1 _).2.2.2

theorem correct_eq (S : Tables) (t : Storage.ExpandedKey) (m d p : ℕ) (hm4 : m % 4 = 0) (r r' : WalkPoly ℤ)
    (hag : ∀ j < m / 2, r j = r' j ∧ Fixed.InWord (r' j))
    (hslope : ∀ j, Fixed.InWord (S.slope j)) (hnode : ∀ d p j, Fixed.InWord (nodeWord t d p j))
    (hT : ∀ x ∈ fxCorrectT S t m d p r', Fixed.InWord x) :
    ∀ i < m / 2, Fixed.correct S t m d p r i = fxCorrect S t m d p r' i ∧ Fixed.InWord (fxCorrect S t m d p r' i) := by
  intro i hi
  have hs : ∀ k < m / 4, Fixed.correctSlot S t m d p r k = (fxCorrectSlot S t m d p r' k).1 := fun k hk =>
    correct_slot_eq S t m d p r r' k hk hag hslope hnode (fun x hx => hT x (mw_memT _ _ k hk x hx))
  have hout : ∀ k < m / 4, Fixed.InWord (fxCorrectSlot S t m d p r' k).1.1 ∧
      Fixed.InWord (fxCorrectSlot S t m d p r' k).1.2 := by
    intro k hk
    have h := fun x hx => hT x (mw_memT (fxCorrectSlot S t m d p r') _ k hk x hx)
    unfold fxCorrectSlot at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ <;>
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
      simp only [h, and_self]
  unfold Fixed.correct fxCorrect
  simp only
  split_ifs with h1
  · rw [hs i h1]; exact ⟨rfl, (hout i h1).1⟩
  · rw [hs (i - m / 4) (by omega)]; exact ⟨rfl, (hout _ (by omega)).2⟩

theorem rootMul_eq (t : Storage.ExpandedKey) (x x' : WalkPoly ℤ)
    (hag : ∀ j < t.n, x j = x' j ∧ Fixed.InWord (x' j)) (hroot : ∀ i, Fixed.InWord (rootWord t i))
    (hT : ∀ v ∈ fxRootMulT t x', Fixed.InWord v) (hn : t.n % 2 = 0) :
    ∀ i < t.n, Fixed.mulRoot t x i = fxRootMul t x' i ∧ Fixed.InWord (fxRootMul t x' i) := by
  intro i hi
  have hs : ∀ k < t.n / 2, Fixed.rootSlot t x k = (fxRootSlot t x' k).1 := fun k hk =>
    root_slot_eq t x x' k hk hag hroot (fun v hv => hT v (mw_memT _ _ k hk v hv))
  have hout : ∀ k < t.n / 2, Fixed.InWord (fxRootSlot t x' k).1.1 ∧ Fixed.InWord (fxRootSlot t x' k).1.2 := by
    intro k hk
    have h := fun v hv => hT v (mw_memT (fxRootSlot t x') _ k hk v hv)
    unfold fxRootSlot at h ⊢
    dsimp only at h ⊢
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
    simp only [h, and_self]
  unfold Fixed.mulRoot fxRootMul
  simp only
  split_ifs with h1
  · rw [hs i h1]; exact ⟨rfl, (hout i h1).1⟩
  · rw [hs (i - t.n / 2) (by omega)]; exact ⟨rfl, (hout _ (by omega)).2⟩

theorem muWord_eq (b d : ℤ) (hd : -2 ^ 15 ≤ d ∧ d < 2 ^ 15) (h : Fixed.InWord (b + qGrid d)) :
    Fixed.muWord b d = b + qGrid d := by
  unfold Fixed.muWord
  rw [residueQ64_eq_qGrid d hd.1 hd.2]
  obtain ⟨h1, h2⟩ := h
  rw [Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)]
  exact word_of_inWord _ ⟨h1, h2⟩

theorem leafValue_ret_eq (c z : ℤ) (h : Fixed.InWord (c - z * 2 ^ 64)) :
    Fixed.leafValue c (z - c / 2 ^ 64) = c - z * 2 ^ 64 := by
  unfold Fixed.leafValue
  have e : c % 2 ^ 64 - (z - c / 2 ^ 64) * 2 ^ 64 = c - z * 2 ^ 64 := by
    have := Int.ediv_mul_add_emod c (2 ^ 64); linarith
  rw [e, pk_eq _ h]

theorem walkTree_succ {α : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ) (z : History)
    (k d p : ℕ) (t : WalkPoly α) :
    walkTree A n tree res z (k + 1) d p t =
      { visits := (walkTree A n tree res z k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2).visits ++
          (walkTree A n tree res z k (d + 1) (2 * p) (fun i => if tree then
            A.sub ((A.split (2 ^ (k + 2)) t).1 i) (A.correct (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p)
              (walkTree A n tree res z k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2).ret i)
            else A.add ((A.split (2 ^ (k + 2)) t).1 i) (A.correct (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p)
              (walkTree A n tree res z k (d + 1) (2 * p + 1) (A.split (2 ^ (k + 2)) t).2).ret i))).visits
        ret := (walkTree A n tree res z (k + 1) d p t).ret
        temps := (walkTree A n tree res z (k + 1) d p t).temps } := by
  rfl

theorem fxA_split (S : Tables) (t : Storage.ExpandedKey) : (fxArith S t).split = fxSplit S := rfl

theorem fxA_splitT (S : Tables) (t : Storage.ExpandedKey) : (fxArith S t).splitT = fxSplitT S := rfl

theorem fxA_merge (S : Tables) (t : Storage.ExpandedKey) : (fxArith S t).merge = fxMerge S := rfl

theorem fxA_mergeT (S : Tables) (t : Storage.ExpandedKey) : (fxArith S t).mergeT = fxMergeT S := rfl

theorem fxA_correct (S : Tables) (t : Storage.ExpandedKey) : (fxArith S t).correct = fxCorrect S t := rfl

theorem fxA_correctT (S : Tables) (t : Storage.ExpandedKey) : (fxArith S t).correctT = fxCorrectT S t := rfl

theorem fxA_add (S : Tables) (t : Storage.ExpandedKey) (a b : ℤ) : (fxArith S t).add a b = a + b := rfl

theorem fxA_sub (S : Tables) (t : Storage.ExpandedKey) (a b : ℤ) : (fxArith S t).sub a b = a - b := rfl

theorem fiA_split (S : Tables) (t : Storage.ExpandedKey) : (Fixed.fixedArith S t).split = Fixed.split S := rfl

theorem fiA_merge (S : Tables) (t : Storage.ExpandedKey) : (Fixed.fixedArith S t).merge = Fixed.merge S := rfl

theorem fiA_correct (S : Tables) (t : Storage.ExpandedKey) : (Fixed.fixedArith S t).correct = Fixed.correct S t := rfl

theorem fiA_add (S : Tables) (t : Storage.ExpandedKey) (a b : ℤ) : (Fixed.fixedArith S t).add a b = Fixed.adjust false a b := rfl

theorem fiA_sub (S : Tables) (t : Storage.ExpandedKey) (a b : ℤ) : (Fixed.fixedArith S t).sub a b = Fixed.adjust true a b := rfl

theorem fxA_center (S : Tables) (t : Storage.ExpandedKey) (b d : ℤ) : (fxArith S t).center b d = b + qGrid d := rfl

theorem fxA_ret (S : Tables) (t : Storage.ExpandedKey) (c z : ℤ) : (fxArith S t).ret c z = c - z * 2 ^ 64 := rfl

theorem fiA_center (S : Tables) (t : Storage.ExpandedKey) (b d : ℤ) :
    (Fixed.fixedArith S t).center b d = Fixed.muWord b d := rfl

theorem fiA_ret (S : Tables) (t : Storage.ExpandedKey) (c z : ℤ) :
    (Fixed.fixedArith S t).ret c z = Fixed.leafValue c (z - c / 2 ^ 64) := rfl

theorem drive_ret_mem_temps (S : Tables) (t : Storage.ExpandedKey) (n : ℕ) (tree : Bool)
    (res : ℕ → ℤ) {σ : Type} (draw : σ → ℕ → ℤ → Draw σ) (k d p : ℕ) (tin : WalkPoly ℤ) (s s' : σ)
    (out : SubOut ℤ) (zs : List ℤ) (h : driveTree (fxArith S t) n tree res draw k d p tin s = .ok out zs s')
    (i : ℕ) (hi : i < 2 ^ (k + 1)) : out.ret i ∈ out.temps := by
  cases k with
  | zero =>
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    split at h <;> try (simp at h; done)
    cases h
    norm_num at hi
    interval_cases i <;> simp
  | succ k =>
    have hm4 : 2 ^ (k + 2) % 4 = 0 := by rw [show 2 ^ (k + 2) = 4 * 2 ^ k by ring]; simp
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    split at h <;> try (simp at h; done)
    cases h
    simp only [List.mem_append]
    right
    exact merge_mem S _ hm4 _ _ i hi

theorem fixed_drive_aux (S : Tables) (t : Storage.ExpandedKey) (n : ℕ) (tree : Bool)
    (res : ℕ → ℤ) {σ : Type} (draw : σ → ℕ → ℤ → Draw σ)
    (hres : ∀ j, -2 ^ 15 ≤ res j ∧ res j < 2 ^ 15)
    (hslope : ∀ j, Fixed.InWord (S.slope j)) (hnode : ∀ d p j, Fixed.InWord (nodeWord t d p j))
    (k : ℕ) : ∀ (d p : ℕ) (tm tv : WalkPoly ℤ) (s s' : σ) (out : SubOut ℤ) (zs : List ℤ),
    (∀ i < 2 ^ (k + 1), tm i = tv i ∧ Fixed.InWord (tv i)) →
    driveTree (fxArith S t) n tree res draw k d p tv s = .ok out zs s' →
    (∀ x ∈ out.temps, Fixed.InWord x) →
    ∃ out', driveTree (Fixed.fixedArith S t) n tree res draw k d p tm s = .ok out' zs s' ∧
      out'.visits = out.visits ∧ ∀ i < 2 ^ (k + 1), out'.ret i = out.ret i := by
  induction k with
  | zero =>
    intro d p tm tv s s' out zs hin hdrive hT
    obtain ⟨e0, -⟩ := hin 0 (by norm_num)
    obtain ⟨e1, -⟩ := hin 1 (by norm_num)
    simp only [driveTree, fxA_center, fxA_ret] at hdrive
    split at hdrive <;> try (simp at hdrive; done)
    rename_i z0 s1 h0
    split at hdrive <;> try (simp at hdrive; done)
    rename_i z1 s2 h1
    cases hdrive
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hT
    obtain ⟨c0, c1, r0, r1⟩ := hT
    simp only [driveTree, fiA_center, fiA_ret, e0, e1]
    rw [muWord_eq _ _ (hres _) c0, muWord_eq _ _ (hres _) c1, h0]
    simp only
    rw [h1]
    simp only [leafValue_ret_eq _ _ r0, leafValue_ret_eq _ _ r1]
    exact ⟨_, rfl, rfl, fun i _ => rfl⟩
  | succ k ih =>
    intro d p tm tv s s' out zs hin hdrive hT
    have hm4 : 2 ^ (k + 2) % 4 = 0 := by rw [show 2 ^ (k + 2) = 4 * 2 ^ k by ring]; simp
    have hm2 : 2 ^ (k + 2) / 2 = 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hkk : 2 ^ (k + 1 + 1) = 2 ^ (k + 2) := rfl
    simp only [driveTree, fxA_split, fxA_correct, fxA_add, fxA_sub, fxA_merge] at hdrive
    split at hdrive <;> try (simp at hdrive; done)
    rename_i Rv zR s1 hRd
    split at hdrive <;> try (simp at hdrive; done)
    rename_i Lv zL s2 hLd
    cases hdrive
    simp only [fxA_splitT, fxA_correctT, fxA_mergeT, List.mem_append] at hT
    have hsp := split_eq S (2 ^ (k + 2)) hm4 tm tv (fun i hi => (hin i hi).1)
      (fun x hx => hT x (by simp [hx]))
    rw [hm2] at hsp
    obtain ⟨Rm, hRm, hRv, hRr⟩ := ih (d + 1) (2 * p + 1) _ _ _ _ _ _
      (fun i hi => ⟨(hsp i hi).2.1, (hsp i hi).2.2.2⟩) hRd (fun x hx => hT x (by simp [hx]))
    have hRw : ∀ j < 2 ^ (k + 1), Rm.ret j = Rv.ret j ∧ Fixed.InWord (Rv.ret j) := fun j hj =>
      ⟨hRr j hj, hT _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (drive_ret_mem_temps S t n tree res draw k _ _ _ _ _ _ _ hRd j hj)))))))⟩
    have hco := correct_eq S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) hm4 Rm.ret Rv.ret
      (by rw [hm2]; exact hRw) hslope hnode (fun x hx => hT x (by simp [hx]))
    rw [hm2] at hco
    have htL : ∀ i < 2 ^ (k + 1),
        (fun i => if tree then Fixed.adjust true ((Fixed.split S (2 ^ (k + 2)) tm).1 i)
            (Fixed.correct S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) Rm.ret i)
          else Fixed.adjust false ((Fixed.split S (2 ^ (k + 2)) tm).1 i)
            (Fixed.correct S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) Rm.ret i)) i =
        (fun i => if tree then (fxSplit S (2 ^ (k + 2)) tv).1 i -
            fxCorrect S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) Rv.ret i
          else (fxSplit S (2 ^ (k + 2)) tv).1 i +
            fxCorrect S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) Rv.ret i) i ∧
        Fixed.InWord ((fun i => if tree then (fxSplit S (2 ^ (k + 2)) tv).1 i -
            fxCorrect S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) Rv.ret i
          else (fxSplit S (2 ^ (k + 2)) tv).1 i +
            fxCorrect S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) Rv.ret i) i) := by
      intro i hi
      have hw := hT _ (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))))
      refine ⟨?_, hw⟩
      simp only [Fixed.adjust, (hsp i hi).1, (hco i hi).1] at hw ⊢
      cases tree <;> simp only [Bool.false_eq_true, if_false, if_true] at hw ⊢ <;> exact pk_eq _ hw
    obtain ⟨Lm, hLm, hLv, hLr⟩ := ih (d + 1) (2 * p) _ _ _ _ _ _ htL hLd (fun x hx => hT x (by simp [hx]))
    have hrL : ∀ i < 2 ^ (k + 1),
        (fun i => if tree then Fixed.adjust false (Lm.ret i)
            (Fixed.correct S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) Rm.ret i)
          else Fixed.adjust true (Lm.ret i)
            (Fixed.correct S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) Rm.ret i)) i =
        (fun i => if tree then Lv.ret i + fxCorrect S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) Rv.ret i
          else Lv.ret i - fxCorrect S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) Rv.ret i) i ∧
        Fixed.InWord ((fun i => if tree then Lv.ret i +
            fxCorrect S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) Rv.ret i
          else Lv.ret i - fxCorrect S t (2 ^ (k + 2)) d (if tree then 2 ^ d - 1 - p else p) Rv.ret i) i) := by
      intro i hi
      have hw := hT _ (Or.inl (Or.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
      refine ⟨?_, hw⟩
      simp only [Fixed.adjust, hLr i hi, (hco i hi).1] at hw ⊢
      cases tree <;> simp only [Bool.false_eq_true, if_false, if_true] at hw ⊢ <;> exact pk_eq _ hw
    have hme := merge_eq S (2 ^ (k + 2)) hm4 _ Rm.ret _ Rv.ret
      (by rw [hm2]; exact fun i hi => ⟨(hrL i hi).1, (hRw i hi).1⟩) (fun x hx => hT x (Or.inr hx))
    simp only [driveTree, fiA_split, fiA_correct, fiA_add, fiA_sub, fiA_merge]
    rw [hRm]
    simp only
    rw [hLm]
    refine ⟨_, rfl, by simp only [hRv, hLv], fun i hi => hme i (by rw [hkk] at hi; exact hi)⟩

theorem fxA_zero (S : Tables) (t : Storage.ExpandedKey) : (fxArith S t).zero = 0 := rfl

theorem fxA_rootMul (S : Tables) (t : Storage.ExpandedKey) : (fxArith S t).rootMul = fxRootMul t := rfl

theorem fxA_rootMulT (S : Tables) (t : Storage.ExpandedKey) : (fxArith S t).rootMulT = fxRootMulT t := rfl

theorem fiA_zero (S : Tables) (t : Storage.ExpandedKey) : (Fixed.fixedArith S t).zero = 0 := rfl

theorem fiA_rootMul (S : Tables) (t : Storage.ExpandedKey) : (Fixed.fixedArith S t).rootMul = Fixed.mulRoot t := rfl

theorem mw_tn (t : Storage.ExpandedKey) (hlog : 1 ≤ t.logn) :
    2 ^ (leafLevel t.n + 1) = t.n ∧ t.n % 2 = 0 := by
  have hn : t.n = 2 ^ (t.logn - 1 + 1) := by unfold Storage.ExpandedKey.n; congr 1; omega
  obtain ⟨hL, -⟩ := mw_leafLevel (t.logn - 1) t.n hn
  rw [hL, ← hn]
  refine ⟨rfl, ?_⟩
  rw [hn, pow_succ]; simp

/-- For the driven traversal: the machine traversal draws the same integers. -/
theorem fixed_drive_full_eq_virtual {σ : Type} (S : Tables) (t : Storage.ExpandedKey)
    (hlog : 1 ≤ t.logn) (tg : Target) (draw : σ → ℕ → ℤ → Draw σ) (s s' : σ) (out : WalkOut ℤ)
    (zs : List ℤ)
    (hres0 : ∀ j, -2 ^ 15 ≤ tg.a0 j ∧ tg.a0 j < 2 ^ 15) (hres1 : ∀ j, -2 ^ 15 ≤ tg.a1 j ∧ tg.a1 j < 2 ^ 15)
    (hslope : ∀ j, Fixed.InWord (S.slope j)) (hnode : ∀ d p j, Fixed.InWord (nodeWord t d p j))
    (hroot : ∀ i, Fixed.InWord (rootWord t i))
    (hdrive : drive (fxArith S t) t.n tg draw s = .ok out zs s')
    (hT : ∀ x ∈ WalkOut.temps (fxArith S t) out, Fixed.InWord x) :
    ∃ out', drive (Fixed.fixedArith S t) t.n tg draw s = .ok out' zs s' ∧
      out'.visits t.n = out.visits t.n ∧ (∀ i < t.n, out'.right.ret i = out.right.ret i) ∧
      (∀ i < t.n, out'.leftIn i = out.leftIn i) ∧ ∀ i < t.n, out'.left.ret i = out.left.ret i := by
  obtain ⟨hsz, hev⟩ := mw_tn t hlog
  unfold drive at hdrive
  split at hdrive <;> try (simp at hdrive; done)
  rename_i R zR s1 hR
  dsimp only at hdrive
  split at hdrive <;> try (simp at hdrive; done)
  rename_i L zL s2 hL
  cases hdrive
  unfold WalkOut.temps at hT
  simp only [List.mem_append, fxA_zero, fxA_rootMul, fxA_rootMulT] at hT hR hL
  simp only [fxA_rootMul]
  obtain ⟨Rm, hRm, hRv, hRr⟩ := fixed_drive_aux S t t.n true tg.a1 draw hres1 hslope hnode (leafLevel t.n) 0 0
    (fun _ => 0) (fun _ => 0) _ _ _ _ (fun i _ => ⟨rfl, by unfold Fixed.InWord; norm_num⟩) hR
    (fun x hx => hT x (Or.inl (Or.inl hx)))
  have hRw : ∀ j < t.n, Rm.ret j = R.ret j ∧ Fixed.InWord (R.ret j) := fun j hj =>
    ⟨hRr j (by rw [hsz]; exact hj), hT _ (Or.inl (Or.inl
      (drive_ret_mem_temps S t t.n true tg.a1 draw _ 0 0 _ _ _ _ _ hR j (by rw [hsz]; exact hj))))⟩
  have hro := rootMul_eq t _ _ hRw hroot (fun x hx => hT x (Or.inl (Or.inr hx))) hev
  obtain ⟨Lm, hLm, hLv, hLr⟩ := fixed_drive_aux S t t.n false tg.a0 draw hres0 hslope hnode (leafLevel t.n) 0 0
    _ _ _ _ _ _ (fun i hi => hro i (by rw [← hsz]; exact hi)) hL (fun x hx => hT x (Or.inr hx))
  unfold drive
  simp only [fiA_zero, fiA_rootMul]
  rw [hRm]
  dsimp only
  rw [hLm]
  refine ⟨_, rfl, ?_, fun i hi => (hRw i hi).1, fun i hi => (hro i hi).1, fun i hi => hLr i (by rw [hsz]; exact hi)⟩
  unfold WalkOut.visits
  simp only [hRv, hLv]

theorem driveTree_invariant {α σ : Type} (A : Arith α) (n : ℕ) (tree : Bool) (res : ℕ → ℤ)
    (draw : σ → ℕ → α → Draw σ) (Q : α → ℤ → Prop)
    (hQ : ∀ s slot c z s', draw s slot c = .ok z s' → Q c z) (k d p : ℕ) (t : WalkPoly α) (s s' : σ)
    (out : SubOut α) (zs : List ℤ) (h : driveTree A n tree res draw k d p t s = .ok out zs s') (dv : Visit α) :
    ∀ j < zs.length, Q (out.visits.getD j dv).center (zs.getD j 0) := by
  induction k generalizing d p t s s' out zs with
  | zero =>
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    rename_i z0 s1 h0
    split at h <;> try (simp at h; done)
    rename_i z1 s2 h1
    cases h
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · exact hQ _ _ _ _ _ h0
    · exact hQ _ _ _ _ _ h1
  | succ k ih =>
    simp only [driveTree] at h
    split at h <;> try (simp at h; done)
    rename_i R zR s1 hR
    split at h <;> try (simp at h; done)
    rename_i L zL s2 hL
    cases h
    obtain ⟨a1, a2⟩ := driveTree_len A n tree res draw _ _ _ _ _ _ _ _ hR
    intro j hj
    simp only [List.length_append] at hj
    by_cases hjk : j < zR.length
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hjk]
      exact ih _ _ _ _ _ _ _ hR j hjk
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), a2, ← a1]
      exact ih _ _ _ _ _ _ _ hL _ (by omega)

/-- An invariant of every oracle answer holds at every step of a successful driven traversal. -/
theorem drive_draw_invariant {α σ : Type} (A : Arith α) (L n : ℕ) (hn : n = 2 ^ (L + 1))
    (tg : Target) (draw : σ → ℕ → α → Draw σ) (Q : α → ℤ → Prop)
    (hQ : ∀ s slot c z s', draw s slot c = .ok z s' → Q c z) (s s' : σ) (out : WalkOut α)
    (zs : List ℤ) (h : drive A n tg draw s = .ok out zs s') :
    ∀ i < 2 * n, Q ((out.centers n).getD i A.zero) (zs.getD i 0) := by
  unfold drive at h
  split at h <;> try (simp at h; done)
  rename_i R zR s1 hR
  dsimp only at h
  split at h <;> try (simp at h; done)
  rename_i Lt zL s2 hL
  cases h
  obtain ⟨a1, a2⟩ := driveTree_len A n true tg.a1 draw _ _ _ _ _ _ _ _ hR
  obtain ⟨b1, b2⟩ := driveTree_len A n false tg.a0 draw _ _ _ _ _ _ _ _ hL
  obtain ⟨hL', -⟩ := mw_leafLevel L n hn
  rw [hL'] at a1 a2 b1 b2
  intro i hi
  unfold WalkOut.centers WalkOut.visits
  have hdv : A.zero = (⟨0, 0, A.zero⟩ : Visit α).center := rfl
  rw [hdv, List.getD_map]
  by_cases hin : i < n
  · rw [List.getD_append _ _ _ _ (by simp [a2, ← hn, hin]), List.getD_append _ _ _ _ (by rw [a1, ← hn]; exact hin)]
    rw [List.getD_eq_getElem _ _ (by simp [a2, ← hn, hin]), List.getElem_map]
    have := driveTree_invariant A n true tg.a1 draw Q hQ _ _ _ _ _ _ _ _ hR ⟨0, 0, A.zero⟩ i (by rw [a1, ← hn]; exact hin)
    rw [List.getD_eq_getElem _ _ (by rw [a2, ← hn]; exact hin)] at this
    exact this
  · rw [List.getD_append_right _ _ _ _ (by simp [a2, ← hn]; omega),
      List.getD_append_right _ _ _ _ (by rw [a1, ← hn]; omega)]
    simp only [List.length_map, a2, a1]
    exact driveTree_invariant A n false tg.a0 draw Q hQ _ _ _ _ _ _ _ _ hL _ _ (by rw [b1, ← hn]; omega)

end FalconQ64.Math.Walk
