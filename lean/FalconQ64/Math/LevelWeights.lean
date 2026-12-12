import FalconQ64.Math.Sensitivity
import Mathlib.Tactic.IntervalCases

/-! Each ideal node inherits the root's direct and reciprocal mean bounds.
Those two sums bound the sum of all the multiplier weights in the node. -/

namespace FalconQ64.Math.StoredTreeGain

theorem sg_amhm (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (12289 : ℝ) ^ 2 / Sensitivity.arith x y ≤ ((12289 : ℝ) ^ 2 / x + (12289 : ℝ) ^ 2 / y) / 2 := by
  unfold Sensitivity.arith
  have hxy : 0 < x + y := by linarith
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (x + y) / 2)]
  have e : ((12289 : ℝ) ^ 2 / x + (12289 : ℝ) ^ 2 / y) / 2 * ((x + y) / 2) =
      (12289 : ℝ) ^ 2 * ((x + y) ^ 2 / (4 * x * y)) := by field_simp; ring
  rw [e]
  have h4 : 1 ≤ (x + y) ^ 2 / (4 * x * y) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (x - y)]
  nlinarith

theorem sg_harm_recip (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (12289 : ℝ) ^ 2 / Sensitivity.harm x y = ((12289 : ℝ) ^ 2 / x + (12289 : ℝ) ^ 2 / y) / 2 := by
  unfold Sensitivity.harm
  field_simp
  ring

theorem sg_harm_le_arith (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Sensitivity.harm x y ≤ Sensitivity.arith x y := by
  unfold Sensitivity.harm Sensitivity.arith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (x - y)]

theorem sg_arith_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < Sensitivity.arith x y := by
  unfold Sensitivity.arith; positivity

theorem sg_harm_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < Sensitivity.harm x y := by
  unfold Sensitivity.harm; positivity

/-- The children of node `b` at level `d` (block width `2w` at level `d`, `w` at level `d + 1`). -/
theorem sg_child_eq (a : ℕ → ℝ) (L d b r j : ℕ) (hd : d < L) (hr : r < 2) (hj : j < 2 ^ (L - (d + 1))) :
    Math.idealLevel a (2 ^ L) (d + 1) ((2 * b + r) * 2 ^ (L - (d + 1)) + j) =
      if r = 0 then
        Sensitivity.arith (Math.idealLevel a (2 ^ L) d (b * 2 ^ (L - d) + 2 * j))
          (Math.idealLevel a (2 ^ L) d (b * 2 ^ (L - d) + 2 * j + 1))
      else
        Sensitivity.harm (Math.idealLevel a (2 ^ L) d (b * 2 ^ (L - d) + 2 * j))
          (Math.idealLevel a (2 ^ L) d (b * 2 ^ (L - d) + 2 * j + 1)) := by
  set w := 2 ^ (L - (d + 1)) with hw
  have hw0 : 0 < w := by positivity
  have hwd : 2 ^ L / 2 ^ (d + 1) = w := Nat.pow_div (by omega) (by norm_num)
  have h2w : 2 ^ (L - d) = 2 * w := by
    rw [hw, ← pow_succ']; congr 1; omega
  have hx : b * 2 ^ (L - d) + 2 * j = 2 * (b * w + j) := by rw [h2w]; ring
  rw [hx]
  interval_cases r
  · simp only [if_true]
    rw [show (2 * b + 0) * w + j = b * (2 * w) + j by ring,
      Sensitivity.lv_succ_arith a (2 ^ L) d b j w hwd hw0 hj]
    rfl
  · simp only [one_ne_zero, if_false]
    rw [show (2 * b + 1) * w + j = b * (2 * w) + (w + j) by ring,
      Sensitivity.lv_succ_harm a (2 ^ L) d b j w hwd hw0 hj]
    rfl

/-- Node means: every node of the ideal `a`-tree has positive entries with both mean bounds. -/
theorem sg_node_means (a : ℕ → ℝ) (L : ℕ) (hR : Sensitivity.RootMeans a L) (d : ℕ) (hd : d ≤ L) :
    ∀ p < 2 ^ d,
      (∀ j < 2 ^ (L - d), 0 < Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + j)) ∧
      ∑ j ∈ Finset.range (2 ^ (L - d)), Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + j) ≤
        (2 : ℝ) ^ (L - d) * 16823 ∧
      ∑ j ∈ Finset.range (2 ^ (L - d)), (12289 : ℝ) ^ 2 / Math.idealLevel a (2 ^ L) d (p * 2 ^ (L - d) + j) ≤
        (2 : ℝ) ^ (L - d) * 16823 := by
  induction d with
  | zero =>
    intro p hp
    have hp0 : p = 0 := by simpa using hp
    subst hp0
    simp only [zero_mul, zero_add, Nat.sub_zero]
    refine ⟨fun j hj => hR.pos j hj, ?_, ?_⟩
    · simpa [Math.idealLevel] using hR.mean
    · simpa [Math.idealLevel] using hR.recip_mean
  | succ d ih =>
    intro p hp
    have hdL : d < L := by omega
    obtain ⟨hpos, hsum, hrec⟩ := ih (by omega) (p / 2) (by rw [pow_succ] at hp; omega)
    set w := 2 ^ (L - (d + 1)) with hw
    have h2w : 2 ^ (L - d) = 2 * w := by rw [hw, ← pow_succ']; congr 1; omega
    have h2wR : (2 : ℝ) ^ (L - d) = 2 * (2 : ℝ) ^ (L - (d + 1)) := by
      rw [← pow_succ']; congr 1; omega
    set b := p / 2
    have hpb : p = 2 * b + p % 2 := by omega
    have hr : p % 2 < 2 := Nat.mod_lt _ (by norm_num)
    set x : ℕ → ℝ := fun j => Math.idealLevel a (2 ^ L) d (b * 2 ^ (L - d) + 2 * j)
    set y : ℕ → ℝ := fun j => Math.idealLevel a (2 ^ L) d (b * 2 ^ (L - d) + 2 * j + 1)
    have hxp : ∀ j < w, 0 < x j := by
      intro j hj
      have := hpos (2 * j) (by rw [h2w]; omega)
      exact this
    have hyp : ∀ j < w, 0 < y j := by
      intro j hj
      have := hpos (2 * j + 1) (by rw [h2w]; omega)
      simp only [x, y] at this ⊢
      rw [show b * 2 ^ (L - d) + 2 * j + 1 = b * 2 ^ (L - d) + (2 * j + 1) by ring]
      exact this
    have hentry : ∀ j < w, Math.idealLevel a (2 ^ L) (d + 1) (p * w + j) =
        if p % 2 = 0 then Sensitivity.arith (x j) (y j) else Sensitivity.harm (x j) (y j) := by
      intro j hj
      have := sg_child_eq a L d b (p % 2) j hdL hr hj
      rw [← hpb] at this
      exact this
    have hpair : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.range (2 ^ (L - d)), g (b * 2 ^ (L - d) + i) =
        ∑ j ∈ Finset.range w, (g (b * 2 ^ (L - d) + 2 * j) + g (b * 2 ^ (L - d) + 2 * j + 1)) := by
      intro g
      rw [h2w, Sensitivity.sum_pairs (fun i => g (b * (2 * w) + i)) w]
      apply Finset.sum_congr rfl; intro j _; simp only [add_assoc]
    have hxy : ∑ j ∈ Finset.range w, (x j + y j) ≤ 2 * (2 : ℝ) ^ (L - (d + 1)) * 16823 := by
      have := hpair (fun i => Math.idealLevel a (2 ^ L) d i)
      rw [← h2wR, ← this]; exact hsum
    have hrxy : ∑ j ∈ Finset.range w, ((12289 : ℝ) ^ 2 / x j + (12289 : ℝ) ^ 2 / y j) ≤
        2 * (2 : ℝ) ^ (L - (d + 1)) * 16823 := by
      have := hpair (fun i => (12289 : ℝ) ^ 2 / Math.idealLevel a (2 ^ L) d i)
      rw [← h2wR, ← this]; exact hrec
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rw [hentry j hj]
      split_ifs
      · exact sg_arith_pos _ _ (hxp j hj) (hyp j hj)
      · exact sg_harm_pos _ _ (hxp j hj) (hyp j hj)
    · rw [Finset.sum_congr rfl (fun j hj => hentry j (Finset.mem_range.1 hj))]
      have hA : ∑ j ∈ Finset.range w, Sensitivity.arith (x j) (y j) ≤ (2 : ℝ) ^ (L - (d + 1)) * 16823 := by
        unfold Sensitivity.arith
        rw [← Finset.sum_div]; linarith
      split_ifs
      · exact hA
      · refine le_trans (Finset.sum_le_sum fun j hj => ?_) hA
        exact sg_harm_le_arith _ _ (hxp j (Finset.mem_range.1 hj)) (hyp j (Finset.mem_range.1 hj))
    · rw [Finset.sum_congr rfl (fun j hj => by rw [hentry j (Finset.mem_range.1 hj)])]
      have hH : ∑ j ∈ Finset.range w, (12289 : ℝ) ^ 2 / Sensitivity.harm (x j) (y j) ≤
          (2 : ℝ) ^ (L - (d + 1)) * 16823 := by
        rw [Finset.sum_congr rfl (fun j hj => sg_harm_recip _ _ (hxp j (Finset.mem_range.1 hj))
          (hyp j (Finset.mem_range.1 hj))), ← Finset.sum_div]
        linarith
      split_ifs
      · refine le_trans (Finset.sum_le_sum fun j hj => ?_) hH
        rw [sg_harm_recip _ _ (hxp j (Finset.mem_range.1 hj)) (hyp j (Finset.mem_range.1 hj))]
        exact sg_amhm _ _ (hxp j (Finset.mem_range.1 hj)) (hyp j (Finset.mem_range.1 hj))
      · exact hH

end FalconQ64.Math.StoredTreeGain

namespace FalconQ64.Math.Sensitivity

/-- Paired reciprocals are disjoint subsums. The sum of their products with
the paired entries is bounded by the product of the two full node sums. -/
private theorem node_pair_weight (K : ℕ) (g : ℕ → ℝ) (hpos : ∀ j < 2 * K, 0 < g j)
    (H : ℝ) (hH : 0 ≤ H) (hdir : ∑ j ∈ Finset.range (2 * K), g j ≤ H)
    (hrec : ∑ j ∈ Finset.range (2 * K), (12289 : ℝ)^2 / g j ≤ H) :
    ∑ k ∈ Finset.range K, ratioAH (g (2*k)) (g (2*k+1)) ≤ H^2/(4*12289^2) := by
  let s := fun k => g (2*k) + g (2*k+1)
  let t := fun k => (12289 : ℝ)^2 / g (2*k) + (12289 : ℝ)^2 / g (2*k+1)
  have hs : ∀ k ∈ Finset.range K, 0 ≤ s k := by
    intro k hk
    exact add_nonneg (hpos _ (by have := Finset.mem_range.mp hk; omega)).le
      (hpos _ (by have := Finset.mem_range.mp hk; omega)).le
  have ht : ∀ k ∈ Finset.range K, 0 ≤ t k := by
    intro k hk
    have hx := hpos (2*k) (by have := Finset.mem_range.mp hk; omega)
    have hy := hpos (2*k+1) (by have := Finset.mem_range.mp hk; omega)
    dsimp [t]; positivity
  have hS : ∑ k ∈ Finset.range K, s k ≤ H := by rwa [sum_pairs] at hdir
  have hT : ∑ k ∈ Finset.range K, t k ≤ H := by rwa [sum_pairs] at hrec
  have heq : (∑ k ∈ Finset.range K, ratioAH (g (2*k)) (g (2*k+1))) * (4 * 12289^2) =
      ∑ k ∈ Finset.range K, s k * t k := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hx := hpos (2*k) (by have := Finset.mem_range.mp hk; omega)
    have hy := hpos (2*k+1) (by have := Finset.mem_range.mp hk; omega)
    have hxy := add_pos hx hy
    dsimp [s, t, ratioAH, arith, harm]
    field_simp
    <;> ring
  rw [le_div_iff₀ (by norm_num), heq, sq]
  calc ∑ k ∈ Finset.range K, s k * t k ≤ ∑ k ∈ Finset.range K, s k * H := by
         apply Finset.sum_le_sum
         intro k hk
         exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum ht hk).trans hT) (hs k hk)
       _ ≤ H * H := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hS hH

private theorem sum_block_sq (L : ℕ) :
    ∑ d ∈ Finset.range L, (2:ℝ)^d * ((2:ℝ)^(L-d))^2 =
      2 * (((2:ℝ)^L)^2 - (2:ℝ)^L) := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have h : ∑ d ∈ Finset.range L, (2:ℝ)^d * ((2:ℝ)^(L+1-d))^2 =
        4 * ∑ d ∈ Finset.range L, (2:ℝ)^d * ((2:ℝ)^(L-d))^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [show L + 1 - d = (L-d)+1 by have := Finset.mem_range.mp hd; omega, pow_succ]
      ring
    rw [h, ih, show L+1-L = 1 by omega, pow_one, pow_succ]
    ring

/-- Global weight bound obtained by summing the squared node widths. -/
noncomputable def nodeWeightBound (N : ℕ) : ℝ :=
  ((N:ℝ)^2 - N) * ((16823:ℝ)/12289)^2 / 2

theorem tree_weight_bound (L : ℕ) (a : ℕ → ℝ) (hR : RootMeans a L) :
    treeRatioSum a (2^L) ≤ nodeWeightBound (2^L) := by
  let C : ℝ := ((16823:ℝ)/12289)^2 / 4
  have hlevel : ∀ d < L, (∑ k ∈ Finset.range (2^L / 2),
      ratioAH (pairX a (2^L) d k) (pairY a (2^L) d k)) ≤
      (2:ℝ)^d * ((2:ℝ)^(L-d))^2 * C := by
    intro d hd
    let w := 2^(L - (d+1))
    have h2w : 2^(L-d) = 2*w := by
      dsimp [w]; rw [← pow_succ']; congr 1; omega
    have hsplit : 2^d * w = 2^L / 2 := by
      obtain ⟨_, _, hh⟩ := block_facts L d hd
      rwa [Nat.pow_div (by omega : d+1 ≤ L) (by norm_num : 0 < 2)] at hh
    rw [← hsplit, sum_blocks]
    calc ∑ b ∈ Finset.range (2^d), ∑ j ∈ Finset.range w,
          ratioAH (pairX a (2^L) d (b*w+j)) (pairY a (2^L) d (b*w+j)) ≤
        ∑ _b ∈ Finset.range (2^d), ((2:ℝ)^(L-d))^2 * C := by
          apply Finset.sum_le_sum
          intro b hb
          let g := fun j => idealLevel a (2^L) d (b * (2*w) + j)
          obtain ⟨hp, hs, ht⟩ := StoredTreeGain.sg_node_means a L hR d hd.le b
            (Finset.mem_range.mp hb)
          rw [h2w] at hp hs ht
          have h := node_pair_weight w g hp ((2:ℝ)^(L-d)*16823) (by positivity) hs ht
          calc _ = ∑ k ∈ Finset.range w, ratioAH (g (2*k)) (g (2*k+1)) := by
                 apply Finset.sum_congr rfl; intro j _
                 dsimp [g, pairX, pairY]
                 rw [show 2 * (b*w+j) = b*(2*w)+2*j by ring, Nat.add_assoc]
               _ ≤ _ := h.trans (by dsimp [C]; ring_nf; exact le_rfl)
        _ = _ := by simp [nsmul_eq_mul]; ring
  unfold treeRatioSum
  rw [Nat.log2_two_pow]
  calc _ ≤ ∑ d ∈ Finset.range L, (2:ℝ)^d * ((2:ℝ)^(L-d))^2 * C :=
             Finset.sum_le_sum (fun d hd => hlevel d (Finset.mem_range.mp hd))
       _ = _ := by rw [← Finset.sum_mul, sum_block_sq]; simp [nodeWeightBound, C]; ring

private theorem pairJ_uniform (L : ℕ) (a : ℕ → ℝ) (hR : RootMeans a L)
    (e : ℕ → ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (he : ∀ d < L, ∀ k < 2^L/2, e d k ^ 2 ≤ B) :
    pairJ a (2^L) e ≤ B * nodeWeightBound (2^L) := by
  apply le_trans ?_ (mul_le_mul_of_nonneg_left (tree_weight_bound L a hR) hB)
  unfold pairJ treeRatioSum
  rw [Nat.log2_two_pow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hd' := Finset.mem_range.mp hd
  have hk' := Finset.mem_range.mp hk
  exact mul_le_mul_of_nonneg_right (he d hd' k hk') (zero_le_one.trans (pair_weight_ge_one L a hR d k hd' hk'))

/-- The quotient error of every pair is below `13u` (Proposition `prop:newton-work` with the uncorrected
Newton reciprocal: `−(1+12p)u < ρ − p < 2pu`, `p ≤ 1`). -/
theorem quot_part_uniform (L : ℕ) (a : ℕ → ℝ) (hR : RootMeans a L)
    (eq : ℕ → ℕ → ℝ)
    (hq : ∀ d < L, ∀ k < 2^L/2, |eq d k| ≤ 13 * (2:ℝ)^(-(64:ℤ))) :
    pairJ a (2^L) eq ≤ (169 * (2:ℝ)^(-(128:ℤ))) * nodeWeightBound (2^L) := by
  apply pairJ_uniform L a hR eq _ (by positivity)
  intro d hd k hk
  have he := hq d hd k hk
  rw [← sq_abs]
  calc _ ≤ (13 * (2:ℝ)^(-(64:ℤ)))^2 := pow_le_pow_left₀ (abs_nonneg _) he 2
       _ = _ := by norm_num

/-- The terminal perpendicular error is zero and also meets the common `u/2` bound. -/
theorem proj_part_uniform (L : ℕ) (a : ℕ → ℝ) (hR : RootMeans a L) (compact : Bool)
    (epar eperp : ℕ → ℕ → ℝ)
    (hpar : ∀ d < L, ∀ k < 2 ^ L / 2, |epar d k| ≤ eParallel compact)
    (hperp : ∀ d < L, ∀ k < 2 ^ L / 2, |eperp d k| ≤ if d + 1 = L then 0 else (2 : ℝ) ^ (-(64 : ℤ)) / 2) :
    pairJ a (2^L) (fun d k => Real.sqrt (epar d k ^ 2 + eperp d k ^ 2)) ≤
      (eParallel compact^2 + (2:ℝ)^(-(128:ℤ))/4) * nodeWeightBound (2^L) := by
  apply pairJ_uniform L a hR _ _ (by positivity)
  intro d hd k hk
  rw [Real.sq_sqrt (by positivity)]
  have h := hperp d hd k hk
  have hp : |eperp d k| ≤ (2:ℝ)^(-(64:ℤ))/2 := by
    split_ifs at h
    · exact h.trans (by positivity)
    · exact h
  have hs := pow_le_pow_left₀ (abs_nonneg _) (hpar d hd k hk) 2
  have ht := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hs ht
  exact add_le_add hs (ht.trans_eq (by norm_num))

end FalconQ64.Math.Sensitivity
