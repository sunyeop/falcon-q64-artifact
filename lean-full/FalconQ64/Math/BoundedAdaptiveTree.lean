import FalconQ64.Math.BoundedAdaptiveConsts

namespace FalconQ64.Math.Adaptive

open FalconQ64.Spec.PathDist

theorem extend_mem (X : PrefixData) {h : List ℤ} (hh : Supported X.supp [] h)
    {z : ℤ} (hz : z ∈ X.S h) : Supported X.supp [] (h ++ [z]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hl : i < h.length
  · rw [List.getElem_append_left hl, List.take_append_of_le_length hl.le]
    exact hh i hl
  · have hi' : i = h.length := by omega
    subst i
    simpa [PrefixData.supp] using hz

theorem sup_path {S : List ℤ → Finset ℤ} (n : ℕ) (h l : List ℤ)
    (hp : l ∈ pathsOf S n h) : l.length = n ∧ Supported (fun h => ↑(S h)) h l := by
  induction n generalizing h l with
  | zero =>
    simp only [pathsOf, Finset.mem_singleton] at hp
    subst l
    exact ⟨rfl, fun i hi => by simp at hi⟩
  | succ n ih =>
    obtain ⟨z,hz,l',hl,rfl⟩ := by
      simpa only [pathsOf, Finset.mem_biUnion, Finset.mem_image] using hp
    obtain ⟨hlen, hs⟩ := ih _ _ hl
    refine ⟨by simp [hlen], ?_⟩
    intro i hi
    cases i with
    | zero => simpa using hz
    | succ i =>
      have := hs i (by simpa using hi)
      simpa [List.take_succ_cons, List.append_assoc] using this

theorem quad_snoc (X : PrefixData) (a : ℕ → ℝ) (h : List ℤ) (z : ℤ) :
    X.quad a (h++[z]) = X.quad a h + a h.length * X.x h z ^ 2 := by
  unfold PrefixData.quad
  simp only [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp [List.take_append_of_le_length hi'.le, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi']
  · simp [List.getD_eq_getElem?_getD]

noncomputable def pathAvg (X : PrefixData) (T : List ℤ → ℤ → ℝ)
    (n : ℕ) (h : List ℤ) (F : List ℤ → ℝ) : ℝ :=
  ∑ l ∈ pathsOf X.S n h, seqDens T n h l * F (h++l)

theorem pathAvg_succ (X : PrefixData) (T : List ℤ → ℤ → ℝ)
    (n : ℕ) (h : List ℤ) (F : List ℤ → ℝ) :
    pathAvg X T (n+1) h F = ∑ z ∈ X.S h, T h z * pathAvg X T n (h++[z]) F := by
  classical
  have hd : (↑(X.S h) : Set ℤ).PairwiseDisjoint
      (fun z => (pathsOf X.S n (h++[z])).image (List.cons z)) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hr
    obtain ⟨l',_,rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨l'',_,he⟩ := Finset.mem_image.1 hr
    exact hab (List.cons.inj he).1.symm
  simp only [pathAvg,pathsOf,Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_image (fun a _ b _ he => (List.cons.inj he).2), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by simp [seqDens_succ_cons, List.append_assoc, mul_assoc]

theorem avg_quad (X : PrefixData) (a : ℕ → ℝ) (m : ℕ) (T : List ℤ → ℤ → ℝ)
    (C : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hT : ∀ h z, 0 ≤ T h z)
    (hT1 : ∀ h, h.length < m → Supported X.supp [] h → ∑ z ∈ X.S h, T h z = 1)
    (hCT : ∀ h, h.length < m → Supported X.supp [] h →
      ∑ z ∈ X.S h, T h z * X.x h z ^ 2 ≤ C)
    (n : ℕ) (h : List ℤ) (hh : Supported X.supp [] h) (hl : h.length+n=m) :
    pathAvg X T n h (X.quad a) ≤ X.quad a h + C * ∑ i ∈ Finset.range n, a (h.length+i) := by
  induction n generalizing h with
  | zero => simp [pathAvg,pathsOf,seqDens]
  | succ n ih =>
    have hl' : h.length < m := by omega
    rw [pathAvg_succ, Finset.sum_range_succ']
    have haux := Finset.sum_le_sum (s := X.S h) fun z hz =>
      mul_le_mul_of_nonneg_left (ih (h++[z]) (extend_mem X hh hz) (by simp; omega)) (hT h z)
    refine haux.trans ?_
    simp only [quad_snoc, List.length_append, List.length_singleton]
    let L := C * ∑ i ∈ Finset.range n, a (h.length+(i+1))
    have hs : ∀ i : ℕ, h.length+1+i=h.length+(i+1) := by omega
    simp only [hs,Nat.add_zero]
    change ∑ z ∈ X.S h, T h z * (X.quad a h + a h.length*X.x h z^2 + L) ≤ _
    have he : ∑ z ∈ X.S h, T h z * (X.quad a h + a h.length*X.x h z^2 + L) =
        (∑ z ∈ X.S h, T h z)*(X.quad a h+L) +
        a h.length * ∑ z ∈ X.S h, T h z*X.x h z^2 := by
      rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [he,hT1 _ hl' hh,one_mul]; dsimp [L]
    linarith [mul_le_mul_of_nonneg_left (hCT _ hl' hh) (ha h.length)]

theorem avg_one (X : PrefixData) (T : List ℤ → ℤ → ℝ) (m : ℕ)
    (ht : ∀ h, h.length<m → Supported X.supp [] h → ∑ z ∈ X.S h, T h z=1)
    (n : ℕ) (h : List ℤ) (hh : Supported X.supp [] h) (hl : h.length+n=m) :
    pathAvg X T n h (fun _ => 1) = 1 := by
  induction n generalizing h with
  | zero => simp [pathAvg,pathsOf,seqDens]
  | succ n ih =>
    rw [pathAvg_succ]
    refine Eq.trans ?_ (ht h (by omega) hh)
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [ih (h++[z]) (extend_mem X hh hz) (by simp; omega),mul_one]

theorem exp_remainder {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) (hu : u < 1) :
    Real.exp z ≤ 1 + z/(1-u) := by
  have hz1 : 0 < 1-z := by linarith
  have he : Real.exp z * (1-z) ≤ 1 := by
    have hid : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) (Real.exp_pos z).le]
  calc Real.exp z ≤ 1/(1-z) := (le_div_iff₀ hz1).2 he
    _ = 1 + z/(1-z) := by field_simp; ring
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left hz (by linarith) (by linarith)) _

theorem finite_remainder {ι : Type*} (S : Finset ι) (T W : ι → ℝ)
    {p q B U k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k)
    (hT : ∀ i ∈ S, 0 ≤ T i) (h1 : ∑ i ∈ S, T i = 1)
    (hW0 : ∀ i ∈ S, 0 ≤ W i) (hU : ∀ i ∈ S, W i ≤ U)
    (hB : ∑ i ∈ S, T i * W i ≤ B) (hsmall : k*(p*Real.sqrt U+q)^2 < 1) :
    ∑ i ∈ S, T i * Real.exp (k*(p*Real.sqrt (W i)+q)^2) ≤
      Real.exp (k*(p*Real.sqrt B+q)^2/(1-k*(p*Real.sqrt U+q)^2)) := by
  have hy : ∑ i ∈ S, T i * (p*Real.sqrt (W i))^2 ≤ (p*Real.sqrt B)^2 := by
    have hB0 : 0 ≤ B := (Finset.sum_nonneg (fun i hi => mul_nonneg (hT _ hi) (hW0 _ hi))).trans hB
    simp only [mul_pow,Real.sq_sqrt hB0]
    calc ∑ i ∈ S, T i * (p^2 * Real.sqrt (W i)^2) =
        p^2*∑ i ∈ S, T i*W i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => by rw [Real.sq_sqrt (hW0 i hi)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (sq_nonneg p)
  have hc : ∑ i ∈ S, T i*q^2 ≤ q^2 := by rw [← Finset.sum_mul,h1,one_mul]
  have hj := weighted_add_sq_le S T (fun i => p*Real.sqrt (W i)) (fun _ => q)
    hT (mul_nonneg hp (Real.sqrt_nonneg _)) hq hy hc
  let u := k*(p*Real.sqrt U+q)^2
  have h1u : 0 < 1-u := by dsimp [u]; linarith
  calc ∑ i ∈ S, T i*Real.exp (k*(p*Real.sqrt (W i)+q)^2) ≤
      ∑ i ∈ S, T i*(1+k*(p*Real.sqrt (W i)+q)^2/(1-u)) := by
        apply Finset.sum_le_sum
        intro i hi
        refine mul_le_mul_of_nonneg_left (exp_remainder (mul_nonneg hk (sq_nonneg _)) ?_ hsmall) (hT i hi)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hU i hi)) hp) _) 2) hk
    _ = 1 + k*(∑ i ∈ S, T i*(p*Real.sqrt (W i)+q)^2)/(1-u) := by
        conv_rhs => lhs; rw [← h1]
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj hk) h1u.le) _).trans
      (by simpa [u,add_comm] using (Real.add_one_le_exp (k*(p*Real.sqrt B+q)^2/(1-u))))

/-- The product of conditional likelihood ratios, normalized at each visited prefix. -/
theorem tilt_path_factor (X : PrefixData) (m : ℕ) (γ : ℝ) (T : List ℤ → ℤ → ℝ)
    (E : List ℤ → ℝ)
    (hV : ∀ h, h.length < m → Supported X.supp [] h → ∀ z ∈ X.S h, 0 < X.vKernel h z)
    (hP : ∀ h, h.length < m → Supported X.supp [] h → ∀ z, 0 < X.pKernel h z)
    (hfac : ∀ h, h.length < m → Supported X.supp [] h → ∀ z ∈ X.S h,
      X.vKernel h z ^ γ * X.pKernel h z ^ (1-γ) = T h z * E h)
    (n : ℕ) (h l : List ℤ) (hh : Supported X.supp [] h) (hl : h.length+n=m)
    (hp : l ∈ pathsOf X.S n h) :
    0 < seqDens X.vKernel n h l ∧ 0 < seqDens X.pKernel n h l ∧
    seqDens X.vKernel n h l ^ γ * seqDens X.pKernel n h l ^ (1-γ) =
      seqDens T n h l * prodAlong (fun p _ => E p) h l := by
  induction n generalizing h l with
  | zero =>
    simp only [pathsOf,Finset.mem_singleton] at hp
    subst l
    simp [seqDens,prodAlong]
  | succ n ih =>
    obtain ⟨z,hz,l',hl',rfl⟩ := by
      simpa only [pathsOf,Finset.mem_biUnion,Finset.mem_image] using hp
    obtain ⟨hv,hp,he⟩ := ih (h++[z]) l' (extend_mem X hh hz) (by simp; omega) hl'
    have hlt : h.length<m := by omega
    have hv' := hV _ hlt hh z hz
    have hp' := hP _ hlt hh z
    simp only [seqDens_succ_cons, prodAlong]
    refine ⟨mul_pos hv' hv, mul_pos hp' hp, ?_⟩
    rw [Real.mul_rpow hv'.le hv.le,Real.mul_rpow hp'.le hp.le]
    rw [mul_mul_mul_comm,he,hfac _ hlt hh z hz]; ring

theorem path_curvature (k : Consts) (X : PrefixData) (l : List ℤ) (hp : 0 ≤ k.boundedP)
    (hq : 0 ≤ k.boundedQ) :
    ∑ i ∈ Finset.range l.length, (k.boundedP * |X.Δ (l.take i)| + k.boundedQ)^2 ≤
      k.boundedY l.length (X.W l) := by
  have hw : 0 ≤ X.W l := Finset.sum_nonneg fun i _ => sq_nonneg _
  apply (le_of_eq ?_).trans (weighted_add_sq_le (Finset.range l.length) (fun _ => 1)
    (fun i => k.boundedP * |X.Δ (l.take i)|) (fun _ => k.boundedQ)
    (fun _ _ => zero_le_one) (mul_nonneg hp (Real.sqrt_nonneg _))
    (mul_nonneg hq (Real.sqrt_nonneg (l.length:ℝ))) ?_ ?_)
  · simp
  · simp only [one_mul, mul_pow, sq_abs, Real.sq_sqrt hw]
    rw [PrefixData.W, Finset.mul_sum]
  · simp [mul_pow,Real.sq_sqrt (Nat.cast_nonneg l.length), mul_comm]

end FalconQ64.Math.Adaptive
