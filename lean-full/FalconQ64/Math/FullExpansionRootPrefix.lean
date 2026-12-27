/-
Appendix A.3.  Apply the simultaneous stage estimates to the cross
polynomial of the encoded key.  The last stage is the same cHat as in
the root-division argument.
-/
import FalconQ64.Math.FullExpansionRootPrefixEnergy

set_option autoImplicit false

namespace FalconQ64.Math.FullExpansion.Root.Prefix

open FalconQ64.Spec FalconQ64.Spec.KeyDomain
open FalconQ64.Math.Spectrum
open FalconQ64.Spec.Spectrum (Table126 fftDepth)
open FalconQ64.Cert.Twiddle (TwiddleClose)

noncomputable section

variable {n e : ℕ} {f g F G : Poly n}

/-- The e-stage error with the exact norm at that stage. -/
def budget (n e : ℕ) (p : ℕ → ℤ) : ℝ :=
  tErr e * size n e (exactStage n e p) + Real.sqrt (halfN n) * fTwo e

structure Estimate (T : Table126) (n e : ℕ) (p : ℕ → ℤ) : Prop where
  exact_norm : size n e (exactStage n e p) ≤ M n
  twiddles : size n e (perturbed T n e p - exactStage n e p) ≤
    tErr e * size n e (exactStage n e p)
  products : size n e (computed T n e p - perturbed T n e p) ≤ Real.sqrt (halfN n) * fTwo e
  error : size n e (computed T n e p - exactStage n e p) ≤ budget n e p
  budget_le : budget n e p ≤ E n
  norm_le : size n e (computed T n e p) ≤ M n + E n
  strict : M n + E n < 2 ^ 29

theorem Estimate.stage_bound {T : Table126} {p : ℕ → ℤ} (h : Estimate T n e p) :
    size n e (computed T n e p) < 2 ^ 29 := h.norm_le.trans_lt h.strict

theorem entry_le (v : Lanes) {i j : ℕ} (hi : i < stride n e) (hj : j < 2 ^ e) :
    ‖v i j‖ ≤ size n e v := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans (Finset.single_le_sum (f := fun k => ‖v i k‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hj)) ?_
  exact Finset.single_le_sum (f := fun l => ∑ k ∈ Finset.range (2 ^ e), ‖v l k‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_range.mpr hi)

theorem Estimate.lane_bound {T : Table126} {p : ℕ → ℤ} (h : Estimate T n e p)
    {i j : ℕ} (hi : i < stride n e) (hj : j < 2 ^ e) :
    ‖computed T n e p i j‖ < 2 ^ 29 :=
  (entry_le _ hi hj).trans_lt h.stage_bound

/-- The exact norm grows by sqrt(2) per stage, and its largest value
is bounded by the frequency-domain estimate of the cross polynomial. -/
theorem exact_le (hk : KeyCond n f g F G) (he1 : 1 ≤ e) (he : e ≤ stages n) :
    size n e (exactStage n e (extend (crossPoly f g F G))) ≤ M n := by
  have hm := (energy hk).1
  unfold slotB at hm
  rw [parseval hk.deg] at hm
  rw [stage_parseval hk.deg _ he1 he]
  have hp : (0 : ℝ) ≤ (sqNorm (crossPoly f g F G) : ℝ) := by
    rw [← sq_extend]
    positivity
  refine le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hp)) hm
  obtain ⟨hk', hN, _⟩ := stages_eq n hk.deg
  have hpow : 2 ^ e ≤ n / 2 := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
    (by rw [hk', hN])
  exact_mod_cast hpow

theorem all_stages (T : Table126) (ht : TwiddleClose T) (hk : KeyCond n f g F G)
    (he1 : 1 ≤ e) (he : e ≤ stages n) :
    Estimate T n e (extend (crossPoly f g F G)) := by
  let p := extend (crossPoly f g F G)
  have hp : ∀ i, |p i| < 2 ^ 63 := by
    intro i
    unfold p extend
    split_ifs with hi
    · have := KeyCondition.cross_coeff_abs_le hk ⟨i, hi⟩
      linarith
    · simp
  obtain ⟨hk', _, hd⟩ := stages_eq n hk.deg
  have hx := exact_le hk he1 he
  have ht' := perturbation T ht p n he1 (by omega)
  have hr := rounding T ht p hp hk.deg he1 he
  have herr : size n e (computed T n e p - exactStage n e p) ≤ budget n e p := by
    refine le_trans (size_tri n e _ (perturbed T n e p - exactStage n e p)
      (computed T n e p - perturbed T n e p) ?_) (add_le_add ht' hr)
    intro i j
    rw [add_comm]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hb : budget n e p ≤ E n := by
    exact add_le_add (mul_le_mul (tErr_mono he) hx (Real.sqrt_nonneg _) (tErr_nonneg _))
      (mul_le_mul_of_nonneg_left (fTwo_mono he) (Real.sqrt_nonneg _))
  refine ⟨hx, ht', hr, herr, hb, ?_, cross_range hk.deg⟩
  refine le_trans (size_tri n e _ (exactStage n e p) (computed T n e p - exactStage n e p)
    ?_) (add_le_add hx (herr.trans hb))
  exact fun i j => sub_le_iff_le_add'.mp (norm_sub_norm_le _ _)

theorem last_computed (T : Table126) (hn : n = 512 ∨ n = 1024) (j : ℕ) :
    computed T n (stages n) (extend (crossPoly f g F G)) 0 j = cHat T f g F G j := by
  unfold computed
  rw [show stride n (stages n) = 1 by simp [stride], (stages_eq n hn).1,
    ← fftTo_eq_compLevel]
  rfl

theorem last_exact (hn : n = 512 ∨ n = 1024) (j : ℕ) (hj : j < n / 2) :
    exactStage n (stages n) (extend (crossPoly f g F G)) 0 j = slotB f g F G j := by
  obtain ⟨hk, hN, hd⟩ := stages_eq n hn
  have h := coeff_count hn (le_refl (stages n))
  simp only [stride, Nat.sub_self, pow_zero, one_mul] at h
  unfold exactStage
  rw [show stride n (stages n) = 1 by simp [stride], ideal_exact _ _ (by omega)
    (by omega) _ _ _ (by rw [hk, hN]; exact hj), h, hk, hN, lanePoly_extend]
  rfl

/-- The coefficients and the flag are consequences of decoding, the
modular unit condition and KeyCond. There is no numerical screen here. -/
theorem valid_coefficients {raw : List ℕ} (he : Encoded n raw f g F)
    (hu : UnitModQ f) (hk : KeyCond n f g F G) :
    let b := Spec.Gram.bindLifted (List.ofFn f) (List.ofFn g) (List.ofFn F)
    b.1 = 0 ∧ Spec.Gram.normSum n (List.ofFn f) (List.ofFn g) ≤ 16822 ∧
      b.2.2 = List.ofFn (publicKey n f g) ∧
      Spec.Gram.crossCoefficients n b.2.1 = List.ofFn (crossPoly f g F G) := by
  have hm := Math.Gram.matching_publicKey f g ((unit_iff_slots he.deg f).mp hu)
  have hfg (i : Fin n) : (-128 ≤ f i ∧ f i ≤ 127) ∧ (-128 ≤ g i ∧ g i ≤ 127) := by
    have h := KeyCondition.encoded_fg_range he i
    unfold secretBits at h
    split_ifs at h <;> omega
  have hc := Theorem1.strictCross_keyDomain f g F G _ hm hk (fun i => (hfg i).1)
    (fun i => (hfg i).2)
  simp only [Spec.Gram.strictCross, List.length_ofFn] at hc
  split_ifs at hc with hb
  simp only [not_or, ne_eq, not_not, gt_iff_lt, not_lt] at hb
  exact ⟨hb.1, hb.2, Prod.mk.inj (Option.some.inj hc)⟩

end

end FalconQ64.Math.FullExpansion.Root.Prefix
